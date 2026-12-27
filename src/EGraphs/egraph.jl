# Functional implementation of https://egraphs-good.github.io/
# https://dl.acm.org/doi/10.1145/3434304


abstract type AbstractENode end

import Metatheory: maybelock!

const AnalysisData = NamedTuple{N, T} where {N, T <: Tuple}
const EClassId = Int64
const TermTypes = Dict{Tuple{Any, Int}, Type}
# TODO document bindings
const Bindings = Base.ImmutableDict{Int, Tuple{Int, Int}}
const DEFAULT_BUFFER_SIZE = 1048576

mutable struct ENodeLiteral <: AbstractENode
    const value::Any
    hash::UInt # hash cache
    ENodeLiteral(a) = new(a, zero(UInt))
end

Base.:(==)(a::ENodeLiteral, b::ENodeLiteral) = hash(a) == hash(b)

TermInterface.istree(n::ENodeLiteral) = false
TermInterface.exprhead(n::ENodeLiteral) = nothing
TermInterface.operation(n::ENodeLiteral) = n.value
TermInterface.arity(n::ENodeLiteral) = 0

function Base.hash(t::ENodeLiteral, salt::UInt)
    !iszero(salt) && return hash(hash(t, zero(UInt)), salt)
    h = t.hash
    !iszero(h) && return h
    h′ = hash(t.value, salt)::UInt
    t.hash = h′
    return h′
end


mutable struct ENodeTerm <: AbstractENode
    exprhead::Union{Symbol, Nothing}
    operation::Any
    symtype::Type
    args::Vector{EClassId}
    hash::UInt # hash cache
    ENodeTerm(exprhead, operation, symtype, c_ids) = new(exprhead, operation, symtype, c_ids, zero(UInt))
end


function Base.:(==)(a::ENodeTerm, b::ENodeTerm)
    return hash(a) == hash(b) && a.operation == b.operation
end


TermInterface.istree(n::ENodeTerm) = true
TermInterface.symtype(n::ENodeTerm) = n.symtype
TermInterface.exprhead(n::ENodeTerm) = n.exprhead
TermInterface.operation(n::ENodeTerm) = n.operation
TermInterface.arguments(n::ENodeTerm) = n.args
TermInterface.arity(n::ENodeTerm) = length(n.args)

# This optimization comes from SymbolicUtils
# The hash of an enode is cached to avoid recomputing it.
# Shaves off a lot of time in accessing dictionaries with ENodes as keys.
function Base.hash(t::ENodeTerm, salt::UInt)
    !iszero(salt) && return hash(hash(t, zero(UInt)), salt)
    h = t.hash
    !iszero(h) && return h
    h′ = hash(t.args, hash(t.exprhead, hash(t.operation, salt)))
    t.hash = h′
    return h′
end


# parametrize metadata by M
mutable struct EClass
    g # EGraph
    id::EClassId
    nodes::Vector{AbstractENode}
    parents::Vector{Pair{AbstractENode, EClassId}}
    data::AnalysisData
end

function toexpr(n::ENodeTerm)
    return Expr(:call, :ENode, exprhead(n), operation(n), symtype(n), arguments(n))
end

function Base.show(io::IO, x::ENodeTerm)
    return print(io, toexpr(x))
end

toexpr(n::ENodeLiteral) = operation(n)

Base.show(io::IO, x::ENodeLiteral) = print(io, toexpr(x))

EClass(g, id) = EClass(g, id, AbstractENode[], Pair{AbstractENode, EClassId}[], nothing)
EClass(g, id, nodes, parents) = EClass(g, id, nodes, parents, NamedTuple())

# Interface for indexing EClass
Base.getindex(a::EClass, i) = a.nodes[i]
Base.setindex!(a::EClass, v, i) = setindex!(a.nodes, v, i)
Base.firstindex(a::EClass) = firstindex(a.nodes)
Base.lastindex(a::EClass) = lastindex(a.nodes)
Base.length(a::EClass) = length(a.nodes)

# Interface for iterating EClass
Base.iterate(a::EClass) = iterate(a.nodes)
Base.iterate(a::EClass, state) = iterate(a.nodes, state)

# Showing
function Base.show(io::IO, a::EClass)
    print(io, "EClass $(a.id) (")

    print(io, "[", Base.join(a.nodes, ", "), "], ")
    # print(io, a.data)
    return print(io, ")")
end

function addparent!(a::EClass, n::AbstractENode, id::EClassId)
    return push!(a.parents, (n => id))
end

function Base.union!(to::EClass, from::EClass)
    # TODO revisit
    append!(to.nodes, from.nodes)
    append!(to.parents, from.parents)
    if !isnothing(to.data) && !isnothing(from.data)
        to.data = join_analysis_data!(to.g, something(to.data), something(from.data))
    elseif to.data === nothing
        to.data = from.data
    end
    return to
end

function join_analysis_data!(g, dst::AnalysisData, src::AnalysisData)
    new_dst = merge(dst, src)
    for analysis_name in keys(src)
        analysis_ref = g.analyses[analysis_name]
        if hasproperty(dst, analysis_name)
            ref = getproperty(new_dst, analysis_name)
            ref[] = join(analysis_ref, ref[], getproperty(src, analysis_name)[])
        end
    end
    return new_dst
end

# Thanks to Shashi Gowda
hasdata(a::EClass, analysis_name::Symbol) = hasproperty(a.data, analysis_name)
hasdata(a::EClass, f::Function) = hasproperty(a.data, nameof(f))
getdata(a::EClass, analysis_name::Symbol) = getproperty(a.data, analysis_name)[]
getdata(a::EClass, f::Function) = getproperty(a.data, nameof(f))[]
getdata(a::EClass, analysis_ref::Union{Symbol, Function}, default) =
    hasdata(a, analysis_ref) ? getdata(a, analysis_ref) : default


setdata!(a::EClass, f::Function, value) = setdata!(a, nameof(f), value)
function setdata!(a::EClass, analysis_name::Symbol, value)
    return if hasdata(a, analysis_name)
        ref = getproperty(a.data, analysis_name)
        ref[] = value
    else
        a.data = merge(a.data, NamedTuple{(analysis_name,)}((Ref{Any}(value),)))
    end
end

function funs(a::EClass)
    return map(operation, a.nodes)
end

function funs_arity(a::EClass)
    return map(a.nodes) do x
        (operation(x), arity(x))
    end
end

"""
A concrete type representing an [`EGraph`].
See the [egg paper](https://dl.acm.org/doi/pdf/10.1145/3434304)
for implementation details.
"""
mutable struct EGraph
    "stores the equality relations over e-class ids"
    uf::IntDisjointSet
    "map from eclass id to eclasses"
    classes::Dict{EClassId, EClass}
    "hashcons"
    memo::Dict{AbstractENode, EClassId}             # memo
    "worklist for ammortized upwards merging"
    dirty::Vector{EClassId}
    root::EClassId
    "A vector of analyses associated to the EGraph"
    analyses::Dict{Union{Symbol, Function}, Union{Symbol, Function}}
    "a cache mapping function symbols to e-classes that contain e-nodes with that function symbol."
    symcache::Dict{Any, Vector{EClassId}}
    default_termtype::Type
    termtypes::TermTypes
    numclasses::Int
    numnodes::Int
    "If we use global buffers we may need to lock. Defaults to true."
    needslock::Bool
    "Buffer for e-matching which defaults to a global. Use a local buffer for generated functions."
    buffer::Vector{Bindings}
    "Buffer for rule application which defaults to a global. Use a local buffer for generated functions."
    merges_buffer::Vector{Tuple{Int, Int}}
    lock::ReentrantLock
end


"""
    EGraph(expr)
Construct an EGraph from a starting symbolic expression `expr`.
"""
function EGraph(; needslock::Bool = false, buffer_size = DEFAULT_BUFFER_SIZE)
    return EGraph(
        IntDisjointSet(),
        Dict{EClassId, EClass}(),
        Dict{AbstractENode, EClassId}(),
        EClassId[],
        -1,
        Dict{Union{Symbol, Function}, Union{Symbol, Function}}(),
        Dict{Any, Vector{EClassId}}(),
        Expr,
        TermTypes(),
        0,
        0,
        needslock,
        Bindings[],
        Tuple{Int, Int}[],
        ReentrantLock(),
    )
end

function maybelock!(f::Function, g::EGraph)
    return g.needslock ? lock(f, g.buffer_lock) : f()
end

function EGraph(e; keepmeta = false, kwargs...)
    g = EGraph(kwargs...)
    keepmeta && addanalysis!(g, :metadata_analysis)
    g.root = addexpr!(g, e; keepmeta = keepmeta)
    return g
end

function addanalysis!(g::EGraph, costfun::Function)
    g.analyses[nameof(costfun)] = costfun
    return g.analyses[costfun] = costfun
end

function addanalysis!(g::EGraph, analysis_name::Symbol)
    return g.analyses[analysis_name] = analysis_name
end

function settermtype!(g::EGraph, f, ar, T)
    return g.termtypes[(f, ar)] = T
end

function settermtype!(g::EGraph, T)
    return g.default_termtype = T
end

function gettermtype(g::EGraph, f, ar)
    return if haskey(g.termtypes, (f, ar))
        g.termtypes[(f, ar)]
    else
        g.default_termtype
    end
end


"""
Returns the canonical e-class id for a given e-class.
"""
find(g::EGraph, a::EClassId)::EClassId = find_root(g.uf, a)
find(g::EGraph, a::EClass)::EClassId = find(g, a.id)

Base.getindex(g::EGraph, i::EClassId) = g.classes[find(g, i)]

### Definition 2.3: canonicalization
iscanonical(g::EGraph, n::ENodeTerm) = n == canonicalize(g, n)
iscanonical(g::EGraph, n::ENodeLiteral) = true
iscanonical(g::EGraph, e::EClass) = find(g, e.id) == e.id

canonicalize(g::EGraph, n::ENodeLiteral) = n

function canonicalize(g::EGraph, n::ENodeTerm)
    if arity(n) > 0
        new_args = map(x -> find(g, x), n.args)
        return ENodeTerm(exprhead(n), operation(n), symtype(n), new_args)
    end
    return n
end

function canonicalize!(g::EGraph, n::ENodeTerm)
    for (i, arg) in enumerate(n.args)
        n.args[i] = find(g, arg)
    end
    n.hash = zero(UInt)
    return n
end

canonicalize!(g::EGraph, n::ENodeLiteral) = n


function canonicalize!(g::EGraph, e::EClass)
    return e.id = find(g, e.id)
end

function lookup(g::EGraph, n::AbstractENode)::EClassId
    cc = canonicalize(g, n)
    return haskey(g.memo, cc) ? find(g, g.memo[cc]) : -1
end

"""
Inserts an e-node in an [`EGraph`](@ref)
"""
function add!(g::EGraph, n::AbstractENode)::EClassId
    n = canonicalize(g, n)
    haskey(g.memo, n) && return g.memo[n]

    id = push!(g.uf) # create new singleton eclass

    if n isa ENodeTerm
        for c_id in arguments(n)
            addparent!(g.classes[c_id], n, id)
        end
    end

    g.memo[n] = id

    if haskey(g.symcache, operation(n))
        push!(g.symcache[operation(n)], id)
    else
        g.symcache[operation(n)] = [id]
    end

    classdata = EClass(g, id, AbstractENode[n], Pair{AbstractENode, EClassId}[])
    g.classes[id] = classdata
    g.numclasses += 1

    for an in values(g.analyses)
        if !islazy(an) && an !== :metadata_analysis
            setdata!(classdata, an, make(an, g, n))
            modify!(an, g, id)
        end
    end
    return id
end


"""
Extend this function on your types to do preliminary
preprocessing of a symbolic term before adding it to 
an EGraph. Most common preprocessing techniques are binarization
of n-ary terms and metadata stripping.
"""
function preprocess(e::Expr)
    return cleanast(e)
end
preprocess(x) = x

"""
Recursively traverse an type satisfying the `TermInterface` and insert terms into an
[`EGraph`](@ref). If `e` has no children (has an arity of 0) then directly
insert the literal into the [`EGraph`](@ref).
"""
function addexpr!(g::EGraph, se; keepmeta = false)::EClassId
    e = preprocess(se)

    id = add!(
        g, if istree(se)
            class_ids::Vector{EClassId} = [addexpr!(g, arg; keepmeta = keepmeta) for arg in arguments(e)]
            ENodeTerm(exprhead(e), operation(e), symtype(e), class_ids)
        else
            # constant enode
            ENodeLiteral(e)
        end
    )
    if keepmeta
        meta = TermInterface.metadata(e)
        !isnothing(meta) && setdata!(g.classes[id], :metadata_analysis, meta)
    end
    return id
end

function addexpr!(g::EGraph, ec::EClass; keepmeta = false)
    @assert g == ec.g
    return find(g, ec.id)
end

"""
Given an [`EGraph`](@ref) and two e-class ids, set
the two e-classes as equal.
"""
function Base.merge!(g::EGraph, a::EClassId, b::EClassId)::EClassId
    id_a = find(g, a)
    id_b = find(g, b)


    id_a == id_b && return id_a
    to = union!(g.uf, id_a, id_b)
    from = (to == id_a) ? id_b : id_a

    push!(g.dirty, to)

    from_class = g.classes[from]
    to_class = g.classes[to]
    to_class.id = to

    # I (was) the troublesome line!
    g.classes[to] = union!(to_class, from_class)
    delete!(g.classes, from)
    g.numclasses -= 1

    return to
end

function in_same_class(g::EGraph, a, b)
    return find(g, a) == find(g, b)
end


# TODO new rebuilding from egg
"""
This function restores invariants and executes
upwards merging in an [`EGraph`](@ref). See
the [egg paper](https://dl.acm.org/doi/pdf/10.1145/3434304)
for more details.
"""
function rebuild!(g::EGraph)
    # normalize!(g.uf)

    while !isempty(g.dirty)
        # todo = unique([find(egraph, id) for id ∈ egraph.dirty])
        todo = unique(g.dirty)
        empty!(g.dirty)
        for x in todo
            repair!(g, x)
        end
    end

    if g.root != -1
        g.root = find(g, g.root)
    end

    return normalize!(g.uf)
end

function repair!(g::EGraph, id::EClassId)
    id = find(g, id)
    ecdata = g[id]
    ecdata.id = id

    new_parents = (length(ecdata.parents) > 30 ? OrderedDict : LittleDict){AbstractENode, EClassId}()

    for (p_enode, p_eclass) in ecdata.parents
        p_enode = canonicalize!(g, p_enode)
        # deduplicate parents
        if haskey(new_parents, p_enode)
            merge!(g, p_eclass, new_parents[p_enode])
        end
        n_id = find(g, p_eclass)
        g.memo[p_enode] = n_id
        new_parents[p_enode] = n_id
    end

    ecdata.parents = collect(new_parents)

    # ecdata.nodes = map(n -> canonicalize(g.uf, n), ecdata.nodes)

    # Analysis invariant maintenance
    for an in values(g.analyses)
        hasdata(ecdata, an) && modify!(an, g, id)
        for (p_enode, p_id) in ecdata.parents
            # p_eclass = find(g, p_eclass)
            p_eclass = g[p_id]
            if !islazy(an) && !hasdata(p_eclass, an)
                setdata!(p_eclass, an, make(an, g, p_enode))
            end
            if hasdata(p_eclass, an)
                p_data = getdata(p_eclass, an)

                if an !== :metadata_analysis
                    new_data = join(an, p_data, make(an, g, p_enode))
                    if new_data != p_data
                        setdata!(p_eclass, an, new_data)
                        push!(g.dirty, p_id)
                    end
                end
            end
        end
    end

    return unique!(ecdata.nodes)

    # ecdata.nodes = map(n -> canonicalize(g.uf, n), ecdata.nodes)

end


"""
Recursive function that traverses an [`EGraph`](@ref) and
returns a vector of all reachable e-classes from a given e-class id.
"""
function reachable(g::EGraph, id::EClassId)
    id = find(g, id)
    hist = EClassId[id]
    todo = EClassId[id]


    function reachable_node(xn::ENodeTerm)
        x = canonicalize(g, xn)
        for c_id in arguments(x)
            if c_id ∉ hist
                push!(hist, c_id)
                push!(todo, c_id)
            end
        end
        return
    end
    function reachable_node(x::ENodeLiteral) end

    while !isempty(todo)
        curr = find(g, pop!(todo))
        for n in g.classes[curr]
            reachable_node(n)
        end
    end

    return hist
end


"""
When extracting symbolic expressions from an e-graph, we need 
to instruct the e-graph how to rebuild expressions of a certain type. 
This function must be extended by the user to add new types of expressions that can be manipulated by e-graphs.
"""
function egraph_reconstruct_expression(T::Type{Expr}, op, args; metadata = nothing, exprhead = :call)
    return similarterm(Expr(:call, :_), op, args; metadata = metadata, exprhead = exprhead)
end

# Thanks to Max Willsey and Yihong Zhang

import Metatheory: lookup_pat

function lookup_pat(g::EGraph, p::PatTerm)::EClassId
    @assert isground(p)

    eh = exprhead(p)
    op = operation(p)
    args = arguments(p)
    ar = arity(p)

    T = gettermtype(g, op, ar)

    ids = map(x -> lookup_pat(g, x), args)
    !all((>)(0), ids) && return -1

    if T == Expr && op isa Union{Function, DataType}
        id = lookup(g, ENodeTerm(eh, op, T, ids))
        id < 0 && return lookup(g, ENodeTerm(eh, nameof(op), T, ids))
        return id
    else
        return lookup(g, ENodeTerm(eh, op, T, ids))
    end
end

lookup_pat(g::EGraph, p::Any) = lookup(g, ENodeLiteral(p))
lookup_pat(g::EGraph, p::AbstractPat) = throw(UnsupportedPatternException(p))
