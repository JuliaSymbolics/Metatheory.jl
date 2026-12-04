# Functional implementation of https://egraphs-good.github.io/
# https://dl.acm.org/doi/10.1145/3434304

# ==============================================================
# Interface to implement for custom analyses
# ==============================================================

"""
    modify!(eclass::EClass{Analysis})

The `modify!` function for EGraph Analysis can optionally modify the eclass
`eclass` after it has been analyzed, typically by adding an e-node.
It should be **idempotent** if no other changes occur to the EClass.
(See the [egg paper](https://dl.acm.org/doi/pdf/10.1145/3434304)).
"""
function modify! end



"""
    join(a::AnalysisType, b::AnalysisType)::AnalysisType

Joins two analyses values into a single one, used by [analyze!](@ref)
when two eclasses are being merged or the analysis is being constructed.
"""
function join end

"""
    make(g::EGraph{ExpressionType, AnalysisType}, n::VecExpr)::AnalysisType where {ExpressionType}

Given an e-node `n`, `make` should return the corresponding analysis value.
"""
function make end

# ==============================================================
# EClasses
# ==============================================================

"""
    EClass{D}

An `EClass` is an equivalence class of terms.

`nodes` are the e-nodes of the e-class, a read-only vector of [`VecExpr`](@ref).
E-nodes hold ids and not Julia objects, which means that without a reference to
the [`EGraph`](@ref) object we cannot re-build human-readable terms they
represent. The [`EGraph`](@ref) itself comes with pretty printing for human-readable terms.

`parents` are the ids of the e-nodes that have this e-class as a child, and
`nodes.ids` the ids of the e-nodes of the e-class, see [`ENodeMemory`](@ref).
"""
mutable struct EClass{D}
  const id::Id
  const nodes::ClassNodes
  const parents::Vector{Id}
  data::Union{D,Nothing}
  """
  One bit for each signature of the e-nodes of the e-class in a rebuilt
  e-graph ([`signature_bit`](@ref)): an e-class whose mask does not have the
  bit of a signature has no e-node with that signature.
  """
  signature_mask::UInt64
end

# Interface for indexing EClass
Base.getindex(a::EClass, i) = a.nodes[i]

# Interface for iterating EClass
Base.iterate(a::EClass) = iterate(a.nodes)
Base.iterate(a::EClass, state) = iterate(a.nodes, state)

Base.length(a::EClass) = length(a.nodes)

# Showing
function Base.show(io::IO, a::EClass)
  println(io, "$(typeof(a)) %$(a.id) with $(length(a.nodes)) e-nodes:")
  println(io, " data: $(a.data)")
  println(io, " nodes:")
  for n in a.nodes
    println(io, "    $n")
  end
end

"""
    merge_analysis_data!(a::EClass{D}, b::EClass{D})::Tuple{Bool,Bool,Union{D,Nothing}} where {D}

This is an internal function and should not be called directly by users; this
docstring is only for those who wish to understand Metatheory internals.

Returns a tuple of: `(did_update_a, did_update_b, newdata)` where:

- `did_update_a` is a boolean indicating whether `a`'s analysis class was updated
- `did_update_b` is a boolean indicating whether `b`'s analysis class was updated
- `newdata` is the merged analysis data
"""
function merge_analysis_data!(a::EClass{D}, b::EClass{D})::Tuple{Bool,Bool,Union{D,Nothing}} where {D}
  if !isnothing(a.data) && !isnothing(b.data)
    new_a_data = join(a.data, b.data)
    (a.data != new_a_data, b.data != new_a_data, new_a_data)
  elseif isnothing(a.data) && !isnothing(b.data)
    # a merged, b not merged
    (true, false, b.data)
  elseif !isnothing(a.data) && isnothing(b.data)
    (false, true, a.data)
  else
    (false, false, nothing)
  end
end

"""
There's no need of computing hash for dictionaries where keys are UInt64.
Wrap them in an immutable struct that overrides `hash`.

TODO: this is rather hacky. We need a more performant dict implementation.

Trick from: https://discourse.julialang.org/t/dictionary-with-custom-hash-function/49168
"""
struct IdKey
  val::Id
end

"""
Recall that `Base.hash` combines an existing "seed" (h) with a new value (a).

In this case, we just use bitwise XOR; very cheap! This is because
[`IdKey`](@ref) is supposed to just hash to itself, so we don't need to do
anything special to `a.val`.
"""
Base.hash(a::IdKey, h::UInt) = xor(a.val, h)

Base.:(==)(a::IdKey, b::IdKey) = a.val == b.val

"""
    ClassTable{D}

The e-classes of an e-graph by id. The ids of an e-graph are the integers from
`1` to their number, so this dictionary is a vector: finding an e-class is one
memory access. Its entries are iterated by increasing id.
"""
mutable struct ClassTable{D} <: AbstractDict{IdKey,EClass{D}}
  const slots::Vector{Union{Nothing,EClass{D}}}
  count::Int
end

ClassTable{D}() where {D} = ClassTable{D}(Union{Nothing,EClass{D}}[], 0)

Base.length(table::ClassTable) = table.count

@inline function Base.get(table::ClassTable, key::IdKey, default)
  slots = table.slots
  (key.val - one(Id)) < (length(slots) % Id) || return default
  eclass = @inbounds slots[key.val]
  eclass === nothing ? default : eclass
end

@inline function Base.getindex(table::ClassTable{D}, key::IdKey)::EClass{D} where {D}
  eclass = get(table, key, nothing)
  eclass === nothing && throw(KeyError(key))
  eclass
end

Base.haskey(table::ClassTable, key::IdKey) = get(table, key, nothing) !== nothing

function Base.setindex!(table::ClassTable{D}, eclass::EClass{D}, key::IdKey) where {D}
  slots = table.slots
  i = Int(key.val)
  while length(slots) < i
    push!(slots, nothing)
  end
  @inbounds slots[i] === nothing && (table.count += 1)
  @inbounds slots[i] = eclass
  table
end

function Base.delete!(table::ClassTable, key::IdKey)
  if haskey(table, key)
    @inbounds table.slots[key.val] = nothing
    table.count -= 1
  end
  table
end

function Base.pop!(table::ClassTable, key::IdKey)
  eclass = table[key]
  delete!(table, key)
  eclass
end

function Base.iterate(table::ClassTable{D}, i::Int = 1) where {D}
  slots = table.slots
  while i <= length(slots)
    eclass = @inbounds slots[i]
    eclass === nothing || return (Pair{IdKey,EClass{D}}(IdKey(i % Id), eclass), i + 1)
    i += 1
  end
  nothing
end

"""
Key of the table of constants of an e-graph. Two constants are the same when
`Metatheory.same_constant` says so: same type and `isequal`.
"""
struct ConstantKey
  value::Any
end

Base.hash(k::ConstantKey, h::UInt) = hash(typeof(k.value), hash(k.value, h))
Base.:(==)(a::ConstantKey, b::ConstantKey) = same_constant(a.value, b.value)
Base.isequal(a::ConstantKey, b::ConstantKey) = same_constant(a.value, b.value)

"""
The constants of an e-graph: the literals and the operations of its terms.

Every constant has an id, its position in `values`. E-nodes refer to constants
by id, so that they fit in a flat vector of unsigned integers ([`VecExpr`](@ref)).
Ids are exact: different constants always have different ids, also when their
hashes collide.
"""
struct Constants
  values::Vector{Any}
  ids::Dict{ConstantKey,Id}
  "Symbols are by far the most common constants: they are looked up here, without boxing a key."
  symbol_ids::Dict{Symbol,Id}
end

Constants() = Constants(Any[], Dict{ConstantKey,Id}(), Dict{Symbol,Id}())

"""
    EGraph{ExpressionType,Analysis}

A concrete type representing an *e-graph*.

An [`EGraph`](@ref) is a set of equivalence classes ([`EClass`](@ref)).
An `EClass` is in turn a set of e-nodes representing equivalent terms.
An e-node points to a set of children e-classes.
In Metatheory.jl, an e-node is implemented as a [`VecExpr`](@ref) for performance reasons.
The IDs stored in an e-node (i.e. `VecExpr`) or an `EClass` by themselves are
not necessarily very informative, but you can access the terms of each e-node
via `Metatheory.to_expr`.

See the [egg paper](https://dl.acm.org/doi/pdf/10.1145/3434304)
for implementation details. Of special notice is the e-graph invariants,
and when they do or do not hold. One of the main innovations of `egg` was to
"batch" the maintenance of the e-graph invariants. We use the `clean` field
on this struct to keep track of whether there is pending work to do in order
to re-establish the e-graph invariants.
"""
mutable struct EGraph{ExpressionType,Analysis}
  """
  stores the equality relations over e-class ids

  More specifically, the `(potentially non-root id) --> (root id)` mapping.
  """
  uf::UnionFind

  """
  map from eclass id to eclasses

  The `(root id) --> e-class` mapping, see [`ClassTable`](@ref).
  """
  classes::ClassTable{Analysis}

  """
  the memory shared by all the e-nodes of the e-graph

  The `e-node id --> e-node` mapping. The id of an e-node is the id that its
  e-class had when the e-node was added: `find(g, id)` is its e-class now.
  """
  nodes::ENodeMemory

  """
  hashcons finding the e-node that is equal to a given one

  The `e-node --> e-node id` mapping. `length(memo)` is the number of e-nodes of the e-graph.
  """
  memo::Hashcons

  """
  the constants in the e-graph

  The "head" of an e-node is stored in the e-node as the id of a constant, and
  this table is used to get the actual Julia object of the head when
  extracting terms.
  """
  constants::Constants

  """
  Ids of the e-nodes which need to be processed for rebuilding: the e-class of one of their children was merged into another.
  """
  pending::Vector{Id}

  """
  When an e-node is added to an e-graph for the first time, we add analysis data to the
  newly-created e-class by calling [`EGraphs.make`](@ref) on the head of the e-node and the analysis
  data for the arguments to that e-node. However, the analysis data for the arguments to
  that e-node could get updated at some point, as e-classes are merged.

  This is a queue for e-nodes which have had the analysis of some of their arguments
  updated, but have not updated the analysis of their parent e-class yet.
  """
  analysis_pending::UniqueQueue{Id}

  """
  The Id of the e-class that we have built this e-graph to simplify.
  """
  root::Id

  """
  an index mapping signatures (function symbols and their arity) to the sorted ids of the e-classes that contain e-nodes with that signature.

  It is built by [`rebuild!`](@ref): it only covers the whole e-graph when the e-graph is `clean`.
  """
  classes_by_op::Dict{IdKey,Vector{Id}}

  """
  do we need to do extra work in order to re-establish the e-graph invariants

  An e-graph is clean after [`rebuild!`](@ref), until an e-node is added or two e-classes are merged.
  """
  clean::Bool

  "If we use global buffers we may need to lock. Defaults to false."
  needslock::Bool
  lock::ReentrantLock

  "Stack where [`addexpr!`](@ref) builds the e-nodes of a term before adding them."
  scratch::OptBuffer{Id}

  """
  Ids of the e-classes whose e-nodes changed since the e-graph was rebuilt:
  the new e-classes and the ones that were merged. [`rebuild!`](@ref) only
  looks at these.
  """
  touched::Vector{Id}
end


"""
    EGraph(expr)
Construct an EGraph from a starting symbolic expression `expr`.
"""
function EGraph{ExpressionType,Analysis}(; needslock::Bool = false) where {ExpressionType,Analysis}
  constants = Constants()
  classes_by_op = Dict{IdKey,Vector{Id}}(); sizehint!(classes_by_op, 32)
  EGraph{ExpressionType,Analysis}(
    UnionFind(),
    ClassTable{Analysis}(),
    ENodeMemory(),
    Hashcons(),
    constants,
    Id[],
    UniqueQueue{Id}(),
    0,
    classes_by_op,
    false,
    needslock,
    ReentrantLock(),
    OptBuffer{Id}(64),
    Id[],
  )
end
EGraph(; kwargs...) = EGraph{Expr,Nothing}(; kwargs...)
EGraph{ExpressionType}(; kwargs...) where {ExpressionType} = EGraph{ExpressionType,Nothing}(; kwargs...)

function EGraph{ExpressionType,Analysis}(e; kwargs...) where {ExpressionType,Analysis}
  g = EGraph{ExpressionType,Analysis}(; kwargs...)
  g.root = addexpr!(g, e)
  g
end

EGraph{ExpressionType}(e; kwargs...) where {ExpressionType} = EGraph{ExpressionType,Nothing}(e; kwargs...)
EGraph(e; kwargs...) = EGraph{typeof(e),Nothing}(e; kwargs...)

"""
    sorted_class_ids(g::EGraph) -> Vector{Id}

The ids of the e-classes of `g`, in increasing order.
"""
function sorted_class_ids(g::EGraph)::Vector{Id}
  ids = Id[]
  sizehint!(ids, length(g.classes))
  for (key, _) in g.classes
    push!(ids, key.val)
  end
  ids
end

# Fallback implementation for analysis methods make and modify
@inline make(::EGraph, ::VecExpr) = nothing
@inline modify!(::EGraph, ::EClass{Analysis}) where {Analysis} = nothing

"""
    get_constant(g::EGraph, id::Id)

The constant of `g` with the given id: the id found in the head of an e-node
([`v_head`](@ref)) is the id of its operation, or of its value if the e-node is a literal.
"""
@inline get_constant(@nospecialize(g::EGraph), id::Id) = g.constants.values[id]

"Is `id` the id of a constant of `g`?"
@inline has_constant(@nospecialize(g::EGraph), id::Id)::Bool = 0 < id <= length(g.constants.values)

@inline needs_operation_quoting(g::EGraph) = false
@inline needs_operation_quoting(g::EGraph{Expr}) = true

"""
    constant_id(g::EGraph, c)::Id

The id of constant `c` in `g`, or `0` if `g` does not have the constant.
"""
constant_id(g::EGraph, c::Symbol)::Id = get(g.constants.symbol_ids, c, Id(0))
constant_id(g::EGraph, @nospecialize(c))::Id = get(g.constants.ids, ConstantKey(c), Id(0))

"""
    add_constant!(g::EGraph, c)::Id

The id of constant `c` in `g`. The constant is added to `g` if it is not there yet.
"""
function add_constant!(g::EGraph, c::Symbol)::Id
  constants = g.constants
  id = get(constants.symbol_ids, c, Id(0))
  if iszero(id)
    push!(constants.values, c)
    id = Id(length(constants.values))
    constants.symbol_ids[c] = id
  end
  id
end

function add_constant!(g::EGraph, @nospecialize(c))::Id
  constants = g.constants
  key = ConstantKey(c)
  id = get(constants.ids, key, Id(0))
  if iszero(id)
    push!(constants.values, c)
    id = Id(length(constants.values))
    constants.ids[key] = id
  end
  id
end


function to_expr(g::EGraph, n::VecExpr)
  v_isexpr(n) || return get_constant(g, v_head(n))
  h = get_constant(g, v_head(n))
  args = Core.SSAValue.(Int.(v_children(n)))
  if v_iscall(n)
    maketerm(Expr, :call, [h; args], nothing)
  else
    maketerm(Expr, h, args, nothing)
  end
end

function pretty_dict(g::EGraph)
  d = Dict{Int,Vector{Any}}()
  for (class_id, eclass) in g.classes
    d[class_id.val] = map(n -> to_expr(g, n), eclass.nodes)
  end
  d
end
export pretty_dict

function Base.show(io::IO, g::EGraph)
  d = pretty_dict(g)
  t = "$(typeof(g)) with $(length(d)) e-classes:"
  cs = map(sort!(collect(d); by = first)) do (k, vect)
    "  $k => [$(Base.join(vect, ", "))]"
  end
  print(io, Base.join([t; cs], "\n"))
end


"""
Returns the canonical e-class id for a given e-class.
"""
@inline find(g::EGraph, a::Id)::Id = find(g.uf, a)
@inline find(@nospecialize(g::EGraph), @nospecialize(a::EClass))::Id = find(g, a.id)

@inline Base.getindex(g::EGraph, i::Id) = g.classes[IdKey(find(g, i))]

"""
Make sure all of the arguments of `n` point to root nodes in the unionfind
data structure for `g`, and that the hash of `n` is the hash of its content.

`n` must not be an e-node of `g`: those are in the hashcons under the hash
they have, and [`rebuild!`](@ref) is what makes them canonical.
"""
function canonicalize!(g::EGraph, n::VecExpr)
  if v_isexpr(n)
    for i in v_children_range(n)
      @inbounds n[i] = find(g, n[i])
    end
    v_unset_hash!(n)
  end
  v_hash!(n)
  n
end

"An e-node equal to `n` that can be modified: `n` itself, unless it is in the memory shared by the e-nodes of `g`."
@inline scratch_copy(g::EGraph, n::VecExpr)::VecExpr = n.data === g.nodes.words ? copy(n) : n

"""
    lookup(g::EGraph, n::VecExpr)::Id

The id of the e-class of `g` that has an e-node equal to `n`, or `0` if there
is none. The children of `n` are canonicalized in place.
"""
function lookup(g::EGraph, n::VecExpr)::Id
  n = canonicalize!(g, scratch_copy(g, n))
  (id, _) = probe(g.memo, g.nodes, n, v_hash(n))
  iszero(id) ? id : find(g, id)
end


"""
    add!(g::EGraph, n::VecExpr)::Id

Insert an e-node in an [`EGraph`](@ref) and return the id of its e-class. The
children of `n` are canonicalized in place, and the e-graph keeps a copy of
`n` in the memory shared by its e-nodes.
"""
function add!(g::EGraph, n::VecExpr)::Id
  n = canonicalize!(g, scratch_copy(g, n))
  hash = v_hash(n)

  (id, slot) = probe(g.memo, g.nodes, n, hash)
  iszero(id) || return id

  push!(g.nodes, n)
  new_class!(g, slot, hash)
end

"""
    add_tail!(g::EGraph, n::VecExpr)::Id

[`add!`](@ref) for an e-node written by [`tail_node!`](@ref) just after the
e-nodes of `g`: when it is new, the e-graph keeps it where it is, without
copying it.
"""
function add_tail!(g::EGraph, n::VecExpr)::Id
  canonicalize!(g, n)
  hash = v_hash(n)

  (id, slot) = probe(g.memo, g.nodes, n, hash)
  iszero(id) || return id

  push_tail!(g.nodes, n)
  new_class!(g, slot, hash)
end

"""
    add_tail_into!(g::EGraph, n::VecExpr, class_id::Id, room::Bool)::Tuple{Id,Bool}

Add e-node `n`, written by [`tail_node!`](@ref), to `g` and merge its e-class
with e-class `class_id`, as `union!(g, add_tail!(g, n), class_id)` does, and
return the id of the e-node and `true`. When `n` is new, the e-node goes
straight into e-class `class_id`, without making an e-class of its own.

That is only done when it gives the same e-graph as `union!`: `n` is new,
`room` is `true`, the e-graph has no analysis, and `union!` would keep e-class
`class_id` (it keeps the e-class with more parents, and the e-class of a new
e-node has none). Otherwise, the result is `(add_tail!(g, n), false)` and the
caller merges the e-classes.
"""
add_tail_into!(g::EGraph, n::VecExpr, ::Id, ::Bool)::Tuple{Id,Bool} = (add_tail!(g, n), false)

function add_tail_into!(
  g::EGraph{ExpressionType,Nothing},
  n::VecExpr,
  class_id::Id,
  room::Bool,
)::Tuple{Id,Bool} where {ExpressionType}
  canonicalize!(g, n)
  hash = v_hash(n)
  nodes = g.nodes

  (id, slot) = probe(g.memo, nodes, n, hash)
  iszero(id) || return (id, false)

  push_tail!(nodes, n)
  room || return (new_class!(g, slot, hash), false)
  root_id = find(g, class_id)
  root_class = g.classes[IdKey(root_id)]
  # The e-node may be a parent of the e-class
  n_parents = length(root_class.parents)
  for c_id in v_children(n)
    n_parents += c_id == root_id
  end
  n_parents == 0 && return (new_class!(g, slot, hash), false)

  id = push!(g.uf)
  fill_slot!(g.memo, slot, hash, id)
  for c_id in v_children(n)
    push!(g.classes[IdKey(c_id)].parents, id)
  end
  union!(g.uf, root_id, id)
  push!(root_class.nodes.ids, id)
  # `rebuild!` finds the e-class in which the e-node is now
  push!(g.touched, id)
  g.clean = false
  (id, true)
end

"""
Make the last e-node of the memory of `g`, which is not in the hashcons and
belongs in its free `slot`, a new singleton e-class. The e-node gets the id of
the e-class.
"""
function new_class!(g::EGraph{ExpressionType,Analysis}, slot::Int, hash::Id)::Id where {ExpressionType,Analysis}
  id = push!(g.uf)
  nodes = g.nodes
  fill_slot!(g.memo, slot, hash, id)

  for c_id in v_children(nodes[id])
    push!(g.classes[IdKey(c_id)].parents, id)
  end

  eclass = EClass{Analysis}(id, ClassNodes(nodes, Id[id]), Id[], make(g, nodes[id]), UInt64(0))
  g.classes[IdKey(id)] = eclass
  # The e-class is not in `classes_by_op` until the e-graph is rebuilt
  push!(g.touched, id)
  g.clean = false
  modify!(g, eclass)

  return id
end

"""
Push an e-node with room for `arity` children on top of the stack `buffer`.
The e-node is valid until something else is pushed: `truncate!` the stack to
its previous length to release it.
"""
@inline function push_enode!(buffer::OptBuffer{Id}, flags::Id, signature::Id, head::Id, arity::Int)::VecExpr
  base = length(buffer)
  len = VECEXPR_META_LENGTH + arity
  resize!(buffer, base + len)
  mem = buffer.mem
  @inbounds begin
    mem[base + 1] = Id(0) # no hash yet
    mem[base + 2] = flags
    mem[base + 3] = signature
    mem[base + 4] = head
  end
  VecExpr(mem, base, len)
end


"""
Extend this function on your types to do preliminary
preprocessing of a symbolic term before adding it to
an EGraph. Most common preprocessing techniques are binarization
of n-ary terms and metadata stripping.
"""
function preprocess(e::Expr)
  cleanast(e)
end
preprocess(x) = x

"""
Recursively traverse an type satisfying the `TermInterface` and insert terms into an
[`EGraph`](@ref). If `e` has no children (has an arity of 0) then directly
insert the literal into the [`EGraph`](@ref).
"""
function addexpr!(g::EGraph, se)::Id
  se isa EClass && return se.id
  e = preprocess(se)

  # The e-nodes are built on a stack and copied by the e-graph when they are new
  scratch = g.scratch
  base = length(scratch)

  if !isexpr(e)
    id = add!(g, push_enode!(scratch, Id(0), Id(0), add_constant!(g, e), 0))
    truncate!(scratch, base)
    return id
  end

  args = iscall(e) ? arguments(e) : children(e)
  ar = length(args)
  h = iscall(e) ? operation(e) : head(e)
  head_id = add_constant!(g, h)
  # The signature is made of the quoted operation and of the arity
  quoted_h = maybe_quote_operation(h)
  signature = v_make_signature(quoted_h === h ? head_id : add_constant!(g, quoted_h), ar)
  flags = Id(VECEXPR_FLAG_ISTREE) | (iscall(e) ? Id(VECEXPR_FLAG_ISCALL) : Id(0))
  push_enode!(scratch, flags, signature, head_id, ar)
  for i in 1:ar
    child_id = addexpr!(g, args[i])
    # Adding the child may have moved the stack to a larger memory
    @inbounds scratch.mem[base + VECEXPR_META_LENGTH + i] = child_id
  end

  id = add!(g, VecExpr(scratch.mem, base, VECEXPR_META_LENGTH + ar))
  truncate!(scratch, base)
  id
end

"""
Given an [`EGraph`](@ref) and two e-class ids, merge the two corresponding e-classes.

This includes merging the analysis data of the e-classes.
"""
function Base.union!(
  g::EGraph{ExpressionType,AnalysisType},
  enode_id1::Id,
  enode_id2::Id,
)::Bool where {ExpressionType,AnalysisType}
  g.clean = false

  id_1 = find(g, enode_id1)
  id_2 = find(g, enode_id2)

  id_1 == id_2 && return false

  classes = g.classes
  eclass_1 = classes[IdKey(id_1)]
  eclass_2 = classes[IdKey(id_2)]
  # Make sure class 2 has fewer parents
  if length(eclass_1.parents) < length(eclass_2.parents)
    id_1, id_2 = id_2, id_1
    eclass_1, eclass_2 = eclass_2, eclass_1
  end

  union!(g.uf, id_1, id_2)
  push!(g.touched, id_1, id_2)
  delete!(classes, IdKey(id_2))

  append!(g.pending, eclass_2.parents)

  (merged_1, merged_2, new_data) = merge_analysis_data!(eclass_1, eclass_2)
  merged_1 && append!(g.analysis_pending, eclass_1.parents)
  merged_2 && append!(g.analysis_pending, eclass_2.parents)


  # update eclass_1
  append!(eclass_1.nodes.ids, eclass_2.nodes.ids)
  append!(eclass_1.parents, eclass_2.parents)
  eclass_1.data = new_data

  modify!(g, eclass_1)

  return true
end

"""
Returns whether all of `ids...` are the same e-class in `g`.
"""
function in_same_class(g::EGraph, ids::Id...)::Bool
  nids = length(ids)
  nids == 1 && return true

  first_id = find(g, ids[1])
  for i in 2:nids
    first_id == find(g, ids[i]) || return false
  end
  true
end


"""
    canonical_class(g::EGraph, id::Id)

The e-class with id `id`. Unlike `g[id]`, this does not look for the e-class
that `id` was merged into: `id` must be the id of an e-class of `g`, as are
all the ids found in the e-nodes of a rebuilt e-graph.
"""
@inline canonical_class(g::EGraph, id::Id) = g.classes[IdKey(id)]

"""
    all_have_literal(test, g::EGraph, n::VecExpr, children)::Bool

Does every e-class `n[i]`, for `i` in `children`, have a literal whose value
passes `test`? The e-graph must be rebuilt: the literals are the first e-nodes
of an e-class.
"""
function all_have_literal(test::F, g::EGraph, n::VecExpr, children::UnitRange{Int})::Bool where {F}
  for i in children
    found = false
    for node in canonical_class(g, n[i]).nodes
      iszero(v_signature(node)) || break
      if !v_isexpr(node) && test(get_constant(g, v_head(node)))
        found = true
        break
      end
    end
    found || return false
  end
  true
end

"The e-classes `n[i]`, for `i` in `children`, as a dynamic rule receives the binding of a segment variable."
segment_classes(g::EGraph{E,A}, n::VecExpr, children::UnitRange{Int}) where {E,A} =
  EClass{A}[canonical_class(g, n[i]) for i in children]

"The bit of `signature` in the mask of the signatures of an e-class (`EClass.signature_mask`)."
@inline signature_bit(signature::Id)::UInt64 = UInt64(1) << ((signature * 0x9e3779b97f4a7c15) >>> 58)

"Add `id` to the sorted vector `ids`, unless it is there."
function insert_sorted!(ids::Vector{Id}, id::Id)
  if isempty(ids) || last(ids) < id
    push!(ids, id)
  else
    i = searchsortedfirst(ids, id)
    @inbounds ids[i] == id || insert!(ids, i, id)
  end
  ids
end

"""
    rebuild_classes!(g::EGraph)

Restore the invariants of the e-classes that changed since the e-graph was
rebuilt (`g.touched`), after the pending unions were processed:

- an e-class holds every e-node once: the e-nodes that became equal to another
  one are dropped;
- the e-nodes of an e-class are sorted by signature, then by id, so that
  e-matching finds the e-nodes with a given operation without looking at the
  others ([`first_with_signature`](@ref));
- `g.classes_by_op` has the e-classes of every signature, sorted by id.

The e-nodes themselves are already canonical. The e-classes that did not
change are not visited.
"""
function rebuild_classes!(g::EGraph)
  touched = g.touched
  isempty(touched) && return
  classes = g.classes
  nodes = g.nodes

  # The e-classes that changed, each once and by increasing id
  any_merged = false
  for i in eachindex(touched)
    root_id = find(g, touched[i])
    any_merged |= root_id != touched[i]
    touched[i] = root_id
  end
  sort!(touched)
  unique!(touched)

  if any_merged
    # The e-classes that were merged into others leave the index
    for class_ids in values(g.classes_by_op)
      filter!(id -> haskey(classes, IdKey(id)), class_ids)
    end
  end

  for class_id in touched
    eclass = classes[IdKey(class_id)]
    ids = eclass.nodes.ids
    if length(ids) > 1
      filter!(id -> !isduplicate(nodes, id), ids)
      sort!(ids, by = id -> (v_signature(nodes[id]), id))
    end

    signature_mask = UInt64(0)
    for (i, id) in enumerate(ids)
      signature = v_signature(nodes[id])
      i > 1 && signature == v_signature(nodes[ids[i - 1]]) && continue
      signature_mask |= signature_bit(signature)
      insert_sorted!(get!(() -> Id[], g.classes_by_op, IdKey(signature)), class_id)
    end
    eclass.signature_mask = signature_mask
  end

  empty!(touched)
end

"""
    repair!(g::EGraph, id::Id)::Bool

Make e-node `id` canonical again after the e-classes of some of its children
were merged into others. The e-node is modified in place, and it moves in the
hashcons since its hash changes.

If the e-node became equal to another e-node, their e-classes are merged: this
is how equalities propagate upwards. The other e-node takes the place of this
one, which leaves the hashcons and is dropped from its e-class by
[`rebuild_classes!`](@ref). Returns `true` if two e-classes were merged.
"""
function repair!(g::EGraph, id::Id)::Bool
  nodes = g.nodes
  n = nodes[id]
  # Another e-node took the place of this one, and it is pending as well
  isduplicate(nodes, id) && return false
  # The hash in the e-node is the one it is in the hashcons with, unless a
  # program cleared it: then it is computed again, from the same words.
  hash = v_hash!(n)

  changed = false
  for i in v_children_range(n)
    child_id = @inbounds n[i]
    root_id = find(g, child_id)
    if root_id != child_id
      @inbounds n[i] = root_id
      changed = true
    end
  end
  changed || return false

  memo = g.memo
  delete!(memo, hash, id)
  v_unset_hash!(n)
  hash = v_hash!(n)
  (other_id, slot) = probe(memo, nodes, n, hash)
  if iszero(other_id)
    fill_slot!(memo, slot, hash, id)
    return false
  end

  nodes.duplicates[id] = true
  merged = union!(g, other_id, id)
  # The e-nodes were in the same e-class already: it has to drop this one
  merged || push!(g.touched, find(g, id))
  merged
end

function process_unions!(g::EGraph{ExpressionType,AnalysisType})::Int where {ExpressionType,AnalysisType}
  n_unions = 0
  nodes = g.nodes

  while !isempty(g.pending) || !isempty(g.analysis_pending)
    while !isempty(g.pending)
      n_unions += repair!(g, pop!(g.pending))
    end

    while !isempty(g.analysis_pending)
      node_id = pop!(g.analysis_pending)
      node = nodes[node_id]
      # The e-node that took the place of a duplicate is a parent of the same e-classes
      isduplicate(nodes, node_id) && continue
      eclass = g.classes[IdKey(find(g, node_id))]

      node_data = make(g, node)
      if !isnothing(node_data)
        if !isnothing(eclass.data)
          joined_data = join(eclass.data, node_data)

          if joined_data != eclass.data
            eclass.data = joined_data
            modify!(g, eclass)
            append!(g.analysis_pending, eclass.parents)
          end
        else
          eclass.data = node_data
          modify!(g, eclass)
          append!(g.analysis_pending, eclass.parents)
        end
      end
    end
  end
  n_unions
end

"""
Check the invariants of a rebuilt e-graph: the hashcons finds every e-node of
every e-class, e-nodes are canonical, no two e-nodes of the e-graph are equal,
the e-nodes of an e-class are sorted by signature and by id, and
`classes_by_op` has the e-classes of every signature.
"""
function check_memo(g::EGraph)::Bool
  n_nodes = 0
  classes_by_op = Dict{IdKey,Vector{Id}}()
  for (id, class) in g.classes
    @assert id.val == class.id
    node_ids = class.nodes.ids
    @assert issorted(node_ids, by = node_id -> (v_signature(g.nodes[node_id]), node_id)) "the e-nodes of e-class $(id.val) are not sorted"
    for node_id in node_ids
      n_nodes += 1
      node = g.nodes[node_id]
      @assert find(g, node_id) == id.val
      @assert all(child_id -> find(g, child_id) == child_id, v_children(node)) "e-node $node of e-class $(id.val) is not canonical"
      (found_id, _) = probe(g.memo, g.nodes, node, v_hash!(node))
      @assert found_id == node_id "e-node $node of e-class $(id.val) is equal to e-node $(found_id) of e-class $(find(g, found_id))"
      class_ids = get!(() -> Id[], classes_by_op, IdKey(v_signature(node)))
      (isempty(class_ids) || last(class_ids) != id.val) && push!(class_ids, id.val)
    end
  end
  @assert n_nodes == length(g.memo)
  @assert classes_by_op == g.classes_by_op "classes_by_op does not have the e-classes of every signature"

  true
end

function check_analysis(g)
  for (id, eclass) in g.classes
    isnothing(eclass.data) && continue
    pass = mapreduce(x -> make(g, x), (x, y) -> join(x, y), eclass)
    @assert eclass.data == pass
  end
  true
end

"""
This function restores invariants and executes
upwards merging in an [`EGraph`](@ref). See
the [egg paper](https://dl.acm.org/doi/pdf/10.1145/3434304)
for more details.
"""
function rebuild!(g::EGraph; should_check_memo = false, should_check_analysis = false)
  n_unions = process_unions!(g)
  rebuild_classes!(g)
  @assert !should_check_memo || check_memo(g)
  @assert !should_check_analysis || check_analysis(g)
  g.clean = true

  @debug "REBUILT" n_unions
end

# Thanks to Max Willsey and Yihong Zhang

"""
    lookup_pat(g::EGraph, p::Pat, ws::Workspace)::Id

Given a ground pattern, which is a pattern that has no pattern variables, find
the eclass id in the egraph that represents that ground pattern, or `0` if
there is none. `ws.constants` holds the ids in `g` of the constants of the rule
that `p` belongs to.
"""
function lookup_pat(g::EGraph, p::Pat, ws::Workspace)::Id
  constants = ws.constants
  if p.type === PAT_LITERAL
    return lookup(g, scratch_node!(ws, Id(0), Id(0), constants[p.head_slot], 0))
  end
  @assert p.type === PAT_EXPR && p.isground

  ids = ws.ids
  base = length(ids)
  for child in p.children
    id = lookup_pat(g, child, ws)
    if iszero(id)
      truncate!(ids, base)
      return id
    end
    push!(ids, id)
  end

  ar = length(p.children)
  head_id = constants[p.head_slot]
  name_id = constants[p.name_slot]
  n = scratch_node!(ws, pattern_flags(p), v_make_signature(name_id, ar), head_id, ar)
  for i in 1:ar
    @inbounds n[VECEXPR_META_LENGTH + i] = ids[base + i]
  end
  truncate!(ids, base)

  # The operation of the term can be the object or its name
  id = lookup(g, n)
  if iszero(id) && head_id != name_id
    v_set_head!(n, name_id)
    id = lookup(g, n)
  end
  id
end

