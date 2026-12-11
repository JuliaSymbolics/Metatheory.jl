module Patterns

using Metatheory: alwaystrue, maybe_quote_operation, same_constant
using TermInterface

import Metatheory: to_expr

export Pat,
  PatternType,
  PAT_LITERAL,
  PAT_VARIABLE,
  PAT_SEGMENT,
  PAT_EXPR,
  pat_literal,
  pat_var,
  pat_expr,
  patvars,
  setdebrujin!,
  pat_empty

@enum PatternType PAT_LITERAL PAT_VARIABLE PAT_SEGMENT PAT_EXPR

"""
A pattern: the left or right hand side of a rule.

Patterns are plain data. They are created once, when a rule is defined, and are
never mutated while matching or rewriting, so a rule can be used from any number
of tasks at the same time.
"""
mutable struct Pat
  type::PatternType
  isground::Bool
  "true if any immediate child is PAT_SEGMENT (cached for hot-path instantiation check)"
  has_segment_children::Bool
  "For `PAT_EXPR`: is this a function call (`f(x)`) or another kind of expression (`x = y`)"
  iscall::Bool
  idx::Int
  predicate::Function
  head
  name
  children::Vector{Pat}
  """
  Position of `head` and `name` in the `constants` of the rule that owns the
  pattern (0 when the pattern does not belong to a rule). E-graphs number
  their constants independently, so a rule resolves its constants once per
  e-graph and patterns refer to them by position.
  """
  head_slot::Int
  name_slot::Int
end


pat_literal(val)::Pat = Pat(PAT_LITERAL, true, false, false, -1, alwaystrue, val, val, Pat[], 0, 0)

pat_var(type::PatternType, var::Symbol, idx::Int, predicate::Function) =
  Pat(type, false, false, false, idx, predicate, var, var, Pat[], 0, 0)
pat_var(type::PatternType, var::Symbol, idx::Int) = pat_var(type, var, idx, alwaystrue)
pat_var(type::PatternType, var::Symbol) = pat_var(type, var, -1)


function pat_expr(iscall::Bool, op, qop, args::Vector{Pat})
  has_segs = any(x -> x.type === PAT_SEGMENT, args)
  # A term whose operation is a pattern variable is not ground
  isground = !(op isa Pat) && all(x -> x.isground, args)
  Pat(PAT_EXPR, isground, has_segs, iscall, -1, alwaystrue, op, qop, args, 0, 0)
end

pat_expr(iscall, op, args::Vector{Pat}) = pat_expr(iscall, op, maybe_quote_operation(op), args)

pat_empty() = Pat(PAT_EXPR, true, false, false, -1, alwaystrue, nothing, nothing, Pat[], 0, 0)

"""
Return `true` if a pattern variable named `name` appears as a segment (PAT_SEGMENT) in `p`.
"""
function is_segment_patvar(p::Pat, name::Symbol)::Bool
  if p.type === PAT_SEGMENT && p.name === name
    return true
  elseif p.type === PAT_EXPR
    p.head isa Pat && is_segment_patvar(p.head, name) && return true
    for child in p.children
      is_segment_patvar(child, name) && return true
    end
  end
  false
end

function Base.:(==)(a::Pat, b::Pat)
  a.type === b.type || return false

  if a.type === PAT_LITERAL
    same_constant(a.head, b.head)
  elseif a.type === PAT_VARIABLE || a.type === PAT_SEGMENT
    a.name === b.name && a.idx === b.idx
  else
    a.iscall === b.iscall &&
      isequal(a.head, b.head) &&
      isequal(a.name, b.name) &&
      length(a.children) == length(b.children) &&
      all(a.children .== b.children)
  end
end

# Consistent with `==`: the predicate of a variable is not part of its identity.
Base.hash(p::Pat, h::UInt) = hash(p.type, hash(p.head, hash(p.name, hash(p.idx, hash(p.iscall, hash(p.children, h))))))

TermInterface.arity(p::Pat) = p.type === PAT_EXPR ? length(p.children) : 0
TermInterface.isexpr(p::Pat) = p.type === PAT_EXPR
TermInterface.head(p::Pat) = p.head
TermInterface.operation(p::Pat) = p.head
TermInterface.children(p::Pat) = p.children
TermInterface.arguments(p::Pat) = p.children
TermInterface.iscall(p::Pat) = p.iscall

function TermInterface.maketerm(::Type{Pat}, operation, arguments, metadata)
  iscall = isnothing(metadata) ? true : metadata.iscall
  pat_expr(iscall, operation, arguments...)
end


"""
Collects pattern variables appearing in a pattern into a vector of symbols
"""
function patvars!(p::Pat, s::Vector{Symbol})
  if p.type === PAT_VARIABLE || p.type === PAT_SEGMENT
    push!(s, p.name)
  elseif p.type === PAT_EXPR
    p.head isa Pat && patvars!(operation(p), s)
    for pp in arguments(p)
      patvars!(pp, s)
    end
  end
  s
end
patvars(p::Pat) = unique!(patvars!(p, Symbol[]))



function setdebrujin!(p::Pat, pvars::Vector{Symbol})
  if p.type === PAT_EXPR
    p.head isa Pat && setdebrujin!(p.head, pvars)
    for pp in p.children
      setdebrujin!(pp, pvars)
    end
  elseif p.type === PAT_VARIABLE || p.type === PAT_SEGMENT
    p.idx = findfirst((==)(p.name), pvars)
  end
end

"""
    index_constants!(p::Pat, constants::Vector{Any})

Collect the constants of pattern `p` (operators and literals) into `constants`,
without duplicates, and record in every pattern node where its constants are.
"""
function index_constants!(p::Pat, constants::Vector{Any})
  if p.type === PAT_LITERAL
    p.head_slot = p.name_slot = constant_slot!(constants, p.head)
  elseif p.type === PAT_EXPR
    if p.head isa Pat
      index_constants!(p.head, constants)
    else
      p.head_slot = constant_slot!(constants, p.head)
      p.name_slot = constant_slot!(constants, p.name)
    end
    for child in p.children
      index_constants!(child, constants)
    end
  end
  p
end

function constant_slot!(constants::Vector{Any}, c)::Int
  for i in eachindex(constants)
    same_constant(constants[i], c) && return i
  end
  push!(constants, c)
  length(constants)
end

"""
    unify_patvars!(patterns::Pat...)

A pattern variable that occurs several times is bound once and then compared
for equality, so all its occurrences, in all of `patterns`, must agree:

- A variable is a slot (`~x`) or a segment (`~~x`, `~x...`) wherever it is
  written: a slot matches one term and a segment a sequence of terms, so writing
  a variable both ways is an `ArgumentError`.
- Every occurrence gets the predicates written on any of them: they must all
  hold. Two type predicates are combined by intersecting the types, two
  predicate functions by [`AllPredicates`](@ref). A type and a function on the
  same variable are rejected.

The two sides of a `-->`, `==` or `!=` rule are unified together: the
predicates of the rule hold whichever side they are written on and whichever
side is matched.
"""
function unify_patvars!(patterns::Pat...)
  kinds = Dict{Symbol,PatternType}()
  predicates = Dict{Symbol,Function}()
  for p in patterns
    collect_patvars!(kinds, predicates, p)
  end
  isempty(predicates) && return
  for p in patterns
    apply_predicates!(predicates, p)
  end
end

function collect_patvars!(kinds::Dict{Symbol,PatternType}, predicates::Dict{Symbol,Function}, p::Pat)
  if p.type === PAT_VARIABLE || p.type === PAT_SEGMENT
    get!(kinds, p.name, p.type) === p.type || throw(
      ArgumentError(
        "pattern variable `$(p.name)` is written both as a slot, `~$(p.name)`, and as a segment, `~~$(p.name)`: \
         a slot matches one term and a segment a sequence of terms, write it one way. \
         To use the terms of the segment as one argument, wrap them in a term, as in `[~~$(p.name)]`: \
         `~~$(p.name)` alone splices them.",
      ),
    )
    p.predicate === alwaystrue && return
    predicates[p.name] = haskey(predicates, p.name) ? both_predicates(p.name, predicates[p.name], p.predicate) : p.predicate
  elseif p.type === PAT_EXPR
    p.head isa Pat && collect_patvars!(kinds, predicates, p.head)
    for child in p.children
      collect_patvars!(kinds, predicates, child)
    end
  end
end

function apply_predicates!(predicates::Dict{Symbol,Function}, p::Pat)
  if p.type === PAT_VARIABLE || p.type === PAT_SEGMENT
    p.predicate = get(predicates, p.name, alwaystrue)
  elseif p.type === PAT_EXPR
    p.head isa Pat && apply_predicates!(predicates, p.head)
    for child in p.children
      apply_predicates!(predicates, child)
    end
  end
end

const TypePredicate = Base.Fix2{typeof(isa),<:Type}

"""
    AllPredicates(predicates::Tuple)

The predicate of a pattern variable that was given several predicate
functions: it holds when all of them hold. It is called as each of them is:
with the matched term in classical rewriting, with the e-graph and the
e-class in e-graphs.
"""
struct AllPredicates{P<:Tuple} <: Function
  predicates::P
end

(p::AllPredicates)(args...) = all_hold(p.predicates, args...)

all_hold(::Tuple{}, args...) = true
all_hold(predicates::Tuple, args...) = first(predicates)(args...) && all_hold(Base.tail(predicates), args...)

predicate_functions(p::AllPredicates) = p.predicates
predicate_functions(p::Function) = (p,)

function both_predicates(name::Symbol, a::Function, b::Function)
  a === b && return a
  if a isa TypePredicate && b isa TypePredicate
    type = typeintersect(a.x, b.x)
    type === Union{} && throw(ArgumentError("pattern variable `$name` has the types `$(a.x)` and `$(b.x)`, \
                                             which have no value in common: the rule could never match."))
    return Base.Fix2(isa, type)
  end
  if a isa TypePredicate || b isa TypePredicate
    throw(ArgumentError("pattern variable `$name` has a type, `$(predicate_name(a isa TypePredicate ? a : b))`, \
                         and a predicate function, `$(predicate_name(a isa TypePredicate ? b : a))`. \
                         In e-graphs a variable with a type is bound to a literal of the type, \
                         and one with a function to an e-class: use one of them."))
  end
  functions = Any[predicate_functions(a)...]
  for f in predicate_functions(b)
    any(g -> g === f, functions) || push!(functions, f)
  end
  AllPredicates(Tuple(functions))
end

predicate_name(p::Function) = p isa TypePredicate ? p.x : p
predicate_name(p::AllPredicates) = foldr((a, b) -> Expr(:&&, a, b), map(predicate_name, p.predicates))

function _wrap_predicate(p::Pat)
  p.predicate === alwaystrue && return p.name
  Expr(:(::), p.name, predicate_name(p.predicate))
end

function to_expr(p::Pat)
  if p.type === PAT_LITERAL
    p.head
  elseif p.type === PAT_VARIABLE
    Expr(:call, :~, _wrap_predicate(p))
  elseif p.type === PAT_SEGMENT
    Expr(:..., Expr(:call, :~, _wrap_predicate(p)))
  elseif p.type === PAT_EXPR
    if iscall(p)
      maketerm(Expr, :call, [p.name; to_expr.(p.children)], nothing)
    else
      maketerm(Expr, operation(p), to_expr.(p.children), nothing)
    end
  end
end


Base.show(io::IO, p::Pat) = print(io, to_expr(p))


end
