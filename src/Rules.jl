module Rules

using TermInterface
using Metatheory.Patterns
using Metatheory.Patterns: to_expr, renumbered, same_rule_pattern, hash_rule_pattern, is_segment_patvar
import Metatheory: NotInvertibleError, UnsupportedRuleError

export RewriteRule,
  DirectedRule,
  EqualityRule,
  UnequalRule,
  DynamicRule,
  -->,
  is_bidirectional,
  isinvertible,
  Theory,
  direct,
  direct_left_to_right,
  direct_right_to_left

"""
Rules in Metatheory can be defined with the `@rule` macro.

Rules defined as with the --> are
called *directed rewrite* rules. Application of a *directed rewrite* rule
is a replacement of the `left` pattern with
the `right` substitution, with the correct instantiation
of pattern variables.

```julia
@rule ~a * ~b --> ~b * ~a
```

An *equational rule* is a symbolic substitution rule with operator `==` that
can be rewritten bidirectionally. Therefore, it can only be used
with the EGraphs backend.

```julia
@rule ~a * ~b == ~b * ~a
```

Rules defined with the `!=` act as  *anti*-rules for checking contradictions in e-graph
rewriting. If two terms, corresponding to the left and right hand side of an
*anti-rule* are found in an `EGraph`, saturation is halted immediately.

```julia
!a != a
````

Rules defined with the `=>` operator are
called *dynamic rules*. Dynamic rules behave like anonymous functions.
Instead of a symbolic substitution, the right hand of
a dynamic `=>` rule is evaluated during rewriting:
matched values are bound to pattern variables as in a
regular function call. This allows for dynamic computation
of right hand sides.

```julia
@rule ~a::Number * ~b::Number => ~a*~b
```
"""
Base.@kwdef struct RewriteRule{Op<:Function}
  name::String = ""
  op::Op
  left::Pat
  right::Pat
  right_fun::Function
  patvars::Vector{Symbol}
  ematcher_left!::Function
  ematcher_right!::Union{Nothing,Function} = nothing
  matcher_left::Function
  matcher_right::Union{Nothing,Function} = nothing
  """
  The two sides of the rule read from right to left: `inverse_left` is `right`
  and `inverse_right` is `left`, with the pattern variables numbered by their
  first occurrence in `right`. `ematcher_right!` and `matcher_right` match
  `inverse_left`, and a match of `ematcher_right!` instantiates
  `inverse_right`. `inv` swaps them with `left` and `right`, so the inverse of a
  rule is numbered as if it were written swapped. Empty when the right-hand side
  is not matched.
  """
  inverse_left::Pat = pat_empty()
  inverse_right::Pat = pat_empty()
  lhs_original = nothing
  rhs_original = nothing
  "true when any patvar in this rule is a segment variable (~~x)"
  has_segments::Bool = false
  "bit i is set when patvars[i] is a segment variable; used by instantiate_enode!"
  segment_patvars::BitVector = BitVector()
  """
  The operators and literals mentioned by the patterns of the rule.
  An e-graph resolves them to its own constant ids once per saturation.
  """
  constants::Vector{Any} = Any[]
  "The line that defines the rule, if it is known."
  source::Union{Nothing,LineNumberNode} = nothing
end

function --> end
const DirectedRule = RewriteRule{typeof(-->)}
const EqualityRule = RewriteRule{typeof(==)}
const UnequalRule = RewriteRule{typeof(!=)}
# FIXME => is not a function we have to use |>
const DynamicRule = RewriteRule{typeof(|>)}


is_bidirectional(r::RewriteRule) = r.op in (==, !=)

"""
    isinvertible(r::RewriteRule)::Bool

Return `true` if `inv(r)` can invert `r`. `==` and `!=` rules are invertible.
A `-->` rule is invertible when its right-hand side can be matched: every
pattern variable of its left-hand side appears on it, and it is a term, not a
segment variable. A dynamic rule (`=>`) is not invertible.
"""
isinvertible(r::RewriteRule) = !isnothing(r.matcher_right)

"""
    inversion_problem(left::Pat, right::Pat)::Union{Nothing,String}

Return why a rule with sides `left` and `right` cannot be inverted, or `nothing`
if it can. `@rule` compiles the matchers of the right-hand side only when it can.
"""
function inversion_problem(left::Pat, right::Pat)::Union{Nothing,String}
  if right.type === PAT_SEGMENT
    return "its right-hand side is the segment variable `~~$(right.name)`, which matches a sequence of terms, not a term"
  end
  unbound = setdiff(patvars(left), patvars(right))
  isempty(unbound) ||
    return "pattern variable(s) $(join(unbound, ", ")) of its left-hand side do not appear on its right-hand side: the inverse could not build them"
  nothing
end

"""
    ==(a::RewriteRule, b::RewriteRule)

Return `true` if `a` and `b` have the same operator and the same sides, up to
the names of their pattern variables: a variable is compared by its de Bruijn
index, the position of its first occurrence. Its kind and predicates must be the
same. The inverse of a rule is equal to the rule written swapped. The name of a
rule is not compared. The right-hand side of a dynamic rule (`=>`) is code that
can capture values and refer to globals, so its function is compared with
`===`: two dynamic rules are equal when they come from the same `@rule` with
the same captured values.
"""
Base.:(==)(a::RewriteRule{Op}, b::RewriteRule{Op}) where {Op<:Function} =
  same_rule_pattern(a.left, b.left) && same_rule_pattern(a.right, b.right)
Base.:(==)(a::DynamicRule, b::DynamicRule) = same_rule_pattern(a.left, b.left) && a.right_fun === b.right_fun
# Rules with different operators
Base.:(==)(::RewriteRule, ::RewriteRule) = false

Base.hash(r::RewriteRule, h::UInt) = hash_rule_pattern(r.right, hash_rule_pattern(r.left, hash(r.op, h)))
Base.hash(r::DynamicRule, h::UInt) = hash(r.right_fun, hash_rule_pattern(r.left, hash(r.op, h)))

function show_rule(io::IO, r::RewriteRule)
  is_dynamic = r.op == (|>)
  print(io, r.left)
  print(io, " ")
  print(io, is_dynamic ? :(=>) : String(nameof(r.op)))
  print(io, " ")
  print(io, is_dynamic ? r.rhs_original : r.right)
end

function Base.show(io::IO, r::RewriteRule)
  show_rule(io, r)
  isempty(r.name) || print(io, "\t#= $(r.name) =#")
end

NotInvertibleError(r::RewriteRule, msg::AbstractString) = NotInvertibleError(sprint(show_rule, r), r.source, msg)
UnsupportedRuleError(r::RewriteRule, msg::AbstractString) = UnsupportedRuleError(sprint(show_rule, r), r.source, msg)


(r::DirectedRule)(term) = r.matcher_left(term, (bindings...) -> instantiate(term, r.right, bindings))
(r::DynamicRule)(term) = r.matcher_left(term, (bindings...) -> r.right_fun(term, nothing, bindings...))

# ---------------------
# Theories


"""
A theory is a collection of rewrite rules. Any `AbstractVector` of rules indexed
from 1 can be used where a theory is expected; `Theory` is the type built by `@theory`.
"""
const Theory = Vector{RewriteRule}

# struct Theory
#   name::String
#   rules::Vector{RewriteRule}
# end

# ---------------------
# Instantiation

function instantiate(left, pat::Pat, bindings)
  if pat.type === PAT_EXPR
    ntail = []
    for parg in pat.children
      instantiate_arg!(ntail, left, parg, bindings)
    end
    maketerm(typeof(left), instantiate_operation(pat, pat.head, bindings), ntail, nothing)
  elseif pat.type === PAT_LITERAL
    pat.head
  elseif pat.type === PAT_VARIABLE || pat.type === PAT_SEGMENT
    bindings[pat.idx]
  end
end

"The operation of the term that `pat` builds: `op`, or what its pattern variable is bound to."
instantiate_operation(pat::Pat, op, bindings) = pat.head isa Pat ? bindings[pat.head.idx] : op

function instantiate_arg!(acc, left, pat::Pat, bindings)
  if pat.type === PAT_SEGMENT
    append!(acc, instantiate(left, pat, bindings))
  else
    push!(acc, instantiate(left, pat, bindings))
  end
end

function instantiate(left::Expr, pat::Pat, bindings)
  if pat.type === PAT_EXPR
    ntail = []
    if iscall(pat)
      for parg in pat.children
        instantiate_arg!(ntail, left, parg, bindings)
      end
      maketerm(Expr, :call, pushfirst!(ntail, instantiate_operation(pat, pat.name, bindings)), nothing)
    else
      for parg in children(pat)
        instantiate_arg!(ntail, left, parg, bindings)
      end
      maketerm(Expr, pat.head, ntail, nothing)
    end
  elseif pat.type === PAT_LITERAL
    pat.head
  elseif pat.type === PAT_VARIABLE || pat.type === PAT_SEGMENT
    bindings[pat.idx]
  end
end

"""
    inv(r::RewriteRule)

Return the rule `r` with its sides swapped, numbered and compiled as if it were
written swapped: `inv(@rule f(~x, ~y) --> g(~y, ~x)) == @rule g(~y, ~x) --> f(~x, ~y)`,
and `inv(inv(r)) == r`. Throw a [`NotInvertibleError`](@ref) unless
[`isinvertible(r)`](@ref isinvertible).
"""
function Base.inv(r::RewriteRule)
  isinvertible(r) ||
    throw(NotInvertibleError(r, something(inversion_problem(r.left, r.right), "its right-hand side has no matcher")))
  left = r.inverse_left
  pvars = patvars(left)
  segment_patvars = BitVector([is_segment_patvar(left, name) for name in pvars])
  RewriteRule(
    name = r.name,
    op = r.op,
    left = left,
    right = r.inverse_right,
    right_fun = r.right_fun,
    patvars = pvars,
    ematcher_left! = r.ematcher_right!,
    ematcher_right! = r.ematcher_left!,
    matcher_left = r.matcher_right,
    matcher_right = r.matcher_left,
    inverse_left = r.left,
    inverse_right = r.right,
    lhs_original = r.rhs_original,
    rhs_original = r.lhs_original,
    has_segments = r.has_segments,
    segment_patvars = segment_patvars,
    constants = r.constants,
    source = r.source,
  )
end

Base.inv(r::DynamicRule) =
  throw(NotInvertibleError(r, "a dynamic rule (`=>`) has code on its right-hand side, not a pattern to match"))

"""
Turns an EqualityRule into a DirectedRule. For example,

```julia
direct(@rule f(~x) == g(~x)) == f(~x) --> g(~x)
```
"""
function direct(r::EqualityRule)
  RewriteRule(
    name = r.name,
    op = (-->),
    left = r.left,
    right = r.right,
    right_fun = r.right_fun,
    patvars = r.patvars,
    ematcher_left! = r.ematcher_left!,
    ematcher_right! = r.ematcher_right!,
    matcher_left = r.matcher_left,
    matcher_right = r.matcher_right,
    inverse_left = r.inverse_left,
    inverse_right = r.inverse_right,
    lhs_original = r.lhs_original,
    rhs_original = r.rhs_original,
    has_segments = r.has_segments,
    segment_patvars = r.segment_patvars,
    constants = r.constants,
    source = r.source,
  )
end

"""
Turns an EqualityRule into a DirectedRule, but right to left. For example,

```julia
direct(@rule f(~x) == g(~x)) == g(~x) --> f(~x)
```
"""
direct_right_to_left(r::EqualityRule) = inv(direct(r))
direct_left_to_right(r::EqualityRule) = direct(r)

end
