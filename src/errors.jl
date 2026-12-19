"""
    RuleError <: Exception

The supertype of the errors about a rule, or a pattern of [`@capture`](@ref):

- [`InvalidRuleError`](@ref): the rule cannot be defined.
- [`NotInvertibleError`](@ref): `inv` cannot invert the rule.
- [`UnsupportedRuleError`](@ref): e-graphs cannot use the rule, which still
  works in classical rewriting.

`e.rule` is the text of the rule (empty when unknown), `e.source` the line
that defines it (`nothing` when unknown), and `e.msg` what is wrong.
"""
abstract type RuleError <: Exception end

"""
    InvalidRuleError(rule::String, source::Union{Nothing,LineNumberNode}, msg::String)
    InvalidRuleError(msg)

The error thrown when `@rule`, `@theory` or `@capture` cannot define a rule or
pattern. See [`RuleError`](@ref).
"""
struct InvalidRuleError <: RuleError
  rule::String
  source::Union{Nothing,LineNumberNode}
  msg::String
end

"""
    NotInvertibleError(rule::String, source::Union{Nothing,LineNumberNode}, msg::String)

The error thrown by `inv(rule)` when the rule cannot be inverted: it is dynamic
(`=>`), or its right-hand side cannot be matched. See [`isinvertible`](@ref) and
[`RuleError`](@ref).
"""
struct NotInvertibleError <: RuleError
  rule::String
  source::Union{Nothing,LineNumberNode}
  msg::String
end

"""
    UnsupportedRuleError(rule::String, source::Union{Nothing,LineNumberNode}, msg::String)
    UnsupportedRuleError(msg)

The error thrown when e-graphs cannot use a rule, which still works in classical
rewriting. `saturate!` and `EGraphs.ematch` throw it before they change the
e-graph. See [`RuleError`](@ref).
"""
struct UnsupportedRuleError <: RuleError
  rule::String
  source::Union{Nothing,LineNumberNode}
  msg::String
end

InvalidRuleError(msg::AbstractString) = InvalidRuleError("", nothing, msg)
UnsupportedRuleError(msg::AbstractString) = UnsupportedRuleError("", nothing, msg)

function Base.showerror(io::IO, e::RuleError)
  print(io, nameof(typeof(e)), ": ")
  isempty(e.rule) || print(io, "in `", e.rule, "`")
  if !isnothing(e.source)
    print(io, isempty(e.rule) ? "at " : " at ", something(e.source.file, :none), ":", e.source.line)
  end
  (isempty(e.rule) && isnothing(e.source)) || print(io, ": ")
  print(io, e.msg)
end
