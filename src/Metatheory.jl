module Metatheory

using TermInterface: isexpr
using Reexport

@inline alwaystrue(x...) = true

function to_expr end

"""
  maybe_quote_operation(x)

Normalize pattern/e-node heads for hashing: callable and type objects become
`nameof`, other values are kept as-is.

Example:

```julia
maybe_quote_operation(sin) == :sin
maybe_quote_operation(sin::Function) == :sin
maybe_quote_operation(SomeType::Type) == :SomeType
maybe_quote_operation(SomeType::UnionAll) == :SomeType
maybe_quote_operation(SomeType::UnionAll) == :SomeType
```
"""
Base.@inline maybe_quote_operation(x::Union{Function,DataType,UnionAll}) = nameof(x)
Base.@inline maybe_quote_operation(x) = x

"""
    same_constant(a, b)

Decide if two constants (literals or operators of terms) are the same constant.
Constants are the same when they have the same type and are `isequal`, so `1`,
`1.0` and `true` are three different constants, like `0` and `false`.
"""
Base.@inline same_constant(a, b) = typeof(a) === typeof(b) && isequal(a, b)

include("docstrings.jl")

include("errors.jl")
export RuleError, InvalidRuleError, NotInvertibleError, UnsupportedRuleError

include("vecexpr.jl")
@reexport using .VecExprModule

include("optbuffer.jl")
export OptBuffer

include("workspace.jl")

const UNDEF_ID_VEC = Vector{Id}(undef, 0)

@reexport using TermInterface

"""
  @matchable struct Foo fields... end [HeadType]

Take a struct definition and automatically define `TermInterface` methods.
`iscall` of such type will default to `true`.
"""
macro matchable(expr)
  @assert expr.head == :struct
  name = expr.args[2]
  if name isa Expr
    name.head === :(<:) && (name = name.args[1])
    name isa Expr && name.head === :curly && (name = name.args[1])
  end
  fields = filter(x -> x isa Symbol || (x isa Expr && x.head == :(::)), expr.args[3].args)
  get_name(s::Symbol) = s
  get_name(e::Expr) = (@assert(e.head == :(::)); e.args[1])
  fields = map(get_name, fields)

  quote
    $expr
    TermInterface.isexpr(::$name) = true
    TermInterface.iscall(::$name) = true
    TermInterface.head(::$name) = $name
    TermInterface.operation(::$name) = $name
    TermInterface.children(x::$name) = getfield.((x,), ($(QuoteNode.(fields)...),))
    TermInterface.arguments(x::$name) = TermInterface.children(x)
    TermInterface.arity(x::$name) = $(length(fields))
    Base.length(x::$name) = $(length(fields) + 1)
  end |> esc
end
export @matchable

include("utils.jl")
export @timer


include("Patterns.jl")
@reexport using .Patterns

include("match_compiler.jl")
export match_compile


include("ematch_compiler.jl")
export ematch_compile

include("Rules.jl")
@reexport using .Rules

include("Syntax.jl")
@reexport using .Syntax
include("EGraphs/EGraphs.jl")
@reexport using .EGraphs

include("Library.jl")
export Library

include("Rewriters.jl")
using .Rewriters
export Rewriters

function rewrite(expr, theory; order = :outer)
  if order == :inner
    Fixpoint(Prewalk(Fixpoint(Chain(theory))))(expr)
  elseif order == :outer
    Fixpoint(Postwalk(Fixpoint(Chain(theory))))(expr)
  end
end
export rewrite


end # module
