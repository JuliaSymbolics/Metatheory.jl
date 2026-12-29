using Metatheory, Test, TermInterface

"A term whose operation is a Julia object, not a name"
struct CallTerm
  op::Any
  args::Vector{Any}
end
call(op, args...) = CallTerm(op, collect(Any, args))
Base.:(==)(a::CallTerm, b::CallTerm) = isequal(a.op, b.op) && a.args == b.args
TermInterface.isexpr(::CallTerm) = true
TermInterface.iscall(::CallTerm) = true
TermInterface.head(t::CallTerm) = t.op
TermInterface.operation(t::CallTerm) = t.op
TermInterface.children(t::CallTerm) = t.args
TermInterface.arguments(t::CallTerm) = t.args
TermInterface.maketerm(::Type{CallTerm}, op, args, metadata) = CallTerm(op, collect(Any, args))

module OtherModule
sin(x) = x
end

const also_sin = sin

"Saturates an e-graph of `term` with `rule`."
function saturated(rule, term; timeout = 3)
  g = EGraph(term)
  saturate!(g, [rule], SaturationParams(; timeout, timer = false, check_memo = true))
  g
end

isseen(g, term = nothing) = in_same_class(g, isnothing(term) ? g.root : addexpr!(g, term), addexpr!(g, :seen))

# https://github.com/JuliaSymbolics/Metatheory.jl/issues/319
@testset "An operation is matched as an object, or as it is spelled in the rule" begin
  object, name, qualified = Expr(:call, sin, 1), :(sin(1)), :(Base.sin(1))
  same_name = Expr(:call, OtherModule.sin, 1)
  unqualified_rules = [@rule(sin(~x) --> :seen), @rule(sin(1) --> :seen), @rule(sin(~~x) --> :seen)]
  qualified_rules = [@rule(Base.sin(~x) --> :seen), @rule(Base.sin(1) --> :seen), @rule(Base.sin(~~x) --> :seen)]
  alias_rules = [@rule(also_sin(~x) --> :seen), @rule(also_sin(1) --> :seen), @rule(also_sin(~~x) --> :seen)]
  for (rules, matched) in (
    unqualified_rules => (object, name, call(sin, 1)),
    qualified_rules => (object, qualified, call(sin, 1)),
    alias_rules => (object, :(also_sin(1)), call(sin, 1)),
  )
    for rule in rules, term in (object, name, qualified, same_name, :(also_sin(1)), call(sin, 1), call(OtherModule.sin, 1))
      @test isseen(saturated(rule, term)) == (term in matched)
      @test (rule(term) == :seen) == (term in matched)
    end
  end

  # `÷` and `≤` are the functions `div` and `<=`
  @test isseen(saturated(@rule(~x ÷ ~y --> :seen), Expr(:call, div, 6, 3)))
  @test isseen(saturated(@rule(~x ≤ ~y --> :seen), Expr(:call, <=, 6, 3)))
  @test isseen(saturated(@rule(Base.sin(Base.cos(~x)) --> :seen), call(sin, call(cos, 1))))
end

@testset "Both spellings of an operation are matched in one e-graph" begin
  terms = (Expr(:call, sin, 1), :(Base.sin(2)))
  for rule in (@rule(Base.sin(~x) --> :seen), @rule(Base.sin(~~x) --> :seen))
    g = saturated(rule, Expr(:call, :k, terms...))
    @test all(term -> isseen(g, term), terms)
  end
end

@testset "A rule builds the same e-node as adding the term" begin
  for (rule, term) in (
    @rule(f(~x) --> sin(~x)) => call(sin, 1),
    @rule(f(~x) --> Base.sin(~x)) => call(sin, 1),
    @rule(f(~x) --> also_sin(~x)) => call(sin, 1),
    @rule(f(~x) --> ~x ÷ ~x) => call(div, 1, 1),
  )
    g = saturated(rule, call(:f, 1))
    n_enodes = length(g.memo)
    @test in_same_class(g, g.root, addexpr!(g, term))
    @test length(g.memo) == n_enodes
  end

  g = saturated(@rule(f(~x) --> Base.sin(~x)), :(f(1)))
  @test in_same_class(g, g.root, addexpr!(g, :(Base.sin(1))))
end

@testset "An anti-rule finds the other side with either spelling" begin
  for sin_term in (Expr(:call, sin, 1), :(Base.sin(1)))
    g = EGraph(Expr(:call, :k, :(f(1)), sin_term))
    rule = @rule f(~x) != Base.sin(~x)
    @test saturate!(g, [rule]).reason === :saturated
    union!(g, addexpr!(g, :(f(1))), addexpr!(g, sin_term))
    @test saturate!(g, [rule]).reason === :contradiction
  end
end
