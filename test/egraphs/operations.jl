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
  terms = (Expr(:call, sin, 1), :(Base.sin(1)))
  for rule in (@rule(Base.sin(~x) --> :seen), @rule(Base.sin(~~x) --> :seen), @rule(Base.sin(1) --> :seen))
    g = saturated(rule, Expr(:call, :k, terms...))
    @test all(term -> isseen(g, term), terms)
  end

  # The term without pattern variables is a part of the pattern
  nested = map(term -> :(h($term, 2)), terms)
  for rule in (
    @rule(h(Base.sin(1), 2) --> :seen),
    @rule(h(Base.sin(1), ~x) --> :seen),
    @rule(h(Base.sin(1), ~~xs) --> :seen),
  )
    g = saturated(rule, Expr(:call, :k, nested...))
    @test all(term -> isseen(g, term), nested)
  end
end

@testset "Both spellings of an operation are matched in one e-class" begin
  terms = [
    Expr(:call, sin, 1), :(before(1)), :(Base.sin(1)), :(between(1)), Expr(:call, sin, 1, 2), :(Base.sin(1, 2)),
    :(Base.sin()), :a, :(after(1, 2)), Expr(:call, OtherModule.sin, 1),
  ]
  # The e-nodes of an e-class are sorted by the order in which the operations were added
  for order in (terms, reverse(terms)), shift in eachindex(terms)
    g = EGraph(:start)
    foreach(term -> union!(g, g.root, addexpr!(g, term)), circshift(order, shift))
    n_matches(rule) = EGraphs.ematch(g, rule, g.root)
    @test n_matches(@rule(Base.sin(~x) --> ~x)) == 2
    @test n_matches(@rule(Base.sin(1) --> 1)) == 2
    @test n_matches(@rule(Base.sin(~x, ~y) --> ~x)) == 2
    @test n_matches(@rule(Base.sin(~x, ~y, ~z) --> ~x)) == 0
    @test n_matches(@rule(Base.sin(~~xs) --> k(~~xs))) == 5
    @test n_matches(@rule(Base.sin(~x, ~~xs) --> ~x)) == 4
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

# https://github.com/JuliaSymbolics/Metatheory.jl/issues/322
# A pattern variable as the operation of a term, as in `(~f)(~x)`.

"Does saturating an e-graph of `term` with `rule` make it equal to `expected`, without building other e-nodes for it?"
function rewrites(rule, term, expected)
  g = saturated(rule, term)
  n_enodes = length(g.memo)
  in_same_class(g, g.root, addexpr!(g, expected)) && length(g.memo) == n_enodes
end

"Does `rule` match nothing in an e-graph of `term`?"
matches_nothing(rule, term) = length(saturated(rule, term).memo) == length(EGraph(term).memo)

@testset "An operation variable on both sides" begin
  apply_rule = @rule apply(~f, ~x) --> (~f)(~x)
  @test rewrites(apply_rule, :(apply(sin, a)), :(sin(a)))
  @test rewrites(inv(apply_rule), :(sin(a)), :(apply(sin, a)))
  @test rewrites(@rule(apply(~f, ~x) == (~f)(~x)), :(apply(sin, a)), :(sin(a)))
  @test rewrites(@rule(apply(~f, ~x) == (~f)(~x)), :(sin(a)), :(apply(sin, a)))
  @test rewrites(@rule((~f)(~x) --> (~f)(~x, ~x)), :(sin(1)), :(sin(1, 1)))
  @test rewrites(@rule((~f)((~h)(~x)) --> (~h)((~f)(~x))), :(sin(cos(1))), :(cos(sin(1))))
  @test rewrites(@rule((~f)() --> k(~f)), :(foo()), :(k(foo)))
  @test rewrites(@rule((~f)(~~xs) --> k(~f, ~~xs)), :(foo(a, b)), :(k(foo, a, b)))
  @test rewrites(@rule(g(~~ys, (~h)(~x)) --> (~h)(~~ys)), :(g(b, c, sin(1))), :(sin(b, c)))
  # The operation is a term
  @test rewrites(@rule((~f)(~x) --> (~f)(~x, ~x)), :(Base.sin(1)), :(Base.sin(1, 1)))
  @test rewrites(@rule((~f)(~x) --> apply(~f, ~x)), :(Base.sin(1)), :(apply(Base.sin, 1)))
end

@testset "An operation variable only matches calls with the same number of arguments" begin
  @test rewrites(@rule((~f)(~x) --> h(~x)), :(sin(1)), :(h(1)))
  @test rewrites(@rule(g((~h)(~x)) --> k(~x)), :(g(sin(1))), :(k(1)))
  for term in (:a, :(foo(1, 2)), :([a]), :(foo()))
    @test matches_nothing(@rule((~f)(~x) --> h(~x)), term)
  end
  @test matches_nothing(@rule((~f)(~x, ~~xs) --> h(~x)), :(foo()))
  @test matches_nothing(@rule(g((~h)(~x)) --> k(~x)), :(g(a)))
end

@testset "Several occurrences of an operation variable" begin
  twice = @rule (~f)((~f)(~x)) --> (~f)(~x)
  @test rewrites(twice, :(sin(sin(1))), :(sin(1)))
  @test !rewrites(twice, :(sin(cos(1))), :(sin(1)))
  @test rewrites(@rule((~f)(~f) --> k(~f)), :(sin(sin)), :(k(sin)))
  @test matches_nothing(@rule((~f)(~f) --> k(~f)), :(sin(cos)))
  # An argument is an e-class, and the operation is a constant
  for (rule, term, mismatch) in (
    @rule(p(~f, (~f)(~x)) --> k(~x)) => (:(p(sin, sin(1))), :(p(cos, sin(1)))),
    @rule(p((~f)(~x), ~f) --> k(~x)) => (:(p(sin(1), sin)), :(p(sin(1), cos))),
  ) .|> ((rule, terms),) -> (rule, terms...)
    @test rewrites(rule, term, :(k(1)))
    @test matches_nothing(rule, mismatch)
    @test matches_nothing(rule, :(p(sin(1), sin(1))))
  end
end

@testset "An operation variable is bound to every literal of the e-class of an argument" begin
  names = @rule :s1 --> :s2
  apply_rule = @rule apply(~f, ~x) --> (~f)(~x)
  g = EGraph(:(apply(s1, a)))
  saturate!(g, [names, apply_rule])
  @test in_same_class(g, g.root, addexpr!(g, :(s1(a))), addexpr!(g, :(s2(a))))

  # Bound first by the operation or by the argument, it is any of the literals
  for operation in (:s1, :s2, :s3), argument in (:s1, :s2)
    for (rule, term) in (
      @rule(p(~f, (~f)(~x)) --> k(~x)) => :(p($argument, $operation(1))),
      @rule(p((~f)(~x), ~f) --> k(~x)) => :(p($operation(1), $argument)),
    )
      g = EGraph(term)
      saturate!(g, [names, inv(names), rule])
      @test in_same_class(g, g.root, addexpr!(g, :(k(1)))) == (operation !== :s3)
    end
  end

  # An e-class without literals has no operation, until it gets one
  @test matches_nothing(apply_rule, :(apply(name(1), a)))
  g = EGraph(:(apply(name(1), a)))
  saturate!(g, [apply_rule, @rule(name(1) --> :sin)])
  @test in_same_class(g, g.root, addexpr!(g, :(sin(a))))
end

@testset "The type of an operation variable" begin
  @test rewrites(@rule((~f::Symbol)(~x) --> h(~x)), :(sin(1)), :(h(1)))
  @test matches_nothing(@rule((~f::Function)(~x) --> h(~x)), :(sin(1)))
  @test rewrites(@rule((~f::Function)(~x) --> k(~x)), CallTerm(sin, Any[1]), CallTerm(:k, Any[1]))
  @test rewrites(@rule(apply(~f::Symbol, ~x) --> (~f)(~x)), :(apply(sin, a)), :(sin(a)))
  @test matches_nothing(@rule(apply(~f::Int, ~x) --> (~f)(~x)), :(apply(sin, a)))
end

@testset "An operation variable is bound to the object, not to its name" begin
  @test rewrites(@rule((~f)(~x) --> (~f)(~x, ~x)), call(sin, 1), call(sin, 1, 1))
  @test rewrites(@rule((~f)(~x) --> apply(~f, ~x)), call(sin, 1), call(:apply, sin, 1))
  @test rewrites(@rule(apply(~f, ~x) --> (~f)(~x)), call(:apply, sin, 1), call(sin, 1))
  twice = @rule (~f)((~f)(~x)) --> (~f)(~x)
  @test rewrites(twice, call(sin, call(sin, 1)), call(sin, 1))
  @test matches_nothing(twice, call(sin, call(OtherModule.sin, 1)))

  # A dynamic rule gets the operation itself
  for (term, op) in (:(foo(1)) => :foo, :(Base.sin(1)) => :(Base.sin), call(sin, 1) => sin)
    operations = Any[]
    saturated(@rule((~f)(~x) => (push!(operations, f); nothing)), term; timeout = 1)
    @test operations == [op]
  end
end

@testset "An operation variable in an anti-rule" begin
  rule = @rule (~f)(~x) != apply(~f, ~x)
  # `Base.sin` is a term: it is looked up as an argument, not added
  for op in (:sin, :(Base.sin))
    for term in (:(k($op(1))), :(k($op(1), $op)), :(k($op(1), apply($op, 1))))
      g = EGraph(term)
      n_enodes = length(g.memo)
      @test saturate!(g, [rule]).reason === :saturated
      @test length(g.memo) == n_enodes
    end
    g = EGraph(:(k($op(1), apply($op, 1))))
    union!(g, addexpr!(g, :($op(1))), addexpr!(g, :(apply($op, 1))))
    @test saturate!(g, [rule]).reason === :contradiction
  end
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
