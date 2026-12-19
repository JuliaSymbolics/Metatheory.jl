using Metatheory
using Test

_iseven(x) = x isa Integer && iseven(x)
_isodd(x) = x isa Integer && isodd(x)
_positive(x) = x isa Real && x > 0
# A predicate for e-graphs: the e-class has an even integer
_has_even(g, eclass) = any(n -> !v_isexpr(n) && (v = get_constant(g, v_head(n)); v isa Integer && iseven(v)), eclass.nodes)
_two_items(v::AbstractVector) = length(v) == 2
# An operation that is a callable object, not a `Function`
struct CallableOp end
(::CallableOp)(x) = x
const callable_op = CallableOp()

# A predicate that uses, while it is being checked, the rule it belongs to
const REENTRANT_RULE = Ref{Any}()
_reenters(x) = (x == 1 && REENTRANT_RULE[](:(f(2, 3, 4))); true)

module OnlyImportsMetatheory
import Metatheory
const theory = Metatheory.@theory a b begin
  a + b == b + a
end
const rule = Metatheory.@rule f(~a) --> g(~a)
end

@testset "Fully Qualified Function names" begin
  r = @rule Main.identity(~a) --> ~a

  @test operation(r.left) == identity
  @test r.right == pat_var(PAT_VARIABLE, :a, 1)

  expr = :(Main.test(11, 12))
  rule = @rule Main.test(~a, ~b) --> ~b
  @test rule(expr) == 12
end

@testset begin
  r = @rule f(~x) --> ~x

  @test isempty(r.name)

  r = @rule "totti" f(~x) --> ~x
  @test r.name == "totti"
  @test operation(r.left) == :f
  @test arguments(r.left) == [pat_var(PAT_VARIABLE, :x, 1)]
  @test r.right == pat_var(PAT_VARIABLE, :x, 1)
end


@testset "String representation" begin
  r = @rule f(~x) --> ~x
  @test r == eval(:(@rule $(Meta.parse(repr(r)))))

  r = @rule Main.f(~~x) --> g(~~x)
  @test r == eval(:(@rule $(Meta.parse(repr(r)))))
end


@testset "EqualityRule to DirectedRule(s)" begin
  r = @rule "distributive" x y z x * (y + z) == x * y + x * z
  r_ltr = @rule "distributive" x y z x * (y + z) --> x * y + x * z
  r_rtl = @rule "distributive" x y z x * y + x * z --> x * (y + z)
  r1 = direct(r)
  r2 = Metatheory.direct_right_to_left(r)

  @test r1 isa DirectedRule
  @test r2 isa DirectedRule
  @test repr(r1) == repr(r_ltr)
  @test repr(r2) == repr(r_rtl)
end

# Saturate the e-graph of `start` with `rules`. Returns the reason saturation
# stopped, and whether `target` ends up in the e-class of `start`.
function saturate_and_compare(rules, start, target)
  g = EGraph(start)
  rep = saturate!(g, rules)
  (rep.reason, in_same_class(g, g.root, addexpr!(g, target)))
end

@testset "Inverting rules" begin
  # https://github.com/JuliaSymbolics/Metatheory.jl/issues/329
  r = @rule f(~x) --> g(~x)
  @test inv(r) isa DirectedRule
  @test inv(r) == (@rule g(~x) --> f(~x))
  @test inv(r)(:(g(a))) == :(f(a))
  @test isnothing(inv(r)(:(f(a))))
  @test inv(inv(r))(:(f(a))) == :(g(a))
  @test saturate_and_compare([inv(r)], :(g(a)), :(f(a))) == (:saturated, true)
  @test saturate_and_compare([inv(r)], :(f(a)), :(g(a))) == (:saturated, false)

  # The predicates of the left-hand side hold for the inverse
  p = @rule ~x::Int + ~y --> g(~x, ~y)
  @test p(:(1 + b)) == :(g(1, b))
  @test inv(p)(:(g(1, b))) == :(1 + b)
  @test isnothing(inv(p)(:(g(1.5, b))))
  @test saturate_and_compare([inv(p)], :(g(1, b)), :(1 + b)) == (:saturated, true)
  @test saturate_and_compare([inv(p)], :(g(1.5, b)), :(1.5 + b)) == (:saturated, false)

  # The inverse would have an unbound pattern variable
  dropping = @rule f(~x, ~y) --> g(~x); line = @__LINE__
  @test !isinvertible(dropping)
  err = try
    inv(dropping)
  catch e
    e
  end
  @test err isa NotInvertibleError
  @test err.rule == "f(~x, ~y) --> g(~x)" && err.source.line == line
  @test occursin("y", err.msg)
  @test occursin("f(~x, ~y) --> g(~x)` at $(@__FILE__):$line", sprint(showerror, err))
  # A dynamic rule has no right-hand side to match
  @test !isinvertible(@rule f(~x) => g(~x))
  @test_throws NotInvertibleError inv(@rule f(~x) => g(~x))
  # A segment variable as the right-hand side builds a sequence of terms
  splicing = @rule f(~~xs) --> ~~xs
  @test splicing(:(f(a, b))) == [:a, :b]
  @test !isinvertible(splicing)
  @test_throws NotInvertibleError inv(splicing)
  @test isinvertible(@rule f(~x) --> g(~x)) && isinvertible(@rule f(~x) == g(~x)) && isinvertible(@rule f(~x) != g(~x))

  eq = @rule f(~x) == g(~x)
  @test saturate_and_compare([inv(eq)], :(f(a)), :(g(a))) == (:saturated, true)
  @test saturate_and_compare([inv(eq)], :(g(a)), :(f(a))) == (:saturated, true)

  # An anti-rule only finds a contradiction when its two sides are equal
  neq = @rule f(~x) != g(~x)
  @test first(saturate_and_compare([inv(neq)], :(f(a)), :(f(a)))) == :saturated
  @test first(saturate_and_compare([inv(neq)], :(g(a)), :(g(a)))) == :saturated
  @test first(saturate_and_compare([inv(neq), r], :(f(a)), :(g(a)))) == :contradiction

  # A segment variable is a segment on both sides
  s = @rule f(~~xs) --> g(~~xs)
  @test inv(s)(:(g(a, b))) == :(f(a, b))
  @test inv(s)(:(g())) == :(f())
  @test saturate_and_compare([inv(s)], :(g(a, b)), :(f(a, b))) == (:saturated, true)
  s = @rule f(~x, ~~xs) --> g(~~xs, h(~x))
  @test inv(s)(:(g(a, b, h(c)))) == :(f(c, a, b))
  @test saturate_and_compare([inv(s)], :(g(a, b, h(c))), :(f(c, a, b))) == (:saturated, true)

  # A variable written twice on the right-hand side: the inverse only matches
  # two equal arguments
  r = @rule f(~x) --> g(~x, ~x)
  @test isnothing(inv(r)(:(g(a, b))))
  @test inv(r)(:(g(a, a))) == :(f(a))
  @test saturate_and_compare([inv(r)], :(g(a, b)), :(f(a))) == (:saturated, false)
  @test saturate_and_compare([inv(r)], :(g(a, a)), :(f(a))) == (:saturated, true)

  # The variables are in another order on the right-hand side
  r = @rule f(~x, ~y) --> g(~y, ~x)
  @test inv(r)(:(g(b, a))) == :(f(a, b))
  @test saturate_and_compare([inv(r)], :(g(b, a)), :(f(a, b))) == (:saturated, true)

  # An operation bound to a callable object that is not a `Function`
  r = @rule f(~x) --> callable_op(~x)
  @test r(:(f(a))) == :(callable_op(a))
  @test inv(r)(:(callable_op(a))) == :(f(a))
  @test saturate_and_compare([inv(r)], :(callable_op(a)), :(f(a))) == (:saturated, true)

  # The inverse builds the literals of the left-hand side
  r = @rule f(~x, 0) --> g(~x)
  @test inv(r)(:(g(a))) == :(f(a, 0))
  @test saturate_and_compare([inv(r)], :(g(a)), :(f(a, 0))) == (:saturated, true)

  # Inverted rules with other rules: the inverted equality is not the first rule
  t = @theory a b begin
    a + b --> b + a
    a * 1 --> a
    f(a) == g(a)
  end
  @test saturate_and_compare([inv(t[1]), t[2], inv(t[3])], :(f(x * 1)), :(g(x))) == (:saturated, true)

  # An equality whose sides have their variables in another order, matched
  # from either side
  eq = @rule f(~x, ~~ys, k(~z::Int)) == g(~z, h(~~ys), ~x)
  @test saturate_and_compare([eq], :(f(a, b, c, k(1))), :(g(1, h(b, c), a))) == (:saturated, true)
  @test saturate_and_compare([eq], :(g(1, h(b, c), a)), :(f(a, b, c, k(1)))) == (:saturated, true)
  @test saturate_and_compare([eq], :(g(z, h(b, c), a)), :(f(a, b, c, k(z)))) == (:saturated, false)
  @test saturate_and_compare([inv(eq)], :(g(1, h(b, c), a)), :(f(a, b, c, k(1)))) == (:saturated, true)
  @test inv(direct(eq))(:(g(1, h(b, c), a))) == :(f(a, b, c, k(1)))
  neq = @rule f(~x, ~y) != g(~y, ~x)
  @test first(saturate_and_compare([neq, @rule(g(~y, ~x) --> f(~x, ~y))], :(g(b, a)), :(f(a, b)))) == :contradiction
end

@testset "Rule equality" begin
  # The names of the pattern variables do not matter, their order does
  @test (@rule f(~x, ~y) --> g(~x)) == (@rule f(~a, ~b) --> g(~a))
  @test hash(@rule f(~x, ~y) --> g(~x)) == hash(@rule f(~a, ~b) --> g(~a))
  @test (@rule f(~x, ~y) --> g(~x)) != (@rule f(~x, ~y) --> g(~y))
  @test length(unique([(@rule f(~x) --> g(~x)), (@rule f(~y) --> g(~y))])) == 1

  # The inverse of a rule is the rule written swapped
  for (r, swapped) in (
    ((@rule f(~x, ~y) --> g(~y, ~x)), (@rule g(~y, ~x) --> f(~x, ~y))),
    ((@rule f(~x, ~~ys) == g(h(~~ys), ~x)), (@rule g(h(~~ys), ~x) == f(~x, ~~ys))),
    ((@rule f(~x::Int, ~y) != g(~y, ~x)), (@rule g(~y, ~x::Int) != f(~x, ~y))),
  )
    @test inv(r) == swapped
    @test hash(inv(r)) == hash(swapped)
    @test inv(inv(r)) == r
    @test inv(r) == eval(:(@rule $(Meta.parse(repr(inv(r))))))
  end

  # The sides of an equality are ordered
  @test (@rule f(~x) == g(~x)) != (@rule g(~x) == f(~x))
  @test (@rule f(~x) == g(~x)) != (@rule f(~x) --> g(~x))

  # Predicates are compared, predicate functions in any order
  @test (@rule f(~x::Int) --> g(~x)) != (@rule f(~x) --> g(~x))
  @test (@rule f(~x::_iseven, ~x::_positive) --> 0) == (@rule f(~x::_positive, ~x::_iseven) --> 0)
  @test hash(@rule f(~x::_iseven, ~x::_positive) --> 0) == hash(@rule f(~x::_positive, ~x::_iseven) --> 0)

  # A dynamic rule is compared by its function, which can capture values: the
  # same code is not enough
  @test (@rule f(~x) => 1) != (@rule f(~x) => 1.0)
  capturing(k) = @rule f(~x) => k
  @test capturing(1) == capturing(1) && hash(capturing(1)) == hash(capturing(1))
  @test length(unique([capturing(k) for k in 1:3])) == 3
  @test length([capturing(1)] ∪ [capturing(2)]) == 2
end

@testset "Theory-level predicates" begin
  # Type predicate on a theory slot: x::Number only matches numeric values
  t = @theory x::Number y begin
    x + y --> y + x
  end
  @test t[1](:(2 + a)) == :(a + 2)
  @test isnothing(t[1](:(a + b)))  # x=a is not a Number

  # Both slots predicated
  t2 = @theory x::Number y::Number begin
    x + y --> y + x
  end
  @test t2[1](:(1 + 2)) == :(2 + 1)
  @test isnothing(t2[1](:(a + 2)))  # x=a is not a Number
  @test isnothing(t2[1](:(1 + b)))  # y=b is not a Number

  # Function predicate (defined at module level so macro can resolve it)
  t3 = @theory x::_iseven y begin
    x + y --> y + x
  end
  @test t3[1](:(2 + a)) == :(a + 2)
  @test isnothing(t3[1](:(3 + a)))  # 3 is not even

  # Rule-level annotation overrides theory-level (more specific wins at the call site)
  t4 = @theory x::Number y begin
    x::Integer + y --> y + x
  end
  @test t4[1](:(2 + a)) == :(a + 2)
  @test isnothing(t4[1](:(1.5 + a)))  # 1.5 is Number but not Integer
end


@testset "Predicates of repeated pattern variables" begin
  # https://github.com/JuliaSymbolics/Metatheory.jl/issues/246
  # The predicate holds for the variable, whichever occurrence it is written on
  for r in ((@rule ~x::Int + ~x --> 2 * ~x), (@rule ~x + ~x::Int --> 2 * ~x))
    @test r(:(1 + 1)) == :(2 * 1)
    @test isnothing(r(:(a + a)))
  end

  # Two types: the variable must be of both
  r = @rule ~x::Number + ~x::Integer --> 2 * ~x
  @test r(:(2 + 2)) == :(2 * 2)
  @test isnothing(r(:(1.5 + 1.5)))

  # Two functions: the variable must satisfy both
  r = @rule ~x::_iseven + ~x::_positive --> 2 * ~x
  @test r(:(2 + 2)) == :(2 * 2)
  @test isnothing(r(:(-2 + -2)))
  @test isnothing(r(:(3 + 3)))

  # A type and a function are rejected
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule ~x::_iseven + ~x::Int --> 0))
  # Two types with no value in common are rejected: the rule could never match
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule h(~x::Int, ~x::String) --> 0))
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule f(~x::Int) == g(~x::String)))
end

@testset "Predicates on the right-hand side of a --> rule" begin
  # They restrict the matches, also when the rule drops a variable
  r = @rule f(~x, ~y) --> g(~x::Int)
  @test r(:(f(1, b))) == :(g(1))
  @test isnothing(r(:(f(a, b))))
  @test saturate_and_compare([r], :(f(1, b)), :(g(1))) == (:saturated, true)
  @test saturate_and_compare([r], :(f(a, b)), :(g(a))) == (:saturated, false)

  r = @rule f(~x) --> g(~x::_iseven)
  @test r(:(f(2))) == :(g(2))
  @test isnothing(r(:(f(3))))
  @test inv(r)(:(g(2))) == :(f(2))
  @test isnothing(inv(r)(:(g(3))))

  # The predicates of the two sides are combined
  r = @rule f(~x::Number) --> g(~x::Integer)
  @test r(:(f(2))) == :(g(2))
  @test isnothing(r(:(f(1.5))))
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule f(~x::Int) --> g(~x::String)))
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule f(~x, ~y) --> g(~x::Int, ~x::_iseven)))

  # In e-graphs, a predicate function on the right-hand side gets the e-graph
  # and the e-class
  r = @rule f(~x) --> g(~x::_has_even)
  @test saturate_and_compare([r], :(f(2)), :(g(2))) == (:saturated, true)
  @test saturate_and_compare([r], :(f(3)), :(g(3))) == (:saturated, false)
  @test saturate_and_compare([inv(r)], :(g(2)), :(f(2))) == (:saturated, true)
  @test saturate_and_compare([inv(r)], :(g(3)), :(f(3))) == (:saturated, false)
  # One for classical rewriting is rejected before the e-graph changes
  for r in ((@rule f(~x) --> g(~x::_iseven)), (@rule f(~x::_iseven) == g(~x)), (@rule f(~~xs::_two_items) --> g(~~xs)))
    g = EGraph(:(f(2)))
    @test_throws UnsupportedRuleError saturate!(g, [r])
    @test length(g.classes) == 2
  end
end

@testset "A pattern variable is a slot or a segment wherever it is written" begin
  for rule in (
    :(@rule f(~~x) --> g(~x)),
    :(@rule f(~x) --> g(~x...)),
    :(@rule f(~~x) == g(~x)),
    :(@rule f(~x) != g(~~x)),
    :(@rule f(~~x, h(~x)) --> 0),
    :(@rule f(~~x, ~x) => 0),
  )
    @test_throws InvalidRuleError macroexpand(@__MODULE__, rule)
  end
  # The error tells how to pass the terms of a segment as one argument, or as a vector
  err = try
    macroexpand(@__MODULE__, :(@rule f(~~x) --> g(~x)))
  catch e
    e
  end
  @test err isa InvalidRuleError && occursin("[~~x]", err.msg) && occursin("dynamic rule", err.msg)
  @test err.rule == "f(~(~x)) --> g(~x)" && err.source isa LineNumberNode
  # A segment variable can not be what is matched
  for rule in (:(@rule ~~xs --> g(~~xs)), :(@rule ~xs... => 0), :(@rule f(~~xs) == ~~xs), :(@capture x ~~xs))
    @test_throws InvalidRuleError macroexpand(@__MODULE__, rule)
  end
  # A dynamic rule gets the vector of the terms, as `g(~x)` did on the right-hand side of a `-->` rule
  @test (@rule f(~~x) => :(g($x)))(:(f(a, b))).args[2] == [:a, :b]
  r = @rule f(~~x) --> g([~~x])
  @test r(:(f(a, b))) == :(g([a, b]))
  @test inv(r)(:(g([a, b]))) == :(f(a, b))
  @test saturate_and_compare([r], :(f(a, b)), :(g([a, b]))) == (:saturated, true)
  @test saturate_and_compare([inv(r)], :(g([a, b])), :(f(a, b))) == (:saturated, true)
  # `~x...` and `~~x` are the same segment
  r = @rule f(~x...) --> g(~~x)
  @test r(:(f(a, b))) == :(g(a, b))
  @test inv(r)(:(g(a, b))) == :(f(a, b))
end

@testset "Predicates of segment variables" begin
  # A function gets the vector of the arguments bound to the segment
  r = @rule f(~~xs::_two_items) --> g(~~xs)
  @test r(:(f(a, b))) == :(g(a, b))
  @test isnothing(r(:(f())))
  @test isnothing(r(:(f(a))))
  @test isnothing(r(:(f(a, b, c))))
  # A type is checked on each argument
  r = @rule f(~~xs::Int) --> g(~~xs)
  @test r(:(f(2, 3))) == :(g(2, 3))
  @test r(:(f())) == :(g())
  @test isnothing(r(:(f(2, a))))
end

@testset "Unbound pattern variables on the right-hand side" begin
  # https://github.com/JuliaSymbolics/Metatheory.jl/issues/266
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule a 0 --> a - a))
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule f(~x) --> g(~y)))
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule f(~x) == g(~y)))
  @test_throws InvalidRuleError macroexpand(@__MODULE__, :(@rule f(~x, ~y) != g(~x)))
  # The symbol `a`, not a pattern variable
  g = EGraph{Expr}(0)
  saturate!(g, [@rule 0 --> :a - :a])
  @test in_same_class(g, g.root, addexpr!(g, :(a - a)))
end

@testset "Rules defined in a module that only imports Metatheory" begin
  @test OnlyImportsMetatheory.rule(:(f(1))) == :(g(1))
  g = EGraph(:(x + y))
  saturate!(g, OnlyImportsMetatheory.theory)
  @test in_same_class(g, g.root, addexpr!(g, :(y + x)))
end

@testset "A rule can be used by many tasks at the same time" begin
  # The segment variables make the matcher backtrack
  r = @rule f(~~a, ~x, ~~b, ~x, ~~c) --> g(~x)
  terms = map(1:2000) do i
    before = [Symbol(:v, j) for j in 1:(6 + i % 5)]
    between = [Symbol(:w, j) for j in 1:(3 + i % 7)]
    Expr(:call, :f, before..., Symbol(:d, i), between..., Symbol(:d, i), :z)
  end
  expected = map(r, terms)
  @test expected == [:(g($(Symbol(:d, i)))) for i in eachindex(terms)]
  @test fetch.([Threads.@spawn r(t) for t in terms]) == expected
end

@testset "A rule can be used by its own predicates" begin
  REENTRANT_RULE[] = @rule f(~~xs, ~y::_reenters) --> g(~y)
  @test REENTRANT_RULE[](:(f(0, 1))) == :(g(1))
end
