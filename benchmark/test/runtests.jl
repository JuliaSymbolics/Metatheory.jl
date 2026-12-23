# Run with `julia --startup-file=no --project=benchmark benchmark/test/runtests.jl`.
# No Rust build: the measurements themselves run and check every engine.

using Test, Metatheory
include("../src/Benchmarks.jl")
const B = Benchmarks

fixture(rules, input; expected = true, budgets = [1]) = B.problem("fixture", rules, input; expected, budgets)

@testset "registered cases" begin
  for c in B.cases()
    @test B.native_check(c, B.native_call(c)())
    isempty(c.budgets) || @test B.measure_mt(B.Job(c); samples = 1).status == "ok"
  end
end

@testset "encoding round trip" begin
  terms = Any[true, 1, Symbol("true"), false, 0, -1, :ub, :(a - b), :(p && q), :f, :(f()), :(f(a)), :(f(a, b, c)),
              Expr(:f, :a), :(λ(猫)), Symbol("a) b")]
  constructors = B.Job(fixture(RewriteRule[], Expr(:tuple, terms...))).constructors
  @test allunique(B.egg_syntax.(terms))
  for x in terms, syntax in (B.egg_syntax, B.egglog_syntax)
    @test B.same_term(B.decode(constructors, syntax(x)), x)
  end
  f = B.token(B.Operator(:f, 1, true))
  for bad in (f, "($f)", "($f N1 N1)", "($f N1", "(N1 N1)", "Bt Bf", "Bogus", "")
    @test_throws ErrorException B.decode(constructors, bad)
  end

  # Each direction of an equality numbers its slots from its own left side.
  swap = B.Job(fixture([@rule f(~a, ~b) == g(~b, ~a)], :(h(a + b + c))))
  f, g = (B.token(B.Operator(name, 2, true)) for name in (:f, :g))
  @test [B.egg_syntax.(sides) for sides in swap.rules] ==
        [("($f ?v1 ?v2)", "($g ?v2 ?v1)"), ("($g ?v1 ?v2)", "($f ?v2 ?v1)")]
  @test swap.input == :(h((a + b) + c))

  truth = Dict(:(==) => ==, :(||) => |, :(&&) => &, :(⟹) => (p, q) -> !p | q, :(!) => !)
  for theory in (B.propositional_logic_theory, B.calculational_logic_theory)
    rows = B.Job(fixture(filter(r -> r isa DynamicRule, theory), true)).rules
    @test length(rows) == 18
    @test all(((left, right),) -> right === truth[B.constructor(left).name](B.subterms(left)...), rows)
  end
end

@testset "unsupported rules and inputs" begin
  for r in [(@rule inv(~x::Bool) --> true), (@rule inv(~~x) --> true), (@rule inv(~x) != ~x), (@rule inv(~x) => 1),
            (@rule inv(~x::Bool) => 1.5), (@rule (~f)(~x) --> true), (@rule inv(~x) --> 1.5), (@rule ~x --> f(~x)),
            (@rule f(~x) == ~x)]
    @test_throws "fixture rule 1" B.Job(fixture([r], :x))
  end
  for input in (1.5, :(f(:x)), :((f(x))(y)))
    @test_throws "fixture input" B.Job(fixture(RewriteRule[], input))
  end
end

@testset "wrong answers" begin
  sum = first(B.portable_cases())
  @test B.is_correct(sum, :((d + b) + a), 5, false)
  for (answer, cost, proved) in ((:((a + b) + b), 5, false), (:((a + b) + d), 4, false), (:((a + b) + d), 5, true))
    @test !B.is_correct(sum, answer, cost, proved)
  end
  @test !B.is_correct(fixture(RewriteRule[], :x), 1, 1, true)
  @test !B.is_correct(fixture(RewriteRule[], :x), true, 1, false)
  @test !B.is_correct(fixture(RewriteRule[], :x; expected = :(f(true))), :(f(1)), 2, false)
  @test !B.is_correct(fixture(RewriteRule[], :x; expected = :((a + b) + d)), :((d + b) + a), 5, false)

  pick = [@rule pick(~x, ~y) --> ~x]
  measure(expected) = B.measure_mt(B.Job(fixture(pick, :(pick(a, b)); expected)); samples = 2)
  right, wrong = measure(:a), measure(:b)
  @test B.passed(right) && length(right.trial.times) == 2
  @test wrong.status == "wrong_answer" && !B.passed(wrong) && isnothing(wrong.trial)
end
