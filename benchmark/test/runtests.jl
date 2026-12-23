# Run with `julia --startup-file=no --project=benchmark benchmark/test/runtests.jl`.
# No Rust build: the measurements themselves run and check every engine.

using Test, Metatheory
include("../src/Benchmarks.jl")
const B = Benchmarks

fixture(rules, input; expected = true, budgets = [1]) = B.problem("fixture", rules, input; expected, budgets)

@testset "registered cases" begin
  for c in B.cases()
    @test B.native_check(c, B.native_call(c)()).ok
    for profile in c.profiles
      @test B.measure_mt(B.portable_job(c, profile); samples = 1).status == "ok"
    end
  end
end

@testset "encoding round trip" begin
  terms = Any[true, 1, Symbol("true"), false, 0, -1, :ub, :(a - b), :(p && q), :f, :(f()), :(f(a)), :(f(a, b, c)),
              Expr(:f, :a), :(λ(猫)), Symbol("a) b")]
  problem = B.lower(fixture(RewriteRule[], Expr(:tuple, terms...))).problem
  @test allunique(B.render.(terms))
  for x in terms, log in (false, true)
    @test B.same_term(B.decode(problem, B.render(x, log)), x)
  end
  f = B.token(B.Operator(:f, 1, true))
  for bad in (f, "($f)", "($f N1 N1)", "($f N1", "(N1 N1)", "Bt Bf", "Bogus", "")
    @test_throws ErrorException B.decode(problem, bad)
  end

  # Each direction of an equality numbers its slots from its own left side.
  swap = B.lower(fixture([@rule f(~a, ~b) == g(~b, ~a)], :(h(a + b + c)))).problem
  f, g = (B.token(B.Operator(name, 2, true)) for name in (:f, :g))
  @test [B.render.(sides) for sides in swap.rules] ==
        [("($f ?v1 ?v2)", "($g ?v2 ?v1)"), ("($g ?v1 ?v2)", "($f ?v2 ?v1)")]
  @test swap.input == :(h((a + b) + c))

  truth = Dict(:(==) => ==, :(||) => |, :(&&) => &, :(⟹) => (p, q) -> !p | q, :(!) => !)
  for theory in (B.propositional_logic_theory, B.calculational_logic_theory)
    rows = B.lower(fixture(filter(r -> r isa DynamicRule, theory), true)).problem.rules
    @test length(rows) == 18
    @test all(((left, right),) -> right === truth[B.constructor(left).name](B.subterms(left)...), rows)
  end
end

@testset "unsupported rules and inputs" begin
  for r in [(@rule inv(~x::Bool) --> true), (@rule inv(~~x) --> true), (@rule inv(~x) != ~x), (@rule inv(~x) => 1),
            (@rule inv(~x::Bool) => 1.5), (@rule (~f)(~x) --> true), (@rule inv(~x) --> 1.5), (@rule ~x --> f(~x)),
            (@rule f(~x) == ~x)]
    @test_throws "fixture rule 1" B.lower(fixture([r], :x))
  end
  for input in (1.5, :(f(:x)), :((f(x))(y)))
    @test_throws "fixture input" B.lower(fixture(RewriteRule[], input))
  end
end

@testset "wrong answers" begin
  sum = first(B.portable_cases())
  @test B.oracle(sum, :((d + b) + a), 5, false)
  for (answer, cost, proved) in ((:((a + b) + b), 5, false), (:((a + b) + d), 4, false), (:((a + b) + d), 5, true))
    @test !B.oracle(sum, answer, cost, proved)
  end
  @test !B.oracle(fixture(RewriteRule[], :x), 1, 1, true)
  @test !B.oracle(fixture(RewriteRule[], :x), true, 1, false)
  @test !B.oracle(fixture(RewriteRule[], :x; expected = :(f(true))), :(f(1)), 2, false)
  @test !B.oracle(fixture(RewriteRule[], :x; expected = :((a + b) + d)), :((d + b) + a), 5, false)

  measure(expected) = B.measure_mt(B.portable_job(fixture([@rule pick(~x, ~y) --> ~x], :(pick(a, b)); expected)); samples = 2)
  right, wrong = measure(:a), measure(:b)
  @test right.status == "ok" && length(right.trial.times) == 2
  @test wrong.status == "wrong_answer" && !wrong.oracle && isnothing(wrong.trial)
end
