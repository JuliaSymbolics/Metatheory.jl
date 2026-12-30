# Run with `julia --startup-file=no --project=benchmark benchmark/test/runtests.jl`.

using Test, Metatheory
include("../src/Benchmarks.jl")
include("../src/RustEngines.jl")
const B, R = Benchmarks, RustEngines

fixture(rules, input; expected = true, rounds = [1], kw...) = B.Case("fixture", rules, input; expected, rounds, kw...)

@testset "Metatheory suite" begin
  for case in B.CASES
    @test B.measure_mt(case; samples = 1).status == "ok"
  end
  @test rewrite(B.IMPLICATION, B.impl) == B.REWRITTEN
  @test B.interpret(B.WHILE_10, 10) === 10
end

@testset "encoding round trip" begin
  terms = Any[
    true,
    1,
    Symbol("true"),
    false,
    0,
    -1,
    :ub,
    :(a - b),
    :(p && q),
    :f,
    :(f()),
    :(f(a)),
    :(f(a, b, c)),
    Expr(:f, :a),
    :(λ(猫)),
    Symbol("a) b"),
  ]
  constructors = R.Program(fixture(RewriteRule[], Expr(:tuple, terms...))).constructors
  @test allunique(R.egg_syntax.(terms))
  for x in terms, syntax in (R.egg_syntax, R.egglog_syntax)
    @test B.same_term(R.decode(constructors, syntax(x)), x)
  end

  # Each direction of an equality numbers its slots from its own left side.
  swap = R.Program(fixture([@rule f(~a, ~b) == g(~b, ~a)], :(h(a + b + c))))
  f, g = (R.token(R.Operator(name, 2, true)) for name in (:f, :g))
  @test [R.egg_syntax.(sides) for sides in swap.rules] == [("($f ?v1 ?v2)", "($g ?v2 ?v1)"), ("($g ?v1 ?v2)", "($f ?v2 ?v1)")]
  @test swap.input == :(h((a + b) + c))

  truth = Dict(:(==) => ==, :(||) => |, :(&&) => &, :(⟹) => (p, q) -> !p | q, :(!) => !)
  for theory in (B.propositional_logic_theory, B.calculational_logic_theory)
    rows = R.Program(fixture(filter(r -> r isa DynamicRule, theory), true)).rules
    @test length(rows) == 18
    @test all(((left, right),) -> right === truth[R.constructor(left).name](R.subterms(left)...), rows)
  end
end

@testset "unsupported rules and inputs" begin
  for r in [
    (@rule inv(~x::Bool) --> true),
    (@rule inv(~~x) --> true),
    (@rule inv(~x) != ~x),
    (@rule inv(~x) => 1),
    (@rule inv(~x::Bool) => 1.5),
    (@rule (~f)(~x) --> true),
    (@rule inv(~x) --> 1.5),
    (@rule ~x --> f(~x)),
    (@rule f(~x) == ~x),
  ]
    @test_throws "fixture rule 1" R.Program(fixture([r], :x))
  end
  for input in (1.5, :(f(:x)), :((f(x))(y)))
    @test_throws "fixture input" R.Program(fixture(RewriteRule[], input))
  end
end

@testset "answer checks" begin
  status(case, answer; proved = false, stop = "saturated") = B.check(case, [B.Pass(answer, proved, 1, stop)])
  sum4 = first(B.CASES)
  @test status(sum4, :((d + b) + a)) == "ok"
  @test status(sum4, :((a + b) + b)) == "wrong_answer"
  @test status(sum4, :(((a + b) + d) + 0)) == "wrong_answer"
  # As large as the right answer, so it gets normalized. That must finish.
  @test status(sum4, :((a * b) + d)) == "wrong_answer"
  @test status(sum4, :((d + b) + a); stop = "node_limit") == "node_limit"
  @test status(fixture(RewriteRule[], :x), :x) == "unproved"
  @test status(fixture(RewriteRule[], :x), 1; proved = true) == "wrong_answer"
  @test status(fixture(RewriteRule[], :x), true; proved = true, stop = "goal") == "ok"
  @test status(fixture(RewriteRule[], :x; expected = :(f(true))), :(f(1))) == "wrong_answer"
  @test status(fixture(RewriteRule[], :x; expected = :((a + b) + d)), :((d + b) + a)) == "wrong_answer"
  @test status(fixture(RewriteRule[], :x; expected = :(a + b + d)), :((a + b) + d)) == "ok"

  pick = [@rule pick(~x, ~y) --> ~x]
  measure(expected) = B.measure_mt(fixture(pick, :(pick(a, b)); expected); samples = 2)
  right, wrong = measure(:a), measure(:b)
  @test B.passed(right) && length(right.trial.times) == 2
  @test wrong.status == "wrong_answer" && isnothing(wrong.trial)
end

include("engines.jl")
