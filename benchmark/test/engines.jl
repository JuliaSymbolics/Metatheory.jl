negation = @theory x begin
  !x --> true
end
const BACKOFF = (match_limit = 1, ban_length = 5)
# Four matches exceed the limits 1 and 2. Idle bans are skipped, so the rule fires in round 3.
banned(rounds) = fixture(negation, :(!(!(!(!p)))); rounds = [rounds], backoff = BACKOFF)

# The first rule is banned while it matches `f(1)` and `f(2)`, which the next two rules rewrite anyway.
# The goal needs `f(3)`, which appears during the ban: the first rule must search again to find it.
hidden = @theory x y begin
  f(x) --> g(x)
  f(1) --> g(1)
  f(2) --> g(2)
  start(x) --> f(x)
  h(x, y, g(3)) --> true
end
cut_short = fixture(hidden, :(h(f(1), f(2), start(3))); rounds = [5], backoff = BACKOFF)

# Round 1 removes a wrapper. The second pass proves the goal only if the restart keeps the children in order.
ternary = @theory x y z begin
  outer(inner(x, y, z)) --> ordered(x, y, z)
  ordered(1, 2, 3) --> true
end
wide = @theory a b c d e f g h i begin
  outer(nine(a, b, c, d, e, f, g, h, i)) --> wide9(a, b, c, d, e, f, g, h, i)
  wide9(1, 2, 3, 4, 5, 6, 7, 8, 9) --> true
end
restarts = [
  fixture(ternary, :(outer(inner(1, 2, 3))); rounds = [1, 1]) => :(ordered(1, 2, 3)),
  fixture(wide, :(outer(nine(1, 2, 3, 4, 5, 6, 7, 8, 9))); rounds = [1, 1]) => :(wide9(1, 2, 3, 4, 5, 6, 7, 8, 9)),
]

programs = R.Program.([banned(2); banned(3); cut_short; first.(restarts); B.CASES])
R.with_rust(programs) do rc
  @testset "$engine" for engine in B.ENGINES
    measure(case) =
      engine == "MT" ? B.measure_mt(case; samples = 2) : R.measure_rust(rc, R.Program(case), engine; samples = 2)

    @testset "$(case.id)" for case in B.CASES
      result = measure(case)
      @test result.status == "ok"
      @test !B.isproof(case) || last(result.passes).stop == "goal"
    end

    initial = measure(fixture(RewriteRule[], true))
    @test initial.status == "ok"
    @test only(initial.passes).rounds == 0

    for (rounds, status) in (2 => "unproved", 3 => "ok")
      result = measure(banned(rounds))
      @test result.status == status
      @test only(result.passes).rounds == rounds
      @test isnothing(result.trial) == (status != "ok")
    end
    @test measure(cut_short).status == "ok"

    for (case, expected) in restarts
      result = measure(case)
      @test result.status == "ok"
      @test length(result.passes) == 2
      first_pass, second_pass = result.passes
      @test !first_pass.proved && B.same_term(first_pass.answer, expected)
      @test second_pass.proved && second_pass.rounds == 1
    end
  end
end
