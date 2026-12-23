include("../src/RustEngines.jl")
const R = RustEngines

negation = @theory x begin
  !x --> true
end
# Four matches exceed the limits 1 and 2. Idle bans are skipped, so the rule fires in round 3.
banned(rounds) = B.Job(fixture(negation, :(!(!(!(!p)))); budgets = [rounds]);
                       backoff = (match_limit = 1, ban_length = 5))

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
  B.Job(fixture(ternary, :(outer(inner(1, 2, 3))); budgets = [1, 1])) => :(ordered(1, 2, 3)),
  B.Job(fixture(wide, :(outer(nine(1, 2, 3, 4, 5, 6, 7, 8, 9))); budgets = [1, 1])) =>
    :(wide9(1, 2, 3, 4, 5, 6, 7, 8, 9)),
]

R.with_rust(R.egg_language([banned(2); banned(3); first.(restarts)])) do rc
  @testset "bans and restarts: $engine" for engine in ("MT", R.RUST_ENGINES...)
    measure(job) = engine == "MT" ? B.measure_mt(job; samples = 2) : R.measure_rust(rc, job, engine; samples = 2)

    for (rounds, status) in (2 => "unproved", 3 => "ok")
      result = measure(banned(rounds))
      pass = only(result.diagnostics.before.passes)
      @test result.status == status
      @test pass.rounds == rounds
      @test pass.proved == (status == "ok")
    end

    for (job, expected) in restarts
      result = measure(job)
      passes = result.diagnostics.before.passes
      @test result.status == "ok"
      @test length(passes) == 2
      @test !passes[1].proved
      @test B.same_term(B.decode(job.constructors, passes[1].answer), expected)
      @test passes[1].cost == B.tree_cost(expected)
      @test passes[2].proved
      @test passes[2].rounds == 1
    end
  end
end
