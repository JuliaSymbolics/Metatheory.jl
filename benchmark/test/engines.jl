# Included by runtests.jl after RustCall loads. Exercise real engine restarts,
# then compare a new operator in a second language to expose stale bindings.

"""
    restart_cases()

Pair each two-pass proof with its required intermediate expression. The first
round removes a wrapper. The second can prove the goal only if the restart
keeps all three or nine children in their original order.
"""
function restart_cases()
  ternary = @theory x y z begin
    outer(inner(x, y, z)) --> ordered(x, y, z)
    ordered(1, 2, 3) --> true
  end
  wide = @theory a b c d e f g h i begin
    outer(nine(a,b,c,d,e,f,g,h,i)) --> wide9(a,b,c,d,e,f,g,h,i)
    wide9(1,2,3,4,5,6,7,8,9) --> true
  end
  [(fixture(ternary, :(outer(inner(1,2,3))); budgets = [1, 1]), :(ordered(1,2,3))),
   (fixture(wide, :(outer(nine(1,2,3,4,5,6,7,8,9))); budgets = [1, 1]), :(wide9(1,2,3,4,5,6,7,8,9)))]
end

"""
    syntax_case()

Build a simplification that distinguishes a symbol, a head and calls of the
same name at several arities. Only equal children may match the repeated
slot and introduce the right-hand side's zero-argument `κ()`.
"""
function syntax_case()
  rules = @theory x begin
    together(x, x) --> κ()
  end
  args = Any[:f, :(f()), :(f(a)), :(f(a,b,c)), Expr(:f, :a), :(inv(a,b)), :ub, :(a - b),
             true, 1, Symbol("true"), :(together(a,b))]
  input = Expr(:call, :猫, args..., :(together(a,a)))
  expected = Expr(:call, :猫, args..., :(κ()))
  fixture(rules, input; expected, budgets = [2])
end

"""
    exercise(rc, job, kind; status = "ok")

Request two samples from MT (`kind = nothing`) or one Rust variant. Check
that only successes retain trials and that prepared egglog agrees with cold
egglog. Return the initial trace and control for case-specific assertions.
"""
function exercise(rc, job, kind; status = "ok")
  row = isnothing(kind) ? B.measure_mt(job; samples = 2) : B.measure_rust(rc, job, kind; samples = 2)
  @test row.status == status
  if status == "ok"
    @test length(row.trial.times) == 2
    @test row.trial.params.evals == 1
    if kind == 3
      @test row.diagnostics.before.parity && row.diagnostics.after.parity
      fresh = row.diagnostics.before.fresh
      first(fresh.passes)["initial_tuples"] += 1
      @test !B.same_trace(job, fresh, row.diagnostics.before.trace)
    end
  else
    @test isnothing(row.trial) && !row.oracle
  end
  row.diagnostics.before.trace, row.diagnostics.control
end

"""
    engine_contracts(rc, restarts, syntax)

Use the shared bindings `rc` to check handle lifetimes, backoff, proofs,
controls, ordered restarts and failure statuses. Run the same portable
cases through MT and each scored Rust variant.
"""
function engine_contracts(rc, restarts, syntax)
  @testset "fallible Rust handles" begin
    job = first(suite.jobs)
    for kind in (0, 1, 3)
      @test_throws ErrorException B.prepare(rc, kind, "{")
      if kind != 3
        op = B.token(job.problem.input.op)
        for bad in ("(Bogus N1)", "($op N1)", op, "N1 N1", "Saz", "Nm0")
          data = JSON.parse(job.payload)
          data["input"] = bad
          @test_throws ErrorException B.prepare(rc, kind, JSON.json(data))
        end
      end
      p = B.with_prepared(rc, kind, job.payload) do handle
        kind == 3 && B.stage_egglog(rc, handle)
        @test RustCall.unwrap(rc.solve_case(handle)) == 10
        handle
      end
      @test_throws RustCall.RustError RustCall.unwrap(rc.solve_case(p))
    end
  end

  @testset "backoff defers all matches without a premature fixpoint" begin
    rules = @theory x begin
      !x --> true
    end
    # Four matches exceed thresholds 1 and 2. Idle bans fast-forward, then 4 fits.
    for cap in (2, 3)
      c = fixture(rules, :(!(!(!(!p)))); budgets = [cap])
      job = B.portable_job(c; backoff = (; match_limit = 1, ban_length = 5))
      for kind in (nothing, 0, 1, 3)
        d, _ = exercise(rc, job, kind; status = cap == 2 ? "unproved" : "ok")
        pass = only(d.passes)
        @test pass.rounds == cap && pass.proved == (cap == 3)
      end
    end
  end

  @testset "bounded solves, controls and ordered restarts" begin
    for kind in (nothing, 0, 1, 3)
      for job in suite.jobs
        d, control = exercise(rc, job, kind)
        if job.profile == "fixed-2"
          @test !only(control.passes).proved && only(control.passes).rounds == 1
          @test only(d.passes).proved && only(d.passes).rounds == 2
        end
      end
      d, _ = exercise(rc, syntax, kind)
      @test B.same_term(B.decode(syntax.problem, only(d.passes).answer), syntax.c.expected)
      @test only(d.passes).cost == B.tree_cost(syntax.c.expected)
      for (job, expected) in restarts
        d, _ = exercise(rc, job, kind)
        @test length(d.passes) == 2
        a, b = d.passes
        @test !a.proved && b.proved && b.rounds == 1
        @test B.decode(job.problem, a.answer) == B.decode(job.problem, b.seed) == expected
        @test a.cost == B.tree_cost(expected)
      end
      if kind in (0, 1)
        limited = first(restarts)[1]
        data = JSON.parse(limited.payload)
        data["node_limit"] = 1
        B.with_prepared(rc, kind, JSON.json(data)) do p
          @test B.check_solve(limited, B.diagnostics(rc, p)) == "resource_limit"
          @test_throws ErrorException RustCall.unwrap(rc.solve_case(p))
        end
      end
      rules = first(restarts)[1].c.theory
      start, _ = exercise(rc, B.portable_job(fixture(rules, true)), kind)
      @test only(start.passes).initial_proved && only(start.passes).rounds == 0
      unreachable = B.portable_job(fixture(rules, :p; budgets = [1, 1]))
      d, _ = exercise(rc, unreachable, kind; status = "unproved")
      @test length(d.passes) == 2
      wrong = B.portable_job(fixture(rules, :(f(1)); expected = :(f(true))))
      exercise(rc, wrong, kind; status = "wrong_answer")
    end
  end
end

let restarts = [(B.portable_job(c), answer) for (c, answer) in restart_cases()],
    syntax = B.portable_job(syntax_case())
  language = B.egg_language([suite.jobs; first.(restarts); syntax])
  B.with_rust(language) do rc
    engine_contracts(rc, restarts, syntax)
  end
end

@testset "ad hoc comparison loads a second language" begin
  rules = @theory x y z begin
    firstof(x, y, z) --> x
  end
  rows = compare(rules, :(firstof(a, b, c)); expected = :a, budgets = [2])
  @test Set(keys(rows)) == Set(["MT", "egg-sym", "egg-custom", "egglog"])
  @test all(r -> r.status == "ok" && length(r.trial.times) >= 2, values(rows))
  wrong = compare(rules, :(firstof(a, b, c)); expected = :b, budgets = [2])
  @test all(r -> r.status == "wrong_answer" && isnothing(r.trial), values(wrong))
end
