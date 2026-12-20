@testset "portable rules and typed terms" begin
  r = @rule (~a + ~b) == (~b + ~a)
  pair = portable("commute", [r])
  @test length(pair) == 2
  @test render(pair[1].left) == render(pair[2].left) == "(Add ?v1 ?v2)"
  @test render(pair[1].right) == render(pair[2].right) == "(Add ?v2 ?v1)"
  for folds in (PROP_FOLDS, CALC_FOLDS)
    rows = portable("fold", folds)
    @test length(rows) == 18
    for row in rows
      source = only(filter(r -> r.left.name == row.left.name, folds))
      xs = [x.head for x in row.left.children]
      @test source.right_fun(nothing, nothing, xs...) === row.right.head
    end
  end
  terms = Any[true, 1, Symbol("true"), false, 0, -1, Expr(:call, :-, 1), :(p && q), :(p || q)]
  @test allunique(render.(terms))
  @test_throws ArgumentError render(:ub) # Sub is a binary constructor.
  for x in terms, log in (true, false)
    @test isequal(decode(render(x, log)), x)
  end
  for r in [(@rule f(~x) --> true), (@rule inv(~x::Bool) --> true), (@rule inv(~~x) --> true),
            (@rule inv(~x) != ~x), (@rule inv(~x) => 1), (@rule inv(~x, ~y) --> 1),
            (@rule (~f)(~x) --> true), (@rule inv(~x) --> 1.5)]
    @test_throws "unsupported-case rule 1" portable("unsupported-case", [r])
  end
  math = first(suite.records)
  @test oracle(math, :((d + b) + a), 5, false)
  @test !oracle(math, :((a + b) + b), 5, false)
  @test !oracle(math, :(a + b), 3, false)
  @test !oracle(suite.records[3], 1, 1, true)
  @test !oracle(suite.records[3], true, 1, false)
end

function fixture(input, budgets)
  rules = @theory x begin
    !(!(!x)) --> inv(x)
    inv(x) --> true
  end
  c = Case("control", :proof, rules, input, true, 1, 1, budgets)
  portable_job(c, rules, "solve")
end

function exercise(job, kind)
  fixed = job.profile == "fixed-2"
  if isnothing(kind)
    d = mt_diagnostics(job)
    control = fixed ? mt_diagnostics(job, [1]) : nothing
    if !any(p -> p.resource_limit, d.passes)
      @test mt_solve(job) == mt_solve(job) == d.scalar
    end
    return d, control
  end
  with_prepared(kind, job.payload) do p
    control = rust_control(job, kind)
    d = diagnostics(p)
    if !any(t -> t.resource_limit, d.passes)
      kind == 3 && stage_egglog(p, 2)
      @test rust_solve(p) == rust_solve(p) == d.scalar
    end
    after = diagnostics(p)
    @test d.scalar == after.scalar
    if kind == 3
      with_prepared(2, job.payload) do cold
        fresh = diagnostics(cold)
        @test same_trace(job.c, fresh, d)
        @test same_trace(job.c, diagnostics(cold), after)
        first(fresh.passes)["initial_tuples"] += 1
        @test !same_trace(job.c, fresh, d)
      end
    end
    d, control
  end
end

@testset "fallible Rust handles" begin
  job = first(suite.jobs)
  for kind in (0, 1, 3)
    @test_throws ErrorException prepare(kind, "{")
    if kind != 3
      for bad in ("(Bogus Sa)", "(Mul Sa)", "Not")
        data = JSON.parse(job.payload)
        data["input"] = bad
        @test_throws ErrorException prepare(kind, JSON.json(data))
      end
    end
    p = prepare(kind, job.payload)
    try
      kind == 3 && stage_egglog(p)
      @test rust_solve(p) == 10
    finally
      finalize(p)
    end
    @test_throws RustCall.RustError rust_solve(p)
  end
end

@testset "backoff defers all matches without a premature fixpoint" begin
  rules = @theory x begin
    !x --> true
  end
  # Four matches exceed thresholds 1 and 2. Idle bans fast-forward, and the
  # rule can fire on the third round with threshold 4.
  for cap in (2, 3)
    c = Case("control", :proof, rules, :(!(!(!(!p)))), true, 1, cap, [cap])
    job = portable_job(c, rules, "solve"; backoff = (; match_limit = 1, ban_length = 5))
    for kind in (nothing, 0, 1, 3)
      d, _ = exercise(job, kind)
      pass = only(d.passes)
      @test pass.rounds == cap
      @test pass.proved == (cap == 3)
    end
  end
end

@testset "bounded solves and controls" begin
  for kind in (nothing, 0, 1, 3)
    for job in suite.jobs
      d, control = exercise(job, kind)
      status = check_solve(job, d, control)
      @info "solve" kind job.c.id job.profile status stops=[(p.stop, p.rounds, p.proved) for p in d.passes]
      @test status == "ok"
      if job.profile == "fixed-2"
        @test !only(control.passes).proved && only(control.passes).rounds == 1
        @test only(d.passes).proved && only(d.passes).rounds == 2
      end
      if length(d.passes) == 2
        @test decode(d.passes[1].answer) == decode(d.passes[2].seed)
      end
    end
    if kind in (0, 1)
      limited = fixture(:(!(!(!p))), [1, 1])
      request_data = JSON.parse(limited.payload)
      request_data["node_limit"] = 1
      with_prepared(kind, JSON.json(request_data)) do p
        @test check_solve(limited, diagnostics(p)) == "resource_limit"
        @test_throws ErrorException rust_solve(p)
      end
    end
    start, _ = exercise(fixture(true, [1]), kind)
    @test only(start.passes).initial_proved && only(start.passes).rounds == 0
    unreachable = fixture(:p, [1, 1])
    d, _ = exercise(unreachable, kind)
    @test check_solve(unreachable, d) == "unproved"
    @test length(d.passes) == 2
    forced = fixture(:(!(!(!p))), [1, 1])
    d, _ = exercise(forced, kind)
    @test check_solve(forced, d) == "ok"
    @test length(d.passes) == 2
    a, b = d.passes
    @test !a.proved && b.proved && b.rounds == 1
    @test decode(a.answer) == decode(b.seed) == :(inv(p))
  end
end
