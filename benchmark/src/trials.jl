trial_for(f, setup = nothing) =
  @benchmarkable $f() setup=(isnothing($setup) || $setup()) evals=1 samples=101 seconds=1.0

result(status, diagnostics, trial = nothing) =
  (; status, oracle = status == "ok", diagnostics, trial = status == "ok" ? trial : nothing)

function measure_native(c)
  f = native_call(c)
  check = native_check(c, f())
  check.ok || return result("wrong_answer", check)
  result("ok", check, BenchmarkTools.run(trial_for(f)))
end

# Every portable engine goes through the same gate, including local comparisons.
function checked_trial(job, solve, observe, control; setup = nothing, clocks = nothing, samples = 101)
  function validate(observation)
    status = check_solve(job, observation.trace, control)
    status == "ok" && !observation.parity ? "incompatible" : status
  end
  before = observe()
  status = validate(before)
  status == "ok" || return result(status, (; before, control))
  isnothing(setup) || setup()
  solve() == before.trace.scalar || error("$(job.c.id): warmup mismatch")
  trial = BenchmarkTools.run(trial_for(solve, setup); samples)
  after = observe()
  status = validate(after)
  paired = status == "ok" && !isnothing(clocks) ? clocks() : nothing
  result(status, (; before, after, control, clocks = paired), trial)
end

function measure_mt(job; samples = 101)
  control = job.profile == "fixed-2" ? mt_diagnostics(job, [1]) : nothing
  observe() = (; trace = mt_diagnostics(job), parity = true)
  checked_trial(job, () -> mt_solve(job), observe, control; samples)
end

function paired_clocks(rc, p, kind)
  measure_ns = rc.measure_ns
  function pair(n)
    kind == 3 && stage_egglog(rc, p, n)
    start = time_ns()
    inner = RustCall.unwrap(measure_ns(p, UInt64(n)))
    outer = time_ns() - start
    (; inner, outer, gap = Int(outer) - Int(inner))
  end
  map((1, 16)) do n
    for _ in 1:5
      pair(n)
    end
    pairs = [pair(n) for _ in 1:(n == 1 ? 201 : 31)]
    fraction = median(x.gap / x.inner for x in pairs)
    (; n, pairs, fraction, call_inclusive = fraction > 0.01)
  end
end

function measure_rust(rc, job, kind; samples = 101)
  control = nothing
  if job.profile == "fixed-2"
    payload = JSON.json(request(job; budgets = [1]))
    control = with_prepared(p -> diagnostics(rc, p), rc, kind, payload)
  end
  with_prepared(rc, kind, job.payload) do p
    solve_case = rc.solve_case
    solve() = RustCall.unwrap(solve_case(p))
    setup = kind == 3 ? () -> stage_egglog(rc, p) : nothing
    clocks = job.profile == "fixed-2" ? () -> paired_clocks(rc, p, kind) : nothing
    function run_trial(cold)
      function observe()
        trace = diagnostics(rc, p)
        fresh = isnothing(cold) ? nothing : diagnostics(rc, cold)
        parity = isnothing(cold) || same_trace(job, fresh, trace)
        (; trace, fresh, parity)
      end
      checked_trial(job, solve, observe, control; setup, clocks, samples)
    end
    kind == 3 ? with_prepared(run_trial, rc, 2, job.payload) : run_trial(nothing)
  end
end

function compare(job::NamedTuple)
  with_rust(egg_language((job,))) do rc
    rows = Dict{String,NamedTuple}("MT" => measure_mt(job))
    for (name, kind) in RUST_KINDS
      rows[name] = measure_rust(rc, job, kind)
    end
    rows
  end
end

"""
    compare(id::AbstractString; profile = "solve")
    compare(theory, input; expected, budgets)

Check and time MT, both egg representations and prepared egglog. Each engine's
result contains its status, diagnostics and (only on success) BenchmarkTools trial.
`expected = true` requires a proof. `budgets` gives positive round caps per pass.
"""
function compare(id::AbstractString; profile = "solve")
  records = portable_cases(rewrite(ORIGINAL, impl))
  i = findfirst(c -> c.id == id, records)
  isnothing(i) && throw(ArgumentError("unknown or native-only benchmark: $id"))
  compare(portable_job(records[i], profile))
end

function compare(theory, input; expected, budgets)
  compare(portable_job(problem("local", theory, input; expected, budgets)))
end
