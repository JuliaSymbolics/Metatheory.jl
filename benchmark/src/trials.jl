# Local compare and CI workers share these measurements. Keep a portable trial
# only if the engine passes the same checks before and after timing.

"""
    trial_for(f, setup = nothing)

Build a BenchmarkTools benchmark with one evaluation of `f()` per sample,
up to 101 samples or one second by default. Run optional per-sample `setup()`
outside the clock.
"""
trial_for(f, setup = nothing) =
  @benchmarkable $f() setup=(isnothing($setup) || $setup()) evals=1 samples=101 seconds=1.0

result(status, diagnostics, trial = nothing) =
  (; status, oracle = status == "ok", diagnostics, trial = status == "ok" ? trial : nothing)

"""
    measure_native(c)

Check one native call before timing it for CI. Return the check with the
trial on success, or `"wrong_answer"` with no trial on failure. Native
saturation includes graph-size accounting in each sample.
"""
function measure_native(c)
  f = native_call(c)
  check = native_check(c, f())
  check.ok || return result("wrong_answer", check)
  result("ok", check, BenchmarkTools.run(trial_for(f)))
end

"""
    checked_trial(job, solve, observe, control; setup = nothing, clocks = nothing, samples = 101)

Validate an untimed observation against the case and any one-round control.
Warm up `solve` and require its scalar to match the observation before timing.
Run `setup` outside each sample, then check a new observation after the trial.

A failed check, including disagreement with cold egglog, returns diagnostics
without a trial. A warmup mismatch throws. Optional diagnostic `clocks` run
only after a successful final check.
"""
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

"""
    measure_mt(job; samples = 101)

Time the portable MT solve, collecting full traces separately. For `"fixed-2"`
first run an untimed one-round control with the same rules.
"""
function measure_mt(job; samples = 101)
  control = job.profile == "fixed-2" ? mt_diagnostics(job, [1]) : nothing
  observe() = (; trace = mt_diagnostics(job), parity = true)
  checked_trial(job, () -> mt_solve(job), observe, control; samples)
end

"""
    paired_clocks(rc, p, kind)

Compare Rust's inner timer with Julia's elapsed time around one RustCall for
batches of 1 and 16 solves. Stage egglog before either clock starts. Record
the pairs and flag a median gap above 1% of the inner time. These `"fixed-2"`
diagnostics never replace or adjust the scored trial.
"""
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

"""
    measure_rust(rc, job, kind; samples = 101)

Time one Julia-to-Rust call per sample, including insertion, search, extraction
and restarts. Prepare the handle and any one-round control before timing.
Stage fresh egglog passes in sample setup and check them against cold egglog
before and after timing. Only `"fixed-2"` collects paired clocks.
"""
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

Compare four runs of the same rewrite problem. Pass a registered case name
such as `"prop_logic/demorgan"` or supply a Julia theory and a quoted input.

The default `"solve"` profile can stop as soon as the goal is proved.
Registered cases with a `"fixed-2"` control must remain unproved after one
round and succeed after two. For your own case, `expected = true` requires
a proof; otherwise the extracted term must match `expected`, including leaf
types. Give one positive integer round limit per pass in `budgets`.

```julia
using Metatheory
rules = @theory x y z begin
  firstof(x, y, z) --> x
end
rows = Benchmarks.compare(rules, :(firstof(a, b, c)); expected = :a, budgets = [2])
rows["egg-custom"].status
```

Return a dictionary keyed by `"MT"`, `"egg-sym"`, `"egg-custom"` and `"egglog"`
(prepared). Each row has a `status`, a Boolean `oracle`, untimed `diagnostics`
and a BenchmarkTools `trial`. A failed check gives a status other than `"ok"`,
`oracle = false` and `trial = nothing`. Unknown or native-only names, unsupported
profiles or syntax, and empty or nonpositive budgets raise `ArgumentError`.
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
