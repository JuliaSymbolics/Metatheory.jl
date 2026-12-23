# Local `compare` and the PR table share these measurements. Keep a trial only
# if the engine passes the same checks before and after timing.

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
    checked_trial(job, solve, observe; setup = nothing, samples = 101)

Validate an untimed observation against the case.
Warm up `solve` and require its scalar to match the observation before timing.
Run `setup` outside each sample, then check a new observation after the trial.

A failed check, including disagreement with cold egglog, returns diagnostics
without a trial. A warmup mismatch throws.
"""
function checked_trial(job, solve, observe; setup = nothing, samples = 101)
  function validate(observation)
    status = check_solve(job, observation.trace)
    status == "ok" && !observation.parity ? "incompatible" : status
  end
  before = observe()
  status = validate(before)
  status == "ok" || return result(status, (; before))
  isnothing(setup) || setup()
  solve() == before.trace.scalar || error("$(job.c.id): warmup mismatch")
  trial = BenchmarkTools.run(trial_for(solve, setup); samples)
  after = observe()
  result(validate(after), (; before, after), trial)
end

"""
    measure_mt(job; samples = 101)

Time the portable MT solve, collecting full traces separately.
"""
function measure_mt(job; samples = 101)
  observe() = (; trace = mt_diagnostics(job), parity = true)
  checked_trial(job, () -> mt_solve(job), observe; samples)
end

"""
    measure_rust(rc, job, kind; samples = 101)

Time one Julia-to-Rust call per sample, including insertion, search, extraction
and restarts. Stage fresh egglog passes in sample setup and check them against
cold egglog before and after timing.
"""
function measure_rust(rc, job, kind; samples = 101)
  with_prepared(rc, kind, job.payload) do p
    solve_case = rc.solve_case
    solve() = RustCall.unwrap(solve_case(p))
    setup = kind == 3 ? () -> stage_egglog(rc, p) : nothing
    function run_trial(cold)
      function observe()
        trace = diagnostics(rc, p)
        fresh = isnothing(cold) ? nothing : diagnostics(rc, cold)
        parity = isnothing(cold) || same_trace(job, fresh, trace)
        (; trace, fresh, parity)
      end
      checked_trial(job, solve, observe; setup, samples)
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
    compare(id::AbstractString)
    compare(theory, input; expected, budgets)

Compare four runs of the same rewrite problem. Pass a registered case name
such as `"prop_logic/demorgan"` or supply a Julia theory and a quoted input.

For your own case, `expected = true` requires a proof; otherwise the extracted
term must match `expected`, including leaf types. Give one positive integer
round limit per pass in `budgets`.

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
syntax, and empty or nonpositive budgets raise `ArgumentError`.
"""
function compare(id::AbstractString)
  records = portable_cases()
  i = findfirst(c -> c.id == id, records)
  isnothing(i) && throw(ArgumentError("unknown or native-only benchmark: $id"))
  compare(portable_job(records[i]))
end

function compare(theory, input; expected, budgets)
  compare(portable_job(problem("local", theory, input; expected, budgets)))
end
