# Keep a trial only if the engine passes the same checks before and after timing.

"""
    trial_for(f, setup = nothing)

Build a BenchmarkTools benchmark with one evaluation of `f()` per sample,
up to 101 samples or one second by default. Run optional per-sample `setup()`
outside the clock.
"""
trial_for(f, setup = nothing) =
  @benchmarkable $f() setup=(isnothing($setup) || $setup()) evals=1 samples=101 seconds=1.0

struct Result
  status::String
  diagnostics::Any
  trial::Union{BenchmarkTools.Trial,Nothing}   # nothing unless the status is "ok"
end
passed(result::Result) = result.status == "ok"

"""
    checked_trial(job, solve, observe; setup = nothing, samples = 101)

Check the trace of an untimed solve against the case. Warm up `solve` and
require its scalar to match that trace before timing. Run `setup` outside each
sample, then check a new trace after the trial.

A failed check returns diagnostics without a trial. A warmup mismatch throws.
"""
function checked_trial(job, solve, observe; setup = nothing, samples = 101)
  before = observe()
  status = check_solve(job, before)
  status == "ok" || return Result(status, (; before), nothing)
  isnothing(setup) || setup()
  solve() == before.scalar || error("$(job.case.id): warmup mismatch")
  trial = BenchmarkTools.run(trial_for(solve, setup); samples)
  after = observe()
  status = check_solve(job, after)
  Result(status, (; before, after), status == "ok" ? trial : nothing)
end

measure_mt(job; samples = 101) = checked_trial(job, () -> mt_solve(job), () -> mt_diagnostics(job); samples)

struct Comparison
  id::String
  results::Vector{Pair{String,Result}}   # MT first
end
passed(comparison::Comparison) = all(passed ∘ last, comparison.results)
function Base.getindex(comparison::Comparison, engine)
  i = findfirst(==(engine) ∘ first, comparison.results)
  isnothing(i) ? throw(KeyError(engine)) : last(comparison.results[i])
end

function time_cell(result, mt_time = nothing)
  passed(result) || return result.status
  t = median(result.trial.times)
  isnothing(mt_time) ? prettytime(t) : @sprintf("%s (%.2f×)", prettytime(t), t / mt_time)
end

function Base.show(io::IO, ::MIME"text/plain", comparison::Comparison)
  (_, mt), engines... = comparison.results
  mt_time = passed(mt) ? median(mt.trial.times) : nothing
  print(io, comparison.id, "\n  ", rpad("MT", 12), time_cell(mt))
  for (engine, result) in engines
    print(io, "\n  ", rpad(engine, 12), time_cell(result, mt_time))
  end
end
