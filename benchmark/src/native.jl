# The MT suite. Its `solve` group times the same work as the cross-engine trials.
# The other solves are native regressions.

"""
    backoff_params(schedulerparams, enodelimit = 15_000)

Configure MT's backoff scheduler; `solve` sets the iteration limit of each
pass. Native and portable calls both cap classes at 15,000, independently of
the node limit. Disable MT's internal timer during measurement.
"""
backoff_params(schedulerparams, enodelimit = 15_000) = SaturationParams(;
  enodelimit, eclasslimit = 15_000, scheduler = Schedulers.BackoffScheduler,
  schedulerparams, timer = false)

"""
    native_solve(case)

Solve `case` with its original Julia theory. Return the last term and whether
the last graph proved the goal.
"""
function native_solve(case)
  params = case.kind == :interpreter ? SaturationParams(scheduler = Schedulers.SimpleScheduler) :
           backoff_params(backoff_settings(case.kind == :proof))
  goal = case.kind == :math ? nothing : case.expected
  proved = false
  answer = solve(case.theory, case.input, fill(case.timeout, case.passes), params; goal) do pass
    proved = pass.proved
  end
  answer, proved
end

"""
    native_call(case)

Choose the zero-argument function to benchmark for `case` before timing.
Graph operations return graphs, rewriting returns a term, and saturation
returns an answer and whether the goal was proved.
"""
function native_call(case)
  x, t = case.input, case.theory
  case.kind == :constructor && return () -> EGraph()
  case.kind == :addexpr && return () -> EGraph(x)
  case.kind == :rewrite && return () -> rewrite(x, t)
  case.kind in (:math, :proof, :interpreter) && return () -> native_solve(case)
  error("unknown native case $(case.id)")
end

"""
    native_check(case, result)

Check one untimed native result. Construction needs an empty memo, insertion a
populated root, and rewriting or saturation the expected answer. Proofs and the
interpreter also need a successful goal check.
"""
function native_check(case, result)
  case.kind == :constructor && return length(result.memo) == 0
  case.kind == :addexpr && return !isempty(result[result.root].nodes)
  case.kind == :rewrite && return accepts(case, result)
  answer, proved = result
  (case.kind == :math || proved) && accepts(case, answer)
end

"""
    native_suite(records)

Build the MT-only `BenchmarkGroup` returned by `benchmark/benchmarks.jl`.
Each `group/key` case becomes a benchmarkable call at `suite[group][key]`.
`suite["solve"][id]` runs a portable case with the rules and round limits that
the Rust engines get. Building the group neither runs trials nor loads Rust.
"""
function native_suite(records)
  suite = BenchmarkGroup()
  solves = suite["solve"] = BenchmarkGroup()
  for case in records
    group, key = split(case.id, '/')
    haskey(suite, group) || (suite[group] = BenchmarkGroup())
    suite[group][key] = trial_for(native_call(case))
    isempty(case.budgets) && continue
    job = portable_job(case)
    solves[case.id] = trial_for(() -> mt_solve(job))
  end
  suite
end
