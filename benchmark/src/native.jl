backoff_params(schedulerparams, enodelimit = 15_000) = SaturationParams(;
  enodelimit, eclasslimit = 15_000, scheduler = Schedulers.BackoffScheduler,
  schedulerparams, timer = false)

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

function native_call(case)
  x, t = case.input, case.theory
  case.kind == :constructor && return () -> EGraph()
  case.kind == :addexpr && return () -> EGraph(x)
  case.kind == :rewrite && return () -> rewrite(x, t)
  case.kind in (:math, :proof, :interpreter) && return () -> native_solve(case)
  error("unknown native case $(case.id)")
end

function native_check(case, result)
  case.kind == :constructor && return length(result.memo) == 0
  case.kind == :addexpr && return !isempty(result[result.root].nodes)
  case.kind == :rewrite && return accepts(case, result)
  answer, proved = result
  (case.kind == :math || proved) && accepts(case, answer)
end

function native_suite(cases)
  suite = BenchmarkGroup()
  # Same theory, input and round limits as the Rust engines.
  solves = suite["solve"] = BenchmarkGroup()
  for case in cases
    group, key = split(case.id, '/')
    haskey(suite, group) || (suite[group] = BenchmarkGroup())
    suite[group][key] = trial_for(native_call(case))
    isempty(case.budgets) && continue
    job = Job(case)
    solves[case.id] = trial_for(() -> mt_solve(job))
  end
  suite
end
