# Rewrite `ex` with theory `t`, using a fresh e-graph for each entry of `timeouts`. A pass starts from the
# smallest term of the pass before. Stop once `goal` is proved equal to the input. Without a goal, run one pass.
function solve(on_pass, t, ex, timeouts, params; goal = nothing)
  proving = !isnothing(goal)
  for timeout in timeouts
    g = EGraph(ex)
    target = proving ? addexpr!(g, goal) : g.root
    reached = (g::EGraph) -> proving && in_same_class(g, g.root, target)
    initial_proved = reached(g)
    params.timeout = timeout
    params.goal = reached
    report = initial_proved ? nothing : saturate!(g, t, params)
    proved = reached(g)
    term = extract!(g, astsize)
    on_pass((; g, report, seed = ex, term, initial_proved, proved))
    ex = term
    (proved || !proving) && break
  end
  ex
end

# The callee of a call names its node and is not counted: `firstof(a, b, c)` costs four.
tree_cost(x) = 1 + sum(tree_cost, subterms(x); init = 0)

function is_correct(case, answer, cost, proved)
  cost == tree_cost(answer) || return false
  proved === (case.kind == :proof) || return false
  if case.normalize !== identity
    cost == tree_cost(Metatheory.EGraphs.preprocess(case.expected)) || return false
  end
  accepts(case, answer)
end

# Return `2cost + proved`, a cheap value to compare with the trace. Given `passes`, record a trace of each pass.
function mt_solve(job, passes = nothing)
  scalar = UInt64(0)
  params = backoff_params(job.backoff, NODE_LIMIT)
  goal = job.case.kind == :proof ? true : nothing
  solve(job.mt_rules, job.case.input, job.case.budgets, params; goal) do pass
    (; g, report, term, initial_proved, proved) = pass
    cost = tree_cost(term)
    stop, rounds = isnothing(report) ? (:initial, 0) : (report.reason, report.iterations)
    scalar = UInt64(2cost + proved)
    resource_limit = stop in (:eclasslimit, :enodelimit, :timelimit)
    if !isnothing(passes)
      partial = stop == :enodelimit
      push!(passes, (; seed = egg_syntax(seeded(pass.seed)), initial_proved, proved,
                      answer = egg_syntax(term),
                      cost, rounds = rounds - partial, partial, stop = string(stop), resource_limit,
                      nodes = length(g.memo), classes = length(g.classes)))
    elseif resource_limit
      error("MT resource limit: $stop")
    end
  end
  scalar
end

function mt_diagnostics(job)
  passes = []
  scalar = mt_solve(job, passes)
  (; passes, scalar)
end

function check_solve(job, trace)
  case = job.case
  any(pass -> pass.resource_limit, trace.passes) && return "resource_limit"
  length(trace.passes) <= length(case.budgets) || return "error"
  seed = job.input
  for (pass, budget) in zip(trace.passes, case.budgets)
    same_term(decode(job.constructors, pass.seed), seed) && 0 <= pass.rounds <= budget || return "error"
    seed = decode(job.constructors, pass.answer)
    pass.cost == tree_cost(seed) || return "wrong_answer"
  end
  (; cost, proved) = last(trace.passes)
  case.kind == :proof && !proved && return "unproved"
  is_correct(case, seed, cost, proved) && trace.scalar == 2cost + proved ? "ok" : "wrong_answer"
end
