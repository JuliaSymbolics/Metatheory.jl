# Trials time a small scalar result. These checks use separate, untimed
# observations to decide whether MT or a Rust engine earned a trial.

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

"""
    tree_cost(x)

Count the nodes of an answer to check the cost an engine reports for it. A
call's callee names the node and is not another child: `firstof(a, b, c)`
costs four and `a` costs one.
"""
tree_cost(x) = 1 + sum(tree_cost, subterms(x); init = 0)

"""
    oracle(c, answer, cost, proved)

Require the reported cost to match the extracted tree, the proof flag to
match the task and the typed answer to match the case. The registered sum
allows regrouping and reordering, but its cost before normalization must
still match the binary tree MT inserts.
"""
function oracle(c, answer, cost, proved)
  cost == tree_cost(answer) || return false
  proved === (c.kind == :proof) || return false
  if c.normalize !== identity
    cost == tree_cost(Metatheory.EGraphs.preprocess(c.expected)) || return false
  end
  accepts(c, answer)
end

"""
    mt_solve(job, passes = nothing)

Run MT on the directed Julia rules. Each pass gets a fresh graph. If the goal
remains unproved, seed the next pass with the smallest extracted expression.
A round is a search, application and rebuild iteration. MT can detect a proof
during application.

Return `2 * cost + proved` as a cheap scalar for timing. With a `passes`
collection, also record the seed, answer, cost, rounds and stop for each pass.
A resource stop is recorded there but throws on the timed path.
"""
function mt_solve(job, passes = nothing)
  scalar = UInt64(0)
  params = backoff_params(job.backoff, NODE_LIMIT)
  goal = job.c.kind == :proof ? true : nothing
  solve(job.mt_rules, job.c.input, job.c.budgets, params; goal) do pass
    (; g, report, term, initial_proved, proved) = pass
    cost = tree_cost(term)
    stop, rounds = isnothing(report) ? (:initial, 0) : (report.reason, report.iterations)
    scalar = UInt64(2cost + proved)
    resource_limit = stop in (:eclasslimit, :enodelimit, :timelimit)
    if !isnothing(passes)
      partial = stop == :enodelimit
      push!(passes, (; seed = render(seeded(pass.seed)), initial_proved, proved,
                      answer = render(term),
                      cost, rounds = rounds - partial, partial, stop = string(stop), resource_limit,
                      nodes = length(g.memo), classes = length(g.classes)))
    elseif resource_limit
      error("MT resource limit: $stop")
    end
  end
  scalar
end

"""
    mt_diagnostics(job)

Collect MT's pass traces and scalar outside the clock.
"""
function mt_diagnostics(job)
  passes = []
  scalar = mt_solve(job, passes)
  (; passes, scalar)
end

"""
    check_solve(job, trace)

Return `"ok"` only for a valid solve trace. Check the original seed, each
restart against the preceding answer, pass and round limits, tree costs,
the final proof and answer, and the scalar returned to the timer. Resource
limits, inconsistent traces, missing proofs and wrong answers are unscored.
"""
function check_solve(job, trace)
  case = job.c
  any(pass -> pass.resource_limit, trace.passes) && return "resource_limit"
  length(trace.passes) <= length(case.budgets) || return "error"
  seed = job.problem.input
  for (pass, budget) in zip(trace.passes, case.budgets)
    same_term(decode(job.problem, pass.seed), seed) && 0 <= pass.rounds <= budget || return "error"
    seed = decode(job.problem, pass.answer)
    pass.cost == tree_cost(seed) || return "wrong_answer"
  end
  (; cost, proved) = last(trace.passes)
  case.kind == :proof && !proved && return "unproved"
  oracle(case, seed, cost, proved) && trace.scalar == 2cost + proved ? "ok" : "wrong_answer"
end

"""
    same_trace(job, cold, prepared)

Check that preparing egglog's empty graph changed no facts and found no
matches. Cold and prepared runs must agree on seeds, initial state, steps,
stops, costs, proofs and scalar. Restart terms must agree exactly. For a final
simplification, check both answers against the case so the registered sum
can have two different acceptable orderings.
"""
function same_trace(job, cold, prepared)
  cold.scalar == prepared.scalar && length(cold.passes) == length(prepared.passes) || return false
  for (i, (a, b)) in enumerate(zip(cold.passes, prepared.passes))
    prime = b.priming
    prime.before == prime.after == prime.matches == 0 && !prime.updated || return false
    for key in (:initial_tuples, :initial_proved, :steps, :rounds, :stop, :resource_limit, :proved, :cost)
      getproperty(a, key) == getproperty(b, key) || return false
    end
    same_term(decode(job.problem, a.seed), decode(job.problem, b.seed)) || return false
    if job.c.kind == :math && i == length(cold.passes)
      all(p -> oracle(job.c, decode(job.problem, p.answer), p.cost, p.proved), (a, b)) || return false
    else
      same_term(decode(job.problem, a.answer), decode(job.problem, b.answer)) || return false
    end
  end
  true
end
