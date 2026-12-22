# Trials time a small scalar result. These checks use separate, untimed
# observations to decide whether MT or a Rust engine earned a trial.

"""
    tree_cost(x)

Count one node per literal or application, counting shared subtrees on each
occurrence. A call's callee names the node and is not another child. Thus
`firstof(a, b, c)` costs four and `a` costs one.
"""
function tree_cost(x)
  x isa Expr || return 1
  cost = 1
  for i in (x.head === :call ? 2 : 1):length(x.args)
    cost += tree_cost(x.args[i])
  end
  cost
end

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
    mt_solve(job, passes = nothing, budgets = job.c.budgets)

Run MT on the expanded Julia rules. Each pass gets a fresh graph. If the goal
remains unproved, seed the next pass with the smallest extracted expression.
A round is a search, application and rebuild iteration. MT can detect a proof
during application; `"fixed-2"` omits that early goal check.

Return `2 * cost + proved` as a cheap scalar for timing. With a `passes`
collection, also record the seed, answer, cost, rounds and stop for each pass.
A resource stop is recorded there but throws on the timed path.
"""
function mt_solve(job, passes = nothing, budgets = job.c.budgets)
  ex = job.c.input
  proof = job.c.kind == :proof
  poll = proof && job.profile == "solve"
  scalar = UInt64(0)
  for cap in budgets
    g = EGraph(ex)
    goal = proof ? addexpr!(g, true) : nothing
    reached = (graph::EGraph) -> in_same_class(graph, graph.root, goal)
    initial_proved = proof && reached(g)
    stop, rounds = :initial, 0
    if !(poll && initial_proved)
      params = backoff_params(cap, job.backoff, node_limit(job.profile))
      poll && (params.goal = reached)
      report = saturate!(g, job.mt_rules, params)
      stop, rounds = report.reason, report.iterations
    end
    proved = proof && reached(g)
    answer = extract!(g, astsize)
    cost = tree_cost(answer)
    scalar = UInt64(2cost + proved)
    resource_limit = stop in (:eclasslimit, :enodelimit, :timelimit)
    if !isnothing(passes)
      partial = stop == :enodelimit
      push!(passes, (; seed = render(ground_term(ex; seed = true)), initial_proved, proved,
                      answer = render(ground_term(answer)),
                      cost, rounds = rounds - partial, partial, stop = string(stop), resource_limit,
                      nodes = length(g.memo), classes = length(g.classes)))
    elseif resource_limit
      error("MT resource limit: $stop")
    end
    (proved || !proof) && break
    ex = answer
  end
  scalar
end

"""
    mt_diagnostics(job, budgets = job.c.budgets)

Collect MT's pass traces and scalar outside the clock. Supply `[1]` to see
whether a two-round control would already succeed after one round.
"""
function mt_diagnostics(job, budgets = job.c.budgets)
  passes = []
  scalar = mt_solve(job, passes, budgets)
  (; passes, scalar)
end

"""
    check_solve(job, d, control = nothing)

Return `"ok"` only for a valid solve trace. Check the original seed, each
restart against the preceding answer, pass and round limits, tree costs,
the final proof and answer, and the scalar returned to the timer.

For `"fixed-2"`, `control` must show one unproved round and the main trace
must show two rounds ending in proof. Neither may start proved. Resource
limits, inconsistent traces, missing proofs and wrong answers are unscored.
"""
function check_solve(job, d, control = nothing)
  c = job.c
  p = last(d.passes)
  any(t -> t.resource_limit, d.passes) && return "resource_limit"
  length(d.passes) <= length(c.budgets) || return "error"
  seed = decode(job.problem, render(job.problem.input))
  for (i, pass) in enumerate(d.passes)
    same_term(decode(job.problem, pass.seed), seed) && 0 <= pass.rounds <= c.budgets[i] || return "error"
    seed = decode(job.problem, pass.answer)
    pass.cost == tree_cost(seed) || return "wrong_answer"
  end
  if job.profile == "fixed-2"
    q = only(control.passes)
    q.resource_limit && return "resource_limit"
    !q.initial_proved && !q.proved && q.rounds == 1 && !p.initial_proved && p.rounds == 2 || return "wrong_answer"
  end
  c.kind == :proof && !p.proved && return "unproved"
  oracle(c, seed, p.cost, p.proved) && d.scalar == 2p.cost + p.proved ? "ok" : "wrong_answer"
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
