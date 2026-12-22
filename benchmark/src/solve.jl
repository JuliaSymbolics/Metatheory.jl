function tree_cost(x)
  x isa Expr || return 1
  cost = 1
  for i in (x.head === :call ? 2 : 1):length(x.args)
    cost += tree_cost(x.args[i])
  end
  cost
end

function oracle(c, answer, cost, proved)
  cost == tree_cost(answer) || return false
  proved === (c.kind == :proof) || return false
  # The registered sum accepts reassociation, but must still be a binary tree.
  if c.normalize !== identity
    cost == tree_cost(Metatheory.EGraphs.preprocess(c.expected)) || return false
  end
  accepts(c, answer)
end

# A round here is a reported search/apply/rebuild iteration. MT can satisfy a
# native goal during application; fixed-2 deliberately installs no such goal.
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

function mt_diagnostics(job, budgets = job.c.budgets)
  passes = []
  scalar = mt_solve(job, passes, budgets)
  (; passes, scalar)
end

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
