include("compare.jl")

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
      params = SaturationParams(timeout = cap, scheduler = Schedulers.SimpleScheduler,
        timer = false, enodelimit = node_limit(job.profile), eclasslimit = 15000)
      poll && (params.goal = reached)
      report = saturate!(g, job.rules, params)
      stop, rounds = report.reason, report.iterations
    end
    proved = proof && reached(g)
    answer = extract!(g, astsize)
    cost = tree_cost(answer)
    scalar = UInt64(2cost + proved)
    resource_limit = stop in (:eclasslimit, :enodelimit, :timelimit)
    if !isnothing(passes)
      partial = stop == :enodelimit
      push!(passes, (; seed = render(ex), initial_proved, proved, answer = render(answer),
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
  seed = c.input
  for (i, pass) in enumerate(d.passes)
    isequal(decode(pass.seed), seed) && 0 <= pass.rounds <= c.budgets[i] || return "error"
    seed = decode(pass.answer)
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

result(status, diagnostics) = (; status, oracle = status == "ok", diagnostics)

function measure_native(c, save)
  f = native_call(c)
  check = native_check(c, f())
  check.ok || return result("wrong_answer", check)
  save(BenchmarkTools.run(trial_for(f)))
  result("ok", check)
end

function measure_mt(job, save)
  control = job.profile == "fixed-2" ? mt_diagnostics(job, [1]) : nothing
  trace = mt_diagnostics(job)
  status = check_solve(job, trace, control)
  if status == "ok"
    f = () -> mt_solve(job)
    f() == trace.scalar || error("MT warmup mismatch")
    save(BenchmarkTools.run(trial_for(f)))
  end
  result(status, (; trace, control))
end
