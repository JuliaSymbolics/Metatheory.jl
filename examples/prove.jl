"""
    solve(on_pass, t, ex, timeouts, params; goal = nothing, poll = true)

Rewrite `ex` with theory `t` and return the smallest term found. Each entry of `timeouts` is
the iteration limit of one pass. A pass uses a fresh e-graph and starts from the smallest
term of the pass before. Stop once `goal` is proved equal to the input. Without a goal, run
one pass.

`on_pass` receives what each pass did. If the goal holds before saturation, the pass skips it
and `report` is `nothing`. With `poll = false`, every pass saturates and does not stop early
when it reaches the goal.
"""
function solve(on_pass, t, ex, timeouts, params; goal = nothing, poll = true)
  proving = !isnothing(goal)
  for timeout in timeouts
    g = EGraph(ex)
    target = proving ? addexpr!(g, goal) : g.root
    reached = (g::EGraph) -> proving && in_same_class(g, g.root, target)
    initial_proved = reached(g)
    params.timeout = timeout
    params.goal = poll ? reached : (::EGraph) -> false
    report = poll && initial_proved ? nothing : saturate!(g, t, params)
    proved = reached(g)
    extractor = Metatheory.EGraphs.Extractor(g, astsize)
    term = extractor()
    cost = Int(extractor.costs[find(g, g.root)])
    on_pass((; g, report, seed = ex, term, cost, initial_proved, proved))
    ex = term
    (proved || !proving) && break
  end
  ex
end

"Rewrite `ex` in up to `steps` passes, trying to prove it equal to `true`."
prove(t, ex, steps = 1, timeout = 10, params = SaturationParams(
  timeout = timeout,
  scheduler = Schedulers.BackoffScheduler,
  schedulerparams = (match_limit = 6000, ban_length = 5),
  timer = false,
)) = solve(Returns(nothing), t, ex, fill(params.timeout, steps), params; goal = true)

function test_equality(t, exprs...; params = SaturationParams(), g = EGraph())
  length(exprs) == 1 && return true
  ids = [addexpr!(g, ex) for ex in exprs]
  params = deepcopy(params)
  params.goal = (g::EGraph) -> in_same_class(g, ids...)

  report = saturate!(g, t, params)
  goal_reached = params.goal(g)

  if !(report.reason === :saturated) && !goal_reached
    return false # failed to prove
  end
  goal_reached
end
