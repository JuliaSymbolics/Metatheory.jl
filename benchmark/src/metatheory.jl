const STOPS =
  Dict(:goalreached => "goal", :saturated => "saturated", :timeout => "round_limit", :enodelimit => "node_limit")

# Run one pass per round limit, until the goal is proved. Without a goal, run one pass.
# A pass starts from the smallest term of the pass before. Return what each pass did.
function solve(case)
  passes = Pass[]
  input = case.input
  for limit in case.rounds
    g = EGraph(input)
    goal = isproof(case) ? addexpr!(g, true) : nothing
    proved(g) = !isnothing(goal) && in_same_class(g, g.root, goal)
    if proved(g)
      push!(passes, Pass(input, true, 0, "goal"))
      break
    end
    params = SaturationParams(;
      timeout = limit,
      goal = proved,
      enodelimit = NODE_LIMIT,
      eclasslimit = 0,
      scheduler = Schedulers.BackoffScheduler,
      schedulerparams = case.backoff,
      timer = false,
    )
    report = saturate!(g, case.theory, params)
    input = extract!(g, astsize)
    reached = report.reason === :goalreached
    push!(passes, Pass(input, reached, report.iterations, STOPS[report.reason]))
    (reached || !isproof(case)) && break
  end
  passes
end

measure_mt(case; samples = 101) = measure(case, () -> solve(case); samples)

function nested_expr(rng, level)
  letter() = Symbol(rand(rng, 'a':'z'))
  level == 0 && return letter()
  :(($(letter()))($(letter())) + $(letter()) + $(rand(rng, 1:100)) * $(nested_expr(rng, level - 1)))
end

const WHILE_10 = :((while x < 10
  x = x + 1
end;
x), $(Mem(:x => 3)))

function interpret(program, expected)
  g = EGraph(program)
  goal = addexpr!(g, expected)
  scheduler = Schedulers.SimpleScheduler
  saturate!(g, while_language, SaturationParams(; timeout = 100, scheduler, goal = g -> in_same_class(g, g.root, goal)))
  extract!(g, astsize)
end

function native_suite()
  suite = BenchmarkGroup()
  suite["egraph"]["constructor"] = @benchmarkable EGraph() evals = 100
  suite["egraph"]["addexpr"] = @benchmarkable EGraph($(nested_expr(Xoshiro(0), 2000)))
  suite["prop_logic"]["rewrite"] = @benchmarkable rewrite($IMPLICATION, $impl)
  suite["while_superinterpreter"]["while_10"] = @benchmarkable interpret($WHILE_10, 10)
  # The same problems as the Rust engines.
  for case in CASES
    suite["solve"][case.id] = @benchmarkable solve($case) evals = 1 samples = 101 seconds = 1
  end
  suite
end
