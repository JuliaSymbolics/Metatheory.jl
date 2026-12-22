# BenchmarkTools and the MT worker use these native calls for regressions.
# Unlike the cross-engine trials, native solves count graph sizes on the clock.

"""
    EGraphSize()

Start empty counters for classes, nodes, memo entries and iterations. Each
completed pass adds its own graph totals, not just the size of the final graph.
"""
mutable struct EGraphSize
  n_classes::Int
  n_nodes::Int
  n_memo::Int
  iterations::Int
  EGraphSize() = new(0, 0, 0, 0)
end

function add!(s::EGraphSize, g::EGraph, iterations = 0)
  s.n_classes += length(g.classes)
  s.n_nodes += sum((length(c.nodes) for c in values(g.classes)); init = 0)
  s.n_memo += length(g.memo)
  s.iterations += iterations
  s
end

"""
    backoff_params(timeout, schedulerparams, enodelimit = 15_000)

Configure MT's backoff scheduler for at most `timeout` iterations. Native and
portable calls on this path both cap classes at 15,000, independently of the
node limit. Disable MT's internal timer during measurement.
"""
backoff_params(timeout, schedulerparams, enodelimit = 15_000) = SaturationParams(;
  timeout, enodelimit, eclasslimit = 15_000, scheduler = Schedulers.BackoffScheduler,
  schedulerparams, timer = false)

"""
    simplify(ex, theory, timeout)

Run one native simplification pass. Return the smallest expression by AST
size, the graph counters and `nothing` in place of a proof flag.
"""
function simplify(ex, theory, timeout)
  g = EGraph(ex)
  report = saturate!(g, theory, backoff_params(timeout, backoff_settings(false)))
  extract!(g, astsize), add!(EGraphSize(), g, report.iterations), nothing
end

"""
    prove(t, ex, steps, timeout)

Try to equate `ex` with `true` in up to `steps` native passes of `timeout`
iterations each. Start each fresh graph from the previous extraction, stopping
when it is no longer an expression. Return the last term, cumulative graph
counters and whether the last graph proved the goal.
"""
function prove(t, ex, steps, timeout)
  params = backoff_params(timeout, backoff_settings(true))
  size = EGraphSize()
  proved = false
  for _ in 1:steps
    g = EGraph(ex)
    ids = [addexpr!(g, true), g.root]
    params.goal = (g::EGraph) -> in_same_class(g, ids...)
    report = saturate!(g, t, params)
    ex = extract!(g, astsize)
    add!(size, g, report.iterations)
    proved = params.goal(g)
    TermInterface.isexpr(ex) || break
  end
  ex, size, proved
end

"""
    bench_while_superinterpreter(expr, expected, timeout)

Run the native-only while language with its simple scheduler and Julia memory
values. Return the extraction, graph counters and whether the program reached
the same equivalence class as `expected`.
"""
function bench_while_superinterpreter(expr, expected, timeout)
  g = EGraph()
  g.root = id = addexpr!(g, expr)
  target = addexpr!(g, expected)
  goal = (g::EGraph) -> in_same_class(g, id, target)
  params = SaturationParams(; timeout, goal, scheduler = Schedulers.SimpleScheduler)
  report = saturate!(g, while_language, params)
  extract!(g, astsize), add!(EGraphSize(), g, report.iterations), goal(g)
end

"""
    native_call(c)

Choose the zero-argument function to benchmark for case `c` before timing.
Graph operations return graphs, rewriting returns a term, and saturation
returns an answer with size and proof information for `native_check`.
"""
function native_call(c)
  x, t, n, cap, expected = c.input, c.theory, c.passes, c.timeout, c.expected
  c.kind == :constructor && return () -> EGraph()
  c.kind == :addexpr && return () -> EGraph(x)
  c.kind == :rewrite && return () -> rewrite(x, t)
  c.kind == :math && return () -> simplify(x, t, cap)
  c.kind == :proof && return () -> prove(t, x, n, cap)
  c.kind == :interpreter && return () -> bench_while_superinterpreter(x, expected, cap)
  error("unknown native case $(c.id)")
end

"""
    native_check(c, result)

Check one untimed native result and return `ok` with evidence for the worker.
Construction needs an empty memo, insertion a populated root, and rewriting
or saturation the expected answer. Proofs and the interpreter also need a
successful goal check.
"""
function native_check(c, result)
  if c.kind == :rewrite
    return (ok = accepts(c, result), answer = flatten_input(result))
  elseif result isa EGraph
    size = add!(EGraphSize(), result)
    ok = c.kind == :constructor ? size.n_memo == 0 : !isempty(result[result.root].nodes)
    return (; ok, size)
  end
  answer, size, proved = result
  ok = (c.kind == :math || proved) && accepts(c, answer)
  (; ok, size, proved, answer = string(answer))
end

"""
    native_suite(records)

Build the MT-only `BenchmarkGroup` returned by `benchmark/benchmarks.jl`.
Each `group/key` case becomes a benchmarkable call at `suite[group][key]`;
building the group neither runs trials nor loads Rust.
"""
function native_suite(records)
  suite = BenchmarkGroup()
  for c in records
    group, key = split(c.id, '/')
    haskey(suite, group) || (suite[group] = BenchmarkGroup())
    suite[group][key] = trial_for(native_call(c))
  end
  suite
end
