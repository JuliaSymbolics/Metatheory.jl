using BenchmarkTools
include("cases.jl")

# Native regression rows retain graph-size accounting inside the solve.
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

backoff_params(timeout, schedulerparams, enodelimit = 15_000) = SaturationParams(;
  timeout, enodelimit, eclasslimit = 15_000, scheduler = Schedulers.BackoffScheduler,
  schedulerparams, timer = false)

function simplify(ex, theory, timeout)
  g = EGraph(ex)
  report = saturate!(g, theory, backoff_params(timeout, backoff_settings(false)))
  extract!(g, astsize), add!(EGraphSize(), g, report.iterations), nothing
end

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

function bench_while_superinterpreter(expr, expected, timeout)
  g = EGraph()
  g.root = id = addexpr!(g, expr)
  target = addexpr!(g, expected)
  goal = (g::EGraph) -> in_same_class(g, id, target)
  params = SaturationParams(; timeout, goal, scheduler = Schedulers.SimpleScheduler)
  report = saturate!(g, while_language, params)
  extract!(g, astsize), add!(EGraphSize(), g, report.iterations), goal(g)
end

function native_call(c)
  x, t, n, cap, expected = c.input, c.theory, c.passes, c.timeout, c.oracle
  c.kind == :constructor && return () -> EGraph()
  c.kind == :addexpr && return () -> EGraph(x)
  c.kind == :rewrite && return () -> rewrite(x, t)
  c.kind == :math && return () -> simplify(x, t, cap)
  c.kind == :proof && return () -> prove(t, x, n, cap)
  c.kind == :interpreter && return () -> bench_while_superinterpreter(x, expected, cap)
  error("unknown native case $(c.id)")
end

function native_check(c, result)
  if c.kind == :rewrite
    return (ok = isequal(result, c.oracle), answer = flatten_input(result))
  elseif result isa EGraph
    size = add!(EGraphSize(), result)
    ok = c.kind == :constructor ? size.n_memo == 0 : !isempty(result[result.root].nodes)
    return (; ok, size)
  end
  answer, size, proved = result
  ok = c.kind == :math ? isequal(postprocess_maths(answer), c.oracle) :
                        proved && answer === c.oracle
  (; ok, size, proved, answer = string(answer))
end

trial_for(f, prepare_sample = nothing) =
  @benchmarkable $f() setup=(isnothing($prepare_sample) || $prepare_sample()) evals=1 samples=101 seconds=1.0

function native_suite(records)
  suite = BenchmarkGroup()
  for c in records
    group, key = split(c.id, '/')
    haskey(suite, group) || (suite[group] = BenchmarkGroup())
    suite[group][key] = trial_for(native_call(c))
  end
  suite
end
