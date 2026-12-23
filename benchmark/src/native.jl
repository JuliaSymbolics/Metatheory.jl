# The MT suite. Its `solve` group times the same work as the cross-engine trials.
# The other solves are native regressions and count graph sizes on the clock.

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
    backoff_params(schedulerparams, enodelimit = 15_000)

Configure MT's backoff scheduler; `solve` sets the iteration limit of each
pass. Native and portable calls both cap classes at 15,000, independently of
the node limit. Disable MT's internal timer during measurement.
"""
backoff_params(schedulerparams, enodelimit = 15_000) = SaturationParams(;
  enodelimit, eclasslimit = 15_000, scheduler = Schedulers.BackoffScheduler,
  schedulerparams, timer = false)

"""
    native_solve(c)

Solve case `c` with its original Julia theory. Return the last term, the graph
counters of all passes and whether the last graph proved the goal.
"""
function native_solve(c)
  params = c.kind == :interpreter ? SaturationParams(scheduler = Schedulers.SimpleScheduler) :
           backoff_params(backoff_settings(c.kind == :proof))
  goal = c.kind == :math ? nothing : c.expected
  size = EGraphSize()
  proved = false
  answer = solve(c.theory, c.input, fill(c.timeout, c.passes), params; goal) do pass
    add!(size, pass.g, isnothing(pass.report) ? 0 : pass.report.iterations)
    proved = pass.proved
  end
  answer, size, proved
end

"""
    native_call(c)

Choose the zero-argument function to benchmark for case `c` before timing.
Graph operations return graphs, rewriting returns a term, and saturation
returns an answer with size and proof information for `native_check`.
"""
function native_call(c)
  x, t = c.input, c.theory
  c.kind == :constructor && return () -> EGraph()
  c.kind == :addexpr && return () -> EGraph(x)
  c.kind == :rewrite && return () -> rewrite(x, t)
  c.kind in (:math, :proof, :interpreter) && return () -> native_solve(c)
  error("unknown native case $(c.id)")
end

"""
    native_check(c, result)

Check one untimed native result and return `ok` with its details.
Construction needs an empty memo, insertion a populated root, and rewriting
or saturation the expected answer. Proofs and the interpreter also need a
successful goal check.
"""
function native_check(c, result)
  if c.kind == :rewrite
    return (ok = accepts(c, result), answer = string(result))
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
Each `group/key` case becomes a benchmarkable call at `suite[group][key]`.
`suite["solve"][id]` runs a portable case with the rules and round limits that
the Rust engines get. Building the group neither runs trials nor loads Rust.
"""
function native_suite(records)
  suite = BenchmarkGroup()
  solves = suite["solve"] = BenchmarkGroup()
  for c in records
    group, key = split(c.id, '/')
    haskey(suite, group) || (suite[group] = BenchmarkGroup())
    suite[group][key] = trial_for(native_call(c))
    "solve" in c.profiles || continue
    job = portable_job(c)
    solves[c.id] = trial_for(() -> mt_solve(job))
  end
  suite
end
