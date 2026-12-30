struct Pass
  answer::Any
  proved::Bool
  rounds::Int
  stop::String   # "goal", "saturated", "round_limit" or "node_limit"
end

struct Result
  status::String
  passes::Vector{Pass}                         # of one untimed solve
  trial::Union{BenchmarkTools.Trial,Nothing}   # nothing unless the status is "ok"
end
passed(result::Result) = result.status == "ok"

# `isequal(true, 1)` is true, even inside an `Expr`, so compare the types of the leaves too.
same_term(x, y) = typeof(x) === typeof(y) && isequal(x, y)
same_term(x::Expr, y::Expr) =
  x.head === y.head && length(x.args) == length(y.args) && all(i -> same_term(x.args[i], y.args[i]), eachindex(x.args))

# MT nests `a + b + c` as `(a + b) + c` when it inserts a term.
nested(x) = extract!(EGraph(x), astsize)
term_size(x) = isexpr(x) ? 1 + sum(term_size, iscall(x) ? arguments(x) : children(x); init = 0) : 1

function check(case, passes)
  (; answer, proved) = last(passes)
  any(pass -> pass.stop == "node_limit", passes) && return "node_limit"
  isproof(case) && !proved && return "unproved"
  # Normalization can hide extra nodes. Exact tree comparison already checks size.
  if case.normalize !== identity && term_size(answer) != term_size(nested(case.expected))
    return "wrong_answer"
  end
  same_term(case.normalize(answer), case.normalize(nested(case.expected))) ? "ok" : "wrong_answer"
end

# Time `solve`. `observe` solves once off the clock and returns what each pass did.
# `evals = 1`, because a staged egglog graph is used only once.
function measure(case, solve; observe = solve, setup = Returns(nothing), samples = 101)
  passes = observe()
  status = check(case, passes)
  status == "ok" || return Result(status, passes, nothing)
  trial = run(@benchmarkable $solve() setup = $setup() evals = 1 samples = samples seconds = 1)
  passes = observe()
  status = check(case, passes)
  Result(status, passes, status == "ok" ? trial : nothing)
end

struct Comparison
  id::String
  results::Dict{String,Result}
end
const ENGINES = ("MT", "egg-sym", "egg-custom", "egglog")

passed(comparison::Comparison) = all(passed, values(comparison.results))
Base.getindex(comparison::Comparison, engine) = comparison.results[engine]

function time_cell(result, mt_time)
  passed(result) || return result.status
  time = median(result.trial.times)
  isnothing(mt_time) ? prettytime(time) : @sprintf("%s (%.2f×)", prettytime(time), time / mt_time)
end

function Base.show(io::IO, ::MIME"text/plain", comparison::Comparison)
  mt = comparison["MT"]
  mt_time = passed(mt) ? median(mt.trial.times) : nothing
  print(io, comparison.id)
  for engine in ENGINES
    print(io, "\n  ", rpad(engine, 12), time_cell(comparison[engine], engine == "MT" ? nothing : mt_time))
  end
end
