# Usage: julia --project=benchmark benchmark/table.jl BASE HEAD RESULTS_DIR
# Write RESULTS_DIR/body.md: one Markdown table with Metatheory at both revisions
# and the Rust engines. AirspeedVelocity's `benchpkg` must already have saved its
# results for BASE and HEAD in RESULTS_DIR. Exit with status 1 if an engine failed
# its checks.

include("src/Benchmarks.jl")
include("src/RustEngines.jl")
using .Benchmarks: Job, cases, native_suite, passed, portable_cases, time_cell
using .RustEngines: RUST_ENGINES, egg_language, measure_rust, with_rust
using BenchmarkTools: leaves, prettytime
using JSON, Printf, Statistics

const BASE_REV, HEAD_REV, DIR = ARGS
load(rev) = JSON.parsefile(joinpath(DIR, "results_Metatheory@$(replace(rev, '/' => '_')).json"))
const BASE, HEAD = load(BASE_REV), load(HEAD_REV)

trial(results, path) = foldl((group, key) -> group["data"][key], path; init = results)
spread(times) = (quantile(times, 0.75) - quantile(times, 0.25)) / median(times)

const JOBS = Job.(portable_cases())
const ENGINES = with_rust(egg_language(JOBS)) do rc
  Dict(job.case.id => [measure_rust(rc, job, engine) for engine in RUST_ENGINES] for job in JOBS)
end

function table_row(path)
  base, head = trial(BASE, path), trial(HEAD, path)
  a, b = Float64.(base["times"]), Float64.(head["times"])
  ratio = median(a) / median(b)
  rust = first(path) == "solve" ? time_cell.(ENGINES[last(path)], median(b)) : fill("", length(RUST_ENGINES))
  cells = [join(path, '/'); rust; prettytime(median(a)); prettytime(median(b));
           @sprintf("%.2f ± %.2f", ratio, ratio * hypot(spread(a), spread(b)));
           @sprintf("%.2f", base["allocs"] / head["allocs"])]
  "| " * join(cells, " | ") * " |"
end

paths = [first.(leaves(native_suite(cases()))); [["time_to_load"]]]
sort!(paths; by = path -> (first(path) != "solve", path))
header = ["Case"; RUST_ENGINES...; "MT base"; "MT head"; "base/head"; "allocs base/head"]
body = """
### Benchmark Results

Base `$(first(BASE_REV, 8))` · Head `$(first(HEAD_REV, 8))`

Median times. (×) is the engine's time divided by MT head's: above 1×, MT is faster.
Above 1, base/head means head is faster; ± is the interquartile spread.
In `solve/` rows, every engine gets the same theory, input and round limits.
MT evaluates Boolean folds in Julia; egg and egglog get one ground rule for each combination of inputs.

| $(join(header, " | ")) |
|:---|$("---:|" ^ (length(header) - 1))
$(join(table_row.(paths), '\n'))
"""
write(joinpath(DIR, "body.md"), body)
print(body)

for (id, results) in ENGINES, (engine, result) in zip(RUST_ENGINES, results)
  passed(result) || @error "$engine failed $id" result.status result.diagnostics
end
all(passed, Iterators.flatten(values(ENGINES))) || exit(1)
