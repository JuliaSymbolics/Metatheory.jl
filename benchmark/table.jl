# Usage: julia --project=benchmark benchmark/table.jl BASE HEAD RESULTS_DIR
# Write RESULTS_DIR/body.md: one Markdown table with Metatheory at both revisions
# and the Rust engines. AirspeedVelocity's `benchpkg` must already have saved its
# results for BASE and HEAD in RESULTS_DIR. Exit with status 1 if an engine failed
# its checks.

include("src/Benchmarks.jl")
using .Benchmarks: RUST_KINDS, cases, egg_language, measure_rust, native_suite, portable_cases, portable_job, with_rust
using BenchmarkTools: leaves, prettytime
using JSON, Printf, Statistics

const BASE_REV, HEAD_REV, DIR = ARGS
load(rev) = JSON.parsefile(joinpath(DIR, "results_Metatheory@$(replace(rev, '/' => '_')).json"))
const BASE, HEAD = load(BASE_REV), load(HEAD_REV)

trial(results, path) = foldl((group, key) -> group["data"][key], path; init = results)
spread(times) = (quantile(times, 0.75) - quantile(times, 0.25)) / median(times)

function engine_cell(row, mt)
  isnothing(row.trial) && return row.status
  t = median(row.trial.times)
  @sprintf("%s (%.2f×)", prettytime(t), t / mt)
end

const JOBS = portable_job.(portable_cases())
const ENGINES = with_rust(egg_language(JOBS)) do rc
  Dict(job.c.id => [measure_rust(rc, job, kind) for (_, kind) in RUST_KINDS] for job in JOBS)
end

function table_row(path)
  base, head = trial(BASE, path), trial(HEAD, path)
  a, b = Float64.(base["times"]), Float64.(head["times"])
  ratio = median(a) / median(b)
  rust = first(path) == "solve" ? engine_cell.(ENGINES[last(path)], median(b)) : fill("", length(RUST_KINDS))
  cells = [join(path, '/'); rust; prettytime(median(a)); prettytime(median(b));
           @sprintf("%.2f ± %.2f", ratio, ratio * hypot(spread(a), spread(b)));
           @sprintf("%.2f", base["allocs"] / head["allocs"])]
  "| " * join(cells, " | ") * " |"
end

paths = [first.(leaves(native_suite(cases()))); [["time_to_load"]]]
sort!(paths; by = path -> (first(path) != "solve", path))
header = ["Case"; collect(first.(RUST_KINDS)); "MT base"; "MT head"; "base/head"; "allocs base/head"]
body = """
### Benchmark Results

Base `$(first(BASE_REV, 8))` · Head `$(first(HEAD_REV, 8))`

Median times. (×) is the engine's time divided by MT head's: above 1×, MT is faster.
Above 1, base/head means head is faster; ± is the interquartile spread.
In `solve/` rows, every engine gets the same rules, input and round limits.

| $(join(header, " | ")) |
|:---|$("---:|" ^ (length(header) - 1))
$(join(table_row.(paths), '\n'))
"""
write(joinpath(DIR, "body.md"), body)
print(body)

for (id, rows) in ENGINES, ((name, _), row) in zip(RUST_KINDS, rows)
  row.oracle || @error "$name failed $id" row.status row.diagnostics
end
all(row -> row.oracle, Iterators.flatten(values(ENGINES))) || exit(1)
