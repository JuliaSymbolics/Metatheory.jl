# Usage: julia --project=benchmark benchmark/compare.jl CASE_ID
# At the REPL, include this file and call `compare`.
include("src/Benchmarks.jl")
include("src/RustEngines.jl")
using .RustEngines: compare

if abspath(PROGRAM_FILE) == @__FILE__
  length(ARGS) == 1 || error("usage: compare.jl CASE_ID")
  comparison = compare(only(ARGS))
  display(comparison)
  Benchmarks.passed(comparison) || exit(1)
end
