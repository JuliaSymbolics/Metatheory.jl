# Run `julia --project=benchmark benchmark/benchmarks.jl CASE_ID` for a comparison.
# BenchmarkTools users include this file instead to get the MT-only suite.

include("src/Benchmarks.jl")
using .Benchmarks: compare
using BenchmarkTools: prettytime, ratio
using Printf, Statistics

"""
    main(id)

Print the median time per solve for each run of portable case `id`.
Print a status instead of a failed time. With a valid MT trial, each competitor's
ratio is its median divided by MT's; above 1× means MT was faster.

Return `true` if every run passed its checks. The command exits with status 1
on `false`.
"""
function main(id)
  rows = compare(id)
  mt = rows["MT"].trial
  isnothing(mt) || (mt = median(mt))
  for name in ("MT", first.(Benchmarks.RUST_KINDS)...)
    row = rows[name]
    if isnothing(row.trial)
      println(name, ": ", row.status)
      continue
    end
    estimate = median(row.trial)
    @printf("%-12s %12s", name, prettytime(time(estimate)))
    name == "MT" || isnothing(mt) || @printf("   %.2f× MT", time(ratio(estimate, mt)))
    println()
  end
  all(row -> row.oracle, values(rows))
end

if abspath(PROGRAM_FILE) == @__FILE__
  length(ARGS) == 1 || error("usage: benchmarks.jl CASE_ID")
  main(only(ARGS)) || exit(1)
else
  const SUITE = Benchmarks.native_suite(Benchmarks.cases())
  @doc """
      SUITE

  The native MT `BenchmarkGroup` returned by including `benchmark/benchmarks.jl`.
  Select a regression by group and case, e.g. `SUITE["egraph"]["constructor"]`.
  Building this group does not load Rust bindings.
  """ SUITE
  SUITE
end
