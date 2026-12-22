# Run `julia --project=benchmark benchmark/benchmarks.jl CASE_ID` for a comparison.
# BenchmarkTools users include this file instead to get the MT-only suite.

include("src/Benchmarks.jl")
using .Benchmarks: compare
using Printf, Statistics

"""
    main(id)

Print the median nanoseconds per solve for each run of portable case `id`.
Print a status instead of a failed time. With a valid MT trial, each competitor's
ratio is its median divided by MT's; above 1× means MT was faster.

Return `true` if every run passed its checks. The command exits with status 1
on `false`.
"""
function main(id)
  rows = compare(id)
  mt = rows["MT"].trial
  for name in ("MT", first.(Benchmarks.RUST_KINDS)...)
    row = rows[name]
    if isnothing(row.trial)
      println(name, ": ", row.status)
      continue
    end
    ns = median(row.trial.times)
    @printf("%-12s %10.1f ns", name, ns)
    name == "MT" || isnothing(mt) || @printf("   %.2f× MT", ns / median(mt.times))
    println()
  end
  all(row -> row.oracle, values(rows))
end

if abspath(PROGRAM_FILE) == @__FILE__
  length(ARGS) == 1 || error("usage: benchmarks.jl CASE_ID")
  main(only(ARGS)) || exit(1)
else
  const SUITE = Benchmarks.native_suite(Benchmarks.cases(Benchmarks.freeze_inputs()))
  @doc """
      SUITE

  The native MT `BenchmarkGroup` returned by including `benchmark/benchmarks.jl`.
  Select a regression by group and case, e.g. `SUITE["egraph"]["constructor"]`.
  Building this group does not load Rust bindings.
  """ SUITE
  SUITE
end
