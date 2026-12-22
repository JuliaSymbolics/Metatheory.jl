include("src/Benchmarks.jl")
using .Benchmarks: compare
using Printf, Statistics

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
  SUITE
end
