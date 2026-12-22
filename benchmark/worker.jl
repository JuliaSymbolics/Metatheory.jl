# Internal use: julia --project=ENV benchmark/worker.jl mode suite_dir tree role out
# The driver selects the suite and package separately. Check both paths before
# loading the suite to freeze requests or write this role's results into out.

using Metatheory

if abspath(PROGRAM_FILE) == @__FILE__
  mode, suite_dir, tree, role, out = ARGS
  realpath(suite_dir) == realpath(@__DIR__) || error("wrong harness")
  realpath(pathof(Metatheory)) == realpath(joinpath(tree, "src", "Metatheory.jl")) || error("wrong package")
  include("src/Benchmarks.jl")
  include("ci/worker.jl")
  run_worker(mode, role, out)
end
