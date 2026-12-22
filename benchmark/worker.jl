using Metatheory

if abspath(PROGRAM_FILE) == @__FILE__
  mode, suite_dir, tree, role, out = ARGS
  realpath(suite_dir) == realpath(@__DIR__) || error("wrong harness")
  realpath(pathof(Metatheory)) == realpath(joinpath(tree, "src", "Metatheory.jl")) || error("wrong package")
  include("src/Benchmarks.jl")
  include("ci/worker.jl")
  run_worker(mode, role, out)
end
