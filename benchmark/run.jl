# Usage: julia --startup-file=no benchmark/run.jl BASE_TREE HEAD_TREE OUTPUT_DIR
# Give the CI driver two checkout roots and a new or empty results directory.
# Including this file defines the driver without starting a comparison.

include("ci/driver.jl")

if abspath(PROGRAM_FILE) == @__FILE__
  length(ARGS) == 3 || error("usage: run.jl BASE_TREE HEAD_TREE OUTPUT_DIR")
  main(ARGS...) || exit(1)
end
