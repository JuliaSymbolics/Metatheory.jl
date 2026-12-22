include("ci/driver.jl")

if abspath(PROGRAM_FILE) == @__FILE__
  length(ARGS) == 3 || error("usage: run.jl BASE_TREE HEAD_TREE OUTPUT_DIR")
  main(ARGS...) || exit(1)
end
