# Run with `julia --startup-file=no --project=benchmark benchmark/test/runtests.jl`.
# Share one native group, frozen inputs and workload across the included tests.
# Load RustCall only after the Julia-only contracts have run.

using Test, Metatheory
import Pkg

const native_group = include("../benchmarks.jl")
include("../run.jl")
include("../ci/report.jl")
include("../ci/suite.jl")

const inputs = B.freeze_inputs()
const suite = workload(inputs)
include("native.jl")
include("driver.jl")
include("report.jl")
include("portable.jl")

Pkg.build("RustCall")
import RustCall
include("engines.jl")
