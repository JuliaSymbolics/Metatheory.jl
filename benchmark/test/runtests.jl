using Test
include("../run.jl")
include("../report.jl")
include("../solve.jl")

const inputs = freeze_inputs()
const suite = workload(inputs)
include("native.jl")
include("driver.jl")
include("report.jl")
include("../bindings.jl")
include("engines.jl")
