"""
Run Metatheory (MT) regression benchmarks or compare rewrite engines on one problem.

RustCall is only in `RustEngines.jl`, so AirspeedVelocity can load the suite without it.
"""
module Benchmarks

using BenchmarkTools, JSON, Metatheory, Metatheory.Library, Printf, Random, Statistics
using BenchmarkTools: prettytime

include("cases.jl")
include("native.jl")
include("portable.jl")
include("encoding.jl")
include("solve.jl")
include("trials.jl")

end
