# RustCall is only in RustEngines.jl, so AirspeedVelocity can load the suite without it.
module Benchmarks

using BenchmarkTools, Metatheory, Metatheory.Library, Printf, Random, Statistics
using BenchmarkTools: prettytime

include("cases.jl")
include("results.jl")
include("metatheory.jl")

end
