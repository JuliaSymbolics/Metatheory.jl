module Benchmarks

using BenchmarkTools, JSON, Metatheory, Metatheory.Library, Random, Statistics

include("cases.jl")
include("native.jl")
include("portable.jl")
include("encoding.jl")
include("rust.jl")
include("solve.jl")
include("trials.jl")

end
