# The Metatheory suite that AirspeedVelocity runs. See compare.jl for the other engines.
include("src/Benchmarks.jl")
const SUITE = Benchmarks.native_suite(Benchmarks.cases())
