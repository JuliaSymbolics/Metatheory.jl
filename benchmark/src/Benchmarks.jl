"""
Run Metatheory (MT) regression benchmarks or compare rewrite engines on one problem.

For MT alone, `include("benchmark/benchmarks.jl")` returns a BenchmarkTools
suite. For a comparison, `include("benchmark/src/Benchmarks.jl")` and call
`Benchmarks.compare` with a case name or your own theory and input. Type
`?Benchmarks.compare` at the REPL for examples and the result fields.

Including this module defines the cases and measurement functions. Only the
Rust runner loads RustCall and builds bindings, once it knows which operators
the selected problems need. Native runs and CI input preparation skip that work.
"""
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
