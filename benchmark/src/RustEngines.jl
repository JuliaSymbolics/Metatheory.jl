module RustEngines

using JSON, Metatheory, RustCall
using FileWatching.Pidfile: mkpidlock
using ..Benchmarks:
  CASES, Case, Comparison, ENGINES, NODE_LIMIT, Pass, backoff, directions, isproof, measure, measure_mt, nested

include("translate.jl")

const RUST_ENGINES = ENGINES[2:end]
const CRATE = joinpath(@__DIR__, "..", "rust")

# Reuse Cargo's build directory. Two Julia sessions must not replace each other's grammar mid-build.
function with_rust(f, programs)
  build = mkpath(joinpath(CRATE, "target", "bench"))
  rc = mkpidlock("$build.pid"; stale_age = 300) do
    for path in ("Cargo.toml", "Cargo.lock", "src")
      cp(joinpath(CRATE, path), joinpath(build, path); force = true)
    end
    write(joinpath(build, "src", "language.rs"), egg_language(programs))
    bindings = RustCall.load_crate_bindings(build)
    read(joinpath(build, "Cargo.lock")) == read(joinpath(CRATE, "Cargo.lock")) || error("RustCall changed Cargo.lock")
    bindings
  end
  # The bindings are newer than the caller.
  Base.invokelatest(f, rc)
end

function measure_rust(rc, program, engine; backoff = backoff(program.case), samples = 101)
  prepared = RustCall.unwrap(rc.Prepared(request(program, engine; backoff)))
  function observe()
    map(JSON.parse(RustCall.unwrap(rc.diagnostics(prepared)))) do pass
      Pass(decode(program.constructors, pass.answer), pass.proved, pass.rounds, pass.stop)
    end
  end
  solve_case = rc.solve_case
  setup() = RustCall.unwrap(rc.stage(prepared))
  try
    measure(program.case, () -> RustCall.unwrap(solve_case(prepared)), observe; setup, samples)
  finally
    finalize(prepared)
  end
end

"""
    compare(id::AbstractString)
    compare(theory, input; expected, rounds)

 Compare Metatheory with egg and egglog on a registered case or on your own theory and quoted input.
 `expected = true` asks for a proof. Otherwise, `expected` is the smallest term the engines should find.
 `rounds` gives the round limit for each pass. An unproved goal restarts from the smallest term found.

```julia
rules = @theory x y z begin
  firstof(x, y, z) --> x
end
comparison = compare(rules, :(firstof(a, b, c)); expected = :a, rounds = [2])
comparison["egg-custom"].trial
```

Index the comparison with `"MT"`, `"egg-sym"`, `"egg-custom"` or `"egglog"`. Each result has a `status`, the
`passes` of an untimed solve and a BenchmarkTools `trial`, which is `nothing` unless the status is `"ok"`.
"""
function compare(id::AbstractString)
  i = findfirst(case -> case.id == id, CASES)
  isnothing(i) && throw(ArgumentError("unknown case $id"))
  compare(CASES[i])
end

compare(theory, input; expected, rounds) = compare(Case("local", theory, input; expected, rounds))

function compare(case::Case)
  program = Program(case)
  with_rust([program]) do rc
    results = Dict(engine => measure_rust(rc, program, engine) for engine in RUST_ENGINES)
    results["MT"] = measure_mt(case)
    Comparison(case.id, results)
  end
end

end
