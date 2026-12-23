module RustEngines

using JSON, RustCall
using ..Benchmarks: Comparison, Job, Operator, checked_trial, measure_mt, portable_cases, problem, request

const RUST_ENGINES = ("egg-sym", "egg-custom", "egglog")
const CRATE = normpath(joinpath(@__DIR__, "..", "rust"))

"""
    egg_language(jobs)

Emit one fixed-arity egg enum for the sorted union of operator signatures
across jobs. Both egg representations parse through it. Booleans
have dedicated variants; generic leaves let symbols and integers change
without changing the grammar.
"""
function egg_language(jobs)
  signatures = Dict{String,Int}()
  for job in jobs
    for (key, op) in job.constructors
      op isa Operator && (signatures[key] = op.arity)
    end
  end
  io = IOBuffer()
  println(io, "::egg::define_language! {\n    pub(super) enum Custom {")
  for (key, n) in sort!(collect(signatures); by = first)
    fields = n == 0 ? "" : "([Id; $n])"
    println(io, "        \"$key\" = $key$fields,")
  end
  println(io, "        \"Bt\" = Bt,\n        \"Bf\" = Bf,\n        Leaf(LeafToken),\n    }\n}")
  String(take!(io))
end

"""
    with_rust(f, language)

Build the benchmark crate in a temporary directory with `language` as its
generated grammar. Load release bindings through RustCall and reject changes
to the copied `Cargo.lock`.

Call `f` with the bindings in the latest Julia world so the newly generated
`Prepared` type is visible before timing. Return its result and remove the
temporary crate.
"""
function with_rust(f, language)
  mktempdir() do dir
    for path in ("Cargo.toml", "Cargo.lock", "src")
      cp(joinpath(CRATE, path), joinpath(dir, path))
    end
    write(joinpath(dir, "src", "language.rs"), language)
    lock = joinpath(dir, "Cargo.lock")
    original = read(lock)
    rc = RustCall.load_crate_bindings(dir; build_release = true)
    read(lock) == original || error("RustCall changed Cargo.lock")
    Base.invokelatest(f, rc)
  end
end

"""
    with_prepared(f, rc, request)

Parse one JSON request into a Rust handle and return `f(handle)`. Finalize
the handle even if `f` throws. The handle is valid only during the callback.
"""
function with_prepared(f, rc, request)
  prepared = RustCall.unwrap(rc.Prepared(request))
  try
    f(prepared)
  finally
    finalize(prepared)
  end
end

"""
    diagnostics(rc, prepared)

Run an untimed Rust solve and decode its scalar and pass traces from JSON.
"""
diagnostics(rc, prepared) = JSON.parse(RustCall.unwrap(rc.diagnostics(prepared)))

"""
    measure_rust(rc, job, engine; samples = 101)

Time one Julia-to-Rust call per sample, including insertion, search, extraction
and restarts. egglog gets fresh graphs in sample setup.
"""
function measure_rust(rc, job, engine; samples = 101)
  with_prepared(rc, request(job, engine)) do prepared
    solve_case = rc.solve_case
    setup() = RustCall.unwrap(rc.stage(prepared))
    solve() = RustCall.unwrap(solve_case(prepared))
    checked_trial(job, solve, () -> diagnostics(rc, prepared); setup, samples)
  end
end

"""
    compare(id::AbstractString)
    compare(theory, input; expected, budgets)

Compare Metatheory with egg and egglog on one problem: a registered case such
as `"prop_logic/demorgan"`, or your own theory and quoted input.

`expected = true` asks for a proof. Any other `expected` must match the smallest
term found, including the types of its leaves. `budgets` holds the round limit
of each pass.

```julia
using Metatheory
rules = @theory x y z begin
  firstof(x, y, z) --> x
end
comparison = compare(rules, :(firstof(a, b, c)); expected = :a, budgets = [2])
comparison["egg-custom"].trial
```

Index the comparison with `"MT"`, `"egg-sym"`, `"egg-custom"` or `"egglog"`.
Each result has a `status`, the `diagnostics` of its untimed solves and a
BenchmarkTools `trial`. An engine that fails a check has a status other than
`"ok"` and no trial. Unknown cases, unsupported rules or inputs, and invalid
budgets throw an `ArgumentError`.
"""
function compare(id::AbstractString)
  cases = portable_cases()
  i = findfirst(case -> case.id == id, cases)
  isnothing(i) && throw(ArgumentError("unknown or native-only benchmark: $id"))
  compare(Job(cases[i]))
end

compare(theory, input; expected, budgets) = compare(Job(problem("local", theory, input; expected, budgets)))

function compare(job::Job)
  with_rust(egg_language([job])) do rc
    rust = [engine => measure_rust(rc, job, engine) for engine in RUST_ENGINES]
    Comparison(job.case.id, ["MT" => measure_mt(job); rust])
  end
end

end
