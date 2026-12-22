# Local comparisons and the Rust worker build one grammar, then pass the
# resulting RustCall bindings to the trial functions.

"""
    RUST_KINDS

Map scored Rust rows to `Prepared` kinds: 0 stores symbols, 1 stores fixed-arity
egg nodes and 3 runs prepared egglog. Kind 2 is cold egglog, used only to
check the prepared run.
"""
const RUST_KINDS = ("egg-sym" => 0, "egg-custom" => 1, "egglog" => 3)
const CRATE = normpath(joinpath(@__DIR__, "..", "rust"))

"""
    egg_language(jobs)

Emit one fixed-arity egg enum for the sorted union of operator signatures
across supported jobs. Both egg representations parse through it. Booleans
have dedicated variants; generic leaves let symbols and integers change
without changing the grammar.
"""
function egg_language(jobs)
  signatures = Dict{String,Int}()
  for job in jobs
    isnothing(job.problem) && continue
    for (key, op) in job.problem.constructors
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
    @eval import RustCall
    rc = Base.invokelatest() do
      RustCall.load_crate_bindings(dir; build_release = true)
    end
    read(lock) == original || error("RustCall changed Cargo.lock")
    Base.invokelatest(f, rc)
  end
end

prepare(rc, kind, payload) = RustCall.unwrap(rc.Prepared(UInt64(kind), Vector{UInt8}(codeunits(payload))))

"""
    with_prepared(f, rc, kind, payload)

Parse one JSON request into a Rust handle and return `f(handle)`. Finalize
the handle even if `f` throws. The handle is valid only during the callback.
"""
function with_prepared(f, rc, kind, payload)
  p = prepare(rc, kind, payload)
  try
    f(p)
  finally
    finalize(p)
  end
end

"""
    stage_egglog(rc, p, n = 1)

Prepare fresh graphs and schedulers for `n` solves outside the timed call.
Each solve consumes one set of passes. Staging again with unused sets is an
error.
"""
stage_egglog(rc, p, n = 1) = RustCall.unwrap(rc.stage_egglog(p, UInt64(n)))

"""
    diagnostics(rc, p)

Run an untimed Rust solve and decode its scalar and pass traces from JSON.
Egglog stages its own graphs for this call, independently of timed samples.
"""
diagnostics(rc, p) = JSON.parse(RustCall.unwrap(rc.diagnostics(p)))
