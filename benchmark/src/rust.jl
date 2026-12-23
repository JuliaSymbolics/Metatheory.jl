# Local comparisons and the PR table build one grammar, then pass the
# resulting RustCall bindings to the trial functions.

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
