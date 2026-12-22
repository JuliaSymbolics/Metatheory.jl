const RUST_KINDS = ("egg-sym" => 0, "egg-custom" => 1, "egglog" => 3)
const CRATE = normpath(joinpath(@__DIR__, "..", "rust"))

# One enum per suite, not per input. Symbols and integers use generic leaves.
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

function with_rust(f, language)
  mktempdir() do dir
    for path in ("Cargo.toml", "Cargo.lock", "src")
      cp(joinpath(CRATE, path), joinpath(dir, path))
    end
    write(joinpath(dir, "src", "language.rs"), language)
    lock = joinpath(dir, "Cargo.lock")
    original = read(lock)
    # Native benchmarks and freezing must not provision or load RustCall.
    @eval import RustCall
    rc = Base.invokelatest() do
      RustCall.load_crate_bindings(dir; build_release = true)
    end
    read(lock) == original || error("RustCall changed Cargo.lock")
    # The generated Prepared type is new in this world. Enter it once, before timing.
    Base.invokelatest(f, rc)
  end
end

prepare(rc, kind, payload) = RustCall.unwrap(rc.Prepared(UInt64(kind), Vector{UInt8}(codeunits(payload))))
function with_prepared(f, rc, kind, payload)
  p = prepare(rc, kind, payload)
  try
    f(p)
  finally
    finalize(p)
  end
end

stage_egglog(rc, p, n = 1) = RustCall.unwrap(rc.stage_egglog(p, UInt64(n)))
diagnostics(rc, p) = JSON.parse(RustCall.unwrap(rc.diagnostics(p)))
