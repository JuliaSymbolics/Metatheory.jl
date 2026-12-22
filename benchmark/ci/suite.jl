# Freeze and measurement workers rebuild the same workload from saved seeds.
# Its digest ties every reported row to the sources, cases and requests used.

using JSON, SHA
const B = Benchmarks
const SUITE_DIR = normpath(joinpath(@__DIR__, ".."))
sha(data) = bytes2hex(sha256(data))

"""
    source_identity()

Hash the benchmark entry point, Julia library and Rust sources, dependency
files and example theories. Source bytes count, so even docstring edits in
the library change the digest. The driver's wider `suite_files` inventory
also covers reporting, tests and the README; those are not solve inputs.
"""
function source_identity()
  paths = ["benchmarks.jl", "Project.toml", "Manifest.toml", "rust/Cargo.toml", "rust/Cargo.lock"]
  for (dir, ext) in (("src", ".jl"), ("rust/src", ".rs"))
    append!(paths, (joinpath(dir, f) for f in readdir(joinpath(SUITE_DIR, dir)) if endswith(f, ext)))
  end
  append!(paths, relpath.(B.example.(B.EXAMPLES), SUITE_DIR))
  [(p, sha(read(joinpath(SUITE_DIR, p)))) for p in sort!(paths)]
end

"""
    portable_jobs(records)

Translate each portable case once and make a job for every registered profile.
Skip native-only cases. Preserve a translation `ArgumentError` as an unsupported
request for each affected profile rather than dropping expected rows.
"""
function portable_jobs(records)
  jobs = []
  for c in records
    isempty(c.profiles) && continue
    projection = try
      B.lower(c)
    catch e
      e isa ArgumentError || rethrow()
      for profile in c.profiles
        payload = JSON.json((; id = c.id, profile, unsupported = e.msg))
        push!(jobs, (; c, profile, problem = nothing, payload))
      end
      continue
    end
    for profile in c.profiles
      push!(jobs, B.portable_job(c, profile; projection))
    end
  end
  jobs
end

"""
    legend(jobs)

Build the sorted token key for `frozen.json` across supported jobs. A reader
can recover a literal's type and value or an operator's name, arity and
call-versus-head syntax from a trace without loading Julia rules.
"""
function legend(jobs)
  table = Dict{String,Any}()
  for j in jobs
    isnothing(j.problem) && continue
    for (key, op) in j.problem.constructors
      table[key] = op isa B.Operator ? (; kind = op.iscall ? "call" : "head", op.name, op.arity) :
                                      (; kind = string(typeof(op.value)), op.value)
    end
  end
  [(; token = key, table[key]...) for key in sort!(collect(keys(table)))]
end

"""
    workload(inputs)

Reconstruct native records, portable jobs, source hashes, the token legend
and the shared egg grammar from frozen inputs. Return these with a digest
covering the inputs, native settings, sources, constructors, grammar and
serialized requests. Workers must agree on it before taking measurements.
"""
function workload(inputs)
  records = B.cases(inputs)
  jobs = portable_jobs(records)
  sources = source_identity()
  constructors = legend(jobs)
  language = B.egg_language(jobs)
  native = [(c.id, c.kind, c.passes, c.timeout, c.kind == :rewrite ? inputs.prove1 : string(c.expected)) for c in records]
  digest = sha(JSON.json((; sources, inputs, native, constructors, language, requests = [j.payload for j in jobs])))
  (; records, jobs, sources, constructors, language, digest)
end
