using JSON, SHA
const B = Benchmarks
const SUITE_DIR = normpath(joinpath(@__DIR__, ".."))
sha(data) = bytes2hex(sha256(data))

# Narrower than the candidate trigger: reporting and tests don't define a solve.
function source_identity()
  paths = ["benchmarks.jl", "Project.toml", "Manifest.toml", "rust/Cargo.toml", "rust/Cargo.lock"]
  for (dir, ext) in (("src", ".jl"), ("rust/src", ".rs"))
    append!(paths, (joinpath(dir, f) for f in readdir(joinpath(SUITE_DIR, dir)) if endswith(f, ext)))
  end
  append!(paths, relpath.(B.example.(B.EXAMPLES), SUITE_DIR))
  [(p, sha(read(joinpath(SUITE_DIR, p)))) for p in sort!(paths)]
end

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
