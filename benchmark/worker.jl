using Metatheory, JSON

mode, suite_dir, tree, role, out = ARGS
realpath(suite_dir) == realpath(@__DIR__) || error("wrong harness")
realpath(pathof(Metatheory)) == realpath(joinpath(tree, "src", "Metatheory.jl")) || error("wrong package")
include("solve.jl")
include("report.jl")

function freeze(out)
  inputs = freeze_inputs()
  w = workload(inputs)
  jobs = []
  for (i, j) in enumerate(w.jobs)
    write(joinpath(out, "request-$i.json"), j.payload)
    push!(jobs, (; case_id = j.c.id, j.profile, j.c.budgets, sha = sha(j.payload)))
  end
  frozen = (; w.digest, w.sources, inputs, native = [c.id for c in w.records], jobs)
  write(joinpath(out, "frozen.json"), JSON.json(frozen))
end

function measure(dir, role)
  frozen = JSON.parsefile(joinpath(dir, "frozen.json"))
  meta = JSON.parsefile(joinpath(dir, "meta.json"))
  w = workload(frozen.inputs)
  w.digest == frozen.digest || error("suite digest mismatch")
  for (i, j) in enumerate(w.jobs)
    sha(j.payload) == frozen.jobs[i].sha == file_sha(joinpath(dir, "request-$i.json")) ||
      error("portable request mismatch")
  end
  keys = expected_keys(frozen, meta.name, meta, meta.suite_sha)
  for (i, key) in enumerate(keys)
    key.role == role || continue
    stem = joinpath(dir, string(i))
    raw = stem * ".trial.json"
    save = t -> BenchmarkTools.save(raw, t)
    record = try
      if key.profile == "native"
        c = only(filter(c -> c.id == key.case_id, w.records))
        measure_native(c, save)
      else
        job = only(filter(j -> j.c.id == key.case_id && j.profile == key.profile, w.jobs))
        if isnothing(job.rules)
          result("unsupported", JSON.parse(job.payload))
        elseif role == "rust"
          kind = only(v for (k, v) in RUST_KINDS if k == key.engine_variant)
          measure_rust(job, kind, save)
        else
          measure_mt(job, save)
        end
      end
    catch e
      @error "benchmark failed" key exception = (e, catch_backtrace())
      result("error", (; message = sprint(showerror, e)))
    end
    row = (; key..., record..., raw_sha = isfile(raw) ? file_sha(raw) : nothing)
    write(stem * ".tmp", JSON.json(row))
    mv(stem * ".tmp", stem * ".row.json")
    println(role, " ", key.engine_variant, " ", key.profile, " ", key.case_id, ": ", record.status)
    flush(stdout)
  end
end

if mode == "freeze"
  freeze(out)
elseif mode == "mt" || mode == "rust"
  if mode == "rust"
    include("bindings.jl")
  end
  measure(out, role)
else
  error("unknown worker mode")
end
