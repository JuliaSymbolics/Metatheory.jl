# benchmark/worker.jl checks the checkout paths before loading this file.
# Each process freezes one workload or writes its own rows for the driver.

import Pkg
include("suite.jl")
include("report.jl")

"""
    freeze(out)

Save the suite's inputs, token legend, case inventory and content hashes in
`frozen.json` alongside one `request-N.json` per portable job. The other
workers can now check that they reconstructed the same work without loading
Rust during the freeze.
"""
function freeze(out)
  inputs = B.freeze_inputs()
  w = workload(inputs)
  jobs = []
  for (i, j) in enumerate(w.jobs)
    write(joinpath(out, "request-$i.json"), j.payload)
    push!(jobs, (; case_id = j.c.id, j.profile, j.c.budgets, sha = sha(j.payload)))
  end
  frozen = (; w.digest, w.sources, w.constructors, language_sha = sha(w.language), inputs,
            native = [c.id for c in w.records], jobs)
  write(joinpath(out, "frozen.json"), JSON.json(frozen))
end

"""
    measure_row(w, key, rc)

Run the native case or portable job identified by `key` using the local trial
functions. Rust rows use bindings `rc`. An unsupported translation returns
its reason without a trial so other cases can still run.
"""
function measure_row(w, key, rc)
  if key.profile == "native"
    c = only(c for c in w.records if c.id == key.case_id)
    return B.measure_native(c)
  end
  job = only(j for j in w.jobs if j.c.id == key.case_id && j.profile == key.profile)
  isnothing(job.problem) && return B.result("unsupported", JSON.parse(job.payload))
  key.role == "rust" || return B.measure_mt(job)
  kind = only(v for (k, v) in B.RUST_KINDS if k == key.engine_variant)
  B.measure_rust(rc, job, kind)
end

"""
    measure(dir, role, w, keys, rc = nothing)

Write this role's numbered rows in the order given by `keys`. Save each
successful raw trial and its hash. Publish the row by renaming a temporary
file so an interrupted worker leaves complete earlier rows. Record exceptions
as unscored errors and continue to the next case.
"""
function measure(dir, role, w, keys, rc = nothing)
  for (i, key) in enumerate(keys)
    key.role == role || continue
    stem = joinpath(dir, string(i))
    raw = stem * ".trial.json"
    record = try
      row = measure_row(w, key, rc)
      isnothing(row.trial) || BenchmarkTools.save(raw, row.trial)
      row
    catch e
      @error "benchmark failed" key exception = (e, catch_backtrace())
      B.result("error", (; message = sprint(showerror, e)))
    end
    # Keep the MT trace at its original path in downloaded evidence.
    diagnostics = record.diagnostics
    if role != "rust" && key.profile != "native" && hasproperty(diagnostics, :before)
      diagnostics = (; diagnostics.before.trace, diagnostics.control)
    end
    row = (; key..., record.status, record.oracle, diagnostics,
           raw_sha = isnothing(record.trial) ? nothing : file_sha(raw))
    write(stem * ".tmp", JSON.json(row))
    mv(stem * ".tmp", stem * ".row.json")
    println(role, " ", key.engine_variant, " ", key.profile, " ", key.case_id, ": ", record.status)
    flush(stdout)
  end
end

"""
    run_worker(mode, role, dir)

Freeze the workload or measure the `"mt"` or `"rust"` rows assigned to `role`.
Before timing, rebuild the workload from saved inputs and compare its digest,
generated grammar hash and each request hash with the frozen files. A mismatch
aborts the worker. Only the Rust worker builds and loads RustCall.
"""
function run_worker(mode, role, dir)
  mode == "freeze" && return freeze(dir)
  mode in ("mt", "rust") || error("unknown worker mode")
  frozen = JSON.parsefile(joinpath(dir, "frozen.json"))
  meta = JSON.parsefile(joinpath(dir, "meta.json"))
  w = workload(frozen.inputs)
  w.digest == frozen.digest && sha(w.language) == frozen.language_sha || error("suite digest mismatch")
  for (i, j) in enumerate(w.jobs)
    sha(j.payload) == frozen.jobs[i].sha == file_sha(joinpath(dir, "request-$i.json")) ||
      error("portable request mismatch")
  end
  keys = expected_keys(frozen, meta.name, meta, meta.suite_sha)
  mode == "mt" && return measure(dir, role, w, keys)
  # The CI cache restores RustCall sources but not its native scratch products.
  Pkg.build("RustCall")
  B.with_rust(w.language) do rc
    measure(dir, role, w, keys, rc)
  end
end
