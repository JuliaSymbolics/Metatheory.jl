# The driver and downloaded-artifact reader use the same row checks. Only
# compatible, verified trials contribute medians and ratios to the PR table.

using BenchmarkTools, JSON, Printf, SHA, Statistics

const RUST_ENGINES = ("egg-sym", "egg-custom", "egglog")
const STATUSES = ("ok", "unsupported", "unproved", "wrong_answer", "resource_limit", "incompatible", "error")
const SCOPES = ("native", "fixed-2", "solve")
file_sha(path) = bytes2hex(open(sha256, path))

function expected(frozen, role, revision, run_id)
  keys = []
  function row(profile, id, engine)
    scope = profile == "native" ? "native-regression" : "portable-warmed-call"
    push!(keys, (; suite_digest = frozen.digest, profile, case_id = id, engine_variant = engine,
                  revision, role, timing_scope = scope, run_id))
  end
  if role != "rust"
    for id in frozen.native
      row("native", id, "MT")
    end
  end
  for job in frozen.jobs, engine in (role == "rust" ? RUST_ENGINES : ("MT",))
    row(job.profile, job.case_id, engine)
  end
  keys
end

# A revision includes its role: two worktrees can point at the same commit.
rowkey(r) = (r.suite_digest, r.profile, r.case_id, r.engine_variant, r.revision, r.role, r.timing_scope)
function statistics(t::BenchmarkTools.Trial)
  isempty(t.times) && error("empty trial")
  all(x -> isfinite(x) && x > 0, t.times) || error("invalid sample")
  t.params.evals == 1 || error("unexpected evaluation count")
  q1, med, q3 = quantile(t.times, [0.25, 0.5, 0.75])
  (; samples = length(t.times), q1_ns = q1, median_ns = med, q3_ns = q3,
     julia_allocs = t.allocs, julia_bytes = t.memory)
end

"""
    validate_row(key, r, dir, stem)

Check the row identity, run, status and oracle against the expected key.
Keep failed rows as diagnostics only. For a success, verify the raw trial's
hash, load its samples and compute the statistics rather than trusting a
reported time. Reject empty, nonpositive or nonfinite samples and trials
with more or fewer than one evaluation per sample.
"""
function validate_row(key, r, dir, stem)
  rowkey(r) == rowkey(key) && r.run_id == key.run_id || error("stale row identity")
  r.status in STATUSES || error("unknown status")
  r.oracle === (r.status == "ok") || error("oracle mismatch")
  info = (; key..., status = r.status, oracle = r.oracle, diagnostics = r.diagnostics)
  r.status == "ok" || return info
  raw = stem * ".trial.json"
  path = joinpath(dir, raw)
  file_sha(path) == r.raw_sha || error("trial identity mismatch")
  t = only(BenchmarkTools.load(path))
  (; info..., raw, raw_sha = r.raw_sha, statistics(t)...)
end

"""
    collect_rows(dir, keys, failures)

Return rows in expected order plus evidence errors. A missing file gets its
worker's failure status or `"error"`, never a time. Flag unexpected, stale,
duplicate or malformed evidence without discarding unrelated valid rows.
"""
function collect_rows(dir, keys, failures)
  allunique(rowkey, keys) || error("duplicate expected key")
  files = filter(f -> endswith(f, ".row.json"), readdir(dir))
  rows = []
  seen = Dict{Tuple,Int}()
  readings = Dict{String,Any}()
  errors = String[]
  for file in files
    try
      r = JSON.parsefile(joinpath(dir, file))
      k = rowkey(r)
      i = findfirst(x -> rowkey(x) == k, keys)
      isnothing(i) && error("unexpected key")
      seen[k] = get(seen, k, 0) + 1
      readings[file] = r
    catch e
      push!(errors, "$file: $(sprint(showerror, e))")
    end
  end
  for (i, key) in enumerate(keys)
    stem = string(i)
    file = joinpath(dir, stem * ".row.json")
    row = try
      if !isfile(file)
        status = get(failures, key.role, "error")
        (; key..., status, oracle = false, diagnostics = (; missing = true))
      else
        get(seen, rowkey(key), 0) == 1 || error("missing or duplicate key")
        validate_row(key, readings[basename(file)], dir, stem)
      end
    catch e
      push!(errors, "row $i: $(sprint(showerror, e))")
      (; key..., status = "error", oracle = false, diagnostics = nothing)
    end
    push!(rows, row)
  end
  (; rows, errors)
end

valid(r) = r.status == "ok" && r.oracle === true && isfinite(r.median_ns) && r.median_ns > 0

"""
    matched_ratio(reference, head)

Divide the MT base or Rust median by the MT head median. Return `nothing`
unless both rows passed and agree on run, suite digest, case, profile and
timing scope. Rust can only be paired with a portable warm call.
"""
function matched_ratio(reference, head)
  valid(reference) && valid(head) && head.role == "head" && head.engine_variant == "MT" || return nothing
  base = reference.role == "base" && reference.engine_variant == "MT"
  rust = reference.role == "rust" && reference.engine_variant in RUST_ENGINES &&
         reference.timing_scope == "portable-warmed-call" && reference.profile in ("fixed-2", "solve")
  base || rust || return nothing
  for field in (:suite_digest, :profile, :case_id, :timing_scope, :run_id)
    getproperty(reference, field) == getproperty(head, field) || return nothing
  end
  reference.median_ns / head.median_ns
end

label(id) = occursin(r"^[A-Za-z0-9_/-]{1,100}\z", id) ? id : "invalid-id"
shortsha(x) = occursin(r"^[0-9a-f]{40}\z", x) ? x[1:8] : "unknown"
status_label(r) = r.status in STATUSES ? r.status : "error"
function cell(r)
  valid(r) || return status_label(r)
  ns = r.median_ns
  ns < 1000 ? @sprintf("%.1f ns", ns) : ns < 1e6 ? @sprintf("%.2f µs", ns / 1e3) : @sprintf("%.2f ms", ns / 1e6)
end
function ratio_cell(a, b)
  value = matched_ratio(a, b)
  isnothing(value) ? "—" : @sprintf("%.2f×", value)
end

function table(io, rows, profile, candidate)
  native = profile == "native"
  title = native ? "Native MT regressions (native size accounting)" :
          profile == "solve" ? "Bounded solve with native goal checks" : "Controlled two rounds"
  println(io, "\n#### $title\n")
  headers = candidate ? ["Case", "MT head"] : ["Case", "MT base", "MT head", "Base/head"]
  append!(headers, native ? (candidate ? ["Head allocs"] : ["Base allocs", "Head allocs"]) :
                            ["egg-sym", "egg-custom", "egglog (prepared)"])
  push!(headers, "Check")
  println(io, "| ", join(headers, " | "), " |")
  println(io, "|", repeat("---|", length(headers)))
  for h in rows
    h.profile == profile && h.role == "head" || continue
    group = filter(r -> r.profile == profile && r.case_id == h.case_id, rows)
    values = [label(h.case_id)]
    mt = if candidate
      push!(values, cell(h))
      (h,)
    else
      b = only(filter(r -> r.role == "base", group))
      append!(values, [cell(b), cell(h), ratio_cell(b, h)])
      (b, h)
    end
    if native
      append!(values, [valid(r) ? string(r.julia_allocs) : "—" for r in mt])
    else
      for engine in RUST_ENGINES
        r = only(r for r in group if r.engine_variant == engine)
        push!(values, valid(r) ? "$(cell(r)) ($(ratio_cell(r, h)))" : cell(r))
      end
    end
    bad = unique(status_label(r) for r in group if !valid(r))
    push!(values, isempty(bad) ? "ok" : join(bad, ", "))
    println(io, "| ", join(values, " | "), " |")
  end
end

"""
    render_report(io, report)

Write the PR Markdown tables to `io` for the comparison and any head-only
candidate. Separate native regressions, two-round controls and bounded solves.
Show failure statuses instead of times and a dash for unavailable ratios.
"""
function render_report(io, report)
  println(io, "### Benchmark Results\n")
  println(io, "Base `$(shortsha(report.base))` · Head `$(shortsha(report.head))` · ", report.link)
  println(io, "\nWarm Julia calls, median per solve including RustCall. Prepared egglog excludes plan preparation. ",
          "Portable cases use exponential backoff per rule (1,000 matches for math, 6,000 for proofs, initial ban of 5 rounds). ",
          "Ratios divide MT base or the listed engine time by MT head time. Above 1× means MT head is faster. ",
          "Allocations are Julia-only. ",
          "See the run artifact for samples, quartiles, stops and traces.")
  for section in report.sections
    candidate = section.name == "candidate"
    title = candidate ? "Candidate · head only" : section.bootstrap ? "bootstrap: head suite" : "Base suite"
    println(io, "\n#### $title `$(shortsha(section.suite_sha))`")
    if isempty(section.rows)
      println(io, "\nBenchmark initialization failed. See run logs.")
      continue
    end
    for profile in SCOPES
      table(io, section.rows, profile, candidate)
    end
    isempty(section.errors) || println(io, "\nEvidence validation failed. See run logs.")
  end
end

"""
    verify_results(out)

Recheck a downloaded artifact rooted at `out`. Verify frozen and request
hashes, rebuild the expected rows from their files and raw trials, and compare
them with `results.json`. Return the report or throw on inconsistent evidence.

This does not rerun benchmarks. An accurate report can include failed rows;
successful verification alone does not mean every engine passed.
"""
function verify_results(out)
  report = JSON.parsefile(joinpath(out, "results.json"))
  for section in report.sections
    dir = joinpath(out, section.name)
    path = joinpath(dir, "frozen.json")
    frozen = JSON.parsefile(path)
    file_sha(path) == section.frozen_sha && frozen.digest == section.digest || error("suite digest mismatch")
    for (i, job) in enumerate(frozen.jobs)
      file_sha(joinpath(dir, "request-$i.json")) == job.sha || error("stale request")
    end
    keys = expected_keys(frozen, section.name, report, section.suite_sha)
    checked = collect_rows(dir, keys, section.failures)
    isempty(checked.errors) && length(section.rows) == length(keys) || error("invalid evidence")
    for (a, b) in zip(checked.rows, section.rows)
      JSON.parse(JSON.json(a)) == b || error("row summary mismatch")
    end
  end
  report
end

"""
    expected_keys(frozen, name, meta, suite_sha)

Enumerate every required row for a frozen section in file-number order.
The comparison needs base and head MT; a candidate needs only head MT.
Both need all three Rust variants for each portable job. Keep roles distinct
even when the checkouts have the same revision.
"""
function expected_keys(frozen, name, meta, suite_sha)
  keys = name == "candidate" ? [] : expected(frozen, "base", meta.base, meta.run_id)
  append!(keys, expected(frozen, "head", meta.head, meta.run_id))
  append!(keys, expected(frozen, "rust", suite_sha, meta.run_id))
end
