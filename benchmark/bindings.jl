import Pkg

# CI restores package sources but not RustCall's native scratch products.
# Pkg.instantiate skips the build when those sources are already installed.
Pkg.build("RustCall")
using RustCall, Statistics

const CRATE = joinpath(@__DIR__, "rust")
const LOCK = joinpath(CRATE, "Cargo.lock")
const LOCK_SHA = sha(read(LOCK))
const RC = @rust_crate CRATE release=true
sha(read(LOCK)) == LOCK_SHA || error("RustCall changed Cargo.lock")
const solve_case = RC.solve_case
const measure_ns = RC.measure_ns
const RUST_KINDS = ("egg-sym" => 0, "egg-custom" => 1, "egglog" => 3)

prepare(kind, payload) = RustCall.unwrap(RC.Prepared(UInt64(kind), Vector{UInt8}(codeunits(payload))))
stage_egglog(p, n = 1) = RustCall.unwrap(RC.stage_egglog(p, UInt64(n)))
rust_solve(p) = RustCall.unwrap(solve_case(p))
diagnostics(p) = JSON.parse(RustCall.unwrap(RC.diagnostics(p)))

function with_prepared(f, kind, payload)
  p = prepare(kind, payload)
  try
    f(p)
  finally
    finalize(p)
  end
end

function same_trace(c, cold, prepared)
  cold.scalar == prepared.scalar && length(cold.passes) == length(prepared.passes) || return false
  for (i, (a, b)) in enumerate(zip(cold.passes, prepared.passes))
    prime = b.priming
    prime.before == prime.after == prime.matches == 0 && !prime.updated || return false
    for key in (:initial_tuples, :initial_proved, :seed, :steps, :rounds, :stop, :resource_limit, :proved, :cost)
      getproperty(a, key) == getproperty(b, key) || return false
    end
    if c.kind == :math && i == length(cold.passes)
      all(p -> oracle(c, decode(p.answer), p.cost, p.proved), (a, b)) || return false
    else
      a.answer == b.answer || return false
    end
  end
  true
end

function rust_trace(job, p, cold)
  trace = diagnostics(p)
  fresh = isnothing(cold) ? nothing : diagnostics(cold)
  parity = isnothing(cold) || same_trace(job.c, fresh, trace)
  (; trace, fresh, parity)
end

function rust_control(job, kind)
  job.profile == "fixed-2" || return nothing
  payload = JSON.json(request(job; budgets = [1]))
  with_prepared(diagnostics, kind, payload)
end

function paired_clocks(p, kind)
  function pair(n)
    kind == 3 && stage_egglog(p, n)
    start = time_ns()
    inner = RustCall.unwrap(measure_ns(p, UInt64(n)))
    outer = time_ns() - start
    (; inner, outer, gap = Int(outer) - Int(inner))
  end
  map((1, 16)) do n
    for _ in 1:5
      pair(n)
    end
    pairs = [pair(n) for _ in 1:(n == 1 ? 201 : 31)]
    fraction = median(x.gap / x.inner for x in pairs)
    (; n, pairs, fraction, call_inclusive = fraction > 0.01)
  end
end

function rust_trial(job, kind, p, cold, save)
  control = rust_control(job, kind)
  before = rust_trace(job, p, cold)
  status = before.parity ? check_solve(job, before.trace, control) : "incompatible"
  status == "ok" || return result(status, (; before, control))
  f = () -> rust_solve(p)
  setup = kind == 3 ? () -> stage_egglog(p) : nothing
  isnothing(setup) || setup()
  f() == before.trace.scalar || error("Rust warmup mismatch")
  save(BenchmarkTools.run(trial_for(f, setup)))
  after = rust_trace(job, p, cold)
  status = after.parity ? check_solve(job, after.trace, control) : "incompatible"
  clocks = job.profile == "fixed-2" ? paired_clocks(p, kind) : nothing
  result(status, (; before, after, control, clocks))
end

function measure_rust(job, kind, save)
  with_prepared(kind, job.payload) do p
    kind == 3 || return rust_trial(job, kind, p, nothing, save)
    with_prepared(2, job.payload) do cold
      rust_trial(job, kind, p, cold, save)
    end
  end
end
