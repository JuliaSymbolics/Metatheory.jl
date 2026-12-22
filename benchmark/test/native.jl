# Included by runtests.jl. Check the MT-only include result, registry coverage
# and round trips through JSON for frozen seeds and a real trial.

@testset "native suite and frozen seeds" begin
  group = native_group
  @test group === SUITE
  @test !isdefined(B, :RustCall)
  @test Set(join(k, '/') for (k, _) in BenchmarkTools.leaves(group)) == Set(c.id for c in suite.records)
  @test length(suite.records) == 11
  @test length(suite.jobs) == 9
  restored = JSON.parse(JSON.json(inputs))
  @test workload(restored).digest == suite.digest
  @test JSON.json(B.flatten_input(B.restore_input(restored.addexpr))) == JSON.json(inputs.addexpr)
  @test B.restore_input(restored.prove1) == rewrite(B.ORIGINAL, B.impl)
  x = B.restore_input(restored.addexpr)
  @test x.head == :call && x.args[1] == :+ && length(x.args) == 4
  @test x.args[2].head == :call && length(x.args[2].args) == 2
  changed = B.cases((; inputs.addexpr, prove1 = B.flatten_input(:different)))
  @test only(filter(c -> c.id == "prop_logic/prove1", changed)).input == :different
  rw = only(filter(c -> c.kind == :rewrite, changed))
  @test !B.native_check(rw, B.native_call(rw)()).ok
  mktempdir() do dir
    raw = joinpath(dir, "trial.json")
    trial = BenchmarkTools.run(group["egraph"]["constructor"])
    BenchmarkTools.save(raw, trial)
    @test only(BenchmarkTools.load(raw)).times == trial.times
  end
end
