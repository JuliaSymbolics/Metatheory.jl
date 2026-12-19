@testset "native suite and frozen seeds" begin
  group = native_suite(suite.records)
  @test Set(join(k, '/') for (k, _) in BenchmarkTools.leaves(group)) == Set(c.id for c in suite.records)
  @test length(suite.records) == 11
  @test length(suite.jobs) == 9
  restored = JSON.parse(JSON.json(inputs))
  @test workload(restored).digest == suite.digest
  @test JSON.json(flatten_input(restore_input(restored.addexpr))) == JSON.json(inputs.addexpr)
  @test restore_input(restored.prove1) == rewrite(ORIGINAL, impl)
  x = restore_input(restored.addexpr)
  @test x.head == :call && x.args[1] == :+ && length(x.args) == 4
  @test x.args[2].head == :call && length(x.args[2].args) == 2
  changed = cases((; inputs.addexpr, prove1 = flatten_input(:different)))
  @test only(filter(c -> c.id == "prop_logic/prove1", changed)).input == :different
  rw = only(filter(c -> c.kind == :rewrite, changed))
  @test !native_check(rw, native_call(rw)()).ok
  mktempdir() do dir
    raw = joinpath(dir, "trial.json")
    trial = BenchmarkTools.run(group["egraph"]["constructor"])
    BenchmarkTools.save(raw, trial)
    @test only(BenchmarkTools.load(raw)).times == trial.times
  end
end
