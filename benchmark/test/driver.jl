@testset "frozen harness versus candidate" begin
  root = realpath(joinpath(@__DIR__, "..", ".."))
  harness = joinpath(root, "benchmark")
  env = dirname(Base.active_project())
  lock = TOML.parsefile(joinpath(harness, "Manifest.toml"))
  changed = deepcopy(lock)
  only(changed["deps"]["BenchmarkTools"])["version"] = "0.0.0"
  @test_throws "incompatible dependency" verify_dependencies(lock, changed)
  mktempdir() do tmp
    candidate = joinpath(tmp, "candidate", "benchmark")
    for (name, _) in suite.sources
      path = normpath(joinpath(candidate, name))
      mkpath(dirname(path))
      cp(joinpath(harness, name), path)
    end
    for name in ("worker.jl", "report.jl", "run.jl")
      cp(joinpath(harness, name), joinpath(candidate, name))
    end
    open(joinpath(candidate, "..", "examples", "basic_maths_theory.jl"), "a") do io
      println(io, "\npush!(maths_theory, @rule inv(inv(~x)) --> ~x)")
    end
    @test select_suite(root, dirname(candidate)).suite == harness
    function frozen(dir, name)
      out = mkpath(joinpath(tmp, name))
      @test worker("freeze", dir, root, name, out, env) == "ok"
      JSON.parsefile(joinpath(out, "frozen.json"))
    end
    original = frozen(harness, "reference")
    other = frozen(candidate, "changed")
    @test original.digest == suite.digest == workload(original.inputs).digest
    @test JSON.json(original.inputs) == JSON.json(other.inputs) == JSON.json(inputs)
    @test original.digest != other.digest
    @test first(original.jobs).sha != first(other.jobs).sha
    rm(joinpath(candidate, "Manifest.toml"))
    @test_throws "incompatible harness" select_suite(dirname(candidate), root)
  end
end
