# Included by runtests.jl. Exercise checkout selection and real freeze workers:
# a changed candidate must not replace the base suite or load the wrong package.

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
    @test select_suite(tmp, root) == (; suite = harness, bootstrap = true)
    mkpath(joinpath(tmp, "benchmark", "src"))
    @test_throws "incomplete base harness" select_suite(tmp, root)
    for (name, _) in suite.sources
      path = normpath(joinpath(candidate, name))
      mkpath(dirname(path))
      cp(joinpath(harness, name), path)
    end
    for name in ("worker.jl", "ci", "run.jl", "test", "README.md")
      cp(joinpath(harness, name), joinpath(candidate, name))
    end
    @test suite_files(root) == suite_files(dirname(candidate))
    src = mkpath(joinpath(dirname(candidate), "src"))
    cp(joinpath(root, "src", "Metatheory.jl"), joinpath(src, "Metatheory.jl"))
    log = joinpath(tmp, "wrong-package.log")
    open(log, "w") do io
      redirect_stderr(io) do
        @test worker("freeze", candidate, dirname(candidate), "wrong", tmp, env) == "error"
      end
    end
    @test occursin("wrong package", read(log, String))
    open(joinpath(candidate, "..", "examples", "basic_maths_theory.jl"), "a") do io
      println(io, "\npush!(maths_theory, @rule inv(inv(~x)) --> ~x)")
    end
    @test select_suite(root, dirname(candidate)).suite == harness
    @test suite_files(root) != suite_files(dirname(candidate))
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
    @test original.language_sha == sha(suite.language)
    @test any(x -> x.kind == "call" && x.name == "+" && x.arity == 2, original.constructors)
    rm(joinpath(candidate, "Manifest.toml"))
    @test_throws "incompatible harness" select_suite(dirname(candidate), root)
  end
end
