# Included by runtests.jl. Check that the PR table pairs only compatible trials
# and keeps valid evidence when other rows are missing, stale or corrupt.

@testset "identity, pairing and failures" begin
  frozen = (; digest = suite.digest, native = ["prop_logic/demorgan"], jobs = [])
  base = only(expected(frozen, "base", "same-sha", "run"))
  head = only(expected(frozen, "head", "same-sha", "run"))
  a = (; base..., status = "ok", oracle = true, median_ns = 400.0)
  b = (; head..., status = "ok", oracle = true, median_ns = 200.0)
  @test matched_ratio(a, b) == 2.0
  @test ratio_cell(a, b) == "2.00×"
  for change in ((; timing_scope = "other"), (; suite_digest = "other"), (; oracle = false),
                 (; run_id = "other"), (; status = "unproved"))
    @test isnothing(matched_ratio(a, merge(b, change)))
  end
  for profile in ("fixed-2", "solve")
    job = (; profile, case_id = "prop_logic/demorgan")
    portable = (; digest = suite.digest, native = [], jobs = [job])
    mt = (; only(expected(portable, "head", "head-sha", "run"))..., status = "ok", oracle = true, median_ns = 200.0)
    rust = [(; key..., status = "ok", oracle = true, median_ns = ns)
            for (key, ns) in zip(expected(portable, "rust", "suite-sha", "run"), (100.0, 300.0, 400.0))]
    @test matched_ratio.(rust, Ref(mt)) == [0.5, 1.5, 2.0]
    @test isnothing(matched_ratio(first(rust), merge(mt, (; status = "resource_limit", oracle = false))))
    for change in ((; profile = "native"), (; suite_digest = "other"), (; timing_scope = "other"),
                   (; case_id = "other"), (; run_id = "other"), (; oracle = false), (; status = "unproved"))
      @test isnothing(matched_ratio(merge(first(rust), change), mt))
    end
    body = sprint(io -> table(io, [mt; rust], profile, true))
    @test occursin("100.0 ns (0.50×) | 300.0 ns (1.50×) | 400.0 ns (2.00×)", body)
  end
  mktempdir() do dir
    @test empty_output(dir) == realpath(dir)
    t = BenchmarkTools.Trial(BenchmarkTools.Parameters(evals = 1))
    @test_throws ErrorException statistics(t)
    for value in (0, -1, Inf, NaN)
      @test_throws ErrorException statistics(push!(copy(t), value, 0, 0, 0))
    end
    raw = joinpath(dir, "1.trial.json")
    BenchmarkTools.save(raw, push!(t, 400, 0, 0, 0))
    record = (; base..., status = "ok", oracle = true, diagnostics = nothing, raw_sha = file_sha(raw))
    row = joinpath(dir, "1.row.json")
    write(row, JSON.json(record))
    @test_throws ErrorException empty_output(dir)
    @test isfile(raw)
    keys = [base, head]
    missing = collect_rows(dir, keys, Dict())
    @test missing.rows[2].status == "error"
    @test isnothing(matched_ratio(missing.rows...))
    timed = run_limited(`$(Base.julia_cmd()) --startup-file=no -e 'sleep(60)'`, 0.1)
    @test timed == "resource_limit"
    interrupted = collect_rows(dir, keys, Dict("head" => timed))
    @test interrupted.rows[2].status == "resource_limit"
    @test interrupted.rows[1].median_ns == 400.0
    @test occursin("400.0 ns", sprint(io -> table(io, interrupted.rows, "native", false)))
    write(joinpath(dir, "2.row.json"), JSON.json(record))
    @test all(r -> r.status == "error", collect_rows(dir, keys, Dict()).rows)
    write(row, JSON.json(merge(record, (; run_id = "stale"))))
    @test collect_rows(dir, [base], Dict()).rows[1].status == "error"
    write(row, "{")
    @test !isempty(collect_rows(dir, [base], Dict()).errors)
  end
  hostile = "x | @everyone <script> [link](https://bad)"
  section = (; name = "candidate", suite_sha = repeat("1", 40), bootstrap = false,
               rows = [(; b..., case_id = hostile, julia_allocs = 0)], errors = [])
  meta = (; base = repeat("a", 40), head = repeat("b", 40), link = "Local run")
  body = sprint(render_report, (; meta..., sections = [section]))
  @test occursin("invalid-id", body) && !occursin("@everyone", body) && !occursin("<script>", body)
  @test !occursin("| Base/head |", body)
  failure = merge(section, (; rows = [], errors = [hostile]))
  body = sprint(render_report, (; meta..., sections = [failure]))
  @test occursin("initialization failed", body) && !occursin(hostile, body)
end
