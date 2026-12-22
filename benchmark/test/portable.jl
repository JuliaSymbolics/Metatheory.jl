# Included by runtests.jl. Check structural translation, typed round trips,
# unsupported cases and answer validation before building Rust bindings.

"""
    fixture(rules, input; expected = true, budgets = [1])

Make a local case for translation and engine tests without adding it to the
registry. By default it asks for a proof in one round.
"""
fixture(rules, input; expected = true, budgets = [1]) =
  B.problem("fixture", rules, input; expected, budgets)

@testset "ordered rules and typed constructors" begin
  r = @rule (~a + ~b) == (~b + ~a)
  pair = B.lower(fixture([r], :(a + b))).problem.rules
  @test length(pair) == 2
  for rule in pair
    @test rule.left.args == [B.Slot(1), B.Slot(2)]
    @test rule.right.args == [B.Slot(2), B.Slot(1)]
  end
  for folds in (B.PROP_FOLDS, B.CALC_FOLDS)
    rows = B.lower(fixture(folds, true)).problem.rules
    @test length(rows) == 18
    for row in rows
      source = only(filter(r -> r.left.name == row.left.op.name, folds))
      xs = [x.value for x in row.left.args]
      @test source.right_fun(nothing, nothing, xs...) === row.right.value
    end
  end
  terms = Any[true, 1, Symbol("true"), false, 0, -1, :ub, :(a - b), :(p && q), :(p || q),
              :f, :(f()), :(f(a)), :(f(a,b,c)), Expr(:f, :a), :(inv(a,b)), :(λ(猫)), Symbol("a) b")]
  problem = B.lower(fixture(RewriteRule[], Expr(:tuple, terms...))).problem
  @test allunique(B.render.(B.ground_term.(terms)))
  for x in terms, log in (true, false)
    @test B.same_term(B.decode(problem, B.render(B.ground_term(x), log)), x)
  end
  f = B.token(B.Operator(:f, 1, true))
  for bad in (f, "($f)", "($f N1 N1)", "($f N1", "(N1 N1)", "Bt Bf", "N432", "Bogus", "")
    @test_throws ErrorException B.decode(problem, bad)
  end
  seed = :(box(a + b + c, a * b * c))
  normalized = B.lower(fixture([@rule (~x + ~y + ~z) --> ~x], seed)).problem
  @test B.decode(normalized, B.render(normalized.input)) == :(box((a + b) + c, (a * b) * c))
  @test only(normalized.rules).left.op.arity == 3
  @test B.egg_language(reverse(suite.jobs)) == suite.language
  @test B.egg_language([B.portable_job(fixture([r], :(u + 42)))]) ==
        B.egg_language([B.portable_job(fixture([r], :(v + 3)))])
end

@testset "unsupported input stays local" begin
  for r in [(@rule inv(~x::Bool) --> true), (@rule inv(~~x) --> true), (@rule inv(~x) != ~x),
            (@rule inv(~x) => 1), (@rule (~f)(~x) --> true), (@rule inv(~x) --> 1.5),
            (@rule ~x --> f(~x)), (@rule f(~x) == ~x)]
    @test_throws "fixture rule 1" B.lower(fixture([r], :x))
  end
  for input in (1.5, :(f(:x)), :((f(x))(y)))
    bad = fixture(RewriteRule[], input)
    @test_throws "fixture input" B.lower(bad)
    jobs = portable_jobs([bad, first(suite.records)])
    @test occursin("fixture input", JSON.parse(first(jobs).payload).unsupported)
    @test last(jobs).payload == first(suite.jobs).payload
  end
  for budgets in (Int[], [0], [1, -1])
    @test_throws ArgumentError compare(RewriteRule[], true; expected = true, budgets)
  end
  @test_throws ArgumentError compare("unknown")
  @test_throws ArgumentError compare("egraph/constructor")
  @test_throws ArgumentError compare("basic_maths/simpl1"; profile = "fixed-2")
end

@testset "acceptance belongs to the case" begin
  math = first(suite.records)
  @test B.oracle(math, :((d + b) + a), 5, false)
  @test !B.oracle(math, :((a + b) + b), 5, false)
  @test !B.oracle(math, :(a + b), 3, false)
  @test !B.oracle(math, :(a + b + d), 4, false)
  @test !B.oracle(suite.records[3], 1, 1, true)
  @test !B.oracle(suite.records[3], true, 1, false)
  generic = fixture(RewriteRule[], :x; expected = :((a + b) + d))
  @test !B.oracle(generic, :((d + b) + a), 5, false)
  typed = fixture(RewriteRule[], :x; expected = :(f(true)))
  @test !B.oracle(typed, :(f(1)), 2, false)
end
