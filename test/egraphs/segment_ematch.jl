using Metatheory
using Metatheory.EGraphs: ematch
using Test

# ============================================================
# Unit tests for segment e-matching
# ============================================================

@testset "Segment: f(~~xs) ematcher matches any arity" begin
  r = @rule f(~~xs) --> g(~~xs)

  # Zero children
  g0 = EGraph(:(f()))
  @test ematch(g0, r, g0.root) == 1

  # One child
  g1 = EGraph(:(f(a)))
  @test ematch(g1, r, g1.root) == 1

  # Three children
  g3 = EGraph(:(f(a, b, c)))
  @test ematch(g3, r, g3.root) == 1

  # Wrong head — no match
  gh = EGraph(:(h(a, b)))
  @test ematch(gh, r, gh.root) == 0
end

@testset "Segment: f(~~xs) --> g(~~xs) saturation" begin
  t = @theory begin
    f(~~xs) --> g(~~xs)
  end

  # f() → g()
  g0 = EGraph(:(f()))
  saturate!(g0, t)
  @test in_same_class(g0, addexpr!(g0, :(f())), addexpr!(g0, :(g())))

  # f(a) → g(a)
  g1 = EGraph(:(f(a)))
  saturate!(g1, t)
  @test in_same_class(g1, addexpr!(g1, :(f(a))), addexpr!(g1, :(g(a))))

  # f(a, b, c) → g(a, b, c)
  g3 = EGraph(:(f(a, b, c)))
  saturate!(g3, t)
  @test in_same_class(g3, addexpr!(g3, :(f(a, b, c))), addexpr!(g3, :(g(a, b, c))))
end

@testset "Segment: f(~~xs) == g(~~xs) bidirectional" begin
  t = @theory begin
    f(~~xs) == g(~~xs)
  end

  # f(a, b) ≡ g(a, b)
  g2 = EGraph(:(f(a, b)))
  saturate!(g2, t)
  @test in_same_class(g2, addexpr!(g2, :(f(a, b))), addexpr!(g2, :(g(a, b))))

  # g(x) ≡ f(x)  (reverse direction triggered)
  g_rev = EGraph(:(g(x)))
  saturate!(g_rev, t)
  @test in_same_class(g_rev, addexpr!(g_rev, :(g(x))), addexpr!(g_rev, :(f(x))))
end

@testset "Segment: fixed prefix/suffix — drop segment" begin
  t = @theory begin
    f(~a, ~~xs) --> h(~a)
  end

  g_drop = EGraph(:(f(1, 2, 3)))
  saturate!(g_drop, t)
  @test in_same_class(g_drop, addexpr!(g_drop, :(f(1, 2, 3))), addexpr!(g_drop, :(h(1))))
end

@testset "Segment: fixed prefix and suffix — reorder" begin
  # f(~a, ~~xs, ~b) --> g(~b, ~a)
  t = @theory begin
    f(~a, ~~xs, ~b) --> g(~b, ~a)
  end

  # f(1, 2, 3, 4): ~a=1, ~~xs=[2,3], ~b=4 → g(4, 1)
  g_reorder = EGraph(:(f(1, 2, 3, 4)))
  saturate!(g_reorder, t)
  @test in_same_class(g_reorder, addexpr!(g_reorder, :(f(1, 2, 3, 4))), addexpr!(g_reorder, :(g(4, 1))))

  # f(1, 4): arity=2 → ~a=1, ~~xs=[], ~b=4 → g(4, 1)
  g_min = EGraph(:(f(1, 4)))
  saturate!(g_min, t)
  @test in_same_class(g_min, addexpr!(g_min, :(f(1, 4))), addexpr!(g_min, :(g(4, 1))))

  # f(1): arity=1, needs >= 2 → no match
  g_too_small = EGraph(:(f(1)))
  saturate!(g_too_small, t)
  @test !in_same_class(g_too_small, addexpr!(g_too_small, :(f(1))), addexpr!(g_too_small, :(g(1, 1))))
end

@testset "Segment: extract segment onto RHS" begin
  # f(~a, ~~xs, ~b) --> g(~~xs)
  t = @theory begin
    f(~a, ~~xs, ~b) --> g(~~xs)
  end

  # f(1, 2, 3, 4): ~~xs=[2,3] → g(2, 3)
  g_ex = EGraph(:(f(1, 2, 3, 4)))
  saturate!(g_ex, t)
  @test in_same_class(g_ex, addexpr!(g_ex, :(f(1, 2, 3, 4))), addexpr!(g_ex, :(g(2, 3))))

  # f(1, 4): ~~xs=[] → g()
  g_empty = EGraph(:(f(1, 4)))
  saturate!(g_empty, t)
  @test in_same_class(g_empty, addexpr!(g_empty, :(f(1, 4))), addexpr!(g_empty, :(g())))
end

@testset "Segment: only-suffix pattern" begin
  # f(~~xs, ~b) --> h(~b, ~~xs)
  t = @theory begin
    f(~~xs, ~b) --> h(~b, ~~xs)
  end

  # f(1, 2, 3): ~~xs=[1,2], ~b=3 → h(3, 1, 2)
  g_sf = EGraph(:(f(1, 2, 3)))
  saturate!(g_sf, t)
  @test in_same_class(g_sf, addexpr!(g_sf, :(f(1, 2, 3))), addexpr!(g_sf, :(h(3, 1, 2))))
end

@testset "Segment: classical rewriting still works" begin
  # Classical (non-egraph) rewriting with ~~xs must be unaffected
  r_classic = @rule f(~~xs) --> g(~~xs)
  @test r_classic(:(f(1, 2, 3))) == :(g(1, 2, 3))
  @test r_classic(:(f()))       == :(g())
  @test r_classic(:(h(1, 2)))   === nothing
end

@testset "Non-segment theories: correctness unchanged" begin
  # A purely non-segment theory must give identical results to before
  comm_monoid = @theory begin
    ~a * ~b         --> ~b * ~a
    ~a * 1          --> ~a
    1 * ~a          --> ~a
    ~a * (~b * ~c)  --> (~a * ~b) * ~c
  end

  g = EGraph(:(a * (b * (1 * c))))
  saturate!(g, comm_monoid)
  @test in_same_class(g, g.root, addexpr!(g, :((a * b) * c)))
end

@testset "Segment: every e-node of an e-class is matched" begin
  t = @theory begin
    f(~~xs) --> g(~~xs)
  end

  # f(a, b, c) and f(d, e) are in the same e-class, both must be rewritten
  g2 = EGraph(:(f(a, b, c)))
  union!(g2, g2.root, addexpr!(g2, :(f(d, e))))
  rebuild!(g2)
  saturate!(g2, t)
  @test in_same_class(g2, g2.root, addexpr!(g2, :(g(a, b, c))))
  @test in_same_class(g2, g2.root, addexpr!(g2, :(g(d, e))))
end

@testset "Segment: nested segments, every combination is matched" begin
  t = @theory begin
    f(~~xs, g(~~ys)) --> h(k(~~xs), k(~~ys))
  end

  # {f(a, G), f(c, d, G)} where G = {g(b), g(e, e)}: 2 x 2 matches
  eg = EGraph(:(f(a, g(b))))
  union!(eg, eg.root, addexpr!(eg, :(f(c, d, g(b)))))
  union!(eg, addexpr!(eg, :(g(b))), addexpr!(eg, :(g(e, e))))
  rebuild!(eg)
  saturate!(eg, t)
  for rewritten in (:(h(k(a), k(b))), :(h(k(a), k(e, e))), :(h(k(c, d), k(b))), :(h(k(c, d), k(e, e))))
    @test in_same_class(eg, eg.root, addexpr!(eg, rewritten))
  end
end

reject_segment(::EGraph, ::AbstractVector{<:EClass}) = false
two_classes(::EGraph, classes::AbstractVector{<:EClass}) = length(classes) == 2

@testset "Segment: predicates of segment variables" begin
  rewritten(rule, ex, result) = (g = EGraph(ex); saturate!(g, [rule]); in_same_class(g, g.root, addexpr!(g, result)))

  # A function gets the e-graph and the vector of the e-classes of the segment
  never = @rule f(~~xs::reject_segment) --> g(~~xs)
  @test !rewritten(never, :(f(a, b)), :(g(a, b)))
  @test !rewritten(never, :(f()), :(g()))
  two = @rule f(~~xs::two_classes) --> g(~~xs)
  @test rewritten(two, :(f(a, b)), :(g(a, b)))
  @test !rewritten(two, :(f(a, b, c)), :(g(a, b, c)))

  # A type: every e-class of the segment has a literal of the type
  ints = @rule f(~~xs::Int) --> h(~~xs)
  @test rewritten(ints, :(f(1, 2)), :(h(1, 2)))
  @test !rewritten(ints, :(f(1, a)), :(h(1, a)))
  @test !rewritten(ints, :(f(a, b)), :(h(a, b)))
end
