using Metatheory, Test
using Metatheory.Schedulers

nnodes(g::EGraph) = sum(length(c.nodes) for c in values(g.classes))

@testset "Saturation is reported only when an iteration changes nothing" begin
  # The second iteration merges two e-classes without adding an e-node, and
  # only that makes the last rule match.
  t = @theory a begin
    p(a) --> q(a)
    q(a) --> a
    k(q(a)) --> done(a)
  end
  g = EGraph(:(p(x)))
  k = addexpr!(g, :(k(x)))
  report = saturate!(g, t, SaturationParams(scheduler = SimpleScheduler))
  @test report.reason === :saturated
  @test in_same_class(g, k, addexpr!(g, :(done(x))))
end

@testset "Saturation is not reported after a dynamic rule merged e-classes itself" begin
  # The dynamic rule merges a and b and returns nothing: only then f(a, b) is f(x, x)
  t = @theory x begin
    :trigger => (union!(_egraph, addexpr!(_egraph, :a), addexpr!(_egraph, :b)); nothing)
    f(x, x) --> :done
  end
  g = EGraph(:(f(a, b)))
  addexpr!(g, :trigger)
  report = saturate!(g, t)
  @test report.reason === :saturated
  @test in_same_class(g, g.root, addexpr!(g, :done))
end

@testset "Anti-rules do not change the e-graph" begin
  t = @theory a begin
    !a != a
  end
  g = EGraph(:(p && q))
  report = saturate!(g, t, SaturationParams(scheduler = SimpleScheduler))
  @test report.reason === :saturated
  @test length(g.classes) == 3
  @test nnodes(g) == 3
end

@testset "Any vector of rules is a theory" begin
  r = @rule a b a + b == b + a
  g = EGraph(:(x + y))
  saturate!(g, [r])
  @test in_same_class(g, g.root, addexpr!(g, :(y + x)))
end

@testset "BackoffScheduler bans a rule on its own matches, and discards them" begin
  xs = [Symbol(:x, i) for i in 1:10]
  function egraph()
    g = EGraph(:(h(y)))
    foreach(x -> addexpr!(g, :(f($x))), xs)
    g
  end
  t = @theory a begin
    f(a) --> g(a) # 10 matches
    h(a) --> k(a) # 1 match
  end
  rewritten(g, x) = in_same_class(g, addexpr!(g, :(f($x))), addexpr!(g, :(g($x))))
  schedulerparams = (match_limit = 3, ban_length = 2)

  # The first rule has more matches than the limit: none of them is applied.
  # The second rule is not affected.
  g = egraph()
  saturate!(g, t, SaturationParams(; timeout = 1, schedulerparams))
  @test in_same_class(g, g.root, addexpr!(g, :(k(y))))
  @test !any(x -> rewritten(g, x), xs)

  # Every ban doubles the limit of the rule, until its matches fit. Iterations
  # are not wasted waiting for a ban to finish when nothing else can be done:
  # ban, ban again with limit 6, apply with limit 12, find that nothing changes.
  g = egraph()
  report = saturate!(g, t, SaturationParams(; timeout = 20, schedulerparams))
  @test report.reason === :saturated
  @test report.iterations == 5
  @test all(x -> rewritten(g, x), xs)
end

@testset "FreezingScheduler stops searching the e-classes that grow too much" begin
  t = @theory a b c begin
    a + b == b + a
    a + (b + c) == (a + b) + c
  end
  ex = :(a + (b + (c + (d + e))))

  g = EGraph(ex)
  s = FreezingScheduler(g, t; default_eclass_size_limit = 1, default_eclass_ban_length = 2)
  union!(g, g.root, addexpr!(g, :z))
  rebuild!(g)
  setiter!(s, 1)
  @test cansearch(s, 1, g.root)
  inform!(s, 1, g.root, 1) # the e-class has 2 e-nodes, more than the limit
  @test cansearch(s, 2, g.root) # the other rules of the iteration search it too
  Schedulers.rebuild!(s) # the iteration is over
  setiter!(s, 2)
  @test !cansearch(s, 1, g.root)
  setiter!(s, 4)
  @test cansearch(s, 1, g.root)

  # It is used by equality saturation
  simple, frozen = EGraph(ex), EGraph(ex)
  saturate!(simple, t, SaturationParams(timeout = 6, scheduler = SimpleScheduler))
  saturate!(
    frozen,
    t,
    SaturationParams(timeout = 6, scheduler = FreezingScheduler, schedulerparams = (default_eclass_size_limit = 2,)),
  )
  @test nnodes(frozen) < nnodes(simple)
end

@testset "FreezingScheduler lets every rule search an e-class before freezing it" begin
  # The first rule has no match, the second one has one: whatever their order,
  # both search the e-class of 21 e-nodes before it is frozen.
  t = @theory a b begin
    f(a, a) --> same(a)
    f(a, b) --> other(a, b)
  end
  g = EGraph(:(f(x, y)))
  foreach(i -> union!(g, g.root, addexpr!(g, i)), 1:20)
  rebuild!(g)
  report = saturate!(g, t, SaturationParams(scheduler = FreezingScheduler, timeout = 8))
  @test in_same_class(g, g.root, addexpr!(g, :(other(x, y))))
  @test report.reason === :saturated
end

@testset "FreezingScheduler keeps the latest search of merged e-classes" begin
  t = @theory a begin
    f(a) --> a
  end
  # One e-class is searched in the first iteration and the other in the
  # second. Merged, they make an e-class of 2 e-nodes searched in the second
  # iteration, which is frozen whatever the order of the two.
  for (first, second) in ((:x, :y), (:y, :x))
    g = EGraph(:(h(x, y)))
    a, b = addexpr!(g, first), addexpr!(g, second)
    s = FreezingScheduler(g, t; default_eclass_size_limit = 1)
    setiter!(s, 1)
    inform!(s, 1, a, 0)
    Schedulers.rebuild!(s)
    setiter!(s, 2)
    inform!(s, 1, b, 0)
    union!(g, a, b)
    rebuild!(g)
    Schedulers.rebuild!(s)
    setiter!(s, 3)
    @test !cansearch(s, 1, find(g, a))
  end
end

@testset "A theory can be used by many tasks at the same time" begin
  # https://github.com/JuliaSymbolics/Metatheory.jl/issues/224
  t = @theory a b c begin
    a + b == b + a
    a * b == b * a
    a + (b + c) == (a + b) + c
    a * (b * c) == (a * b) * c
  end
  function saturated_size()
    g = EGraph{Expr}(:(1 + (2 + (3 + (4 + (5 + 6))))))
    saturate!(g, t, SaturationParams(timeout = 100, timer = false))
    (length(g.classes), nnodes(g))
  end
  expected = saturated_size()
  sizes = fetch.([Threads.@spawn saturated_size() for _ in 1:64])
  @test all(==(expected), sizes)
end

_any_operation(op) = true
_any_operation(g, eclass) = true

@testset "Rules that e-graphs cannot use are rejected before the e-graph changes" begin
  # They work in classical rewriting, not in e-graphs. An operation is a
  # constant: there is no e-class to call the predicate function with.
  for r in ((@rule f((~op::_any_operation)(~x)) --> ~x), (@rule h(~x, ~op::_any_operation) --> (~op)(~x)))
    g = EGraph(:(h(a, b)))
    n_ids, n_classes = length(g.uf), length(g.classes)
    @test_throws UnsupportedRuleError saturate!(g, [@rule(h(~x, ~y) --> f(k(~x))), r])
    @test (length(g.uf), length(g.classes)) == (n_ids, n_classes)
    @test_throws UnsupportedRuleError Metatheory.EGraphs.ematch(g, r, g.root)
  end
  # A segment variable as the right-hand side builds a sequence of terms, not an e-class
  r = @rule f(~~xs) --> ~~xs
  @test r(:(f(a, b))) == [:a, :b]
  g = EGraph(:(h(f(a, b))))
  n_classes = length(g.classes)
  @test_throws UnsupportedRuleError saturate!(g, [@rule(h(~x) --> k(~x)), r])
  @test length(g.classes) == n_classes
end
