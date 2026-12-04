
using Test, Metatheory

@testset "Merging" begin
  testexpr = :((a * 2) / 2)
  testmatch = :(a << 1)
  g = EGraph(testexpr)
  t2 = addexpr!(g, testmatch)
  union!(g, t2, Id(3))
  @test find(g, t2) == find(g, Id(3))
end

# testexpr = :(42a + b * (foo($(Dict(:x => 2)), 42)))

@testset "Simple congruence - rebuilding" begin
  g = EGraph()
  ec1 = addexpr!(g, :(f(a, b)))
  ec2 = addexpr!(g, :(f(a, c)))

  testexpr = :(f(a, b) + f(a, c))

  testec = addexpr!(g, testexpr)

  t1 = addexpr!(g, :b)
  t2 = addexpr!(g, :c)

  union!(g, t2, t1)
  @test find(g, t2) == find(g, t1)
  @test find(g, t2) == find(g, t1)
  rebuild!(g)
  @test find(g, ec1) == find(g, ec2)
end


@testset "Simple nested congruence" begin
  apply(n, f, x) = n == 0 ? x : apply(n - 1, f, f(x))
  f(x) = Expr(:call, :f, x)

  g = EGraph{Expr}(:a)

  a = addexpr!(g, :a)

  t1 = addexpr!(g, apply(6, f, :a))
  t2 = addexpr!(g, apply(9, f, :a))

  c_id = union!(g, t1, a) # a == apply(6,f,a)
  c2_id = union!(g, t2, a) # a == apply(9,f,a)

  rebuild!(g)

  pretty_dict(g)

  t3 = addexpr!(g, apply(3, f, :a))
  t4 = addexpr!(g, apply(7, f, :a))

  # f^m(a) = a = f^n(a) ⟹ f^(gcd(m,n))(a) = a
  @test find(g, t1) == find(g, a)
  @test find(g, t2) == find(g, a)
  @test find(g, t3) == find(g, a)
  @test find(g, t4) != find(g, a)

  # if m or n is prime, f(a) = a
  t5 = addexpr!(g, apply(11, f, :a))
  t6 = addexpr!(g, apply(1, f, :a))
  c5_id = union!(g, t5, a) # a == apply(11,f,a)

  rebuild!(g)

  @test find(g, t5) == find(g, a)
  @test find(g, t6) == find(g, a)
end

@testset "Congruence closure of random unions" begin
  # A linear congruential generator: the test does the same thing on every run
  seed = Ref(UInt64(42))
  function random(n::Int)
    seed[] = seed[] * 0x5851f42d4c957f2d + 0x14057b7ef767814f
    Int((seed[] >> 33) % UInt64(n)) + 1
  end

  # Terms are symbols, or operations applied to the terms that come before them
  terms = Any[:a, :b, :c, :d, :e, :f]
  operations = Tuple{Symbol,Vector{Int}}[(s, Int[]) for s in terms]
  seen = Set(terms)
  function add_random_terms!(n)
    while n > 0
      (op, arity) = ((:f, 1), (:g, 2), (:h, 2), (:k, 3))[random(4)]
      children = [random(length(terms)) for _ in 1:arity]
      term = Expr(:call, op, terms[children]...)
      term in seen && continue
      push!(seen, term)
      push!(terms, term)
      push!(operations, (op, children))
      n -= 1
    end
  end

  # The reference: merge terms with the same operation and equal children until nothing changes
  parent = Int[]
  root(i) = parent[i] == i ? i : (parent[i] = root(parent[i]))
  function close_naively!()
    changed = true
    while changed
      changed = false
      for i in eachindex(terms), j in 1:(i - 1)
        (op_i, children_i), (op_j, children_j) = operations[i], operations[j]
        if root(i) != root(j) && op_i == op_j && !isempty(children_i) && root.(children_i) == root.(children_j)
          parent[root(i)] = root(j)
          changed = true
        end
      end
    end
  end

  g = EGraph{Expr,Nothing}()
  ids = Id[]
  for round in 1:6
    add_random_terms!(60)
    for i in (length(ids) + 1):length(terms)
      push!(ids, addexpr!(g, terms[i]))
      push!(parent, i)
    end
    for _ in 1:8
      i, j = random(length(terms)), random(length(terms))
      union!(g, ids[i], ids[j])
      parent[root(i)] = root(j)
    end
    rebuild!(g; should_check_memo = true)
    close_naively!()

    same_partition = all(eachindex(terms)) do i
      all(j -> (find(g, ids[i]) == find(g, ids[j])) == (root(i) == root(j)), 1:(i - 1))
    end
    @test same_partition
    # Every term is found again in its e-class
    @test all(i -> find(g, addexpr!(g, terms[i])) == find(g, ids[i]), eachindex(terms))
  end
  @test length(g.classes) < length(terms)
end

@testset "Looking up an e-node of the e-graph leaves it as it is" begin
  g = EGraph(:(f(a, b)))
  union!(g, addexpr!(g, :a), addexpr!(g, :b))
  # The e-graph is not rebuilt yet: its e-node f(a, b) is not canonical
  n = g[g.root].nodes[1]
  lookup(g, n)
  rebuild!(g; should_check_memo = true)
  @test lookup(g, n) == find(g, g.root)
  @test find(g, addexpr!(g, :(f(b, a)))) == find(g, g.root)
  @test length(g.classes) == 2
end

@testset "E-nodes taken from the e-graph can be used after an equal e-node replaced them" begin
  g = EGraph{Expr,Nothing}()
  fa, fb = addexpr!(g, :(f(a))), addexpr!(g, :(f(b)))
  a, b, c = addexpr!(g, :a), addexpr!(g, :b), addexpr!(g, :c)
  # c has more parents than a: it stays the root when the two are merged
  foreach(term -> addexpr!(g, term), (:(p1(c)), :(p2(c)), :(p3(c))))
  held = [n for eclass in values(g.classes) for n in eclass.nodes]

  union!(g, a, b)
  rebuild!(g)
  @test find(g, fa) == find(g, fb)
  # f(a) and f(b) are one e-node now, but both are still held
  @test all(n -> lookup(g, n) != 0, held)
  foreach(v_hash!, held)

  union!(g, a, c)
  rebuild!(g; should_check_memo = true)
  @test find(g, fa) == find(g, fb) == find(g, addexpr!(g, :(f(c))))
  rebuild!(g)
  @test length(g.classes) == 5
  # a, b, c, f(c), p1(c), p2(c), p3(c)
  @test sum(length(eclass.nodes) for eclass in values(g.classes)) == 7
end

@testset "An e-node has at most VECEXPR_MAX_ARITY children" begin
  term = Expr(:call, :f)
  append!(term.args, fill(:a, VECEXPR_MAX_ARITY + 1))
  @test_throws ErrorException addexpr!(EGraph(), term)
end
