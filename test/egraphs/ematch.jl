using Metatheory
using Metatheory.EGraphs: ematch
using Test
using Metatheory.Library

# Simple E-Matching

include("../../examples/prove.jl")

@testset "Simple Literal" begin
  r = @rule 2 --> true
  g = EGraph(2)

  @test ematch(g, r, g.root) == 1
end

@testset "Composite Ground Terms" begin
  r = @rule f(2, 3) --> true
  g = EGraph(:(f(2, 3)))

  @test ematch(g, r, g.root) == 1
  @test ematch(g, r, Id(1)) == 0
  @test ematch(g, r, Id(2)) == 0

  g = EGraph(:(f(2, 4)))

  @test ematch(g, r, g.root) == 0
  @test ematch(g, r, Id(1)) == 0
  @test ematch(g, r, Id(2)) == 0


  r = @rule f(2, h(3, 4)) --> true
  g = EGraph(:(f(2, h(3, 4))))

  @test ematch(g, r, g.root) == 1
  @test ematch(g, r, Id(1)) == 0
  @test ematch(g, r, Id(2)) == 0
end

@testset "Pattern Variables" begin
  g = EGraph(:(f(2, 1)))
  r = @rule ~a --> true

  @test ematch(g, r, g.root) == 1
  @test ematch(g, r, Id(1)) == 1
  @test ematch(g, r, Id(2)) == 1
end

@testset "Type Assertions" begin
  r = @rule ~a::Int --> true
  g = EGraph(:(f(2, 1)))
  @test ematch(g, r, g.root) == 0

  g = EGraph(:3)
  @test ematch(g, r, g.root) == 1

  new_id = addexpr!(g, :f)
  union!(g, g.root, new_id)

  new_id = addexpr!(g, 4)
  union!(g, g.root, new_id)

  @test ematch(g, r, g.root) == 2
end

@testset "Predicate Assertions" begin
  r = @rule ~a::iseven --> true
  Base.iseven(g, ec::EClass) =
    any(ec.nodes) do n
      h = v_head(n)
      if has_constant(g, h)
        c = get_constant(g, h)
        return c isa Number && iseven(c)
      end
      false
    end

  g = EGraph(:(f(2, 1)))
  @test ematch(g, r, g.root) == 0

  g = EGraph(:2)
  @test ematch(g, r, g.root) == 1

  g = EGraph(:3)
  @test ematch(g, r, g.root) == 0

  new_id = addexpr!(g, :f)
  union!(g, g.root, new_id)

  new_id = addexpr!(g, 4)
  union!(g, g.root, new_id)

  @test ematch(g, r, g.root) == 1
end


@testset "Non-Ground Terms" begin
  g = EGraph(:(f(2, 1)))
  r = @rule f(2, ~a) --> true

  @test ematch(g, r, g.root) == 1
  @test ematch(g, r, Id(1)) == 0
  @test ematch(g, r, Id(2)) == 0

  r = @rule f(~a, ~a) --> true
  @test ematch(g, r, g.root) == 0

  g = EGraph(:(f(2, 2)))
  @test ematch(g, r, g.root) == 1

  g = EGraph(:(f(h(3, 4), h(3, 4))))
  @test ematch(g, r, g.root) == 1
end


r = @theory begin
  max(~x, ~y) --> 2 * ~x % ~y
  max(~x, ~y) --> sin(~x)
  sin(~x) --> max(~x, ~x)
end
@testset "Basic Equalities 1" begin
  g = EGraph(:(max(b, c)))

  t2 = addexpr!(g, :(max(d, d)))
  saturate!(g, r)

  t1 = addexpr!(g, :(max(b, c)))

  @test !in_same_class(g, t1, t2)
end


r = @theory begin
  ~a * 1 --> :foo
  ~a * 2 --> :bar
  1 * ~a --> :baz
  2 * ~a --> :mag
end

@testset "Matching Literals" begin
  g = EGraph()
  ec_1 = addexpr!(g, :(a * 1))
  ec_2 = addexpr!(g, :(a * 2))
  ec_1r = addexpr!(g, :(1 * a))
  ec_2r = addexpr!(g, :(2 * a))
  ec_foo = addexpr!(g, :foo)
  ec_bar = addexpr!(g, :bar)
  ec_baz = addexpr!(g, :baz)
  ec_mag = addexpr!(g, :mag)

  saturate!(g, r)

  @test in_same_class(g, ec_1, ec_foo)
  @test !in_same_class(g, ec_2, ec_foo)
  @test !in_same_class(g, ec_1, ec_bar)
  @test in_same_class(g, ec_2, ec_bar)

  @test in_same_class(g, ec_1r, ec_baz)
  @test in_same_class(g, ec_2r, ec_mag)
  @test !in_same_class(g, ec_2r, ec_baz)
  @test !in_same_class(g, ec_1r, ec_mag)
end


@testset "Matching Literals in Dynamic Rules" begin
  g = EGraph()

  ec_xy = addexpr!(g, :(x + y))
  ec_1 = addexpr!(g, 1)
  union!(g, ec_xy, ec_1)
  # 1: x
  # 2: y
  # 3: %1 + %2, 1

  r2 = @theory a b begin
    a::Number => :($a + 0)
    :x + :y => :y
  end
  saturate!(g, r2)
end


comm_monoid = @commutative_monoid (*) 1

@testset "Basic Equalities - Commutative Monoid" begin
  @test test_equality(comm_monoid, :(a * (c * (1 * d))), :(c * (1 * (d * a))))
  @test test_equality(comm_monoid, :(x * y), :(y * x))
  @test test_equality(comm_monoid, :((x * x) * (x * 1)), :(x * (x * x)))
end


comm_group = @commutative_group (+) 0 inv
t = comm_monoid ∪ comm_group ∪ (@distrib (*) (+))

@testset "Basic Equalities - Comm. Monoid, Abelian Group, Distributivity" begin
  @test test_equality(t, :((a * b) + (a * c)), :(a * (b + c)))
  @test test_equality(t, :(a * (c * (1 * d))), :(c * (1 * (d * a))))
  @test test_equality(t, :(a + (b * (c * d))), :(((d * c) * b) + a))
  @test test_equality(t, :((x + y) * (a + b)), :((a * (x + y)) + b * (x + y)), :((x * (a + b)) + y * (a + b)))
  @test test_equality(t, :(((x * a + x * b) + y * a) + y * b), :((x + y) * (a + b)))
  @test test_equality(t, :(a + (b * (c * d))), :(((d * c) * b) + a))
  @test test_equality(t, :(a + inv(a)), 0, :((x * y) + inv(x * y)), :(1 * 0))
end

@testset "Basic Equalities - False statements" begin
  @test !test_equality(t, :((a * b) + (a * c)), :(a * (b + a)))
  @test !test_equality(t, :((a * c) + (a * c)), :(a * (b + c)))
  @test !test_equality(t, :(a * (c * c)), :(c * (1 * (d * a))))
  @test !test_equality(t, :(c + (b * (c * d))), :(((d * c) * b) + a))
  @test !test_equality(t, :((x + y) * (a + c)), :((a * (x + y)) + b * (x + y)))
  @test !test_equality(t, :((x * (a + b)) + y * (a + b)), :((x + y) * (a + c)))
  @test !test_equality(t, :(((x * a + x * b) + y * a) + y * b), :((x + y) * (a + x)))
  @test !test_equality(t, :(a + (b * (c * a))), :(((d * c) * b) + a))
  @test !test_equality(t, :(a + inv(a)), :a)
  @test !test_equality(t, :((x * y) + inv(x * y)), 1)
end

# Issue 21
simp_theory = @theory begin
  sin() => :foo
end
g = EGraph(:(sin()))
saturate!(g, simp_theory)
@test extract!(g, astsize) == :foo

module Bar
var = :bar
using Metatheory

t = @theory begin
  woo(:foo) => var
end
end

module Foo
var = :foo
using Metatheory

t = @theory begin
  woo(:foo) => var
end
end


g = EGraph{Expr}(:(woo(foo)));
saturate!(g, Bar.t);
saturate!(g, Foo.t);

@testset "Different modules" begin
  @test in_same_class(g, addexpr!(g, :foo), addexpr!(g, :bar))
end


comm_monoid = @theory begin
  ~a * ~b --> ~b * ~a
  ~a * 1 --> ~a
  ~a * (~b * ~c) --> (~a * ~b) * ~c
  ~a::Number * ~b::Number => ~a * ~b
end

G = EGraph(:(3 * 4))
@testset "Basic Constant Folding Example - Commutative Monoid" begin
  @test test_equality(comm_monoid, :(3 * 4), 12)
  @test test_equality(comm_monoid, :(3 * 4), 12, :(4 * 3), :(6 * 2))
end


@testset "Basic Constant Folding Example 2 - Commutative Monoid" begin
  ex = :(a * 3 * b * 4)
  g = EGraph(ex)
  ids = [addexpr!(g, e) for e in (:((3a) * (4b)), :((12a) * b), :(((6 * 2) * b) * a))]
  saturate!(g, comm_monoid)
  @test in_same_class(g, ids...)
end

@testset "Type Assertions in Ematcher" begin
  some_theory = @theory begin
    ~a * ~b --> ~b * ~a
    ~a::Number * ~b::Number --> sin(~a, ~b)
    ~a::Int64 * ~b::Int64 --> cos(~a, ~b)
    ~a * (~b * ~c) --> (~a * ~b) * ~c
  end

  g = EGraph(:(2 * 3))
  saturate!(g, some_theory)

  @test test_equality(some_theory, :(2 * 3), :(sin(2, 3)); g)
  @test test_equality(some_theory, :(sin(2, 3)), :(cos(3, 2)); g)
end


@testset "Theory-level predicate slots in Ematcher" begin
  some_theory2 = @theory a::Number b::Number begin
    a * b --> sin(a, b)
  end

  g = EGraph(:(2 * 3))
  saturate!(g, some_theory2)
  @test test_equality(some_theory2, :(2 * 3), :(sin(2, 3)); g)

  g2 = EGraph(:(x * 3))
  saturate!(g2, some_theory2)
  @test !in_same_class(g2, addexpr!(g2, :(sin(x, 3))), g2.root)
end

@testset "Predicates in Ematcher" begin
  g = EGraph(:(2 * 3))
  zero_id = addexpr!(g, 0)

  some_theory = @theory begin
    ~a::iszero * ~b --> 0
    ~a * ~b --> ~b * ~a
  end

  Base.iszero(g::EGraph, ec::EClass) = in_same_class(g, zero_id, ec.id)

  saturate!(g, some_theory)

  @test test_equality(some_theory, :(a * b * 0), 0)
end

@testset "Dynamic rule predicates in EMatcher" begin
  g = EGraph(:(2 * 3))
  zero_id = addexpr!(g, 0)

  some_theory = @theory begin
    ~a * ~b => 0 where (iszero(a) || iszero(b))
    ~a * ~b --> ~b * ~a
  end

  Base.iszero(ec::EClass) = in_same_class(g, zero_id, ec.id)

  saturate!(g, some_theory)

  @test test_equality(some_theory, :(a * b * 0), 0)
end

@testset "Inequalities" begin
  failme = @theory p begin
    p != !p
    :foo == !:foo
    :foo --> :bazoo
    :bazoo --> :wazoo
  end

  g = EGraph{Expr}(:foo)
  report = saturate!(g, failme)
  @test report.reason === :contradiction
end

never_true(::EGraph, ::EClass) = false
always_true(::EGraph, ::EClass) = true

@testset "Predicates of repeated pattern variables" begin
  # https://github.com/JuliaSymbolics/Metatheory.jl/issues/246
  # The predicate holds for the variable, whichever occurrence it is written on
  for t in (
    (@theory a begin
      a::never_true / a --> 1
    end),
    (@theory a begin
      a / a::never_true --> 1
    end),
  )
    g = EGraph(:(x / x))
    saturate!(g, t)
    @test !in_same_class(g, g.root, addexpr!(g, 1))
  end
end

has_literal(g::EGraph, ec::EClass, test) = any(n -> !v_isexpr(n) && test(get_constant(g, v_head(n))), ec.nodes)
has_number(g::EGraph, ec::EClass) = has_literal(g, ec, x -> x isa Number)
has_one(g::EGraph, ec::EClass) = has_literal(g, ec, isone)

@testset "The predicates of an equality hold in both directions" begin
  rewrites(t, from, to) = (eg = EGraph(from); saturate!(eg, t); in_same_class(eg, eg.root, addexpr!(eg, to)))

  # A predicate written on one side also holds when the other side is matched
  t = @theory x begin
    u(x::has_one) == w(x)
  end
  @test rewrites(t, :(u(1)), :(w(1)))
  @test rewrites(t, :(w(1)), :(u(1)))
  @test !rewrites(t, :(w(2)), :(u(2)))

  # Predicates written on the two sides must both hold
  t = @theory x begin
    u(x::has_number) == w(x::has_one)
  end
  @test rewrites(t, :(u(1)), :(w(1)))
  @test rewrites(t, :(w(1)), :(u(1)))
  @test !rewrites(t, :(u(2)), :(w(2)))
  @test !rewrites(t, :(w(a)), :(u(a)))

  # Anti-rules combine them too
  t = @theory x begin
    u(x::has_number) != w(x::has_one)
  end
  eg = EGraph(:(u(1)))
  union!(eg, eg.root, addexpr!(eg, :(w(1))))
  @test saturate!(eg, t).reason === :contradiction
end

@testset "Dynamic rules get e-classes for variables with a predicate function" begin
  kinds = Set{Type}()
  t = @theory a b begin
    a::always_true * b => (push!(kinds, typeof(a), typeof(b)); nothing)
  end
  # `2` is a literal and `y` is not: both are passed as e-classes
  g = EGraph(:(f(2 * x, y * x)))
  saturate!(g, t, SaturationParams(timeout = 1))
  @test kinds == Set{Type}([EClass{Nothing}])
end
