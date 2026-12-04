using Metatheory, Test

# Constants of an e-graph are identified exactly: by type and `isequal`,
# never by their hash alone.
#
# The extracted terms are compared with `==`, which on `Expr` compares the
# types of the literals from Julia 1.13 on: `:(f(3, 3)) != :(f(3, 3.0))`.
# TODO: compare the types of the literals explicitly if Julia versions older
# than 1.13, where `:(f(3, 3)) == :(f(3, 3.0))`, are supported again.

@testset "Constants of different types stay different" begin
  # hash(1) == hash(1.0) == hash(true)
  g = EGraph(:(f(1.0, 1, true)))
  @test extract!(g, astsize) == :(f(1.0, 1, true))
  @test !in_same_class(g, addexpr!(g, 1), addexpr!(g, 1.0))
  @test !in_same_class(g, addexpr!(g, 1), addexpr!(g, true))

  # https://github.com/JuliaSymbolics/Metatheory.jl/issues/271
  t = @theory begin
    false --> 0 ≥ 1
  end
  g = EGraph{Expr}(false)
  saturate!(g, t)
  @test !in_same_class(g, g.root, addexpr!(g, 0))
  @test in_same_class(g, g.root, addexpr!(g, :(0 ≥ 1)))
end

struct CollidingHash
  x::Int
end
Base.hash(::CollidingHash, h::UInt) = hash(0x1234, h)

@testset "Constants with the same hash stay different" begin
  # https://github.com/JuliaSymbolics/Metatheory.jl/issues/287
  a, b = CollidingHash(1), CollidingHash(2)
  @test hash(a) == hash(b)
  g = EGraph(:(f($a, $b)))
  @test extract!(g, astsize) == :(f($a, $b))
  @test !in_same_class(g, addexpr!(g, a), addexpr!(g, b))
end

@testset "Equal constants are one constant" begin
  g = EGraph(:(f($([1, 2]), $([1, 2]))))
  @test in_same_class(g, addexpr!(g, [1, 2]), addexpr!(g, [1, 2]))
  @test in_same_class(g, addexpr!(g, big(3)), addexpr!(g, big(3)))
  @test !in_same_class(g, addexpr!(g, big(3)), addexpr!(g, 3))
end

@testset "Rewriting keeps the type of constants" begin
  fold = @theory a b begin
    a::Number + b::Number => a + b
  end
  g = EGraph(:(f(1 + 2, 3.0)))
  saturate!(g, fold)
  @test extract!(g, astsize) == :(f(3, 3.0))

  # A literal of a rule is not the same constant as a number that is `==` to it
  double = @theory a begin
    a + a --> 2 * a
  end
  g = EGraph(:(g(2.0, x + x)))
  saturate!(g, double)
  @test in_same_class(g, g.root, addexpr!(g, :(g(2.0, 2 * x))))
  @test !in_same_class(g, g.root, addexpr!(g, :(g(2, 2 * x))))

  only_int = @theory a begin
    a * 1 --> a
  end
  g = EGraph(:(x * 1.0))
  saturate!(g, only_int)
  @test extract!(g, astsize) == :(x * 1.0)
end
