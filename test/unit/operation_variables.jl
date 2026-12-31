using Metatheory, Test

include("../call_term.jl")

# https://github.com/JuliaSymbolics/Metatheory.jl/issues/331
# A pattern variable as the operation of a term, as in `(~f)(~x)`.

"The calls of `term` as `CallTerm`s."
call_term(term) = term
call_term(ex::Expr) = Meta.isexpr(ex, :call) ? call(ex.args[1], map(call_term, ex.args[2:end])...) : ex

"""
`rule` rewrites `term` to `expected`, or does not match it if `expected` is
`nothing`, and does the same with terms that are not `Expr`.
"""
function test_rewrite(rule, term, expected)
  @test rule(term) == expected
  @test rule(call_term(term)) == call_term(expected)
end

@testset "Building a term from the operation" begin
  test_rewrite(@rule(apply(~f, ~x) --> (~f)(~x)), :(apply(sin, a)), :(sin(a)))
  test_rewrite(@rule((~f)(~x) --> (~f)(~x, ~x)), :(sin(1)), :(sin(1, 1)))
  test_rewrite(@rule((~f)(~~xs) --> (~f)(~~xs, 0)), :(f(a, b)), :(f(a, b, 0)))
  test_rewrite(@rule((~f)((~h)(~x)) --> (~h)((~f)(~x))), :(sin(cos(1))), :(cos(sin(1))))
  test_rewrite(@rule((~f)(~x) --> (~f)(~x, ~x)), :(Base.sin(1)), :(Base.sin(1, 1)))
  # A function object stays the same object: another function can have its name
  test_rewrite(@rule((~f)(~x) --> (~f)(~x, ~x)), Expr(:call, sin, 1), Expr(:call, sin, 1, 1))
end

@testset "The operation as an argument" begin
  test_rewrite(@rule((~f)(~x) --> apply(~f, ~x)), :(sin(1)), :(apply(sin, 1)))
  test_rewrite(@rule((~f)(~x) --> apply(~f, ~x)), :(Base.sin(1)), :(apply(Base.sin, 1)))
  test_rewrite(inv(@rule(apply(~f, ~x) --> (~f)(~x))), :(sin(a)), :(apply(sin, a)))
  test_rewrite(@rule((~f)() --> k(~f)), :(foo()), :(k(foo)))
  @test @rule((~f)(~x) => (f, x))(:(sin(1))) == (:sin, 1)
end

@testset "Matching only calls" begin
  r = @rule (~f)(~x) --> h(~x)
  test_rewrite(r, :(sin(1)), :(h(1)))
  test_rewrite(r, :a, nothing)
  test_rewrite(r, :(foo(1, 2)), nothing)
  test_rewrite(@rule((~f)(~x, ~y) --> h(~x)), :(a[1]), nothing)
  test_rewrite(@rule(g((~h)(~x)) --> k(~x)), :(g(a)), nothing)
  test_rewrite(@rule(g((~f)()) --> k(~f)), :(g(a)), nothing)
end

@testset "In a nested term" begin
  test_rewrite(@rule(g((~h)(~x)) --> k(~x)), :(g(sin(1))), :(k(1)))
  test_rewrite(@rule(g(~y, (~h)(~x)) --> (~h)(~y)), :(g(b, sin(1))), :(sin(b)))
  test_rewrite(@rule(g(~~ys, (~h)(~x)) --> (~h)(~~ys)), :(g(b, c, sin(1))), :(sin(b, c)))
end

@testset "Several occurrences" begin
  twice = @rule (~f)((~f)(~x)) --> (~f)(~x)
  test_rewrite(twice, :(sin(sin(1))), :(sin(1)))
  test_rewrite(twice, :(sin(cos(1))), nothing)
  test_rewrite(@rule((~f)(~f) --> k(~f)), :(sin(sin)), :(k(sin)))

  argument_first = @rule p(~f, (~f)(~x)) --> k(~x)
  test_rewrite(argument_first, :(p(sin, sin(1))), :(k(1)))
  test_rewrite(argument_first, :(p(cos, sin(1))), nothing)

  operation_first = @rule p((~f)(~x), ~f) --> k(~x)
  test_rewrite(operation_first, :(p(sin(1), sin)), :(k(1)))
  test_rewrite(operation_first, :(p(sin(1), cos)), nothing)
end

@testset "Types" begin
  test_rewrite(@rule((~f::Symbol)(~x) --> h(~x)), :(sin(1)), :(h(1)))
  test_rewrite(@rule((~f::Function)(~x) --> h(~x)), :(sin(1)), nothing)
  test_rewrite(@rule((~f::Function)(~x) --> h(~x)), Expr(:call, sin, 1), :(h(1)))
end

is_trigonometric(op) = op in (:sin, :cos)

@testset "Predicate functions" begin
  test_rewrite(@rule((~f::is_trigonometric)(~x) --> h(~x)), :(sin(1)), :(h(1)))
  test_rewrite(@rule((~f::is_trigonometric)(~x) --> h(~x)), :(exp(1)), nothing)
  test_rewrite(@rule(apply(~f::is_trigonometric, ~x) --> (~f)(~x)), :(apply(sin, a)), :(sin(a)))
  test_rewrite(@rule(apply(~f::is_trigonometric, ~x) --> (~f)(~x)), :(apply(exp, a)), nothing)
end

@testset "Slots declared without `~`" begin
  apply_rule = @rule apply(~f, ~x) --> (~f)(~x)
  for rule in (
    @rule(f, x, apply(f, x) --> f(x)),
    (@slots f x @rule apply(f, x) --> f(x)),
    only(@theory f x begin
      apply(f, x) --> f(x)
    end),
    @rule(f, x, apply(~f, x) --> f(~x)),
  )
    @test rule == apply_rule
    test_rewrite(rule, :(apply(sin, a)), :(sin(a)))
  end

  test_rewrite(@rule(f, x, g(f(x)) --> k(x)), :(g(sin(1))), :(k(1)))
  test_rewrite(@rule(f, x, f(f(x)) --> f(x)), :(sin(sin(1))), :(sin(1)))
  test_rewrite(@rule(f, x, f(f(x)) --> f(x)), :(sin(cos(1))), nothing)
  @test @rule(f, x, f(x) => (f, x))(:(sin(1))) == (:sin, 1)
  @test (@slots x y z @rule x(y + z) --> x * y + x * z)(:(k(a + b))) == :(k * a + k * b)

  # The predicate is written where the slot is declared, or on the operation
  for rule in (@rule(f::Symbol, x, f(x) --> h(x)), @rule(f, x, (f::Symbol)(x) --> h(x)))
    @test rule == @rule (~f::Symbol)(~x) --> h(~x)
    test_rewrite(rule, :(sin(1)), :(h(1)))
    test_rewrite(rule, Expr(:call, sin, 1), nothing)
  end

  # A name that is not declared is the name of a function
  test_rewrite(@rule(x, f(x) --> h(x)), :(f(1)), :(h(1)))
  test_rewrite(@rule(x, f(x) --> h(x)), :(sin(1)), nothing)

  ret = @capture f x :(sin(1)) f(x)
  @test ret
  @test (f, x) == (:sin, 1)
end

@testset "A segment variable is not an operation" begin
  @test_throws InvalidRuleError @macroexpand @rule (~~f)(~x) --> h(~x)
end
