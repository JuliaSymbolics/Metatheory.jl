using Metatheory
using Metatheory.Library
using Metatheory.Schedulers
using Test

mult_t = @commutative_monoid (*) 1
plus_t = @commutative_monoid (+) 0

minus_t = @theory a b begin
  # TODO Jacques Carette's post in zulip chat
  a - a --> 0
  a - b --> a + (-1 * b)
  -a --> -1 * a
  a + (-b) --> a + (-1 * b)
end


mulplus_t = @theory a b c begin
  # TODO FIXME these rules improves performance and avoids commutative
  # explosion of the egraph
  a + a --> 2 * a
  0 * a --> 0
  a * 0 --> 0
  a * (b + c) == ((a * b) + (a * c))
  a + (b * a) --> ((b + 1) * a)
end

# Dividing by zero makes a theory unsound: `0 * (y / 0)` would be both `0` and `y`.
# These guards only reject the e-classes that have a literal zero: a symbol, or
# `x + y`, passes them although its value can be zero, so the theory is still
# not sound. TODO: use a sign analysis instead, see
# https://github.com/JuliaSymbolics/Metatheory.jl/issues/318
is_number(g::EGraph, n::VecExpr, test) = !v_isexpr(n) && (c = get_constant(g, v_head(n)); c isa Number && test(c))
is_not_zero(g::EGraph, ec::EClass) = !any(n -> is_number(g, n, iszero), ec.nodes)
is_positive(g::EGraph, ec::EClass) = any(n -> is_number(g, n, >(0)), ec.nodes)

pow_t = @theory x y z n m p q begin
  (y^n) * y --> y^(n + 1)
  x::is_not_zero^n * x^m == x^(n + m)
  (x * y)^z == x^z * y^z
  (x::is_not_zero^p)^q == x^(p * q)
  x::is_not_zero^0 --> 1
  0^x::is_positive --> 0
  1^x --> 1
  x^1 --> x
  x * x --> x^2
  inv(x::is_not_zero) == x^(-1)
end

div_t = @theory x y z begin
  x / 1 --> x
  x::is_not_zero / (x / y::is_not_zero) --> y
  x::is_not_zero * (y / x) --> y
  x * (y / z) == (x * y) / z
  x::is_not_zero^(-1) == 1 / x
end

trig_t = @theory θ begin
  sin(θ)^2 + cos(θ)^2 --> 1
  sin(θ)^2 - 1 --> cos(θ)^2
  cos(θ)^2 - 1 --> sin(θ)^2
  tan(θ)^2 - sec(θ)^2 --> 1
  tan(θ)^2 + 1 --> sec(θ)^2
  sec(θ)^2 - 1 --> tan(θ)^2
  cot(θ)^2 - csc(θ)^2 --> 1
  cot(θ)^2 + 1 --> csc(θ)^2
  csc(θ)^2 - 1 --> cot(θ)^2
end

# Constant folding must not invent numbers that are not exact: a division by
# zero or a fraction of integers stay as they are.
function fold_division(a, b)
  iszero(b) && return nothing
  a isa Integer && b isa Integer || return a / b
  iszero(a % b) ? a ÷ b : nothing
end

function fold_power(a, b)
  iszero(a) && b <= 0 && return nothing
  a < 0 && b != round(b) && return nothing # only allow integer exponents for negative base
  a isa Integer && b isa Integer && b < 0 && return nothing
  a^b
end

# Dynamic rules
fold_t = @theory a b begin
  -(a::Number)          => -a
  a::Number + b::Number => a + b
  a::Number - b::Number => a - b
  a::Number * b::Number => a * b
  a::Number^b::Number   => fold_power(a, b)
  a::Number / b::Number => fold_division(a, b)
end

diff_t_onearg = @theory x begin
  diff(sqrt(x), x) --> 1 / 2 / sqrt(x)
  diff(cbrt(x), x) --> 1 / 3 / cbrt(x)^2
  diff(log(x), x) --> 1 / x
  diff(exp(x), x) --> exp(x)
  diff(sin(x), x) --> cos(x)
  diff(cos(x), x) --> -sin(x)
  diff(tan(x), x) --> (1 + tan(x)^2)
  diff(sec(x), x) --> sec(x) * tan(x)
  diff(csc(x), x) --> -csc(x) * cot(x)
  diff(cot(x), x) --> -(1 + cot(x)^2)
end

diff_t_base = @theory x y n begin
  diff(x, x) --> 1
  diff(n::Number, x) --> 0
  # diff(x^1, x) --> 1 # special case of next rule
  diff(x^(n::Number), x) --> n * x^(n - 1)
end

# Differentiation only goes one way: no rule tries to guess an integral.
diff_t_composite = @theory x a b c begin
  diff(a + b, x) --> diff(a, x) + diff(b, x)
  diff(a * b, x) --> diff(a, x) * b + a * diff(b, x) # product rule
  diff(a::is_not_zero^b, x) --> a^b * (diff(b, x) * log(a) + b * (diff(a, x) / a))
end

diff_t = diff_t_base ∪ diff_t_onearg ∪ diff_t_composite

cas = fold_t ∪ mult_t ∪ plus_t ∪ minus_t ∪ mulplus_t ∪ pow_t ∪ div_t ∪ trig_t ∪ diff_t


function customlt(x, y)
  if typeof(x) == Expr && typeof(y) == Expr
    # sort! requires a strict weak order; returning false for both directions
    # makes Expr argument order undefined (and version-dependent on Julia nightly).
    string(x) < string(y)
  elseif typeof(x) == typeof(y)
    isless(x, y)
  elseif x isa Symbol && y isa Number
    false
  elseif x isa Expr && y isa Number
    false
  elseif x isa Expr && y isa Symbol
    false
  else
    true
  end
end

"""Sort `*` factors and merge runs of equal non-number factors into powers."""
function canonical_mul_factors(xs)
  sorted = sort!(collect(xs), lt = customlt)
  out = Any[]
  i = 1
  while i <= length(sorted)
    x = sorted[i]
    n = 1
    while i + n <= length(sorted) && sorted[i + n] == x
      n += 1
    end
    if n == 1
      push!(out, x)
    elseif x isa Number
      push!(out, x^n)
    else
      push!(out, n == 2 ? :($x^2) : :($x^$n))
    end
    i += n
  end
  length(out) == 1 ? only(out) : Expr(:call, :*, out...)
end

canonical_t = @theory x y n xs ys begin
  # restore n-arity
  (x * x) --> x^2
  (x^n::Number * x) --> x^(n + 1)
  (x * x^n::Number) --> x^(n + 1)
  (x + (+)(ys...)) --> +(x, ys...)
  ((+)(xs...) + y) --> +(xs..., y)
  (x * (*)(ys...)) --> *(x, ys...)
  ((*)(xs...) * y) --> *(xs..., y)

  (*)(xs...) => canonical_mul_factors(xs)
  (+)(xs...) => Expr(:call, :+, sort!(xs; lt = customlt)...)
end


function simplcost(n::VecExpr, op, costs)
  v_isexpr(n) || return 1
  op === :block && return sum(costs)
  cost = 1
  (op ∈ (:∂, diff, :diff)) && (cost += 200)
  # prefer * over ^ when extraction costs tie (stable across Julia versions)
  (op === :^) && (cost += 0.5)
  cost + sum(costs)
end

"""Post-process to the canonical form used in assertions below."""
canonicalize(ex) = rewrite(ex, canonical_t)

"""Equality up to commutative sorting and power normalization in `canonical_t`."""
cas_eq(a, b) = canonicalize(a) == canonicalize(b)

function simplify(ex; steps = 4)
  params = SaturationParams()
  hist = UInt64[]
  push!(hist, hash(ex))
  for i in 1:steps
    g = EGraph(ex)
    saturate!(g, reverse(cas), params)
    ex = extract!(g, simplcost)
    ex = rewrite(ex, canonical_t)
    if !isexpr(ex) || hash(ex) ∈ hist
      return ex
    end
    push!(hist, hash(ex))
  end

end

@test :(4a) == simplify(:(2a + a + a))
@test :(a * b * c) == simplify(:(a * c * b))
@test :(2x) == simplify(:(1 * x * 2))
@test :((a * b)^2) == simplify(:((a * b)^2))
@test :((a * b)^6) == simplify(:((a^2 * b^2)^3))
@test :(a + b + d) == simplify(:(a + b + (0 * c) + d))
@test :(a + b) == simplify(:(a + b + (c * 0) + d - d))
@test :(a) == simplify(:((a + d) - d))
@test :(a + b + d) == simplify(:(a + b * c^0 + d))
@test :(a * b * x^(d + y)) == simplify(:(a * x^y * b * x^d))
@test :(a * b * x^74103) == simplify(:(a * x^(12 + 3) * b * x^(42^3)))

@test 1 == simplify(:((x + y)^(a * 0) / (y + x)^0))
@test 2 == simplify(:(cos(x)^2 + 1 + sin(x)^2))
@test 2 == simplify(:(cos(y)^2 + 1 + sin(y)^2))
@test 2 == simplify(:(sin(y)^2 + cos(y)^2 + 1))

@test :(y + sec(x)^2) == simplify(:(1 + y + tan(x)^2))
@test :(y + csc(x)^2) == simplify(:(1 + y + cot(x)^2))

@test simplify(:(diff(x^2, x))) == :(2x)
@test cas_eq(simplify(:(diff(x^(cos(x)), x))), :(x ^ cos(x) * (cos(x) / x + -(sin(x)) * log(x))))
@test simplify(:(x * diff(x^2, x) * x)) == :(2x^3)

@test cas_eq(simplify(:(diff(y^3, y) * diff(x^2 + 2, x) / y * x)), :(6 * x * x * y)) # :(3y * 2x^2)

@test cas_eq(simplify(:(6 * x * x * y)), :(6 * x * x * y))
@test simplify(:(diff(y^3, y) / y)) == :(3y)


# params = SaturationParams(
#   scheduler = BackoffScheduler,
  # eclasslimit = 5000,
#   timeout = 7,
#   # (match_limit = 1000, ban_length = 5),
#   #stopwhen=stopwhen,
# )

# ex = :((x + y)^(a * 0) / (y + x)^0)
# g = EGraph(ex)
# @profview println(saturate!(g, cas, params))

# ex = extract!(g, simplcost)
# ex = rewrite(ex, canonical_t; clean=false)


function EGraphs.make(g::EGraph{Expr,Type}, n::VecExpr)
  h = get_constant(g, v_head(n))
  v_isexpr(n) || return (h in (:im, im) ? Complex : typeof(h))
  v_iscall(n) || return (Any)

  op = (h isa Symbol) ? getfield(@__MODULE__, h) : op
  child_types = map(id -> g[id].data, v_children(n))
  return Base.promote_op(op, child_types...)
end


EGraphs.join(from::Type, to::Type) = typejoin(from, to)

function infer(e)
  g = EGraph{Expr,Type}(e)
  g[g.root].data
end


ex1 = :(cos(1 + 3.0) + 4 + (4 - 4im))
ex2 = :("ciao" * 2)
ex3 = :("ciao" * " mondo")

@test Complex == infer(ex1)
@test String == infer(ex3)
