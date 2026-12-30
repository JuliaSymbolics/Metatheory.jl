
# Basic Mathematics Theory

mult_t = @commutative_monoid (*) 1
plus_t = @commutative_monoid (+) 0

minus_t = @theory a b begin
  a - a --> 0
  a + (-b) --> a - b
end

mulplus_t = @theory a b c begin
  0 * a --> 0
  a * 0 --> 0
  a * (b + c) == ((a * b) + (a * c))
  a + (b * a) --> ((b + 1) * a)
end

pow_t = @theory x y z n m p q begin
  (y^n) * y --> y^(n + 1)
  x^n * x^m == x^(n + m)
  (x * y)^z == x^z * y^z
  (x^p)^q == x^(p * q)
  x^0 --> 1
  0^x --> 0
  1^x --> 1
  x^1 --> x
  inv(x) == x^(-1)
end

# Numbers come first, then symbols, then calls. If two terms could each come before the other,
# `rewrite` would keep swapping them and never finish.
sort_key(x::Number) = (1, x)
sort_key(x::Symbol) = (2, x)
sort_key(x) = (3, string(x))

# restores n-arity of binarized + and * expressions
canonical_t = @theory x y xs ys begin
  (x + (+)(ys...)) --> +(x, ys...)
  ((+)(xs...) + y) --> +(xs..., y)
  (x * (*)(ys...)) --> *(x, ys...)
  ((*)(xs...) * y) --> *(xs..., y)

  (*)(xs...) => Expr(:call, :*, sort!(xs; by = sort_key)...)
  (+)(xs...) => Expr(:call, :+, sort!(xs; by = sort_key)...)
end


maths_theory = mult_t ∪ plus_t ∪ minus_t ∪ mulplus_t ∪ pow_t

postprocess_maths(x) = rewrite(x, canonical_t)



