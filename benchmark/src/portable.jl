# Local comparisons and CI lower a Julia case once. MT runs the directed rules;
# the encoder writes the same `Pat` and `Expr` trees for egg and egglog.

"""
    Operator(name::Symbol, arity::Int, iscall::Bool)

Identify a constructor by name, argument count and syntax. `f(x)` uses
`Operator(:f, 1, true)`; `Expr(:f, :x)` uses `Operator(:f, 1, false)` because
`f` is the expression head rather than the callee.
"""
struct Operator
  name::Symbol
  arity::Int
  iscall::Bool
end

function operator(name, args, iscall)
  name isa Symbol || throw(ArgumentError("expected a fixed symbolic operator"))
  Operator(name, length(args), iscall)
end

atom(x::Union{Bool,Int,Symbol}) = x
atom(x) = throw(ArgumentError("unsupported literal $(typeof(x))"))

isslot(_) = false
isslot(p::Pat) = p.type === PAT_VARIABLE && p.predicate === Metatheory.alwaystrue

subterms(x) = isexpr(x) ? (iscall(x) ? arguments(x) : children(x)) : ()

"""
    constructor(x)

Return the `Operator` of an expression or pattern, or the value of a leaf. Only
fixed symbolic operators and `Bool`, `Int` or `Symbol` leaves are portable.
Variables have no constructor: test them with `isslot` first. Predicates and
variable-length segments are errors.
"""
constructor(x) = atom(x)
constructor(x::Expr) = operator(iscall(x) ? operation(x) : head(x), subterms(x), iscall(x))
function constructor(p::Pat)
  p.type === PAT_LITERAL && return atom(p.head)
  p.type === PAT_EXPR || throw(ArgumentError("unsupported predicate or segment $(p.name)"))
  operator(p.name, p.children, p.iscall)
end

"""
    seeded(x)

Return `x` as MT inserts it. For example, `box(a + b + c)` becomes
`box((a + b) + c)`; `*` works the same way. Every class of a fresh graph has
one node, so extraction gives back the inserted tree.
"""
seeded(x) = extract!(EGraph(x), astsize)

isbool(p::Pat) = p.type === PAT_VARIABLE && p.predicate isa Metatheory.Patterns.TypePredicate && p.predicate.x === Bool

"""
    rewrites(r)

List the `(left, right)` pairs that egg and egglog need for one directed or
dynamic rule. They cannot call Julia, so a dynamic rule whose arguments are all
`::Bool` variables becomes one ground pair for each combination of inputs.
Reject other callbacks and anti-rules rather than changing their meaning.
"""
rewrites(r::DirectedRule) = ((r.left, r.right),)
function rewrites(r::DynamicRule)
  all(isbool, r.left.children) || throw(ArgumentError("unsupported dynamic rule"))
  inputs = Iterators.product(map(_ -> (false, true), r.patvars)...)
  [(Metatheory.Rules.instantiate(r.lhs_original, r.left, xs), atom(r.right_fun(nothing, nothing, xs...))) for xs in inputs]
end
rewrites(r) = throw(ArgumentError("unsupported $(typeof(r))"))

"""
    lower(c)

Return `(; problem, mt_rules)` for a single Julia case. An equality becomes a
forward rule, then its inverse with slots numbered from the new left side. MT
runs these rules, including dynamic ones. The problem holds what egg and egglog
need: the ground `input`, the `goal` (`true` for a proof, `nothing` for a
simplification, whose expected answer stays with the checker), the ordered
`(left, right)` pairs in `rules` and the `constructors` that decode answers.

Reject a bare slot on the left, even in the reverse direction of an equality.
Translation errors identify the case and the offending rule number or input.
"""
function lower(c)
  mt_rules = RewriteRule[]
  rules = Tuple{Any,Any}[]
  constructors = Dict{String,Union{Operator,Bool,Int,Symbol}}()
  for (i, r) in enumerate(c.theory)
    try
      for rule in (r isa EqualityRule ? (direct_left_to_right(r), direct_right_to_left(r)) : (r,))
        push!(mt_rules, rule)
        for (left, right) in rewrites(rule)
          isslot(left) && throw(ArgumentError("ungrounded left side"))
          register!(constructors, left)
          register!(constructors, right)
          push!(rules, (left, right))
        end
      end
    catch e
      e isa InterruptException && rethrow()
      throw(ArgumentError("$(c.id) rule $i: $(sprint(showerror, e))"))
    end
  end
  input = seeded(c.input)
  try
    register!(constructors, input)
  catch e
    e isa ArgumentError || rethrow()
    throw(ArgumentError("$(c.id) input: $(e.msg)"))
  end
  goal = c.kind == :proof ? true : nothing
  isnothing(goal) || register!(constructors, goal)
  (; problem = (; input, goal, rules, constructors), mt_rules)
end
