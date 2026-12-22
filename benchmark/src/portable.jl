# Local comparisons and CI lower a Julia case once. MT uses the expanded rules;
# the encoder translates the corresponding portable trees for egg and egglog.

"""
    PortableTerm

A node shared by input trees and rule patterns. A ground tree such as `f(a)`
contains only applications and literals. A pattern can also contain slots.
"""
abstract type PortableTerm end

"""
    Slot(index::Int)

A pattern variable numbered within one directed rule. Both occurrences of
`x` in `f(x, x)` refer to `Slot(1)`; neither is the literal symbol `:x`.
"""
struct Slot <: PortableTerm
  index::Int
end

"""
    Literal(value::Union{Bool,Int,Symbol})

A typed leaf. `Literal(:f)` names a symbol, not the zero-argument call `f()`.
`Literal(true)` and `Literal(1)` have different encodings.
"""
struct Literal <: PortableTerm
  value::Union{Bool,Int,Symbol}
end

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

"""
    Application(op::Operator, args::Vector{PortableTerm})

Apply a constructor to its ordered children. For example, `f()` becomes
`Application(Operator(:f, 0, true), PortableTerm[])`.
"""
struct Application <: PortableTerm
  op::Operator
  args::Vector{PortableTerm}
end

"""
    PortableRule(left::PortableTerm, right::PortableTerm)

One direction of rewriting, with the same slot numbering on both sides.
For `firstof(x, y, z) --> x`, the left children are slots 1, 2 and 3 and
the entire right side is `Slot(1)`.
"""
struct PortableRule
  left::PortableTerm
  right::PortableTerm
end

"""
    PortableProblem(input, goal, rules, constructors)

The ground input, optional proof goal, ordered `PortableRule`s and dictionary
for decoding their terms. A proof has goal `Literal(true)`. A simplification
has goal `nothing`: the expected answer stays with the checker, not the engine.
"""
struct PortableProblem
  input::PortableTerm
  goal::Union{Nothing,Literal}
  rules::Vector{PortableRule}
  constructors::Dict{String,Union{Operator,Literal}}
end

literal(x::Union{Bool,Int,Symbol}) = Literal(x)
literal(x) = throw(ArgumentError("unsupported literal $(typeof(x))"))

function application(name, iscall, args, convert_child)
  name isa Symbol || throw(ArgumentError("expected a fixed symbolic operator"))
  op = Operator(name, length(args), iscall)
  Application(op, PortableTerm[convert_child(x) for x in args])
end

"""
    pattern_term(p::Pat)

Translate a compiled Julia pattern without changing its arity or slot indices.
Only fixed symbolic operators, typed literals and plain single-term variables
are portable. Reject variable operators, predicates and variable-length segments.
"""
function pattern_term(p::Pat)
  p.type === PAT_LITERAL && return literal(p.head)
  if p.type === PAT_EXPR
    p.head isa Pat && throw(ArgumentError("variable operator"))
    return application(p.name, p.iscall, p.children, pattern_term)
  end
  p.type === PAT_VARIABLE && p.predicate === Metatheory.alwaystrue ||
    throw(ArgumentError("unsupported predicate or segment $(p.name)"))
  Slot(p.idx)
end

"""
    ground_term(x; seed = false)

Read Julia syntax as a term without variables. Calls need a fixed symbolic
callee; leaves must be `Bool`, `Int` or `Symbol`.

Use `seed = true` to mirror MT's recursive preprocessing on insertion. For
example, `box(a + b + c)` becomes `box((a + b) + c)`; `*` works the same way.
Neither patterns nor extracted answers get this preprocessing.
"""
function ground_term(x; seed = false)
  x isa Expr || return literal(x)
  x.head === :call && isempty(x.args) && throw(ArgumentError("missing callee"))
  ex = seed ? Metatheory.EGraphs.preprocess(x) : x
  child = y -> ground_term(y; seed)
  ex.head === :call && return application(ex.args[1], true, @view(ex.args[2:end]), child)
  application(ex.head, false, ex.args, child)
end

"""
    @truth_tables

Build ground rewrites for every Boolean input to `==`, `||`, `⟹`, `&&` and
`!`. Keep the inputs with each row so `expand!` can check the captured Julia
fold against it before any engine runs.
"""
macro truth_tables()
  tables = Expr[]
  for (op, f, n) in ((:(==), ==, 2), (:||, |, 2), (:⟹, (a,b) -> !a || b, 2), (:&&, &, 2), (:!, !, 1))
    rows = Expr[]
    for xs in Iterators.product(ntuple(_ -> (false, true), n)...)
      lhs = op in (:&&, :||) ? Expr(op, xs...) : Expr(:call, op, xs...)
      push!(rows, :(($xs, @rule $lhs --> $(f(xs...)))))
    end
    push!(tables, :($(QuoteNode(op)) => [$(rows...)]))
  end
  esc(:(Dict($(tables...))))
end
const TABLES = @truth_tables

"""
    expand!(out, r)

Append directed Julia rules in source order. Keep a directed rule as written;
for an equality append the forward rule, then its inverse with slots numbered
from the new left side.

Only the Boolean folds captured from the propositional and calculational
theories can expand into truth tables. Check every row against the original
fold. Reject other callbacks and anti-rules rather than changing their meaning.
"""
function expand!(out, r)
  if r isa EqualityRule
    forward = direct(r)
    push!(out, forward, inv(forward))
  elseif r isa DirectedRule
    push!(out, r)
  elseif r isa DynamicRule && any(x -> x === r, Iterators.flatten((PROP_FOLDS, CALC_FOLDS)))
    for (xs, ground) in TABLES[r.left.name]
      r.right_fun(nothing, nothing, xs...) === ground.right.head || error("fold mismatch $xs")
      push!(out, ground)
    end
  else
    throw(ArgumentError("unsupported $(typeof(r))"))
  end
end

"""
    lower(c)

Return `(; problem, mt_rules)` for a single Julia case. Each directed rule
compiled for MT gives one rule in the same position in the `PortableProblem`.
There is no second theory to maintain.

Reject a bare slot on the left, even in the reverse direction of an equality.
Translation errors identify the case and the offending rule number or input.
"""
function lower(c)
  mt_rules = RewriteRule[]
  rules = PortableRule[]
  for (i, r) in enumerate(c.theory)
    try
      first_new = length(mt_rules) + 1
      expand!(mt_rules, r)
      for rule in @view mt_rules[first_new:end]
        left = pattern_term(rule.left)
        left isa Slot && throw(ArgumentError("ungrounded left side"))
        push!(rules, PortableRule(left, pattern_term(rule.right)))
      end
    catch e
      e isa InterruptException && rethrow()
      throw(ArgumentError("$(c.id) rule $i: $(sprint(showerror, e))"))
    end
  end
  input = try
    ground_term(c.input; seed = true)
  catch e
    e isa ArgumentError || rethrow()
    throw(ArgumentError("$(c.id) input: $(e.msg)"))
  end
  goal = c.kind == :proof ? Literal(true) : nothing
  problem = PortableProblem(input, goal, rules, infer_constructors(input, goal, rules))
  (; problem, mt_rules)
end
