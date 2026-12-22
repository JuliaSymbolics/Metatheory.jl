abstract type PortableTerm end

struct Slot <: PortableTerm
  index::Int
end

struct Literal <: PortableTerm
  value::Union{Bool,Int,Symbol}
end

struct Operator
  name::Symbol
  arity::Int
  iscall::Bool
end

struct Application <: PortableTerm
  op::Operator
  args::Vector{PortableTerm}
end

struct PortableRule
  left::PortableTerm
  right::PortableTerm
end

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

# MT cleans each seed node on insertion, not patterns or extracted answers.
function ground_term(x; seed = false)
  x isa Expr || return literal(x)
  x.head === :call && isempty(x.args) && throw(ArgumentError("missing callee"))
  ex = seed ? Metatheory.EGraphs.preprocess(x) : x
  child = y -> ground_term(y; seed)
  ex.head === :call && return application(ex.args[1], true, @view(ex.args[2:end]), child)
  application(ex.head, false, ex.args, child)
end

# Only these captured folds have a finite, checked expansion. No arbitrary
# callback runs during lowering or in the portable MT solve.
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
