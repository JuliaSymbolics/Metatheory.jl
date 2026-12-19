using Metatheory, Metatheory.Library, Random

const EXAMPLES = ("basic_maths", "propositional_logic", "calculational_logic", "while_superinterpreter")
example(name) = joinpath(@__DIR__, "..", "examples", name * "_theory.jl")
include(example(EXAMPLES[1]))
include(example(EXAMPLES[2]))
const PROP_FOLDS = fold
include(example(EXAMPLES[3]))
const CALC_FOLDS = fold
include(example(EXAMPLES[4]))

const ORIGINAL = :(((p ⟹ q) && (r ⟹ s) && (p || r)) ⟹ (q || s))
const DEMORGAN = :(!(p || q) == (!p && !q))
const FREGE = :((p ⟹ (q ⟹ r)) ⟹ ((p ⟹ q) ⟹ (p ⟹ r)))
const PROGRAM = :((while x < 10
  x = x + 1
end;
x), $(Mem(:x => 3)))

function nested_expr(rng, level)
  letter() = Symbol(rand(rng, 'a':'z'))
  level == 0 && return letter()
  :(($(letter()))($(letter())) + $(letter()) + $(rand(rng, 1:100)) * $(nested_expr(rng, level - 1)))
end

# Flat postorder: include the callee as a child (even for n-ary calls).
function flatten_input(x, out = Any[])
  if x isa Expr
    for child in x.args
      flatten_input(child, out)
    end
    push!(out, ("expr", String(x.head), length(x.args)))
  elseif x isa Symbol
    push!(out, ("symbol", String(x)))
  elseif x isa Bool || x isa Int
    push!(out, (x isa Bool ? "bool" : "int", x))
  else
    throw(ArgumentError("unsupported seed atom: $(typeof(x))"))
  end
  out
end

function restore_input(nodes)
  stack = Any[]
  for node in nodes
    tag, value = node
    if tag == "expr"
      n = node[3]::Int
      0 <= n <= length(stack) || error("invalid seed arity")
      start = length(stack) - n
      expr = Expr(Symbol(value), view(stack, start+1:length(stack))...)
      resize!(stack, start)
      push!(stack, expr)
    elseif tag == "symbol"
      push!(stack, Symbol(value))
    elseif tag == "bool" || tag == "int"
      push!(stack, tag == "bool" ? value::Bool : value::Int)
    else
      error("unknown seed tag")
    end
  end
  only(stack)
end

freeze_inputs() = (prove1 = flatten_input(rewrite(ORIGINAL, impl)),
                   addexpr = flatten_input(nested_expr(Xoshiro(0), 2000)))

struct Case
  id::String
  kind::Symbol
  theory::Theory
  input::Any
  oracle::Any
  passes::Int
  timeout::Int
  budgets::Vector{Int}
end

function cases(inputs)
  prop, calc = propositional_logic_theory, calculational_logic_theory
  proof = restore_input(inputs.prove1)
  Case[
    Case("basic_maths/simpl1", :math, maths_theory, :(a + (b + ((0 * c) + d))), :(a + b + d), 1, 8, [3]),
    Case("basic_maths/simpl2", :math, maths_theory, :(((0 + (1 * foo) * 0) + (a * 0)) + a), :a, 1, 8, [3]),
    Case("prop_logic/prove1", :proof, prop, proof, true, 2, 6, [5, 5]),
    Case("prop_logic/demorgan", :proof, prop, DEMORGAN, true, 1, 10, [2]),
    Case("prop_logic/freges_theorem", :proof, prop, FREGE, true, 1, 10, [5]),
    Case("calc_logic/demorgan", :proof, calc, DEMORGAN, true, 1, 10, [2]),
    Case("calc_logic/freges_theorem", :proof, calc, FREGE, true, 2, 10, [6, 6]),
    Case("egraph/constructor", :constructor, RewriteRule[], nothing, nothing, 0, 0, Int[]),
    Case("egraph/addexpr", :addexpr, RewriteRule[], restore_input(inputs.addexpr), nothing, 0, 0, Int[]),
    Case("prop_logic/rewrite", :rewrite, impl, ORIGINAL, proof, 0, 0, Int[]),
    Case("while_superinterpreter/while_10", :interpreter, while_language, PROGRAM, 10, 1, 100, Int[]),
  ]
end

profiles(c) = isempty(c.budgets) ? () : c.input === DEMORGAN ? ("fixed-2", "solve") : ("solve",)

# Simple scheduling takes egg past 104k nodes in round six of calculational Frege.
# Share the safety guard across MT and both egg variants, not the native regressions.
node_limit(profile) = profile == "solve" ? 125_000 : 15_000
