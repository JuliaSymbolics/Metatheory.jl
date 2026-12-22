const EXAMPLES = ("basic_maths", "propositional_logic", "calculational_logic", "while_superinterpreter")
example(name) = joinpath(@__DIR__, "..", "..", "examples", name * "_theory.jl")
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

Base.@kwdef struct Case
  id::String
  kind::Symbol
  theory::Theory = RewriteRule[]
  input::Any = nothing
  expected::Any = nothing
  normalize::Function = identity
  passes::Int = 0       # Native regression only
  timeout::Int = 0
  profiles::Tuple{Vararg{String}} = ()
  budgets::Vector{Int} = Int[]  # Portable rounds per pass
end

function problem(id, theory, input; expected, budgets, normalize = identity,
                 passes = 0, timeout = 0, control = false)
  !isempty(budgets) && all(n -> n isa Int && n > 0, budgets) ||
    throw(ArgumentError("$id requires positive round budgets"))
  profiles = control ? ("fixed-2", "solve") : ("solve",)
  kind = expected === true ? :proof : :math
  Case(; id, kind, theory, input, expected, normalize, passes, timeout, profiles, budgets)
end

function portable_cases(proof)
  prop, calc = propositional_logic_theory, calculational_logic_theory
  [
    problem("basic_maths/simpl1", maths_theory, :(a + (b + ((0 * c) + d)));
            expected = :(a + b + d), normalize = postprocess_maths, budgets = [3], passes = 1, timeout = 8),
    problem("basic_maths/simpl2", maths_theory, :(((0 + (1 * foo) * 0) + (a * 0)) + a);
            expected = :a, budgets = [3], passes = 1, timeout = 8),
    problem("prop_logic/prove1", prop, proof;
            expected = true, budgets = [5, 5], passes = 2, timeout = 6),
    problem("prop_logic/demorgan", prop, DEMORGAN;
            expected = true, budgets = [2], control = true, passes = 1, timeout = 10),
    problem("prop_logic/freges_theorem", prop, FREGE;
            expected = true, budgets = [5], passes = 1, timeout = 10),
    problem("calc_logic/demorgan", calc, DEMORGAN;
            expected = true, budgets = [2], control = true, passes = 1, timeout = 10),
    problem("calc_logic/freges_theorem", calc, FREGE;
            expected = true, budgets = [6, 6], passes = 2, timeout = 10),
  ]
end

function cases(inputs)
  proof = restore_input(inputs.prove1)
  [
    portable_cases(proof)...,
    Case(id = "egraph/constructor", kind = :constructor),
    Case(id = "egraph/addexpr", kind = :addexpr, input = restore_input(inputs.addexpr)),
    Case(id = "prop_logic/rewrite", kind = :rewrite, theory = impl, input = ORIGINAL, expected = proof),
    Case(id = "while_superinterpreter/while_10", kind = :interpreter, theory = while_language,
         input = PROGRAM, expected = 10, passes = 1, timeout = 100),
  ]
end

# Julia's isequal(true, 1) is true, including inside an Expr. E-graphs distinguish them.
same_term(x, y) = typeof(x) === typeof(y) && isequal(x, y)
same_term(x::Expr, y::Expr) = x.head === y.head && length(x.args) == length(y.args) &&
  all(i -> same_term(x.args[i], y.args[i]), eachindex(x.args))

accepts(c, answer) = same_term(c.normalize(answer), c.expected)

backoff_settings(proof) = (; match_limit = proof ? 6_000 : 1_000, ban_length = 5)

# Backoff still takes egg just past 15k memo entries before the Frege restart.
node_limit(profile) = profile == "solve" ? 20_000 : 15_000
