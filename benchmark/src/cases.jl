# Local comparisons and CI take their theories, answers and limits from this
# registry. The native suite also uses the cases that need Julia-specific data.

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

"""
    flatten_input(x, out = Any[])

Append a Julia seed to `out` in postorder and return the flat list. This keeps
deep inputs shallow in JSON. Each expression records its head and argument
count after its children, including the callee of a call. Leaves carry distinct
tags for `Symbol`, `Bool` and `Int`; other atoms are unsupported.
"""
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

"""
    restore_input(nodes)

Rebuild one Julia input from `flatten_input` records. Each expression consumes
its children in their original order. Unknown tags, impossible arities and
streams that do not yield exactly one root are errors.
"""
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

"""
    freeze_inputs()

Capture the rewritten proof input and a reproducible deep expression as flat
seeds. CI saves them once so neither revision gets to choose different inputs
by rewriting the formula or generating the tree again.
"""
freeze_inputs() = (prove1 = flatten_input(rewrite(ORIGINAL, impl)),
                   addexpr = flatten_input(nested_expr(Xoshiro(0), 2000)))

Base.@kwdef struct Case
  id::String
  kind::Symbol
  theory::Theory = RewriteRule[]
  input::Any = nothing
  expected::Any = nothing
  normalize::Function = identity
  passes::Int = 0
  timeout::Int = 0
  profiles::Tuple{Vararg{String}} = ()
  budgets::Vector{Int} = Int[]
end
@doc """
    Case(; id, kind, theory = RewriteRule[], input = nothing, expected = nothing,
         normalize = identity, passes = 0, timeout = 0, profiles = (), budgets = Int[])

Describe one benchmark and how to recognize its answer. `kind` selects the
native operation. Native proofs use `passes` attempts; `timeout` limits MT
iterations per saturation, not seconds. Empty `profiles` means native only.

For cross-engine cases use `problem` to supply a positive round cap per pass.
By default the answer must match `expected` without normalization.
""" Case

"""
    problem(id, theory, input; expected, budgets, normalize = identity,
            passes = 0, timeout = 0, control = false)

Make a portable `Case`. Only `expected === true` asks for a proof. Otherwise
compare the extracted term to `expected`, applying `normalize` to the answer
only when the case opts in.

`budgets` must be a nonempty vector of positive `Int` round limits, one per
pass. The `"solve"` profile can stop on proof. Set `control = true` to also
require a `"fixed-2"` run that proves the goal in two rounds but not one.
`passes` and `timeout` configure the separate native regression.
"""
function problem(id, theory, input; expected, budgets, normalize = identity,
                 passes = 0, timeout = 0, control = false)
  !isempty(budgets) && all(n -> n isa Int && n > 0, budgets) ||
    throw(ArgumentError("$id requires positive round budgets"))
  profiles = control ? ("fixed-2", "solve") : ("solve",)
  kind = expected === true ? :proof : :math
  Case(; id, kind, theory, input, expected, normalize, passes, timeout, profiles, budgets)
end

"""
    portable_cases(proof)

List the cases shared by MT, egg and egglog, using `proof` as the input for
`prop_logic/prove1`. Register new comparisons here. Only `basic_maths/simpl1`
opts into normalization so that equivalent orderings and groupings of its sum
are acceptable.
"""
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

"""
    cases(inputs)

Build the native registry from frozen `inputs`. It includes every portable
case plus graph construction, deep insertion, plain rewriting and the Julia
interpreter. The rewritten proof seed doubles as the expected rewrite result.
"""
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

"""
    same_term(x, y)

Compare expression heads and ordered children recursively, including leaf types.
Julia's `isequal(true, 1)` is true even inside an `Expr`, but the engines must
distinguish `true`, `1` and `Symbol("true")`.
"""
same_term(x, y) = typeof(x) === typeof(y) && isequal(x, y)
same_term(x::Expr, y::Expr) = x.head === y.head && length(x.args) == length(y.args) &&
  all(i -> same_term(x.args[i], y.args[i]), eachindex(x.args))

accepts(c, answer) = same_term(c.normalize(answer), c.expected)

"""
    backoff_settings(proof)

Start each rule at 6,000 matches for proofs or 1,000 for simplification.
Exceeding the limit defers the rule for an initial five rounds. Repeated
deferrals double the match limit and ban length.
"""
backoff_settings(proof) = (; match_limit = proof ? 6_000 : 1_000, ban_length = 5)

"""
    node_limit(profile)

Cap MT and egg at 20,000 nodes per portable solve pass and 15,000 per control
pass. Even with backoff, egg needs more than 15,000 memo entries before the
Frege restart. Egglog has no corresponding node limit.
"""
node_limit(profile) = profile == "solve" ? 20_000 : 15_000
