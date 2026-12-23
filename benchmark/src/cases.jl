const EXAMPLES = ("basic_maths_theory", "propositional_logic_theory", "calculational_logic_theory",
                  "while_superinterpreter_theory")
example(name) = joinpath(@__DIR__, "..", "..", "examples", name * ".jl")
foreach(name -> include(example(name)), EXAMPLES)

const ORIGINAL = :(((p ⟹ q) && (r ⟹ s) && (p || r)) ⟹ (q || s))
# `rewrite(ORIGINAL, impl)`, written out so that both revisions prove the same formula.
const REWRITTEN = :(!((!p || q) && ((!r || s) && (p || r))) || (q || s))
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
    Case(; id, kind, theory = RewriteRule[], input = nothing, expected = nothing,
         normalize = identity, passes = 0, timeout = 0, budgets = Int[])

Describe one benchmark and its answer. `kind` selects what the native suite runs: up to `passes` saturations
of at most `timeout` iterations each. `normalize` applies to an answer before it is compared with `expected`.

`budgets` holds the round limit of each pass in a comparison with the other engines. A case without budgets
runs only in the native suite. Use [`problem`](@ref) to make a case for every engine.
"""
Base.@kwdef struct Case
  id::String
  kind::Symbol
  theory::Theory = RewriteRule[]
  input::Any = nothing
  expected::Any = nothing
  normalize::Function = identity
  passes::Int = 0
  timeout::Int = 0
  budgets::Vector{Int} = Int[]
end

"""
    problem(id, theory, input; expected, budgets, normalize = identity, passes = 0, timeout = 0)

Make a [`Case`](@ref) that every engine can run. `expected = true` asks for a proof that `input` equals `true`.
Any other `expected` is compared with the smallest term found. `budgets` holds the round limit of each pass: at
least one positive `Int`. `passes` and `timeout` are only for the native suite.
"""
function problem(id, theory, input; expected, budgets, normalize = identity, passes = 0, timeout = 0)
  !isempty(budgets) && all(n -> n isa Int && n > 0, budgets) ||
    throw(ArgumentError("$id requires positive round budgets"))
  kind = expected === true ? :proof : :math
  Case(; id, kind, theory, input, expected, normalize, passes, timeout, budgets)
end

function portable_cases()
  prop, calc = propositional_logic_theory, calculational_logic_theory
  [
    # Any order and grouping of this sum is correct.
    problem("basic_maths/simpl1", maths_theory, :(a + (b + ((0 * c) + d)));
            expected = :(a + b + d), normalize = postprocess_maths, budgets = [3], passes = 1, timeout = 8),
    problem("basic_maths/simpl2", maths_theory, :(((0 + (1 * foo) * 0) + (a * 0)) + a);
            expected = :a, budgets = [3], passes = 1, timeout = 8),
    problem("prop_logic/prove1", prop, REWRITTEN;
            expected = true, budgets = [5, 5], passes = 2, timeout = 6),
    problem("prop_logic/demorgan", prop, DEMORGAN;
            expected = true, budgets = [2], passes = 1, timeout = 10),
    problem("prop_logic/freges_theorem", prop, FREGE;
            expected = true, budgets = [5], passes = 1, timeout = 10),
    problem("calc_logic/demorgan", calc, DEMORGAN;
            expected = true, budgets = [2], passes = 1, timeout = 10),
    problem("calc_logic/freges_theorem", calc, FREGE;
            expected = true, budgets = [6, 6], passes = 2, timeout = 10),
  ]
end

function cases()
  [
    portable_cases()...,
    Case(id = "egraph/constructor", kind = :constructor),
    Case(id = "egraph/addexpr", kind = :addexpr, input = nested_expr(Xoshiro(0), 2000)),
    Case(id = "prop_logic/rewrite", kind = :rewrite, theory = impl, input = ORIGINAL, expected = REWRITTEN),
    Case(id = "while_superinterpreter/while_10", kind = :interpreter, theory = while_language,
         input = PROGRAM, expected = 10, passes = 1, timeout = 100),
  ]
end

# `isequal(true, 1)` is true, even inside an `Expr`, so compare the types of the leaves too.
same_term(x, y) = typeof(x) === typeof(y) && isequal(x, y)
same_term(x::Expr, y::Expr) = x.head === y.head && length(x.args) == length(y.args) &&
  all(i -> same_term(x.args[i], y.args[i]), eachindex(x.args))

accepts(c, answer) = same_term(c.normalize(answer), c.expected)

backoff_settings(proof) = (; match_limit = proof ? 6_000 : 1_000, ban_length = 5)

# Even with backoff, egg passes 15,000 nodes before the Frege restart.
const NODE_LIMIT = 20_000
