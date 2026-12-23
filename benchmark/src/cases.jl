# Local comparisons and CI take their theories, answers and limits from this
# registry. The native suite also uses the cases that need Julia-specific data.

const EXAMPLES = ("prove", "basic_maths_theory", "propositional_logic_theory", "calculational_logic_theory",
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
    portable_cases()

List the cases shared by MT, egg and egglog. Register new comparisons here.
Only `basic_maths/simpl1` opts into normalization so that equivalent orderings
and groupings of its sum are acceptable.
"""
function portable_cases()
  prop, calc = propositional_logic_theory, calculational_logic_theory
  [
    problem("basic_maths/simpl1", maths_theory, :(a + (b + ((0 * c) + d)));
            expected = :(a + b + d), normalize = postprocess_maths, budgets = [3], passes = 1, timeout = 8),
    problem("basic_maths/simpl2", maths_theory, :(((0 + (1 * foo) * 0) + (a * 0)) + a);
            expected = :a, budgets = [3], passes = 1, timeout = 8),
    problem("prop_logic/prove1", prop, REWRITTEN;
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
    cases()

Build the native registry. It includes every portable case plus graph
construction, insertion of a deep expression generated from a fixed seed, plain
rewriting and the Julia interpreter.
"""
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
