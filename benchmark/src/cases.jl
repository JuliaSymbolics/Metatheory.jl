include("../../examples/basic_maths_theory.jl")
include("../../examples/propositional_logic_theory.jl")
include("../../examples/calculational_logic_theory.jl")
include("../../examples/while_superinterpreter_theory.jl")

"""
    Case(id, theory, input; expected, rounds, backoff, normalize = identity)

A problem for every engine. `expected = true` asks for a proof that `input` equals `true`. Any other `expected`
is compared with the smallest term found, after `normalize`.

`rounds` holds the round limit of each pass. A proof that fails starts another pass from its smallest term.

`backoff` says when to ban a rule and for how long. The default is that of egg, but a proof gets the higher
`match_limit` of `examples/prove.jl`.
"""
struct Case
  id::String
  theory::Theory
  input::Any
  expected::Any
  rounds::Vector{Int}
  backoff::@NamedTuple{match_limit::Int, ban_length::Int}
  normalize::Function

  function Case(
    id,
    theory,
    input;
    expected,
    rounds,
    backoff = (match_limit = expected === true ? 6_000 : 1_000, ban_length = 5),
    normalize = identity,
  )
    !isempty(rounds) && all(n -> n isa Int && n > 0, rounds) || throw(ArgumentError("$id needs positive round limits"))
    new(id, theory, input, expected, rounds, backoff, normalize)
  end
end

isproof(case::Case) = case.expected === true
const NODE_LIMIT = 20_000

const IMPLICATION = :(((p ⟹ q) && (r ⟹ s) && (p || r)) ⟹ (q || s))
# `rewrite(IMPLICATION, impl)`, written out so that both revisions prove the same formula.
const REWRITTEN = :(!((!p || q) && ((!r || s) && (p || r))) || (q || s))
const DEMORGAN = :(!(p || q) == (!p && !q))
const FREGE = :((p ⟹ (q ⟹ r)) ⟹ ((p ⟹ q) ⟹ (p ⟹ r)))

const CASES = [
  # Any order and grouping of this sum is correct.
  Case(
    "basic_maths/simpl1",
    maths_theory,
    :(a + (b + ((0 * c) + d)));
    expected = :(a + b + d),
    rounds = [8],
    normalize = postprocess_maths,
  ),
  Case("basic_maths/simpl2", maths_theory, :(((0 + (1 * foo) * 0) + (a * 0)) + a); expected = :a, rounds = [8]),
  Case("prop_logic/prove1", propositional_logic_theory, REWRITTEN; expected = true, rounds = [6, 6]),
  Case("prop_logic/demorgan", propositional_logic_theory, DEMORGAN; expected = true, rounds = [10]),
  Case("prop_logic/freges_theorem", propositional_logic_theory, FREGE; expected = true, rounds = [10]),
  Case("calc_logic/demorgan", calculational_logic_theory, DEMORGAN; expected = true, rounds = [10]),
  Case("calc_logic/freges_theorem", calculational_logic_theory, FREGE; expected = true, rounds = [10, 10]),
]
