using Metatheory
using Metatheory: Workspace, pattern_flags
using Metatheory.EGraphs: bind_theory!, canonical_class, lookup_ground_terms!, lookup_pat
using Test

# An e-matcher does not try every e-node of an e-class for a term whose children
# it knows: it takes them from the parents of a known child, from the hashcons,
# or from the e-nodes that match a sibling term. Here its matches are compared
# with the ones found by trying every e-node: same matches, same order.

"""
The matches of pattern `p` in e-class `id`, found by trying every e-node of
every e-class: the bindings of the variables, in the order of the e-matcher.
"""
function reference_matches(g::EGraph, p::Pat, id::Id, ws::Workspace, n_vars::Int)
  found = Vector{Id}[]
  match_all!(found, g, ws, Tuple{Pat,Id}[(p, id)], zeros(Id, n_vars))
  found
end

# `todo` are the patterns left to match, each with its e-class, the first one first
function match_all!(found, g, ws, todo, bindings)
  isempty(todo) && return push!(found, copy(bindings))
  (p, id) = todo[1]
  rest = todo[2:end]
  if p.type === PAT_VARIABLE
    if iszero(bindings[p.idx])
      bindings[p.idx] = id
      match_all!(found, g, ws, rest, bindings)
      bindings[p.idx] = 0
    elseif bindings[p.idx] == id
      match_all!(found, g, ws, rest, bindings)
    end
  elseif p.isground
    lookup_pat(g, p, ws) == id && match_all!(found, g, ws, rest, bindings)
  else
    constants = ws.constants
    signature = v_make_signature(constants[p.name_slot], length(p.children))
    for n in canonical_class(g, id).nodes
      (v_signature(n) == signature && v_flags(n) == pattern_flags(p)) || continue
      v_head(n) in (constants[p.head_slot], constants[p.name_slot]) || continue
      match_all!(found, g, ws, [collect(zip(p.children, v_children(n))); rest], bindings)
    end
  end
  found
end

"The matches of the left-hand side of `rule` in e-class `id`, found by its e-matcher."
function ematcher_matches(g::EGraph, rule, id::Id, ws::Workspace)
  matches = ws.matches
  empty!(matches)
  ws.limit = typemax(Int)
  n_matches = rule.ematcher_left!(g, 1, id, ws)
  n_vars = length(rule.patvars)
  record = 3 + n_vars
  length(matches) == n_matches * record || error("$n_matches matches in $(length(matches)) words")
  [Id[matches[k * record + 3 + i] for i in 1:n_vars] for k in 0:(n_matches - 1)]
end

"""
The number of matches of the left-hand side of `rule` in `g`, and the e-classes
where its e-matcher and the reference do not find the same matches.
"""
function compare_with_reference(g::EGraph, rule)
  g.clean || rebuild!(g)
  ws = Workspace()
  bind_theory!(ws, g, [rule])
  ws.constants = ws.rule_constants[1]
  has_ground_terms = lookup_ground_terms!(ws, g, rule.left)
  n_matches = 0
  different = Id[]
  for (key, _) in g.classes
    expected = reference_matches(g, rule.left, key.val, ws, length(rule.patvars))
    # Without one of its ground terms in the e-graph, a pattern is not searched
    found = has_ground_terms ? ematcher_matches(g, rule, key.val, ws) : Vector{Id}[]
    found == expected || push!(different, key.val)
    n_matches += length(expected)
  end
  (n_matches, different)
end

"Check every rule against the reference in `g`. Returns the number of matches."
function test_with_reference(g::EGraph, rules)
  total = 0
  for rule in rules
    (n_matches, different) = compare_with_reference(g, rule)
    isempty(different) || @error "the e-matcher and the reference differ" rule different
    @test isempty(different)
    total += n_matches
  end
  total
end

# Each has a term whose children are known, entirely or in part, when it is matched
nonlinear = [
  @rule(~a + ~b * ~a --> ~a),
  @rule(~a * (~a + ~b) --> ~a),
  @rule(~a + (~a * ~a) --> ~a),
  @rule(~a * ~b + ~a * ~c --> ~a),
  @rule((~a + ~b) * (~b + ~a) --> ~a),
  @rule((~a * ~b) + (~a * ~b) --> ~a),
  @rule(~a + (~b + ~a) * ~b --> ~a),
  @rule(~a * (~b * (~a * ~b)) --> ~a),
  @rule(~a * (0 + ~a) --> ~a),
  @rule(~a + ((~a * 1) * ~b) --> ~a),
  @rule((~a + ~b) * ((~a + ~b) + ~c) --> ~a),
  @rule(~b * (~c + ~a) + ~a --> ~a),
  @rule(~a + ~b --> ~a),
]

@testset "Same matches as trying every e-node" begin
  theory = @theory a b c begin
    a + b == b + a
    a * b == b * a
    a + (b + c) == (a + b) + c
    a * (b + c) == a * b + a * c
    a + 0 --> a
    a * 1 --> a
  end
  # After a few iterations, some e-classes have many e-nodes and many parents
  g = EGraph(:((x + y * x) * (x * (x + y)) + ((x + 0) * 1) * ((y + x) * (x + y)) + x * (y * (x * y))))
  saturate!(g, theory, SaturationParams(timeout = 4, timer = false))
  @test maximum(length(eclass.nodes) for (_, eclass) in g.classes) > 20

  @test test_with_reference(g, nonlinear) > 100
end

@testset "Operations as objects and as names" begin
  # The e-classes can hold the same term twice: `a + b` with the function `+`,
  # and with its name
  plus(x, y) = Expr(:call, +, x, y)
  times(x, y) = Expr(:call, *, x, y)

  g = EGraph(:(a * (a + b)))
  for ex in (times(:a, plus(:a, :b)), :((a + b) * ((a + b) + c)), times(plus(:a, :b), plus(plus(:a, :b), :c)), :(c + a))
    addexpr!(g, ex)
  end
  rebuild!(g)
  # The two forms of `a + b` are in different e-classes
  @test test_with_reference(g, nonlinear) > 0

  # And now in the same one
  union!(g, addexpr!(g, :(a + b)), addexpr!(g, plus(:a, :b)))
  rebuild!(g)
  @test test_with_reference(g, nonlinear) > 0
end
