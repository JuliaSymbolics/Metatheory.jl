# Checks on the package as a whole, and guards on the performance of the e-graph
# operations that equality saturation spends its time in. They need tools that
# only support some versions of Julia, so they have an environment of their own:
#
#     julia --project=test/qa -e 'using Pkg; Pkg.instantiate()'
#     julia --project=test/qa test/qa/runtests.jl

using Test, Metatheory, Aqua, JET, AllocCheck
using Metatheory: Workspace
using Metatheory.EGraphs:
  Bindings, ClassNodes, ENodeMemory, Extractor, Hashcons, UnionFind, add!, add_operation_term!, add_quoted_constant!,
  apply_rule!, bind_theory!, find_costs!, first_with_signature, lookup_ground_terms!, probe

@testset "Aqua" begin
  Aqua.test_all(Metatheory)
end

theory = @theory a b c begin
  a + b == b + a
  a + (b + c) == (a + b) + c
  a * (b + c) == a * b + a * c
  a * 1 --> a
  a + 0 --> a
end

# An e-graph with hundreds of e-nodes
g = EGraph(:((x + 0) * (y + (z * 1)) * (w + (u + (v + (s + (t + r)))))))
saturate!(g, theory, SaturationParams(timeout = 6, timer = false))
const G = typeof(g)

@testset "No runtime dispatch in e-graph operations" begin
  # The type of an operation bound to a pattern variable, as `~f` in `(~f)(~x)`,
  # is not known. These functions are only called for such variables: neither the
  # calls to them nor what they call are checked.
  on_operation = (add_operation_term!, add_quoted_constant!)
  function_filter(@nospecialize(f)) = !(f in on_operation)
  ignored_modules = map(JET.AnyFrameMethod, on_operation)
  test_opt(f, types) = JET.test_opt(f, types; target_modules = (Metatheory,), ignored_modules, function_filter)

  test_opt(find, (G, Id))
  test_opt(union!, (G, Id, Id))
  test_opt(rebuild!, (G,))
  test_opt(add!, (G, VecExpr))
  test_opt(lookup, (G, VecExpr))
  for rule in theory
    test_opt(rule.ematcher_left!, (G, Int, Id, Workspace))
    isnothing(rule.ematcher_right!) || test_opt(rule.ematcher_right!, (G, Int, Id, Workspace))
    test_opt(apply_rule!, (Workspace, Bindings, UInt64, G, typeof(rule), Id, Int))
  end
end

@testset "No allocation in e-graph lookups" begin
  no_allocs(f, types) = isempty(check_allocs(f, types))

  @test no_allocs(find, (UnionFind, Id))
  @test no_allocs(find, (G, Id))
  @test no_allocs(v_hash!, (VecExpr,))
  @test no_allocs(probe, (Hashcons, ENodeMemory, VecExpr, Id))
  @test no_allocs(first_with_signature, (ClassNodes, Id))
end

@testset "E-matching does not allocate" begin
  # The e-matcher of a rule is only known when the test runs: the allocations
  # are measured in a function compiled for it.
  function search(ematcher!::F, g, rule_idx, ids, ws) where {F}
    n_matches = 0
    allocated = @allocated for id in ids
      n_matches += ematcher!(g, rule_idx, id, ws)
    end
    (n_matches, allocated)
  end

  ws = Workspace()
  bind_theory!(ws, g, theory)
  ids = Id[key.val for key in keys(g.classes)]
  for (rule_idx, rule) in enumerate(theory)
    ws.constants = ws.rule_constants[rule_idx]
    @test lookup_ground_terms!(ws, g, rule.left)
    # The first search makes room for the matches
    (n_matches, _) = search(rule.ematcher_left!, g, rule_idx, ids, ws)
    @test n_matches > 0
    empty!(ws.matches)
    @test search(rule.ematcher_left!, g, rule_idx, ids, ws) == (n_matches, 0)
    empty!(ws.matches)
  end
end

@testset "Extraction does not allocate for every e-node" begin
  extractor = Extractor(g, astsize)
  @test (@allocations find_costs!(extractor)) < 20
end
