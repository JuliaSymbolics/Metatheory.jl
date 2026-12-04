"""
    Extractor(g::EGraph, cost_function, cost_type = Float64)

Finds the e-node of smallest cost of every e-class of `g`. Calling the
extractor on the id of an e-class gives the term of smallest cost represented
by the e-class.

`cost_function(n::VecExpr, op, costs)` is the cost of e-node `n`, where `op`
is the operation (or the value) of the e-node and `costs` are the costs of its
children. `costs` is only valid during the call: the vector is reused.

The costs of the e-nodes of an e-class are compared as the cost function
returns them. Only the smallest is converted to `cost_type`, to be stored.
"""
struct Extractor{G<:EGraph,CostFun,Cost}
  g::G
  cost_function::CostFun
  "Cost of the best e-node of each e-class, by e-class id"
  costs::Vector{Cost}
  "Index, in its e-class, of the best e-node of each e-class. `0` when not known."
  best::Vector{Int}
end

function Extractor(g::EGraph, cost_function, ::Type{Cost} = Float64) where {Cost}
  n = length(g.uf)
  extractor = Extractor{typeof(g),typeof(cost_function),Cost}(g, cost_function, Vector{Cost}(undef, n), zeros(Int, n))
  find_costs!(extractor)
  extractor
end

"""
    enode_cost(cost_function, n::VecExpr, op, costs)

Call the cost function on e-node `n`. The operation of an e-node can be any
Julia object, and calling a function with an argument whose type is not known
is a dynamic dispatch, which allocates the e-node and the cost. The types of
operation that are found most often are checked here, so that those calls are
direct.
"""
@inline function enode_cost(cost_function::F, n::VecExpr, @nospecialize(op), costs) where {F}
  if op isa Symbol
    cost_function(n, op, costs)
  elseif op isa Int
    cost_function(n, op, costs)
  else
    cost_function(n, op, costs)
  end
end

# TODO check if infinite cost?
(extractor::Extractor)(root = extractor.g.root) = extract_term(extractor, find_best_node(extractor, root))

function extract_term(extractor::Extractor, n::VecExpr)
  g = extractor.g
  h = get_constant(g, v_head(n))
  v_isexpr(n) || return h
  children = Any[extract_term(extractor, find_best_node(extractor, c)) for c in v_children(n)]
  make_extracted_term(g, n, h, children)
end

# TODO metadata?
make_extracted_term(::EGraph{T}, ::VecExpr, h, children) where {T} = maketerm(T, h, children, nothing)

function make_extracted_term(::EGraph{Expr}, n::VecExpr, h, children)
  if v_iscall(n)
    maketerm(Expr, :call, [h; children], nothing)
  else
    maketerm(Expr, h, children, nothing)
  end
end

function find_best_node(extractor::Extractor, eclass_id::Id)
  eclass = extractor.g[eclass_id]
  eclass.nodes[extractor.best[eclass.id]]
end

"""
    enode_precedes(a::VecExpr, b::VecExpr)::Bool

A total order on the e-nodes of an e-graph, used to choose between e-nodes of
the same cost: literals come before terms, and terms with fewer arguments
before terms with more. It does not depend on hash values, so extraction gives
the same result on every version of Julia.
"""
function enode_precedes(a::VecExpr, b::VecExpr)::Bool
  v_isexpr(a) == v_isexpr(b) || return !v_isexpr(a)
  v_arity(a) == v_arity(b) || return v_arity(a) < v_arity(b)
  v_signature(a) == v_signature(b) || return v_signature(a) < v_signature(b)
  v_head(a) == v_head(b) || return v_head(a) < v_head(b)
  for (child_a, child_b) in zip(v_children(a), v_children(b))
    child_a == child_b || return child_a < child_b
  end
  false
end

function find_costs!(extractor::Extractor{G,CF,CT}) where {G,CF,CT}
  g = extractor.g
  costs = extractor.costs
  best = extractor.best
  class_ids = sorted_class_ids(g)
  child_costs = CT[]

  did_something = true
  while did_something
    did_something = false

    for eclass_id in class_ids
      nodes = g.classes[IdKey(eclass_id)].nodes
      min_cost = typemax(CT)
      min_cost_node_idx = 0

      for idx in eachindex(nodes)
        n = nodes[idx]
        has_all = true
        for child_id in v_children(n)
          if best[child_id] == 0
            has_all = false
            break
          end
        end
        has_all || continue

        empty!(child_costs)
        for child_id in v_children(n)
          push!(child_costs, costs[child_id])
        end
        cost = enode_cost(extractor.cost_function, n, get_constant(g, v_head(n)), child_costs)
        if cost < min_cost || (cost == min_cost && min_cost_node_idx != 0 && enode_precedes(n, nodes[min_cost_node_idx]))
          min_cost = cost
          min_cost_node_idx = idx
        end
      end

      min_cost_node_idx == 0 && continue
      # Comparing stored costs, not the costs that the cost function returns,
      # ends the loop when the conversion to `CT` rounds up.
      stored_cost = convert(CT, min_cost)
      if best[eclass_id] == 0 || stored_cost < costs[eclass_id]
        costs[eclass_id] = stored_cost
        best[eclass_id] = min_cost_node_idx
        did_something = true
      end
    end
  end

  for eclass_id in class_ids
    best[eclass_id] == 0 && error("failed to compute extraction costs for eclass ", eclass_id)
  end
end

"""
A basic cost function, where the computed cost is the number
of expression tree nodes.
"""
function astsize(n::VecExpr, op, costs)::Float64
  v_isexpr(n) || return 1
  cost = 1 + sum(costs)
end

"""
A basic cost function, where the computed cost is the number
of expression tree nodes times -1.
Strives to get the largest expression. This may lead to stack overflow for egraphs with loops.
"""
function astsize_inv(n::VecExpr, op, costs::AbstractVector{Float64})::Float64
  v_isexpr(n) || return -1
  cost = -1 + sum(costs)
end

"""
    extract!(g::EGraph, cost_function, root = g.root, cost_type = Float64)

The term of smallest cost among the terms represented by the e-class `root`
of `g`. See [`Extractor`](@ref) for the cost function.
"""
function extract!(g::EGraph, costfun, root = g.root, cost_type = Float64)
  Extractor(g, costfun, cost_type)(root)
end
