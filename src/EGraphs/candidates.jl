# The e-nodes that an e-matcher tries for a term of a pattern when it knows more
# about the term than its operation: see `bind_expr` in `src/ematch_compiler.jl`.
#
# The candidates are tried by increasing id, which is the order of the e-nodes
# with the same signature in an e-class, and every e-node of the e-class that
# can match is a candidate: the matches are the ones found by trying every
# e-node of the e-class, in the same order. The e-graph must be rebuilt, and
# nothing here writes to it.

"""
    prefer_candidates(n_sources::Int, n_nodes::Int)::Bool

Is it worth listing the candidates that are found from `n_sources` e-nodes,
instead of trying the `n_nodes` e-nodes of an e-class? Listing reads every
source and sorts the candidates, which costs more than trying an e-node.

The two numbers are upper bounds, and the factor was not tuned.
"""
@inline prefer_candidates(n_sources::Int, n_nodes::Int)::Bool = 2 * n_sources + 8 < n_nodes

"Sort the elements of `buffer` after position `base`, and drop the repeated ones."
function sort_unique_tail!(buffer::OptBuffer{Id}, base::Int)
  len = length(buffer)
  len - base <= 1 && return buffer
  mem = buffer.mem
  # In place: the default algorithm allocates scratch memory
  sort!(view(mem, (base + 1):len); alg = QuickSort)
  last_kept = base + 1
  @inbounds for i in (base + 2):len
    if mem[i] != mem[last_kept]
      last_kept += 1
      mem[last_kept] = mem[i]
    end
  end
  truncate!(buffer, last_kept)
end

"""
    bound_child_candidates!(cand, g, parents, signature, position, child_id, class_id)

Push on `cand` the ids of the e-nodes of e-class `class_id` that have the given
signature and the e-class `child_id` as child number `position`. They are found
among `parents`, the parents of `child_id`.
"""
function bound_child_candidates!(
  cand::OptBuffer{Id},
  g::EGraph,
  parents::Vector{Id},
  signature::Id,
  position::Int,
  child_id::Id,
  class_id::Id,
)
  nodes = g.nodes
  base = length(cand)
  for id in parents
    n = nodes[id]
    v_signature(n) === signature || continue
    isduplicate(nodes, id) && continue
    @inbounds(n[VECEXPR_META_LENGTH + position]) === child_id || continue
    find_root(g.uf, id) === class_id || continue
    push!(cand, id)
  end
  sort_unique_tail!(cand, base)
end

"The id of the e-node of e-class `class_id` that is equal to `n`, whose children are canonical, or `0`."
@inline function enode_in_class(g::EGraph, n::VecExpr, class_id::Id)::Id
  v_unset_hash!(n)
  (id, _) = probe(g.memo, g.nodes, n, v_hash!(n))
  (iszero(id) || find_root(g.uf, id) !== class_id) ? Id(0) : id
end

"""
The id that stands for the e-class of a term that the e-graph has in two
e-classes: once with its operation as an object, once with the name of the
operation (see [`resolve_term`](@ref)).
"""
const AMBIGUOUS_CLASS = typemax(Id)

"""
A scratch e-node with the given children, whose head is `name_id`, or `nothing`
when one of the children is `AMBIGUOUS_CLASS`. The children must not be `0`.
"""
@inline function bound_node(ws::Workspace, flags::Id, signature::Id, name_id::Id, children::Vararg{Id,N}) where {N}
  for child_id in children
    child_id === AMBIGUOUS_CLASS && return nothing
  end
  n = scratch_node!(ws, flags, signature, name_id, N)
  for i in 1:N
    @inbounds n[VECEXPR_META_LENGTH + i] = children[i]
  end
  n
end

"""
    resolve_term(g, ws, flags, signature, head_id, name_id, children...)::Id

The id of the e-class of the term with the given operation and children, which
are ids of e-classes of `g`. It is `0` when `g` does not have the term, or when
one of the children is `0`. It is `AMBIGUOUS_CLASS` when `g` has the term in two
e-classes, one with the operation as an object (`head_id`) and one with its
name (`name_id`), or when one of the children is ambiguous.
"""
function resolve_term(
  g::EGraph,
  ws::Workspace,
  flags::Id,
  signature::Id,
  head_id::Id,
  name_id::Id,
  children::Vararg{Id,N},
)::Id where {N}
  for child_id in children
    iszero(child_id) && return Id(0)
  end
  n = bound_node(ws, flags, signature, name_id, children...)
  n === nothing && return AMBIGUOUS_CLASS
  (id, _) = probe(g.memo, g.nodes, n, v_hash!(n))
  class_name = iszero(id) ? id : find_root(g.uf, id)
  head_id === name_id && return class_name
  v_set_head!(n, head_id)
  v_unset_hash!(n)
  (id, _) = probe(g.memo, g.nodes, n, v_hash!(n))
  class_head = iszero(id) ? id : find_root(g.uf, id)
  iszero(class_name) && return class_head
  (iszero(class_head) || class_head === class_name) && return class_name
  AMBIGUOUS_CLASS
end

"""
    lookup_candidates!(cand, g, ws, flags, signature, head_id, name_id, class_id, children...)::Bool

Push on `cand` the ids of the e-nodes of e-class `class_id` that have the given
operation and children: there are two when the e-class has the term both with
the operation as an object (`head_id`) and with its name (`name_id`). Returns
`false`, without candidates, when one of the children is `AMBIGUOUS_CLASS`: the
e-nodes of the e-class have to be tried one by one then.
"""
function lookup_candidates!(
  cand::OptBuffer{Id},
  g::EGraph,
  ws::Workspace,
  flags::Id,
  signature::Id,
  head_id::Id,
  name_id::Id,
  class_id::Id,
  children::Vararg{Id,N},
)::Bool where {N}
  for child_id in children
    iszero(child_id) && return true
  end
  n = bound_node(ws, flags, signature, name_id, children...)
  n === nothing && return false
  id_name = enode_in_class(g, n, class_id)
  id_head = Id(0)
  if head_id !== name_id
    v_set_head!(n, head_id)
    id_head = enode_in_class(g, n, class_id)
  end
  if !iszero(id_name) && !iszero(id_head)
    push!(cand, min(id_name, id_head))
    push!(cand, max(id_name, id_head))
  elseif !iszero(id_name)
    push!(cand, id_name)
  elseif !iszero(id_head)
    push!(cand, id_head)
  end
  true
end

"""
    sibling_candidates!(cand, g, ws, flags, signature, head_id, name_id, class_id, sibling_nodes, sibling_signature, positions)

Push on `cand` the ids of the e-nodes of e-class `class_id` that have the given
operation and, as children, the children number `positions` of an e-node of
`sibling_nodes` that has the signature `sibling_signature`.
"""
function sibling_candidates!(
  cand::OptBuffer{Id},
  g::EGraph,
  ws::Workspace,
  flags::Id,
  signature::Id,
  head_id::Id,
  name_id::Id,
  class_id::Id,
  sibling_nodes::ClassNodes,
  sibling_signature::Id,
  positions::NTuple{N,Int},
) where {N}
  base = length(cand)
  i = first_with_signature(sibling_nodes, sibling_signature)
  while i <= length(sibling_nodes)
    sibling = @inbounds sibling_nodes[i]
    v_signature(sibling) === sibling_signature || break
    n = scratch_node!(ws, flags, signature, name_id, N)
    for k in 1:N
      @inbounds n[VECEXPR_META_LENGTH + k] = sibling[VECEXPR_META_LENGTH + positions[k]]
    end
    id = enode_in_class(g, n, class_id)
    iszero(id) || push!(cand, id)
    if head_id !== name_id
      v_set_head!(n, head_id)
      id = enode_in_class(g, n, class_id)
      iszero(id) || push!(cand, id)
    end
    i += 1
  end
  sort_unique_tail!(cand, base)
end
