"""
    Workspace()

Scratch memory used while searching and applying rules in an e-graph.

A workspace belongs to one run of equality saturation. Rules and patterns hold
no scratch memory of their own, so the same theory can be used to saturate
different e-graphs from different tasks at the same time.
"""
mutable struct Workspace
  """
  Backtracking stack of the e-matching virtual machine: the instructions to go
  back to. An e-matcher uses one entry for each of its instructions.
  """
  const stack::OptBuffer{UInt16}
  """
  Matches found by the search phase and consumed by the apply phase. A match is
  the record `[root e-class, signed rule index, literal bit vector, one binding per pattern variable]`.
  """
  const matches::OptBuffer{UInt64}
  """
  Bindings of segment variables, stored as `[length, e-class ids...]`. A match
  refers to the binding of a segment variable by its offset in this buffer.
  """
  const segments::OptBuffer{UInt64}
  "E-class ids of the children of the e-nodes being instantiated."
  const ids::OptBuffer{UInt64}
  """
  E-class ids of the ground terms of the pattern being searched: the terms
  without variables are looked up once before searching a pattern, and not in
  every e-class where the pattern is searched.
  """
  const ground_ids::OptBuffer{UInt64}
  """
  Ids of the e-nodes that the bind instructions of an e-matcher try instead of
  scanning an e-class, one list on top of the other.
  """
  const candidates::OptBuffer{UInt64}
  "Scratch e-nodes, one for each arity: `nodes[arity + 1]`."
  const nodes::Vector{VecExpr}
  "Ids, in the e-graph being saturated, of the constants of each rule of the theory."
  const rule_constants::Vector{Vector{Id}}
  "Ids of the constants of the rule currently being searched or applied."
  constants::Vector{Id}
  "Number of matches after which a single call of an e-matcher returns."
  limit::Int
end

Workspace() = Workspace(
  OptBuffer{UInt16}(64),
  OptBuffer{UInt64}(1024),
  OptBuffer{UInt64}(64),
  OptBuffer{UInt64}(16),
  OptBuffer{UInt64}(16),
  OptBuffer{UInt64}(64),
  VecExpr[],
  Vector{Id}[],
  Id[],
  typemax(Int),
)

"""
    scratch_node!(ws::Workspace, arity::Int)::VecExpr

An e-node with `arity` children that can be filled in and looked up or added to
an e-graph. Adding it to an e-graph copies it, so the same node is handed out
again by the next call with the same arity.
"""
function scratch_node!(ws::Workspace, arity::Int)::VecExpr
  nodes = ws.nodes
  while length(nodes) <= arity
    push!(nodes, v_new(length(nodes)))
  end
  @inbounds nodes[arity + 1]
end


"""
    scratch_node!(ws::Workspace, flags::Id, signature::Id, head::Id, arity::Int)::VecExpr

A scratch e-node with the given flags, signature and head, and room for
`arity` children that the caller fills in.
"""
@inline function scratch_node!(ws::Workspace, flags::Id, signature::Id, head::Id, arity::Int)::VecExpr
  n = scratch_node!(ws, arity)
  data = n.data
  @inbounds begin
    data[1] = Id(0) # no hash yet
    data[2] = flags
    data[3] = signature
    data[4] = head
  end
  n
end