# Instructions of the programs that instantiate the right-hand sides of rules, see `InstantiateOp`
const OP_VARIABLE = 0x01
const OP_LITERAL = 0x02
const OP_NODE = 0x03
const OP_SEGMENT = 0x04
const OP_MARK = 0x05
const OP_SEGMENT_NODE = 0x06
const OP_INVALID = 0x07

"""
    InstantiateOp

One instruction of the program that builds, in an e-graph, the term obtained
from a pattern by replacing its variables with their bindings. The program
lists the terms of the pattern in post-order, with the ids of their constants
resolved in the e-graph: running it pushes the e-class of every term on a
stack, from which the e-classes of the arguments of an operation are taken.

- `OP_VARIABLE`: the binding of pattern variable `arg`, or the literal it is bound to.
- `OP_LITERAL`: the literal whose constant has id `head`.
- `OP_NODE`: an e-node with `flags`, `signature`, `head` and the last `arg`
  e-classes of the stack as children. `alt_head` is the other way of writing
  its operation, tried when looking the e-node up.
- `OP_SEGMENT`: the e-classes bound to segment variable `arg`.
- `OP_MARK`, `OP_SEGMENT_NODE`: an e-node with segment arguments, whose number
  of children is only known when the program runs: `OP_MARK` remembers where
  its children start, and `signature` holds the id of its operation.
- `OP_INVALID`: a pattern that cannot be instantiated.
"""
struct InstantiateOp
  code::UInt8
  arg::Int
  flags::Id
  signature::Id
  head::Id
  alt_head::Id
end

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
  """
  For every rule of the theory, the programs that instantiate its right-hand
  side (`programs[2rule_idx - 1]`) and its left-hand side (`programs[2rule_idx]`).
  """
  const programs::Vector{Vector{InstantiateOp}}
  "Stack of the positions in `ids` where the children of e-nodes with segment arguments start."
  const marks::OptBuffer{UInt64}
  "Ids, in the e-graph being saturated, of the constants of each rule of the theory."
  const rule_constants::Vector{Vector{Id}}
  "Ids of the constants of the rule currently being searched or applied."
  constants::Vector{Id}
  "Programs that instantiate the right-hand and left-hand side of the rule currently being applied."
  right_program::Vector{InstantiateOp}
  left_program::Vector{InstantiateOp}
  "Number of matches after which a single call of an e-matcher returns."
  limit::Int
  "Number of e-nodes from which the e-graph being saturated stops growing."
  enodelimit::Int
end

Workspace() = Workspace(
  OptBuffer{UInt16}(64),
  OptBuffer{UInt64}(1024),
  OptBuffer{UInt64}(64),
  OptBuffer{UInt64}(16),
  OptBuffer{UInt64}(16),
  OptBuffer{UInt64}(64),
  VecExpr[],
  Vector{InstantiateOp}[],
  OptBuffer{UInt64}(16),
  Vector{Id}[],
  Id[],
  InstantiateOp[],
  InstantiateOp[],
  typemax(Int),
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