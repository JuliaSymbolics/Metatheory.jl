module EGraphs

include("../docstrings.jl")

using TermInterface
using TimerOutputs
using Metatheory.Patterns
using Metatheory.Rules
using Metatheory.VecExprModule

using Metatheory: alwaystrue, cleanast, UNDEF_ID_VEC, maybe_quote_operation, same_constant, pattern_flags
using Metatheory: variable_operation_message
using Metatheory: OptBuffer, truncate!, Workspace, scratch_node!, foreach_ground_term
using Metatheory: InstantiateOp, OP_VARIABLE, OP_LITERAL, OP_NODE, OP_SEGMENT, OP_MARK, OP_SEGMENT_NODE, OP_INVALID

import Metatheory: to_expr

include("unionfind.jl")
export UnionFind

include("uniquequeue.jl")

include("enodes.jl")
include("egraph.jl")
include("candidates.jl")
export Id, EClass, find, lookup, arity, EGraph, merge!, in_same_class, addexpr!, rebuild!
export has_constant, get_constant, constant_id, add_constant!

include("extract.jl")
export extract!, astsize, astsize_inv


include("Schedulers.jl")
export Schedulers
using .Schedulers

include("saturation.jl")
export SaturationParams, saturate!

end
