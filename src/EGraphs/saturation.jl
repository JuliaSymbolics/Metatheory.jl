mutable struct SaturationReport
  reason::Union{Symbol,Nothing}
  egraph::EGraph
  iterations::Int
  to::TimerOutput
end

SaturationReport() = SaturationReport(nothing, EGraph(), 0, TimerOutput())
SaturationReport(g::EGraph) = SaturationReport(nothing, g, 0, TimerOutput())

const Bindings = SubArray{UInt64,1,Memory{UInt64},Tuple{UnitRange{Int64}},true}

# string representation of timedata
function Base.show(io::IO, x::SaturationReport)
  g = x.egraph
  println(io, "SaturationReport")
  println(io, "=================")
  println(io, "\tStop Reason: $(x.reason)")
  println(io, "\tIterations: $(x.iterations)")
  println(io, "\tEGraph Size: $(length(g.classes)) eclasses, $(length(g.memo)) nodes")
  print_timer(io, x.to)
end

"""
Configurable Parameters for the equality saturation process.
"""
Base.@kwdef mutable struct SaturationParams
  timeout::Int = 8
  "Timeout in nanoseconds"
  timelimit::UInt64 = 0
  "Maximum number of eclasses allowed"
  eclasslimit::Int = 5000
  enodelimit::Int = 15000
  goal::Function = (g::EGraph) -> false
  scheduler::Type{<:AbstractScheduler} = BackoffScheduler
  schedulerparams::NamedTuple = (;)
  threaded::Bool = false
  timer::Bool = true
  "Activate check for memoization of nodes (hashcons) after rebuilding"
  check_memo::Bool = false
  "Activate check for join-semilattice invariant for semantic analysis values after rebuilding"
  check_analysis::Bool = false
end

"""
    bind_theory!(ws::Workspace, g::EGraph, theory)

Find the ids, in `g`, of the constants of every rule of `theory`, adding to `g`
the constants that it does not have yet. E-graphs number their constants
independently, so this is done once for every saturation of an e-graph.

Every rule is checked first ([`check_egraph_pattern`](@ref)): a rule that
e-graphs can not use is rejected before the e-graph changes.
"""
function bind_theory!(ws::Workspace, g::EGraph, theory::AbstractVector{<:RewriteRule})
  for rule in theory
    check_egraph_pattern(rule, rule.left)
    check_egraph_pattern(rule, rule.right)
  end
  empty!(ws.rule_constants)
  empty!(ws.programs)
  for rule in theory
    constants = Id[add_constant!(g, c) for c in rule.constants]
    push!(ws.rule_constants, constants)
    # The sides of the rule that are instantiated, see `apply_rule!`
    instantiated = rule.op === (-->) || rule.op === (==) || rule.op === (!=)
    push!(ws.programs, instantiated ? instantiation_program(g, rule.right, constants) : InstantiateOp[])
    push!(ws.programs, is_bidirectional(rule) ? instantiation_program(g, rule.left, constants) : InstantiateOp[])
  end
  ws
end

"""
    check_egraph_pattern(rule::RewriteRule, p::Pat)

Throw an `ArgumentError` if `p`, a pattern of `rule`, has a term whose
operation is a pattern variable, as in `(~f)(~x)`: such a rule only works in
classical rewriting.
"""
function check_egraph_pattern(rule::RewriteRule, p::Pat)
  p.type === PAT_EXPR || return
  p.head isa Pat && throw(ArgumentError("rule `$rule`: $(variable_operation_message(p))"))
  for child in p.children
    check_egraph_pattern(rule, child)
  end
end

"""
    cached_ids(g::EGraph, p::Pat, ws::Workspace)

The e-classes of `g` in which pattern `p` can have a match.
"""
function cached_ids(g::EGraph, p::Pat, ws::Workspace)::Vector{Id}
  (p.type === PAT_VARIABLE || p.type === PAT_SEGMENT) && return sorted_class_ids(g)

  if p.isground
    id = lookup_pat(g, p, ws)
    id > 0 ? Id[id] : UNDEF_ID_VEC
  elseif p.head isa Pat
    sorted_class_ids(g)
  elseif p.has_segment_children
    # EXPENSIVE: O(eclasses) scan — segment patterns match any arity so
    # the arity-indexed classes_by_op cache cannot be used.
    name_id = ws.constants[p.name_slot]
    flags = pattern_flags(p)
    ids = Id[]
    for (key, eclass) in g.classes
      # The e-nodes with the same operation are next to each other
      nodes = eclass.nodes
      i = first_with_signature(nodes, v_make_signature(name_id, 0))
      while i <= length(nodes) && v_signature_op(v_signature(nodes[i])) == name_id
        if v_flags(nodes[i]) == flags
          push!(ids, key.val)
          break
        end
        i += 1
      end
    end
    ids
  else
    signature = v_make_signature(ws.constants[p.name_slot], length(p.children))
    get(g.classes_by_op, IdKey(signature), UNDEF_ID_VEC)
  end
end

"""
    can_match(g::EGraph, p::Pat, ws::Workspace)::Bool

A pattern can only match in `g` if `g` has, for every term of the pattern, an
e-node with the same operation and the same number of arguments. This is
checked once before searching a pattern, and makes the search of the rules
about operations that `g` does not have (yet) free.
"""
function can_match(g::EGraph, p::Pat, ws::Workspace)::Bool
  p.type === PAT_EXPR || return true
  if !(p.head isa Pat) && !p.has_segment_children
    signature = v_make_signature(ws.constants[p.name_slot], length(p.children))
    isempty(get(g.classes_by_op, IdKey(signature), UNDEF_ID_VEC)) && return false
  end
  for child in p.children
    can_match(g, child, ws) || return false
  end
  true
end

"""
    lookup_ground_terms!(ws::Workspace, g::EGraph, p::Pat)::Bool

Find the e-classes of the ground terms of pattern `p`, the terms without
pattern variables, and leave their ids in `ws.ground_ids` for the e-matcher of
`p`. Returns `false` if `g` does not have one of them: `p` has no match then.

This is done once before searching `p`, not in every e-class where `p` is
searched.
"""
function lookup_ground_terms!(ws::Workspace, g::EGraph, p::Pat)::Bool
  ground_ids = ws.ground_ids
  empty!(ground_ids)
  foreach_ground_term(term -> push!(ground_ids, lookup_pat(g, term, ws)), p)
  !any(iszero, ground_ids)
end

"""
    ematch(g::EGraph, rule::RewriteRule, id::Id)::Int

Search the e-class `id` of `g` for the left-hand side of `rule` and return the
number of matches. This is meant for inspecting and testing rules: equality
saturation ([`saturate!`](@ref)) is what applies rules to an e-graph.

The e-graph is rebuilt if it needs to be.
"""
function ematch(g::EGraph, rule::RewriteRule, id::Id)::Int
  g.clean || rebuild!(g)
  ws = Workspace()
  bind_theory!(ws, g, RewriteRule[rule])
  ws.constants = ws.rule_constants[1]
  lookup_ground_terms!(ws, g, rule.left) || return 0
  rule.ematcher_left!(g, 1, find(g, id), ws)
end

"""
    @with_rule_type rule expr

Evaluate `expr`, in which `rule` is used, with the concrete type of `rule`
known to the compiler. A theory is a vector of rules of different types: used
as it is, every field of a rule taken from a theory is read with a runtime
lookup, and every function called with the rule is found by dynamic dispatch.
"""
macro with_rule_type(rule, expr)
  rule, expr = esc(rule), esc(expr)
  quote
    if $rule isa DirectedRule
      $expr
    elseif $rule isa EqualityRule
      $expr
    elseif $rule isa DynamicRule
      $expr
    elseif $rule isa UnequalRule
      $expr
    else
      $expr
    end
  end
end

"""
Search the e-classes where `pattern` can match, with the e-matcher compiled
from `pattern`. Returns the number of matches found, at most `limit`.

The function is compiled for every e-matcher: calling it is the only dynamic
dispatch of the search of a pattern.
"""
function search_pattern!(
  g::EGraph,
  ematcher!::F,
  pattern::Pat,
  rule_idx::Int,
  scheduler::AbstractScheduler,
  ws::Workspace,
  limit::Int,
)::Int where {F}
  n_matches = 0
  can_match(g, pattern, ws) || return n_matches
  lookup_ground_terms!(ws, g, pattern) || return n_matches
  for id in cached_ids(g, pattern, ws)
    cansearch(scheduler, rule_idx, id) || continue
    n_matches >= limit && break
    ws.limit = limit - n_matches
    n_class_matches::Int = ematcher!(g, rule_idx, id, ws)
    n_matches += n_class_matches
    inform!(scheduler, rule_idx, id, n_class_matches)
  end
  n_matches
end

"Search both sides of `rule`, if it is bidirectional. Returns the number of matches found, at most `limit`."
function search_rule!(
  g::EGraph,
  rule::RewriteRule,
  rule_idx::Int,
  scheduler::AbstractScheduler,
  ws::Workspace,
  limit::Int,
)::Int
  n_matches = search_pattern!(g, rule.ematcher_left!, rule.left, rule_idx, scheduler, ws, limit)::Int
  if is_bidirectional(rule) && n_matches < limit
    n_matches += search_pattern!(g, rule.ematcher_right!, rule.right, rule_idx, scheduler, ws, limit - n_matches)::Int
  end
  n_matches
end

"""
The search phase of equality saturation: collect in `ws.matches` the matches of
the rules of `theory` in `g`. Returns the number of matches.

The scheduler decides, for every rule, if it is searched
([`Schedulers.cansearch`](@ref)), how many matches are worth collecting
([`Schedulers.match_limit`](@ref)) and, once it knows how many matches the rule
has, if they should be applied ([`Schedulers.inform!`](@ref)).
"""
function eqsat_search!(
  g::EGraph,
  theory::AbstractVector{<:RewriteRule},
  scheduler::AbstractScheduler,
  report::SaturationReport,
  ws::Workspace,
)::Int
  n_matches = 0
  matches = ws.matches
  segments = ws.segments

  empty!(matches)
  empty!(segments)

  @debug "SEARCHING"
  for (rule_idx, rule) in enumerate(theory)
    @timeit report.to string(rule_idx) begin
      # don't apply banned rules
      if !cansearch(scheduler, rule_idx)
        @debug "$rule is banned"
        continue
      end

      ws.constants = ws.rule_constants[rule_idx]
      n_matches_before = length(matches)
      n_segments_before = length(segments)
      limit = match_limit(scheduler, rule_idx)

      n_rule_matches = @with_rule_type rule search_rule!(g, rule, rule_idx, scheduler, ws, limit)

      n_rule_matches > 0 && @debug "Rule $rule_idx: $rule produced $n_rule_matches matches"

      if inform!(scheduler, rule_idx, n_rule_matches) === false
        # The scheduler does not want the matches of this rule to be applied.
        truncate!(matches, n_matches_before)
        truncate!(segments, n_segments_before)
      else
        n_matches += n_rule_matches
      end
    end
  end

  return n_matches
end

"""
    instantiation_program(g::EGraph, p::Pat, constants::Vector{Id})::Vector{InstantiateOp}

The program that instantiates pattern `p` in `g`, see [`InstantiateOp`](@ref).
`constants` are the ids in `g` of the constants of the rule that `p` belongs to.
"""
function instantiation_program(g::EGraph, p::Pat, constants::Vector{Id})::Vector{InstantiateOp}
  program = InstantiateOp[]
  push_instantiation_ops!(program, g, p, constants)
  program
end

function push_instantiation_ops!(program::Vector{InstantiateOp}, g::EGraph, p::Pat, constants::Vector{Id})
  if p.type === PAT_VARIABLE
    push!(program, InstantiateOp(OP_VARIABLE, p.idx, 0, 0, 0, 0))
  elseif p.type === PAT_SEGMENT
    push!(program, InstantiateOp(OP_SEGMENT, p.idx, 0, 0, 0, 0))
  elseif p.type === PAT_LITERAL
    push!(program, InstantiateOp(OP_LITERAL, 0, 0, 0, constants[p.head_slot], 0))
  elseif p.head isa Pat || p.head_slot == 0
    push!(program, InstantiateOp(OP_INVALID, 0, 0, 0, 0, 0))
  else
    p.has_segment_children && push!(program, InstantiateOp(OP_MARK, 0, 0, 0, 0, 0))
    for child in p.children
      push_instantiation_ops!(program, g, child, constants)
    end
    head_id = constants[p.head_slot]
    name_id = constants[p.name_slot]
    # In e-graphs of `Expr`, the operation of a call is the name of the function
    node_head_id = needs_operation_quoting(g) ? name_id : head_id
    alt_head_id = node_head_id == name_id ? head_id : name_id
    if p.has_segment_children
      push!(program, InstantiateOp(OP_SEGMENT_NODE, 0, pattern_flags(p), name_id, node_head_id, alt_head_id))
    else
      ar = length(p.children)
      signature = v_make_signature(name_id, ar)
      push!(program, InstantiateOp(OP_NODE, ar, pattern_flags(p), signature, node_head_id, alt_head_id))
    end
  end
  program
end

"""
An e-node to fill in and add to `g` (`insert`), or to look up in `g`. An e-node
that may be added is written where `g` stores its next e-node.
"""
@inline function instance_node!(
  ws::Workspace,
  g::EGraph,
  insert::Bool,
  flags::Id,
  signature::Id,
  head::Id,
  arity::Int,
)::VecExpr
  insert ? tail_node!(g.nodes, flags, signature, head, arity) : scratch_node!(ws, flags, signature, head, arity)
end

"""
Look e-node `n` up in `g` (not `insert`), or add it. An e-node added `into`
the e-class of a match goes straight into that e-class when it can, see
[`add_tail_into!`](@ref). Returns its e-class, and whether it was added to
e-class `into`.
"""
@inline function commit!(ws::Workspace, g::EGraph, n::VecExpr, insert::Bool, into::Id)::Tuple{Id,Bool}
  insert || return (lookup(g, n), false)
  iszero(into) && return (add_tail!(g, n), false)
  add_tail_into!(g, n, into, length(g.memo) < ws.enodelimit)
end

"""
    instantiate!(ws, g, bindings, isliteral_bitvec, program, insert = true, into = 0)::Tuple{Id,Bool}

The e-class of the term obtained from a pattern by replacing its variables with
their `bindings`, built by the `program` of the pattern
([`instantiation_program`](@ref)). The e-nodes of the term that are not in `g`
are added to `g`, in post-order. With `insert = false` nothing is added to `g`,
and the result is `0` when `g` does not have the term.

When the term is instantiated to be merged with e-class `into`, its root e-node
may be added to that e-class directly: the second result says if it was.
"""
function instantiate!(
  ws::Workspace,
  g::EGraph,
  bindings::Bindings,
  isliteral_bitvec::UInt64,
  program::Vector{InstantiateOp},
  insert::Bool = true,
  into::Id = Id(0),
)::Tuple{Id,Bool}
  # The e-classes of the terms are pushed on a stack, from which e-nodes take their children
  ids = ws.ids
  base = length(ids)
  marks = ws.marks
  marks_base = length(marks)
  id = Id(0)
  merged = false
  @inbounds for i in eachindex(program)
    op = program[i]
    code = op.code
    # Only the root e-node can go into e-class `into`
    into_here = i == lastindex(program) ? into : Id(0)
    if code === OP_VARIABLE
      # The variable is bound to an e-class, or to a literal by the id of its constant
      id = bindings[op.arg]
      if v_bitvec_check(isliteral_bitvec, op.arg)
        (id, merged) = commit!(ws, g, instance_node!(ws, g, insert, Id(0), Id(0), id, 0), insert, into_here)
      end
    elseif code === OP_NODE || code === OP_SEGMENT_NODE
      if code === OP_NODE
        ar = op.arg
        signature = op.signature
      else
        ar = length(ids) - Int(pop!(marks))
        signature = v_make_signature(op.signature, ar)
      end
      top = length(ids) - ar
      n = instance_node!(ws, g, insert, op.flags, signature, op.head, ar)
      for j in 1:ar
        n[VECEXPR_META_LENGTH + j] = ids[top + j]
      end
      truncate!(ids, top)
      (id, merged) = commit!(ws, g, n, insert, into_here)
      if !insert && iszero(id) && op.alt_head != op.head
        v_set_head!(n, op.alt_head)
        id = lookup(g, n)
      end
    elseif code === OP_LITERAL
      (id, merged) = commit!(ws, g, instance_node!(ws, g, insert, Id(0), Id(0), op.head, 0), insert, into_here)
    elseif code === OP_SEGMENT
      # A segment variable is bound to `[length, ids...]` in the segment buffer
      segments = ws.segments
      offset = Int(bindings[op.arg])
      for j in 1:Int(segments[offset + 1])
        push!(ids, segments[offset + 1 + j])
      end
      continue
    elseif code === OP_MARK
      push!(marks, length(ids) % UInt64)
      continue
    else
      throw(ArgumentError("a pattern whose operation is a pattern variable cannot be instantiated"))
    end
    if iszero(id)
      # Only a lookup fails
      truncate!(ids, base)
      truncate!(marks, marks_base)
      return (id, false)
    end
    push!(ids, id)
  end
  truncate!(ids, base)
  (id, merged)
end

"""
Instantiate argument for dynamic rule application in e-graph
"""
function instantiate_actual_param!(ws::Workspace, bindings::Bindings, isliteral_bitvec::UInt64, g::EGraph, rule::RewriteRule, i)
  val = bindings[i]
  if rule.has_segments && rule.segment_patvars[i]
    # A segment variable is bound to `[length, ids...]` in the segment buffer
    segments = ws.segments
    offset = Int(val)
    [g[segments[offset + 1 + j]] for j in 1:Int(segments[offset + 1])]
  elseif v_bitvec_check(isliteral_bitvec, i)
    get_constant(g, val)
  else
    val <= 0 && error("unbound pattern variable")
    g[val]
  end
end


"""
What applying a match did: the e-classes `l` and `r` that are to be merged, or
`merged` when the new e-node was added to the e-class of the match directly.
"""
struct RuleApplicationResult
  halt_reason::Symbol
  l::Id
  r::Id
  merged::Bool
end
RuleApplicationResult(halt_reason::Symbol, l, r) = RuleApplicationResult(halt_reason, l, r, false)

function apply_rule!(
  ws::Workspace,
  bindings::Bindings,
  isliteral_bitvec::UInt64,
  g::EGraph,
  rule::RewriteRule,
  id::Id,
  direction::Int,
)::RuleApplicationResult
  if rule.op === (-->) || rule.op === (==) # DirectedRule, EqualityRule
    program = direction == 1 ? ws.right_program : ws.left_program
    (new_id, merged) = instantiate!(ws, g, bindings, isliteral_bitvec, program, true, id)
    merged ? RuleApplicationResult(:nothing, 0, 0, true) : RuleApplicationResult(:nothing, new_id, id)
  elseif rule.op === (!=) # UnequalRule
    # The two sides must not be in the same e-class. Checking it does not
    # change the e-graph: the other side is looked up, not added.
    program = direction == 1 ? ws.right_program : ws.left_program
    (other_id, _) = instantiate!(ws, g, bindings, isliteral_bitvec, program, false)

    if !iszero(other_id) && find(g, id) == find(g, other_id)
      @debug "$rule produced a contradiction!"
      return RuleApplicationResult(:contradiction, 0, 0)
    end
    RuleApplicationResult(:nothing, 0, 0)
  elseif rule.op === (|>) # DynamicRule
    r = rule.right_fun(
      id,
      g,
      (instantiate_actual_param!(ws, bindings, isliteral_bitvec, g, rule, i) for i in 1:length(rule.patvars))...,
    )
    isnothing(r) && return RuleApplicationResult(:nothing, 0, 0)
    rcid = addexpr!(g, r)
    RuleApplicationResult(:nothing, rcid, id)
  else
    RuleApplicationResult(:error, 0, 0)
  end
end

"""
Apply the match that starts at position `k` of `ws.matches`. Returns the
result, and the position of the next match.
"""
@inline function apply_match!(
  ws::Workspace,
  g::EGraph,
  rule::RewriteRule,
  k::Int,
  id::Id,
  isliteral_bitvec::UInt64,
  direction::Int,
)::Tuple{RuleApplicationResult,Int}
  bind_start = k + 3
  bind_end = bind_start + length(rule.patvars) - 1
  bindings = @view ws.matches[bind_start:bind_end]
  (apply_rule!(ws, bindings, isliteral_bitvec, g, rule, id, direction), bind_end + 1)
end

const CHECK_GOAL_EVERY_N_MATCHES = 20

# How a run of matches ended, see `apply_run!`
const RUN_DONE = 0 # the next match is of another rule, or there is none
const RUN_STOP = 1 # the goal is reached, or a rule found a contradiction
const RUN_LIMIT = 2 # the e-graph has too many e-nodes

"""
Apply the run of matches of rule `rule_idx` that starts at position `k` of
`ws.matches`. The matches of a rule are next to each other in the buffer: the
rule is taken from the theory, and its type resolved, once for every run.
Returns the position of the next match, the updated counts of matches and of
unions, and how the run ended.
"""
function apply_run!(
  g::EGraph,
  rule::RewriteRule,
  rule_idx::Int,
  k::Int,
  n_matches::Int,
  n_unions::Int,
  rep::SaturationReport,
  params::SaturationParams,
  ws::Workspace,
)::NTuple{4,Int}
  matches = ws.matches
  goal = params.goal
  enodelimit = params.enodelimit
  # A new e-node only goes straight into the e-class of its match when the
  # e-graph stays within the limit: past it, the e-classes are not merged
  ws.enodelimit = enodelimit > 0 ? enodelimit : typemax(Int)
  while k < length(matches)
    signed_idx = reinterpret(Int, matches[k + 1])
    abs(signed_idx) == rule_idx || break

    if n_matches % CHECK_GOAL_EVERY_N_MATCHES == 0 && goal(g)
      @debug "Goal reached"
      rep.reason = :goalreached
      return (k, n_matches, n_unions, RUN_STOP)
    end

    n_matches += 1
    id = matches[k]
    isliteral_bitvec = matches[k + 2]
    (res, k) = apply_match!(ws, g, rule, k, id, isliteral_bitvec, sign(signed_idx))

    if res.halt_reason !== :nothing
      rep.reason = res.halt_reason
      return (k, n_matches, n_unions, RUN_STOP)
    end

    if enodelimit > 0 && length(g.memo) > enodelimit
      @debug "Too many enodes"
      rep.reason = :enodelimit
      return (k, n_matches, n_unions, RUN_LIMIT)
    end

    if res.merged
      n_unions += 1
    elseif !iszero(res.l) && !iszero(res.r)
      n_unions += union!(g, res.l, res.r)
    end
  end
  (k, n_matches, n_unions, RUN_DONE)
end

function _eqsat_apply_impl!(
  g::EGraph,
  theory::AbstractVector{<:RewriteRule},
  rep::SaturationReport,
  params::SaturationParams,
  ws::Workspace,
)::Int
  matches = ws.matches
  n_matches = 0
  n_unions = 0
  k = 1
  while k < length(matches)
    rule_idx = abs(reinterpret(Int, matches[k + 1]))
    rule = theory[rule_idx]
    ws.constants = ws.rule_constants[rule_idx]
    ws.right_program = ws.programs[2rule_idx - 1]
    ws.left_program = ws.programs[2rule_idx]
    (k, n_matches, n_unions, outcome) =
      @with_rule_type rule apply_run!(g, rule, rule_idx, k, n_matches, n_unions, rep, params, ws)
    outcome == RUN_STOP && return n_unions
    outcome == RUN_LIMIT && break
  end

  empty!(matches)

  if params.goal(g)
    @debug "Goal reached"
    rep.reason = :goalreached
  end
  n_unions
end

"""
The apply phase of equality saturation: apply the matches found by the search
phase. Returns the number of e-classes that were merged.
"""
function eqsat_apply!(
  g::EGraph,
  theory::AbstractVector{<:RewriteRule},
  rep::SaturationReport,
  params::SaturationParams,
  ws::Workspace,
)::Int
  if g.needslock
    lock(g.lock)
    try
      _eqsat_apply_impl!(g, theory, rep, params, ws)
    finally
      unlock(g.lock)
    end
  else
    _eqsat_apply_impl!(g, theory, rep, params, ws)
  end
end


"""
Core algorithm of the library: the equality saturation step.
"""
function eqsat_step!(
  g::EGraph,
  theory::AbstractVector{<:RewriteRule},
  curr_iter::Int,
  scheduler::AbstractScheduler,
  params::SaturationParams,
  report::SaturationReport,
  ws::Workspace,
)

  setiter!(scheduler, curr_iter)

  # Rules are searched in a rebuilt e-graph: e-matchers rely on its invariants
  g.clean || rebuild!(g)

  # Whoever changes the e-graph in this iteration (rule applications, dynamic
  # rules that add e-nodes or merge e-classes themselves, analyses), adding an
  # e-node creates an id and merging two e-classes removes an e-class.
  n_ids = length(g.uf)
  n_classes = length(g.classes)

  @timeit report.to "Search" eqsat_search!(g, theory, scheduler, report, ws)

  @timeit report.to "Apply" eqsat_apply!(g, theory, report, params, ws)

  @timeit report.to "Rebuild" rebuild!(
    g;
    should_check_memo = params.check_memo,
    should_check_analysis = params.check_analysis,
  )

  # The e-graph is saturated when an iteration neither adds an e-node nor merges
  # two e-classes, unless that is because the scheduler is holding rules back.
  changed = length(g.uf) != n_ids || length(g.classes) != n_classes
  if report.reason === nothing && !changed && cansaturate(scheduler)
    report.reason = :saturated
  end

  Schedulers.rebuild!(scheduler)

  @debug "Smallest expression is" extract!(g, astsize)

  return report
end

"""
    saturate!(g::EGraph, theory, params = SaturationParams())

Given an [`EGraph`](@ref) and a collection of rewrite rules,
execute the equality saturation algorithm.
"""
function saturate!(g::EGraph, theory::AbstractVector{<:RewriteRule}, params = SaturationParams())
  # The rules are referred to by their position in the theory.
  Base.require_one_based_indexing(theory)
  curr_iter = 0

  sched = params.scheduler(g, theory; params.schedulerparams...)
  report = SaturationReport(g)

  start_time = time_ns()

  params.timer || disable_timer!(report.to)

  # The scratch memory of this saturation. The constants of the rules are
  # resolved in the e-graph once, here.
  ws = Workspace()
  bind_theory!(ws, g, theory)

  while true
    curr_iter += 1

    @debug "================ EQSAT ITERATION $curr_iter  ================"
    @debug g

    report = eqsat_step!(g, theory, curr_iter, sched, params, report, ws)

    elapsed = time_ns() - start_time

    if params.goal(g)
      @debug "Goal reached"
      report.reason = :goalreached
      break
    end

    if report.reason !== nothing
      @debug "Reason" report.reason
      break
    end

    if params.timelimit > 0 && params.timelimit <= elapsed
      @debug "Time limit reached"
      report.reason = :timelimit
      break
    end

    if curr_iter >= params.timeout
      @debug "Too many iterations"
      report.reason = :timeout
      break
    end

    if params.eclasslimit > 0 && length(g.classes) > params.eclasslimit
      @debug "Too many eclasses"
      report.reason = :eclasslimit
      break
    end
  end
  report.iterations = curr_iter

  return report
end
