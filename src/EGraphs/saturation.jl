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

Every rule is checked first ([`check_egraph_rule`](@ref)): a rule that
e-graphs can not use is rejected before the e-graph changes.
"""
function bind_theory!(ws::Workspace, g::EGraph, theory::AbstractVector{<:RewriteRule})
  for rule in theory
    check_egraph_rule(g, rule)
  end
  empty!(ws.rule_constants)
  for rule in theory
    push!(ws.rule_constants, Id[add_constant!(g, c) for c in rule.constants])
  end
  ws
end

"""
    check_egraph_rule(g::EGraph, rule::RewriteRule)

Throw an [`UnsupportedRuleError`](@ref) if e-graphs cannot use `rule`, which
works in classical rewriting:

- A pattern variable that is the operation of a term, as `~f` in `(~f)(~x)`,
  has a predicate function: it is bound to a constant, and predicate functions
  are called with e-classes. It can have a type.
- Its right-hand side is a segment variable, which builds a sequence of terms,
  not an e-class.
- A predicate function of a pattern variable that `g` matches has no method
  for `g` and an e-class (for a segment variable, a vector of e-classes):
  e-graphs call `p(g, eclass)` where classical rewriting calls `p(term)`.
"""
function check_egraph_rule(g::EGraph, rule::RewriteRule)
  rule.right.type === PAT_SEGMENT && throw(
    UnsupportedRuleError(
      rule,
      "its right-hand side is the segment variable `~~$(rule.right.name)`: it builds a sequence of terms, \
       which an e-graph cannot add as one e-class",
    ),
  )
  check_egraph_pattern(g, rule, rule.left, true)
  check_egraph_pattern(g, rule, rule.right, is_bidirectional(rule))
end

function check_egraph_pattern(g::EGraph{E,A}, rule::RewriteRule, p::Pat, matched::Bool) where {E,A}
  if p.type === PAT_VARIABLE || p.type === PAT_SEGMENT
    matched || return
    predicate = p.predicate
    (predicate === alwaystrue || predicate isa Base.Fix2{typeof(isa)}) && return
    p.is_operation && throw(
      UnsupportedRuleError(
        rule,
        "pattern variable `$(p.name)` is the operation of a term, and has the predicate function \
         `$(Patterns.predicate_name(predicate))`: the operation of a term is a constant in e-graphs, which call \
         a predicate function with an e-class. Write a type, or check the operation in a dynamic rule (`=>`).",
      ),
    )
    eclass_type, eclass_name = p.type === PAT_SEGMENT ? (Vector{EClass{A}}, "Vector{EClass}") : (EClass{A}, "EClass")
    for f in Patterns.predicate_functions(predicate)
      hasmethod(f, Tuple{typeof(g),eclass_type}) && continue
      throw(
        UnsupportedRuleError(
          rule,
          "the predicate `$f` of pattern variable `$(p.name)` has no method `$f(::EGraph, ::$eclass_name)`: \
           e-graphs call a predicate function with the e-graph and the e-class of the variable \
           (for a segment variable, the vector of its e-classes), classical rewriting with the term.",
        ),
      )
    end
  elseif p.type === PAT_EXPR
    p.head isa Pat && check_egraph_pattern(g, rule, p.head, matched)
    for child in p.children
      check_egraph_pattern(g, rule, child, matched)
    end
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
    # Most e-classes have a term: there is no index of the e-classes by number of children
    sorted_class_ids(g)
  elseif p.has_segment_children
    # EXPENSIVE: O(eclasses) scan — segment patterns match any arity so
    # the arity-indexed classes_by_op cache cannot be used.
    name_id = ws.constants[p.name_slot]
    signature_id = ws.constants[p.signature_slot]
    flags = pattern_flags(p)
    ids = Id[]
    for (key, eclass) in g.classes
      if has_operation(eclass.nodes, name_id, flags) ||
         (signature_id != name_id && has_operation(eclass.nodes, signature_id, flags))
        push!(ids, key.val)
      end
    end
    ids
  else
    ids = classes_with_signature(g, p, p.name_slot, ws)
    p.signature_slot == p.name_slot && return ids
    object_ids = classes_with_signature(g, p, p.signature_slot, ws)
    isempty(object_ids) && return ids
    isempty(ids) ? object_ids : sort!(union(ids, object_ids))
  end
end

"The e-classes with an e-node that has as many children as `p`, and the signature of the constant at position `slot`."
function classes_with_signature(g::EGraph, p::Pat, slot::Int, ws::Workspace)::Vector{Id}
  signature = v_make_signature(ws.constants[slot], length(p.children))
  get(g.classes_by_op, IdKey(signature), UNDEF_ID_VEC)
end

"Is there, in `nodes`, an e-node with the given flags whose signature is made from the constant `op_id`?"
function has_operation(nodes::ClassNodes, op_id::Id, flags::Id)::Bool
  # The e-nodes with the same operation are next to each other
  i = first_with_signature(nodes, v_make_signature(op_id, 0))
  while i <= length(nodes) && v_signature_op(v_signature(nodes[i])) == op_id
    v_flags(nodes[i]) == flags && return true
    i += 1
  end
  false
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
    isempty(classes_with_signature(g, p, p.name_slot, ws)) &&
      (p.signature_slot == p.name_slot || isempty(classes_with_signature(g, p, p.signature_slot, ws))) &&
      return false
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
from `pattern`. Returns the number of matches found, at most `limit`. The
matches record `direction * rule_idx`: `direction` is `1` when `pattern` is the
left-hand side of the rule, `-1` when it is the right-hand side.

The function is compiled for every e-matcher: calling it is the only dynamic
dispatch of the search of a pattern.
"""
function search_pattern!(
  g::EGraph,
  ematcher!::F,
  pattern::Pat,
  rule_idx::Int,
  direction::Int,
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
    n_class_matches::Int = ematcher!(g, direction * rule_idx, id, ws)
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
  n_matches = search_pattern!(g, rule.ematcher_left!, rule.left, rule_idx, 1, scheduler, ws, limit)::Int
  if is_bidirectional(rule) && n_matches < limit
    n_matches += search_pattern!(g, rule.ematcher_right!, rule.right, rule_idx, -1, scheduler, ws, limit - n_matches)::Int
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

# The operation that a pattern variable is bound to can have any type. These two
# functions are called by dynamic dispatch, only for the terms of a rule that
# have such a variable: the rest of `instantiate_enode!` has no dispatch.

"""
The id of the constant that the signature of an e-node with operation `op` is
made from, as in [`addexpr!`](@ref). With `insert = false`, it is `0` when `g`
does not have the constant.
"""
function quoted_constant!(g::EGraph, op, insert::Bool)::Id
  quoted_op = maybe_quote_operation(op)
  insert ? add_constant!(g, quoted_op) : constant_id(g, quoted_op)
end

"""
The e-class of operation `op` if it is a term, such as `Base.sin`, or `0` if it
is a literal. With `insert = false`, it is also `0` when `g` does not have the term.
"""
function operation_term!(g::EGraph, op, insert::Bool)::Id
  isexpr(op) || return Id(0)
  insert ? addexpr!(g, op) : lookup_expr(g, op)
end

"""
    instantiate_enode!(ws, g, bindings, isliteral_bitvec, p, insert = true)::Id

The e-class of the term obtained from pattern `p` by replacing its variables
with their `bindings`. The e-nodes of the term that are not in `g` are added to
`g`. With `insert = false` nothing is added to `g`, and the result is `0` when
`g` does not have the term.
"""
function instantiate_enode!(
  ws::Workspace,
  g::EGraph,
  bindings::Bindings,
  isliteral_bitvec::UInt64,
  p::Pat,
  insert::Bool = true,
)::Id
  if p.type === PAT_VARIABLE
    # The variable is bound to an e-class, or to a literal by the id of its constant
    v_bitvec_check(isliteral_bitvec, p.idx) || return bindings[p.idx]
    if p.is_operation
      id = operation_term!(g, get_constant(g, bindings[p.idx]), insert)
      iszero(id) || return id
    end
    n = scratch_node!(ws, Id(0), Id(0), bindings[p.idx], 0)
    return insert ? add!(g, n) : lookup(g, n)
  elseif p.type === PAT_LITERAL
    n = scratch_node!(ws, Id(0), Id(0), ws.constants[p.head_slot], 0)
    return insert ? add!(g, n) : lookup(g, n)
  end

  # The e-classes of the children are collected on a stack, then moved to the e-node.
  ids = ws.ids
  base = length(ids)
  for child in p.children
    if child.type === PAT_SEGMENT
      # A segment variable is bound to `[length, ids...]` in the segment buffer
      segments = ws.segments
      offset = Int(bindings[child.idx])
      for j in 1:Int(segments[offset + 1])
        push!(ids, segments[offset + 1 + j])
      end
    else
      id = instantiate_enode!(ws, g, bindings, isliteral_bitvec, child, insert)
      if iszero(id)
        truncate!(ids, base)
        return id
      end
      push!(ids, id)
    end
  end

  ar = length(ids) - base
  # The operation and the constant that its signature is made from, for the
  # object that the rule refers to and for the name written in the rule
  patvar = p.head
  if patvar isa Pat
    # The operation is the constant that the variable is bound to, as it is:
    # another function can have the same name
    constant_id = bindings[patvar.idx]
    object = name = (constant_id, quoted_constant!(g, get_constant(g, constant_id), insert))
  else
    object = (ws.constants[p.head_slot], ws.constants[p.signature_slot])
    name = (ws.constants[p.name_slot], ws.constants[p.name_slot])
  end
  # In e-graphs of `Expr`, the operation of a call is the name of the function
  ((op_id, signature_id), other) = needs_operation_quoting(g) ? (name, object) : (object, name)
  n = scratch_node!(ws, pattern_flags(p), v_make_signature(signature_id, ar), op_id, ar)
  for i in 1:ar
    @inbounds n[VECEXPR_META_LENGTH + i] = ids[base + i]
  end
  truncate!(ids, base)

  insert && return add!(g, n)

  id = lookup(g, n)
  if iszero(id) && object != name
    v_set_head!(n, other[1])
    v_set_signature!(n, v_make_signature(other[2], ar))
    id = lookup(g, n)
  end
  id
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


struct RuleApplicationResult
  halt_reason::Symbol
  l::Id
  r::Id
end

function apply_rule!(
  ws::Workspace,
  bindings::Bindings,
  isliteral_bitvec::UInt64,
  g::EGraph,
  rule::RewriteRule,
  id::Id,
  direction::Int,
)::RuleApplicationResult
  if rule.op === (-->) # DirectedRule
    new_id::Id = instantiate_enode!(ws, g, bindings, isliteral_bitvec, rule.right)
    RuleApplicationResult(:nothing, new_id, id)
  elseif rule.op === (==) # EqualityRule
    # A match of the right-hand side binds the variables as numbered in `inverse_left`
    pat_to_inst = direction == 1 ? rule.right : rule.inverse_right
    new_id = instantiate_enode!(ws, g, bindings, isliteral_bitvec, pat_to_inst)
    RuleApplicationResult(:nothing, new_id, id)
  elseif rule.op === (!=) # UnequalRule
    # The two sides must not be in the same e-class. Checking it does not
    # change the e-graph: the other side is looked up, not added.
    pat_to_inst = direction == 1 ? rule.right : rule.inverse_right
    other_id = instantiate_enode!(ws, g, bindings, isliteral_bitvec, pat_to_inst, false)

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
    if n_matches % CHECK_GOAL_EVERY_N_MATCHES == 0 && params.goal(g)
      @debug "Goal reached"
      rep.reason = :goalreached
      return n_unions
    end

    n_matches += 1

    id = matches[k]
    rule_idx = reinterpret(Int, matches[k + 1])
    isliteral_bitvec = matches[k + 2]
    direction = sign(rule_idx)
    rule_idx = abs(rule_idx)
    rule = theory[rule_idx]
    ws.constants = ws.rule_constants[rule_idx]

    (res, k) = @with_rule_type rule apply_match!(ws, g, rule, k, id, isliteral_bitvec, direction)

    if res.halt_reason !== :nothing
      rep.reason = res.halt_reason
      return n_unions
    end

    if params.enodelimit > 0 && length(g.memo) > params.enodelimit
      @debug "Too many enodes"
      rep.reason = :enodelimit
      break
    end

    if !iszero(res.l) && !iszero(res.r)
      n_unions += union!(g, res.l, res.r)
    end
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
