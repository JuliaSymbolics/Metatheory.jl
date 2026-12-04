Base.@kwdef mutable struct EMatchCompilerState
  """
  As ground terms are matched at the beginning.
  Store the index of the σ variable (address) that represents the first non-ground term.
  """
  first_nonground::Int = 0

  "Ground terms e-class IDs can be stored in a single σ variable"
  ground_terms_to_addr::Dict{Pat,Int} = Dict{Pat,Int}()

  """
  Given a pattern variable with Debrujin index i
  This vector stores the σ variable index (address) for that variable at position i.
  Sentinel -2 marks a segment patvar (no σ; uses segment_patvar_syms instead).
  """
  patvar_to_addr::Vector{Int} = Int[]

  """
  Addresses of σ variables that should iterate e-nodes in an e-class,
  used to generate `enode_idx` variables
  """
  enode_idx_addresses::Vector{Int} = Int[]

  "List of actual e-matching instructions"
  program::Vector{Expr} = Expr[]

  "How many σ variables are needed to e-match"
  memsize = 1

  """
  Maps de Bruijn index of a segment patvar → local Symbol for its segment buffer offset.
  E.g., de Bruijn index 2 → :seg_offset_2
  """
  segment_patvar_syms::Dict{Int,Symbol} = Dict{Int,Symbol}()

  "Positions, in the constants of the rule, of the constants that the program reads"
  constant_slots::Vector{Int} = Int[]

  """
  Addresses of the bind instructions that can take their e-nodes from a list of
  candidates (`ws.candidates`) instead of scanning the e-class.
  """
  candidate_addresses::Vector{Int} = Int[]

  """
  For the address of a term of variables that all appear among the children of
  a sibling term: `(σ address of the sibling, sibling pattern, positions of the variables in the sibling)`,
  see [`sibling_hint`](@ref).
  """
  sibling_hints::Dict{Int,Any} = Dict{Int,Any}()
end

"The flags of the e-nodes that pattern `p` can match."
pattern_flags(p::Pat)::Id = Id(VECEXPR_FLAG_ISTREE) | (p.iscall ? Id(VECEXPR_FLAG_ISCALL) : Id(0))

"""
The error message for `p`, a term of a pattern whose operation is a pattern
variable, as in `(~f)(~x)`. E-graphs keep the operation of a term as a
constant: they can neither match nor build such a term. Classical rewriting can.
"""
variable_operation_message(p::Pat)::String =
  "the operation of `$p` is a pattern variable: e-graphs can neither match nor build such a term, only classical rewriting can"

"""
The local variable of the e-matcher that holds the id, in the e-graph being
searched, of the constant at position `slot` in the constants of the rule.
"""
function constant_sym!(state::EMatchCompilerState, slot::Int)::Symbol
  slot > 0 || throw(ArgumentError("the constants of the pattern are not indexed: call `Patterns.index_constants!` first"))
  slot in state.constant_slots || push!(state.constant_slots, slot)
  Symbol(:constant_, slot)
end

"""
Build a single `if pc === 1 elseif pc === 2 ... else error end` chain from the
instruction list. A contiguous if/elseif chain is reliably lowered by LLVM into a
jump table (switch instruction), whereas independent `if` blocks are not.
"""
function build_dispatch_chain(program::Vector{Expr})
  n = length(program)
  isempty(program) && return :(error("empty ematcher program"))

  # Build inside-out: last elseif first
  unreachable = :(error("ematcher: unreachable instruction"))
  tail = Expr(:elseif, :(pc === $(UInt16(n))), program[n], unreachable)
  for i in (n - 1):-1:2
    tail = Expr(:elseif, :(pc === $(UInt16(i))), program[i], tail)
  end

  n == 1 ? Expr(:if, :(pc === $(UInt16(1))), program[1], unreachable) :
           Expr(:if, :(pc === $(UInt16(1))), program[1], tail)
end

"""
    ematch_compile(p::Pat, pvars, direction)

Compile pattern `p` to the definition of a function, the e-matcher of the pattern:

    ematcher(g::EGraph, rule_idx::Int, root_id::Id, ws::Workspace)::Int

It searches the e-class `root_id` of `g` for the pattern and returns the number
of matches, appending one record per match to `ws.matches`. It returns as soon
as `ws.limit` matches were found.

The e-graph must be rebuilt, and `root_id` the id of one of its e-classes: an
e-matcher relies on the e-nodes being canonical and sorted by signature, and on
the signature masks of the e-classes. It does not write to the e-graph. All
scratch memory is taken from `ws`, where `ws.constants` must hold the ids, in
`g`, of the constants of the rule and `ws.ground_ids` the e-classes of the
ground terms of the pattern (see `EGraphs.lookup_ground_terms!`).

The constants of `p` must have been indexed with `Patterns.index_constants!`.
"""
function ematch_compile(p, pvars, direction)
  # Create the compiler state with the right number of pattern variables
  state = EMatchCompilerState(; patvar_to_addr = fill(-1, length(pvars)))

  # The e-classes of the ground terms are found before the e-matcher is called.
  # They are the first σ variables.
  foreach_ground_term(p) do term
    state.ground_terms_to_addr[term] = state.memsize
    state.memsize += 1
  end

  state.first_nonground = state.memsize
  state.memsize += 1

  ematch_compile!(p, state, state.first_nonground)

  push!(state.program, yield_expr(state.patvar_to_addr, state.segment_patvar_syms, direction))

  # Declare local variables for the segment buffer offsets (one per segment patvar).
  # typemax(UInt64) means "this instruction holds no segment in the buffer".
  seg_offset_decls = [:($(sym) = typemax(UInt64)) for (_, sym) in state.segment_patvar_syms]
  seg_matches_decls = [:($(Symbol(sym, :_matches)) = 0) for (_, sym) in state.segment_patvar_syms]

  # literal_id locals: only for non-segment patvars (addr > 0)
  literal_id_decls = [:($(Symbol(:literal_id, i)) = UInt64(0)) for i in state.patvar_to_addr if i > 0]

  n_ground = state.first_nonground - 1

  quote
    function ($(gensym("ematcher")))(
      g::$(Metatheory.EGraphs.EGraph),
      rule_idx::Int,
      root_id::$(Metatheory.Id),
      ws::$(Metatheory.Workspace),
    )::Int
      ematch_buffer = ws.matches
      seg_buf = ws.segments
      match_limit = ws.limit
      # The ids, in this e-graph, of the constants of the pattern
      constants = ws.constants
      $([:($(Symbol(:constant_, slot)) = constants[$slot]) for slot in state.constant_slots]...)
      # The e-classes of the ground terms of the pattern
      ground_ids = ws.ground_ids
      length(ground_ids) == $n_ground || error("the ground terms of the pattern were not looked up")
      # Initialize σ variables (e-classes memory) and enode iteration indexes
      $(make_memory(state.memsize, state.first_nonground)...)
      # Each node in the pattern can store an index of an enode to iterate the e-classes
      $([:($(Symbol(:enode_idx, i)) = 1) for i in state.enode_idx_addresses]...)
      # Each non-segment pattern variable can be bound to a literal, by the id of the constant
      $(literal_id_decls...)
      $(seg_offset_decls...)
      $(seg_matches_decls...)
      # Candidate e-nodes of the bind instructions that know one of their children
      cand = ws.candidates
      Metatheory.truncate!(cand, 0)
      $([:($(Symbol(:cand_pos, i)) = 0) for i in state.candidate_addresses]...)
      $([:($(Symbol(:cand_base, i)) = 0) for i in state.candidate_addresses]...)
      $([:($(Symbol(:cand_end, i)) = 0) for i in state.candidate_addresses]...)

      n_matches = 0

      # Bit i set when pattern variable i is bound to a literal (not to an e-class id).
      isliteral_bitvec = UInt64(0)

      # The backtracking stack holds the instructions to go back to. An
      # instruction is on the stack at most once, so its size is known. It starts
      # with instruction 0, which is used to return when the stack is empty.
      stack = resize!(ws.stack, $(length(state.program) + 1)).mem
      stack_top = 1
      @inbounds stack[1] = 0x0000
      # We start from 1.
      pc = 0x0001

      # We goto this label when:
      # 1) After backtracking, the pc is popped from the stack.
      # 2) When an instruction succeeds, the pc is incremented.
      @label compute
      # Instruction 0 is used to return when  the backtracking stack is empty.
      pc === 0x0000 && return n_matches

      # Dispatch to the current instruction via an if/elseif chain.
      # A single chain (not independent if blocks) lets LLVM recognise the switch
      # pattern and emit a jump table instead of a linear sequence of comparisons.
      $(build_dispatch_chain(state.program))

      @label backtrack
      pc = @inbounds stack[stack_top]
      stack_top -= 1

      @goto compute

      return -1
    end
  end
end

"An instruction goes on the backtracking stack when it has other e-nodes to try."
push_pc_expr() = quote
  stack_top += 1
  @inbounds stack[stack_top] = pc
end


"""
Create a vector of assignment expressions in the form of
`σi = 0x0000000000000000` where `i`` is a number from 1 to n.
The first σ variables are the e-classes of the ground terms of the pattern,
read from `ground_ids`. If `i == first_nonground`, create an expression
`σi = root_id`, where root_id is a parameter of the ematching function,
defined in scope.
"""
function make_memory(n, first_nonground)
  map(1:n) do i
    value = i < first_nonground ? :(ground_ids[$i]) : (i == first_nonground ? :root_id : Id(0))
    :($(Symbol(:σ, i)) = $value)
  end
end

# ==============================================================
# Ground Terms
# A ground term has no pattern variables: it can only match the e-class that represents it.
# ==============================================================

"""
    foreach_ground_term(f, p::Pat)

Call `f` on the ground terms of pattern `p`: its largest subterms without
pattern variables. The e-matcher of `p` expects their e-classes in this order.
"""
function foreach_ground_term(f::F, p::Pat) where {F}
  if p.type === PAT_VARIABLE || p.type === PAT_SEGMENT
    # Not a ground term
  elseif p.isground
    f(p)
  elseif p.type === PAT_EXPR
    for child in p.children
      foreach_ground_term(f, child)
    end
  end
  nothing
end

# ==============================================================
# Term E-Matchers
# ==============================================================

function ematch_compile!(p::Pat, state::EMatchCompilerState, addr::Int)
  if p.type === PAT_EXPR
    ematch_compile_expr!(p, state, addr)
  elseif p.type === PAT_VARIABLE
    ematch_compile_var!(p, state, addr)
  elseif p.type === PAT_LITERAL
    ematch_compile_literal!(p, state, addr)
  elseif p.type === PAT_SEGMENT
    # Segments are only valid as children of PAT_EXPR; reaching here is a bug or invalid pattern.
    push!(
      state.program,
      :(throw(DomainError($(QuoteNode(p.name)), "Segment variable ~~$(p.name) cannot appear at the root of an e-graph pattern")); return 0),
    )
  end
end

function ematch_compile_expr!(p::Pat, state::EMatchCompilerState, addr::Int)
  @assert p.type === PAT_EXPR

  if haskey(state.ground_terms_to_addr, p)
    push!(state.program, check_eq_expr(addr, state.ground_terms_to_addr[p]))
    return
  end

  if p.head isa Pat
    # Unreachable from `saturate!` and `EGraphs.ematch`, which reject the rule first
    push!(state.program, :(throw(ArgumentError($(variable_operation_message(p)))); return 0))
    return
  end

  # Route to segment variant when any immediate child is a segment variable
  if p.has_segment_children
    ematch_compile_segment_expr!(p, state, addr)
    return
  end

  c = state.memsize
  nargs = arity(p)
  memrange = c:(c + nargs - 1)
  state.memsize += nargs

  push!(state.enode_idx_addresses, addr)
  # The root is searched in every e-class that has its operation. A term below
  # the root can know some of its children already: the e-classes of variables
  # bound before, and of ground terms.
  bound = addr == state.first_nonground ? BoundChild[] : bound_children(p, state)
  push!(state.program, bind_expr(state, addr, p, memrange, bound, get(state.sibling_hints, addr, nothing)))
  for i in 1:nargs
    hint = sibling_hint(p, i, memrange)
    hint === nothing || (state.sibling_hints[memrange[i]] = hint)
  end
  # The children that are checked without trying e-nodes come first: a term
  # after them knows their e-classes. The order of the others, which is the
  # order of the matches, does not change.
  is_check(child) =
    (child.type === PAT_VARIABLE && !(child.predicate isa Base.Fix2{typeof(isa)})) ||
    child.type === PAT_LITERAL ||
    (child.type === PAT_EXPR && haskey(state.ground_terms_to_addr, child))
  for (i, child_p) in enumerate(arguments(p))
    is_check(child_p) && ematch_compile!(child_p, state, memrange[i])
  end
  for (i, child_p) in enumerate(arguments(p))
    is_check(child_p) || ematch_compile!(child_p, state, memrange[i])
  end
end


"""
Compile a PAT_EXPR that contains exactly one segment child (~~x).
Supports any mix of fixed-arity children before and after the segment.
Multiple segments within a single expression are not supported.
"""
function ematch_compile_segment_expr!(p::Pat, state::EMatchCompilerState, addr::Int)
  @assert p.type === PAT_EXPR

  # Locate the single segment child
  seg_positions = findall(c -> c.type === PAT_SEGMENT, p.children)
  if length(seg_positions) != 1
    push!(
      state.program,
      :(throw(DomainError(nothing, "E-graph matching requires exactly one segment variable per expression; got $(length($seg_positions))")); return 0),
    )
    return
  end

  seg_child_pos = only(seg_positions)   # 1-based position in p.children
  seg_pat = p.children[seg_child_pos]

  n_prefix = seg_child_pos - 1               # fixed children before segment
  n_suffix = length(p.children) - seg_child_pos  # fixed children after segment
  n_min    = n_prefix + n_suffix             # minimum e-node arity to match

  # Allocate σ addresses for fixed children (non-segment), in order
  fixed_children = [p.children[i] for i in eachindex(p.children) if i != seg_child_pos]
  n_fixed = length(fixed_children)
  c = state.memsize
  state.memsize += n_fixed
  fixed_addr_range = c:(c + n_fixed - 1)

  # Register segment patvar: mark with sentinel -2, create a unique local symbol
  seg_dbi = seg_pat.idx
  if state.patvar_to_addr[seg_dbi] == -2
    # Repeated segment variable — not yet supported
    push!(
      state.program,
      :(throw(DomainError($(QuoteNode(seg_pat.name)), "Repeated segment variable ~~$(seg_pat.name) in one e-graph pattern is not yet supported")); return 0),
    )
    return
  end
  state.patvar_to_addr[seg_dbi] = -2
  seg_offset_sym = Symbol(:seg_offset_, seg_dbi)
  state.segment_patvar_syms[seg_dbi] = seg_offset_sym

  push!(state.enode_idx_addresses, addr)

  # Emit the segment bind instruction
  push!(state.program, bind_segment_expr(state, addr, p, fixed_addr_range, seg_offset_sym, n_prefix, n_suffix, n_min))

  # Compile each fixed child at its allocated σ address
  fixed_slot = 1
  for (ci, child_p) in enumerate(p.children)
    ci == seg_child_pos && continue  # handled by bind_segment_expr
    ematch_compile!(child_p, state, fixed_addr_range[fixed_slot])
    fixed_slot += 1
  end
end


function ematch_compile_var!(p::Pat, state::EMatchCompilerState, addr::Int)
  @assert p.type === PAT_VARIABLE

  instruction = if state.patvar_to_addr[p.idx] != -1
    # Pattern variable with the same Debrujin index has appeared in the
    # pattern before this. Just check if the current e-class id matches the one
    # That was already encountered.
    check_eq_expr(addr, state.patvar_to_addr[p.idx])
  else
    # Variable has not been seen before. Store its memory address
    state.patvar_to_addr[p.idx] = addr
    # insert instruction for checking predicates or type.
    push!(state.enode_idx_addresses, addr)
    # Runtime dispatch needed
    check_var_expr(addr, p.predicate, p.idx)
  end
  push!(state.program, instruction)
end


function ematch_compile_literal!(p::Pat, state::EMatchCompilerState, addr::Int)
  @assert p.type === PAT_LITERAL
  push!(state.program, check_eq_expr(addr, state.ground_terms_to_addr[p]))
end


# ==============================================================
# Actual Instructions
# ==============================================================

"A child whose e-class is known when its parent is matched: `(position, expression of the id of the e-class, statements to run before)`."
const BoundChild = Tuple{Int,Any,Vector{Expr}}

"""
The children of `p` whose e-class is known when `p` is matched: the variables
bound before, the ground terms, and the terms made of those, which are found in
the hashcons. The id of the e-class of such a term is `0` when the e-graph does
not have the term, and `EGraphs.AMBIGUOUS_CLASS` when it has it in two e-classes.
"""
function bound_children(p::Pat, state::EMatchCompilerState)::Vector{BoundChild}
  bound = BoundChild[]
  for (i, child) in enumerate(arguments(p))
    prelude = Expr[]
    class_id = bound_class!(prelude, child, state)
    class_id === nothing || push!(bound, (i, class_id, prelude))
  end
  bound
end

function bound_class!(prelude::Vector{Expr}, p::Pat, state::EMatchCompilerState)
  if p.type === PAT_VARIABLE
    addr = state.patvar_to_addr[p.idx]
    return addr > 0 ? Symbol(:σ, addr) : nothing
  elseif haskey(state.ground_terms_to_addr, p)
    return Symbol(:σ, state.ground_terms_to_addr[p])
  elseif p.type === PAT_EXPR && !(p.head isa Pat) && !p.has_segment_children
    inner = Expr[]
    children = Any[]
    for child in arguments(p)
      class_id = bound_class!(inner, child, state)
      class_id === nothing && return nothing
      push!(children, class_id)
    end
    append!(prelude, inner)
    head_id = constant_sym!(state, p.head_slot)
    name_id = constant_sym!(state, p.name_slot)
    resolved = gensym(:resolved)
    push!(
      prelude,
      :(
        $resolved = Metatheory.EGraphs.resolve_term(
          g, ws, $(pattern_flags(p)), v_make_signature($name_id, $(arity(p))), $head_id, $name_id, $(children...),
        )
      ),
    )
    return resolved
  end
  nothing
end

"""
    sibling_hint(p::Pat, i::Int, memrange)

When child `i` of `p` is a term of variables that all appear among the children
of another child of `p`, as `~a + ~b` in `(~a + ~b) * (~b - ~a)`: the σ address
of that sibling, its pattern, and the positions of the variables in it. An
e-node that matches the child can then be found from every e-node that matches
the sibling, by looking it up in the hashcons. `nothing` otherwise.
"""
function sibling_hint(p::Pat, i::Int, memrange)
  children = arguments(p)
  child = children[i]
  is_flat(q) = q.type === PAT_EXPR && !(q.head isa Pat) && !q.has_segment_children && !q.isground
  is_flat(child) && !isempty(child.children) && all(c -> c.type === PAT_VARIABLE, child.children) || return nothing
  for (j, sibling) in enumerate(children)
    (j != i && is_flat(sibling)) || continue
    positions = [findfirst(c -> c.type === PAT_VARIABLE && c.idx == v.idx, sibling.children) for v in child.children]
    any(isnothing, positions) && continue
    return (memrange[j], sibling, Tuple(Int.(positions)))
  end
  nothing
end

"""
Bind instruction for a PAT_EXPR: try the e-nodes of the e-class in σ`addr`
that have the operation and the number of children of the pattern, one for
each time the instruction is entered. They are next to each other, because the
e-nodes of an e-class are sorted by signature.

When more is known about the term, only some of those e-nodes are tried: the
candidates (see `src/EGraphs/candidates.jl`), by increasing id, which is the
order of the e-class.

- `bound` are the children whose e-class is known when the instruction is
  entered (`bound_children`). With all of them known, the e-node is found in
  the hashcons. With some of them known, the candidates are taken from the
  parents of the first known child, when those are few.
- `hint` says that the e-node can be found from the e-nodes that match a
  sibling term (`sibling_hint`): they give the candidates when they are few.
"""
function bind_expr(state::EMatchCompilerState, addr::Int, p::Pat, memrange, bound = BoundChild[], hint = nothing)
  @assert p.type === PAT_EXPR
  head_id = constant_sym!(state, p.head_slot)
  name_id = constant_sym!(state, p.name_slot)
  enode_idx = Symbol(:enode_idx, addr)
  σ = Symbol(:σ, addr)
  flags = pattern_flags(p)

  node_matched() = quote
    # When this node does not match, backtracking tries the next one.
    v_flags(n) === $flags || @goto backtrack
    v_head(n) === $head_id || (v_head(n) === $name_id || @goto backtrack)

    # Node has matched.
    $([:($(Symbol(:σ, j)) = n[$i + $VECEXPR_META_LENGTH]) for (i, j) in enumerate(memrange)]...)
    pc += 0x0001
    @goto compute
  end

  scan = quote
    # Entering the instruction after it tried every e-node: find the first one,
    # unless the e-class has no e-node with the signature
    if $enode_idx == 1
      iszero(eclass.signature_mask & Metatheory.EGraphs.signature_bit(signature)) && @goto backtrack
      $enode_idx = Metatheory.EGraphs.first_with_signature(nodes, signature)
    end
    if $enode_idx <= length(nodes)
      n = @inbounds nodes[$enode_idx]
      if v_signature(n) === signature
        $(push_pc_expr())
        $enode_idx += 1
        $(node_matched())
      end
    end

    # No e-node is left. Restart from the first option
    $enode_idx = 1
    @goto backtrack
  end

  if isempty(bound) && hint === nothing
    return quote
      eclass = Metatheory.EGraphs.canonical_class(g, $σ)
      nodes = eclass.nodes
      signature = v_make_signature($name_id, $(arity(p)))
      $scan
    end
  end

  push!(state.candidate_addresses, addr)
  cand_pos = Symbol(:cand_pos, addr)
  cand_base = Symbol(:cand_base, addr)
  cand_end = Symbol(:cand_end, addr)

  collect_candidates = if isempty(bound)
    (sibling_addr, sibling, positions) = hint
    sibling_name = constant_sym!(state, sibling.name_slot)
    quote
      sibling_nodes = Metatheory.EGraphs.canonical_class(g, $(Symbol(:σ, sibling_addr))).nodes
      if Metatheory.EGraphs.prefer_candidates(length(sibling_nodes), length(nodes))
        $cand_base = length(cand)
        Metatheory.EGraphs.sibling_candidates!(
          cand, g, ws, $flags, signature, $head_id, $name_id, $σ,
          sibling_nodes, v_make_signature($sibling_name, $(arity(sibling))), $positions,
        )
        $cand_pos = $cand_base + 1
        $cand_end = length(cand)
      end
    end
  elseif length(bound) == arity(p)
    quote
      $(reduce(vcat, [prelude for (_, _, prelude) in bound])...)
      $cand_base = length(cand)
      if Metatheory.EGraphs.lookup_candidates!(
        cand, g, ws, $flags, signature, $head_id, $name_id, $σ, $([class_id for (_, class_id, _) in bound]...),
      )
        $cand_pos = $cand_base + 1
        $cand_end = length(cand)
      end
    end
  else
    (position, class_id, prelude) = first(bound)
    quote
      $(prelude...)
      bound_id = $class_id
      # The e-graph does not have the child: no e-node can match
      iszero(bound_id) && @goto backtrack
      if bound_id !== Metatheory.EGraphs.AMBIGUOUS_CLASS
        parents = Metatheory.EGraphs.canonical_class(g, bound_id).parents
        if Metatheory.EGraphs.prefer_candidates(length(parents), length(nodes))
          $cand_base = length(cand)
          Metatheory.EGraphs.bound_child_candidates!(cand, g, parents, signature, $position, bound_id, $σ)
          $cand_pos = $cand_base + 1
          $cand_end = length(cand)
        end
      end
    end
  end

  quote
    eclass = Metatheory.EGraphs.canonical_class(g, $σ)
    nodes = eclass.nodes
    signature = v_make_signature($name_id, $(arity(p)))
    if $enode_idx == 1 && $cand_pos == 0
      iszero(eclass.signature_mask & Metatheory.EGraphs.signature_bit(signature)) && @goto backtrack
      $collect_candidates
    end
    if $cand_pos != 0
      if $cand_pos <= $cand_end
        n = @inbounds g.nodes[cand[$cand_pos]]
        $(push_pc_expr())
        $cand_pos += 1
        $(node_matched())
      end
      # No candidate is left. Restart from the first option
      Metatheory.truncate!(cand, $cand_base)
      $cand_pos = 0
      @goto backtrack
    end
    $scan
  end
end

"""
Bind instruction for a PAT_EXPR containing one segment variable.

The children matched by the segment variable are written to the segment buffer
as `[length, e-class ids...]`, and matches refer to them by their offset.

When the instruction is entered again after backtracking, the segment it wrote
before can be dropped from the buffer only if no match was produced in the
meantime: every match produced since refers to it. `seg_offset` is the offset
of the segment written by this instruction (`typemax(UInt64)` if none) and
`seg_offset_matches` the number of matches found when it was written.

The e-nodes with the operation of the pattern are next to each other in the
e-class, by increasing number of children.
"""
function bind_segment_expr(
  state::EMatchCompilerState,
  addr::Int, p::Pat, fixed_addr_range, seg_offset_sym::Symbol,
  n_prefix::Int, n_suffix::Int, n_min::Int,
)
  head_id = constant_sym!(state, p.head_slot)
  name_id = constant_sym!(state, p.name_slot)
  seg_matches_sym = Symbol(seg_offset_sym, :_matches)
  enode_idx = Symbol(:enode_idx, addr)

  # Assignment expressions for fixed prefix children:
  #   σ[fixed_addr_range[i]] = n[VECEXPR_META_LENGTH + i]  for i in 1:n_prefix
  prefix_assigns = [
    :($(Symbol(:σ, fixed_addr_range[i])) = n[$(VECEXPR_META_LENGTH + i)])
    for i in 1:n_prefix
  ]

  # Assignment expressions for fixed suffix children (from end of e-node):
  #   σ[fixed_addr_range[n_prefix+i]] = n[length(n) - (n_suffix - i)]
  #   i=1,n_suffix=1 → n[length-0] = last child  ✓
  #   i=1,n_suffix=2 → n[length-1] = penultimate  ✓
  suffix_assigns = [
    :($(Symbol(:σ, fixed_addr_range[n_prefix + i])) = n[length(n) - $(n_suffix - i)])
    for i in 1:n_suffix
  ]

  # Segment data loop: children at positions n_prefix+1 .. arity-n_suffix (1-indexed).
  # In n those are indices VECEXPR_META_LENGTH+n_prefix+1 .. length(n)-n_suffix,
  # and n is found in n.data after position n.offset.
  seg_start_data_idx = VECEXPR_META_LENGTH + n_prefix + 1

  quote
    # Drop the segment written by the previous visit of this instruction, and the
    # segments written after it, unless a match that refers to them was produced.
    if $(seg_offset_sym) != typemax(UInt64) && $(seg_matches_sym) == n_matches
      Metatheory.truncate!(seg_buf, Int($(seg_offset_sym)))
    end

    nodes = Metatheory.EGraphs.canonical_class(g, $(Symbol(:σ, addr))).nodes
    # Entering the instruction after it tried every e-node: find the first one
    # with the operation, and enough children
    if $enode_idx == 1
      $enode_idx = Metatheory.EGraphs.first_with_signature(nodes, v_make_signature($name_id, $n_min))
    end
    if $enode_idx <= length(nodes)
      n = @inbounds nodes[$enode_idx]
      if v_signature_op(v_signature(n)) === $name_id
        $(push_pc_expr())
        $enode_idx += 1

        # Check flags, operation, and minimum required arity.
        # When this node does not match, backtracking tries the next one.
        v_flags(n) === $(pattern_flags(p)) || @goto backtrack
        v_head(n) === $head_id || (v_head(n) === $name_id || @goto backtrack)
        v_arity(n) >= $n_min || @goto backtrack

        # Assign fixed prefix children
        $(prefix_assigns...)

        # The children bound to the segment variable must satisfy its predicate
        $(check_segment_expr(p.children[n_prefix + 1].predicate, seg_start_data_idx, n_suffix))

        # Remember where the segment is, then write [seg_len, child_ids...] to the segment buffer.
        # Uses push_many! for a single unsafe_copyto! instead of per-element pushes.
        $(seg_offset_sym) = UInt64(length(seg_buf))
        $(seg_matches_sym) = n_matches
        let seg_len = v_arity(n) - $n_min
          push!(seg_buf, UInt64(seg_len))
          Metatheory.push_many!(seg_buf, n.data, n.offset + $seg_start_data_idx, n.offset + length(n) - $n_suffix)
        end

        # Assign fixed suffix children (read from end of data array)
        $(suffix_assigns...)

        pc += 0x0001
        @goto compute
      end
    end

    # All nodes exhausted: reset enode index and sentinel for clean re-entry.
    $enode_idx = 1
    $(seg_offset_sym) = typemax(UInt64)
    @goto backtrack
  end
end

"""
The check of the predicate of a segment variable bound to the children of the
e-node `n` from position `start` to the `n_suffix`-th last. A type is checked
on each child: its e-class must have a literal of the type, as for a pattern
variable. A function is called once, with the e-graph and the vector of the
e-classes of the children, which is what a dynamic rule receives for a segment
variable.
"""
function check_segment_expr(predicate, start::Int, n_suffix::Int)
  predicate === alwaystrue && return nothing
  children = :($start:(length(n) - $n_suffix))
  if predicate isa Base.Fix2{typeof(isa)}
    :(Metatheory.EGraphs.all_have_literal($predicate, g, n, $children) || @goto backtrack)
  else
    :($(predicate)(g, Metatheory.EGraphs.segment_classes(g, n, $children)) || @goto backtrack)
  end
end

function check_var_expr(::Int, ::typeof(alwaystrue), idx::Int64)
  quote
    pc += 0x0001
    @goto compute
  end
end

"""
A pattern variable with a predicate function is bound to an e-class
for which `predicate(g, eclass)` holds.
"""
function check_var_expr(addr::Int, predicate::Function, idx::Int64)
  quote
    eclass = Metatheory.EGraphs.canonical_class(g, $(Symbol(:σ, addr)))
    if ($predicate)(g, eclass)
      pc += 0x0001
      @goto compute
    end
    @goto backtrack
  end
end


"""
Generates a pattern matching expression that given a σ address `addr::Int`
and a predicate checking a type `T`, iterates an e-class stored in the e-graph `g` at ID given by
pattern-matcher local variable `σaddr`, and matches if the
e-class contains at least a literal that is of type `T`. The variable is bound
to the literal: one match is produced for each such literal in the e-class.

The literals are the first e-nodes of an e-class: their signature is `0`.
"""
function check_var_expr(addr::Int, predicate::Base.Fix2{typeof(isa),<:Type}, idx::Int64)
  enode_idx = Symbol(:enode_idx, addr)
  quote
    nodes = Metatheory.EGraphs.canonical_class(g, $(Symbol(:σ, addr))).nodes
    if $enode_idx <= length(nodes)
      n = @inbounds nodes[$enode_idx]
      if iszero(v_signature(n))
        $(push_pc_expr())
        $enode_idx += 1

        if !v_isexpr(n)
          h = v_head(n)
          hn = Metatheory.EGraphs.get_constant(g, h)
          if $(predicate)(hn)
            $(Symbol(:literal_id, addr)) = h
            isliteral_bitvec = v_bitvec_set(isliteral_bitvec, $idx)
            pc += 0x0001
            @goto compute
          end
        end

        # This node did not match. Try next node; clear stale literal state for this variable.
        isliteral_bitvec = v_bitvec_clear(isliteral_bitvec, $idx)
        $(Symbol(:literal_id, addr)) = UInt64(0)
        @goto backtrack
      end
    end

    # Restart from first option
    isliteral_bitvec = v_bitvec_clear(isliteral_bitvec, $idx)
    $(Symbol(:literal_id, addr)) = UInt64(0)
    $enode_idx = 1
    @goto backtrack
  end
end


"""
Constructs an e-matcher instruction `Expr` that checks if 2 e-class IDs
contained in memory addresses `addr_a` and `addr_b` are equal,
backtracks otherwise.
"""
function check_eq_expr(addr_a::Int, addr_b::Int)
  quote
    if $(Symbol(:σ, addr_a)) == $(Symbol(:σ, addr_b))
      pc += 0x0001
      @goto compute
    else
      @goto backtrack
    end
  end
end

"""
Yield instruction: append one match record to the match buffer.

Record layout (N = number of patvars):
  [root_id, signed_rule_idx, isliteral_bitvec, binding_1, ..., binding_N]

For regular patvars: binding_i = e-class ID, or the id of the constant when the variable is bound to a literal.
For segment patvars: binding_i = offset into the segment buffer where
  [seg_len, child_id_1, ..., child_id_seg_len] is stored.
"""
function yield_expr(patvar_to_addr, segment_patvar_syms::Dict{Int,Symbol}, direction::Int)
  bindings = map(enumerate(patvar_to_addr)) do (i, addr)
    if addr == -2
      # Segment patvar: the buffer offset stored in the local seg_offset symbol
      segment_patvar_syms[i]
    else
      # Regular patvar: e-class ID or the id of the literal
      :(v_bitvec_check(isliteral_bitvec, $i) ? $(Symbol(:literal_id, addr)) : $(Symbol(:σ, addr)))
    end
  end
  quote
    match_start = length(ematch_buffer)
    match = resize!(ematch_buffer, match_start + $(3 + length(bindings))).mem
    @inbounds begin
      match[match_start + 1] = root_id
      match[match_start + 2] = reinterpret(UInt64, rule_idx * $direction)
      match[match_start + 3] = isliteral_bitvec
      $([:(match[match_start + $(3 + i)] = $binding) for (i, binding) in enumerate(bindings)]...)
    end

    n_matches += 1
    n_matches >= match_limit && return n_matches
    @goto backtrack
  end
end
