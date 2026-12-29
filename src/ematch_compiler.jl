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
  For each pattern variable, is it bound by the operation of an e-node? It is
  then bound to a constant, in the `literal_id` of its address: the σ variable
  at this address is not an e-class.
  """
  bound_by_operation::BitVector = BitVector()
end

"The flags of the e-nodes that pattern `p` can match."
pattern_flags(p::Pat)::Id = Id(VECEXPR_FLAG_ISTREE) | (p.iscall ? Id(VECEXPR_FLAG_ISCALL) : Id(0))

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
    ematch_compile(p::Pat, pvars)

Compile pattern `p` to the definition of a function, the e-matcher of the pattern:

    ematcher(g::EGraph, rule_idx::Int, root_id::Id, ws::Workspace)::Int

It searches the e-class `root_id` of `g` for the pattern and returns the number
of matches, appending one record per match to `ws.matches`. It returns as soon
as `ws.limit` matches were found. A record holds `rule_idx` as it is given: its
sign tells which side of the rule was matched, positive for the left-hand side
and negative for the right-hand side.

The e-graph must be rebuilt, and `root_id` the id of one of its e-classes: an
e-matcher relies on the e-nodes being canonical and sorted by signature. All
scratch memory is taken from `ws`, where `ws.constants` must hold the ids, in
`g`, of the constants of the rule and `ws.ground_ids` the e-classes of the
ground terms of the pattern (see `EGraphs.lookup_ground_terms!`).

The constants of `p` must have been indexed with `Patterns.index_constants!`,
and its pattern variables unified with `Patterns.unify_patvars!`.
"""
function ematch_compile(p, pvars)
  # Create the compiler state with the right number of pattern variables
  state = EMatchCompilerState(; patvar_to_addr = fill(-1, length(pvars)), bound_by_operation = falses(length(pvars)))

  # The e-classes of the ground terms are found before the e-matcher is called.
  # They are the first σ variables.
  foreach_ground_term(p) do term
    state.ground_terms_to_addr[term] = state.memsize
    state.memsize += 1
  end

  state.first_nonground = state.memsize
  state.memsize += 1

  ematch_compile!(p, state, state.first_nonground)

  push!(state.program, yield_expr(state.patvar_to_addr, state.segment_patvar_syms))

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
# A ground term has no pattern variables, and is looked up once: it can only match the e-class that represents it.
# ==============================================================

"""
    foreach_ground_term(f, p::Pat)

Call `f` on the ground terms of pattern `p`: its largest subterms that are
looked up instead of matched (see `isground` in `Pat`). The e-matcher of `p`
expects their e-classes in this order.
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
  push!(state.program, bind_expr(state, addr, p, memrange))
  for (i, child_p) in enumerate(arguments(p))
    ematch_compile!(child_p, state, memrange[i])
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

  instruction = if state.bound_by_operation[p.idx]
    # The variable is bound to a constant: the e-class must have it as a literal
    check_literal_expr(addr, state.patvar_to_addr[p.idx])
  elseif state.patvar_to_addr[p.idx] != -1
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
    # An operation is a constant: the variable is bound to every literal of the
    # e-class, as if it had the type `Any`, and not to the e-class.
    predicate = p.is_operation && p.predicate === alwaystrue ? Base.Fix2(isa, Any) : p.predicate
    check_var_expr(addr, predicate, p.idx)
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

"""
    operation_exprs(state, addr, p::Pat, arity::Int, exact::Bool)

How a bind instruction finds the e-nodes of an e-class with the operation of
`p` and `arity` children, or at least `arity` if not `exact`:

- `first` sets the index of the first e-node to try when the instruction is
  entered after it tried every e-node, and skips the e-nodes that cannot match;
- `in_range` is false for e-node `n` when neither it nor the next ones can match;
- `test` is true if e-node `n` has the operation of `p`, and `arity` children if `exact`;
- `bind` binds the operation of `p` to the operation of e-node `n`, if it is a
  pattern variable that is not bound yet.

The e-nodes of an e-class are sorted by signature: those with the operation of
`p` are next to each other. They are in two places when the operation has two
signatures, for its name in the rule and for the name of the object (see
`signature_slot` in `Pat`): each place is found with a binary search. Every
e-node is tried when the operation of `p` is a pattern variable.
"""
function operation_exprs(state::EMatchCompilerState, addr::Int, p::Pat, arity::Int, exact::Bool)
  if p.head isa Pat
    (test, bind) = operation_variable_exprs(state, p.head)
    exact && (test = :(v_arity(n) === $arity && $test))
    return (; first = nothing, in_range = true, test, bind)
  end

  head_id = constant_sym!(state, p.head_slot)
  name_id = constant_sym!(state, p.name_slot)
  test = :(v_head(n) === $head_id || v_head(n) === $name_id)

  enode_idx = Symbol(:enode_idx, addr)

  if p.signature_slot != p.name_slot
    signature_id = constant_sym!(state, p.signature_slot)
    max_arity = exact ? arity : VECEXPR_MAX_ARITY
    first = quote
      (low_op, high_op) = minmax($name_id, $signature_id)
      high_signature = v_make_signature(high_op, $arity)
      $enode_idx == 1 && ($enode_idx = Metatheory.EGraphs.first_with_signature(nodes, v_make_signature(low_op, $arity)))
      # After the e-nodes with the lower signature, go to those with the higher one
      if $enode_idx <= length(nodes) &&
         v_make_signature(low_op, $max_arity) < v_signature(@inbounds nodes[$enode_idx]) < high_signature
        $enode_idx = Metatheory.EGraphs.first_with_signature(nodes, high_signature)
      end
    end
    in_range = :(v_signature(n) <= v_make_signature(high_op, $max_arity))
    return (; first, in_range, test, bind = nothing)
  end

  first = quote
    signature = v_make_signature($name_id, $arity)
    $enode_idx == 1 && ($enode_idx = Metatheory.EGraphs.first_with_signature(nodes, signature))
  end
  in_range = exact ? :(v_signature(n) === signature) : :(v_signature_op(v_signature(n)) === $name_id)
  (; first, in_range, test, bind = nothing)
end

"The `test` and `bind` of [`operation_exprs`](@ref) for the pattern variable `patvar`."
function operation_variable_exprs(state::EMatchCompilerState, patvar::Pat)
  idx = patvar.idx
  addr = state.patvar_to_addr[idx]
  addr == -1 || return (:(v_head(n) === $(Symbol(:literal_id, addr))), nothing)

  addr = state.patvar_to_addr[idx] = state.memsize
  state.memsize += 1
  state.bound_by_operation[idx] = true
  # `saturate!` and `EGraphs.ematch` reject a predicate function: this is a type
  test = patvar.predicate === alwaystrue || :($(patvar.predicate)(Metatheory.EGraphs.get_constant(g, v_head(n))))
  bind = quote
    $(Symbol(:literal_id, addr)) = v_head(n)
    isliteral_bitvec = v_bitvec_set(isliteral_bitvec, $idx)
  end
  (test, bind)
end

"""
Bind instruction for a PAT_EXPR: try the e-nodes of the e-class in σ`addr`
that have the operation and the number of children of the pattern, one for
each time the instruction is entered.
"""
function bind_expr(state::EMatchCompilerState, addr::Int, p::Pat, memrange)
  @assert p.type === PAT_EXPR
  op = operation_exprs(state, addr, p, arity(p), true)
  enode_idx = Symbol(:enode_idx, addr)
  quote
    nodes = Metatheory.EGraphs.canonical_class(g, $(Symbol(:σ, addr))).nodes
    $(op.first)
    if $enode_idx <= length(nodes)
      n = @inbounds nodes[$enode_idx]
      if $(op.in_range)
        $(push_pc_expr())
        $enode_idx += 1

        # When this node does not match, backtracking tries the next one.
        v_flags(n) === $(pattern_flags(p)) || @goto backtrack
        $(op.test) || @goto backtrack

        # Node has matched.
        $(op.bind)
        $([:($(Symbol(:σ, j)) = n[$i + $VECEXPR_META_LENGTH]) for (i, j) in enumerate(memrange)]...)
        pc += 0x0001
        @goto compute
      end
    end

    # No e-node is left. Restart from the first option
    $enode_idx = 1
    @goto backtrack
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
"""
function bind_segment_expr(
  state::EMatchCompilerState,
  addr::Int, p::Pat, fixed_addr_range, seg_offset_sym::Symbol,
  n_prefix::Int, n_suffix::Int, n_min::Int,
)
  op = operation_exprs(state, addr, p, n_min, false)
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
    $(op.first)
    if $enode_idx <= length(nodes)
      n = @inbounds nodes[$enode_idx]
      if $(op.in_range)
        $(push_pc_expr())
        $enode_idx += 1

        # Check flags, operation, and minimum required arity.
        # When this node does not match, backtracking tries the next one.
        v_flags(n) === $(pattern_flags(p)) || @goto backtrack
        $(op.test) || @goto backtrack
        v_arity(n) >= $n_min || @goto backtrack
        $(op.bind)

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
Checks that the e-class in σ`addr` has, as a literal, the constant that a
pattern variable was bound to at address `operation_addr`, by the operation of
an e-node.
"""
function check_literal_expr(addr::Int, operation_addr::Int)
  quote
    if Metatheory.EGraphs.has_literal(g, $(Symbol(:σ, addr)), $(Symbol(:literal_id, operation_addr)))
      pc += 0x0001
      @goto compute
    end
    @goto backtrack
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
function yield_expr(patvar_to_addr, segment_patvar_syms::Dict{Int,Symbol})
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
      match[match_start + 2] = reinterpret(UInt64, rule_idx)
      match[match_start + 3] = isliteral_bitvec
      $([:(match[match_start + $(3 + i)] = $binding) for (i, binding) in enumerate(bindings)]...)
    end

    n_matches += 1
    n_matches >= match_limit && return n_matches
    @goto backtrack
  end
end
