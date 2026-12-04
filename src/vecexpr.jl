module VecExprModule

export Id,
  VecExpr,
  VECEXPR_FLAG_ISTREE,
  VECEXPR_FLAG_ISCALL,
  VECEXPR_META_LENGTH,
  VECEXPR_MAX_ARITY,
  v_new,
  v_flags,
  v_unset_flags!,
  v_check_flags,
  v_set_flag!,
  v_isexpr,
  v_iscall,
  v_head,
  v_set_head!,
  v_children,
  v_children_range,
  v_arity,
  v_hash!,
  v_hash,
  v_unset_hash!,
  v_signature,
  v_set_signature!,
  v_make_signature,
  v_signature_op,
  v_pair,
  v_pair_first,
  v_pair_last,
  v_new_literal,
  v_bitvec_set,
  v_bitvec_check,
  v_bitvec_clear

const Id = UInt64

"""
    struct VecExpr
      data::Memory{Id}
      offset::Int
      len::Int
    end

An e-node is a sequence of `len` integers, stored in `data` after position `offset`:
* Position 1 stores the hash of the rest of the `VecExpr`.
* Position 2 stores the bit flags (`isexpr` or `iscall`).
* Position 3 stores the signature
* Position 4 stores the id, in the constants of the e-graph, of the `head` (if `isexpr`) or of the node value.
* The rest of the positions store the e-class ids of the children nodes.

A `VecExpr` does not own its memory. The e-nodes made by [`v_new`](@ref) have a
`Memory` of their own, while the e-nodes of an e-graph all share one `Memory`:
taking an e-node from an e-graph does not copy it. Use `copy` to get an e-node
that stays the same when the e-graph changes.

The bitflags `isexpr` and `iscall` corresponds to the values of `isexpr(e)::Boolean`
and `iscall(e)::Boolean` from TermInterface. For instance, for `Expr`, we have
`iscall(Expr(:call, f, args...)) = true`, `isexpr(Expr(head, args...)) = true`, but
`iscall(Expr(:=, :a, :b)) = false` and `isexpr(2) = false`.

The "signature" of an expression packs the id of its (quoted) operation
together with the number of arguments (the arity), see [`v_make_signature`](@ref)
and `addexpr!` in `src/EGraphs/egraph.jl`. Signatures are used in the
`classes_by_op` dictionary in a e-graph, so that when you are matching for
`(a + b)` you can iterate over all of the e-classes that have some e-node with
`(+, 2)` as its signature.

The signature of a constant is `0`.

The expression is represented as an array of integers to improve performance.
The hash value for the VecExpr is cached in the first position for faster lookup performance in dictionaries.
"""
struct VecExpr
  data::Memory{Id}
  offset::Int
  len::Int
end

VecExpr(data::Memory{Id}) = VecExpr(data, 0, length(data))

const VECEXPR_FLAG_ISTREE = 0x01
const VECEXPR_FLAG_ISCALL = 0x10
const VECEXPR_META_LENGTH = 4

"""Construct a new, empty `VecExpr` with `len` children."""
@inline function v_new(len::Int)::VecExpr
  m = Memory{Id}(undef, len + VECEXPR_META_LENGTH)
  m[1] = Id(0)  # hash slot — zeroed so v_hash! recomputes
  m[2] = Id(0)  # flags slot
  VecExpr(m)
end

@inline function v_new_literal(val::UInt64)::VecExpr
  m = Memory{Id}(undef, VECEXPR_META_LENGTH)
  m[1] = 0; m[2] = 0; m[3] = 0; m[4] = val
  VecExpr(m)
end

@inline Base.length(n::VecExpr) = n.len
@inline Base.firstindex(n::VecExpr) = 1
@inline Base.lastindex(n::VecExpr) = n.len

@inline function Base.getindex(n::VecExpr, i::Integer)
  @boundscheck 1 <= i <= n.len || throw(BoundsError(n, i))
  @inbounds n.data[n.offset + i]
end

@inline function Base.setindex!(n::VecExpr, val, i::Integer)
  @boundscheck 1 <= i <= n.len || throw(BoundsError(n, i))
  @inbounds n.data[n.offset + i] = val
end

@inline function Base.copy(n::VecExpr)
  m = Memory{Id}(undef, n.len)
  unsafe_copyto!(m, 1, n.data, n.offset + 1, n.len)
  VecExpr(m)
end

function Base.show(io::IO, n::VecExpr)
  print(io, "VecExpr(")
  show(io, Id[n[i] for i in 1:n.len])
  print(io, ")")
end

@inline v_flags(n::VecExpr)::Id = @inbounds n[2]
@inline v_unset_flags!(n::VecExpr) = @inbounds (n[2] = 0)
@inline v_check_flags(n::VecExpr, flag::Id)::Bool = !iszero(v_flags(n) & flag)
@inline v_set_flag!(n::VecExpr, flag)::Id = @inbounds (n[2] = n[2] | flag)

"""Returns `true` if the e-node ID points to a an expression tree."""
@inline v_isexpr(n::VecExpr)::Bool = !iszero(v_flags(n) & VECEXPR_FLAG_ISTREE)

"""Returns `true` if the e-node ID points to a function call."""
@inline v_iscall(n::VecExpr)::Bool = !iszero(v_flags(n) & VECEXPR_FLAG_ISCALL)

"""Number of children in the e-node."""
@inline v_arity(n::VecExpr)::Int = n.len - VECEXPR_META_LENGTH

"""
Compute the hash of a `VecExpr` and store it as the first element.

E-nodes are a handful of machine words, and they are hashed all the time: every
word goes through one multiplication and one shift. The hash does not depend
on the version of Julia. It is never `0`, which means that the hash of the
e-node is not known.
"""
@inline function v_hash!(n::VecExpr)::Id
  h = @inbounds n[1]
  iszero(h) || return h
  h = 0x9e3779b97f4a7c15
  @inbounds for i in 2:n.len
    h = (h ⊻ n[i]) * 0xff51afd7ed558ccd
    h ⊻= h >>> 32
  end
  h = ifelse(iszero(h), 0x0000000000000001, h)
  @inbounds n[1] = h
end

"""The hash of the e-node."""
@inline v_hash(n::VecExpr)::Id = @inbounds n[1]
Base.hash(n::VecExpr, h::UInt) = hash(v_hash(n), h) # IdKey not necessary here
function Base.:(==)(a::VecExpr, b::VecExpr)
  len = a.len
  len == b.len || return false
  # Skip position 1 (the cached hash); compare structural data directly from Memory.
  # A plain @inbounds loop beats ccall(:memcmp) for the tiny arrays (~4-8 elements)
  # typical of e-nodes, because ccall overhead dominates at that scale.
  @inbounds for i in 2:len
    a[i] == b[i] || return false
  end
  true
end

"""Set e-node hash to zero."""
@inline v_unset_hash!(n::VecExpr)::Id = @inbounds (n[1] = Id(0))

"""E-class IDs of the children of the e-node."""
@inline v_children(n::VecExpr) = @inbounds @view n.data[(n.offset + VECEXPR_META_LENGTH + 1):(n.offset + n.len)]

"""Positions of the children in the e-node: `n[i]` is a child for every `i` in `v_children_range(n)`."""
@inline v_children_range(n::VecExpr) = ((VECEXPR_META_LENGTH + 1):n.len)

@inline v_signature(n::VecExpr)::Id = @inbounds n[3]

@inline v_set_signature!(n::VecExpr, sig::Id) = @inbounds (n[3] = sig)

const VECEXPR_ARITY_BITS = 20

"The largest number of children of an e-node: the signature keeps the arity in its low `VECEXPR_ARITY_BITS` bits."
const VECEXPR_MAX_ARITY = (1 << VECEXPR_ARITY_BITS) - 1

"""
    v_make_signature(op::Id, arity::Int)

The signature of an e-node with `arity` children, whose quoted operation is the
constant with id `op` in the e-graph. Throws if `arity` is above [`VECEXPR_MAX_ARITY`](@ref).
"""
@inline function v_make_signature(op::Id, arity::Int)::Id
  arity <= VECEXPR_MAX_ARITY || error("an e-node cannot have more than $VECEXPR_MAX_ARITY children")
  (op << VECEXPR_ARITY_BITS) | (arity % Id)
end

"The id of the quoted operation in a signature made by [`v_make_signature`](@ref)."
@inline v_signature_op(sig::Id)::Id = sig >> VECEXPR_ARITY_BITS

"The constant ID of the operation of the e-node, or the e-node ."
@inline v_head(n::VecExpr)::Id = @inbounds n[VECEXPR_META_LENGTH]

"Update the E-Node operation ID."
@inline v_set_head!(n::VecExpr, h::Id) = @inbounds (n[VECEXPR_META_LENGTH] = h)

v_pair(a::UInt64, b::UInt64) = UInt128(a) << 64 | b
v_pair_first(p::UInt128)::UInt64 = UInt64(p >> 64)
v_pair_last(p::UInt128)::UInt64 = UInt64(p & 0xffffffffffffffff)

@inline v_bitvec_set(x::UInt64, n::Int) = x | UInt64(1) << (n - 1)
@inline v_bitvec_clear(x::UInt64, n::Int) = x & ~(UInt64(1) << (n - 1))
@inline v_bitvec_check(x::UInt64, n::Int) = Bool(x >> (n - 1) & UInt64(1))

end
