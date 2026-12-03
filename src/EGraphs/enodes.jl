# The e-nodes of an e-graph and the table that finds them by content.

"""
    ENodeMemory()

The memory shared by all the e-nodes of an e-graph.

E-nodes are stored one after the other in a single `Memory`, in the layout of
[`VecExpr`](@ref): adding an e-node to an e-graph allocates nothing, and the
e-nodes that were added together are next to each other.

An e-node is referred to by its id, which is the id that the e-class made for
the e-node had when it was created. `memory[id]` is the e-node, as a `VecExpr`
that is a window on the shared memory and not a copy. E-nodes are never
removed.

An e-node that becomes equal to another e-node, when the e-classes of their
children are merged, is a duplicate: the other e-node takes its place in the
hashcons and in its e-class. `duplicates` has one bit for every e-node that
says so. It is not kept in the e-node, whose words are the term and the hash
of the term, and can be read and written through any `VecExpr` on them.
"""
mutable struct ENodeMemory
  words::Memory{Id}
  "The e-node with id `id` is `words[(offsets[id] + 1):offsets[id + 1]]`."
  const offsets::Vector{Int}
  "By e-node id: was the e-node found equal to another e-node, which took its place?"
  const duplicates::BitVector
end

ENodeMemory() = ENodeMemory(Memory{Id}(undef, 256), Int[0], BitVector())

"The number of e-nodes."
Base.length(memory::ENodeMemory) = length(memory.offsets) - 1

@inline function Base.getindex(memory::ENodeMemory, id::Id)::VecExpr
  offsets = memory.offsets
  @boundscheck 0 < id < length(offsets) || throw(BoundsError(memory, id))
  offset = @inbounds offsets[id]
  VecExpr(memory.words, offset, @inbounds(offsets[id + 1]) - offset)
end

"Make room in the shared memory for `needed` words of e-nodes."
@noinline function reserve!(memory::ENodeMemory, needed::Int)
  used = @inbounds memory.offsets[end]
  words = Memory{Id}(undef, max(2 * length(memory.words), needed))
  unsafe_copyto!(words, 1, memory.words, 1, used)
  memory.words = words
  memory
end

"Append a copy of `n` to the shared memory. Returns the id of the new e-node."
function Base.push!(memory::ENodeMemory, n::VecExpr)::Id
  offsets = memory.offsets
  used = @inbounds offsets[end]
  needed = used + length(n)
  needed > length(memory.words) && reserve!(memory, needed)
  unsafe_copyto!(memory.words, used + 1, n.data, n.offset + 1, length(n))
  push!(offsets, needed)
  push!(memory.duplicates, false)
  Id(length(offsets) - 1)
end

"""
    tail_node!(memory::ENodeMemory, flags::Id, signature::Id, head::Id, arity::Int)::VecExpr

An e-node with the given flags, signature and head, and room for `arity`
children that the caller fills in, written just after the e-nodes in the shared
memory. It is not an e-node of the memory yet: [`push_tail!`](@ref) makes it one
without copying it. It is valid until the next call.
"""
@inline function tail_node!(memory::ENodeMemory, flags::Id, signature::Id, head::Id, arity::Int)::VecExpr
  used = @inbounds memory.offsets[end]
  len = VECEXPR_META_LENGTH + arity
  used + len > length(memory.words) && reserve!(memory, used + len)
  words = memory.words
  @inbounds begin
    words[used + 1] = Id(0) # no hash yet
    words[used + 2] = flags
    words[used + 3] = signature
    words[used + 4] = head
  end
  VecExpr(words, used, len)
end

"Make `n`, written by [`tail_node!`](@ref), the next e-node of the memory. Returns its id."
@inline function push_tail!(memory::ENodeMemory, n::VecExpr)::Id
  offsets = memory.offsets
  push!(offsets, n.offset + n.len)
  push!(memory.duplicates, false)
  Id(length(offsets) - 1)
end

"Was e-node `id` found equal to another e-node of the e-graph, which took its place?"
@inline isduplicate(memory::ENodeMemory, id::Id)::Bool = memory.duplicates[id]

"""
    ClassNodes

The e-nodes of an e-class, as a read-only vector of [`VecExpr`](@ref).
`ids` are the ids of the e-nodes in the memory shared by the e-nodes of the e-graph.
"""
struct ClassNodes <: AbstractVector{VecExpr}
  memory::ENodeMemory
  ids::Vector{Id}
end

Base.size(nodes::ClassNodes) = size(nodes.ids)
Base.IndexStyle(::Type{ClassNodes}) = IndexLinear()
Base.@propagate_inbounds Base.getindex(nodes::ClassNodes, i::Int) = nodes.memory[nodes.ids[i]]

"""
    first_with_signature(nodes::ClassNodes, signature::Id)::Int

The index of the first e-node of an e-class whose signature is not less than
`signature`, or `length(nodes) + 1` if there is none. The e-nodes of the
e-classes of a rebuilt e-graph are sorted by signature: literals first, then
the e-nodes with the same operation next to each other, by number of children.
"""
@inline function first_with_signature(nodes::ClassNodes, signature::Id)::Int
  memory = nodes.memory
  ids = nodes.ids
  lo = 1
  hi = length(ids) + 1
  @inbounds while lo < hi
    mid = (lo + hi) >>> 1
    if v_signature(memory[ids[mid]]) < signature
      lo = mid + 1
    else
      hi = mid
    end
  end
  lo
end

const HASHCONS_ID_BITS = 32
const HASHCONS_ID_MASK = (Id(1) << HASHCONS_ID_BITS) - Id(1)

"""
    Hashcons()

Finds the e-node of an e-graph that is equal to a given e-node, if any: it is
what makes an e-graph hold every e-node once.

The table uses open addressing with linear probing. A slot holds the id of an
e-node in its low $HASHCONS_ID_BITS bits and the low bits of the hash of the e-node in the
others, so that e-nodes with different hashes are told apart, and the table is
resized, without reading the e-nodes. A slot that is `0` is free.
"""
mutable struct Hashcons
  slots::Memory{UInt64}
  count::Int
end

Hashcons() = Hashcons(fill!(Memory{UInt64}(undef, 256), 0), 0)

"The number of e-nodes in the hashcons."
Base.length(memo::Hashcons) = memo.count

@inline hashcons_slot(hash::Id, id::Id)::UInt64 = (hash << HASHCONS_ID_BITS) | id
"The index where the search of a slot starts. `mask` is the number of slots minus one."
@inline hashcons_home(slot::UInt64, mask::Int)::Int = ((slot >> HASHCONS_ID_BITS) % Int) & mask

"""
    probe(memo::Hashcons, nodes::ENodeMemory, n::VecExpr, hash::Id)::Tuple{Id,Int}

Search the e-node equal to `n`, whose hash is `hash`. Returns its id and the
index of its slot. If there is no such e-node, the id is `0` and the index is
the one of the free slot where `n` belongs.
"""
@inline function probe(memo::Hashcons, nodes::ENodeMemory, n::VecExpr, hash::Id)::Tuple{Id,Int}
  slots = memo.slots
  mask = length(slots) - 1
  tag = hash << HASHCONS_ID_BITS
  i = hashcons_home(tag, mask)
  @inbounds while true
    slot = slots[i + 1]
    iszero(slot) && return (Id(0), i)
    if slot & ~HASHCONS_ID_MASK == tag
      id = slot & HASHCONS_ID_MASK
      nodes[id] == n && return (id, i)
    end
    i = (i + 1) & mask
  end
end

"""
Put e-node `id`, whose hash is `hash`, in the free slot at index `i`, which is
where [`probe`](@ref) did not find it.
"""
@inline function fill_slot!(memo::Hashcons, i::Int, hash::Id, id::Id)
  id <= HASHCONS_ID_MASK || error("an e-graph cannot have more than $HASHCONS_ID_MASK e-nodes")
  @inbounds memo.slots[i + 1] = hashcons_slot(hash, id)
  memo.count += 1
  2 * memo.count > length(memo.slots) && grow!(memo)
  memo
end

@noinline function grow!(memo::Hashcons)
  old_slots = memo.slots
  slots = fill!(Memory{UInt64}(undef, 2 * length(old_slots)), 0)
  mask = length(slots) - 1
  @inbounds for slot in old_slots
    iszero(slot) && continue
    i = hashcons_home(slot, mask)
    while !iszero(slots[i + 1])
      i = (i + 1) & mask
    end
    slots[i + 1] = slot
  end
  memo.slots = slots
  memo
end

"""
    delete!(memo::Hashcons, hash::Id, id::Id)

Remove e-node `id`, whose hash is `hash`, from the hashcons. The slots that
follow it are moved back, so that no search stops at the slot that becomes free
before reaching them.
"""
function Base.delete!(memo::Hashcons, hash::Id, id::Id)
  slots = memo.slots
  mask = length(slots) - 1
  target = hashcons_slot(hash, id)
  i = hashcons_home(target, mask)
  @inbounds begin
    while slots[i + 1] != target
      iszero(slots[i + 1]) && return memo
      i = (i + 1) & mask
    end
    j = i
    while true
      j = (j + 1) & mask
      slot = slots[j + 1]
      iszero(slot) && break
      # The slot at `j` can move to `i` if `i` is between its home and `j`
      if ((j - hashcons_home(slot, mask)) & mask) >= ((j - i) & mask)
        slots[i + 1] = slot
        i = j
      end
    end
    slots[i + 1] = 0
  end
  memo.count -= 1
  memo
end
