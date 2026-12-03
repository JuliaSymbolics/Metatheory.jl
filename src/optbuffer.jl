
"Optimized, unsafe, infinite-growing buffer backed by Memory{T} (requires Julia ≥ 1.11)."
mutable struct OptBuffer{T<:Unsigned}
  mem::Memory{T}
  i::Int
  cap::Int
end

OptBuffer{T}(cap::Int) where {T<:Unsigned} = OptBuffer{T}(Memory{T}(undef, cap), 0, cap)

"""
Make room for at least `needed` elements. The capacity at least doubles, so
that growing a buffer one element at a time copies every element a constant
number of times.
"""
@noinline function grow!(b::OptBuffer{T}, needed::Int) where {T}
  new_cap = max(2 * b.cap, needed, 16)
  new_mem = Memory{T}(undef, new_cap)
  unsafe_copyto!(new_mem, 1, b.mem, 1, min(b.i, b.cap))
  b.mem = new_mem
  b.cap = new_cap
  b
end

Base.@inline function Base.push!(b::OptBuffer{T}, el::T) where {T}
  i = b.i + 1
  i > b.cap && grow!(b, i)
  b.i = i
  @inbounds b.mem[i] = el
  b
end

Base.@inline function Base.pop!(b::OptBuffer{T})::T where {T}
  # UNSAFE: assumes b.i > 0
  val = @inbounds b.mem[b.i]
  b.i -= 1
  val
end

"""
Bulk-append `src[from:to]` into `b` via a single `unsafe_copyto!` call.
Avoids per-element push overhead for segment child copies.
"""
@inline function push_many!(b::OptBuffer{T}, src::Memory{T}, from::Int, to::Int) where {T}
  count = to - from + 1
  count <= 0 && return b
  new_i = b.i + count
  new_i > b.cap && grow!(b, new_i)
  unsafe_copyto!(b.mem, b.i + 1, src, from, count)
  b.i = new_i
  b
end

@inline Base.getindex(b::OptBuffer{T}, idx) where {T} = @inbounds b.mem[idx]
@inline Base.view(b::OptBuffer{T}, idx) where {T} = view(b.mem, idx)
Base.isempty(b::OptBuffer{T}) where {T} = b.i === 0
Base.empty!(b::OptBuffer{T}) where {T} = (b.i = 0)
"Forget every element of `b` after the first `len` ones."
@inline truncate!(b::OptBuffer, len::Int) = (b.i = len; b)
"Set the length of `b` to `len`. The elements that this adds to `b` are undefined."
@inline function Base.resize!(b::OptBuffer, len::Int)
  len > b.cap && grow!(b, len)
  b.i = len
  b
end
@inline Base.length(b::OptBuffer{T}) where {T} = b.i
Base.iterate(b::OptBuffer{T}, i = 1) where {T} = i <= b.i ? (@inbounds b.mem[i], i + 1) : nothing
