module Schedulers

include("../docstrings.jl")

using Metatheory.Rules
using Metatheory.EGraphs
using Metatheory.Patterns

export AbstractScheduler,
  SimpleScheduler, BackoffScheduler, FreezingScheduler, cansaturate, cansearch, match_limit, inform!, setiter!

"""
Represents a rule scheduler for the equality saturation process.

In every iteration of equality saturation, and for every rule with index `i` in the theory:

1. the rule is searched only if [`cansearch`](@ref)`(s, i)`, and only in the
   e-classes for which [`cansearch`](@ref)`(s, i, eclass_id)`;
2. the search stops when it has found [`match_limit`](@ref)`(s, i)` matches;
3. [`inform!`](@ref)`(s, i, n_matches)` tells the scheduler how many matches
   were found, and the scheduler answers if they should be applied.

When an iteration changes nothing in the e-graph, [`cansaturate`](@ref)`(s)`
tells if the e-graph is saturated, or if it only looks like it because the
scheduler is holding rules back.
"""
abstract type AbstractScheduler end

"""
    cansaturate(s::AbstractScheduler)

Should return `true` if the e-graph can be said to be saturated.
It is called after an iteration that did not change the e-graph.
"""
function cansaturate end

"""
    cansearch(s::AbstractScheduler, i::Int)
    cansearch(s::AbstractScheduler, i::Int, eclass_id::Id)

Given a theory `t` and a rule `r` with index `i` in the theory,
should return `false` if the search for rule with index `i` should be skipped
for the current iteration. An extra `eclass_id::Id` arguments can be passed 
in order to filter out specific e-classes.
"""
function cansearch end

"""
    match_limit(s::AbstractScheduler, i::Int)

The number of matches of the rule with index `i` that are worth searching for
in the current iteration. The search for the rule stops when it has found this
many matches. Defaults to no limit.

A scheduler that discards the matches of a rule with more than `n` matches can
answer `n + 1`: the search of an explosive rule then stops early.
"""
function match_limit end

"""
    inform!(s::AbstractScheduler, i::Int, n_matches)
    inform!(s::AbstractScheduler, i::Int, eclass_id::Id, n_matches)


Given a theory `t` and a rule `r` with index `i` in the theory,
This function is called **after** pattern matching (searching) the e-graph,
it informs the scheduler about the number of matches of the rule, in the
current iteration. With an extra `eclass_id::Id` argument it is called for
every searched e-class, with the number of matches of the rule in the e-class.

If `inform!(s, i, n_matches)` returns `false`, the matches of the rule that were
found in the current iteration are discarded instead of being applied.
"""
function inform! end

"""
    setiter!(s::AbstractScheduler, i::Int)

Inform a scheduler about the current iteration number.
"""
function setiter! end

"""
    rebuild!(s::AbstractScheduler, g::EGraph)

Some schedulers may hold data that need to be re-canonicalized 
after an iteration of equality saturation, such as references to e-class IDs.
This is called by equality saturation after e-graph `rebuild!`
"""
function rebuild! end

# ===========================================================================
# Defaults
# ===========================================================================

@inline cansearch(::AbstractScheduler, ::Int) = true
@inline cansearch(::AbstractScheduler, ::Int, ::Id) = true
@inline match_limit(::AbstractScheduler, ::Int) = typemax(Int)
@inline inform!(::AbstractScheduler, ::Int, ::Int) = true
@inline inform!(::AbstractScheduler, ::Int, ::Id, ::Int) = nothing
@inline setiter!(::AbstractScheduler, ::Int) = nothing
@inline rebuild!(::AbstractScheduler) = nothing



# ===========================================================================
# SimpleScheduler
# ===========================================================================


"""
A simple Rewrite Scheduler that applies every rule every time
"""
struct SimpleScheduler <: AbstractScheduler end

SimpleScheduler(::EGraph, ::AbstractVector{<:RewriteRule}) = SimpleScheduler()

@inline cansaturate(s::SimpleScheduler) = true

# ===========================================================================
# BackoffScheduler
# ===========================================================================

"""
A Rewrite Scheduler that implements exponential rule backoff.
For each rewrite, there exists a configurable initial match limit.
If a rewrite search yield more than this limit, then its matches are not
applied, and we ban this rule for number of iterations, double its limit, and
double the time it will be banned next time.

This seems effective at preventing explosive rules like
associativity from taking an unfair amount of resources.

The scheduler behaves like the `BackoffScheduler` of [egg](https://egraphs-good.github.io/):
with the same theory and the same parameters, the two build the same e-graph.
The two directions of an equation (`==`) count as one rule here.
"""
Base.@kwdef mutable struct BackoffScheduler <: AbstractScheduler
  data::Vector{Tuple{Int,Int}} # TimesBanned ⊗ BannedUntil
  g::EGraph
  theory::AbstractVector{<:RewriteRule}
  curr_iter::Int = 1
  match_limit::Int = 1000
  ban_length::Int = 5
end

BackoffScheduler(g::EGraph, theory::AbstractVector{<:RewriteRule}; kwargs...) =
  BackoffScheduler(; data = fill((0, 0), length(theory)), g, theory, kwargs...)

"The number of matches above which the rule with index `rule_idx` is banned."
@inline function ban_threshold(s::BackoffScheduler, rule_idx::Int)::Int
  times_banned = first(s.data[rule_idx])
  # The limit doubles with every ban, without overflowing
  times_banned < leading_zeros(s.match_limit) - 1 ? s.match_limit << times_banned : typemax(Int) - 1
end

# A rule banned at iteration `i` for `n` iterations is searched again at iteration `i + n`
@inline cansearch(s::BackoffScheduler, rule_idx::Int)::Bool = s.curr_iter >= last(s.data[rule_idx])

# One match above the threshold is enough to know that the rule must be banned
@inline match_limit(s::BackoffScheduler, rule_idx::Int)::Int = ban_threshold(s, rule_idx) + 1

function inform!(s::BackoffScheduler, rule_idx::Int, n_matches::Int)::Bool
  n_matches > ban_threshold(s, rule_idx) || return true

  times_banned = first(s.data[rule_idx])
  ban_length = s.ban_length << min(times_banned, 32)
  s.data[rule_idx] = (times_banned + 1, s.curr_iter + ban_length)
  false
end

function setiter!(s::BackoffScheduler, curr_iter::Int)
  s.curr_iter = curr_iter
end

"""
With no banned rule the e-graph is saturated. Otherwise it is not: the bans
are shortened so that the next iteration can search the rule whose ban
finishes first, instead of waiting for it without doing anything.
"""
function cansaturate(s::BackoffScheduler)::Bool
  next_unban = typemax(Int)
  for (_, banned_until) in s.data
    banned_until > s.curr_iter && (next_unban = min(next_unban, banned_until))
  end
  next_unban == typemax(Int) && return true

  # Every ban is shortened by the same amount, as egg does
  shorten_by = next_unban - s.curr_iter
  for (rule_idx, (times_banned, banned_until)) in enumerate(s.data)
    banned_until > s.curr_iter && (s.data[rule_idx] = (times_banned, banned_until - shorten_by))
  end
  false
end


# ===========================================================================
# FreezingScheduler
# ===========================================================================

mutable struct FreezingSchedulerStat
  times_banned::Int
  banned_until::Int
  size_limit::Int
  ban_length::Int
  "The last iteration in which a rule searched the e-class"
  searched_iter::Int
end

"""
A Rewrite Scheduler that bans e-classes instead of rules: an e-class that
grows beyond a size limit is not searched for a number of iterations. Every
time an e-class is banned, its size limit and the length of its next ban grow.

The size of the e-classes that were searched is checked at the end of each
iteration: every rule searches an e-class in the iteration in which it grows
too much, whatever the order of the rules.
"""
Base.@kwdef mutable struct FreezingScheduler <: AbstractScheduler
  data::Dict{Id,FreezingSchedulerStat} = Dict{Id,FreezingSchedulerStat}()
  g::EGraph
  theory::AbstractVector{<:RewriteRule}
  curr_iter::Int = 1
  default_eclass_size_limit::Int = 10
  default_eclass_size_increment::Int = 3
  default_eclass_ban_length::Int = 3
  default_eclass_ban_increment::Int = 2
end

FreezingScheduler(g::EGraph, theory::AbstractVector{<:RewriteRule}; kwargs...) = FreezingScheduler(; g, theory, kwargs...)

@inline cansearch(s::FreezingScheduler, ::Int, eclass_id::Id) = s.curr_iter > s[eclass_id].banned_until

function Base.getindex(s::FreezingScheduler, id::Id)
  haskey(s.data, id) && return s.data[id]
  nid = find(s.g, id)
  haskey(s.data, nid) && return s.data[nid]

  s.data[id] = FreezingSchedulerStat(0, 0, s.default_eclass_size_limit, s.default_eclass_ban_length, 0)
end

"""
With no banned e-class the e-graph is saturated. Otherwise it is not: the bans
are shortened so that the next iteration can search the e-class whose ban
finishes first, as [`BackoffScheduler`](@ref) does for rules.
"""
function cansaturate(s::FreezingScheduler)::Bool
  next_unban = typemax(Int)
  for stats in values(s.data)
    stats.banned_until >= s.curr_iter && (next_unban = min(next_unban, stats.banned_until))
  end
  next_unban == typemax(Int) && return true
  shorten_by = next_unban - s.curr_iter
  for stats in values(s.data)
    stats.banned_until >= s.curr_iter && (stats.banned_until -= shorten_by)
  end
  false
end

function inform!(s::FreezingScheduler, rule_idx::Int, eclass_id::Id, n_matches::Int)
  s[eclass_id].searched_iter = s.curr_iter
  nothing
end

function setiter!(s::FreezingScheduler, curr_iter::Int)
  s.curr_iter = curr_iter
end

function rebuild!(s::FreezingScheduler)
  new_data = Dict{Id,FreezingSchedulerStat}()
  for (id, stats) in s.data
    root = find(s.g, id)
    merged = get(new_data, root, nothing)
    if merged !== nothing
      # Merged e-classes: keep the latest search and the longest ban.
      stats.searched_iter = max(stats.searched_iter, merged.searched_iter)
      stats.banned_until = max(stats.banned_until, merged.banned_until)
      stats.times_banned = max(stats.times_banned, merged.times_banned)
    end
    new_data[root] = stats
  end
  s.data = new_data

  # Ban the e-classes searched in this iteration that are too large now
  for (id, stats) in s.data
    stats.searched_iter == s.curr_iter || continue
    threshold = stats.size_limit + s.default_eclass_size_increment * stats.times_banned
    if length(s.g[id]) > threshold
      ban_length = stats.ban_length + s.default_eclass_ban_increment * stats.times_banned
      stats.times_banned += 1
      stats.banned_until = s.curr_iter + ban_length
    end
  end
  true
end

end
