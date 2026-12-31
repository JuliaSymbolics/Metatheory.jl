module Syntax
using Metatheory.Patterns
using Metatheory.Rules
using Metatheory.VecExprModule
using TermInterface
using Metatheory: Metatheory

using Metatheory: alwaystrue, ematch_compile, match_compile, InvalidRuleError

export @rule
export @theory
export @slots
export @capture


function makesegment(s::Expr, pvars, mod)
  if s.head != :(::)
    throw(InvalidRuleError("a segment variable is written `~~x` or `~~x::p`, where `p` is a predicate function or a type; got `~~$s`"))
  end

  name, predicate = children(s)
  name ∉ pvars && push!(pvars, name)
  return pat_var(PAT_SEGMENT, name, -1, makepredicate(mod, predicate))
end

function makesegment(name::Symbol, pvars, mod)
  name ∉ pvars && push!(pvars, name)
  pat_var(PAT_SEGMENT, name)
end

function makevar(s::Expr, pvars, mod)
  if s.head != :(::)
    throw(InvalidRuleError("a slot variable is written `~x` or `~x::p`, where `p` is a predicate function or a type; got `~$s`"))
  end

  # TODO support anonymous functions for predicates
  name, predicate = children(s)
  name ∉ pvars && push!(pvars, name)
  return pat_var(PAT_VARIABLE, name, -1, makepredicate(mod, predicate))
end

function makepredicate(mod, predicate::Symbol)
  obj = getfield(mod, predicate)
  obj isa Type ? Base.Fix2(isa, obj) : obj
end

function makepredicate(mod, predicate::Expr)
  T = Core.eval(mod, predicate)
  T isa Type || throw(InvalidRuleError("the predicate expression `$predicate` does not evaluate to a type; got a `$(typeof(T))`"))
  Base.Fix2(isa, T)
end

function makevar(name::Symbol, pvars, mod)
  name ∉ pvars && push!(pvars, name)
  pat_var(PAT_VARIABLE, name)
end


# Make a dynamic rule right hand side
function makeconsequent(expr::Expr)
  if iscall(expr)
    op = operation(expr)
    args = arguments(expr)
    if op === :(~)
      let v = args[1]
        if v isa Symbol
          v
        elseif v isa Expr && iscall(v) && operation(v) === :(~)
          n = v.args[2]
          n isa Symbol || throw(InvalidRuleError("a segment variable is written `~~x`, where `x` is a name; got `~~$n`"))
          n
        else
          throw(InvalidRuleError("`~` must be followed by a name, as in the pattern variable `~x` or the segment variable `~~x`; got `~$v`"))
        end
      end
    else
      Expr(expr.head, makeconsequent(op), map(makeconsequent, args)...)
    end
  else
    Expr(expr.head, map(makeconsequent, children(expr))...)
  end
end

makeconsequent(x) = x
# treat as a literal
# Returns the slot spec (Symbol or x::Pred Expr) for `name`, or nothing if not a slot.
function _slot_match(name::Symbol, slots)
  for s in slots
    s === name && return s
    s isa Expr && s.head === :(::) && s.args[1] === name && return s
  end
  nothing
end

"""
Is `op`, the operation of a term, a pattern variable? It is written `~f`, or `f`
if `f` is one of the `slots` declared without `~`, with or without a predicate.
"""
function is_operation_variable(op, slots)::Bool
  iscall(op) && return operation(op) === :(~)
  name = Meta.isexpr(op, :(::), 2) ? op.args[1] : op
  name isa Symbol && !isnothing(_slot_match(name, slots))
end

function makepattern(x, pvars, slots, mod, splat = false)::Pat
  slot = x isa Symbol ? _slot_match(x, slots) : (x in slots ? x : nothing)
  if !isnothing(slot)
    splat ? makesegment(slot, pvars, mod) : makevar(slot, pvars, mod)
  elseif x isa Symbol
    pat_literal(getfield(mod, x))
  elseif x isa QuoteNode
    pat_literal(x.value)
  else
    pat_literal(x)
  end
end

function makepattern(ex::Expr, pvars, slots, mod = @__MODULE__, splat = false)::Pat
  h = head(ex)

  if iscall(ex)
    op = operation(ex)
    if is_operation_variable(op, slots)
      op = makepattern(op, pvars, slots, mod)
      op.type === PAT_SEGMENT && throw(
        InvalidRuleError(
          "the segment variable `~~$(op.name)` is the operation of a term, which is one object, not a sequence of terms: \
           write `~$(op.name)`",
        ),
      )
    end
    # Optionally quote function objects
    args = arguments(ex)
    if op === :(~) # is a variable or segment
      let v = args[1]
        if v isa Expr && iscall(v) && operation(v) === :(~)
          # matches ~~x::predicate or ~~x::predicate...
          makesegment(v.args[2], pvars, mod)
        elseif splat
          # matches ~x::predicate...
          makesegment(v, pvars, mod)
        else
          makevar(v, pvars, mod)
        end
      end
    else# Matches a term
      patargs = map(i -> makepattern(i, pvars, slots, mod), args) # recurse
      isdef = isdefined_nested(mod, op)
      op_obj = isdef ? getfield_nested(mod, op) : op

      if isdef && op isa Expr || op isa Symbol
        # Support fully qualified function symbols such as `Main.foo`
        pat_expr(iscall(ex), op_obj, op, patargs)
      else
        pat_expr(iscall(ex), op_obj, patargs)
      end
    end

  elseif h === :...
    makepattern(ex.args[1], pvars, slots, mod, true)
  elseif h == :(::) && ex.args[1] isa Symbol && !isnothing(_slot_match(ex.args[1], slots))
    splat ? makesegment(ex, pvars, mod) : makevar(ex, pvars, mod)
  elseif h === :$
    ex.args[1]
  elseif h === :block
    stmts = filter(st -> !(st isa LineNumberNode), children(ex))
    # if length(stmts) == 1
    # makepattern(only(stmts), pvars, slots, mod)
    # else
    patargs = map(i -> makepattern(i, pvars, slots, mod), stmts) # recurse
    pat_expr(false, h, patargs)
    # end
  else
    patargs = map(i -> makepattern(i, pvars, slots, mod), ex.args) # recurse
    pat_expr(false, h, patargs)
  end
end

# If it's not a symbol or expr, it's defined.
isdefined_nested(mod, ex) = true
isdefined_nested(mod, ex::Symbol) = isdefined(mod, ex)
function isdefined_nested(mod, ex::Expr)
  ex.head === :. || throw(
    InvalidRuleError("the operation `$ex` of a term is neither a name, a qualified name such as `Base.f`, nor a pattern variable"),
  )
  r_unquoted = ex.args[2]
  r = r_unquoted isa QuoteNode ? r_unquoted.value : r_unquoted
  isdefined_nested(mod, ex.args[1]) || return false

  isdefined_nested(getfield_nested(mod, ex.args[1]), r)
end

# If it's not a symbol or expr, it's defined.
getfield_nested(mod, ex) = ex
getfield_nested(mod, ex::Symbol) = getfield(mod, ex)
function getfield_nested(mod, ex::Expr)
  @assert ex.head === :.
  r_unquoted = ex.args[2]
  r = r_unquoted isa QuoteNode ? r_unquoted.value : r_unquoted
  getfield(getfield_nested(mod, ex.args[1]), r)
end

"""
    rewrite_rhs(expr::Expr)

Rewrite the `expr` by dealing with `:where` if necessary.
The `:where` is rewritten from, for example, `~x where f(~x)` to `f(~x) ? ~x : nothing`.
"""
function rewrite_rhs(ex::Expr)
  if ex.head == :where
    rhs, predicate = children(ex)
    return :($predicate ? $rhs : nothing)
  end
  ex
end
rewrite_rhs(x) = x


"""
Is `ex` a call of the macro `name` of this package, however the user wrote it:
`@rule`, `Metatheory.@rule`, or as inserted by one of the macros of this package.
"""
function is_macrocall(ex, name::Symbol)
  ex isa Expr && ex.head === :macrocall || return false
  m = ex.args[1]
  m === name && return true
  m isa GlobalRef && return m.name === name
  m isa Expr && m.head === :. && m.args[end] isa QuoteNode && m.args[end].value === name
end

function addslots(expr, slots)
  if expr isa Expr
    if expr.head === :macrocall
      if is_macrocall(expr, Symbol("@rule"))
        name = expr.args[3] isa String ? expr.args[3] : ""
        Expr(:macrocall, expr.args[1:2]..., name, slots..., expr.args[3:end]...)
      elseif any(m -> is_macrocall(expr, m), (Symbol("@capture"), Symbol("@slots"), Symbol("@theory")))
        Expr(:macrocall, expr.args[1:2]..., slots..., expr.args[3:end]...)
      else
        expr  # unknown macrocall: pass through unchanged
      end
    else
      Expr(expr.head, addslots.(expr.args, (slots,))...)
    end
  else
    expr
  end
end

"""
    @slots [SLOTS...] ex
Declare SLOTS as slot variables for all `@rule` or `@capture` invocations in the expression `ex`.
_Example:_
```julia
julia> @slots x y z a b c Chain([
    (@rule x^2 + 2x*y + y^2 => (x + y)^2),
    (@rule x^a * y^b => (x*y)^a * y^(b-a)),
    (@rule +(x...) => sum(x)),
])
```
See also: [`@rule`](@ref), [`@capture`](@ref)
"""
macro slots(args...)
  length(args) >= 1 || throw(InvalidRuleError("", __source__, "@slots requires at least one argument"))
  slots = args[1:(end - 1)]
  expr = args[end]

  return esc(addslots(expr, slots))
end


"""
    @rule [SLOTS...] LHS operator RHS

Creates a `RewriteRule` object. A rule object is callable, and takes an
expression and rewrites it if it matches the LHS pattern to the RHS pattern,
returns `nothing` otherwise. The rule language is described below.

LHS can be any possibly nested function call expression where any of the arguments can
optionally be a Slot (`~x`) or a Segment (`~x...`) (described below). The operation of a
call can be a Slot too, as in `(~f)(~x)`.

SLOTS is an optional list of symbols to be interpreted as slots or segments
directly (without using `~`).  To declare slots for several rules at once, see
the `@slots` macro.

If an expression matches LHS entirely, then it is rewritten to the pattern in
the RHS , whose local scope includes the slot matches as variables. Slot
(`~x`) and segment variables (`~~x`) on the RHS will substitute the result of the
matches found for these variables in the LHS.

**Rule operators**:
- `LHS => RHS`: create a `DynamicRule`. The RHS is *evaluated* on rewrite.
- `LHS --> RHS`: create a `DirectedRule`. The RHS is **not** evaluated but *symbolically substituted* on rewrite.
- `LHS == RHS`: create a `EqualityRule`. In e-graph rewriting, this rule behaves like `DirectedRule` but can go in both directions. Doesn't work in classical rewriting
- `LHS != RHS`: create a `UnequalRule`. Can only be used in e-graphs, and is used to eagerly stop the process of rewriting if LHS is found to be equal to RHS.

**Slot**:

A Slot variable is written as `~x` and matches a single expression. `x` is the name of the variable. If a slot appears more than once in an LHS expression then expression matched at every such location must be equal (as shown by `isequal`).

_Example:_

Simple rule to turn any `sin` into `cos`:

```julia
julia> r = @rule sin(~x) --> cos(~x)
sin(~x) --> cos(~x)

julia> r(:(sin(1+a)))
:(cos((1 + a)))
```

A rule with 2 segment variables

```julia
julia> r = @rule sin(~x + ~y) --> sin(~x)*cos(~y) + cos(~x)*sin(~y)
sin(~x + ~y) --> sin(~x) * cos(~y) + cos(~x) * sin(~y)

julia> r(:(sin(a + b)))
:(cos(a)*sin(b) + sin(a)*cos(b))
```

A rule that matches two of the same expressions:

```julia
julia> r = @rule sin(~x)^2 + cos(~x)^2 --> 1
sin(~x) ^ 2 + cos(~x) ^ 2 --> 1

julia> r(:(sin(2a)^2 + cos(2a)^2))
1

julia> r(:(sin(2a)^2 + cos(a)^2))
# nothing
```

A rule without `~`
```julia
julia> r = @slots x y z @rule x(y + z) --> x*y + x*z
(~x)(~y + ~z) --> ~x * ~y + ~x * ~z
```

**Segment**:
A Segment variable matches zero or more expressions in the function call.
Segments may be written by splatting slot variables (`~x...`).

_Example:_

```julia
julia> r = @rule f(~xs...) --> g(~xs...);
julia> r(:(f(1, 2, 3)))
:(g(1,2,3))
```

**Predicates**:

There are two kinds of predicates, namely over slot variables and over the whole rule.
For the former, predicates can be used on both `~x` and `~~x` by using the `~x::f` or `~~x::f`.
Here `f` can be any julia function. In the case of a slot the function gets a single
matched subexpression, in the case of segment, it gets an array of matched expressions.

The predicate should return `true` if the current match is acceptable, and `false`
otherwise.

```julia
julia> two_πs(x::Number) = abs(round(x/(2π)) - x/(2π)) < 10^-9
two_πs (generic function with 1 method)

julia> two_πs(x) = false
two_πs (generic function with 2 methods)

julia> r = @rule sin(~~x + ~y::two_πs + ~~z) => :(sin(\$(Expr(:call, :+, ~~x..., ~~z...))))
sin(~(~x) + ~(y::two_πs) + ~(~z)) --> sin(+(~(~x)..., ~(~z)...))

julia> r(:(sin(a+\$(3π))))

julia> r(:(sin(a+\$(6π))))
:(sin(+a))

julia> r(sin(a+6π+c))
:(sin(a + c))
```

Predicate function gets an array of values if attached to a segment variable (`~x...`).

For the predicate over the whole rule, use `@rule <LHS> => <RHS> where <predicate>`:

```
julia> predicate(x) = x === a;

julia> r = @rule ~x => ~x where f(~x);

julia> r(a)
a

julia> r(b) === nothing
true
```

Note that this is syntactic sugar and that it is the same as
`@rule ~x => f(~x) ? ~x : nothing`.

**Compatibility**:
Segment variables may still be written as (`~~x`), and on the RHS of a dynamic rule (`=>`) slot (`~x`) and segment (`~x...` or `~~x`) syntaxes will still substitute the result of the matches.
In the patterns of a rule, a variable is a slot or a segment wherever it is written, and has the predicates written on any of its occurrences, on both sides of `-->`, `==` and `!=` rules.
See also: [`@capture`](@ref), [`@slots`](@ref)
"""
macro rule(args...)
  isempty(args) && throw(InvalidRuleError("", __source__, "@rule requires at least one argument"))
  in_rule_context(args[end], __source__) do
    rule_expr(__source__, __module__, args...)
  end
end

"""
    in_rule_context(f, rule, source::LineNumberNode)

Call `f`, which defines `rule`, the expression of a rule or pattern written at
`source`. Rethrow an [`InvalidRuleError`](@ref) that `f` throws with the text of
`rule` and `source`. It is thrown after the `catch` block, so that Julia does
not show the error without them as its cause.
"""
function in_rule_context(f, rule, source::LineNumberNode)
  err = try
    return f()
  catch e
    e isa InvalidRuleError && isempty(e.rule) && isnothing(e.source) || rethrow()
    e
  end
  throw(InvalidRuleError(string(rule), source, err.msg))
end

"""
    check_matched_term(p::Pat, what::String)

Throw an [`InvalidRuleError`](@ref) if `p`, which is matched, is a segment
variable: it matches a sequence of terms, not a term. `what` names `p` in the
message.
"""
function check_matched_term(p::Pat, what::String)
  p.type === PAT_SEGMENT || return
  throw(
    InvalidRuleError(
      "$what is the segment variable `~~$(p.name)`, which matches a sequence of terms: \
       what is matched must be a term. Wrap the segment in one, as in `f(~~$(p.name))`.",
    ),
  )
end

function rule_expr(source::LineNumberNode, mod::Module, args...)
  rule_name = if args[1] isa String
    str = args[1]
    args = args[2:end]
    str
  else
    ""
  end
  isempty(args) && throw(InvalidRuleError("@rule requires a rule after its name"))

  slots = args[1:(end - 1)]
  expr = args[end]

  ex = macroexpand(mod, expr)
  op = ex isa Expr ? (iscall(ex) ? operation(ex) : head(ex)) : nothing
  op in (:(==), :(=>), :(-->), :(!=)) ||
    throw(InvalidRuleError("a rule is written `left --> right`, `left == right`, `left != right` or `left => right`"))

  l, r = iscall(ex) ? arguments(ex) : children(ex)
  pvars = Symbol[]
  lhs::Pat = makepattern(l, pvars, slots, mod)
  check_matched_term(lhs, "the left-hand side")
  ppvars = Patterns.patvars(lhs)

  @assert pvars == ppvars

  # The operators and literals of the patterns. E-graphs refer to them by position.
  constants = Any[]

  ematcher_right_expr = :nothing
  matcher_right_expr = :nothing
  inverse_left = inverse_right = pat_empty()

  rhs_pat = pat_empty()
  # TODO  have a failing function
  rhs_fun = () -> error("unreachable") # dummy function
  rhs_original = :(println("replace me"))

  if op == :(=>) # Dynamic Rule
    rhs_rewritten = rewrite_rhs(r)
    rhs_original = makeconsequent(rhs_rewritten)
    params = Expr(:tuple, :_lhs_expr, :_egraph, pvars...)
    rhs_fun = :($(esc(params)) -> $(esc(rhs_original)))
    Patterns.unify_patvars!(lhs)
  else
    rhs_pat = makepattern(r, pvars, slots, mod)
    if op == :(-->)
      unbound = setdiff(patvars(rhs_pat), ppvars)
      isempty(unbound) || throw(
        InvalidRuleError(
          "pattern variable(s) $(join(unbound, ", ")) on the right-hand side do not appear on the left-hand side. \
           To use the symbol instead of a pattern variable, quote it: `:$(first(unbound))`.",
        ),
      )
    else
      check_matched_term(rhs_pat, "the right-hand side")
      onesided = symdiff(ppvars, patvars(rhs_pat))
      isempty(onesided) || throw(
        InvalidRuleError(
          "pattern variable(s) $(join(onesided, ", ")) must appear on both sides of a `$op` rule: \
           either side can be matched, and it must bind the variables of the other side.",
        ),
      )
    end
    setdebrujin!(rhs_pat, pvars)
    rhs_original = r
    # A pattern variable has one kind and one predicate, wherever it is written.
    Patterns.unify_patvars!(lhs, rhs_pat)
    Patterns.index_constants!(rhs_pat, constants)
  end

  setdebrujin!(lhs, pvars)
  Patterns.index_constants!(lhs, constants)

  # Compute which patvars are segment variables (for apply-phase instantiation)
  seg_patvars_bv = BitVector([Patterns.is_segment_patvar(lhs, name) for name in ppvars])
  has_segs = any(seg_patvars_bv)

  # The compiled matchers are not escaped: they only refer to names of this
  # package, which must not be looked up in the module that defines the rule.
  ematcher_left_expr = ematch_compile(lhs, pvars)

  # The right-hand side is matched by `==` and `!=` rules, and by the inverse of
  # a `-->` rule. It is compiled with its pattern variables numbered by their
  # first occurrence in it, as if the rule were written swapped: `inv` then
  # makes the rule `@rule` makes from the swapped text.
  if op != :(=>) && isnothing(Metatheory.Rules.inversion_problem(lhs, rhs_pat))
    inverse_pvars = patvars(rhs_pat)
    inverse_left = Patterns.renumbered(rhs_pat, inverse_pvars)
    inverse_right = Patterns.renumbered(lhs, inverse_pvars)
    ematcher_right_expr = ematch_compile(inverse_left, inverse_pvars)
    matcher_right_expr = match_compile(inverse_left, inverse_pvars)
  end

  matcher_left_expr = match_compile(lhs, pvars)

  # FIXME => is not a function we have to use |>
  op = (op == :(=>)) ? :(|>) : op

  quote
    $(source)
    RewriteRule(;
      name = $rule_name,
      op = $op,
      left = $lhs,
      right = $rhs_pat,
      right_fun = $rhs_fun,
      patvars = $ppvars,
      ematcher_left! = $ematcher_left_expr,
      ematcher_right! = $ematcher_right_expr,
      matcher_left = $matcher_left_expr,
      matcher_right = $matcher_right_expr,
      inverse_left = $inverse_left,
      inverse_right = $inverse_right,
      lhs_original = $(QuoteNode(l)),
      rhs_original = $(QuoteNode(rhs_original)),
      has_segments = $has_segs,
      segment_patvars = $seg_patvars_bv,
      constants = $constants,
      source = $(QuoteNode(source)),
    )
  end
end


# Theories can just be vectors of rules!
"""
    @theory [SLOTS...] begin (LHS operator RHS)... end

Syntax sugar to define a vector of rules in a nice and readable way. Can use `@slots` or have the slots
as the first arguments:

```
julia> t = @theory x y z begin
    x * (y + z) --> (x * y) + (x * z)
    x + y       ==  (y + x)
    #...
end;
```

Is the same thing as writing

```
julia> v = [
    @rule x y z  x * (y + z) --> (x * y) + (x * z)
    @rule x y x + y == (y + x)
    #...
];
```
"""
macro theory(args...)
  in_rule_context("", __source__) do
    esc(_theory(args...))
  end
end

function _theory(args...)
  length(args) >= 1 || throw(InvalidRuleError("@theory requires at least one argument"))
  slots = args[1:(end - 1)]
  e = args[end]

  e isa Expr && e.head === :block ||
    throw(InvalidRuleError("the rules of a theory are written in a block: `begin left --> right; ... end`"))

  rule_macro = GlobalRef(@__MODULE__, Symbol("@rule"))
  rules = Any[]
  line = nothing
  for r in children(e)
    if r isa LineNumberNode
      line = r
    elseif is_macrocall(r, Symbol("@rule"))
      push!(rules, addslots(r, slots))
    else
      push!(rules, addslots(Expr(:macrocall, rule_macro, line, r), slots))
    end
  end
  Expr(:ref, RewriteRule, rules...)
end


"""
    @capture ex pattern
Uses a `Rule` object to capture an expression if it matches the `pattern`. Returns `true` and injects
slot variable match results into the calling scope when the `pattern` matches, otherwise returns false. The
rule language for specifying the `pattern` is the same in @capture as it is in `@rule`. Contextual matching
is not yet supported
```julia
julia> @syms a; ex = a^a;
julia> if @capture ex (~x)^(~x)
           @show x
       elseif @capture ex 2(~y)
           @show y
       end;
x = a
```
See also: [`@rule`](@ref)
"""
macro capture(args...)
  length(args) >= 2 || throw(InvalidRuleError("", __source__, "@capture requires an expression and a pattern"))
  in_rule_context(args[end], __source__) do
    capture_expr(__source__, __module__, args...)
  end
end

function capture_expr(source::LineNumberNode, mod::Module, args...)
  slots = args[1:(end - 2)]
  ex = args[end - 1]
  l = args[end]
  l = macroexpand(mod, l)

  pvars = Symbol[]
  lhs = makepattern(l, pvars, slots, mod)
  check_matched_term(lhs, "the pattern")
  bind_exprs = Expr[]

  for key in pvars
    idx = findfirst((==)(key), pvars)
    push!(bind_exprs, :($(esc(key)) = __MATCHES__[$idx]))
  end

  setdebrujin!(lhs, pvars)
  Patterns.unify_patvars!(lhs)

  matcher_left_expr = match_compile(lhs, pvars)


  ret = quote
    $(source)
    rule = DynamicRule(;
      op = (|>),
      patvars = $pvars,
      left = $lhs,
      right = $(pat_empty()),
      right_fun = (_lhs_expr, _egraph, pvars...) -> pvars,
      matcher_left = $matcher_left_expr,
      ematcher_left! = (args...) -> 0,
    )
    __MATCHES__ = rule($(esc(ex)))
    if !isnothing(__MATCHES__)
      $(bind_exprs...)
      true
    else
      false
    end
  end
  ret
end

macro match(target, rules)
  # @show target
  # println(target)
  # println(rules)
  t = _theory(:_, rules)
  quote
    $(Metatheory.Rewriters.RestartedChain)($t)($(esc(target)))
  end
end

export @match


end