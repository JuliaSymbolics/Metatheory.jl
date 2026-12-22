# Local comparisons and CI send the same encoded problem to Rust. The checker
# reads answers back through the problem's dictionary, never as Julia code.
hex_name(name) = bytes2hex(codeunits(String(name)))
token(op::Operator) = string(op.iscall ? 'C' : 'H', op.arity, 'x', hex_name(op.name))
function token(x::Literal)
  v = x.value
  v isa Bool && return v ? "Bt" : "Bf"
  v isa Int && return replace("N$v", '-' => 'm')
  "S" * hex_name(v)
end

"""
    infer_constructors(input, goal, rules)

Collect the constructors needed to represent the input, optional goal and
both sides of every rule, including operators that appear only in answers.
Slots are variables, not constructors.

Tokens distinguish calls from expression heads, record the exact arity and
encode names as hexadecimal UTF-8. This keeps punctuation and Unicode out of
generated identifiers. Booleans, integers and symbols have separate tags.
"""
function infer_constructors(input, goal, rules)
  table = Dict{String,Union{Operator,Literal}}()
  function visit(x)
    x isa Slot && return
    constructor = x isa Application ? x.op : x
    table[token(constructor)] = constructor
    x isa Application && foreach(visit, x.args)
  end
  visit(input)
  isnothing(goal) || visit(goal)
  for rule in rules
    visit(rule.left)
    visit(rule.right)
  end
  table
end

"""
    render(x::PortableTerm, log = false)

Write a term in egg syntax, or egglog syntax when `log` is true. `Slot(1)`
prints as `?v1` for egg and `v1` for egglog. Egglog requires parentheses even
for constructors with no children: `Literal(true)` prints as `(Bt)` rather
than `Bt`.
"""
function render(x::PortableTerm, log = false)
  x isa Slot && return string(log ? "v" : "?v", x.index)
  key = token(x isa Application ? x.op : x)
  if x isa Literal || isempty(x.args)
    return log ? "($key)" : key
  end
  "($key " * join((render(arg, log) for arg in x.args), ' ') * ")"
end

"""
    decode(problem, text)

Rebuild exactly one ground Julia term from either engine's spelling. Look up
each token in `problem.constructors` to recover leaf types and argument counts.
Reject unknown tokens, wrong arities and trailing input so a valid prefix
cannot pass as the whole answer.
"""
function decode(problem, text)
  tokens = split(replace(text, '(' => " ( ", ')' => " ) "))
  i = 0
  next() = i < length(tokens) ? tokens[i += 1] : error("incomplete answer")
  function read_term()
    key = next()
    grouped = key == "("
    grouped && (key = next())
    op = get(problem.constructors, key, nothing)
    isnothing(op) && error("unknown answer token $key")
    if op isa Literal
      grouped && next() != ")" && error("literal with children: $key")
      return op.value
    end
    grouped || op.arity == 0 || error("missing arguments for $key")
    args = Any[read_term() for _ in 1:op.arity]
    grouped && next() != ")" && error("wrong answer arity for $key")
    op.iscall ? Expr(:call, op.name, args...) : Expr(op.name, args...)
  end
  answer = read_term()
  i == length(tokens) || error("trailing answer tokens")
  answer
end

"""
    request(job; budgets = job.c.budgets)

Build the data sent to Rust for one job. Both egg runs get pairs of patterns.
Egglog gets a datatype, a root function, named rewrites and separate seed text.
For example, `firstof(x, y, z) --> x` as the first rule becomes:

```text
egg     (C3x66697273746f66 ?v1 ?v2 ?v3)  →  ?v1
egglog  (rewrite (C3x66697273746f66 v1 v2 v3) v1 :name "r1")
```

`C3` means a call with three arguments. The patterns, declarations and input
are generated per job; the fixed-arity Rust grammar is shared across jobs.
Override `budgets` for the one-round check of a two-round control.
"""
function request(job; budgets = job.c.budgets)
  (; c, profile, problem, backoff) = job
  input = render(problem.input)
  goal = isnothing(problem.goal) ? nothing : render(problem.goal)
  rules = [(render(r.left), render(r.right)) for r in problem.rules]
  decl = IOBuffer()
  print(decl, "(datatype T")
  for (key, op) in sort!(collect(problem.constructors); by = first)
    print(decl, " (", key, op isa Operator ? repeat(" T", op.arity) : "", ')')
  end
  println(decl, ")")
  println(decl, "(function BenchRoot () T :no-merge)")
  for (i, rule) in enumerate(problem.rules)
    println(decl, "(rewrite ", render(rule.left, true), ' ', render(rule.right, true), " :name \"r$i\")")
  end
  seed = "(set (BenchRoot) $(render(problem.input, true)))\n"
  isnothing(goal) || (seed *= render(problem.goal, true) * "\n")
  (; id = c.id, profile, budgets, backoff, node_limit = node_limit(profile), input, goal,
     rules, declarations = String(take!(decl)), seed)
end

"""
    portable_job(c, profile = "solve"; projection = lower(c),
                 backoff = backoff_settings(c.kind == :proof))

Pair a case and its translated rules with the JSON request used for timing
and freezing. The profile must be registered for `c`. CI can reuse the same
`projection` for both the solve and the two-round control.
"""
function portable_job(c, profile = "solve"; projection = lower(c), backoff = backoff_settings(c.kind == :proof))
  profile in c.profiles || throw(ArgumentError("$(c.id): unsupported profile $profile"))
  job = (; c, profile, projection..., backoff)
  (; job..., payload = JSON.json(request(job)))
end
