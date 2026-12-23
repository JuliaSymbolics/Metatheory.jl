# Local comparisons and CI send the same encoded problem to Rust. The checker
# reads answers back through the problem's dictionary, never as Julia code.
hex_name(name) = bytes2hex(codeunits(String(name)))
token(op::Operator) = string(op.iscall ? 'C' : 'H', op.arity, 'x', hex_name(op.name))
token(v::Bool) = v ? "Bt" : "Bf"
token(v::Int) = replace("N$v", '-' => 'm')
token(v::Symbol) = "S" * hex_name(v)

"""
    register!(constructors, x)

Add every constructor of the term or pattern `x` to the table that decodes
answers, keyed by token. Slots are variables, not constructors.

Tokens distinguish calls from expression heads, record the exact arity and
encode names as hexadecimal UTF-8. This keeps punctuation and Unicode out of
generated identifiers. Booleans, integers and symbols have separate tags.
"""
function register!(constructors, x)
  isslot(x) && return
  c = constructor(x)
  constructors[token(c)] = c
  foreach(arg -> register!(constructors, arg), subterms(x))
end

list(syntax, x) = "(" * join([token(constructor(x)); [syntax(arg) for arg in subterms(x)]], ' ') * ")"
egg_syntax(x) = isslot(x) ? "?v$(x.idx)" : isempty(subterms(x)) ? token(constructor(x)) : list(egg_syntax, x)
# egglog needs parentheses even around a constructor without children.
egglog_syntax(x) = isslot(x) ? "v$(x.idx)" : list(egglog_syntax, x)

"""
    decode(constructors, text)

Rebuild exactly one ground Julia term from either engine's spelling. Look up
each token in `constructors` to recover leaf types and argument counts.
Reject unknown tokens, wrong arities and trailing input so a valid prefix
cannot pass as the whole answer.
"""
function decode(constructors, text)
  tokens = split(replace(text, '(' => " ( ", ')' => " ) "))
  i = 0
  next() = i < length(tokens) ? tokens[i += 1] : error("incomplete answer")
  function read_term()
    key = next()
    grouped = key == "("
    grouped && (key = next())
    op = get(constructors, key, nothing)
    isnothing(op) && error("unknown answer token $key")
    if !(op isa Operator)
      grouped && next() != ")" && error("literal with children: $key")
      return op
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
    request(job, engine)

Write the JSON sent to Rust for one job. Both egg runs read pairs of patterns.
egglog reads a datatype, a root function, named rewrites and the input.
For example, `firstof(x, y, z) --> x` as the first rule becomes:

```text
egg     (C3x66697273746f66 ?v1 ?v2 ?v3)  →  ?v1
egglog  (rewrite (C3x66697273746f66 v1 v2 v3) v1 :name "r1")
```

`C3` means a call with three arguments. The patterns, declarations and input
are generated per job; the fixed-arity Rust grammar is shared across jobs.
"""
function request(job, engine)
  (; case, backoff) = job
  input = egg_syntax(job.input)
  goal = case.kind == :proof ? egg_syntax(true) : nothing
  rules = [(egg_syntax(left), egg_syntax(right)) for (left, right) in job.rules]
  decl = IOBuffer()
  print(decl, "(datatype T")
  for (key, op) in sort!(collect(job.constructors); by = first)
    print(decl, " (", key, op isa Operator ? repeat(" T", op.arity) : "", ')')
  end
  println(decl, ")")
  println(decl, "(function BenchRoot () T :no-merge)")
  for (i, (left, right)) in enumerate(job.rules)
    println(decl, "(rewrite ", egglog_syntax(left), ' ', egglog_syntax(right), " :name \"r$i\")")
  end
  JSON.json((; engine, case.id, case.budgets, backoff, node_limit = NODE_LIMIT, input, goal, rules,
               declarations = String(take!(decl)), seed = egglog_syntax(job.input)))
end
