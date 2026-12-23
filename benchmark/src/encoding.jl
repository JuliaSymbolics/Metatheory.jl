# The token of an operator is `C` for a call or `H` for an expression head, its arity, then its name in hexadecimal.
hex_name(name) = bytes2hex(codeunits(String(name)))
token(op::Operator) = string(op.iscall ? 'C' : 'H', op.arity, 'x', hex_name(op.name))
token(v::Bool) = v ? "Bt" : "Bf"
token(v::Int) = replace("N$v", '-' => 'm')
token(v::Symbol) = "S" * hex_name(v)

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

# Look up every token of an answer in the dictionary. Never evaluate an answer.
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
