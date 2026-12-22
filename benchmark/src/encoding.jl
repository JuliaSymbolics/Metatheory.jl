# Disjoint, reversible identifiers. No Julia spelling is interpolated into code.
hex_name(name) = bytes2hex(codeunits(String(name)))
token(op::Operator) = string(op.iscall ? 'C' : 'H', op.arity, 'x', hex_name(op.name))
function token(x::Literal)
  v = x.value
  v isa Bool && return v ? "Bt" : "Bf"
  v isa Int && return replace("N$v", '-' => 'm')
  "S" * hex_name(v)
end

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

# egg prints nullaries as atoms; egglog uses (Atom) even for literals.
function render(x::PortableTerm, log = false)
  x isa Slot && return string(log ? "v" : "?v", x.index)
  key = token(x isa Application ? x.op : x)
  if x isa Literal || isempty(x.args)
    return log ? "($key)" : key
  end
  "($key " * join((render(arg, log) for arg in x.args), ' ') * ")"
end

# Read exactly one closed term against this problem's vocabulary, never Julia syntax.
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

function portable_job(c, profile = "solve"; projection = lower(c), backoff = backoff_settings(c.kind == :proof))
  profile in c.profiles || throw(ArgumentError("$(c.id): unsupported profile $profile"))
  job = (; c, profile, projection..., backoff)
  (; job..., payload = JSON.json(request(job)))
end
