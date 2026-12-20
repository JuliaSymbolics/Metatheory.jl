using JSON, SHA
include("native.jl")

const OPERATORS = Dict((:-, 1) => "Neg", (:inv, 1) => "Inv", (:!, 1) => "Not",
  (:-, 2) => "Sub", (:+, 2) => "Add", (:*, 2) => "Mul", (:^, 2) => "Pow",
  (:&&, 2) => "And", (:||, 2) => "Or", (:(==), 2) => "Eq", (:(!=), 2) => "Ne", (:⟹, 2) => "Imp")
const INVERSE = Dict(v => k for (k, v) in OPERATORS)
is_call(op) = op !== :&& && op !== :||

function node(op, args, call, log, leaves)
  op isa Symbol || throw(ArgumentError("variable operator"))
  key = get(OPERATORS, (op, length(args)), nothing)
  !isnothing(key) && call == is_call(op) || throw(ArgumentError("unknown operator or arity $op/$(length(args))"))
  "($key " * join((render(x, log, leaves) for x in args), ' ') * ")"
end

function render(x, log = false, leaves = nothing)
  if x isa Pat
    x.type === PAT_EXPR && return node(x.name, x.children, x.iscall, log, leaves)
    x.type === PAT_LITERAL && return render(x.head, log, leaves)
    x.type === PAT_VARIABLE && x.predicate === Metatheory.alwaystrue ||
      throw(ArgumentError("unsupported predicate or segment $(x.name)"))
    return (log ? "v" : "?v") * string(x.idx)
  elseif x isa Expr
    return x.head === :call ? node(x.args[1], @view(x.args[2:end]), true, log, leaves) :
                             node(x.head, x.args, false, log, leaves)
  end
  key = x isa Bool ? (x ? "Bt" : "Bf") : x isa Int ? replace("N$x", '-' => 'm') :
        x isa Symbol ? "S$x" : throw(ArgumentError("unsupported literal $x"))
  occursin(r"^[A-Za-z0-9]+\z", key) && !haskey(INVERSE, key) ||
    throw(ArgumentError("unsafe or reserved literal $key"))
  isnothing(leaves) || push!(leaves, key)
  log ? "($key)" : key
end

function decode_node(key, args)
  if haskey(INVERSE, key)
    op, n = INVERSE[key]
    length(args) == n || error("wrong answer arity")
    return is_call(op) ? Expr(:call, op, args...) : Expr(op, args...)
  end
  isempty(args) || error("leaf with children")
  key == "Bt" && return true
  key == "Bf" && return false
  startswith(key, "S") && return Symbol(key[2:end])
  startswith(key, "N") && return parse(Int, replace(key[2:end], 'm' => '-'))
  error("invalid answer token $key")
end

# Decode only the closed constructor grammar, accepting egglog's parenthesized leaves.
function decode(text)
  tokens = split(replace(text, '(' => " ( ", ')' => " ) "))
  i = 0
  next() = tokens[i += 1]
  function term()
    key = next()
    key == "(" || return decode_node(key, ())
    key = next()
    args = Any[]
    while tokens[i + 1] != ")"
      push!(args, term())
    end
    next()
    decode_node(key, args)
  end
  answer = term()
  i == length(tokens) || error("trailing answer tokens")
  answer
end

# Generate literal @rule calls at definition time, never from deserialized input.
macro truth_tables()
  tables = Expr[]
  for (op, f, n) in ((:(==), ==, 2), (:||, |, 2), (:⟹, (a,b) -> !a || b, 2), (:&&, &, 2), (:!, !, 1))
    rows = Expr[]
    for xs in Iterators.product(ntuple(_ -> (false, true), n)...)
      lhs = is_call(op) ? Expr(:call, op, xs...) : Expr(op, xs...)
      push!(rows, :(($xs, @rule $lhs --> $(f(xs...)))))
    end
    push!(tables, :($(QuoteNode(op)) => [$(rows...)]))
  end
  esc(:(Dict($(tables...))))
end
const TABLES = @truth_tables

function portable(id, theory)
  out = RewriteRule[]
  for (i, r) in enumerate(theory)
    first_new = length(out) + 1
    try
      if r isa EqualityRule
        forward = direct(r)
        push!(out, forward, inv(forward))
      elseif r isa DirectedRule
        push!(out, r)
      elseif r isa DynamicRule && any(x -> x === r, Iterators.flatten((PROP_FOLDS, CALC_FOLDS)))
        for (xs, ground) in TABLES[r.left.name]
          r.right_fun(nothing, nothing, xs...) === ground.right.head || error("fold mismatch $xs")
          push!(out, ground)
        end
      else
        throw(ArgumentError("unsupported $(typeof(r))"))
      end
      for rule in @view out[first_new:end]
        render(rule.left)
        render(rule.right)
      end
    catch e
      throw(ArgumentError("$id rule $i: $(sprint(showerror, e))"))
    end
  end
  out
end

function request(job; budgets = job.c.budgets)
  (; c, profile, rules, backoff) = job
  leaves = Set{String}()
  input = render(c.input, false, leaves)
  goal = c.kind == :proof ? render(true, false, leaves) : nothing
  pairs = [(render(r.left, false, leaves), render(r.right, false, leaves)) for r in rules]
  constructors = ["($key" * repeat(" T", n) * ")" for (key, (_, n)) in sort!(collect(INVERSE); by = first)]
  append!(constructors, ["($key)" for key in sort!(collect(leaves))])
  decl = IOBuffer()
  println(decl, "(datatype T ", join(constructors, ' '), ")")
  println(decl, "(function BenchRoot () T :no-merge)")
  for (i, rule) in enumerate(rules)
    println(decl, "(rewrite ", render(rule.left, true), ' ', render(rule.right, true), " :name \"r$i\")")
  end
  seed = "(set (BenchRoot) $(render(c.input, true)))\n" * (isnothing(goal) ? "" : "(Bt)\n")
  (; id = c.id, profile, budgets, backoff, node_limit = node_limit(profile), input, goal,
     rules = pairs, declarations = String(take!(decl)), seed)
end

function portable_job(c, rules, profile; backoff = backoff_settings(c.kind == :proof))
  job = (; c, profile, rules, backoff)
  (; job..., payload = JSON.json(request(job)))
end

function tree_cost(x)
  x isa Expr || return 1
  cost = 1
  for i in (x.head === :call ? 2 : 1):length(x.args)
    cost += tree_cost(x.args[i])
  end
  cost
end

function oracle(c, answer, cost, proved)
  cost == tree_cost(answer) || return false
  c.kind == :proof && return proved === true && answer === true && cost == 1
  proved === false || return false
  c.oracle === :a && return answer === :a && cost == 1
  leaves = Symbol[]
  function sums(x)
    x isa Symbol && return (push!(leaves, x); true)
    x isa Expr && x.head === :call && length(x.args) == 3 && x.args[1] === :+ &&
      sums(x.args[2]) && sums(x.args[3])
  end
  cost == 5 && sums(answer) && sort!(leaves) == [:a, :b, :d]
end

sha(data) = bytes2hex(sha256(data))
function source_identity()
  paths = [joinpath(@__DIR__, name) for name in ("benchmarks.jl", "native.jl", "cases.jl", "compare.jl",
    "solve.jl", "bindings.jl", "Project.toml", "Manifest.toml", "rust/Cargo.toml", "rust/Cargo.lock",
    "rust/src/lib.rs", "rust/src/egg.rs", "rust/src/egglog.rs")]
  append!(paths, example.(EXAMPLES))
  [(relpath(p, @__DIR__), sha(read(p))) for p in paths]
end

function workload(inputs)
  records = cases(inputs)
  jobs = []
  for c in records
    isempty(c.budgets) && continue
    rules = try
      portable(c.id, c.theory)
    catch e
      e isa ArgumentError || rethrow()
      for profile in profiles(c)
        payload = JSON.json((; id = c.id, profile, unsupported = e.msg))
        push!(jobs, (; c, profile, rules = nothing, payload))
      end
      continue
    end
    for profile in profiles(c)
      push!(jobs, portable_job(c, rules, profile))
    end
  end
  sources = source_identity()
  native = [(c.id, c.kind, c.passes, c.timeout, c.kind == :rewrite ? inputs.prove1 : string(c.oracle)) for c in records]
  digest = sha(JSON.json((; sources, inputs, native, requests = [j.payload for j in jobs])))
  (; records, jobs, sources, digest)
end
