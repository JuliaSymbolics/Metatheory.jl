# Translate theories and terms into the syntax of egg and egglog, and answers back.

struct Operator
  name::Symbol
  arity::Int
  iscall::Bool
end

function Operator(name, args, iscall)
  name isa Symbol || throw(ArgumentError("expected a fixed symbolic operator"))
  Operator(name, length(args), iscall)
end

atom(x::Union{Bool,Int,Symbol}) = x
atom(x) = throw(ArgumentError("unsupported literal $(typeof(x))"))

isslot(_) = false
isslot(p::Pat) = p.type === PAT_VARIABLE && p.predicate === Metatheory.alwaystrue
isbool(p::Pat) = p.type === PAT_VARIABLE && p.predicate isa Metatheory.Patterns.TypePredicate && p.predicate.x === Bool

subterms(x) = isexpr(x) ? (iscall(x) ? arguments(x) : children(x)) : ()

constructor(x) = atom(x)
constructor(x::Expr) = Operator(iscall(x) ? operation(x) : head(x), subterms(x), iscall(x))
function constructor(p::Pat)
  p.type === PAT_LITERAL && return atom(p.head)
  p.type === PAT_EXPR || throw(ArgumentError("unsupported predicate or segment $(p.name)"))
  Operator(p.name, p.children, p.iscall)
end

rewrites(r::DirectedRule) = ((r.left, r.right),)
# Rust cannot call Julia, so a Boolean fold becomes one ground rule for each combination of inputs.
function rewrites(r::DynamicRule)
  all(isbool, r.left.children) || throw(ArgumentError("unsupported dynamic rule"))
  inputs = Iterators.product(map(_ -> (false, true), r.patvars)...)
  map(vec(collect(inputs))) do xs
    (Metatheory.Rules.instantiate(r.lhs_original, r.left, xs), atom(r.right_fun(nothing, nothing, xs...)))
  end
end
rewrites(r) = throw(ArgumentError("unsupported $(typeof(r))"))

# The token of an operator is `C` for a call or `H` for an expression head, its arity, then its name in hexadecimal.
hex_name(name) = bytes2hex(codeunits(String(name)))
token(op::Operator) = string(op.iscall ? 'C' : 'H', op.arity, 'x', hex_name(op.name))
token(v::Bool) = v ? "Bt" : "Bf"
token(v::Int) = replace("N$v", '-' => 'm')
token(v::Symbol) = "S" * hex_name(v)

list(syntax, x) = "(" * join([token(constructor(x)); [syntax(arg) for arg in subterms(x)]], ' ') * ")"
egg_syntax(x) = isslot(x) ? "?v$(x.idx)" : isempty(subterms(x)) ? token(constructor(x)) : list(egg_syntax, x)
# egglog needs parentheses even around a constructor without children.
egglog_syntax(x) = isslot(x) ? "v$(x.idx)" : list(egglog_syntax, x)

struct Program
  case::Case
  input::Any
  rules::Vector{Tuple{Any,Any}}
  constructors::Dict{String,Union{Operator,Bool,Int,Symbol}}   # by token
end

function Program(case::Case)
  constructors = Dict{String,Union{Operator,Bool,Int,Symbol}}()
  program = Program(case, nested(case.input), Tuple{Any,Any}[], constructors)
  for (i, rule) in enumerate(case.theory)
    explain("$(case.id) rule $i") do
      for directed in directions(rule), (left, right) in rewrites(directed)
        isslot(left) && throw(ArgumentError("ungrounded left side"))
        register!(program.constructors, left)
        register!(program.constructors, right)
        push!(program.rules, (left, right))
      end
    end
  end
  explain(() -> register!(program.constructors, program.input), "$(case.id) input")
  isproof(case) && register!(program.constructors, true)
  program
end

function explain(f, place)
  try
    f()
  catch e
    e isa ArgumentError || rethrow()
    throw(ArgumentError("$place: $(e.msg)"))
  end
end

function register!(constructors, x)
  isslot(x) && return
  c = constructor(x)
  constructors[token(c)] = c
  foreach(arg -> register!(constructors, arg), subterms(x))
end

# Look up every token of an answer in the dictionary. Never evaluate an answer.
function decode(constructors, text)
  tokens = Iterators.Stateful(eachmatch(r"[^\s()]+|[()]", text))
  next() = isempty(tokens) ? error("incomplete answer") : popfirst!(tokens).match
  function term()
    key = next()
    grouped = key == "("
    grouped && (key = next())
    op = get(constructors, key, nothing)
    isnothing(op) && error("unknown answer token $key")
    if op isa Operator
      grouped || op.arity == 0 || error("missing arguments for $key")
      args = Any[term() for _ in 1:op.arity]
      op = op.iscall ? Expr(:call, op.name, args...) : Expr(op.name, args...)
    end
    grouped && next() != ")" && error("wrong answer arity for $key")
    op
  end
  answer = term()
  isempty(tokens) || error("trailing answer tokens")
  answer
end

# The source of `language.rs`: one variant for each operator, with a fixed number of children.
function egg_language(programs)
  operators = Dict(token => op.arity for p in programs for (token, op) in p.constructors if op isa Operator)
  variants =
    [n == 0 ? "\"$token\" = $token," : "\"$token\" = $token([Id; $n])," for (token, n) in sort!(collect(operators))]
  """
  use egg::{define_language, Id, Symbol};

  define_language! {
      pub enum Custom {
          "Bt" = Bt,
          "Bf" = Bf,
          $(join(variants, "\n        "))
          Leaf(Symbol),
      }
  }
  """
end

function egglog_program(program)
  io = IOBuffer()
  println(io, "(datatype T")
  for (token, op) in sort!(collect(program.constructors); by = first)
    println(io, "  (", token, op isa Operator ? " T" ^ op.arity : "", ")")
  end
  println(io, ")\n(function BenchRoot () T :no-merge)")
  # Both directions of `a || b == b || a` are the same rule: egglog accepts it twice only under two names.
  for (i, (left, right)) in enumerate(program.rules)
    println(io, "(rewrite ", egglog_syntax(left), " ", egglog_syntax(right), " :name \"r$i\")")
  end
  String(take!(io))
end

function request(program, engine; backoff = backoff(program.case))
  (; case, input, rules) = program
  JSON.json((;
    engine,
    case.rounds,
    backoff,
    node_limit = NODE_LIMIT,
    input = egg_syntax(input),
    goal = isproof(case) ? egg_syntax(true) : nothing,
    rules = [egg_syntax.(sides) for sides in rules],
    declarations = egglog_program(program),
    seed = egglog_syntax(input),
  ))
end
