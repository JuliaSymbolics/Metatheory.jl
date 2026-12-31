using TermInterface

"A term whose operation is a Julia object, not a name"
struct CallTerm
  op::Any
  args::Vector{Any}
end
call(op, args...) = CallTerm(op, collect(Any, args))
Base.:(==)(a::CallTerm, b::CallTerm) = isequal(a.op, b.op) && a.args == b.args
TermInterface.isexpr(::CallTerm) = true
TermInterface.iscall(::CallTerm) = true
TermInterface.head(t::CallTerm) = t.op
TermInterface.operation(t::CallTerm) = t.op
TermInterface.children(t::CallTerm) = t.args
TermInterface.arguments(t::CallTerm) = t.args
TermInterface.maketerm(::Type{CallTerm}, op, args, metadata) = CallTerm(op, collect(Any, args))
