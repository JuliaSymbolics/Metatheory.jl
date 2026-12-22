# Cross-engine benchmarks

Benchmarks compare equivalent rewriting tasks across Metatheory, egg and egglog.

## Language

**Portable problem**:
A ground input, ordered directed rules and an optional proof goal shared by every engine.
_Avoid_: Script, request

**Portable language**:
The typed literals and fixed-arity constructors of a portable problem. A call and an expression head with the same name are distinct constructors.
_Avoid_: Operator list

**Solve**:
A bounded attempt to extract the expected term or prove the goal. Each additional pass starts from the preceding pass's extracted term.
_Avoid_: Iteration, sample

**Two-round control**:
A proof problem that must remain unproved after one round and be proved after exactly two, without early goal stopping.
_Avoid_: Timeout, warmup
