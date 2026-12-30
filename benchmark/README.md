# Benchmarks

Metatheory's e-graph engine is based on [egg](https://egraphs-good.github.io/), so we'd like to know
how it holds up against the original. The code in this folder runs the same rules on the same input
in Metatheory, egg and [egglog](https://github.com/egraphs-good/egglog), checks that they all get the
right answer, and times them. It runs on every pull request too, so we notice when a change makes
Metatheory slower.

To try it you need Julia 1.13 and Rust 1.100.0. From the root of the repository:

```sh
export RUSTUP_TOOLCHAIN=1.100.0
julia --project=benchmark -e 'using Pkg; Pkg.instantiate(); Pkg.build("RustCall")'
julia --project=benchmark benchmark/compare.jl prop_logic/demorgan
```

The first run takes a while because it has to compile egg and egglog. Then you should see something
like this:

```
prop_logic/demorgan
  MT          39.250 μs
  egg-sym     24.458 μs (0.62×)
  egg-custom  19.666 μs (0.50×)
  egglog      400.625 μs (10.21×)
```

MT is Metatheory, and the number in parentheses is how long an engine took compared to it. On this
one egg-custom needed half the time, and egglog about ten times as much.

## What the engines are doing

They all do equality saturation. When a rule matches, the engine doesn't replace the old expression
with the new one. It keeps both in an e-graph and remembers that they are equal.

Say we start from `(0 * c) + d` and have the rules `0 * a --> 0` and `0 + a --> a`. After one round the
engine knows that `0 * c` is equal to `0`. After another it knows that `0 + d` is equal to `d`. When
there is nothing left to add, it picks the smallest expression that is equal to the one we started
from, which is `d`.

```mermaid
flowchart TD
  input["New e-graph with the input"] --> round["Run one round"]
  round --> stop{{"Goal proved, nothing new,<br/>or a limit reached?"}}
  stop -- no --> round
  stop -- yes --> extract["Pick the smallest expression"]
  extract --> again{{"Goal still unproved<br/>and another try allowed?"}}
  again -- "yes, start over<br/>from that expression" --> input
  again -- no --> answer["Answer"]
```

With some rules this would go on forever, so each case in [cases.jl](src/cases.jl) says how many
rounds it gets. Two of the seven cases simplify a sum, like the example. The other five prove a
formula in logic, which means showing that it's equal to `true`. A proof can have more than one try:
`rounds = [6, 6]` means six rounds and then, if that didn't prove it, six more in a new e-graph that
starts from the smallest expression found so far.

## Getting the same problem into Rust

We write the cases in Julia. Metatheory can run them as they are, and
[translate.jl](src/translate.jl) turns them into text for the other engines.

```mermaid
flowchart TD
  case["Rules and input in Julia"]
  case --> mt["MT"]
  case --> translate["translate.jl"]
  translate --> sym["egg-sym"]
  translate --> custom["egg-custom"]
  translate --> log["egglog"]
  mt --> check["Check the answers"]
  sym --> check
  custom --> check
  log --> check
```

egg is there twice because it gives you two ways to define your operators. `egg-sym` uses the
`SymbolLang` that comes with egg, where an operator is a symbol with a list of children. `egg-custom`
uses a Rust enum with a variant for every operator, and so far it has been the faster of the two. The
enum has to exist when the Rust code is compiled, so we generate it from the operators in the case.
That's why `compare` stops to build something when you give it new ones.

If you go looking at the generated code, you'll find names like `C3x66697273746f66`. That one is a call
to `firstof` with 3 arguments. The name is in hexadecimal because Julia is happy with names that egg
and egglog can't read. The rule `firstof(x, y, z) --> x` comes out as

```
egg      (C3x66697273746f66 ?v1 ?v2 ?v3)  to  ?v1
egglog   (rewrite (C3x66697273746f66 v1 v2 v3) v1 :name "r1")
```

Rules that run Julia code are a problem, since Rust can't call them. We only handle the ones that
compute with Booleans. `(p::Bool && q::Bool) => (p && q)` turns into four rules, one for each choice of
`p` and `q`. For anything else you get an error that says which rule it was.

## What we time

One sample is a whole solve: put the input in an empty e-graph, run the rounds, pick the answer, and
start over if the case allows it. For egg and egglog the call from Julia is included. Translating,
compiling and checking the answer are not.

```mermaid
sequenceDiagram
  participant J as Julia
  participant R as egg or egglog
  J->>R: rules and input
  J->>R: solve
  R-->>J: answer
  Note over J: check it
  loop up to 101 times, for about a second
    J->>R: get ready
    Note over J,R: start the clock
    J->>R: solve
    R-->>J: done
    Note over J,R: stop the clock
  end
  J->>R: solve
  R-->>J: answer
  Note over J: check it again
```

If a check fails you get a word where the time should be. `wrong_answer` speaks for itself. `unproved`
means that a proof used up its rounds or ran out of things to try, and `node_limit` that the e-graph
went over 20,000 nodes. The checks are strict: the whole expression has to match, and `true` is not
the same as `1`. Only `basic_maths/simpl1` lets the sum come back in a different order.

## Where the comparison isn't fair

Everyone gets the same rules and the same number of rounds, but the engines still differ in ways that
show up in the times.

Metatheory evaluates the Boolean rules directly, where egg and egglog have to match the spelled-out
versions. It also checks whether the goal is proved after every 20 matches, so it can stop halfway
through a round, and the other two only look between rounds. On the other hand, egglog gets to set up
its rules before the clock starts (the "get ready" step above), and Metatheory does some of that work
on the clock, once for every new e-graph.

A rule like `(p || q) == (q || p)` works in both directions. To Metatheory that's one rule. egg and
egglog can write it as one too, but they turn it into two, so two is what we give them.

All of them ban a rule for a few rounds when it matches too often. Metatheory counts both directions of
an equality together and bans them together, the other two do it separately. Metatheory and egg count every
match, but egglog counts only the new ones and those it had held back, so a rule can be banned in one
engine and still running in another. egglog also has no limit on the number of nodes.

## Trying your own rules

Start `julia --project=benchmark` from the root of the repository and pass your rules to `compare`:

```julia
using Metatheory
include("benchmark/compare.jl")

rules = @theory x y z begin
  firstof(x, y, z) --> x
end
result = compare(rules, :(firstof(a, b, c)); expected = :a, rounds = [2])
```

If a result looks odd, `result["egg-custom"].passes` shows the answer, how many rounds it took and why
the engine stopped. All the samples are in `result["egg-custom"].trial`.

To keep a case, put its rules in [cases.jl](src/cases.jl) and add it to `CASES`. The tests and the pull
request table will pick it up from there.

```julia
Case("demo/first", rules, :(firstof(a, b, c)); expected = :a, rounds = [2])
```

If you only care about Metatheory you don't need Rust at all. In a new session:

```julia
using BenchmarkTools
include("benchmark/benchmarks.jl")
run(SUITE["solve"]["prop_logic/demorgan"])
```

## On pull requests

CI first runs the tests, which check every answer on every engine. You can run them yourself with

```sh
julia --startup-file=no --project=benchmark benchmark/test/runtests.jl
```

Then it times Metatheory with and without your change, using
[AirspeedVelocity](https://github.com/MilesCranmer/AirspeedVelocity.jl), times egg and egglog, and
posts a table as a comment. If you're working from a fork the table is in the job summary, because the
job isn't allowed to comment.

The rows that start with `solve/` are the cases above, and the rest are for Metatheory alone. `MT base`
is Metatheory without your change and `MT head` is with it. `base/head` is the first divided by the
second, so above 1 means your change made it faster. The ± only says how much the samples varied while
they were being taken. The two revisions are timed one after the other, and that alone can move the
result by more: a pull request that didn't touch `src/` once got 0.92 ± 0.03. Don't read much into
anything within 10% of 1. The numbers next to egg and egglog are relative to `MT head`. The job fails if
an answer is wrong, but never because something got slower.

You can also make the table for any two commits, here `BASE` and `HEAD`:

```sh
julia -e 'using Pkg; Pkg.add(name = "AirspeedVelocity", version = "0.6.6"); Pkg.build("AirspeedVelocity")'
mkdir -p results
~/.julia/bin/benchpkg --path=. --rev=BASE,HEAD --bench-on=HEAD --output-dir=results
julia --project=benchmark benchmark/table.jl BASE HEAD results
```
