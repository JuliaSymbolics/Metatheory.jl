# Compare rewrite engines

Given the same Julia rules and input, which engines find the expected answer,
and how long does each take?

## Run one case

From the repository root, with Julia 1.13 and Rust 1.100.0:

```sh
julia --project=benchmark -e 'using Pkg; Pkg.instantiate(); Pkg.build("RustCall")'
julia --project=benchmark benchmark/compare.jl prop_logic/demorgan
```

The first run can take a while to compile Julia and Rust code. The command
prints the median time per warm call. Each ratio is the
competitor's median divided by Metatheory's: **2×** means the competitor took
twice as long, so Metatheory was faster. **0.5×** means the competitor was
faster. A status instead of a time means there is no score, not a slow score.

## Follow one case

A rewrite rule describes two equivalent expressions. A **theory** is a
collection of rules. Each engine uses them to search for a small equivalent
expression or to prove that the input equals `true`.

Take `firstof(x, y, z) --> x`. The three variables are slots. Matching
`firstof(a, b, c)` fills them with `a`, `b` and `c`. The right side selects
the first slot, so we expect `a`. Julia can see that `firstof` takes three
arguments from the syntax alone. It never calls a function named `firstof`.

```mermaid
flowchart TD
  A["Julia rules and input"] --> B["Expand rules and infer operators"]
  B --> C["Compiled Julia rules"]
  B --> D["egg patterns and generated grammar"]
  B --> E["egglog declarations and input"]
  C --> F["Metatheory"]
  D --> G["egg with symbols"]
  D --> H["egg with fixed arities"]
  E --> I["Prepared egglog"]
  F --> J["Check each result before and after timing"]
  G --> J
  H --> J
  I --> J
  J -->|Pass| K["Keep trial and report median"]
  J -->|Fail| L["Show failure without a score"]
```

The [case registry](src/cases.jl) pairs a theory and input with an expected
answer and round limits. [Rule expansion](src/portable.jl) turns each equality
into two directed rules. MT evaluates Boolean folds such as
`(p::Bool && q::Bool) => (p && q)` in Julia. egg and egglog cannot, so they get
one rule for each combination of inputs, such as `true && false --> false`.
The [encoder](src/encoding.jl) infers operators and their argument counts from
the input, proof goal and both sides of every rule.

There are **four runs**. They share the problem, not necessarily the order of
search or the number of rounds:

- **MT** runs the compiled Julia rules directly. It never parses a Rust request.
- **egg-sym** stores each operator as a symbol with a list of children.
- **egg-custom** stores each operator as a Rust enum variant with a fixed
  number of children. These variants must be known at compile time. Both egg
  runs parse the same patterns with this grammar so they accept the same terms
  even though they store them differently.
- **egglog** reads text declaring the operators, rules and input. It starts
  with an empty graph whose rule queries are already prepared.

The [Julia bridge](src/RustEngines.jl) generates only the egg grammar as Rust source
in a temporary copy of the benchmark crate. RustCall supplies the Julia
bindings. The [handwritten Rust](rust/src/) runs the search, handles restarts
and extracts answers. Adding an ordinary operator needs no Rust edits.

## Try your own rule

Start `julia --project=benchmark` from the repository root. You can compare a
registered case by name or pass a theory and a quoted input directly:

```julia
using Metatheory
include("benchmark/compare.jl")

compare("prop_logic/demorgan")
rules = @theory x y z begin
  firstof(x, y, z) --> x
end
comparison = compare(rules, :(firstof(a, b, c)); expected = :a, budgets = [2])
comparison["egg-custom"].status
comparison["egg-custom"].diagnostics
comparison["egg-custom"].trial
```

Look for `"ok"`. If a check fails, `trial` is `nothing` and `diagnostics` shows
what the engine did in each pass. Type `?compare` at the Julia REPL for both forms.

To keep the case, define `rules` in [the registry](src/cases.jl) and add this
entry to the list in `portable_cases`:

```julia
problem("demo/first", rules, :(firstof(a, b, c)); expected = :a, budgets = [2],
        passes = 1, timeout = 2)
```

`passes` and `timeout` are for native regression tests only.

### Run MT only

`benchmark/benchmarks.jl` defines `SUITE`, the native MT regression suite. It
does not load Rust. In a `julia --project=benchmark` session:

```julia
using BenchmarkTools
include("benchmark/benchmarks.jl")
run(SUITE["egraph"]["constructor"])
```

## Read the result

**What counts as an answer?** With `expected = true`, the engine must prove
that the input and `true` are equivalent. Otherwise the [answer checks](src/solve.jl)
compare the expression tree, including literal types: `true` and `1` differ.
Only the registered sum `basic_maths/simpl1` allows terms to be reordered or
regrouped. The checks count tree nodes before normalizing the sum.

**How much search is allowed?** In one round an engine looks for matches,
applies rules and rebuilds the graph of equivalent expressions. `[2]` allows
one pass of at most two rounds. `[6, 6]` allows up to six rounds, then, if the
goal is still unproved, a fresh graph and up to six more rounds. The restart
uses the smallest term found in the first pass. Backoff temporarily skips a
rule with too many matches and retries it with a larger limit.

**What does one sample time?** [Each trial](src/trials.jl) measures warm calls,
one solve per sample. That includes the call from Julia into Rust where applicable,
input insertion, search, extraction and any restarts. Compilation, preparation
of the empty egglog graph and correctness checks stay outside the clock.

A failed check before or after timing leaves that run without a trial or ratio.
Local `compare` rejects unsupported inputs, such as a rule with a Julia predicate.
CI fails if an engine fails its checks. Speed alone never fails CI.

## What is not equal

The engines share a theory, an input and round limits. Some things still differ:

- **Rules.** MT evaluates Boolean folds in Julia. egg and egglog get one ground rule for each combination of inputs.
- **Goal checks.** MT checks the goal every 20 matches while it applies rules. egg and egglog check between rounds.
- **Backoff.** MT and egg count every match of a rule. egglog counts only new matches and those a ban held back.
- **Limits.** MT and egg stop at 20,000 e-nodes per pass. MT also stops at 15,000 e-classes. egglog has neither limit.
- **Timing.** egglog prepares its queries outside the clock. MT binds the theory to each new e-graph inside it.

## Run the checks

The tests check Metatheory's answer to every registered case, the encoding,
unsupported rules and wrong answers. They also build the Rust crate once, to
force bans and restarts in every engine.

```sh
julia --startup-file=no --project=benchmark benchmark/test/runtests.jl
```

## Compare two revisions

On a pull request, [AirspeedVelocity](https://github.com/MilesCranmer/AirspeedVelocity.jl)
runs the MT suite on the base and head revisions, and [`table.jl`](table.jl) puts
the Rust engines beside it in one table. Everything runs the suite of the head
revision. To do the same with two commits of your clone:

```sh
julia -e 'using Pkg; Pkg.add("AirspeedVelocity"); Pkg.build("AirspeedVelocity")'
mkdir -p results
~/.julia/bin/benchpkg --path=. --rev=BASE,HEAD --bench-on=HEAD --output-dir=results
julia --project=benchmark benchmark/table.jl BASE HEAD results
```

Replace `BASE` and `HEAD` with commit hashes. The table is also saved as
`results/body.md`. In rows that start with `solve/`, every engine gets the same
theory, input and round limits. See [What is not equal](#what-is-not-equal).
The other rows are native Metatheory regressions.

See the [project architecture](../ARCHITECTURE.md) for the rest of Metatheory.
