# Compare rewrite engines

Given the same Julia rules and input, which engines find the expected answer,
and how long does each take?

## Run one case

From the repository root, with Julia 1.13.5 and Rust 1.100.0:

```sh
julia --project=benchmark -e 'using Pkg; Pkg.instantiate(); Pkg.build("RustCall")'
julia --project=benchmark benchmark/benchmarks.jl prop_logic/demorgan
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

The [Julia bridge](src/rust.jl) generates only the egg grammar as Rust source
in a temporary copy of the benchmark crate. RustCall supplies the Julia
bindings. The [handwritten Rust](rust/src/) runs the search, handles restarts
and extracts answers. Adding an ordinary operator needs no Rust edits.

## Try your own rule

Start `julia --project=benchmark` from the repository root. You can compare a
registered case by name or pass a theory and a quoted input directly:

```julia
using Metatheory
include("benchmark/src/Benchmarks.jl")
using .Benchmarks: compare

compare("prop_logic/demorgan")
rules = @theory x y z begin
  firstof(x, y, z) --> x
end
rows = compare(rules, :(firstof(a, b, c)); expected = :a, budgets = [2])
rows["egg-custom"].status
rows["egg-custom"].diagnostics
rows["egg-custom"].trial
```

Look for `"ok"`. If a check fails, `trial` is `nothing`; inspect `diagnostics`
for the evidence. Type `?Benchmarks.compare` at the Julia REPL for both forms.

To keep the case, define `rules` in [the registry](src/cases.jl) and add this
entry to the list in `portable_cases`:

```julia
problem("demo/first", rules, :(firstof(a, b, c)); expected = :a, budgets = [2],
        passes = 1, timeout = 2)
```

`passes` and `timeout` are for native regression tests only.

### Run MT only

In a fresh `julia --project=benchmark` session, **include** the script instead
of running it as a command. This returns the native MT regression suite, also
named `SUITE`, without loading Rust bindings:

```julia
using BenchmarkTools
suite = include("benchmark/benchmarks.jl")
run(suite["egraph"]["constructor"])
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

For a two-round control, run `compare("prop_logic/demorgan"; profile="fixed-2")`.
One round must leave the goal unproved and two must prove it. This control
disables early stopping on proof.

**What does one sample time?** [Each trial](src/trials.jl) measures warm calls,
one solve per sample. That includes the call from Julia into Rust where applicable,
input insertion, search, extraction and any restarts. Compilation, preparation
of the empty egglog graph and correctness checks stay outside the clock. A cold
egglog run checks the prepared result; it is not a fifth timed row.

A failed check before or after timing leaves that run without a trial or ratio.
Local `compare` rejects unsupported inputs, such as a rule with a Julia predicate.
CI fails if an engine fails its checks. Speed alone never fails CI.

## Run the checks

The tests check Metatheory's answer to every registered case, the encoding,
unsupported rules and wrong answers. They do not build Rust; each comparison
checks the engines it runs.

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
`results/body.md`. Rows that start with `solve/` give every engine the same rules,
input and round limits. The other rows are native Metatheory regressions.

See the [project architecture](../ARCHITECTURE.md) for the rest of Metatheory.
