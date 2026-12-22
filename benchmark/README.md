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
prints the median time per warm call in nanoseconds (ns). Each ratio is the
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
into two directed rules. The [encoder](src/encoding.jl) infers operators and
their argument counts from the input, proof goal and both sides of every rule.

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

`passes` and `timeout` are for native regression tests only. Update the
registry counts in [test/native.jl](test/native.jl) when adding a case.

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
CI records unsupported cases as unscored failures. All required runs must pass;
speed alone never fails CI.

## Run the checks

Fetch the locked Rust dependencies and run the benchmark contract tests:

```sh
cargo fetch --locked --manifest-path benchmark/rust/Cargo.toml
julia --startup-file=no --project=benchmark benchmark/test/runtests.jl
```

## Read a PR comparison

To run the [PR driver](ci/driver.jl) yourself, replace `BASE_TREE` and
`HEAD_TREE` with the roots of two Metatheory checkouts and `OUTPUT_DIR` with
a new or empty directory:

```sh
julia --startup-file=no benchmark/run.jl BASE_TREE HEAD_TREE OUTPUT_DIR
```

The driver normally uses the base suite. It **freezes** the workload: it saves
one set of inputs and rules so both MT revisions solve the same problems in
separate Julia processes. [Workers](ci/worker.jl) check the frozen workload and
requests before timing. Rust runs against the same suite. If the head changes
the suite, a separate **Candidate** section compares MT head with Rust on that
new suite. Only a legacy base without a harness uses the head suite for both
revisions.

Read `body.md` for the PR table. Ratios divide the base or competitor median
by the MT head median. `comparison/frozen.json` includes a legend for the
encoded names in the requests and answers.

To [verify a downloaded artifact](ci/report.jl), unpack `benchmark-results-*`
and replace `RESULTS_DIR` with the directory containing `results.json` and the
section directories with the raw trials:

```sh
julia --project=benchmark -e 'include("benchmark/ci/report.jl"); verify_results(only(ARGS))' RESULTS_DIR
```

This checks the summary against the saved evidence. It does not rerun the
benchmarks or mean that every row passed.

See the [glossary](../GLOSSARY.md) for benchmark terms and the
[project architecture](../ARCHITECTURE.md) for the rest of Metatheory.
