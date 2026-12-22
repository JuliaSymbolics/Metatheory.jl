# Compare rewrite engines

From the repository root, with Julia 1.13.5 and Rust 1.100.0:

```sh
julia --project=benchmark -e 'using Pkg; Pkg.instantiate(); Pkg.build("RustCall")'
julia --project=benchmark benchmark/benchmarks.jl prop_logic/demorgan
```

Or start `julia --project=benchmark` and supply your own theory. No Git checkout,
CI variables or results directory are needed.

```julia
using Metatheory
include("benchmark/src/Benchmarks.jl")
using .Benchmarks: compare

compare("prop_logic/demorgan")
rules = @theory x y z begin
  firstof(x, y, z) --> x
end
rows = compare(rules, :(firstof(a, b, c)); expected = :a, budgets = [2])
rows["egg-custom"].trial
```

For native MT regressions only, in a fresh session (no Rust initialization):

```julia
using BenchmarkTools
suite = include("benchmark/benchmarks.jl")  # also defines SUITE
run(suite["egraph"]["constructor"])
```

## Where a case comes from

1. **Authored in Julia.** [The registry](src/cases.jl) selects theories from
   [examples](../examples), inputs, expected answers and budgets. To register the
   example above, put `rules` in the registry and add
   `problem("demo/first", rules, :(firstof(a,b,c)); expected=:a, budgets=[2], passes=1, timeout=2)`
   to `portable_cases`. The last two settings are for native regression only.
2. **Inferred.** [Lowering](src/portable.jl) keeps a ground input, optional proof
   goal, ordered directed rules and a constructor dictionary. MT runs the matching
   compiled rules. Equality expands in both directions. Only the two registered
   Boolean fold sets are checked and expanded to ground truth tables. Predicates,
   segments, computed callees, bare left slots, anti-rules, other callbacks and
   literals other than `Bool`, `Int` and `Symbol` are not portable.
3. **Generated.** [Encoding](src/encoding.jl) walks both rule sides, input and goal.
   It distinguishes calls from expression heads, and `f` from `f()` and `f(x)`.
   MT's seed preprocessing left-associates n-ary `+` and `*`; patterns keep their
   written arity. Names become hex UTF-8 so punctuation and Unicode are safe.
   [The Rust bridge](src/rust.jl) generates a fixed-arity egg enum in a temporary
   copy of the locked crate. A different set of operators or arities changes the
   build; changing a symbol leaf or integer does not. Nothing generated is committed.
4. **Handwritten.** [Rust](rust/src) implements handles, scheduling, extraction and
   restarts. Both egg variants parse the same grammar; one stores `SymbolLang`,
   the other the generated enum. Egglog receives datatype declarations and named
   rewrites, not generated Rust. New operators need no Rust edits.

For `firstof(x, y, z) --> x`, the portable left side is an application of
`Operator(:firstof, 3, true)` to slots 1, 2 and 3. The right side is slot 1.

```text
egg     (C3x66697273746f66 ?v1 ?v2 ?v3)  →  ?v1
egglog  (rewrite (C3x66697273746f66 v1 v2 v3) v1 :name "r1")
```

## What counts as a solve

[Checks](src/solve.jl) require a proof when `expected = true`. Otherwise the
answer must match exactly, including literal types. Only `basic_maths/simpl1`
accepts reordering and reassociation; tree cost is checked before normalization.
Each positive budget caps one pass. An unproved goal restarts from the extracted
term if another pass remains. `compare("prop_logic/demorgan"; profile="fixed-2")`
runs a two-round control: one round must fail and two must prove the goal.

All portable engines use per-rule exponential backoff: initially 1,000 matches
for simplification or 6,000 for proofs, with a five-round ban. MT and egg cap
nodes at 20,000 for solves and 15,000 for controls. MT also caps classes at 15,000.
The native-only interpreter keeps its original simple scheduler.

[Trials](src/trials.jl) measure a warm call, including RustCall, seed insertion,
saturation, extraction and restarts. Compilation, diagnostics and fresh egglog
plan preparation are outside the clock. Cold and prepared egglog must agree.
Each sample runs one solve, up to 101 samples or one second. A failed check gets
no trial or ratio. Every engine must pass; speed alone never fails CI.
**Competitor median / MT median** above 1× means MT is faster.

## CI and evidence

```sh
cargo fetch --locked --manifest-path benchmark/rust/Cargo.toml
julia --startup-file=no --project=benchmark benchmark/test/runtests.jl
julia --startup-file=no benchmark/run.jl /path/to/base /path/to/head /tmp/empty-results
```

[The driver](ci/driver.jl) freezes the base suite once, runs each MT revision in
its own project, then runs Rust on that suite. A changed head suite gets a separate
head-only comparison against Rust. Only a legacy base without a harness uses head
for both revisions. [Workers](ci/worker.jl) verify package paths, the frozen digest
and requests before timing. `comparison/frozen.json` includes a token legend.

To recheck downloaded `benchmark-results-*` artifacts, pass the directory
containing `results.json` and the raw trials:

```sh
julia --project=benchmark -e 'include("benchmark/ci/report.jl"); verify_results(only(ARGS))' /path/to/results
```
