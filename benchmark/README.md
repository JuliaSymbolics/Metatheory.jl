# Compare rewrite engines

## Run a case

From the repository root, with Julia 1.13 and Rust 1.100.0:

```sh
export RUSTUP_TOOLCHAIN=1.100.0
julia --project=benchmark -e 'using Pkg; Pkg.instantiate(); Pkg.build("RustCall")'
julia --project=benchmark benchmark/compare.jl prop_logic/demorgan
```

The first run compiles the engines. `egg-sym` uses egg's `SymbolLang`;
`egg-custom` uses a Rust enum with a variant for each operator and arity.
Changing operators rebuilds the enum, but Cargo reuses the dependencies.

## Try your own theory

Start `julia --project=benchmark` and run:

```julia
using Metatheory
include("benchmark/compare.jl")

compare("prop_logic/demorgan")
rules = @theory x y z begin
  firstof(x, y, z) --> x
end
result = compare(rules, :(firstof(a, b, c)); expected = :a, rounds = [2])
result["egg-custom"].status
result["egg-custom"].passes
result["egg-custom"].trial
```

To keep the case, define `rules` in [cases.jl](src/cases.jl) and add this entry to `CASES`:

```julia
Case("demo/first", rules, :(firstof(a, b, c)); expected = :a, rounds = [2]),
```

`rounds = [2]` gives each engine one pass of at most two rounds. With
`expected = true`, the engine must prove the input equals `true`. A proof
can have several passes: `[6, 6]` allows six rounds, then a fresh graph
seeded with the smallest term found and up to six more rounds if needed.

For other answers, the [checker](src/results.jl) compares expression trees,
including literal types: `true` and `1` differ. Only `basic_maths/simpl1`
allows the sum to be reordered or regrouped. It checks size before normalization.

## Read the results

Times are medians. A ratio of **2×** means the Rust engine took twice as long
as Metatheory (MT). A failed check before or after timing gives a status
instead of a time and leaves `trial` as `nothing`. Inspect `passes` for each
answer, round count and stop reason. A proof found in the round that crosses
the node limit counts as a proof.

Each `solve/` sample times one warm call: the Julia-to-Rust call where applicable,
input insertion, search, extraction and restarts. Compilation, translation and
answer checks are outside the clock.

### What differs between engines

- **Rules.** MT evaluates Boolean folds in Julia. The [translator](src/translate.jl)
  gives egg and egglog one rule per combination of Boolean inputs. Arbitrary
  Julia predicates are not supported.
- **Goals.** MT checks every 20 matches during rule application. egg and egglog
  check between rounds.
- **Backoff.** MT and egg count all matches of each rule. egglog counts new
  matches and those held back by a previous ban.
- **Limits.** MT and egg have a 20,000-node limit per pass. egglog has none.
  No engine has a wall-clock limit per pass.
- **Setup.** egglog prepares queries on empty graphs before timing. MT binds
  the theory to each new graph inside the timed call.

## Run the checks and compare revisions

```sh
julia --startup-file=no --project=benchmark benchmark/test/runtests.jl
```

To run MT alone, `include("benchmark/benchmarks.jl")` in a fresh benchmark
REPL and call `run(SUITE["solve"]["prop_logic/demorgan"])` with `BenchmarkTools`.
This suite doesn't load RustCall.

On a pull request, [AirspeedVelocity](https://github.com/MilesCranmer/AirspeedVelocity.jl)
runs the head suite against both MT revisions. [`table.jl`](table.jl) adds the
Rust engines to the seven shared `solve/` rows. The other rows measure MT only.
A `base/head` time ratio above 1 means head is faster. CI checks answers, not speed.

To reproduce the table, replace `BASE` and `HEAD` with commit hashes:

```sh
julia -e 'using Pkg; Pkg.add(name = "AirspeedVelocity", version = "0.6.6"); Pkg.build("AirspeedVelocity")'
mkdir -p results
~/.julia/bin/benchpkg --path=. --rev=BASE,HEAD --bench-on=HEAD --output-dir=results
julia --project=benchmark benchmark/table.jl BASE HEAD results
```

The table is saved as `results/body.md`.
