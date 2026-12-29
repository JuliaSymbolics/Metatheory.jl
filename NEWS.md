# 3.0
- Requires Julia 1.13.
- Updated TermInterface to 2.0
- The constants of an e-graph are identified exactly, by type and `isequal`: `1`, `1.0` and `true` are different constants, and so are two values whose hashes collide. A literal in a rule only matches constants of its own type. ([#287](https://github.com/JuliaSymbolics/Metatheory.jl/issues/287), [#271](https://github.com/JuliaSymbolics/Metatheory.jl/issues/271))
- Constants are referred to by id, not by hash: `get_constant(g, id)` and `has_constant(g, id)` take the id that `constant_id` and `add_constant!` give, and the head of an e-node (`v_head`) is such an id. Ids and hashes are both `UInt64`, so code that still passes hashes compiles, and finds the wrong constant or none.
- `BackoffScheduler` behaves like the one of egg: a rule is banned on the number of its own matches, the matches of a rule that gets banned are discarded, and the search for a rule stops at its match limit. ([#248](https://github.com/JuliaSymbolics/Metatheory.jl/issues/248))
- Schedulers: new `match_limit(scheduler, rule_idx)`. `inform!(scheduler, rule_idx, n_matches)` returns `false` to discard the matches of the rule, and `inform!(scheduler, rule_idx, eclass_id, n_matches)` gets the number of matches found in the e-class. `FreezingScheduler` now bans e-classes: at the end of an iteration, so that every rule searches an e-class in the iteration in which it grows too much, and like `BackoffScheduler` it shortens the bans when an iteration changes nothing. `ScoredScheduler`, which was never defined, is no longer exported.
- `saturate!` reports `:saturated` only after an iteration that changed nothing in the e-graph, whatever changed it: rule applications, dynamic rules that add e-nodes or merge e-classes themselves, analyses. It accepts any vector of rules.
- Rules and patterns hold no scratch memory: a theory can be used by many tasks at the same time ([#224](https://github.com/JuliaSymbolics/Metatheory.jl/issues/224)), and a rule by its own predicates. Compiled e-matchers are called as `ematcher(g, rule_idx, root_id, ws::Workspace)`; `EGraphs.ematch(g, rule, id)` counts the matches of a rule in an e-class.
- A predicate written on one occurrence of a pattern variable holds for all its occurrences, on both sides of `-->`, `==` and `!=` rules: a predicate written on the right-hand side of a `-->` rule restricts the matches of its left-hand side, and the predicates of an equality hold whichever side is matched ([#246](https://github.com/JuliaSymbolics/Metatheory.jl/issues/246)). Two types on one variable are intersected, two predicate functions must both hold, and a type and a function on one variable are an error, as are two types with no value in common. This changes `-->` rules with a predicate on their right-hand side, which was ignored: `@rule f(~x) --> g(~x::iseven)` no longer rewrites `f(3)`, and in e-graphs its predicate is called as `iseven(egraph, eclass)`, like a predicate of the left-hand side.
- A pattern variable can be the operation of a term, as in `(~f)(~x)`, wherever a term can be written ([#331](https://github.com/JuliaSymbolics/Metatheory.jl/issues/331)). On the right-hand side it builds a term with the operation it is bound to: `@rule apply(~f, ~x) --> (~f)(~x)` rewrites `apply(sin, a)` to `sin(a)`, where the operation used to be the pattern variable itself. On the left-hand side it matches in nested terms, as in `g((~h)(~x))`, and a term that is not a call does not match, where it was an error. A segment variable as an operation, `(~~f)(~x)`, is an `InvalidRuleError`.
- In e-graphs, a rule matches a term that holds the function object however the rule spells the function, as in classical rewriting: `Base.sin(~x)`, `~x ÷ ~y` and `~x ≤ ~y` match terms whose operations are the functions `sin`, `div` and `<=`, and still not another function with the same name ([#319](https://github.com/JuliaSymbolics/Metatheory.jl/issues/319)). The signature of an e-node only depends on its operation: in e-graphs of terms other than `Expr`, `@rule f(~x) --> Base.sin(~x)` built an e-node different from the one of the same term added with `addexpr!`, and the two were never merged.
- A rule with a term whose operation is a pattern variable, as in `(~f)(~x)`, still works in classical rewriting. `saturate!` and `EGraphs.ematch` reject it with an `UnsupportedRuleError` before changing the e-graph, instead of failing in the middle of saturation or never matching.
- `saturate!` and `EGraphs.ematch` also reject, before changing the e-graph, a rule with a predicate function that has no method for the e-graph and an e-class (a vector of e-classes for a segment variable). A predicate written for classical rewriting, `p(term)`, failed with a `MethodError` in the middle of saturation.
- An e-node has at most `VECEXPR_MAX_ARITY` (2^20 - 1) children: adding a larger term to an e-graph is an error.
- Predicates of segment variables (`~~x::p`) work, as in SymbolicUtils: a function gets the vector of the matched arguments, a type is checked on each of them. In e-graphs a function gets the e-graph and the vector of the matched e-classes, and a type requires each of these e-classes to have a literal of the type.
- A pattern variable is a slot (`~x`) or a segment (`~~x`, `~x...`) in all its occurrences in the patterns of a rule, both sides of `-->`, `==` and `!=` rules included: writing it both ways is an `InvalidRuleError` when the rule is defined. In e-graphs such a rule bound a segment where a single e-class was expected, or the reverse. In classical rewriting `@rule f(~~x) --> g(~x)` rewrote `f(a, b)` to `g` called with the vector `[:a, :b]`: a dynamic rule does it, as in `@rule f(~~x) => :(g($x))`, where `x` is the vector of the terms. `@rule f(~~x) --> g([~~x])` rewrites `f(a, b)` to `g([a, b])`, whose argument is the vector expression `Expr(:vect, :a, :b)`, and also works in e-graphs.
- A pattern variable that only appears on the right-hand side of a `-->` rule, or on one side of a `==` or `!=` rule, is an `InvalidRuleError` when the rule is defined ([#266](https://github.com/JuliaSymbolics/Metatheory.jl/issues/266)).
- A segment variable cannot be a side of a rule that is matched (the left-hand side, or either side of `==` and `!=`), or a `@capture` pattern: it is an `InvalidRuleError`, where it was a `BoundsError`. As the right-hand side of a `-->` rule, as in `@rule f(~~xs) --> ~~xs`, it builds the vector of the terms in classical rewriting; such a rule cannot be inverted, and `saturate!` rejects it with an `UnsupportedRuleError`.
- Errors about rules are `RuleError`s, which give the rule (`e.rule`), the line that defines it (`e.source`) and what is wrong (`e.msg`) ([#39](https://github.com/JuliaSymbolics/Metatheory.jl/issues/39)): `InvalidRuleError` when `@rule`, `@theory`, `@capture` or `@slots` cannot define it, instead of an `ArgumentError`, `ErrorException`, `DomainError`, `AssertionError` or `BoundsError`; `NotInvertibleError` from `inv`; `UnsupportedRuleError` when `saturate!` or `EGraphs.ematch` reject it. A rule has a `source` field.
- Rules are equal (`==` and `hash`) up to the names of their pattern variables, which are compared by de Bruijn index, the position of their first occurrence: `(@rule f(~x) --> g(~x)) == (@rule f(~y) --> g(~y))`. Predicates are compared, predicate functions in any order, and the sides of `==` and `!=` rules are ordered. The right-hand side of a dynamic rule is code that can capture values and refer to global names, so its function is compared: two dynamic rules are equal when they come from the same `@rule` with the same captured values, and `(@rule f(~x) => 1) != (@rule f(~x) => 2)`: they were equal. Equal rules have equal hashes, so `unique` and `Set` work with rules.
- `inv(rule)` inverts `-->`, `==` and `!=` rules, in classical rewriting and in e-graphs ([#329](https://github.com/JuliaSymbolics/Metatheory.jl/issues/329)). `isinvertible(rule)` tells whether it can: always for `==` and `!=` rules, for a `-->` rule when its right-hand side is a term with all the pattern variables of its left-hand side, never for a dynamic rule; otherwise `inv` throws a `NotInvertibleError`. The inverse is the rule written swapped, its pattern variables numbered by their first occurrence in its own left-hand side: `inv(@rule f(~x, ~y) --> g(~y, ~x)) == @rule g(~y, ~x) --> f(~x, ~y)` and `inv(inv(r)) == r`. For this the right-hand side of an invertible rule is compiled with its own numbering (`rule.inverse_left` and `rule.inverse_right`, which a match of the right-hand side of a `==` or `!=` rule instantiates). The inverse of a rule whose right-hand side has two segment variables in one term, or the same segment variable twice, as in `f(~~xs) --> g(~~xs, ~~xs)`, only works in classical rewriting: e-graphs do not match such patterns yet ([#321](https://github.com/JuliaSymbolics/Metatheory.jl/issues/321)). `ematch_compile(p, pvars)` has no `direction` argument: the sign of the `rule_idx` given to an e-matcher tells which side of the rule it matched.
- In dynamic rules (`=>`) applied to e-graphs, a variable with a predicate function is always bound to an e-class, and a segment variable to a vector of e-classes.
- Anti-rules (`!=`) no longer add e-nodes to the e-graph.
- Segment variables in e-graphs match every e-node of an e-class.
- `@rule` and `@theory` work in modules that only `import Metatheory`.
- Extraction chooses between e-nodes of the same cost without using hash values, so its result is the same on every version of Julia.
- `lookup_pat` is no longer exported.
- Faster equality saturation: rules are searched and applied without dynamic dispatch, e-nodes have their own hash function, and extraction does not allocate for every e-node. The `costs` passed to a cost function are only valid during the call. `Extractor` stores `costs` and `best` e-nodes in vectors indexed by e-class id.
- All the e-nodes of an e-graph share one block of memory (`EGraphs.ENodeMemory`) and are found through a hashcons made for them (`EGraphs.Hashcons`): adding an e-node to an e-graph does not allocate an object for it. A `VecExpr` is a window on memory (`data`, `offset`, `len`): an e-node taken from an e-graph is not a copy, `copy` it to keep it as it is while the e-graph changes. `eclass.nodes` is a read-only vector, `eclass.parents` and `g.pending` hold ids of e-nodes, `g.memo` is not a `Dict`, and `EGraphs.add!(g, n)` has no `should_copy` argument.
- `g.classes` is an `EGraphs.ClassTable`: a dictionary kept in a vector, iterated by increasing e-class id.
- `rebuild!` only visits the e-classes that changed. It keeps the e-nodes of an e-class sorted by signature, and it is what updates `g.classes_by_op`: an e-graph is no longer `clean` after an e-node is added to it.
- Rules are searched in a rebuilt e-graph, where e-matchers only look at the e-nodes with the operation of the pattern, do not call `find`, and get the e-classes of the terms without variables from the workspace. `saturate!` and `EGraphs.ematch` rebuild the e-graph when it is not `clean`. A predicate must not merge e-classes.
- `AutoHashEquals` is no longer a dependency. `GraphViz` and the test dependencies have `[compat]` entries.

# 2.0
- No longer dispatch against types, but instead dispatch against objects.
- Faster E-Graph Analysis
- Better library macros 
- Updated TermInterface to 0.3.3
- New interface for e-graph extraction using `EGraphs.egraph_reconstruct_expression`
- Simplify E-Graph Analysis Interface. Use Symbols or functions for identifying Analyses. 
- Remove duplicates in E-Graph analyses data.

## 1.2
- Fixes when printing patterns
- Can pass custom `similarterm` to `SaturationParams` by using `SaturationParams.simterm`.

## 1.1
- EGraph pattern matcher can now match against both symbols and function objects
- Fixes for Symbolics.jl integration


## 1.0

Metatheory.jl + SymbolicUtils.jl = ❤️

- Metatheory.jl now supports the same syntax as [SymbolicUtils.jl](https://github.com/JuliaSymbolics/SymbolicUtils.jl/) for the rule definition DSL!
- The classical pattern matcher has been redesigned, and it is a port of [SymbolicUtils.jl](https://github.com/JuliaSymbolics/SymbolicUtils.jl/)'s pattern matcher. Now Metatheory.jl can be used in place of SU's rewriting backend.
- Performance improvements: caching of ground terms when doing e-matching in equality saturation.
- Dynamic Rules do not use RuntimeGeneratedFunctions when not needed.
- Removed `@metatheory_init`
- Rules now support type and function predicates as in SymbolicUtils.jl
- Redesigned the library
- Introduced `@timerewrite` to time the execution of classical rewriting systems.