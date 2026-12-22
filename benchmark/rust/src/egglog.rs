//! Run Julia's egglog declarations and seed without using the egg grammar.
//!
//! `Prepared` stages fresh passes before timing. Each solve inserts its input,
//! steps the rules and extracts an answer. Julia compares cold and prepared
//! traces to check that preparing the queries did not change the search.

use ::egglog::{
    api::RawValues,
    ast::{Action, Command, Expr},
    scheduler::{Matches, Scheduler, SchedulerId},
    EGraph, Error, Read, Term, TermDag, TermId, Value, Write,
};
use serde::Serialize;
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, hint::black_box, time::Instant};

use crate::{Backoff, Request};

const ROOT: &str = "BenchRoot";
const GOAL: &str = "Bt";
const SORT: &str = "T";

/// Defer all matches of an overfull rule. Egglog retains unchosen tuples
/// between steps, so suspend queries as well as firing, then retry with a
/// doubled threshold. A pending retry prevents an idle round ending the search.
#[derive(Clone)]
struct LogBackoff {
    initial: Backoff,
    rules: BTreeMap<String, (Backoff, usize)>,
}

impl Scheduler for LogBackoff {
    fn filter_matches(&mut self, rule: &str, _: &str, matches: &mut Matches) -> bool {
        let (limits, remaining) = match self.rules.get_mut(rule) {
            Some(state) => state,
            None if matches.match_size() <= self.initial.match_limit => {
                matches.choose_all();
                return true;
            }
            None => self
                .rules
                .entry(rule.to_owned())
                .or_insert((self.initial, 0)),
        };
        *remaining = remaining.saturating_sub(1);
        if *remaining == 0 {
            if matches.match_size() <= limits.match_limit {
                matches.choose_all();
                return true;
            }
            *remaining = limits.ban_length;
            limits.match_limit = limits.match_limit.saturating_mul(2);
            limits.ban_length = limits.ban_length.saturating_mul(2);
        }
        *remaining == 1
    }

    fn can_stop(&mut self, _: &[&str], _: &str) -> bool {
        // Like MT and egg, skip idle rounds rather than declaring a fixpoint.
        let Some(skip) = self.rules.values().map(|s| s.1).filter(|&n| n > 0).min() else {
            return true;
        };
        for (_, remaining) in self.rules.values_mut() {
            *remaining = remaining.saturating_sub(skip);
        }
        false
    }
}

#[derive(Serialize)]
struct Priming {
    before: usize,
    after: usize,
    matches: usize,
    updated: bool,
}

/// A single-use graph with its own scheduler. Prepared passes also record
/// how long planning took and whether the empty graph stayed empty.
struct Pass {
    graph: EGraph,
    scheduler: SchedulerId,
    plan_ns: u64,
    priming: Option<Priming>,
}

/// Reusable declarations and input plus single-use sets of passes.
/// Cold and prepared cases differ in whether queries run once before insertion.
pub(super) struct LogCase {
    empty: EGraph,
    seed: (TermDag, TermId),
    input: String,
    budgets: Vec<usize>,
    goal: bool,
    bounded: bool,
    backoff: Backoff,
    prepared: bool,
    staged: Vec<Vec<Pass>>,
}

impl LogCase {
    /// Install a unit-cost datatype, the root function and ordered named
    /// rewrites without adding facts. Check the seed's root and optional
    /// `Bt` proof goal, saving the input as a term DAG for timed insertion.
    pub(super) fn new(req: &Request, prepared: bool) -> Result<Self, String> {
        let mut empty = EGraph::new(1);
        empty.set_strict_mode(true);
        let declarations = empty
            .parse_program(None, &req.declarations)
            .map_err(|e| format!("egglog declarations: {e}"))?;
        let [Command::Datatype { name, variants, .. }, Command::Function {
            name: root,
            schema,
            merge: None,
            ..
        }, rewrites @ ..] = declarations.as_slice()
        else {
            return Err("egglog declarations must start with datatype T and BenchRoot".into());
        };
        if name != SORT
            || variants.iter().any(|v| {
                v.types.iter().any(|t| t != SORT)
                    || v.cost.unwrap_or(1) != 1
                    || v.unextractable
            })
            || root != ROOT
            || !schema.input.is_empty()
            || schema.output != SORT
        {
            return Err("egglog declarations require a unit-cost datatype T and a nullary BenchRoot returning T".into());
        }
        if rewrites.len() != req.rules.len() {
            return Err("egglog declaration rewrite count does not match request".into());
        }
        for (i, cmd) in rewrites.iter().enumerate() {
            let name = format!("r{}", i + 1);
            if !matches!(cmd, Command::Rewrite(ruleset, rule, false)
                if ruleset.is_empty() && rule.conditions.is_empty() && rule.name == name)
            {
                return Err(format!(
                    "egglog expected rewrite {name} in the default ruleset"
                ));
            }
        }
        empty
            .run_program(declarations)
            .map_err(|e| format!("egglog install declarations: {e}"))?;
        if empty.num_tuples() != 0 {
            return Err("egglog declarations installed facts".into());
        }

        let goal = req.goal.is_some();
        let facts = empty
            .parse_program(None, &req.seed)
            .map_err(|e| format!("egglog seed: {e}"))?;
        let valid_goal = match facts.get(1..) {
            Some([]) => !goal,
            Some([Command::Action(Action::Expr(_, Expr::Call(_, name, args)))]) => {
                goal && name == GOAL && args.is_empty()
            }
            _ => false,
        };
        let Some(Command::Action(Action::Set(_, name, args, expr))) = facts.first() else {
            return Err("egglog seed must set BenchRoot".into());
        };
        if name != ROOT || !args.is_empty() || !valid_goal {
            return Err("egglog seed must set BenchRoot and add Bt only for proofs".into());
        }
        let mut dag = TermDag::default();
        let root = dag.expr_to_term(expr);

        Ok(Self {
            empty,
            seed: (dag, root),
            input: req.input.clone(),
            budgets: req.budgets.clone(),
            goal,
            bounded: req.profile == "solve",
            backoff: req.backoff,
            prepared,
            staged: Vec::new(),
        })
    }

    /// Clone the empty graph before installing its scheduler. In egglog 3.0,
    /// cloning an installed scheduler copies the query callback separately
    /// from its match buffer. Prime prepared queries on their final graph
    /// outside the clock and reject any facts, matches or updates.
    fn prepare_pass(&self) -> Result<Pass, String> {
        let mut graph = self.empty.clone();
        let scheduler = graph.add_scheduler(Box::new(LogBackoff {
            initial: self.backoff,
            rules: BTreeMap::new(),
        }));
        let mut pass = Pass {
            graph,
            scheduler,
            plan_ns: 0,
            priming: None,
        };
        if self.prepared {
            let before = pass.graph.num_tuples();
            let start = Instant::now();
            let report = pass
                .graph
                .step_rules_with_scheduler(scheduler, "")
                .map_err(|e| format!("egglog prime rules: {e}"))?;
            pass.plan_ns = start.elapsed().as_nanos() as u64;
            let after = pass.graph.num_tuples();
            let matches = report.num_matches_per_rule.values().sum();
            if before != 0 || after != 0 || matches != 0 || report.updated {
                return Err("egglog priming was not inert".into());
            }
            pass.priming = Some(Priming {
                before,
                after,
                matches,
                updated: report.updated,
            });
        }
        Ok(pass)
    }

    /// Reserve one fresh pass per budget for each of `n` solves. Reject
    /// unused staged solves so samples cannot silently share prior setup.
    pub(super) fn stage(&mut self, n: u64) -> Result<(), String> {
        if !self.staged.is_empty() {
            return Err("egglog has unused staged solves".into());
        }
        for _ in 0..n {
            let passes = self
                .budgets
                .iter()
                .map(|_| self.prepare_pass())
                .collect::<Result<_, _>>()?;
            self.staged.push(passes);
        }
        Ok(())
    }

    fn read_root(graph: &EGraph, goal: bool) -> Result<(Value, bool), String> {
        graph.read(|state| {
            let root = state
                .lookup(ROOT, RawValues(Vec::new()))
                .map_err(|e| e.to_string())?
                .ok_or_else(|| "egglog BenchRoot is missing".to_string())?;
            let proved = if goal {
                let target = state
                    .eclass_of(GOAL, RawValues(Vec::new()))
                    .map_err(|e| e.to_string())?
                    .ok_or_else(|| "egglog seeded Bt is missing".to_string())?;
                root == target
            } else {
                false
            };
            Ok((root, proved))
        })
    }

    /// Insert only constructors reachable from the chosen root, not every
    /// node in an extracted DAG. Build children before parents, preserving
    /// sharing and argument order on restart. Set `BenchRoot` and, for proofs,
    /// insert the goal separately.
    fn insert(&self, graph: &mut EGraph, dag: &TermDag, best: TermId) -> Result<(), Error> {
        graph.update(|mut state| {
            let mut values = vec![None; dag.size()];
            let mut pending = vec![(best, false)];
            let missing = || Error::ExtractError("incomplete restart term".into());
            while let Some((id, ready)) = pending.pop() {
                if values[id].is_some() {
                    continue;
                }
                let Term::App(name, children) = dag.get(id) else {
                    return Err(Error::ExtractError(
                        "restart term is not a constructor".into(),
                    ));
                };
                if ready || children.is_empty() {
                    let value = match children.as_slice() {
                        [] => state.add(name, RawValues(Vec::new())),
                        [a] => state.add(name, (values[*a].ok_or_else(missing)?,)),
                        [a, b] => state.add(
                            name,
                            (
                                values[*a].ok_or_else(missing)?,
                                values[*b].ok_or_else(missing)?,
                            ),
                        ),
                        _ => {
                            let args = children
                                .iter()
                                .map(|&id| values[id].ok_or_else(missing))
                                .collect::<Result<Vec<_>, _>>()?;
                            state.add(name, RawValues(args))
                        }
                    }?;
                    values[id] = Some(value);
                } else {
                    pending.push((id, true));
                    pending.extend(children.iter().rev().map(|&child| (child, false)));
                }
            }
            state.set(
                ROOT,
                RawValues(Vec::new()),
                values[best].ok_or_else(missing)?,
            )?;
            if self.goal {
                state.add(GOAL, RawValues(Vec::new()))?;
            }
            Ok(())
        })
    }

    /// Consume one staged set of passes. Step up to each round cap, stopping
    /// at a fixpoint or, outside the control, on proof. Egglog has no native
    /// counterpart to egg's node cap. Extract the smallest term and use it
    /// for the next pass only if the proof still needs a restart.
    ///
    /// Return the cost and proof bit. When requested, record each step and
    /// the priming evidence for the cold-versus-prepared check.
    pub(super) fn solve(&mut self, mut trace: Option<&mut Vec<Json>>) -> Result<u64, String> {
        let graphs = self.staged.pop().ok_or("egglog solve was not staged")?;
        let poll_goal = self.goal && self.bounded;
        let observe_goal = self.goal && (poll_goal || trace.is_some());
        let mut previous = None;
        for (pass, (frame, &cap)) in graphs.into_iter().zip(&self.budgets).enumerate() {
            let Pass {
                mut graph,
                scheduler,
                plan_ns,
                priming,
            } = frame;
            let (dag, best) = previous.as_ref().unwrap_or(&self.seed);
            self.insert(&mut graph, dag, *best)
                .map_err(|e| format!("egglog seed pass {}: {e}", pass + 1))?;
            drop(previous.take());
            let mut root = observe_goal
                .then(|| Self::read_root(&graph, self.goal))
                .transpose()?;
            let initial_proved = root.is_some_and(|(_, proved)| proved);
            let initial_tuples = trace.as_ref().map(|_| graph.num_tuples());
            let mut steps = trace.as_ref().map(|_| Vec::new());
            let mut rounds = 0;
            let mut stop = "initial";
            if !(poll_goal && initial_proved) {
                stop = "iteration_limit";
                for _ in 0..cap {
                    let report = graph
                        .step_rules_with_scheduler(scheduler, "")
                        .map_err(|e| {
                            format!("egglog pass {}, round {}: {e}", pass + 1, rounds + 1)
                        })?;
                    rounds += 1;
                    root = observe_goal
                        .then(|| Self::read_root(&graph, self.goal))
                        .transpose()?;
                    let proved = root.is_some_and(|(_, proved)| proved);
                    if let Some(steps) = &mut steps {
                        let matches: BTreeMap<_, _> = report
                            .num_matches_per_rule
                            .iter()
                            .map(|(rule, &count)| (rule.as_ref(), count))
                            .collect();
                        steps.push(json!({"matches": matches, "tuples": graph.num_tuples(), "proved": proved}));
                    }
                    if poll_goal && proved {
                        stop = "goal";
                        break;
                    }
                    if report.can_stop {
                        stop = "fixpoint";
                        break;
                    }
                }
            }
            let (root, proved) = match root {
                Some(state) => state,
                None => Self::read_root(&graph, self.goal)?,
            };
            let sort = graph
                .get_sort_by_name(SORT)
                .ok_or("egglog datatype T is missing")?;
            let (dag, best, cost) = graph
                .extract_value(sort, root)
                .map_err(|e| format!("egglog extract pass {}: {e}", pass + 1))?;
            if let Some(trace) = trace.as_deref_mut() {
                let seed = if pass == 0 {
                    &self.input
                } else {
                    trace
                        .last()
                        .and_then(|p| p["answer"].as_str())
                        .ok_or("egglog restart trace missing its prior answer")?
                };
                trace.push(json!({
                    "seed": seed,
                    "initial_proved": initial_proved,
                    "initial_tuples": initial_tuples,
                    "proved": proved,
                    "answer": dag.to_string(best),
                    "cost": cost,
                    "rounds": rounds,
                    "stop": stop,
                    "resource_limit": false,
                    "steps": steps,
                    "plan_ns": plan_ns,
                    "priming": priming,
                }));
            }
            if proved || !self.goal || pass + 1 == self.budgets.len() {
                black_box((dag, best));
                return cost
                    .checked_mul(2)
                    .map(|cost| cost + u64::from(proved))
                    .ok_or_else(|| "egglog extract cost overflow".into());
            }
            previous = Some((dag, best));
        }
        Err("egglog solve has no pass budgets".into())
    }
}
