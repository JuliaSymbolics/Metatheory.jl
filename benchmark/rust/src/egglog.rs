//! Run Julia's egglog declarations and seed without using the egg grammar.
//!
//! `Prepared` stages fresh passes before timing. Each solve inserts its input,
//! steps the rules and extracts an answer.

use ::egglog::{
    api::RawValues,
    ast::Parser,
    scheduler::{Matches, Scheduler, SchedulerId},
    EGraph, Error, Read, Term, TermDag, TermId, Value, Write,
};
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, hint::black_box};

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

/// A single-use graph with its own scheduler.
struct Pass {
    graph: EGraph,
    scheduler: SchedulerId,
}

/// Reusable declarations and input, and the passes staged for the next solve.
pub(super) struct LogCase {
    empty: EGraph,
    seed: (TermDag, TermId),
    input: String,
    budgets: Vec<usize>,
    goal: bool,
    backoff: Backoff,
    staged: Option<Vec<Pass>>,
}

impl LogCase {
    /// Install the declarations and parse the input once, before timing.
    pub(super) fn new(req: &Request) -> Result<Self, String> {
        let mut empty = EGraph::new(1);
        empty.set_strict_mode(true);
        empty
            .parse_and_run_program(None, &req.declarations)
            .map_err(|e| format!("egglog declarations: {e}"))?;
        let seed = Parser::default()
            .get_expr_from_string(None, &req.seed)
            .map_err(|e| format!("egglog seed: {e}"))?;
        let mut dag = TermDag::default();
        let root = dag.expr_to_term(&seed);

        Ok(Self {
            empty,
            seed: (dag, root),
            input: req.seed.clone(),
            budgets: req.budgets.clone(),
            goal: req.goal.is_some(),
            backoff: req.backoff,
            staged: None,
        })
    }

    /// Clone the empty graph before installing its scheduler. In egglog 3.0,
    /// cloning an installed scheduler copies the query callback separately
    /// from its match buffer. Step once on the empty graph, so that egglog
    /// prepares its queries outside the clock.
    fn prepare_pass(&self) -> Result<Pass, String> {
        let mut graph = self.empty.clone();
        let scheduler = graph.add_scheduler(Box::new(LogBackoff {
            initial: self.backoff,
            rules: BTreeMap::new(),
        }));
        let report = graph
            .step_rules_with_scheduler(scheduler, "")
            .map_err(|e| format!("egglog prime rules: {e}"))?;
        if report.updated
            || graph.num_tuples() != 0
            || report.num_matches_per_rule.values().any(|&n| n != 0)
        {
            return Err("priming the empty egglog graph changed it".into());
        }
        Ok(Pass { graph, scheduler })
    }

    /// Prepare one fresh pass per budget for the next solve.
    pub(super) fn stage(&mut self) -> Result<(), String> {
        let passes = self.budgets.iter().map(|_| self.prepare_pass());
        self.staged = Some(passes.collect::<Result<_, _>>()?);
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
    /// at a fixpoint or on proof. Egglog has no native counterpart to egg's
    /// node cap. Extract the smallest term and use it for the next pass only
    /// if the proof still needs a restart.
    pub(super) fn solve(&mut self, mut trace: Option<&mut Vec<Json>>) -> Result<u64, String> {
        let staged = self.staged.take().ok_or("egglog solve was not staged")?;
        let mut previous = None;
        for (pass, (staged, &cap)) in staged.into_iter().zip(&self.budgets).enumerate() {
            let Pass {
                mut graph,
                scheduler,
            } = staged;
            let (dag, best) = previous.as_ref().unwrap_or(&self.seed);
            self.insert(&mut graph, dag, *best)
                .map_err(|e| format!("egglog seed pass {}: {e}", pass + 1))?;
            drop(previous.take());
            let mut root = self
                .goal
                .then(|| Self::read_root(&graph, self.goal))
                .transpose()?;
            let initial_proved = root.is_some_and(|(_, proved)| proved);
            let mut rounds = 0;
            let mut stop = "initial";
            if !initial_proved {
                stop = "iteration_limit";
                for _ in 0..cap {
                    let report = graph
                        .step_rules_with_scheduler(scheduler, "")
                        .map_err(|e| {
                            format!("egglog pass {}, round {}: {e}", pass + 1, rounds + 1)
                        })?;
                    rounds += 1;
                    root = self
                        .goal
                        .then(|| Self::read_root(&graph, self.goal))
                        .transpose()?;
                    if root.is_some_and(|(_, proved)| proved) {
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
                    "proved": proved,
                    "answer": dag.to_string(best),
                    "cost": cost,
                    "rounds": rounds,
                    "stop": stop,
                    "resource_limit": false,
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
