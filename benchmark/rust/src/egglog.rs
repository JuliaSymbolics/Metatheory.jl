use crate::{Backoff, Pass, Request, Solver};
use ::egglog::{
    api::RawValues,
    ast::Parser,
    scheduler::{Matches, Scheduler, SchedulerId},
    EGraph, Error, Read, Term, TermDag, TermId, Write,
};
use std::{collections::BTreeMap, fmt};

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

struct Answer {
    dag: TermDag,
    root: TermId,
}

impl fmt::Display for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.dag.to_string(self.root))
    }
}

pub(super) struct Egglog {
    /// The rules and operators, without terms.
    empty: EGraph,
    input: Answer,
    proof: bool,
    rounds: Vec<usize>,
    backoff: Backoff,
    staged: Vec<(EGraph, SchedulerId)>,
}

impl Egglog {
    pub(super) fn new(request: Request) -> Result<Self, String> {
        let mut empty = EGraph::new(1);
        empty.set_strict_mode(true);
        empty
            .parse_and_run_program(None, &request.declarations)
            .map_err(|e| e.to_string())?;
        let input = Parser::default()
            .get_expr_from_string(None, &request.seed)
            .map_err(|e| e.to_string())?;
        let mut dag = TermDag::default();
        let root = dag.expr_to_term(&input);
        Ok(Self {
            empty,
            input: Answer { dag, root },
            proof: request.goal.is_some(),
            rounds: request.rounds,
            backoff: request.backoff,
            staged: Vec::new(),
        })
    }

    /// Clone the empty graph before installing its scheduler: in egglog 3.0, cloning an installed
    /// scheduler separates its queries from their match buffers. Step once on the empty graph, so
    /// that egglog prepares its queries outside the clock.
    fn prepare(&self) -> Result<(EGraph, SchedulerId), Error> {
        let mut graph = self.empty.clone();
        let scheduler = graph.add_scheduler(Box::new(LogBackoff {
            initial: self.backoff,
            rules: BTreeMap::new(),
        }));
        graph.step_rules_with_scheduler(scheduler, "")?;
        Ok((graph, scheduler))
    }

    /// An extracted TermDag may contain other terms. Restart from the answer alone, children first.
    fn insert(&self, graph: &mut EGraph, term: &Answer) -> Result<(), Error> {
        graph.update(|mut state| {
            let mut values = vec![None; term.dag.size()];
            let mut pending = vec![(term.root, false)];
            while let Some((id, ready)) = pending.pop() {
                if values[id].is_some() {
                    continue;
                }
                let Term::App(name, children) = term.dag.get(id) else {
                    return Err(Error::ExtractError("the term is not a constructor".into()));
                };
                if !ready && !children.is_empty() {
                    pending.push((id, true));
                    pending.extend(children.iter().rev().map(|&child| (child, false)));
                    continue;
                }
                let args = children
                    .iter()
                    .map(|&child| values[child].unwrap())
                    .collect();
                values[id] = Some(state.add(name, RawValues(args))?);
            }
            state.set(ROOT, RawValues(vec![]), values[term.root].unwrap())?;
            if self.proof {
                state.add(GOAL, RawValues(vec![]))?;
            }
            Ok(())
        })
    }

    fn proved(&self, graph: &EGraph) -> Result<bool, Error> {
        if !self.proof {
            return Ok(false);
        }
        graph.read(|state| {
            let input = state.lookup(ROOT, RawValues(vec![]))?;
            Ok(input == state.eclass_of(GOAL, RawValues(vec![]))?)
        })
    }

    fn pass(
        &self,
        graph: &mut EGraph,
        scheduler: SchedulerId,
        limit: usize,
    ) -> Result<(usize, &'static str), Error> {
        if self.proved(graph)? {
            return Ok((0, "goal"));
        }
        for rounds in 1..=limit {
            let report = graph.step_rules_with_scheduler(scheduler, "")?;
            if self.proved(graph)? {
                return Ok((rounds, "goal"));
            }
            if report.can_stop {
                return Ok((rounds, "saturated"));
            }
        }
        Ok((limit, "round_limit"))
    }

    fn run(&mut self, on_pass: &mut dyn FnMut(Pass)) -> Result<(), Error> {
        let mut restart = None;
        let staged = std::mem::take(&mut self.staged);
        for ((mut graph, scheduler), &limit) in staged.into_iter().zip(&self.rounds) {
            self.insert(&mut graph, restart.as_ref().unwrap_or(&self.input))?;
            let (rounds, stop) = self.pass(&mut graph, scheduler, limit)?;
            let sort = graph.get_sort_by_name(SORT).expect("declared");
            let input = graph
                .read(|state| state.lookup(ROOT, RawValues(vec![])))?
                .expect("inserted");
            let (dag, root, _) = graph.extract_value(sort, input)?;
            let answer = Answer { dag, root };
            let proved = stop == "goal";
            on_pass(Pass {
                answer: &answer,
                proved,
                rounds,
                stop,
            });
            if proved || !self.proof {
                break;
            }
            restart = Some(answer);
        }
        Ok(())
    }
}

impl Solver for Egglog {
    fn stage(&mut self) -> Result<(), String> {
        let staged = self.rounds.iter().map(|_| self.prepare());
        self.staged = staged
            .collect::<Result<_, _>>()
            .map_err(|e| e.to_string())?;
        Ok(())
    }

    fn solve(&mut self, on_pass: &mut dyn FnMut(Pass)) -> Result<(), String> {
        if self.staged.is_empty() {
            return Err("egglog solve was not staged".into());
        }
        self.run(on_pass).map_err(|e| e.to_string())
    }
}
