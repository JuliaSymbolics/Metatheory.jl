use crate::{Backoff, Pass, Request, Solver};
use ::egg::{
    AstSize, BackoffScheduler, Extractor, FromOp, Language, Pattern, RecExpr, Rewrite, Runner,
    StopReason,
};
use std::{fmt::Display, time::Duration};

pub(super) struct Egg<L: Language> {
    input: RecExpr<L>,
    goal: Option<RecExpr<L>>,
    rules: Vec<Rewrite<L, ()>>,
    rounds: Vec<usize>,
    backoff: Backoff,
    node_limit: usize,
}

impl<L: Language + FromOp + Display + Send + Sync + 'static> Egg<L> {
    pub(super) fn new(request: Request) -> Result<Self, String> {
        let term = |text: &str| {
            text.parse::<RecExpr<L>>()
                .map_err(|e| format!("{text}: {e:?}"))
        };
        let pattern = |text: &str| {
            text.parse::<Pattern<L>>()
                .map_err(|e| format!("{text}: {e:?}"))
        };
        let rule = |(i, (left, right)): (usize, &(String, String))| {
            Rewrite::new(format!("r{i}"), pattern(left)?, pattern(right)?)
        };
        Ok(Self {
            input: term(&request.input)?,
            goal: request.goal.as_deref().map(term).transpose()?,
            rules: request
                .rules
                .iter()
                .enumerate()
                .map(rule)
                .collect::<Result<_, _>>()?,
            rounds: request.rounds,
            backoff: request.backoff,
            node_limit: request.node_limit,
        })
    }
}

/// The roots are the input and, in a proof, the goal.
fn proved<L: Language>(runner: &Runner<L, ()>) -> bool {
    match runner.roots[..] {
        [input, goal] => runner.egraph.find(input) == runner.egraph.find(goal),
        _ => false,
    }
}

impl<L: Language + Display + 'static> Solver for Egg<L> {
    fn solve(&mut self, on_pass: &mut dyn FnMut(Pass)) -> Result<(), String> {
        let mut restart = None;
        for &limit in &self.rounds {
            let scheduler = BackoffScheduler::default()
                .with_initial_match_limit(self.backoff.match_limit)
                .with_ban_length(self.backoff.ban_length);
            let mut runner = Runner::default()
                .with_scheduler(scheduler)
                .with_iter_limit(limit)
                .with_node_limit(self.node_limit)
                .with_time_limit(Duration::MAX)
                .with_expr(restart.as_ref().unwrap_or(&self.input));
            if let Some(goal) = &self.goal {
                runner = runner.with_expr(goal).with_hook(|r| {
                    if proved(r) {
                        Err("goal".into())
                    } else {
                        Ok(())
                    }
                });
            }
            let runner = runner.run(&self.rules);
            let proved = proved(&runner);
            // A rewrite can prove the goal in the same round that crosses the node limit.
            let stop = match &runner.stop_reason {
                _ if proved => "goal",
                Some(StopReason::Saturated) => "saturated",
                Some(StopReason::IterationLimit(_)) => "round_limit",
                Some(StopReason::NodeLimit(_)) => "node_limit",
                other => return Err(format!("unexpected stop {other:?}")),
            };
            // egg records an extra iteration when the goal hook stops it before search.
            let hook_stopped = matches!(runner.stop_reason, Some(StopReason::Other(_)));
            let rounds = runner.iterations.len() - usize::from(hook_stopped);
            let (_, answer) = Extractor::new(&runner.egraph, AstSize).find_best(runner.roots[0]);
            on_pass(Pass {
                answer: &answer,
                proved,
                rounds,
                stop,
            });
            if proved || self.goal.is_none() {
                break;
            }
            restart = Some(answer);
        }
        Ok(())
    }
}
