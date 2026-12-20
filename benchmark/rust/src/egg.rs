use crate::{Backoff, Request};
use ::egg::{
    AstSize, BackoffScheduler, Extractor, FromOp, Id, Language, Pattern, PatternAst, RecExpr,
    Rewrite, Runner, StopReason, Symbol, SymbolLang,
};
use serde_json::{json, Value};
use std::{fmt, hint::black_box, str::FromStr};

::egg::define_language! {
    pub(super) enum Custom {
        "Add" = Add([Id; 2]),
        "And" = And([Id; 2]),
        "Eq" = Eq([Id; 2]),
        "Imp" = Imp([Id; 2]),
        "Inv" = Inv([Id; 1]),
        "Mul" = Mul([Id; 2]),
        "Ne" = Ne([Id; 2]),
        "Neg" = Neg([Id; 1]),
        "Not" = Not([Id; 1]),
        "Or" = Or([Id; 2]),
        "Pow" = Pow([Id; 2]),
        "Sub" = Sub([Id; 2]),
        "Bt" = Bt,
        "Bf" = Bf,
        Leaf(LeafToken),
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct LeafToken(Symbol);

impl FromStr for LeafToken {
    type Err = ();

    fn from_str(token: &str) -> Result<Self, Self::Err> {
        // A malformed nullary Sub must not fall through to the symbol namespace.
        let valid = if token == "Sub" {
            false
        } else if let Some(symbol) = token.strip_prefix('S') {
            symbol.bytes().all(|b| b.is_ascii_alphanumeric())
        } else if let Some(number) = token.strip_prefix('N') {
            let negative = number.strip_prefix('m');
            let digits = negative.unwrap_or(number);
            digits.bytes().all(|b| b.is_ascii_digit())
                && digits
                    .parse::<u64>()
                    .is_ok_and(|n| n <= i64::MAX as u64 + u64::from(negative.is_some()))
        } else {
            false
        };
        valid.then(|| Self(token.into())).ok_or(())
    }
}

impl fmt::Display for LeafToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl From<Custom> for SymbolLang {
    fn from(node: Custom) -> Self {
        use Custom::*;
        match node {
            Add(ids) => Self::new("Add", ids.into()),
            And(ids) => Self::new("And", ids.into()),
            Eq(ids) => Self::new("Eq", ids.into()),
            Imp(ids) => Self::new("Imp", ids.into()),
            Inv(ids) => Self::new("Inv", ids.into()),
            Mul(ids) => Self::new("Mul", ids.into()),
            Ne(ids) => Self::new("Ne", ids.into()),
            Neg(ids) => Self::new("Neg", ids.into()),
            Not(ids) => Self::new("Not", ids.into()),
            Or(ids) => Self::new("Or", ids.into()),
            Pow(ids) => Self::new("Pow", ids.into()),
            Sub(ids) => Self::new("Sub", ids.into()),
            Bt => Self::leaf("Bt"),
            Bf => Self::leaf("Bf"),
            Leaf(LeafToken(symbol)) => Self::leaf(symbol),
        }
    }
}

// egg's S-expression reader accepts a valid prefix; require the entire portable term.
fn parse<L: FromOp>(text: &str, pattern: bool) -> Result<RecExpr<L>, String>
where
    L::Error: fmt::Display,
{
    let mut rest = text.trim();
    let mut depth = 0usize;
    while let Some(&first) = rest.as_bytes().first() {
        match first {
            b'(' => {
                depth += 1;
                rest = &rest[1..];
            }
            b')' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or("unexpected closing parenthesis")?;
                rest = &rest[1..];
            }
            _ => {
                let end = rest
                    .find(|c: char| c.is_ascii_whitespace() || matches!(c, '(' | ')'))
                    .unwrap_or(rest.len());
                let (token, tail) = rest.split_at(end);
                let slot = pattern
                    && token.strip_prefix("?v").is_some_and(|digits| {
                        !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
                    });
                if !slot && !token.bytes().all(|b| b.is_ascii_alphanumeric()) {
                    return Err(format!("invalid portable token {token:?}"));
                }
                rest = tail;
            }
        }
        rest = rest.trim_start();
        if depth == 0 && !rest.is_empty() {
            return Err("trailing input after expression".into());
        }
    }
    if depth != 0 {
        return Err("missing closing parenthesis".into());
    }
    text.parse::<RecExpr<L>>().map_err(|e| e.to_string())
}

pub(super) struct Recipe<L: Language> {
    id: String,
    input_text: String,
    input: RecExpr<L>,
    goal: Option<RecExpr<L>>,
    rules: Vec<Rewrite<L, ()>>,
    budgets: Vec<usize>,
    backoff: Backoff,
    node_limit: usize,
    goal_hook: bool,
}

impl<L: Language + From<Custom> + fmt::Display + Send + Sync + 'static> Recipe<L> {
    pub(super) fn new(req: &Request) -> Result<Self, String> {
        // Both engines use the strict Custom grammar; only their stored nodes differ.
        let expr = |text: &str| {
            parse::<Custom>(text, false).map(|ast| ast.into_iter().map(L::from).collect())
        };
        let pattern = |text: &str| {
            use ::egg::ENodeOrVar::{ENode, Var};
            parse::<::egg::ENodeOrVar<Custom>>(text, true).map(|ast| {
                let ast: PatternAst<L> = ast
                    .into_iter()
                    .map(|node| match node {
                        ENode(node) => ENode(L::from(node)),
                        Var(var) => Var(var),
                    })
                    .collect();
                Pattern::new(ast)
            })
        };
        let input = expr(&req.input).map_err(|e| format!("input: {e}"))?;
        let goal = req
            .goal
            .as_deref()
            .map(expr)
            .transpose()
            .map_err(|e| format!("goal: {e}"))?;
        let rules = req
            .rules
            .iter()
            .enumerate()
            .map(|(i, (lhs, rhs))| {
                let name = format!("r{}", i + 1);
                let lhs = pattern(lhs).map_err(|e| format!("{name} left: {e}"))?;
                let rhs = pattern(rhs).map_err(|e| format!("{name} right: {e}"))?;
                Rewrite::new(name, lhs, rhs)
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            id: req.id.clone(),
            input_text: req.input.clone(),
            input,
            goal,
            rules,
            budgets: req.budgets.clone(),
            backoff: req.backoff,
            node_limit: req.node_limit,
            goal_hook: req.profile == "solve" && req.goal.is_some(),
        })
    }
}

fn reached<L: Language>(runner: &Runner<L, ()>) -> bool {
    runner
        .roots
        .get(1)
        .is_some_and(|&goal| runner.egraph.find(runner.roots[0]) == runner.egraph.find(goal))
}

impl<L: Language + fmt::Display + 'static> Recipe<L> {
    pub(super) fn solve(&self, mut trace: Option<&mut Vec<Value>>) -> Result<u64, String> {
        let mut previous = None;
        for (pass, &cap) in self.budgets.iter().enumerate() {
            let seed = previous.as_ref().map_or(&self.input, |(term, _)| term);
            let scheduler = BackoffScheduler::default()
                .with_initial_match_limit(self.backoff.match_limit)
                .with_ban_length(self.backoff.ban_length);
            let mut runner = Runner::default()
                .with_scheduler(scheduler)
                .with_iter_limit(cap)
                .with_node_limit(self.node_limit)
                .with_expr(seed);
            if let Some(goal) = &self.goal {
                runner = runner.with_expr(goal);
            }
            let initial_proved = reached(&runner);
            if self.goal_hook {
                runner = runner.with_hook(|r| {
                    if reached(r) {
                        Err("goal".into())
                    } else {
                        Ok(())
                    }
                });
            }
            let runner = runner.run(&self.rules);
            let proved = reached(&runner);
            let reason = runner
                .stop_reason
                .as_ref()
                .ok_or_else(|| format!("{}: egg did not report a stop", self.id))?;
            let (stop, resource_limit) = match reason {
                StopReason::Saturated => ("saturated", false),
                StopReason::IterationLimit(_) => ("iteration_limit", false),
                StopReason::NodeLimit(_) => ("node_limit", true),
                StopReason::TimeLimit(_) => ("time_limit", true),
                StopReason::Other(message) if message == "goal" => ("goal", false),
                StopReason::Other(_) => {
                    return Err(format!("{}: unexpected egg stop {reason:?}", self.id))
                }
            };
            let (cost, best) = Extractor::new(&runner.egraph, AstSize).find_best(runner.roots[0]);
            black_box(&best);
            let cost = cost as u64;
            let scalar = cost
                .checked_mul(2)
                .map(|n| n + u64::from(proved))
                .ok_or_else(|| format!("{}: egg extraction cost overflow", self.id))?;
            if let Some(trace) = trace.as_deref_mut() {
                // A stop from within an iteration is recorded even if it skipped search/apply.
                let partial = resource_limit
                    && runner
                        .iterations
                        .last()
                        .is_some_and(|last| last.stop_reason.is_some());
                let rounds = runner.iterations.len() - usize::from(partial || stop == "goal");
                let seed = if pass == 0 {
                    Value::String(self.input_text.clone())
                } else {
                    trace[trace.len() - 1]["answer"].clone()
                };
                trace.push(json!({
                    "seed": seed,
                    "initial_proved": initial_proved,
                    "proved": proved,
                    "answer": best.to_string(),
                    "cost": cost,
                    "rounds": rounds,
                    "stop": stop,
                    "native_stop": format!("{reason:?}"),
                    "memo": runner.egraph.total_size(),
                    "resource_limit": resource_limit,
                    "partial": partial,
                }));
            } else if resource_limit {
                return Err(format!("{}: egg pass {} hit {reason:?}", self.id, pass + 1));
            }
            if proved || self.goal.is_none() {
                return Ok(scalar);
            }
            previous = Some((best, scalar));
        }
        previous
            .map(|(_, scalar)| scalar)
            .ok_or_else(|| format!("{}: no egg passes", self.id))
    }
}
