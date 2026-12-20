mod egg;
mod egglog;

use ::egg::SymbolLang;
use egg::{Custom, Recipe};
use egglog::LogCase;
use rustcall_julia_macros::julia;
use serde::Deserialize;
use serde_json::{json, Value};
use std::{hint::black_box, time::Instant};

#[derive(Clone, Copy, Deserialize)]
struct Backoff {
    match_limit: usize,
    ban_length: usize,
}

#[derive(Deserialize)]
struct Request {
    id: String,
    profile: String,
    budgets: Vec<usize>,
    backoff: Backoff,
    node_limit: usize,
    input: String,
    goal: Option<String>,
    rules: Vec<(String, String)>,
    declarations: String,
    seed: String,
}

enum Work {
    Sym(Recipe<SymbolLang>),
    Custom(Recipe<Custom>),
    Log(Box<LogCase>),
}

impl Work {
    fn solve(&mut self, trace: Option<&mut Vec<Value>>) -> Result<u64, String> {
        match self {
            Self::Sym(recipe) => recipe.solve(trace),
            Self::Custom(recipe) => recipe.solve(trace),
            Self::Log(recipe) => recipe.solve(trace),
        }
    }
}

#[julia]
pub struct Prepared {
    inner: Work,
}

#[julia]
impl Prepared {
    #[julia]
    pub fn new(kind: u64, data: &[u8]) -> Result<Self, String> {
        fn require_send<T: Send>() {}
        require_send::<Prepared>();
        let req: Request = serde_json::from_slice(data).map_err(|e| format!("request: {e}"))?;
        if !matches!(req.profile.as_str(), "solve" | "fixed-2")
            || req.budgets.is_empty()
            || req.budgets.contains(&0)
            || req.node_limit == 0
            || req.backoff.match_limit == 0
            || req.backoff.ban_length == 0
            || !matches!(req.goal.as_deref(), None | Some("Bt"))
        {
            return Err(format!("{}: invalid solve contract", req.id));
        }
        let inner = match kind {
            0 => Recipe::new(&req).map(Work::Sym),
            1 => Recipe::new(&req).map(Work::Custom),
            2 | 3 => LogCase::new(&req, kind == 3).map(|log| Work::Log(Box::new(log))),
            _ => Err(format!("unknown engine {kind}")),
        }
        .map_err(|e| format!("{}: {e}", req.id))?;
        Ok(Self { inner })
    }

    #[julia]
    pub fn stage_egglog(&mut self, n: u64) -> Result<u64, String> {
        let Work::Log(recipe) = &mut self.inner else {
            return Err("expected an egglog recipe".into());
        };
        recipe.stage(n)?;
        Ok(n)
    }

    #[julia]
    pub fn solve_case(&mut self) -> Result<u64, String> {
        self.inner.solve(None)
    }

    #[julia]
    pub fn diagnostics(&mut self) -> Result<String, String> {
        if let Work::Log(recipe) = &mut self.inner {
            recipe.stage(1)?;
        }
        let mut passes = Vec::new();
        let scalar = self.inner.solve(Some(&mut passes))?;
        Ok(json!({"scalar": scalar, "passes": passes}).to_string())
    }

    #[julia]
    pub fn measure_ns(&mut self, n: u64) -> Result<u64, String> {
        let start = Instant::now();
        for _ in 0..n {
            black_box(self.inner.solve(None)?);
        }
        Ok(start.elapsed().as_nanos() as u64)
    }
}
