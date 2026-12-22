//! RustCall entry points for Julia's cross-engine benchmarks.
//!
//! Julia sends one encoded problem per handle. The timed call returns a scalar;
//! separate diagnostic calls return the pass traces Julia checks before and
//! after timing. Julia runs Metatheory directly, outside this crate.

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

/// One job from Julia, with shared search limits and two spellings of its terms.
/// Both egg variants read `input`, `goal` and `rules`. Egglog installs the
/// `declarations` and reads the initial facts from `seed`.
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

/// A parsed problem owned by Julia for the lifetime of a trial.
///
/// The recipe survives across solves. Graphs and scheduler state do not.
/// Julia finalizes the handle after the last observation.
#[julia]
pub struct Prepared {
    inner: Work,
}

#[julia]
impl Prepared {
    /// Validate a JSON request and prepare the selected engine before timing.
    ///
    /// Kinds 0 and 1 select egg's `SymbolLang` and fixed-arity `Custom` nodes.
    /// Kind 2 is cold egglog, used to check kind 3 (prepared egglog). Only
    /// kinds 0, 1 and 3 contribute Rust timings.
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

    /// Allocate fresh egglog passes for `n` solves outside the timed region.
    /// Return the count or fail for a non-egglog handle or unused staged solves.
    #[julia]
    pub fn stage_egglog(&mut self, n: u64) -> Result<u64, String> {
        let Work::Log(recipe) = &mut self.inner else {
            return Err("expected an egglog recipe".into());
        };
        recipe.stage(n)?;
        Ok(n)
    }

    /// Run one timed solve without collecting a trace. Return twice the tree
    /// cost plus one if proved. Egglog consumes one previously staged solve.
    #[julia]
    pub fn solve_case(&mut self) -> Result<u64, String> {
        self.inner.solve(None)
    }

    /// Run an untimed solve and return the scalar and per-pass evidence as JSON.
    /// Egglog diagnostics stage their own graphs; do not stage them in Julia.
    #[julia]
    pub fn diagnostics(&mut self) -> Result<String, String> {
        if let Work::Log(recipe) = &mut self.inner {
            recipe.stage(1)?;
        }
        let mut passes = Vec::new();
        let scalar = self.inner.solve(Some(&mut passes))?;
        Ok(json!({"scalar": scalar, "passes": passes}).to_string())
    }

    /// Time `n` solves inside Rust for the two-round control's paired clocks.
    /// Julia times the enclosing call separately and stages all egglog solves
    /// in advance. Return total nanoseconds, not a per-solve median.
    #[julia]
    pub fn measure_ns(&mut self, n: u64) -> Result<u64, String> {
        let start = Instant::now();
        for _ in 0..n {
            black_box(self.inner.solve(None)?);
        }
        Ok(start.elapsed().as_nanos() as u64)
    }
}
