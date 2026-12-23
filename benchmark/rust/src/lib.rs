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

#[derive(Clone, Copy, Deserialize)]
struct Backoff {
    match_limit: usize,
    ban_length: usize,
}

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Engine {
    EggSym,
    EggCustom,
    Egglog,
}

/// One job from Julia, with shared search limits and two spellings of its terms.
/// Both egg variants read `input`, `goal` and `rules`. egglog installs the
/// `declarations` and inserts `seed`.
#[derive(Deserialize)]
struct Request {
    engine: Engine,
    id: String,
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
    /// Parse a JSON request for the engine it names.
    #[julia]
    pub fn new(request: &str) -> Result<Self, String> {
        let req: Request = serde_json::from_str(request).map_err(|e| format!("request: {e}"))?;
        let inner = match req.engine {
            Engine::EggSym => Recipe::new(&req).map(Work::Sym),
            Engine::EggCustom => Recipe::new(&req).map(Work::Custom),
            Engine::Egglog => LogCase::new(&req).map(|log| Work::Log(Box::new(log))),
        }
        .map_err(|e| format!("{}: {e}", req.id))?;
        Ok(Self { inner })
    }

    /// Prepare fresh egglog graphs for the next solve. Egg has nothing to prepare.
    #[julia]
    pub fn stage(&mut self) -> Result<(), String> {
        match &mut self.inner {
            Work::Log(log) => log.stage(),
            _ => Ok(()),
        }
    }

    /// Run one timed solve without collecting a trace. Return twice the tree
    /// cost plus one if proved. egglog consumes the staged graphs.
    #[julia]
    pub fn solve_case(&mut self) -> Result<u64, String> {
        self.inner.solve(None)
    }

    /// Stage and run an untimed solve. Return its scalar and a trace of each pass as JSON.
    #[julia]
    pub fn diagnostics(&mut self) -> Result<String, String> {
        self.stage()?;
        let mut passes = Vec::new();
        let scalar = self.inner.solve(Some(&mut passes))?;
        Ok(json!({"scalar": scalar, "passes": passes}).to_string())
    }
}
