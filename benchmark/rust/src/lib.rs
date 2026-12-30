//! RustCall entry points for the egg and egglog benchmarks.

mod egg;
mod egglog;
mod language;

use rustcall_julia_macros::julia;
use serde::Deserialize;
use serde_json::{json, Value};
use std::{fmt::Display, hint::black_box};

#[derive(Clone, Copy, Deserialize)]
struct Backoff {
    match_limit: usize,
    ban_length: usize,
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Engine {
    EggSym,
    EggCustom,
    Egglog,
}

/// One case from Julia. egg reads `input`, `goal` and `rules`. egglog reads `declarations` and `seed`, and uses
/// `goal` only to tell whether the case is a proof. It has no limit on nodes, so it ignores `node_limit`.
#[derive(Deserialize)]
struct Request {
    engine: Engine,
    rounds: Vec<usize>,
    backoff: Backoff,
    node_limit: usize,
    input: String,
    goal: Option<String>,
    rules: Vec<(String, String)>,
    declarations: String,
    seed: String,
}

/// What one pass did. Only `diagnostics` writes the answer as text, so the clock never includes it.
struct Pass<'a> {
    answer: &'a dyn Display,
    proved: bool,
    rounds: usize,
    stop: &'static str,
}

trait Solver {
    /// Prepare fresh graphs for the next solve, if the engine can.
    fn stage(&mut self) -> Result<(), String> {
        Ok(())
    }

    /// Run one pass per round limit, until the goal is proved. Without a goal, run one pass.
    /// A pass starts from the smallest term of the pass before.
    fn solve(&mut self, on_pass: &mut dyn FnMut(Pass)) -> Result<(), String>;
}

/// A parsed request. Every solve starts from fresh graphs and schedulers.
#[julia]
pub struct Prepared {
    solver: Box<dyn Solver>,
}

#[julia]
impl Prepared {
    #[julia]
    pub fn new(request: &str) -> Result<Self, String> {
        let request: Request = serde_json::from_str(request).map_err(|e| e.to_string())?;
        let solver: Box<dyn Solver> = match request.engine {
            Engine::EggSym => Box::new(egg::Egg::<::egg::SymbolLang>::new(request)?),
            Engine::EggCustom => Box::new(egg::Egg::<language::Custom>::new(request)?),
            Engine::Egglog => Box::new(egglog::Egglog::new(request)?),
        };
        Ok(Self { solver })
    }

    #[julia]
    pub fn stage(&mut self) -> Result<(), String> {
        self.solver.stage()
    }

    #[julia]
    pub fn solve_case(&mut self) -> Result<(), String> {
        self.solver.solve(&mut |pass| {
            black_box(pass.answer);
        })
    }

    /// Stage and solve once. Return what each pass did, as JSON.
    #[julia]
    pub fn diagnostics(&mut self) -> Result<String, String> {
        self.solver.stage()?;
        let mut passes = Vec::new();
        self.solver.solve(&mut |pass| {
            passes.push(json!({
                "answer": pass.answer.to_string(),
                "proved": pass.proved,
                "rounds": pass.rounds,
                "stop": pass.stop,
            }))
        })?;
        Ok(Value::from(passes).to_string())
    }
}
