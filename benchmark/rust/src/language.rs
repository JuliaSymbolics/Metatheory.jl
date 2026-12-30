// `RustEngines.jl` replaces this file with the operators of the theories it compares.
use egg::{define_language, Symbol};

define_language! {
    pub enum Custom {
        "Bt" = Bt,
        "Bf" = Bf,
        Leaf(Symbol),
    }
}
