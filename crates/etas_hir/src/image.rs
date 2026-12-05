//! Export views of the same HIR. Compiler images preserve syntax query
//! indexes; execution images retain forward origins and executable identities.
use std::cell::Cell;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum HirImageMode {
    #[default]
    Compiler,
    Runtime,
}

thread_local! {
    static MODE: Cell<HirImageMode> = const { Cell::new(HirImageMode::Compiler) };
}

/// Applies to this synchronous serialization only, including nested HIR
/// owners. Nested exports restore their caller's view on return.
pub fn with_hir_image_mode<T>(mode: HirImageMode, encode: impl FnOnce() -> T) -> T {
    struct Restore(HirImageMode);
    impl Drop for Restore {
        fn drop(&mut self) {
            MODE.set(self.0);
        }
    }
    let _restore = Restore(MODE.replace(mode));
    encode()
}

pub(crate) fn compiler_indexes() -> bool {
    MODE.get() == HirImageMode::Compiler
}
