//! Mapping from item names to HIR indices for reporting signature/structure mismatch diagnostics
//! at declaration sites inside structures.

use fast_hash::FxHashMap;

/// Maps value names introduced in a pattern or declaration to their HIR indices.
pub(crate) type ValIdxEnv = FxHashMap<str_util::Name, sml_hir::Idx>;

/// Maps names introduced directly in a structure expression to their HIR indices.
#[derive(Debug, Default)]
pub(crate) struct IdxEnv {
  pub(crate) strs: FxHashMap<str_util::Name, (sml_hir::Idx, IdxEnv)>,
  pub(crate) tys: FxHashMap<str_util::Name, sml_hir::Idx>,
  pub(crate) vals: ValIdxEnv,
}

impl IdxEnv {
  /// Looks up a type at the given structure path + type name, returning `(ty_idx, str_idx)`,
  /// falling back to `default` (or the innermost resolved structure's index).
  pub(crate) fn get_ty(
    &self,
    default: sml_hir::Idx,
    path: &[&str_util::Name],
    last: &str_util::Name,
  ) -> (sml_hir::Idx, sml_hir::Idx) {
    let mut cur_idx = default;
    let mut cur_env = Some(self);
    for &name in path {
      match cur_env.and_then(|e| e.strs.get(name)) {
        Some((sub_idx, sub_env)) => {
          cur_idx = *sub_idx;
          cur_env = Some(sub_env);
        }
        None => {
          cur_env = None;
          break;
        }
      }
    }
    let ty_idx = cur_env.and_then(|e| e.tys.get(last).copied()).unwrap_or(cur_idx);
    (ty_idx, cur_idx)
  }
}
