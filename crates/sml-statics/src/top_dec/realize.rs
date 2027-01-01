//! Type realizations.

use fast_hash::FxHashMap;
use sml_statics_types::env::Env;
use sml_statics_types::sym::SymValEnv;
use sml_statics_types::ty::{Ty, TyData, TyScheme, Tys};
use sml_statics_types::{info::ValEnv, sym::Sym, util::apply_bv};

/// A type realization.
#[derive(Debug, Default)]
pub(crate) struct TyRealization(FxHashMap<Sym, TyScheme>);

impl TyRealization {
  pub(crate) fn clear(&mut self) {
    self.0.clear();
  }

  /// Inserts the mapping from `sym` to `ty_scheme`.
  ///
  /// Callers **must** ensure `sym` has the same arity as `ty_scheme`.
  ///
  /// Panics if this overwrites an existing `Sym`.
  pub(crate) fn insert(&mut self, sym: Sym, ty_scheme: TyScheme) {
    assert!(self.0.insert(sym, ty_scheme).is_none());
  }
}

pub(crate) fn get_env(tys: &mut Tys, subst: &TyRealization, env: &mut Env) {
  let mut memo = FxHashMap::<Ty, Ty>::default();
  get_env_go(tys, subst, &mut memo, env);
}

fn get_env_go(tys: &mut Tys, subst: &TyRealization, memo: &mut FxHashMap<Ty, Ty>, env: &mut Env) {
  for (_, env) in env.str_env.iter_mut() {
    get_env_go(tys, subst, memo, env);
  }
  for (_, ty_info) in env.ty_env.iter_mut() {
    get_ty(tys, subst, memo, &mut ty_info.ty_scheme.ty);
    get_val_env_go(tys, subst, memo, &mut ty_info.val_env);
  }
  get_val_env_go(tys, subst, memo, &mut env.val_env);
}

fn get_val_env_go(
  tys: &mut Tys,
  subst: &TyRealization,
  memo: &mut FxHashMap<Ty, Ty>,
  val_env: &mut ValEnv,
) {
  for (_, val_info) in val_env.iter_mut() {
    get_ty(tys, subst, memo, &mut val_info.ty_scheme.ty);
  }
}

pub(crate) fn get_sym_val_env(tys: &mut Tys, subst: &TyRealization, val_env: &mut SymValEnv) {
  let mut memo = FxHashMap::<Ty, Ty>::default();
  for (_, val_info) in val_env.iter_mut() {
    get_ty(tys, subst, &mut memo, &mut val_info.ty_scheme.ty);
  }
}

fn get_ty(tys: &mut Tys, subst: &TyRealization, memo: &mut FxHashMap<Ty, Ty>, ty: &mut Ty) {
  let orig = *ty;
  if let Some(&cached) = memo.get(&orig) {
    *ty = cached;
    return;
  }
  match tys.data(orig) {
    // interesting case
    TyData::Con(mut data) => {
      for ty in &mut data.args {
        get_ty(tys, subst, memo, ty);
      }
      match subst.0.get(&data.sym) {
        None => *ty = tys.con(data.args, data.sym),
        Some(ty_scheme) => {
          if data.args.len() == ty_scheme.bound_vars.len() {
            *ty = ty_scheme.ty;
            apply_bv(tys, &data.args, ty);
          } else if cfg!(debug_assertions) {
            // not sure if this is actually reachable given how we construct the `TyRealization` and
            // how we've checked everything that were now applying the realization to.
            unreachable!("malformed TyRealization");
          }
        }
      }
      memo.insert(orig, *ty);
    }
    // trivial base cases
    TyData::None | TyData::BoundVar(_) | TyData::UnsolvedMetaVar(_) | TyData::FixedVar(_) => {}
    // recursive cases
    TyData::Record(mut rows) => {
      for ty in rows.values_mut() {
        get_ty(tys, subst, memo, ty);
      }
      *ty = tys.record(rows);
      memo.insert(orig, *ty);
    }
    TyData::Fn(mut data) => {
      get_ty(tys, subst, memo, &mut data.param);
      get_ty(tys, subst, memo, &mut data.res);
      *ty = tys.fun(data.param, data.res);
      memo.insert(orig, *ty);
    }
  }
}
