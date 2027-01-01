//! Traversing the `Sym`s in an `Env`.

use sml_statics_types::ty::{BoundTyVarData, TyScheme, Tys};
use sml_statics_types::{env::Env, info::ValEnv, sym::Sym, util::ty_syms};

/// Calls `f` for every sym in the env.
///
/// Putting `f` last allows calls with the closure constructed at the call site to be formatted
/// across fewer lines.
pub(crate) fn get<F>(tys: &Tys, env: &Env, f: &mut F)
where
  F: FnMut(Sym),
{
  for (_, env) in env.str_env.iter() {
    get(tys, env, f);
  }
  for (_, ty_info) in env.ty_env.iter() {
    ty_scheme_syms(tys, &ty_info.ty_scheme, f);
    val_env_syms(tys, &ty_info.val_env, f);
  }
  for (_, val_info) in env.val_env.iter() {
    ty_scheme_syms(tys, &val_info.ty_scheme, f);
  }
}

fn val_env_syms<F: FnMut(Sym)>(tys: &Tys, val_env: &ValEnv, f: &mut F) {
  for (_, val_info) in val_env.iter() {
    ty_scheme_syms(tys, &val_info.ty_scheme, f);
  }
}

fn ty_scheme_syms<F: FnMut(Sym)>(tys: &Tys, ts: &TyScheme, f: &mut F) {
  for data in &ts.bound_vars {
    if let BoundTyVarData::FlexRecord(gfr) = data {
      for &row_ty in gfr.rows.values() {
        ty_syms(tys, row_ty, f);
      }
    }
  }
  ty_syms(tys, ts.ty, f);
}
