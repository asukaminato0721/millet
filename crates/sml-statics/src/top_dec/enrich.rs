//! Enrichment of various structures.

use crate::compatible::{eq_ty_fn, generalizes};
use crate::{error::ErrorKind, idx_env::IdxEnv, st::St};
use sml_statics_types::info::{IdStatus, TyInfo, ValInfo};
use sml_statics_types::{env::Env, item::Item};

pub(crate) fn get_env(
  st: &mut St<'_>,
  idx: sml_hir::Idx,
  general: &Env,
  idx_env: Option<&IdxEnv>,
  specific: &Env,
) {
  for (name, specific) in specific.str_env.iter() {
    match general.str_env.get(name) {
      Some(general) => {
        let (sub_idx, sub_idx_env) = match idx_env.and_then(|e| e.strs.get(name)) {
          Some((sub_idx, sub_idx_env)) => (*sub_idx, Some(sub_idx_env)),
          None => (idx, None),
        };
        get_env(st, sub_idx, general, sub_idx_env, specific);
      }
      None => st.err(idx, ErrorKind::Missing(Item::Struct, name.clone())),
    }
  }
  for (name, specific) in specific.ty_env.iter() {
    match general.ty_env.get(name) {
      Some(general) => {
        let ty_idx = idx_env.and_then(|e| e.tys.get(name).copied()).unwrap_or(idx);
        get_ty_info(st, ty_idx, general.clone(), specific.clone());
      }
      None => st.err(idx, ErrorKind::Missing(Item::Ty, name.clone())),
    }
  }
  for (name, specific) in specific.val_env.iter() {
    match general.val_env.get(name) {
      Some(general) => {
        let val_idx = idx_env.and_then(|e| e.vals.get(name).copied()).unwrap_or(idx);
        get_val_info(st, val_idx, general, specific, name);
      }
      None => st.err(idx, ErrorKind::Missing(Item::Val, name.clone())),
    }
  }
}

fn get_ty_info(st: &mut St<'_>, idx: sml_hir::Idx, mut general: TyInfo, specific: TyInfo) {
  eq_ty_fn(st, idx, specific.ty_scheme, general.ty_scheme.clone());
  if specific.val_env.is_empty() {
    return;
  }
  for (name, specific) in specific.val_env {
    match general.val_env.remove(&name) {
      Some(general) => {
        if !general.id_status.same_kind_as(specific.id_status) {
          st.err(idx, ErrorKind::WrongIdStatus(name.clone()));
        }
        eq_ty_fn(st, idx, specific.ty_scheme, general.ty_scheme.clone());
      }
      None => st.err(idx, ErrorKind::Missing(Item::Val, name.clone())),
    }
  }
  for (name, _) in general.val_env.iter() {
    st.err(idx, ErrorKind::Extra(Item::Val, name.clone()));
  }
}

fn get_val_info(
  st: &mut St<'_>,
  idx: sml_hir::Idx,
  general: &ValInfo,
  specific: &ValInfo,
  name: &str_util::Name,
) {
  generalizes(st, idx, &general.ty_scheme, &specific.ty_scheme);
  if !general.id_status.same_kind_as(specific.id_status)
    && !matches!(specific.id_status, IdStatus::Val)
  {
    st.err(idx, ErrorKind::WrongIdStatus(name.clone()));
  }
}
