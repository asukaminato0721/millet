//! Utilities.

use crate::ty::{BoundTyVar, BoundTyVars, RecordData, Ty, TyKind, TyScheme, TyVarKind, Tys};
use crate::{St, overload, sym::Sym};
use fast_hash::{FxHashMap, FxHashSet};

/// Gets the type from a special constructor aka literal.
pub fn get_scon(st: &mut St, scon: &sml_hir::SCon, idx: sml_hir::Idx) -> Ty {
  // we could have all of these return the basic overloads, but there are no overloads for `char` or
  // `string`, so just return the primitive types themselves for those.
  let basic = match scon {
    sml_hir::SCon::Char(_) => return Ty::CHAR,
    sml_hir::SCon::String(_) => return Ty::STRING,
    sml_hir::SCon::Int(_) => overload::Basic::Int,
    sml_hir::SCon::Real(_) => overload::Basic::Real,
    sml_hir::SCon::Word(_) => overload::Basic::Word,
  };
  let ov = overload::Overload::from(basic);
  let kind = TyVarKind::Overloaded(ov);
  let ret = st.tys.meta_var(kind);
  if let Some(notes) = &mut st.notes {
    notes.introduce_overloaded(ret, idx, ov);
  }
  ret
}

/// Instantiates the type scheme's type with new meta type vars, according to the bound vars of the
/// type scheme.
pub fn instantiate(tys: &mut Tys, ty_scheme: &TyScheme) -> Ty {
  if ty_scheme.bound_vars.is_empty() || !tys.has_bound_vars(ty_scheme.ty) {
    return ty_scheme.ty;
  }
  let subst: Vec<_> =
    ty_scheme.bound_vars.iter().map(|data| tys.meta_var(data.ty_var_kind())).collect();
  let mut ret = ty_scheme.ty;
  apply_bv(tys, &subst, &mut ret);
  ret
}

/// Apply the subst for bound type variables. All bound variables must be defined by the subst.
pub fn apply_bv(tys: &mut Tys, subst: &[Ty], ty: &mut Ty) {
  if subst.is_empty() || !tys.has_bound_vars(*ty) {
    return;
  }
  let mut memo = FxHashMap::<Ty, Ty>::default();
  *ty = apply_bv_go(tys, subst, &mut memo, *ty);
}

fn apply_bv_go(tys: &mut Tys, subst: &[Ty], memo: &mut FxHashMap<Ty, Ty>, ty: Ty) -> Ty {
  if !tys.has_bound_vars(ty) {
    return ty;
  }
  if ty.kind == TyKind::BoundVar {
    return *BoundTyVar::from_idx(ty.idx).index_into(subst);
  }
  if let Some(&cached) = memo.get(&ty) {
    return cached;
  }
  let res = match ty.kind {
    TyKind::Record => {
      let rows = tys.record.get_data(ty.idx).clone();
      let mut new_rows = RecordData::new();
      for (lab, child) in rows {
        new_rows.insert(lab, apply_bv_go(tys, subst, memo, child));
      }
      tys.record(new_rows)
    }
    TyKind::Con => {
      let sym = tys.con.get_data(ty.idx).sym;
      let len = tys.con.get_data(ty.idx).args.len();
      let mut new_args = Vec::with_capacity(len);
      for i in 0..len {
        let arg = tys.con.get_data(ty.idx).args[i];
        new_args.push(apply_bv_go(tys, subst, memo, arg));
      }
      tys.con(new_args, sym)
    }
    TyKind::Fn => {
      let data = tys.fn_.get_data(ty.idx);
      let (param, res) = (data.param, data.res);
      let param = apply_bv_go(tys, subst, memo, param);
      let res = apply_bv_go(tys, subst, memo, res);
      tys.fun(param, res)
    }
    TyKind::None | TyKind::BoundVar | TyKind::MetaVar | TyKind::FixedVar => {
      unreachable!("non-composite types handled above")
    }
  };
  memo.insert(ty, res);
  res
}

/// Calls `f` for each `Sym` in `ty`.
pub fn ty_syms<F: FnMut(Sym)>(tys: &Tys, ty: Ty, f: &mut F) {
  let mut seen = FxHashSet::<Ty>::default();
  ty_syms_go(tys, &mut seen, ty, f);
}

fn ty_syms_go<F: FnMut(Sym)>(tys: &Tys, seen: &mut FxHashSet<Ty>, ty: Ty, f: &mut F) {
  let ty = tys.repr_ref(ty);
  match ty.kind {
    // trivial base cases
    TyKind::None | TyKind::BoundVar | TyKind::MetaVar | TyKind::FixedVar => {}
    // recursive cases
    TyKind::Con => {
      if !seen.insert(ty) {
        return;
      }
      let data = tys.con.get_data(ty.idx);
      for &arg in &data.args {
        ty_syms_go(tys, seen, arg, f);
      }
      f(data.sym);
    }
    TyKind::Record => {
      if !seen.insert(ty) {
        return;
      }
      for &row_ty in tys.record.get_data(ty.idx).values() {
        ty_syms_go(tys, seen, row_ty, f);
      }
    }
    TyKind::Fn => {
      if !seen.insert(ty) {
        return;
      }
      let data = tys.fn_.get_data(ty.idx);
      ty_syms_go(tys, seen, data.param, f);
      ty_syms_go(tys, seen, data.res, f);
    }
  }
}

/// Returns a ty scheme with the given bound vars, whose type is the constructor type given by the
/// symbol applied to the bound vars as the arguments.
pub fn n_ary_con(tys: &mut Tys, bound_vars: BoundTyVars, sym: Sym) -> TyScheme {
  let args: Vec<_> =
    BoundTyVar::iter_for(bound_vars.iter()).map(|(bv, _)| Ty::bound_var(bv)).collect();
  let ty = tys.con(args, sym);
  TyScheme { bound_vars, ty }
}
