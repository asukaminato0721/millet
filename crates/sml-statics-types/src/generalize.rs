//! Generalization, one of the fundamental operations on types for the inference algorithm.

use crate::ty::{
  BoundTyVar, BoundTyVarData, BoundTyVars, GenFlexRecord, MetaTyVarData, MetaTyVarDisplayData,
  RecordData, RecordSpine, Ty, TyData, TyKind, TyScheme, TyVarKind, Tys, UnsolvedMetaTyVarKind,
  default_overload_ty,
};
use crate::util::apply_bv;
use fast_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

/// A sequence of fixed type variables, e.g. the `('foo, 'bar)` in `val ('foo, 'bar) quz = ...`
#[derive(Debug, Default, Clone)]
pub struct FixedTyVars(BTreeMap<idx::Idx, Option<BoundTyVar>>);

impl FixedTyVars {
  /// Pushes the fixed ty var to this.
  ///
  /// # Panics
  ///
  /// If this is not a fixed ty var or if it was already inserted.
  pub fn push(&mut self, fv: Ty) {
    assert!(matches!(fv.kind, TyKind::FixedVar));
    assert!(self.0.insert(fv.idx, None).is_none());
  }

  /// Iterates over the fixed ty vars.
  pub fn iter(&self) -> impl Iterator<Item = Ty> {
    self.0.iter().map(|(&idx, _)| Ty { kind: TyKind::FixedVar, idx })
  }
}

/// The result of generalizing a type.
#[derive(Debug)]
pub struct Generalized {
  /// The resulting type scheme.
  pub ty_scheme: TyScheme,
  /// Overloaded meta variables whose defaulting was deferred because they appeared inside an
  /// unresolved record, along with the spines that kept them deferred.
  pub deferred_overloads: Vec<(Ty, Vec<RecordSpine>)>,
}

/// Generalizes a type into a type scheme, by replacing (any fixed vars from `fixed`) and (any meta
/// vars not already solved) that appear in the type with bound vars.
///
/// When `generalize_flex` is true, generalizable unresolved record meta vars are converted into
/// generalized flexible record binders sharing their underlying spines. When false (e.g. for
/// expansive expressions), unresolved records and meta vars reachable through their rows are left
/// ungeneralized so they can be resolved later without triggering spurious value-restriction
/// errors.
///
/// # Panics
///
/// Upon internal error.
pub fn get(tys: &mut Tys, fixed: FixedTyVars, ty: Ty, generalize_flex: bool) -> Generalized {
  let mut flex_overloads = FxHashMap::<idx::Idx, Vec<RecordSpine>>::default();
  let mut blocked = FxHashSet::<idx::Idx>::default();
  tys.unsolved_meta_vars(ty, &mut |mv, data| {
    if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = &data.kind {
      if !generalize_flex {
        blocked.insert(mv.idx);
      }
      for &row_ty in ur.rows.values() {
        tys.unsolved_meta_vars(row_ty, &mut |inner_mv, inner_data| {
          if !generalize_flex {
            blocked.insert(inner_mv.idx);
          }
          if let UnsolvedMetaTyVarKind::Kind(TyVarKind::Overloaded(_)) = inner_data.kind {
            flex_overloads.entry(inner_mv.idx).or_default().push(ur.spine);
          }
        });
      }
    }
  });
  let mut meta = FxHashMap::<idx::Idx, Option<BoundTyVar>>::default();
  let mut deferred_overloads = Vec::<(Ty, Vec<RecordSpine>)>::new();
  // assigning 'ranks' to meta vars is all in service of allowing `meta` to be computed efficiently.
  // if we did not, we would have to traverse a whole `Env` to know what ty vars are present in it,
  // and subtract those vars from the vars in `ty`.
  tys.unsolved_meta_vars(ty, &mut |mv, data| {
    if tys.is_generalizable(data.rank) {
      if let Some(spines) = flex_overloads.remove(&mv.idx) {
        deferred_overloads.push((mv, spines));
        blocked.insert(mv.idx);
      } else if !blocked.contains(&mv.idx) {
        meta.insert(mv.idx, None);
      }
    }
  });
  let mut st =
    St { fixed, meta, generalized_mvs: Vec::new(), has_flex: false, bound: Vec::new(), tys };
  let mut ty = go(&mut st, ty);
  if st.has_flex {
    let mut regular = Vec::with_capacity(st.bound.len());
    let mut flex = Vec::new();
    let mut old_to_new_idx = vec![0usize; st.bound.len()];
    for (old_i, data) in st.bound.into_iter().enumerate() {
      match data {
        BoundTyVarData::FlexRecord(_) => {
          flex.push((old_i, data));
        }
        BoundTyVarData::Kind(_) | BoundTyVarData::Named(_) => {
          old_to_new_idx[old_i] = regular.len();
          regular.push(data);
        }
      }
    }
    let num_regular = regular.len();
    for (k, (old_i, data)) in flex.into_iter().enumerate() {
      old_to_new_idx[old_i] = num_regular + k;
      regular.push(data);
    }
    let remap: Vec<Ty> =
      old_to_new_idx.iter().map(|&new_i| Ty::bound_var(BoundTyVar::new(new_i))).collect();
    apply_bv(st.tys, &remap, &mut ty);
    for data in &mut regular {
      if let BoundTyVarData::FlexRecord(gfr) = data {
        for row_ty in gfr.rows.values_mut() {
          apply_bv(st.tys, &remap, row_ty);
        }
      }
    }
    for (mv, old_bv) in st.generalized_mvs {
      let new_bv = BoundTyVar::new(old_to_new_idx[old_bv.to_usize()]);
      st.tys.unsolved_meta_var(mv).display = MetaTyVarDisplayData::Generalized(new_bv);
    }
    st.bound = regular;
  }
  Generalized { ty_scheme: TyScheme { bound_vars: st.bound, ty }, deferred_overloads }
}

/// Generalizes a type **without meta vars** into a type scheme, by replacing any fixed vars from
/// `fixed` in the type with bound vars. Note that the returned type scheme always quantifies
/// **exactly** the vars from `fixed`, even if they do not appear in the type.
///
/// Use this to:
///
/// - Explicitly create a ty scheme with the written arity, e.g. to support phantom types.
/// - Preserve the order of fixed type vars for the bound ty var binders.
///
/// # Panics
///
/// If it has a bug.
pub fn get_fixed(tys: &mut Tys, mut fixed: FixedTyVars, ty: Ty) -> TyScheme {
  let mut bound = Vec::<BoundTyVarData>::with_capacity(fixed.0.len());
  for (&fv, bv) in &mut fixed.0 {
    assert!(bv.is_none());
    let ty_var = tys.fixed_var_data[fv.to_usize()].ty_var.clone();
    let new_bv = BoundTyVar::add_to_binder(&mut bound, |_| BoundTyVarData::Named(ty_var));
    *bv = Some(new_bv);
  }
  let mut st = St {
    fixed,
    meta: FxHashMap::default(),
    generalized_mvs: Vec::new(),
    has_flex: false,
    bound,
    tys,
  };
  let ty = go(&mut st, ty);
  assert!(st.meta.is_empty(), "should be no meta vars");
  TyScheme { bound_vars: st.bound, ty }
}

struct St<'a> {
  fixed: FixedTyVars,
  meta: FxHashMap<idx::Idx, Option<BoundTyVar>>,
  generalized_mvs: Vec<(Ty, BoundTyVar)>,
  has_flex: bool,
  bound: BoundTyVars,
  tys: &'a mut Tys,
}

fn go(st: &mut St<'_>, ty: Ty) -> Ty {
  let (ty, data) = st.tys.canonicalize(ty);
  match data {
    // interesting cases
    TyData::UnsolvedMetaVar(umv) => match st.meta.get(&ty.idx).copied() {
      None => ty,
      Some(Some(bv)) => Ty::bound_var(bv),
      Some(None) => match umv.kind {
        UnsolvedMetaTyVarKind::Kind(kind) => match kind {
          TyVarKind::Regular | TyVarKind::Equality => {
            let new_bv = BoundTyVar::add_to_binder(&mut st.bound, |_| BoundTyVarData::Kind(kind));
            st.tys.unsolved_meta_var(ty).display = MetaTyVarDisplayData::Generalized(new_bv);
            st.generalized_mvs.push((ty, new_bv));
            st.meta.insert(ty.idx, Some(new_bv));
            Ty::bound_var(new_bv)
          }
          TyVarKind::Overloaded(ov) => {
            let default = default_overload_ty(ov);
            // not necessary, but makes hover for ty better.
            st.tys.meta_var_data[ty.idx.to_usize()] = MetaTyVarData::Solved(default);
            default
          }
        },
        UnsolvedMetaTyVarKind::UnresolvedRecord(ur) => {
          let rows: RecordData =
            ur.rows.into_iter().map(|(lab, row_ty)| (lab, go(st, row_ty))).collect();
          let gfr = GenFlexRecord { spine: ur.spine, rows, equality: ur.equality };
          let new_bv =
            BoundTyVar::add_to_binder(&mut st.bound, |_| BoundTyVarData::FlexRecord(gfr));
          st.has_flex = true;
          st.meta.insert(ty.idx, Some(new_bv));
          Ty::bound_var(new_bv)
        }
      },
    },
    TyData::FixedVar(fv) => match st.fixed.0.get_mut(&ty.idx) {
      None => ty,
      Some(&mut Some(bv)) => Ty::bound_var(bv),
      Some(bv @ None) => {
        let kind = if fv.ty_var.is_equality() { TyVarKind::Equality } else { TyVarKind::Regular };
        let new_bv = BoundTyVar::add_to_binder(&mut st.bound, |_| BoundTyVarData::Kind(kind));
        *bv = Some(new_bv);
        Ty::bound_var(new_bv)
      }
    },
    // trivial base cases
    TyData::BoundVar(_) => unreachable!("bound vars should be instantiated"),
    TyData::None => Ty::NONE,
    // recursive cases
    TyData::Record(rows) => {
      let rows = rows.into_iter().map(|(lab, ty)| (lab, go(st, ty))).collect();
      st.tys.record(rows)
    }
    TyData::Con(data) => {
      let args = data.args.into_iter().map(|ty| go(st, ty)).collect();
      st.tys.con(args, data.sym)
    }
    TyData::Fn(data) => {
      let param = go(st, data.param);
      let res = go(st, data.res);
      st.tys.fun(param, res)
    }
  }
}
