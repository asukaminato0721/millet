//! Generalization, one of the fundamental operations on types for the inference algorithm.

use crate::overload;
use crate::ty::{
  BoundTyVar, BoundTyVarData, BoundTyVars, MetaTyVarData, MetaTyVarDisplayData, Rank, RecordData,
  Ty, TyKind, TyScheme, TyVarKind, Tys, UnresolvedRecordMetaTyVar, UnsolvedMetaTyVarKind,
};
use fast_hash::FxHashMap;
use std::collections::BTreeMap;

pub(crate) type Result<T, E = UnresolvedRecordMetaTyVar> = std::result::Result<T, E>;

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

/// Generalizes a type into a type scheme, by replacing (any fixed vars from `fixed`) and (any meta
/// vars not already solved) that appear in the type with bound vars.
///
/// # Errors
///
/// If we couldn't generalize because there was an unresolved record meta ty var.
///
/// # Panics
///
/// Upon internal error.
pub fn get(tys: &mut Tys, fixed: FixedTyVars, ty: Ty) -> Result<TyScheme> {
  tys.force_delayed_adjustments();
  let mut st =
    St { fixed, meta: FxHashMap::default(), memo: FxHashMap::default(), bound: Vec::new(), tys };
  let ty = go(&mut st, ty, true)?;
  Ok(TyScheme { bound_vars: st.bound, ty })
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
  if fixed.0.is_empty() {
    return TyScheme { bound_vars: Vec::new(), ty };
  }
  let mut bound = Vec::<BoundTyVarData>::with_capacity(fixed.0.len());
  for (&fv, bv) in &mut fixed.0 {
    assert!(bv.is_none());
    let ty_var = tys.fixed_var_data[fv.to_usize()].ty_var.clone();
    let new_bv = BoundTyVar::add_to_binder(&mut bound, |_| BoundTyVarData::Named(ty_var));
    *bv = Some(new_bv);
  }
  let mut st = St { fixed, meta: FxHashMap::default(), memo: FxHashMap::default(), bound, tys };
  let ty = go(&mut st, ty, false).expect("should be no meta vars at all, much less record ones");
  assert!(st.meta.is_empty(), "should be no meta vars");
  TyScheme { bound_vars: st.bound, ty }
}

struct St<'a> {
  fixed: FixedTyVars,
  meta: FxHashMap<idx::Idx, BoundTyVar>,
  memo: FxHashMap<Ty, Ty>,
  bound: BoundTyVars,
  tys: &'a mut Tys,
}

fn go(st: &mut St<'_>, ty: Ty, check_levels: bool) -> Result<Ty> {
  let ty = st.tys.repr(ty);
  match ty.kind {
    // trivial base cases
    TyKind::None => Ok(Ty::NONE),
    TyKind::BoundVar => unreachable!("bound vars should be instantiated"),
    // interesting cases
    TyKind::MetaVar => {
      let MetaTyVarData::Unsolved(umv) = &st.tys.meta_var_data[ty.idx.to_usize()] else {
        unreachable!("repr returned solved meta var");
      };
      if !check_levels || !st.tys.is_generalizable(umv.rank) {
        return Ok(ty);
      }
      if let Some(&bv) = st.meta.get(&ty.idx) {
        return Ok(Ty::bound_var(bv));
      }
      match &umv.kind {
        UnsolvedMetaTyVarKind::Kind(kind) => match *kind {
          TyVarKind::Regular | TyVarKind::Equality => {
            let new_bv = BoundTyVar::add_to_binder(&mut st.bound, |_| BoundTyVarData::Kind(*kind));
            st.tys.unsolved_meta_var(ty).display = MetaTyVarDisplayData::Generalized(new_bv);
            st.meta.insert(ty.idx, new_bv);
            Ok(Ty::bound_var(new_bv))
          }
          TyVarKind::Overloaded(ov) => {
            let default = match ov {
              overload::Overload::Basic(b) => match b {
                overload::Basic::Int => Ty::INT,
                overload::Basic::Real => Ty::REAL,
                overload::Basic::Word => Ty::WORD,
                overload::Basic::String => Ty::STRING,
                overload::Basic::Char => Ty::CHAR,
              },
              // all composite overloads contain, and default to, int.
              overload::Overload::Composite(_) => Ty::INT,
            };
            // not necessary, but makes hover for ty better.
            st.tys.meta_var_data[ty.idx.to_usize()] = MetaTyVarData::Solved(default);
            Ok(default)
          }
        },
        // it is a user error if these haven't been solved by now.
        UnsolvedMetaTyVarKind::UnresolvedRecord(ur_mv) => Err(ur_mv.clone()),
      }
    }
    TyKind::FixedVar => match st.fixed.0.get_mut(&ty.idx) {
      None => Ok(ty),
      Some(&mut Some(bv)) => Ok(Ty::bound_var(bv)),
      Some(bv @ None) => {
        let fv = &st.tys.fixed_var_data[ty.idx.to_usize()];
        let kind = if fv.ty_var.is_equality() { TyVarKind::Equality } else { TyVarKind::Regular };
        let new_bv = BoundTyVar::add_to_binder(&mut st.bound, |_| BoundTyVarData::Kind(kind));
        *bv = Some(new_bv);
        Ok(Ty::bound_var(new_bv))
      }
    },
    // recursive cases
    TyKind::Record | TyKind::Con | TyKind::Fn => {
      let meta = st.tys.composite_meta(ty);
      if check_levels {
        if !st.tys.is_generalizable(meta.level_new) {
          return Ok(ty);
        }
      } else if meta.level_old == Rank::CLOSED {
        return Ok(ty);
      }
      if let Some(&res) = st.memo.get(&ty) {
        return Ok(res);
      }
      let res = match ty.kind {
        TyKind::Record => {
          let rows = st.tys.record.get_data(ty.idx).clone();
          let mut changed = false;
          let mut new_rows = RecordData::new();
          for (lab, child) in rows {
            let new_child = go(st, child, check_levels)?;
            if new_child != child {
              changed = true;
            }
            new_rows.insert(lab, new_child);
          }
          if changed {
            st.tys.record(new_rows)
          } else {
            if check_levels {
              st.tys.tighten_composite_level(ty);
            }
            ty
          }
        }
        TyKind::Con => {
          let sym = st.tys.con.get_data(ty.idx).sym;
          let len = st.tys.con.get_data(ty.idx).args.len();
          let mut changed = false;
          let mut new_args = Vec::with_capacity(len);
          for i in 0..len {
            let child = st.tys.con.get_data(ty.idx).args[i];
            let new_child = go(st, child, check_levels)?;
            if new_child != child {
              changed = true;
            }
            new_args.push(new_child);
          }
          if changed {
            st.tys.con(new_args, sym)
          } else {
            if check_levels {
              st.tys.tighten_composite_level(ty);
            }
            ty
          }
        }
        TyKind::Fn => {
          let data = st.tys.fn_.get_data(ty.idx);
          let (param, res) = (data.param, data.res);
          let new_param = go(st, param, check_levels)?;
          let new_res = go(st, res, check_levels)?;
          if new_param != param || new_res != res {
            st.tys.fun(new_param, new_res)
          } else {
            if check_levels {
              st.tys.tighten_composite_level(ty);
            }
            ty
          }
        }
        _ => unreachable!(),
      };
      st.memo.insert(ty, res);
      Ok(res)
    }
  }
}
