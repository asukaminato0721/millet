//! Unification: given two types, figuring out whether they are "compatible", and if so, how.

use crate::sym::{Sym, Syms};
use crate::ty::{
  MetaTyVarData, RecordData, Ty, TyData, TyKind, TyVarKind, Tys, UnsolvedMetaTyVarKind,
};
use crate::{equality, notes::Notes, overload};
use fast_hash::FxHashSet;
use std::collections::BTreeSet;

/// An error when unifying.
#[derive(Debug)]
pub enum Error {
  /// A circularity error.
  Circularity(Circularity),
  /// A incompatible error.
  Incompatible(Incompatible),
}

/// A type was circular.
#[derive(Debug)]
pub struct Circularity {
  /// This ty, a meta var, appears in `ty`.
  pub meta_var: Ty,
  /// Contains `meta_var`, but is not equal to `meta_var`.
  pub ty: Ty,
}

/// A reason why types were incompatible.
#[derive(Debug)]
#[expect(missing_docs)]
pub enum Incompatible {
  FixedTyVar(sml_hir::TyVar, sml_hir::TyVar),
  MismatchedRows { missing: BTreeSet<sml_hir::Lab>, extra: BTreeSet<sml_hir::Lab> },
  Con(Sym, Sym),
  HeadMismatch(Ty, Ty),
  OverloadCon(overload::Overload, Sym),
  OverloadUnify(overload::Overload, overload::Overload),
  OverloadRecord(overload::Overload, RecordData),
  OverloadHeadMismatch(overload::Overload, Ty),
  UnresolvedRecordMissingRow(sml_hir::Lab),
  UnresolvedRecordHeadMismatch(RecordData, Ty),
  NotEqTy(Ty, equality::NotEqTy),
}

impl From<Incompatible> for Error {
  fn from(val: Incompatible) -> Self {
    Self::Incompatible(val)
  }
}

/// Unifies two types, updating `tys` as necessary to record how.
///
/// # Errors
///
/// If the types couldn't be unified.
///
/// # Panics
///
/// If the types contain bound variables.
pub fn unify(
  notes: &mut Option<Notes>,
  tys: &mut Tys,
  syms: &Syms,
  want: Ty,
  got: Ty,
) -> Result<(), Error> {
  let mut seen = FxHashSet::<(Ty, Ty)>::default();
  unify_go(notes, tys, syms, &mut seen, 0, want, got)
}

fn ordered_pair(a: Ty, b: Ty) -> (Ty, Ty) {
  if a < b { (a, b) } else { (b, a) }
}

fn unify_go(
  notes: &mut Option<Notes>,
  tys: &mut Tys,
  syms: &Syms,
  seen: &mut FxHashSet<(Ty, Ty)>,
  depth: u32,
  want: Ty,
  got: Ty,
) -> Result<(), Error> {
  let want = tys.repr(want);
  let got = tys.repr(got);
  // if `Ty`s are `==`, they are semantically the same type, because of interning.
  if want == got {
    return Ok(());
  }
  match (want.kind, got.kind) {
    (TyKind::None, _) | (_, TyKind::None) => Ok(()),
    (TyKind::BoundVar, _) | (_, TyKind::BoundVar) => {
      unreachable!("bound vars should be instantiated")
    }
    (TyKind::MetaVar, _) => unify_mv(notes, tys, syms, seen, depth, want, got),
    (_, TyKind::MetaVar) => unify_mv(notes, tys, syms, seen, depth, got, want),
    (TyKind::FixedVar, TyKind::FixedVar) => {
      // already checked not equal
      let want_fv = tys.fixed_var_data[want.idx.to_usize()].ty_var.clone();
      let got_fv = tys.fixed_var_data[got.idx.to_usize()].ty_var.clone();
      Err(Incompatible::FixedTyVar(want_fv, got_fv).into())
    }
    (TyKind::Record, TyKind::Record) => {
      if depth >= 2 && !seen.insert(ordered_pair(want, got)) {
        return Ok(());
      }
      let want_rows = tys.record.get_data(want.idx).clone();
      let mut got_rows = tys.record.get_data(got.idx).clone();
      let mut missing = BTreeSet::<sml_hir::Lab>::default();
      for (lab, want_ty) in want_rows {
        match got_rows.remove(&lab) {
          None => {
            missing.insert(lab);
          }
          Some(got_ty) => unify_go(notes, tys, syms, seen, depth + 1, want_ty, got_ty)?,
        }
      }
      if got_rows.is_empty() && missing.is_empty() {
        Ok(())
      } else {
        let extra: BTreeSet<_> = got_rows.into_keys().collect();
        Err(Incompatible::MismatchedRows { missing, extra }.into())
      }
    }
    (TyKind::Con, TyKind::Con) => {
      if depth >= 2 && !seen.insert(ordered_pair(want, got)) {
        return Ok(());
      }
      let want_sym = tys.con.get_data(want.idx).sym;
      let got_sym = tys.con.get_data(got.idx).sym;
      if want_sym != got_sym {
        return Err(Incompatible::Con(want_sym, got_sym).into());
      }
      let len = tys.con.get_data(want.idx).args.len();
      assert_eq!(len, tys.con.get_data(got.idx).args.len());
      for i in 0..len {
        let want_arg = tys.con.get_data(want.idx).args[i];
        let got_arg = tys.con.get_data(got.idx).args[i];
        unify_go(notes, tys, syms, seen, depth + 1, want_arg, got_arg)?;
      }
      Ok(())
    }
    (TyKind::Fn, TyKind::Fn) => {
      if depth >= 2 && !seen.insert(ordered_pair(want, got)) {
        return Ok(());
      }
      let want_data = tys.fn_.get_data(want.idx);
      let (want_param, want_res) = (want_data.param, want_data.res);
      let got_data = tys.fn_.get_data(got.idx);
      let (got_param, got_res) = (got_data.param, got_data.res);
      unify_go(notes, tys, syms, seen, depth + 1, want_param, got_param)?;
      unify_go(notes, tys, syms, seen, depth + 1, want_res, got_res)
    }
    _ => Err(Incompatible::HeadMismatch(want, got).into()),
  }
}

/// unifies mv, which is currently canonically unsolved, with ty.
fn unify_mv(
  notes: &mut Option<Notes>,
  tys: &mut Tys,
  syms: &Syms,
  seen: &mut FxHashSet<(Ty, Ty)>,
  depth: u32,
  mv: Ty,
  ty: Ty,
) -> Result<(), Error> {
  debug_assert_eq!(tys.repr_ref(mv), mv);
  debug_assert_eq!(tys.repr_ref(ty), ty);
  debug_assert!(matches!(tys.data(mv), TyData::UnsolvedMetaVar(_)));
  // allow solving to itself as a no-op.
  if mv == ty {
    return Ok(());
  }
  // occurs check before solving.
  if tys.occurs(mv, ty) {
    return Err(Error::Circularity(Circularity { meta_var: mv, ty }));
  }
  let (mv_rank, mv_kind) = match &tys.meta_var_data[mv.idx.to_usize()] {
    MetaTyVarData::Unsolved(umv) => (umv.rank, umv.kind.clone()),
    MetaTyVarData::Solved(_) => unreachable!("mv must be canonically unsolved"),
  };
  // lazily update the level of ty to be no higher than mv_rank.
  tys.update_level(mv_rank, ty);
  // check that ty is compatible with what that meta var currently is.
  match mv_kind {
    UnsolvedMetaTyVarKind::Kind(kind) => match kind {
      // mv is a regular meta var, allowing all types.
      TyVarKind::Regular => {}
      // mv is an equality meta var. ty must be an equality ty as well.
      TyVarKind::Equality => match equality::get_ty(syms, tys, ty) {
        Ok(()) => {}
        Err(e) => return Err(Incompatible::NotEqTy(ty, e).into()),
      },
      // mv is an overloaded meta var. ty must be compatible with the overload.
      TyVarKind::Overloaded(ov) => match tys.data(ty) {
        // ignore.
        TyData::None => {}
        // none of these are overloaded types.
        TyData::BoundVar(_) | TyData::FixedVar(_) | TyData::Record(_) | TyData::Fn(_) => {
          return Err(Incompatible::OverloadHeadMismatch(ov, ty).into());
        }
        // ty is a con. the con must be compatible with the overload.
        TyData::Con(data) => {
          if ov.as_basics().iter().any(|&ov| syms.overloads()[ov].contains(&data.sym)) {
            assert!(data.args.is_empty(), "overloaded syms do not have ty args");
          } else {
            return Err(Incompatible::OverloadCon(ov, data.sym).into());
          }
        }
        // ty is an unsolved meta var. it must now be an overloaded meta var.
        TyData::UnsolvedMetaVar(ty_unsolved) => {
          let ty_ov = match ty_unsolved.kind {
            UnsolvedMetaTyVarKind::Kind(kind) => match kind {
              // ty is a regular meta var, allowing all types.
              TyVarKind::Regular => ov,
              // ty is an equality meta var. mv must be an equality overload.
              TyVarKind::Equality => match equality::get_ty(syms, tys, mv) {
                Ok(()) => ov,
                Err(e) => return Err(Incompatible::NotEqTy(mv, e).into()),
              },
              // ty is an overloaded meta var as well. the overloads must be compatible.
              TyVarKind::Overloaded(ty_ov) => match ov.unify(ty_ov) {
                Some(ty_ov) => ty_ov,
                None => return Err(Incompatible::OverloadUnify(ov, ty_ov).into()),
              },
            },
            // ty is an unresolved record. no overload is an unresolved record.
            UnsolvedMetaTyVarKind::UnresolvedRecord(ur) => {
              return Err(Incompatible::OverloadRecord(ov, ur.rows).into());
            }
          };
          // make ty an overloaded meta var.
          if let Some(notes) = notes {
            notes.overload(ty, ty_ov);
          }
          tys.unsolved_meta_var(ty).kind =
            UnsolvedMetaTyVarKind::Kind(TyVarKind::Overloaded(ty_ov));
        }
      },
    },
    // mv is an unresolved record ty var (i.e. from a `...` pattern). ty must have the rows gotten
    // so far.
    UnsolvedMetaTyVarKind::UnresolvedRecord(mut want) => match tys.data(ty) {
      // ignore.
      TyData::None => {}
      // none of these are record types.
      TyData::BoundVar(_) | TyData::FixedVar(_) | TyData::Con(_) | TyData::Fn(_) => {
        return Err(Incompatible::UnresolvedRecordHeadMismatch(want.rows, ty).into());
      }
      // ty is a record. it should have every label in the currently resolved rows, and the
      // corresponding types for those rows should unify.
      TyData::Record(mut got_rows) => {
        for (lab, want) in want.rows {
          match got_rows.remove(&lab) {
            None => return Err(Incompatible::UnresolvedRecordMissingRow(lab).into()),
            Some(got) => unify_go(notes, tys, syms, seen, depth + 1, want, got)?,
          }
        }
      }
      // ty is an unsolved meta var as well. it must now be a unresolved record meta var.
      TyData::UnsolvedMetaVar(ty_unsolved) => {
        match ty_unsolved.kind {
          UnsolvedMetaTyVarKind::Kind(kind) => match kind {
            // ty is a regular meta var, allowing all types.
            TyVarKind::Regular => {}
            // ty is an equality meta var. the types in the rows so far must be all equality types
            // as well. mv contains those rows.
            TyVarKind::Equality => match equality::get_ty(syms, tys, mv) {
              Ok(()) => {}
              Err(e) => return Err(Incompatible::NotEqTy(mv, e).into()),
            },
            // ty is an overloaded meta var. no overload is a record type.
            TyVarKind::Overloaded(ov) => {
              return Err(Incompatible::OverloadRecord(ov, want.rows).into());
            }
          },
          // ty is an unresolved record meta var as well. merge the rows, and for those rows that
          // appeared in both, unify the types.
          UnsolvedMetaTyVarKind::UnresolvedRecord(got) => {
            for (lab, got) in got.rows {
              if let Some(&want) = want.rows.get(&lab) {
                unify_go(notes, tys, syms, seen, depth + 1, want, got)?;
              }
              want.rows.insert(lab, got);
            }
          }
        }
        let ty_rank = tys.unsolved_meta_var(ty).rank;
        for &row_ty in want.rows.values() {
          tys.update_level(ty_rank, row_ty);
        }
        if let Some(notes) = notes {
          notes.record(ty, want.clone());
        }
        tys.unsolved_meta_var(ty).kind = UnsolvedMetaTyVarKind::UnresolvedRecord(want);
      }
    },
  }
  // solve mv to ty. mv is already known to be canonically an unsolved meta var.
  if let Some(notes) = notes {
    notes.solve(mv, ty);
  }
  tys.meta_var_data[mv.idx.to_usize()] = MetaTyVarData::Solved(ty);
  Ok(())
}
