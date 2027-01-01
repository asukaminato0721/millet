//! Unification: given two types, figuring out whether they are "compatible", and if so, how.

use crate::sym::{Sym, Syms};
use crate::ty::{
  MetaTyVarData, MetaTyVarRank, RecordData, RecordSpineData, Ty, TyData, TyKind, TyVarKind, Tys,
  UnsolvedMetaTyVarData, UnsolvedMetaTyVarKind,
};
use crate::{equality, notes::Notes, overload};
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
  let (want, want_data) = tys.canonicalize(want);
  let (got, got_data) = tys.canonicalize(got);
  // if `Ty`s are `==`, they are semantically the same type, because of interning.
  if want == got {
    return Ok(());
  }
  match (want_data, got_data) {
    (TyData::None, _) | (_, TyData::None) => Ok(()),
    (TyData::BoundVar(_), _) | (_, TyData::BoundVar(_)) => {
      unreachable!("bound vars should be instantiated")
    }
    (TyData::UnsolvedMetaVar(umv), _) => unify_mv(notes, tys, syms, want, umv, got),
    (_, TyData::UnsolvedMetaVar(umv)) => unify_mv(notes, tys, syms, got, umv, want),
    (TyData::FixedVar(want), TyData::FixedVar(got)) => {
      // already checked not equal
      Err(Incompatible::FixedTyVar(want.ty_var, got.ty_var).into())
    }
    (TyData::Record(want_rows), TyData::Record(mut got_rows)) => {
      let mut missing = BTreeSet::<sml_hir::Lab>::default();
      for (lab, want_ty) in want_rows {
        match got_rows.remove(&lab) {
          None => {
            missing.insert(lab);
          }
          Some(got_ty) => unify(notes, tys, syms, want_ty, got_ty)?,
        }
      }
      if got_rows.is_empty() && missing.is_empty() {
        Ok(())
      } else {
        let extra: BTreeSet<_> = got_rows.into_keys().collect();
        Err(Incompatible::MismatchedRows { missing, extra }.into())
      }
    }
    (TyData::Con(want), TyData::Con(got)) => {
      if want.sym != got.sym {
        return Err(Incompatible::Con(want.sym, got.sym).into());
      }
      assert_eq!(want.args.len(), got.args.len());
      for (&want, &got) in want.args.iter().zip(got.args.iter()) {
        unify(notes, tys, syms, want, got)?;
      }
      Ok(())
    }
    (TyData::Fn(want), TyData::Fn(got)) => {
      unify(notes, tys, syms, want.param, got.param)?;
      unify(notes, tys, syms, want.res, got.res)
    }
    _ => Err(Incompatible::HeadMismatch(want, got).into()),
  }
}

/// unifies mv, which is currently unsolved and has data `mv_data`, which describes the
/// restrictions if any on it, with ty.
fn unify_mv(
  notes: &mut Option<Notes>,
  tys: &mut Tys,
  syms: &Syms,
  mv: Ty,
  mv_data: UnsolvedMetaTyVarData,
  ty: Ty,
) -> Result<(), Error> {
  debug_assert!(matches!(tys.data(mv), TyData::UnsolvedMetaVar(_)));
  debug_assert_eq!(tys.canonicalize(mv).0, mv);
  debug_assert_eq!(tys.canonicalize(ty).0, ty);
  // make sure we're trying to solve the right ty.
  let ty = {
    let mut tmp = ty;
    while let TyKind::MetaVar = tmp.kind {
      match &tys.meta_var_data[tmp.idx.to_usize()] {
        MetaTyVarData::Solved(new_ty) => tmp = *new_ty,
        MetaTyVarData::Unsolved(_) => break,
      }
    }
    tmp
  };
  // allow solving to itself as a no-op.
  if mv == ty {
    return Ok(());
  }
  // adjust the ranks for meta vars in ty, and also fail if the occurs check fails.
  match adjust_mv_ranks(tys, mv, &mv_data, ty) {
    Ok(()) => {}
    Err(()) => return Err(Error::Circularity(Circularity { meta_var: mv, ty })),
  }
  // check that ty is compatible with what that meta var currently is.
  match mv_data.kind {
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
      // ty is a record. it should have every label in the spine so far, and the corresponding
      // types for the known rows should unify.
      TyData::Record(got_rows) => {
        let missing_lab = match tys.spine_data(want.spine) {
          RecordSpineData::Open { labels, .. } => {
            labels.iter().find(|&lab| !got_rows.contains_key(lab)).cloned()
          }
          RecordSpineData::Closed { .. } | RecordSpineData::Link(_) => {
            unreachable!("unsolved UnresolvedRecord should have an open spine")
          }
        };
        if let Some(lab) = missing_lab {
          return Err(Incompatible::UnresolvedRecordMissingRow(lab).into());
        }
        if want.equality {
          match equality::get_ty(syms, tys, ty) {
            Ok(()) => {}
            Err(e) => return Err(Incompatible::NotEqTy(ty, e).into()),
          }
        }
        for (lab, want_ty) in want.rows {
          let got_ty = *got_rows.get(&lab).expect("checked spine labels are subset of got_rows");
          unify(notes, tys, syms, want_ty, got_ty)?;
        }
        if matches!(tys.meta_var_data[mv.idx.to_usize()], MetaTyVarData::Solved(_)) {
          return unify(notes, tys, syms, mv, ty);
        }
        if let Some(notes) = notes {
          notes.solve(mv, ty);
        }
        tys.meta_var_data[mv.idx.to_usize()] = MetaTyVarData::Solved(ty);
        let closed_labels: BTreeSet<_> = got_rows.into_keys().collect();
        tys.close_spine(want.spine, &closed_labels, mv);
        return Ok(());
      }
      // ty is an unsolved meta var as well. it must now be a unresolved record meta var.
      TyData::UnsolvedMetaVar(ty_unsolved) => {
        for &row_ty in want.rows.values() {
          if occurs(tys, ty, row_ty) {
            return Err(Error::Circularity(Circularity { meta_var: ty, ty: mv }));
          }
        }
        match ty_unsolved.kind {
          UnsolvedMetaTyVarKind::Kind(kind) => match kind {
            // ty is a regular meta var, allowing all types.
            TyVarKind::Regular => {}
            // ty is an equality meta var. the types in the rows so far must be all equality types
            // as well.
            TyVarKind::Equality => {
              if let Err(e) = equality::get_record(syms, tys, &want.rows) {
                return Err(Incompatible::NotEqTy(mv, e).into());
              }
              want.equality = true;
            }
            // ty is an overloaded meta var. no overload is a record type.
            TyVarKind::Overloaded(ov) => {
              return Err(Incompatible::OverloadRecord(ov, want.rows).into());
            }
          },
          // ty is an unresolved record meta var as well. merge the rows and spines, and for those
          // rows that appeared in both, unify the types.
          UnsolvedMetaTyVarKind::UnresolvedRecord(got) => {
            if want.equality
              && !got.equality
              && let Err(e) = equality::get_record(syms, tys, &got.rows)
            {
              return Err(Incompatible::NotEqTy(ty, e).into());
            }
            if got.equality
              && !want.equality
              && let Err(e) = equality::get_record(syms, tys, &want.rows)
            {
              return Err(Incompatible::NotEqTy(mv, e).into());
            }
            want.equality |= got.equality;
            for (lab, got_ty) in got.rows {
              if let Some(&want_ty) = want.rows.get(&lab) {
                unify(notes, tys, syms, want_ty, got_ty)?;
              }
              want.rows.insert(lab, got_ty);
            }
            if matches!(tys.meta_var_data[mv.idx.to_usize()], MetaTyVarData::Solved(_))
              || matches!(tys.meta_var_data[ty.idx.to_usize()], MetaTyVarData::Solved(_))
            {
              return unify(notes, tys, syms, mv, ty);
            }
            want.spine = tys.union_spines(want.spine, got.spine, want.idx);
          }
        }
        if ty_unsolved.rank < mv_data.rank {
          for &row_ty in want.rows.values() {
            lower_mv_ranks(tys, ty_unsolved.rank, row_ty);
          }
        }
        if let Some(notes) = notes {
          notes.record(ty, want.clone());
        }
        let spine = want.spine;
        tys.unsolved_meta_var(ty).kind = UnsolvedMetaTyVarKind::UnresolvedRecord(want);
        tys.spine_register_mv(spine, ty);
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

/// adjust the ranks of all unsolved meta vars in `ty` to be no higher than the rank of the meta var
/// with the given unsolved data, which is about to be solved to `ty`. also check this meta var does
/// not appear in `ty` (the "occurs check").
fn adjust_mv_ranks(
  tys: &mut Tys,
  mv: Ty,
  mv_data: &UnsolvedMetaTyVarData,
  ty: Ty,
) -> Result<(), ()> {
  let (ty, data) = tys.canonicalize(ty);
  match data {
    // the interesting case
    TyData::UnsolvedMetaVar(ty_mv_unsolved) => {
      if mv == ty {
        return Err(());
      }
      if mv_data.rank < ty_mv_unsolved.rank {
        tys.unsolved_meta_var(ty).rank = mv_data.rank;
      }
      if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = ty_mv_unsolved.kind {
        for (_, row_ty) in ur.rows {
          adjust_mv_ranks(tys, mv, mv_data, row_ty)?;
        }
      }
      Ok(())
    }
    // no-op base cases
    TyData::None | TyData::BoundVar(_) | TyData::FixedVar(_) => Ok(()),
    // recursive cases
    TyData::Record(rows) => {
      for (_, ty) in rows {
        adjust_mv_ranks(tys, mv, mv_data, ty)?;
      }
      Ok(())
    }
    TyData::Con(data) => {
      for ty in data.args {
        adjust_mv_ranks(tys, mv, mv_data, ty)?;
      }
      Ok(())
    }
    TyData::Fn(data) => {
      adjust_mv_ranks(tys, mv, mv_data, data.param)?;
      adjust_mv_ranks(tys, mv, mv_data, data.res)?;
      Ok(())
    }
  }
}

fn occurs(tys: &Tys, mv: Ty, ty: Ty) -> bool {
  let (ty, data) = tys.canonicalize(ty);
  match data {
    TyData::UnsolvedMetaVar(umv) => {
      if mv == ty {
        return true;
      }
      if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = umv.kind {
        return ur.rows.values().any(|&row_ty| occurs(tys, mv, row_ty));
      }
      false
    }
    TyData::None | TyData::BoundVar(_) | TyData::FixedVar(_) => false,
    TyData::Record(rows) => rows.values().any(|&row_ty| occurs(tys, mv, row_ty)),
    TyData::Con(data) => data.args.into_iter().any(|arg| occurs(tys, mv, arg)),
    TyData::Fn(data) => occurs(tys, mv, data.param) || occurs(tys, mv, data.res),
  }
}

fn lower_mv_ranks(tys: &mut Tys, max_rank: MetaTyVarRank, ty: Ty) {
  let (ty, data) = tys.canonicalize(ty);
  match data {
    TyData::UnsolvedMetaVar(umv) => {
      if max_rank < umv.rank {
        tys.unsolved_meta_var(ty).rank = max_rank;
      }
      if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = umv.kind {
        for (_, row_ty) in ur.rows {
          lower_mv_ranks(tys, max_rank, row_ty);
        }
      }
    }
    TyData::None | TyData::BoundVar(_) | TyData::FixedVar(_) => {}
    TyData::Record(rows) => {
      for (_, row_ty) in rows {
        lower_mv_ranks(tys, max_rank, row_ty);
      }
    }
    TyData::Con(data) => {
      for arg in data.args {
        lower_mv_ranks(tys, max_rank, arg);
      }
    }
    TyData::Fn(data) => {
      lower_mv_ranks(tys, max_rank, data.param);
      lower_mv_ranks(tys, max_rank, data.res);
    }
  }
}
