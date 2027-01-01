//! Semantic types.

#![allow(clippy::module_name_repetitions)]

use crate::{data, overload, sym::Sym};
use fast_hash::FxHashSet;
use std::collections::BTreeMap;

/// Storage of all the semantic types.
///
/// - TODO should this really implement Clone?
#[derive(Debug, Clone)]
pub struct Tys {
  level: Rank,
  to_be_level_adjusted: Vec<Ty>,
  visit_gen: u32,
  pub(crate) meta_var_data: Vec<MetaTyVarData>,
  pub(crate) fixed_var_data: Vec<FixedTyVarData>,
  pub(crate) record: data::Map<RecordData, CompositeMeta>,
  pub(crate) con: data::Map<ConData, CompositeMeta>,
  pub(crate) fn_: data::Map<FnData, CompositeMeta>,
}

impl Default for Tys {
  fn default() -> Self {
    let mut ret = Self {
      level: Rank::TOP,
      to_be_level_adjusted: Vec::new(),
      visit_gen: 0,
      meta_var_data: Vec::new(),
      fixed_var_data: Vec::new(),
      record: data::Map::default(),
      con: data::Map::default(),
      fn_: data::Map::default(),
    };
    // @sync(special_sym_order)
    for (sym, ty) in [
      (Sym::EXN, Ty::EXN),
      (Sym::INT, Ty::INT),
      (Sym::WORD, Ty::WORD),
      (Sym::REAL, Ty::REAL),
      (Sym::CHAR, Ty::CHAR),
      (Sym::STRING, Ty::STRING),
      (Sym::BOOL, Ty::BOOL),
    ] {
      assert_eq!(ret.con(Vec::new(), sym), ty);
    }
    // @sync(pre_make_unit)
    assert_eq!(ret.record(RecordData::new()), Ty::UNIT);
    ret
  }
}

impl Tys {
  /// Returns a fresh meta type variable with the given kind.
  pub fn meta_var(&mut self, kind: TyVarKind) -> Ty {
    self.mv(UnsolvedMetaTyVarKind::Kind(kind))
  }

  /// Returns a fresh unresolved record meta type variable with the given rows.
  pub fn unresolved_record(&mut self, rows: RecordData, idx: sml_hir::Idx) -> Ty {
    let level = self.level;
    for &row_ty in rows.values() {
      self.update_level(level, row_ty);
    }
    let ur = UnresolvedRecordMetaTyVar { rows, idx };
    self.mv(UnsolvedMetaTyVarKind::UnresolvedRecord(ur))
  }

  fn mv(&mut self, kind: UnsolvedMetaTyVarKind) -> Ty {
    let ret = Ty { kind: TyKind::MetaVar, idx: idx::Idx::new(self.meta_var_data.len()) };
    let umv = UnsolvedMetaTyVarData {
      rank: self.level,
      display: MetaTyVarDisplayData::Unknown,
      visit_gen: 0,
      kind,
    };
    self.meta_var_data.push(MetaTyVarData::Unsolved(umv));
    ret
  }

  /// Returns a fresh fixed type variable from the HIR type variable.
  pub fn fixed_var(&mut self, ty_var: sml_hir::TyVar, src: TyVarSrc) -> Ty {
    let ret = Ty { kind: TyKind::FixedVar, idx: idx::Idx::new(self.fixed_var_data.len()) };
    self.fixed_var_data.push(FixedTyVarData { rank: self.level, ty_var, src });
    ret
  }

  /// Returns the unique record type for the data.
  pub fn record(&mut self, data: RecordData) -> Ty {
    let mut level = Rank::CLOSED;
    let mut has_bound_vars = false;
    for &ty in data.values() {
      level = level.max(self.level_old(ty));
      has_bound_vars |= self.has_bound_vars(ty);
    }
    let meta = CompositeMeta::new(level, has_bound_vars);
    Ty { kind: TyKind::Record, idx: self.record.get_idx(data, meta) }
  }

  /// Returns the unique constructor type for the data.
  pub fn con(&mut self, args: Vec<Ty>, sym: Sym) -> Ty {
    let mut level = Rank::CLOSED;
    let mut has_bound_vars = false;
    for &ty in &args {
      level = level.max(self.level_old(ty));
      has_bound_vars |= self.has_bound_vars(ty);
    }
    let meta = CompositeMeta::new(level, has_bound_vars);
    let data = ConData { args, sym };
    Ty { kind: TyKind::Con, idx: self.con.get_idx(data, meta) }
  }

  /// Returns the unique function type for the data.
  pub fn fun(&mut self, param: Ty, res: Ty) -> Ty {
    let level = self.level_old(param).max(self.level_old(res));
    let has_bound_vars = self.has_bound_vars(param) || self.has_bound_vars(res);
    let meta = CompositeMeta::new(level, has_bound_vars);
    let data = FnData { param, res };
    Ty { kind: TyKind::Fn, idx: self.fn_.get_idx(data, meta) }
  }

  /// Returns the data for this type.
  #[must_use]
  pub fn data(&self, ty: Ty) -> TyData {
    self.canonicalize(ty).1
  }

  /// Returns the "canonical" `Ty` that represents this, and its data.
  ///
  /// For many types this will be the type passed in itself, but if e.g. `ty` was a meta var that is
  /// solved to another type, we will return that other type.
  #[must_use]
  pub fn canonicalize(&self, ty: Ty) -> (Ty, TyData) {
    let ty = self.repr_ref(ty);
    let data = match ty.kind {
      TyKind::None => TyData::None,
      TyKind::BoundVar => TyData::BoundVar(BoundTyVar(ty.idx)),
      TyKind::MetaVar => match &self.meta_var_data[ty.idx.to_usize()] {
        MetaTyVarData::Unsolved(data) => TyData::UnsolvedMetaVar(data.clone()),
        MetaTyVarData::Solved(_) => unreachable!("repr_ref returned solved meta var"),
      },
      TyKind::FixedVar => TyData::FixedVar(self.fixed_var_data[ty.idx.to_usize()].clone()),
      TyKind::Record => TyData::Record(self.record.get_data(ty.idx).clone()),
      TyKind::Con => TyData::Con(self.con.get_data(ty.idx).clone()),
      TyKind::Fn => TyData::Fn(self.fn_.get_data(ty.idx).clone()),
    };
    (ty, data)
  }

  /// Follows `Solved` links without mutating.
  pub(crate) fn repr_ref(&self, mut ty: Ty) -> Ty {
    while ty.kind == TyKind::MetaVar {
      match self.meta_var_data[ty.idx.to_usize()] {
        MetaTyVarData::Solved(new_ty) => ty = new_ty,
        MetaTyVarData::Unsolved(_) => break,
      }
    }
    ty
  }

  /// Follows `Solved` links with path compression, returning the canonical `Ty`.
  pub(crate) fn repr(&mut self, mut ty: Ty) -> Ty {
    let start = ty;
    while ty.kind == TyKind::MetaVar {
      match self.meta_var_data[ty.idx.to_usize()] {
        MetaTyVarData::Solved(new_ty) => ty = new_ty,
        MetaTyVarData::Unsolved(_) => break,
      }
    }
    let mut cur = start;
    while cur != ty {
      let MetaTyVarData::Solved(next) = self.meta_var_data[cur.idx.to_usize()] else {
        unreachable!("intermediate node on repr chain must be solved");
      };
      self.meta_var_data[cur.idx.to_usize()] = MetaTyVarData::Solved(ty);
      cur = next;
    }
    ty
  }

  /// Enters a new generalization level (e.g. when entering a `val` declaration).
  pub fn enter_level(&mut self) {
    self.level = Rank(self.level.0 + 1);
  }

  /// Leaves the current generalization level (e.g. right before generalizing a `val` declaration).
  pub fn leave_level(&mut self) {
    debug_assert!(self.level > Rank::TOP);
    self.level = Rank(self.level.0 - 1);
  }

  /// Returns whether `ty` structurally contains any `BoundVar`.
  #[must_use]
  pub(crate) fn has_bound_vars(&self, ty: Ty) -> bool {
    match ty.kind {
      TyKind::BoundVar => true,
      TyKind::None | TyKind::MetaVar | TyKind::FixedVar => false,
      TyKind::Record | TyKind::Con | TyKind::Fn => self.composite_meta(ty).has_bound_vars,
    }
  }

  /// Returns the `level_old` upper bound for `ty` (following `Solved` links).
  pub(crate) fn level_old(&self, ty: Ty) -> Rank {
    let ty = self.repr_ref(ty);
    match ty.kind {
      TyKind::None | TyKind::BoundVar => Rank::CLOSED,
      TyKind::FixedVar => self.fixed_var_data[ty.idx.to_usize()].rank,
      TyKind::MetaVar => match &self.meta_var_data[ty.idx.to_usize()] {
        MetaTyVarData::Unsolved(umv) => umv.rank,
        MetaTyVarData::Solved(_) => unreachable!("repr_ref returned solved meta var"),
      },
      TyKind::Record | TyKind::Con | TyKind::Fn => self.composite_meta(ty).level_old,
    }
  }

  pub(crate) fn composite_meta(&self, ty: Ty) -> &CompositeMeta {
    match ty.kind {
      TyKind::Record => self.record.get_meta(ty.idx),
      TyKind::Con => self.con.get_meta(ty.idx),
      TyKind::Fn => self.fn_.get_meta(ty.idx),
      _ => unreachable!("not a composite type"),
    }
  }

  pub(crate) fn composite_meta_mut(&mut self, ty: Ty) -> &mut CompositeMeta {
    match ty.kind {
      TyKind::Record => self.record.get_meta_mut(ty.idx),
      TyKind::Con => self.con.get_meta_mut(ty.idx),
      TyKind::Fn => self.fn_.get_meta_mut(ty.idx),
      _ => unreachable!("not a composite type"),
    }
  }

  /// Lazily updates the level of `ty` so that it does not exceed `level`.
  pub(crate) fn update_level(&mut self, level: Rank, ty: Ty) {
    let ty = self.repr(ty);
    match ty.kind {
      TyKind::None | TyKind::BoundVar | TyKind::FixedVar => {}
      TyKind::MetaVar => {
        let MetaTyVarData::Unsolved(umv) = &mut self.meta_var_data[ty.idx.to_usize()] else {
          unreachable!("repr returned solved meta var");
        };
        if level < umv.rank {
          umv.rank = level;
          if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = &umv.kind {
            let rows: Vec<Ty> = ur.rows.values().copied().collect();
            for row_ty in rows {
              self.update_level(level, row_ty);
            }
          }
        }
      }
      TyKind::Record | TyKind::Con | TyKind::Fn => {
        let meta = self.composite_meta_mut(ty);
        if level < meta.level_new {
          let needs_push = meta.level_new == meta.level_old;
          meta.level_new = level;
          if needs_push {
            self.to_be_level_adjusted.push(ty);
          }
        }
      }
    }
  }

  /// Forces pending delayed level adjustments for types whose `level_old > self.level`.
  ///
  /// Types with `level_old <= self.level` cannot contain any meta vars generalizable at the current
  /// level, so their adjustments remain delayed for an outer generalization.
  pub(crate) fn force_delayed_adjustments(&mut self) {
    if self.to_be_level_adjusted.is_empty() {
      return;
    }
    let cur = self.level;
    let queue = std::mem::take(&mut self.to_be_level_adjusted);
    let mut keep = Vec::new();
    for ty in queue {
      self.adjust_one(&mut keep, cur, ty);
    }
    debug_assert_eq!(self.to_be_level_adjusted, Vec::new());
    self.to_be_level_adjusted = keep;
  }

  fn adjust_one(&mut self, keep: &mut Vec<Ty>, cur: Rank, ty: Ty) {
    let meta = *self.composite_meta(ty);
    if meta.level_old == meta.level_new {
      return;
    }
    if meta.level_old <= cur {
      keep.push(ty);
      return;
    }
    let level = meta.level_new;
    self.composite_meta_mut(ty).level_old = level;
    match ty.kind {
      TyKind::Record => {
        let rows: Vec<Ty> = self.record.get_data(ty.idx).values().copied().collect();
        for child in rows {
          self.adjust_child(keep, cur, level, child);
        }
      }
      TyKind::Con => {
        let len = self.con.get_data(ty.idx).args.len();
        for i in 0..len {
          let child = self.con.get_data(ty.idx).args[i];
          self.adjust_child(keep, cur, level, child);
        }
      }
      TyKind::Fn => {
        let data = self.fn_.get_data(ty.idx);
        let (param, res) = (data.param, data.res);
        self.adjust_child(keep, cur, level, param);
        self.adjust_child(keep, cur, level, res);
      }
      _ => unreachable!("only composite types are in to_be_level_adjusted"),
    }
  }

  fn adjust_child(&mut self, keep: &mut Vec<Ty>, cur: Rank, level: Rank, ty: Ty) {
    let ty = self.repr(ty);
    match ty.kind {
      TyKind::None | TyKind::BoundVar | TyKind::FixedVar => {}
      TyKind::MetaVar => {
        let MetaTyVarData::Unsolved(umv) = &mut self.meta_var_data[ty.idx.to_usize()] else {
          unreachable!("repr returned solved meta var");
        };
        if level < umv.rank {
          umv.rank = level;
          if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = &umv.kind {
            let rows: Vec<Ty> = ur.rows.values().copied().collect();
            for row_ty in rows {
              self.adjust_child(keep, cur, level, row_ty);
            }
          }
        }
      }
      TyKind::Record | TyKind::Con | TyKind::Fn => {
        let meta = self.composite_meta_mut(ty);
        if level < meta.level_new {
          let was_synced = meta.level_new == meta.level_old;
          meta.level_new = level;
          if meta.level_old <= cur {
            if was_synced {
              keep.push(ty);
            }
            return;
          }
        } else if meta.level_old <= cur {
          return;
        }
        self.adjust_one(keep, cur, ty);
      }
    }
  }

  /// Tightens `level_old` and `level_new` of `ty` to the exact max of its children's `level_old`.
  ///
  /// Must only be called after `force_delayed_adjustments` when `ty` has `level_old == level_new`.
  pub(crate) fn tighten_composite_level(&mut self, ty: Ty) {
    debug_assert_eq!(self.composite_meta(ty).level_old, self.composite_meta(ty).level_new);
    let max_level = match ty.kind {
      TyKind::Record => self
        .record
        .get_data(ty.idx)
        .values()
        .fold(Rank::CLOSED, |acc, &child| acc.max(self.level_old(child))),
      TyKind::Con => self
        .con
        .get_data(ty.idx)
        .args
        .iter()
        .fold(Rank::CLOSED, |acc, &child| acc.max(self.level_old(child))),
      TyKind::Fn => {
        let data = self.fn_.get_data(ty.idx);
        self.level_old(data.param).max(self.level_old(data.res))
      }
      _ => unreachable!("not a composite type"),
    };
    let meta = self.composite_meta_mut(ty);
    meta.level_old = max_level;
    meta.level_new = max_level;
  }

  /// Returns `true` if the canonical unsolved meta var `mv` occurs anywhere inside `ty`.
  pub(crate) fn occurs(&mut self, mv: Ty, ty: Ty) -> bool {
    debug_assert_eq!(mv.kind, TyKind::MetaVar);
    let MetaTyVarData::Unsolved(mv_data) = &self.meta_var_data[mv.idx.to_usize()] else {
      unreachable!("occurs called on solved meta var");
    };
    let mv_rank = mv_data.rank;
    let can_prune_by_rank = self.to_be_level_adjusted.is_empty();
    self.visit_gen = self.visit_gen.wrapping_add(1);
    if self.visit_gen == 0 {
      self.reset_visit_gen();
      self.visit_gen = 1;
    }
    let visit_gen = self.visit_gen;
    self.occurs_go(mv, mv_rank, can_prune_by_rank, visit_gen, ty)
  }

  fn reset_visit_gen(&mut self) {
    for mv in &mut self.meta_var_data {
      if let MetaTyVarData::Unsolved(umv) = mv {
        umv.visit_gen = 0;
      }
    }
    for meta in self.record.meta_iter_mut() {
      meta.visit_gen = 0;
    }
    for meta in self.con.meta_iter_mut() {
      meta.visit_gen = 0;
    }
    for meta in self.fn_.meta_iter_mut() {
      meta.visit_gen = 0;
    }
  }

  fn occurs_go(
    &mut self,
    mv: Ty,
    mv_rank: Rank,
    can_prune_by_rank: bool,
    visit_gen: u32,
    ty: Ty,
  ) -> bool {
    let ty = self.repr(ty);
    match ty.kind {
      TyKind::None | TyKind::BoundVar | TyKind::FixedVar => false,
      TyKind::MetaVar => {
        if ty == mv {
          return true;
        }
        let MetaTyVarData::Unsolved(umv) = &mut self.meta_var_data[ty.idx.to_usize()] else {
          unreachable!("repr returned solved meta var");
        };
        if umv.visit_gen == visit_gen {
          return false;
        }
        umv.visit_gen = visit_gen;
        if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = &umv.kind {
          let rows: Vec<Ty> = ur.rows.values().copied().collect();
          for row_ty in rows {
            if self.occurs_go(mv, mv_rank, can_prune_by_rank, visit_gen, row_ty) {
              return true;
            }
          }
        }
        false
      }
      TyKind::Record | TyKind::Con | TyKind::Fn => {
        let meta = self.composite_meta_mut(ty);
        if meta.level_old == Rank::CLOSED
          || (can_prune_by_rank && meta.level_old < mv_rank)
          || meta.visit_gen == visit_gen
        {
          return false;
        }
        meta.visit_gen = visit_gen;
        match ty.kind {
          TyKind::Record => {
            let rows: Vec<Ty> = self.record.get_data(ty.idx).values().copied().collect();
            for row_ty in rows {
              if self.occurs_go(mv, mv_rank, can_prune_by_rank, visit_gen, row_ty) {
                return true;
              }
            }
            false
          }
          TyKind::Con => {
            let len = self.con.get_data(ty.idx).args.len();
            for i in 0..len {
              let arg = self.con.get_data(ty.idx).args[i];
              if self.occurs_go(mv, mv_rank, can_prune_by_rank, visit_gen, arg) {
                return true;
              }
            }
            false
          }
          TyKind::Fn => {
            let data = self.fn_.get_data(ty.idx);
            let (param, res) = (data.param, data.res);
            self.occurs_go(mv, mv_rank, can_prune_by_rank, visit_gen, param)
              || self.occurs_go(mv, mv_rank, can_prune_by_rank, visit_gen, res)
          }
          _ => unreachable!(),
        }
      }
    }
  }

  /// Asserts that this ty is an unsolved meta var, and returns its mutable data.
  pub(crate) fn unsolved_meta_var(&mut self, ty: Ty) -> &mut UnsolvedMetaTyVarData {
    assert!(matches!(ty.kind, TyKind::MetaVar));
    let ty = self.repr(ty);
    match &mut self.meta_var_data[ty.idx.to_usize()] {
      MetaTyVarData::Unsolved(x) => x,
      MetaTyVarData::Solved(_) => unreachable!(),
    }
  }

  pub(crate) fn meta_vars<F>(&self, ty: Ty, f: &mut F)
  where
    F: FnMut(Ty),
  {
    let mut seen = FxHashSet::<Ty>::default();
    self.meta_vars_go(&mut seen, ty, f);
  }

  fn meta_vars_go<F>(&self, seen: &mut FxHashSet<Ty>, ty: Ty, f: &mut F)
  where
    F: FnMut(Ty),
  {
    match ty.kind {
      // interesting case
      TyKind::MetaVar => {
        f(ty);
      }
      // trivial base cases
      TyKind::None | TyKind::BoundVar | TyKind::FixedVar => {}
      // recursive cases
      TyKind::Record => {
        if !seen.insert(ty) {
          return;
        }
        for &new_ty in self.record.get_data(ty.idx).values() {
          self.meta_vars_go(seen, new_ty, f);
        }
      }
      TyKind::Con => {
        if !seen.insert(ty) {
          return;
        }
        for &new_ty in &self.con.get_data(ty.idx).args {
          self.meta_vars_go(seen, new_ty, f);
        }
      }
      TyKind::Fn => {
        if !seen.insert(ty) {
          return;
        }
        let data = self.fn_.get_data(ty.idx);
        self.meta_vars_go(seen, data.param, f);
        self.meta_vars_go(seen, data.res, f);
      }
    }
  }

  /// Returns in O(1) time.
  pub(crate) fn is_generalizable(&self, rank: Rank) -> bool {
    rank > self.level
  }
}

/// A type.
///
/// Use a `Tys` to get information about this type. The `Tys` guarantees that if two `Tys` are the
/// same via `==`, they refer to the same type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ty {
  pub(crate) kind: TyKind,
  pub(crate) idx: idx::Idx,
}

impl Ty {
  /// The special none "type". Things like undefined variables and invalid constructs can say they
  /// have this "type".
  pub const NONE: Self = Self { kind: TyKind::None, idx: idx::Idx::new_u32(0) };

  /// The unit type, aka the empty tuple or record, aka `{}`.
  // @sync(pre_make_unit)
  pub const UNIT: Self = Self { kind: TyKind::Record, idx: idx::Idx::new_u32(0) };

  /// Returns a type for the bound variable.
  #[must_use]
  pub fn bound_var(bv: BoundTyVar) -> Ty {
    Ty { kind: TyKind::BoundVar, idx: bv.0 }
  }

  /// Returns a description of this type.
  #[must_use]
  pub fn desc(self) -> &'static str {
    match self.kind {
      TyKind::None => "an unknown type",
      TyKind::BoundVar => "a bound type variable",
      TyKind::MetaVar => "an unsolved type variable",
      TyKind::FixedVar => "a fixed type variable",
      TyKind::Record => "a record or tuple type",
      TyKind::Con => "a constructor type",
      TyKind::Fn => "a function type",
    }
  }
}

const _: () = assert!(std::mem::size_of::<Ty>() == 8);

/// A kind of type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum TyKind {
  None,
  BoundVar,
  MetaVar,
  FixedVar,
  Record,
  Con,
  Fn,
}

/// Data about a type.
#[derive(Debug)]
#[allow(missing_docs)]
pub enum TyData {
  None,
  BoundVar(BoundTyVar),
  UnsolvedMetaVar(UnsolvedMetaTyVarData),
  FixedVar(FixedTyVarData),
  Record(RecordData),
  Con(ConData),
  Fn(FnData),
}

/// A bound type variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundTyVar(idx::Idx);

impl BoundTyVar {
  pub(crate) fn from_idx(idx: idx::Idx) -> Self {
    Self(idx)
  }

  pub(crate) fn index_into<T>(self, xs: &[T]) -> &T {
    &xs[self.0.to_usize()]
  }

  pub(crate) fn name(self, equality: bool) -> sml_hir::UnutterableTyVar {
    sml_hir::UnutterableTyVar::new(equality, self.0.to_usize())
  }

  pub(crate) fn iter_for<I, T>(xs: I) -> impl Iterator<Item = (Self, T)>
  where
    I: Iterator<Item = T>,
  {
    xs.enumerate().map(|(i, x)| (Self(idx::Idx::new(i)), x))
  }

  /// Add the result of calling `f` with a new bound ty var to the binder, binding that new bound ty
  /// var.
  pub fn add_to_binder<T, F>(binder: &mut Vec<T>, f: F) -> Self
  where
    F: FnOnce(Self) -> T,
  {
    let ret = Self(idx::Idx::new(binder.len()));
    let val = f(ret);
    binder.push(val);
    ret
  }
}

/// A generalization level / rank.
///
/// - `Rank::CLOSED` (`0`): contains no meta vars and no fixed vars.
/// - `Rank::TOP` (`1`) and above: active let-binding levels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Rank(u32);

impl Rank {
  pub(crate) const CLOSED: Self = Self(0);
  pub(crate) const TOP: Self = Self(1);
}

/// Mutable per-entry metadata for an interned composite type (`Record`, `Con`, `Fn`).
#[derive(Debug, Clone, Copy)]
pub(crate) struct CompositeMeta {
  /// Upper bound on the ranks of unsolved meta vars and fixed vars reachable from this type before
  /// pending delayed level adjustments are propagated.
  pub(crate) level_old: Rank,
  /// Target upper bound after pending delayed adjustments. Always `level_new <= level_old`.
  pub(crate) level_new: Rank,
  /// Whether this composite type structurally contains any `BoundVar`. Immutable once created.
  pub(crate) has_bound_vars: bool,
  /// Generation stamp for O(|DAG|) traversals.
  pub(crate) visit_gen: u32,
}

impl CompositeMeta {
  pub(crate) fn new(level: Rank, has_bound_vars: bool) -> Self {
    Self { level_old: level, level_new: level, has_bound_vars, visit_gen: 0 }
  }
}

/// Data about a meta ty var.
#[derive(Debug, Clone)]
pub(crate) enum MetaTyVarData {
  /// This meta var was fully solved to a real type.
  Solved(Ty),
  /// This meta var hasn't been fully solved yet. It might, however, have restrictions on what types
  /// it could be eventually fully solved to.
  Unsolved(UnsolvedMetaTyVarData),
}

/// Data about an unsolved meta ty var.
#[derive(Debug, Clone)]
pub struct UnsolvedMetaTyVarData {
  pub(crate) rank: Rank,
  pub(crate) display: MetaTyVarDisplayData,
  pub(crate) visit_gen: u32,
  /// What kind of unsolved meta ty var this is.
  pub kind: UnsolvedMetaTyVarKind,
}

/// MUST only be used to better display this meta var. MUST NOT be used for typechecking.
#[derive(Debug, Clone, Copy)]
pub(crate) enum MetaTyVarDisplayData {
  Unknown,
  Generalized(BoundTyVar),
}

/// A kind of unsolved meta ty var.
#[derive(Debug, Clone)]
pub enum UnsolvedMetaTyVarKind {
  /// It has a type variable kind.
  Kind(TyVarKind),
  /// It is an unresolved record.
  UnresolvedRecord(UnresolvedRecordMetaTyVar),
}

/// An unresolved record meta ty var.
#[derive(Debug, Clone)]
pub struct UnresolvedRecordMetaTyVar {
  /// The currently solved rows.
  pub rows: RecordData,
  /// For better error reporting. TODO remove?
  pub idx: sml_hir::Idx,
}

/// A kind of type variable.
#[derive(Debug, Clone, Copy)]
pub enum TyVarKind {
  /// A regular type variable, like `'a`.
  Regular,
  /// An equality type variable, like `''a`.
  Equality,
  /// An overloaded type variable, like in `+` or `*`.
  Overloaded(overload::Overload),
}

/// Data about a fixed ty var.
#[derive(Debug, Clone)]
pub struct FixedTyVarData {
  pub(crate) rank: Rank,
  /// The ty var from the source.
  pub ty_var: sml_hir::TyVar,
  /// Where this ty var was bound.
  pub src: TyVarSrc,
}

/// Where a type variable was bound.
#[derive(Debug, Clone, Copy)]
pub enum TyVarSrc {
  /// Bound at `type` or `datatype` (or `where type`).
  Ty,
  /// Bound at `val` (or `fun`).
  Val,
}

/// Data about a record. A mapping from labels to types.
pub type RecordData = BTreeMap<sml_hir::Lab, Ty>;

/// Data about a constructor type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ConData {
  /// The arguments.
  pub args: Vec<Ty>,
  /// The symbol.
  pub sym: Sym,
}

/// Data about a function type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FnData {
  /// The parameter type.
  pub param: Ty,
  /// The result type.
  pub res: Ty,
}

/// Definition: `TypeScheme`, `TypeFcn`
#[derive(Debug, Clone)]
pub struct TyScheme {
  /// The bound variables in this type scheme (or function).
  pub bound_vars: BoundTyVars,
  /// The type. It may contain bound variables.
  pub ty: Ty,
}

impl TyScheme {
  /// "Zero" as in this type scheme binds zero variables.
  #[must_use]
  pub fn zero(ty: Ty) -> Self {
    Self { bound_vars: Vec::new(), ty }
  }
}

/// Data for a bound ty var.
#[derive(Debug, Clone)]
pub enum BoundTyVarData {
  /// A kind of ty var, with a machine generated name.
  Kind(TyVarKind),
  /// A named ty var, which can be equality.
  Named(sml_hir::TyVar),
}

impl BoundTyVarData {
  /// Returns a ty var kind for this.
  #[must_use]
  pub fn ty_var_kind(&self) -> TyVarKind {
    match self {
      BoundTyVarData::Kind(kind) => *kind,
      BoundTyVarData::Named(tv) => {
        if tv.is_equality() {
          TyVarKind::Equality
        } else {
          TyVarKind::Regular
        }
      }
    }
  }
}

/// The bound type variables for a [`TyScheme`].
pub type BoundTyVars = Vec<BoundTyVarData>;
