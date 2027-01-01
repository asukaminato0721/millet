//! Semantic types.

#![allow(clippy::module_name_repetitions)]

use crate::{data, overload, sym::Sym};
use std::collections::{BTreeMap, BTreeSet};

/// Storage of all the semantic types.
///
/// - TODO should this really implement Clone?
#[derive(Debug, Clone)]
pub struct Tys {
  meta_var_rank: u16,
  pub(crate) meta_var_data: Vec<MetaTyVarData>,
  pub(crate) fixed_var_data: Vec<FixedTyVarData>,
  pub(crate) record_spines: Vec<RecordSpineData>,
  record: data::Map<RecordData>,
  con: data::Map<ConData>,
  fn_: data::Map<FnData>,
}

impl Default for Tys {
  fn default() -> Self {
    let mut ret = Self {
      meta_var_rank: 0,
      meta_var_data: Vec::new(),
      fixed_var_data: Vec::new(),
      record_spines: Vec::new(),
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
  pub fn meta_var(&mut self, g: Generalizable, kind: TyVarKind) -> Ty {
    self.mv(g, UnsolvedMetaTyVarKind::Kind(kind))
  }

  /// Returns a fresh unresolved record meta type variable with the given rows, and its spine.
  pub fn unresolved_record(
    &mut self,
    g: Generalizable,
    rows: RecordData,
    idx: sml_hir::Idx,
  ) -> (Ty, RecordSpine) {
    let labels: BTreeSet<_> = rows.keys().cloned().collect();
    let spine = RecordSpine(idx::Idx::new(self.record_spines.len()));
    self.record_spines.push(RecordSpineData::Open { labels, idx, mvs: Vec::new() });
    let ur = UnresolvedRecordMetaTyVar { rows, idx, spine, equality: false };
    let mv = self.mv(g, UnsolvedMetaTyVarKind::UnresolvedRecord(ur));
    if let RecordSpineData::Open { mvs, .. } = &mut self.record_spines[spine.0.to_usize()] {
      mvs.push(mv);
    }
    (mv, spine)
  }

  /// Instantiates a flexible record on an existing spine. If the spine is already closed, returns
  /// a concrete record type with fresh meta variables for any extra fields.
  pub(crate) fn unresolved_record_with_spine(
    &mut self,
    g: Generalizable,
    spine: RecordSpine,
    mut rows: RecordData,
    equality: bool,
  ) -> Ty {
    let root = self.find_spine(spine);
    match &self.record_spines[root.0.to_usize()] {
      RecordSpineData::Link(_) => unreachable!("find_spine returned Link"),
      RecordSpineData::Open { idx, .. } => {
        let idx = *idx;
        let ur = UnresolvedRecordMetaTyVar { rows, idx, spine: root, equality };
        let mv = self.mv(g, UnsolvedMetaTyVarKind::UnresolvedRecord(ur));
        self.spine_register_mv(root, mv);
        mv
      }
      RecordSpineData::Closed { labels } => {
        let labels = labels.clone();
        let kind = if equality { TyVarKind::Equality } else { TyVarKind::Regular };
        for lab in labels {
          rows.entry(lab).or_insert_with(|| self.meta_var(g, kind));
        }
        self.record(rows)
      }
    }
  }

  fn mv(&mut self, g: Generalizable, kind: UnsolvedMetaTyVarKind) -> Ty {
    let rank = match g {
      Generalizable::Sometimes => MetaTyVarRank::Finite(self.meta_var_rank),
      Generalizable::Always => MetaTyVarRank::Infinite,
    };
    self.mv_with_rank(rank, kind)
  }

  fn mv_with_rank(&mut self, rank: MetaTyVarRank, kind: UnsolvedMetaTyVarKind) -> Ty {
    let ret = Ty { kind: TyKind::MetaVar, idx: idx::Idx::new(self.meta_var_data.len()) };
    let umv = UnsolvedMetaTyVarData { rank, display: MetaTyVarDisplayData::Unknown, kind };
    self.meta_var_data.push(MetaTyVarData::Unsolved(umv));
    ret
  }

  pub(crate) fn find_spine(&self, mut spine: RecordSpine) -> RecordSpine {
    while let RecordSpineData::Link(next) = self.record_spines[spine.0.to_usize()] {
      spine = next;
    }
    spine
  }

  pub(crate) fn spine_data(&self, spine: RecordSpine) -> &RecordSpineData {
    let root = self.find_spine(spine);
    &self.record_spines[root.0.to_usize()]
  }

  /// Returns the labels of this spine if it has been closed (resolved).
  #[must_use]
  pub fn closed_spine_labels(&self, spine: RecordSpine) -> Option<BTreeSet<sml_hir::Lab>> {
    match self.spine_data(spine) {
      RecordSpineData::Closed { labels } => Some(labels.clone()),
      RecordSpineData::Open { .. } => None,
      RecordSpineData::Link(_) => unreachable!("find_spine returned Link"),
    }
  }

  /// Returns whether this spine has been closed (resolved).
  #[must_use]
  pub fn is_spine_closed(&self, spine: RecordSpine) -> bool {
    matches!(self.spine_data(spine), RecordSpineData::Closed { .. })
  }

  pub(crate) fn spine_register_mv(&mut self, spine: RecordSpine, mv: Ty) {
    let root = self.find_spine(spine);
    if let RecordSpineData::Open { mvs, .. } = &mut self.record_spines[root.0.to_usize()] {
      mvs.push(mv);
    }
  }

  pub(crate) fn union_spines(
    &mut self,
    a: RecordSpine,
    b: RecordSpine,
    new_idx: sml_hir::Idx,
  ) -> RecordSpine {
    let ra = self.find_spine(a);
    let rb = self.find_spine(b);
    if ra == rb {
      if let RecordSpineData::Open { idx, .. } = &mut self.record_spines[ra.0.to_usize()] {
        *idx = new_idx;
      }
      return ra;
    }
    let old_a =
      std::mem::replace(&mut self.record_spines[ra.0.to_usize()], RecordSpineData::Link(rb));
    match (old_a, &mut self.record_spines[rb.0.to_usize()]) {
      (
        RecordSpineData::Open { labels: a_labels, mvs: a_mvs, .. },
        RecordSpineData::Open { labels: b_labels, idx: b_idx, mvs: b_mvs },
      ) => {
        b_labels.extend(a_labels);
        b_mvs.extend(a_mvs);
        *b_idx = new_idx;
        rb
      }
      _ => unreachable!("union_spines called on non-open spines"),
    }
  }

  pub(crate) fn close_spine(
    &mut self,
    spine: RecordSpine,
    labels: &BTreeSet<sml_hir::Lab>,
    skip_mv: Ty,
  ) {
    let root = self.find_spine(spine);
    let old = std::mem::replace(
      &mut self.record_spines[root.0.to_usize()],
      RecordSpineData::Closed { labels: labels.clone() },
    );
    let RecordSpineData::Open { mvs, .. } = old else {
      unreachable!("close_spine called on non-open spine");
    };
    for mv in mvs {
      if mv == skip_mv {
        continue;
      }
      let (rank, mut rows, equality) = match &self.meta_var_data[mv.idx.to_usize()] {
        MetaTyVarData::Unsolved(umv) => match &umv.kind {
          UnsolvedMetaTyVarKind::UnresolvedRecord(ur) => (umv.rank, ur.rows.clone(), ur.equality),
          UnsolvedMetaTyVarKind::Kind(_) => continue,
        },
        MetaTyVarData::Solved(_) => continue,
      };
      let kind = if equality { TyVarKind::Equality } else { TyVarKind::Regular };
      for lab in labels {
        if !rows.contains_key(lab) {
          let fresh = self.mv_with_rank(rank, UnsolvedMetaTyVarKind::Kind(kind));
          rows.insert(lab.clone(), fresh);
        }
      }
      let rec_ty = self.record(rows);
      self.meta_var_data[mv.idx.to_usize()] = MetaTyVarData::Solved(rec_ty);
    }
  }

  /// If this spine is still unresolved, returns its canonical spine, error idx, and known rows.
  #[must_use]
  pub fn unresolved_record_error(
    &self,
    spine: RecordSpine,
  ) -> Option<(RecordSpine, sml_hir::Idx, RecordData)> {
    let root = self.find_spine(spine);
    match &self.record_spines[root.0.to_usize()] {
      RecordSpineData::Link(_) => unreachable!("find_spine returned Link"),
      RecordSpineData::Closed { .. } => None,
      RecordSpineData::Open { labels, idx, mvs } => {
        let mut rows = RecordData::new();
        for &mv in mvs.iter().rev() {
          if let MetaTyVarData::Unsolved(umv) = &self.meta_var_data[mv.idx.to_usize()]
            && let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = &umv.kind
          {
            for (lab, &ty) in &ur.rows {
              rows.entry(lab.clone()).or_insert(ty);
            }
          }
        }
        for lab in labels {
          rows.entry(lab.clone()).or_insert(Ty::NONE);
        }
        Some((root, *idx, rows))
      }
    }
  }

  /// If `mv` is still an unsolved overloaded meta var, solves it to its default type.
  pub fn default_overload(&mut self, mv: Ty) {
    let (ty, data) = self.canonicalize(mv);
    if let TyData::UnsolvedMetaVar(umv) = data
      && let UnsolvedMetaTyVarKind::Kind(TyVarKind::Overloaded(ov)) = umv.kind
    {
      let default = default_overload_ty(ov);
      self.meta_var_data[ty.idx.to_usize()] = MetaTyVarData::Solved(default);
    }
  }

  /// Returns a fresh fixed type variable from the HIR type variable.
  pub fn fixed_var(&mut self, ty_var: sml_hir::TyVar, src: TyVarSrc) -> Ty {
    let ret = Ty { kind: TyKind::FixedVar, idx: idx::Idx::new(self.fixed_var_data.len()) };
    self.fixed_var_data.push(FixedTyVarData { ty_var, src });
    ret
  }

  /// Returns the unique record type for the data.
  pub fn record(&mut self, data: RecordData) -> Ty {
    Ty { kind: TyKind::Record, idx: self.record.get_idx(data) }
  }

  /// Returns the unique constructor type for the data.
  pub fn con(&mut self, args: Vec<Ty>, sym: Sym) -> Ty {
    let data = ConData { args, sym };
    Ty { kind: TyKind::Con, idx: self.con.get_idx(data) }
  }

  /// Returns the unique function type for the data.
  pub fn fun(&mut self, param: Ty, res: Ty) -> Ty {
    let data = FnData { param, res };
    Ty { kind: TyKind::Fn, idx: self.fn_.get_idx(data) }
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
  pub fn canonicalize(&self, mut ty: Ty) -> (Ty, TyData) {
    let data = loop {
      break match ty.kind {
        TyKind::None => TyData::None,
        TyKind::BoundVar => TyData::BoundVar(BoundTyVar(ty.idx)),
        TyKind::MetaVar => match &self.meta_var_data[ty.idx.to_usize()] {
          // recur and return the data for solved meta vars.
          MetaTyVarData::Solved(new_ty) => {
            ty = *new_ty;
            continue;
          }
          MetaTyVarData::Unsolved(data) => TyData::UnsolvedMetaVar(data.clone()),
        },
        TyKind::FixedVar => TyData::FixedVar(self.fixed_var_data[ty.idx.to_usize()].clone()),
        TyKind::Record => TyData::Record(self.record.get_data(ty.idx).clone()),
        TyKind::Con => TyData::Con(self.con.get_data(ty.idx).clone()),
        TyKind::Fn => TyData::Fn(self.fn_.get_data(ty.idx).clone()),
      };
    };
    (ty, data)
  }

  /// Increases the rank for fresh meta vars.
  pub fn inc_meta_var_rank(&mut self) {
    self.meta_var_rank += 1;
  }

  /// Decreases the rank for fresh meta vars.
  pub fn dec_meta_var_rank(&mut self) {
    self.meta_var_rank -= 1;
  }

  /// Asserts that this ty is an unsolved meta var, and returns its mutable data.
  pub(crate) fn unsolved_meta_var(&mut self, mut ty: Ty) -> &mut UnsolvedMetaTyVarData {
    assert!(matches!(ty.kind, TyKind::MetaVar));
    while let MetaTyVarData::Solved(new_ty) = &self.meta_var_data[ty.idx.to_usize()] {
      ty = *new_ty;
    }
    match &mut self.meta_var_data[ty.idx.to_usize()] {
      MetaTyVarData::Unsolved(x) => x,
      MetaTyVarData::Solved(_) => unreachable!(),
    }
  }

  pub(crate) fn unsolved_meta_vars<'a, F>(&'a self, ty: Ty, f: &mut F)
  where
    F: FnMut(Ty, &'a UnsolvedMetaTyVarData),
  {
    match ty.kind {
      // interesting case
      TyKind::MetaVar => match &self.meta_var_data[ty.idx.to_usize()] {
        // recur for solved meta vars
        MetaTyVarData::Solved(new_ty) => self.unsolved_meta_vars(*new_ty, f),
        MetaTyVarData::Unsolved(data) => {
          f(ty, data);
          if let UnsolvedMetaTyVarKind::UnresolvedRecord(ur) = &data.kind {
            for &row_ty in ur.rows.values() {
              self.unsolved_meta_vars(row_ty, f);
            }
          }
        }
      },
      // trivial base cases
      TyKind::None | TyKind::BoundVar | TyKind::FixedVar => {}
      // recursive cases
      TyKind::Record => {
        for &new_ty in self.record.get_data(ty.idx).values() {
          self.unsolved_meta_vars(new_ty, f);
        }
      }
      TyKind::Con => {
        for &new_ty in &self.con.get_data(ty.idx).args {
          self.unsolved_meta_vars(new_ty, f);
        }
      }
      TyKind::Fn => {
        let data = self.fn_.get_data(ty.idx);
        self.unsolved_meta_vars(data.param, f);
        self.unsolved_meta_vars(data.res, f);
      }
    }
  }

  pub(crate) fn meta_vars<F>(&self, ty: Ty, f: &mut F)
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
        for &new_ty in self.record.get_data(ty.idx).values() {
          self.meta_vars(new_ty, f);
        }
      }
      TyKind::Con => {
        for &new_ty in &self.con.get_data(ty.idx).args {
          self.meta_vars(new_ty, f);
        }
      }
      TyKind::Fn => {
        let data = self.fn_.get_data(ty.idx);
        self.meta_vars(data.param, f);
        self.meta_vars(data.res, f);
      }
    }
  }

  /// Returns in O(1) time.
  pub(crate) fn is_generalizable(&self, rank: MetaTyVarRank) -> bool {
    match rank {
      MetaTyVarRank::Finite(r) => r > self.meta_var_rank,
      MetaTyVarRank::Infinite => true,
    }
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
  pub(crate) fn new(idx: usize) -> Self {
    Self(idx::Idx::new(idx))
  }

  pub(crate) fn to_usize(self) -> usize {
    self.0.to_usize()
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

/// When a meta type variable may be generalized.
#[derive(Debug, Clone, Copy)]
pub enum Generalizable {
  /// It sometimes can be.
  Sometimes,
  /// It always can be.
  Always,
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
  pub(crate) rank: MetaTyVarRank,
  pub(crate) display: MetaTyVarDisplayData,
  /// What kind of unsolved meta ty var this is.
  pub kind: UnsolvedMetaTyVarKind,
}

/// MUST only be used to better display this meta var. MUST NOT be used for typechecking.
#[derive(Debug, Clone, Copy)]
pub(crate) enum MetaTyVarDisplayData {
  Unknown,
  Generalized(BoundTyVar),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum MetaTyVarRank {
  Finite(u16),
  Infinite,
}

/// A kind of unsolved meta ty var.
#[derive(Debug, Clone)]
pub enum UnsolvedMetaTyVarKind {
  /// It has a type variable kind.
  Kind(TyVarKind),
  /// It is an unresolved record.
  UnresolvedRecord(UnresolvedRecordMetaTyVar),
}

/// A shared spine for a flexible record type (`...` pattern).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RecordSpine(idx::Idx);

#[derive(Debug, Clone)]
pub(crate) enum RecordSpineData {
  Link(RecordSpine),
  Open { labels: BTreeSet<sml_hir::Lab>, idx: sml_hir::Idx, mvs: Vec<Ty> },
  Closed { labels: BTreeSet<sml_hir::Lab> },
}

/// An unresolved record meta ty var.
#[derive(Debug, Clone)]
pub struct UnresolvedRecordMetaTyVar {
  /// The currently solved rows.
  pub rows: RecordData,
  /// For better error reporting.
  pub idx: sml_hir::Idx,
  /// The shared spine of this flexible record.
  pub(crate) spine: RecordSpine,
  /// Whether this record must admit equality.
  pub(crate) equality: bool,
}

pub(crate) fn default_overload_ty(ov: overload::Overload) -> Ty {
  match ov {
    overload::Overload::Basic(b) => match b {
      overload::Basic::Int => Ty::INT,
      overload::Basic::Real => Ty::REAL,
      overload::Basic::Word => Ty::WORD,
      overload::Basic::String => Ty::STRING,
      overload::Basic::Char => Ty::CHAR,
    },
    // all composite overloads contain, and default to, int.
    overload::Overload::Composite(_) => Ty::INT,
  }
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

  /// Returns whether this type scheme is polymorphic (has any bound type variables, including
  /// unresolved or extra fields of a flexible record).
  #[must_use]
  pub fn is_polymorphic(&self, tys: &Tys) -> bool {
    self.bound_vars.iter().any(|data| match data {
      BoundTyVarData::Kind(_) | BoundTyVarData::Named(_) => true,
      BoundTyVarData::FlexRecord(gfr) => match tys.spine_data(gfr.spine) {
        RecordSpineData::Open { .. } => true,
        RecordSpineData::Closed { labels } => labels.len() > gfr.rows.len(),
        RecordSpineData::Link(_) => unreachable!("find_spine returned Link"),
      },
    })
  }
}

/// A generalized flexible record bound in a [`TyScheme`].
#[derive(Debug, Clone)]
pub struct GenFlexRecord {
  /// The shared spine.
  pub spine: RecordSpine,
  /// The known rows at generalization time (may refer to earlier bound type variables).
  pub rows: RecordData,
  /// Whether this record must admit equality.
  pub equality: bool,
}

/// Data for a bound ty var.
#[derive(Debug, Clone)]
pub enum BoundTyVarData {
  /// A kind of ty var, with a machine generated name.
  Kind(TyVarKind),
  /// A named ty var, which can be equality.
  Named(sml_hir::TyVar),
  /// A generalized flexible record.
  FlexRecord(GenFlexRecord),
}

/// The bound type variables for a [`TyScheme`].
pub type BoundTyVars = Vec<BoundTyVarData>;
