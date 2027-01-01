//! See [`Map`].

use fast_hash::FxHashMap;

/// A two-way mapping between interned indices and data, that generates new indices, along with
/// mutable per-entry metadata that is NOT part of the interning key.
#[derive(Debug, Clone)]
pub(crate) struct Map<T, M> {
  idx: FxHashMap<T, idx::Idx>,
  data: Vec<T>,
  meta: Vec<M>,
}

impl<T, M> Map<T, M> {
  pub(crate) fn get_idx(&mut self, data: T, meta: M) -> idx::Idx
  where
    T: Clone + Eq + std::hash::Hash,
  {
    if let Some(&ret) = self.idx.get(&data) {
      return ret;
    }
    let ret = idx::Idx::new(self.data.len());
    assert!(self.idx.insert(data.clone(), ret).is_none());
    self.data.push(data);
    self.meta.push(meta);
    ret
  }

  pub(crate) fn get_data(&self, idx: idx::Idx) -> &T {
    &self.data[idx.to_usize()]
  }

  pub(crate) fn get_meta(&self, idx: idx::Idx) -> &M {
    &self.meta[idx.to_usize()]
  }

  pub(crate) fn get_meta_mut(&mut self, idx: idx::Idx) -> &mut M {
    &mut self.meta[idx.to_usize()]
  }

  pub(crate) fn meta_iter_mut(&mut self) -> impl Iterator<Item = &mut M> {
    self.meta.iter_mut()
  }
}

impl<T, M> Default for Map<T, M> {
  fn default() -> Self {
    Self { idx: FxHashMap::default(), data: Vec::new(), meta: Vec::new() }
  }
}
