//! Helpers for integrating with the SML/NJ interactive system.

use sml_syntax::ast::{self, AstNode as _};
use sml_syntax::kind::{SyntaxKind, SyntaxNode, SyntaxToken};
use text_size_util::{TextRange, TextSize};

/// Returns a valid SML prefix of `src` containing declarations up to `offset`, closing any open
/// enclosing module/local blocks (`struct`, `sig`, `functor`, `local`, `let`) and blanking
/// signature ascriptions on truncated bindings so that SML/NJ accepts the partial file while
/// preserving line numbers.
pub(crate) fn source_up_to_offset(root: &ast::Root, src: &str, offset: TextSize) -> String {
  let mut tr = Truncate { offset, cut_end: None, blank_ranges: Vec::new(), closings: Vec::new() };
  tr.decs(root.decs());
  let Some(cut_end) = tr.cut_end else {
    return String::new();
  };
  let end_idx = usize::from(cut_end).min(src.len());
  tr.blank_ranges.sort_by_key(|r| r.start());
  let mut out = String::with_capacity(end_idx + tr.closings.len() * 8);
  let mut pos = 0usize;
  for range in tr.blank_ranges {
    let start = usize::from(range.start()).min(end_idx);
    let end = usize::from(range.end()).min(end_idx);
    if start > pos {
      out.push_str(&src[pos..start]);
    }
    if end > start {
      for ch in src[start..end].chars() {
        out.push(if ch == '\n' { '\n' } else { ' ' });
      }
    }
    pos = pos.max(end);
  }
  if pos < end_idx {
    out.push_str(&src[pos..end_idx]);
  }
  for closing in tr.closings {
    out.push('\n');
    out.push_str(closing);
  }
  out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
  Complete,
  Truncated,
}

struct Truncate {
  offset: TextSize,
  cut_end: Option<TextSize>,
  blank_ranges: Vec<TextRange>,
  closings: Vec<&'static str>,
}

impl Truncate {
  fn decs(&mut self, decs: impl Iterator<Item = ast::Dec>) -> Outcome {
    for dec in decs {
      let Some(dec_range) = non_trivia_range(dec.syntax()) else {
        continue;
      };
      if dec_range.start() > self.offset {
        return Outcome::Truncated;
      }
      let Some(with_tail) = dec.dec_with_tail() else {
        self.cut_end = Some(dec_range.end());
        continue;
      };
      let mut seq_truncated = false;
      for dec_in_seq in with_tail.dec_in_seqs() {
        let Some(range) = non_trivia_range(dec_in_seq.syntax()) else {
          continue;
        };
        if range.start() > self.offset {
          seq_truncated = true;
          break;
        }
        if let Some(dec_one) = dec_in_seq.dec_one() {
          match self.dec_one(&dec_one) {
            Outcome::Complete => {
              self.cut_end = Some(range.end());
            }
            Outcome::Truncated => {
              seq_truncated = true;
              break;
            }
          }
        } else {
          self.cut_end = Some(range.end());
        }
      }
      if seq_truncated {
        return Outcome::Truncated;
      }
      for sharing in with_tail.sharing_tails() {
        let Some(range) = non_trivia_range(sharing.syntax()) else {
          continue;
        };
        if range.start() > self.offset {
          return Outcome::Truncated;
        }
        self.cut_end = Some(range.end());
      }
      if let Some(semi) = dec.semicolon()
        && semi.text_range().start() <= self.offset
      {
        self.cut_end = Some(semi.text_range().end());
      }
    }
    Outcome::Complete
  }

  fn dec_one(&mut self, dec: &ast::DecOne) -> Outcome {
    match dec {
      ast::DecOne::StructureDec(d) => self.structure_dec(d),
      ast::DecOne::SignatureDec(d) => self.signature_dec(d),
      ast::DecOne::FunctorDec(d) => self.functor_dec(d),
      ast::DecOne::LocalDec(d) => self.local_dec(d),
      _ => {
        if let Some(range) = non_trivia_range(dec.syntax()) {
          self.cut_end = Some(range.end());
        }
        Outcome::Complete
      }
    }
  }

  fn structure_dec(&mut self, dec: &ast::StructureDec) -> Outcome {
    for (idx, bind) in dec.str_binds().enumerate() {
      let Some(range) = range_without_trailing(bind.syntax(), bind.and_kw().as_ref()) else {
        continue;
      };
      if idx > 0 && range.start() > self.offset {
        return Outcome::Truncated;
      }
      if let Some(str_exp) = bind.eq_str_exp().and_then(|e| e.str_exp())
        && non_trivia_range(str_exp.syntax()).is_some_and(|r| r.start() <= self.offset)
      {
        match self.str_exp(&str_exp) {
          Outcome::Truncated => {
            if let Some(asc) = bind.ascription_tail() {
              self.blank_ranges.push(asc.syntax().text_range());
            }
            return Outcome::Truncated;
          }
          Outcome::Complete => {
            self.cut_end = Some(range.end());
          }
        }
      } else {
        self.cut_end = Some(range.end());
      }
    }
    Outcome::Complete
  }

  fn functor_dec(&mut self, dec: &ast::FunctorDec) -> Outcome {
    for (idx, bind) in dec.functor_binds().enumerate() {
      let Some(range) = range_without_trailing(bind.syntax(), bind.and_kw().as_ref()) else {
        continue;
      };
      if idx > 0 && range.start() > self.offset {
        return Outcome::Truncated;
      }
      if let Some(body) = bind.body()
        && non_trivia_range(body.syntax()).is_some_and(|r| r.start() <= self.offset)
      {
        match self.str_exp(&body) {
          Outcome::Truncated => {
            if let Some(asc) = bind.ascription_tail() {
              self.blank_ranges.push(asc.syntax().text_range());
            }
            return Outcome::Truncated;
          }
          Outcome::Complete => {
            self.cut_end = Some(range.end());
          }
        }
      } else {
        self.cut_end = Some(range.end());
      }
    }
    Outcome::Complete
  }

  fn signature_dec(&mut self, dec: &ast::SignatureDec) -> Outcome {
    for (idx, bind) in dec.sig_binds().enumerate() {
      let Some(range) = range_without_trailing(bind.syntax(), bind.and_kw().as_ref()) else {
        continue;
      };
      if idx > 0 && range.start() > self.offset {
        return Outcome::Truncated;
      }
      if let Some(sig_exp) = bind.sig_exp()
        && non_trivia_range(sig_exp.syntax()).is_some_and(|r| r.start() <= self.offset)
      {
        match self.sig_exp(&sig_exp) {
          Outcome::Truncated => return Outcome::Truncated,
          Outcome::Complete => {
            self.cut_end = Some(range.end());
          }
        }
      } else {
        self.cut_end = Some(range.end());
      }
    }
    Outcome::Complete
  }

  fn local_dec(&mut self, dec: &ast::LocalDec) -> Outcome {
    let in_kw = dec.local_dec_tl().and_then(|tl| tl.in_kw());
    let in_header = in_kw.as_ref().is_none_or(|kw| self.offset < kw.text_range().start());
    if in_header {
      if let Some(hd) = dec.local_dec_hd() {
        let prev_cut = self.cut_end;
        let _ = self.decs(hd.decs());
        if self.cut_end != prev_cut
          && let Some(local_kw) = hd.local_kw()
        {
          self.blank_ranges.push(local_kw.text_range());
        }
      }
      return Outcome::Truncated;
    }
    let prev_cut = self.cut_end;
    let outcome = dec.local_dec_tl().map_or(Outcome::Complete, |tl| self.decs(tl.decs()));
    let has_end = dec.end_kw().is_some();
    if self.cut_end == prev_cut {
      if outcome == Outcome::Complete && has_end {
        if let Some(range) = non_trivia_range(dec.syntax()) {
          self.cut_end = Some(range.end());
        }
        return Outcome::Complete;
      }
      if let Some(kw) = in_kw {
        self.cut_end = Some(kw.text_range().end());
      }
      self.closings.push("end");
      return Outcome::Truncated;
    }
    if outcome == Outcome::Truncated || !has_end {
      self.closings.push("end");
      Outcome::Truncated
    } else {
      if let Some(range) = non_trivia_range(dec.syntax()) {
        self.cut_end = Some(range.end());
      }
      Outcome::Complete
    }
  }

  fn str_exp(&mut self, exp: &ast::StrExp) -> Outcome {
    match exp {
      ast::StrExp::StructStrExp(s) => self.struct_str_exp(s),
      ast::StrExp::LetStrExp(l) => self.let_str_exp(l),
      ast::StrExp::AscriptionStrExp(a) => {
        if let Some(inner) = a.str_exp()
          && non_trivia_range(inner.syntax()).is_some_and(|r| self.offset < r.end())
        {
          match self.str_exp(&inner) {
            Outcome::Truncated => return Outcome::Truncated,
            Outcome::Complete => {}
          }
        }
        if let Some(range) = non_trivia_range(a.syntax()) {
          self.cut_end = Some(range.end());
        }
        Outcome::Complete
      }
      ast::StrExp::AppStrExp(app) => self.app_str_exp(app),
      ast::StrExp::PathStrExp(_) => {
        if let Some(range) = non_trivia_range(exp.syntax()) {
          self.cut_end = Some(range.end());
        }
        Outcome::Complete
      }
    }
  }

  fn struct_str_exp(&mut self, s: &ast::StructStrExp) -> Outcome {
    let prev_cut = self.cut_end;
    let outcome = self.decs(s.decs());
    let has_end = s.end_kw().is_some();
    if self.cut_end == prev_cut {
      if outcome == Outcome::Complete && has_end {
        if let Some(range) = non_trivia_range(s.syntax()) {
          self.cut_end = Some(range.end());
        }
        return Outcome::Complete;
      }
      if let Some(kw) = s.struct_kw() {
        self.cut_end = Some(kw.text_range().end());
      }
      self.closings.push("end");
      return Outcome::Truncated;
    }
    if outcome == Outcome::Truncated || !has_end {
      self.closings.push("end");
      Outcome::Truncated
    } else {
      if let Some(range) = non_trivia_range(s.syntax()) {
        self.cut_end = Some(range.end());
      }
      Outcome::Complete
    }
  }

  fn let_str_exp(&mut self, l: &ast::LetStrExp) -> Outcome {
    let in_kw = l.in_kw();
    let in_let_decs = in_kw.as_ref().is_none_or(|kw| self.offset < kw.text_range().start());
    if in_let_decs {
      let prev_cut = self.cut_end;
      let _ = self.decs(l.decs());
      if self.cut_end == prev_cut
        && let Some(kw) = l.let_kw()
      {
        self.cut_end = Some(kw.text_range().end());
      }
      self.closings.push("in struct end end");
      return Outcome::Truncated;
    }
    let has_end = l.end_kw().is_some();
    if let Some(inner) = l.str_exp() {
      match self.str_exp(&inner) {
        Outcome::Truncated => {
          self.closings.push("end");
          Outcome::Truncated
        }
        Outcome::Complete => {
          if has_end {
            if let Some(range) = non_trivia_range(l.syntax()) {
              self.cut_end = Some(range.end());
            }
            Outcome::Complete
          } else {
            self.closings.push("end");
            Outcome::Truncated
          }
        }
      }
    } else {
      if let Some(kw) = in_kw {
        self.cut_end = Some(kw.text_range().end());
      }
      self.closings.push("struct end end");
      Outcome::Truncated
    }
  }

  fn app_str_exp(&mut self, app: &ast::AppStrExp) -> Outcome {
    let has_r_round = app.r_round().is_some();
    let mut inner_str_exp = None;
    let mut inner_decs = Vec::new();
    for arg in app.app_str_exp_args() {
      match arg {
        ast::AppStrExpArg::AppStrExpArgStrExp(s) => {
          inner_str_exp = s.str_exp();
        }
        ast::AppStrExpArg::Dec(d) => inner_decs.push(d),
      }
    }
    if let Some(inner) = inner_str_exp {
      if non_trivia_range(inner.syntax()).is_some_and(|r| r.start() <= self.offset) {
        let outcome = self.str_exp(&inner);
        if outcome == Outcome::Truncated || !has_r_round {
          self.closings.push(")");
          return Outcome::Truncated;
        }
      }
    } else if !inner_decs.is_empty() {
      let prev_cut = self.cut_end;
      let outcome = self.decs(inner_decs.into_iter());
      if self.cut_end == prev_cut {
        if outcome == Outcome::Truncated || !has_r_round {
          if let Some(l) = app.l_round() {
            self.cut_end = Some(l.text_range().end());
          }
          self.closings.push(")");
          return Outcome::Truncated;
        }
      } else if outcome == Outcome::Truncated || !has_r_round {
        self.closings.push(")");
        return Outcome::Truncated;
      }
    }
    if let Some(range) = non_trivia_range(app.syntax()) {
      self.cut_end = Some(range.end());
    }
    Outcome::Complete
  }

  fn sig_exp(&mut self, exp: &ast::SigExp) -> Outcome {
    match exp {
      ast::SigExp::SigSigExp(s) => {
        let prev_cut = self.cut_end;
        let outcome = self.decs(s.decs());
        let has_end = s.end_kw().is_some();
        if self.cut_end == prev_cut {
          if outcome == Outcome::Complete && has_end {
            if let Some(range) = non_trivia_range(s.syntax()) {
              self.cut_end = Some(range.end());
            }
            return Outcome::Complete;
          }
          if let Some(kw) = s.sig_kw() {
            self.cut_end = Some(kw.text_range().end());
          }
          self.closings.push("end");
          return Outcome::Truncated;
        }
        if outcome == Outcome::Truncated || !has_end {
          self.closings.push("end");
          Outcome::Truncated
        } else {
          if let Some(range) = non_trivia_range(s.syntax()) {
            self.cut_end = Some(range.end());
          }
          Outcome::Complete
        }
      }
      ast::SigExp::WhereTypeSigExp(w) => {
        if let Some(inner) = w.sig_exp()
          && non_trivia_range(inner.syntax()).is_some_and(|r| self.offset < r.end())
        {
          match self.sig_exp(&inner) {
            Outcome::Truncated => return Outcome::Truncated,
            Outcome::Complete => {}
          }
        }
        if let Some(range) = non_trivia_range(w.syntax()) {
          self.cut_end = Some(range.end());
        }
        Outcome::Complete
      }
      ast::SigExp::WhereSigExp(w) => {
        if let Some(inner) = w.sig_exp()
          && non_trivia_range(inner.syntax()).is_some_and(|r| self.offset < r.end())
        {
          match self.sig_exp(&inner) {
            Outcome::Truncated => return Outcome::Truncated,
            Outcome::Complete => {}
          }
        }
        if let Some(range) = non_trivia_range(w.syntax()) {
          self.cut_end = Some(range.end());
        }
        Outcome::Complete
      }
      ast::SigExp::NameSigExp(_) => {
        if let Some(range) = non_trivia_range(exp.syntax()) {
          self.cut_end = Some(range.end());
        }
        Outcome::Complete
      }
    }
  }
}

fn is_trivia(kind: SyntaxKind) -> bool {
  matches!(kind, SyntaxKind::Whitespace | SyntaxKind::BlockComment)
}

fn non_trivia_range(node: &SyntaxNode) -> Option<TextRange> {
  let range = node.text_range();
  let mut start = None;
  let mut tok = node.first_token();
  while let Some(t) = tok {
    if t.text_range().start() >= range.end() {
      break;
    }
    if !is_trivia(t.kind()) {
      start = Some(t.text_range().start());
      break;
    }
    tok = t.next_token();
  }
  let start = start?;
  let mut end = start;
  let mut tok = node.last_token();
  while let Some(t) = tok {
    if t.text_range().end() <= range.start() {
      break;
    }
    if !is_trivia(t.kind()) {
      end = t.text_range().end();
      break;
    }
    tok = t.prev_token();
  }
  Some(TextRange::new(start, end))
}

fn range_without_trailing(node: &SyntaxNode, trailing: Option<&SyntaxToken>) -> Option<TextRange> {
  let full = non_trivia_range(node)?;
  let Some(trailing) = trailing else {
    return Some(full);
  };
  let mut tok = trailing.prev_token();
  while let Some(t) = tok {
    if t.text_range().end() <= full.start() {
      break;
    }
    if !is_trivia(t.kind()) {
      return Some(TextRange::new(full.start(), t.text_range().end()));
    }
    tok = t.prev_token();
  }
  Some(full)
}
