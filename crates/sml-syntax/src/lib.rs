//! Types for working with SML syntax trees.

#[allow(clippy::pedantic, missing_debug_implementations, missing_docs)]
pub mod ast {
  include!(concat!(env!("OUT_DIR"), "/ast.rs"));
}

#[allow(clippy::pedantic, missing_debug_implementations, missing_docs)]
pub mod kind {
  include!(concat!(env!("OUT_DIR"), "/kind.rs"));
}

use ast::AstNode as _;

fn custom_node_range(node: kind::SyntaxNode) -> Option<rowan::TextRange> {
  if let Some(node) = ast::CaseExp::cast(node.clone()) {
    let case_kw = node.case_kw()?;
    let of_kw = node.of_kw()?;
    return Some(rowan::TextRange::new(case_kw.text_range().start(), of_kw.text_range().end()));
  }
  if let Some(node) = ast::LetExp::cast(node.clone()) {
    return Some(node.let_kw()?.text_range());
  }
  if let Some(node) = ast::LocalDec::cast(node.clone()) {
    return Some(node.local_dec_hd()?.local_kw()?.text_range());
  }
  if let Some(node) = ast::LetStrExp::cast(node.clone()) {
    return Some(node.let_kw()?.text_range());
  }
  if let Some(node) = ast::StructStrExp::cast(node.clone()) {
    return Some(node.struct_kw()?.text_range());
  }
  if let Some(node) = ast::SigSigExp::cast(node) {
    return Some(node.sig_kw()?.text_range());
  }
  None
}

/// Returns the node range for the node, which is either a custom node range to allow for better
/// readability or the whole actual range of the node.
///
/// For example, given a node for a `case` expressions, this will return node range that only covers
/// the `case ... of`. This is so the range is across fewer (usually one) line(s) than if we used
/// the range of the whole `case` and all of its matcher arms.
#[must_use]
pub fn node_range(node: &kind::SyntaxNode) -> rowan::TextRange {
  custom_node_range(node.clone()).unwrap_or_else(|| node.text_range())
}

/// Returns the best token in the node at the offset.
#[must_use]
pub fn node_token(syntax: &kind::SyntaxNode, offset: rowan::TextSize) -> Option<kind::SyntaxToken> {
  match syntax.token_at_offset(offset) {
    rowan::TokenAtOffset::None => None,
    rowan::TokenAtOffset::Single(t) => Some(t),
    rowan::TokenAtOffset::Between(t1, t2) => {
      Some(if priority(t1.kind()) >= priority(t2.kind()) { t1 } else { t2 })
    }
  }
}

/// Information about the non-trivia token immediately preceding an offset.
#[derive(Debug)]
pub struct PrevToken {
  /// The last non-trivia token starting strictly before `offset`.
  pub token: kind::SyntaxToken,
  /// Whether there is trivia between the end of `token` and `offset`.
  pub has_space: bool,
  /// Whether any trivia between the end of `token` and `offset` contains a newline.
  pub has_newline: bool,
}

/// Returns information about the non-trivia token at or before `offset`, or `None` if `offset` is
/// strictly inside a block comment or has no preceding non-trivia token.
#[must_use]
pub fn prev_non_trivia_token(
  syntax: &kind::SyntaxNode,
  offset: rowan::TextSize,
) -> Option<PrevToken> {
  use token::Triviable as _;
  let mut cur = match syntax.token_at_offset(offset) {
    rowan::TokenAtOffset::None => return None,
    rowan::TokenAtOffset::Single(t) => {
      if t.kind() == kind::SyntaxKind::BlockComment {
        return None;
      }
      if !t.kind().is_trivia() {
        return (t.text_range().start() < offset).then_some(PrevToken {
          token: t,
          has_space: false,
          has_newline: false,
        });
      }
      t
    }
    rowan::TokenAtOffset::Between(left, _) => left,
  };
  let mut has_space = false;
  let mut has_newline = false;
  loop {
    if !cur.kind().is_trivia() {
      return Some(PrevToken { token: cur, has_space, has_newline });
    }
    has_space = true;
    let range = cur.text_range();
    let text = if offset < range.end() {
      let len = usize::from(offset - range.start());
      &cur.text()[..len]
    } else {
      cur.text()
    };
    if text.contains('\n') {
      has_newline = true;
    }
    cur = cur.prev_token()?;
  }
}

/// If `offset` is immediately between trivia on the left and a non-trivia token on the right,
/// returns that right-hand non-trivia token.
#[must_use]
pub fn right_non_trivia_token(
  syntax: &kind::SyntaxNode,
  offset: rowan::TextSize,
) -> Option<kind::SyntaxToken> {
  use token::Triviable as _;
  match syntax.token_at_offset(offset) {
    rowan::TokenAtOffset::Between(left, right)
      if left.kind().is_trivia() && !right.kind().is_trivia() =>
    {
      Some(right)
    }
    _ => None,
  }
}

fn priority(kind: kind::SyntaxKind) -> u8 {
  match kind {
    kind::SyntaxKind::Name => 5,
    kind::SyntaxKind::OpKw | kind::SyntaxKind::Dot => 4,
    kind::SyntaxKind::LRound
    | kind::SyntaxKind::RRound
    | kind::SyntaxKind::LCurly
    | kind::SyntaxKind::RCurly => 3,
    kind::SyntaxKind::Comma
    | kind::SyntaxKind::Colon
    | kind::SyntaxKind::Star
    | kind::SyntaxKind::Eq => 2,
    kind::SyntaxKind::Whitespace | kind::SyntaxKind::BlockComment | kind::SyntaxKind::Invalid => 0,
    _ => 1,
  }
}
