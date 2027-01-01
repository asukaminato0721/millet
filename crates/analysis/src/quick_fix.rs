//! Quick fixes (code actions) for diagnostics.

use sml_file_syntax::{sml_hir_lower, sml_lex, sml_parse};
use sml_syntax::ast::{self, AstNode as _};
use sml_syntax::kind::{SyntaxKind, SyntaxNode};
use text_pos::RangeUtf16;
use text_size_util::TextRange;

/// A quick fix code action.
#[derive(Debug, PartialEq, Eq)]
pub struct QuickFix {
  /// The user-facing title of the quick fix.
  pub title: String,
  /// The range to replace.
  pub range: RangeUtf16,
  /// The replacement text.
  pub new_text: String,
}

pub(crate) fn get(
  file: &mlb_statics::SourceFile,
  range: RangeUtf16,
  ignore: config::init::DiagnosticsIgnore,
) -> Vec<QuickFix> {
  if matches!(ignore, config::init::DiagnosticsIgnore::All) {
    return Vec::new();
  }
  let Some(req_range) = file.syntax.pos_db.text_range_utf16(range) else {
    return Vec::new();
  };
  let root = file.syntax.parse.root.syntax();
  let mut out = Vec::<QuickFix>::new();

  for err in &file.syntax.parse.errors {
    if !ranges_overlap(req_range, err.range()) {
      continue;
    }
    let Some(kind) = err.quick_fix_kind() else { continue };
    if let Some(qf) = parse_quick_fix(file, root, err.range(), kind) {
      out.push(qf);
    }
  }

  for err in &file.syntax.lower.errors {
    if !ranges_overlap(req_range, err.range()) {
      continue;
    }
    let Some(kind) = err.quick_fix_kind() else { continue };
    if let Some(qf) = lower_quick_fix(file, root, err.range(), kind) {
      out.push(qf);
    }
  }

  let has_syntax_error = file
    .syntax
    .lex_errors
    .iter()
    .map(sml_lex::Error::severity)
    .chain(file.syntax.parse.errors.iter().map(sml_parse::parser::Error::severity))
    .chain(file.syntax.lower.errors.iter().map(sml_hir_lower::Error::severity))
    .any(|sev| matches!(sev, diagnostic::Severity::Error));
  let ignore_after_syntax = matches!(ignore, config::init::DiagnosticsIgnore::AfterSyntax);

  if !ignore_after_syntax || !has_syntax_error {
    for err in &file.statics_errors {
      let Some(kind) = err.quick_fix_kind() else { continue };
      let Some(ptr) = file.syntax.lower.ptrs.hir_to_ast(err.idx()) else { continue };
      let node = ptr.to_node(root);
      let err_range = sml_syntax::node_range(&node);
      if !ranges_overlap(req_range, err_range) {
        continue;
      }
      if let Some(qf) = statics_quick_fix(file, &node, kind) {
        out.push(qf);
      }
    }
  }

  out
}

fn ranges_overlap(a: TextRange, b: TextRange) -> bool {
  a.start() <= b.end() && b.start() <= a.end()
}

fn is_trivia(kind: SyntaxKind) -> bool {
  matches!(kind, SyntaxKind::Whitespace | SyntaxKind::BlockComment)
}

fn trimmed_node_range(node: &SyntaxNode) -> Option<TextRange> {
  let node_range = node.text_range();
  let first = std::iter::successors(node.first_token(), sml_syntax::kind::SyntaxToken::next_token)
    .take_while(|t| node_range.contains_range(t.text_range()))
    .find(|t| !is_trivia(t.kind()))?;
  let last = std::iter::successors(node.last_token(), sml_syntax::kind::SyntaxToken::prev_token)
    .take_while(|t| node_range.contains_range(t.text_range()))
    .find(|t| !is_trivia(t.kind()))?;
  Some(TextRange::new(first.text_range().start(), last.text_range().end()))
}

fn parse_quick_fix(
  file: &mlb_statics::SourceFile,
  root: &SyntaxNode,
  err_range: TextRange,
  kind: sml_parse::parser::QuickFixKind,
) -> Option<QuickFix> {
  match kind {
    sml_parse::parser::QuickFixKind::AddOp => {
      let range = file.syntax.pos_db.range_utf16(TextRange::empty(err_range.start()))?;
      Some(QuickFix { title: "Add `op`".to_owned(), range, new_text: "op ".to_owned() })
    }
    sml_parse::parser::QuickFixKind::RemoveOp => {
      let mut del_range = err_range;
      if let Some(tok) = root.token_at_offset(err_range.start()).right_biased()
        && tok.kind() == SyntaxKind::OpKw
        && let Some(next) = tok.next_token()
        && next.kind() == SyntaxKind::Whitespace
        && !next.text().contains('\n')
      {
        del_range = TextRange::new(err_range.start(), next.text_range().end());
      }
      let range = file.syntax.pos_db.range_utf16(del_range)?;
      Some(QuickFix { title: "Remove unnecessary `op`".to_owned(), range, new_text: String::new() })
    }
    sml_parse::parser::QuickFixKind::WrapInParens => {
      let tok = root.token_at_offset(err_range.start()).right_biased()?;
      let exp_node = tok.parent_ancestors().find(|node| {
        matches!(
          node.kind(),
          SyntaxKind::RaiseExp
            | SyntaxKind::IfExp
            | SyntaxKind::WhileExp
            | SyntaxKind::CaseExp
            | SyntaxKind::FnExp
        ) && trimmed_node_range(node).is_some_and(|r| r.start() == err_range.start())
      })?;
      let exp_range = trimmed_node_range(&exp_node)?;
      let text = root.text().slice(exp_range);
      let range = file.syntax.pos_db.range_utf16(exp_range)?;
      Some(QuickFix {
        title: "Wrap expression in parentheses".to_owned(),
        range,
        new_text: format!("({text})"),
      })
    }
  }
}

fn lower_quick_fix(
  file: &mlb_statics::SourceFile,
  root: &SyntaxNode,
  err_range: TextRange,
  kind: sml_hir_lower::QuickFixKind,
) -> Option<QuickFix> {
  match kind {
    sml_hir_lower::QuickFixKind::RemoveParens => {
      let text = root.text().slice(err_range).to_string();
      let inner = text.strip_prefix('(')?.strip_suffix(')')?.trim();
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix {
        title: "Remove unnecessary parentheses".to_owned(),
        range,
        new_text: inner.to_owned(),
      })
    }
    sml_hir_lower::QuickFixKind::RemoveSemicolon => {
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix { title: "Remove unnecessary `;`".to_owned(), range, new_text: String::new() })
    }
    sml_hir_lower::QuickFixKind::RemoveTrailingComma => {
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix { title: "Remove trailing `,`".to_owned(), range, new_text: String::new() })
    }
    sml_hir_lower::QuickFixKind::RemoveTrailingSemicolon => {
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix { title: "Remove trailing `;`".to_owned(), range, new_text: String::new() })
    }
    sml_hir_lower::QuickFixKind::ReplaceEqtypeWithType => {
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix {
        title: "Replace `eqtype` with `type`".to_owned(),
        range,
        new_text: "type".to_owned(),
      })
    }
    sml_hir_lower::QuickFixKind::ReplaceOpaqueAscription => {
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix { title: "Replace `:>` with `:`".to_owned(), range, new_text: ":".to_owned() })
    }
    sml_hir_lower::QuickFixKind::ReplaceEmptyRecordWithUnit => {
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix {
        title: "Replace `{}` with `()`".to_owned(),
        range,
        new_text: "()".to_owned(),
      })
    }
    sml_hir_lower::QuickFixKind::ReplaceEmptyRecordTyWithUnit => {
      let range = file.syntax.pos_db.range_utf16(err_range)?;
      Some(QuickFix {
        title: "Replace `{}` with `unit`".to_owned(),
        range,
        new_text: "unit".to_owned(),
      })
    }
  }
}

fn statics_quick_fix(
  file: &mlb_statics::SourceFile,
  node: &SyntaxNode,
  kind: sml_statics::QuickFixKind<'_>,
) -> Option<QuickFix> {
  match kind {
    sml_statics::QuickFixKind::ReplaceUndefined { name, suggestion } => {
      let trimmed = trimmed_node_range(node)?;
      let text = file.syntax.parse.root.syntax().text().slice(trimmed).to_string();
      if text != name {
        return None;
      }
      let range = file.syntax.pos_db.range_utf16(trimmed)?;
      Some(QuickFix {
        title: format!("Replace `{name}` with `{suggestion}`"),
        range,
        new_text: suggestion.to_owned(),
      })
    }
    sml_statics::QuickFixKind::EtaReduce => {
      let fn_exp = ast::FnExp::cast(node.clone())?;
      let arm = fn_exp.matcher()?.arms().next()?;
      let ast::Exp::AppExp(app) = arm.exp()? else { return None };
      let func = app.func()?;
      let func_range = trimmed_node_range(func.syntax())?;
      let func_text = file.syntax.parse.root.syntax().text().slice(func_range).to_string();
      let fn_range = trimmed_node_range(node)?;
      let range = file.syntax.pos_db.range_utf16(fn_range)?;
      let title = if func_text.contains('\n') {
        "Simplify `fn` expression".to_owned()
      } else {
        format!("Simplify to `{func_text}`")
      };
      Some(QuickFix { title, range, new_text: func_text })
    }
  }
}
