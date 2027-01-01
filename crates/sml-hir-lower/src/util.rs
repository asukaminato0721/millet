//! Utilities.

use config::lang::Language;
use diagnostic::{Code, Severity};
use fast_hash::FxHashMap;
use sml_syntax::ast::{AstNode as _, SyntaxNodePtr};
use std::fmt;
use text_size_util::TextRange;

/// Pointers between the AST and the HIR.
#[derive(Debug, Default)]
pub struct Ptrs {
  hir_to_ast: FxHashMap<sml_hir::Idx, SyntaxNodePtr>,
  /// allow a multi mapping for this direction
  ast_to_hir: FxHashMap<SyntaxNodePtr, Vec<sml_hir::Idx>>,
}

impl Ptrs {
  /// Returns the unique syntax pointer for an HIR index.
  #[must_use]
  pub fn hir_to_ast(&self, idx: sml_hir::Idx) -> Option<SyntaxNodePtr> {
    self.hir_to_ast.get(&idx).copied()
  }

  /// Returns one of possibly many HIR indices for the syntax pointer.
  #[must_use]
  pub fn ast_to_hir(&self, ptr: &SyntaxNodePtr) -> Option<sml_hir::Idx> {
    // prefer newer
    self.ast_to_hir.get(ptr)?.last().copied()
  }

  /// Returns all of the possibly many HIR indices for the syntax pointer.
  #[must_use]
  pub fn ast_to_hir_all(&self, ptr: &SyntaxNodePtr) -> Option<&[sml_hir::Idx]> {
    self.ast_to_hir.get(ptr).map(Vec::as_slice)
  }

  fn insert(&mut self, idx: sml_hir::Idx, ptr: SyntaxNodePtr) {
    assert!(self.hir_to_ast.insert(idx, ptr).is_none());
    self.ast_to_hir.entry(ptr).or_default().push(idx);
  }
}

#[derive(Debug)]
pub(crate) enum ErrorKind {
  FunBindMismatchedName(String, String),
  FunBindWrongNumPats(usize, usize),
  InvalidRealLit,
  InvalidNumLab,
  ZeroNumLab,
  HexNumLab,
  MultipleRestPatRows,
  RestPatRowNotLast,
  RequiresOperand,
  DecNotAllowedHere,
  OpBoolBinOp,
  ExpNotAllowedHere,
  NonSpecDecSyntax,
  UnnecessaryParens,
  ComplexBoolExp,
  OneArmedCase,
  UnnecessarySemicolon,
  MultipleTypedPat,
  MissingRhs(MissingRhs),
  InvalidSharingType,
  InvalidEqtype,
  DecHole,
  NotSpec,
  AsPatLhsNotName,
  PatNameIsNameOfContainingFun(MatcherFlavor),
  EmptyFun,
  EmptyExpSemiSeq,
  Trailing(Sep),
  Disallowed(Disallowed),
  TopLevelOpen,
  InvalidOpaqueAscription,
  ExceptionCopyRhsNotPath,
  EmptyLet,
  EmptyLocal,
  EmptyRecordPatOrExp,
  EmptyRecordTy,
  DiscouragedTopDecKindForSigFun,
  NoAsForStringEsImportSpec,
}

impl fmt::Display for Error {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match &self.kind {
      ErrorKind::FunBindMismatchedName(want, got) => {
        write!(f, "expected a function clause for `{want}`, found one for `{got}`")
      }
      ErrorKind::FunBindWrongNumPats(want, got) => {
        let s = if *want == 1 { "" } else { "s" };
        write!(f, "expected {want} pattern{s}, found {got}")
      }
      ErrorKind::InvalidRealLit => f.write_str("invalid real literal"),
      ErrorKind::InvalidNumLab => f.write_str("invalid numeric label"),
      ErrorKind::ZeroNumLab => f.write_str("invalid numeric label: numeric labels start at 1"),
      ErrorKind::HexNumLab => f.write_str("invalid numeric label: hexadecimal"),
      ErrorKind::MultipleRestPatRows => f.write_str("multiple `...`"),
      ErrorKind::RestPatRowNotLast => f.write_str("`...` must come last"),
      ErrorKind::RequiresOperand => f.write_str("requires at least 1 operand"),
      ErrorKind::DecNotAllowedHere => f.write_str("structure-level declaration not allowed here"),
      ErrorKind::OpBoolBinOp => f.write_str("`andalso` and `orelse` not allowed with `op`"),
      ErrorKind::ExpNotAllowedHere => f.write_str("expression not allowed here"),
      ErrorKind::NonSpecDecSyntax => {
        f.write_str("specification uses declaration syntax not allowed here")
      }
      ErrorKind::UnnecessaryParens => f.write_str("unnecessary parentheses"),
      ErrorKind::ComplexBoolExp => f.write_str("overly complex `bool` expression"),
      ErrorKind::OneArmedCase => f.write_str("`case` with only one arm"),
      ErrorKind::UnnecessarySemicolon => f.write_str("unnecessary `;`"),
      ErrorKind::MultipleTypedPat => f.write_str("multiple types on one pattern"),
      ErrorKind::MissingRhs(x) => write!(f, "missing right-hand side of {x}"),
      ErrorKind::InvalidSharingType => f.write_str("`sharing type` not allowed here"),
      ErrorKind::InvalidEqtype => f.write_str("`eqtype` not allowed here"),
      ErrorKind::DecHole => f.write_str("declaration hole"),
      ErrorKind::NotSpec => f.write_str("non-specification not allowed here"),
      ErrorKind::AsPatLhsNotName => f.write_str("left-hand side of `as` pattern must be a name"),
      ErrorKind::PatNameIsNameOfContainingFun(flavor) => {
        write!(
          f,
          "name bound in pattern inside a `{flavor}` matches name of a `fun` that contains the `{flavor}`"
        )
      }
      ErrorKind::EmptyFun => f.write_str("`fun` requires at least 1 parameter"),
      ErrorKind::EmptyExpSemiSeq => {
        f.write_str("`;`-separated sequence requires at least 1 expression")
      }
      ErrorKind::Trailing(s) => write!(f, "trailing `{s}`"),
      ErrorKind::Disallowed(item) => write!(f, "disallowed {item}"),
      ErrorKind::TopLevelOpen => write!(f, "top-level `open`"),
      ErrorKind::InvalidOpaqueAscription => f.write_str("opaque ascription not allowed here"),
      ErrorKind::ExceptionCopyRhsNotPath => {
        f.write_str("right-hand side of `exception` copy declaration must be a path")
      }
      ErrorKind::EmptyLet => {
        f.write_str("overly complex `let` expression without declarations in the `let ... in`")
      }
      ErrorKind::EmptyLocal => {
        f.write_str("overly complex `local` declaration without declarations in the `local ... in`")
      }
      ErrorKind::EmptyRecordPatOrExp => {
        f.write_str("the empty record/tuple is usually written as `()`")
      }
      ErrorKind::EmptyRecordTy => {
        f.write_str("the empty record/tuple type is usually written as `unit`")
      }
      ErrorKind::DiscouragedTopDecKindForSigFun => f.write_str(
        "`.sig` and `.fun` files usually contain exactly one `signature` or `functor` respectively",
      ),
      ErrorKind::NoAsForStringEsImportSpec => {
        f.write_str("no `as` for an ES import spec with a string name")
      }
    }
  }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum MissingRhs {
  Dec,
  ExpRow,
}

impl fmt::Display for MissingRhs {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      MissingRhs::Dec => f.write_str("declaration"),
      MissingRhs::ExpRow => f.write_str("record expression row"),
    }
  }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum MatcherFlavor {
  Case,
  Fn,
  Handle,
}

impl fmt::Display for MatcherFlavor {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      MatcherFlavor::Case => f.write_str("case"),
      MatcherFlavor::Fn => f.write_str("fn"),
      MatcherFlavor::Handle => f.write_str("handle"),
    }
  }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum Sep {
  Comma,
  Semi,
}

impl fmt::Display for Sep {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Sep::Comma => f.write_str(","),
      Sep::Semi => f.write_str(";"),
    }
  }
}

#[derive(Debug)]
pub(crate) enum Disallowed {
  Exp(&'static str),
  Dec(&'static str),
  SuccMl(&'static str),
}

impl fmt::Display for Disallowed {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Disallowed::Exp(s) => write!(f, "expression: {s}"),
      Disallowed::Dec(s) => write!(f, "declaration: {s}"),
      Disallowed::SuccMl(s) => write!(f, "Successor ML feature: {s}"),
    }
  }
}

/// An error when lowering.
#[derive(Debug)]
pub struct Error {
  range: TextRange,
  kind: ErrorKind,
}

impl Error {
  /// Returns the range for this.
  #[must_use]
  pub fn range(&self) -> TextRange {
    self.range
  }

  /// Returns the code for this.
  ///
  /// No longer in use:
  ///
  /// - `Code::n(4003)`
  /// - `Code::n(4008)`
  #[must_use]
  pub fn code(&self) -> Code {
    match self.kind {
      ErrorKind::FunBindMismatchedName(_, _) => Code::n(4001),
      ErrorKind::FunBindWrongNumPats(_, _) => Code::n(4002),
      ErrorKind::InvalidRealLit => Code::n(4004),
      ErrorKind::InvalidNumLab | ErrorKind::ZeroNumLab | ErrorKind::HexNumLab => Code::n(4005),
      ErrorKind::MultipleRestPatRows => Code::n(4006),
      ErrorKind::RestPatRowNotLast => Code::n(4007),
      ErrorKind::RequiresOperand => Code::n(4009),
      ErrorKind::DecNotAllowedHere => Code::n(4010),
      ErrorKind::OpBoolBinOp => Code::n(4011),
      ErrorKind::ExpNotAllowedHere => Code::n(4012),
      ErrorKind::NonSpecDecSyntax => Code::n(4013),
      ErrorKind::UnnecessaryParens => Code::n(4014),
      ErrorKind::ComplexBoolExp => Code::n(4015),
      ErrorKind::OneArmedCase => Code::n(4016),
      ErrorKind::UnnecessarySemicolon => Code::n(4017),
      ErrorKind::MultipleTypedPat => Code::n(4018),
      ErrorKind::MissingRhs(_) => Code::n(4019),
      ErrorKind::InvalidSharingType => Code::n(4020),
      ErrorKind::InvalidEqtype => Code::n(4021),
      ErrorKind::DecHole => Code::n(4022),
      ErrorKind::NotSpec => Code::n(4023),
      ErrorKind::AsPatLhsNotName => Code::n(4024),
      ErrorKind::PatNameIsNameOfContainingFun(_) => Code::n(4025),
      ErrorKind::EmptyFun => Code::n(4026),
      ErrorKind::EmptyExpSemiSeq => Code::n(4027),
      ErrorKind::Trailing(_) => Code::n(4028),
      ErrorKind::Disallowed(_) => Code::n(4029),
      ErrorKind::TopLevelOpen => Code::n(4030),
      ErrorKind::InvalidOpaqueAscription => Code::n(4031),
      ErrorKind::ExceptionCopyRhsNotPath => Code::n(4032),
      ErrorKind::EmptyLet => Code::n(4033),
      ErrorKind::EmptyLocal => Code::n(4034),
      ErrorKind::EmptyRecordPatOrExp => Code::n(4035),
      ErrorKind::EmptyRecordTy => Code::n(4036),
      ErrorKind::DiscouragedTopDecKindForSigFun => Code::n(4037),
      ErrorKind::NoAsForStringEsImportSpec => Code::n(4038),
    }
  }

  /// Returns the severity for this.
  #[must_use]
  pub fn severity(&self) -> Severity {
    match self.kind {
      ErrorKind::UnnecessaryParens
      | ErrorKind::ComplexBoolExp
      | ErrorKind::OneArmedCase
      | ErrorKind::UnnecessarySemicolon
      | ErrorKind::MultipleTypedPat
      | ErrorKind::PatNameIsNameOfContainingFun(_)
      | ErrorKind::TopLevelOpen
      | ErrorKind::EmptyLet
      | ErrorKind::EmptyLocal
      | ErrorKind::EmptyRecordPatOrExp
      | ErrorKind::EmptyRecordTy
      | ErrorKind::DiscouragedTopDecKindForSigFun => Severity::Warning,
      _ => Severity::Error,
    }
  }

  /// Returns a hint for how to fix this error.
  #[must_use]
  pub fn hint(&self) -> Option<String> {
    let ret = match &self.kind {
      ErrorKind::FunBindMismatchedName(want, _) => {
        return Some(format!("use `{want}` consistently as the function name in all clauses"));
      }
      ErrorKind::FunBindWrongNumPats(_, _) => {
        "use the same number of patterns in all clauses, or wrap constructor arguments in parentheses"
      }
      ErrorKind::InvalidRealLit => "check the real literal syntax",
      ErrorKind::InvalidNumLab => "use a small positive integer for numeric labels",
      ErrorKind::ZeroNumLab => "numeric labels start at 1; use a positive integer",
      ErrorKind::HexNumLab => "use a positive decimal integer for numeric labels",
      ErrorKind::MultipleRestPatRows => "provide at most one `...` row in a record pattern",
      ErrorKind::RestPatRowNotLast => "move the `...` row to the end of the record pattern",
      ErrorKind::RequiresOperand => {
        "provide at least one operand, or remove the empty declaration/specification"
      }
      ErrorKind::DecNotAllowedHere => {
        "move this declaration to the top level or inside a `struct` or `local`"
      }
      ErrorKind::OpBoolBinOp => {
        "use an anonymous function `fn (a, b) => ...` or a helper function instead"
      }
      ErrorKind::ExpNotAllowedHere => "bind the expression with `val _ = ...` or `val it = ...`",
      ErrorKind::NonSpecDecSyntax => "remove the disallowed syntax from the specification",
      ErrorKind::UnnecessaryParens => "remove the parentheses",
      ErrorKind::ComplexBoolExp => {
        "simplify the boolean expression (e.g. `if e then true else false` -> `e`, `if e then false else true` -> `not e`)"
      }
      ErrorKind::OneArmedCase => "use `val` or `let` instead, or add more arms to the `case`",
      ErrorKind::UnnecessarySemicolon => "remove the semicolon",
      ErrorKind::MultipleTypedPat => {
        "use at most one type annotation per pattern, or annotate the function/body type instead"
      }
      ErrorKind::MissingRhs(_) => "provide a right-hand side",
      ErrorKind::InvalidSharingType => "remove the `sharing type` specification",
      ErrorKind::InvalidEqtype => "change `eqtype` to `type`",
      ErrorKind::DecHole => "replace or remove the declaration hole",
      ErrorKind::NotSpec => "move this declaration out of the signature, or remove it",
      ErrorKind::AsPatLhsNotName => {
        "ensure the left-hand side of `as` is a variable name (optionally with a type annotation)"
      }
      ErrorKind::PatNameIsNameOfContainingFun(flavor) => {
        return Some(format!(
          "wrap the inner `{flavor}` in parentheses, or rename the bound variable to avoid shadowing"
        ));
      }
      ErrorKind::EmptyFun => "add at least one parameter to the `fun` binding",
      ErrorKind::EmptyExpSemiSeq => "add at least one expression to the sequence",
      ErrorKind::Trailing(sep) => return Some(format!("remove the trailing `{sep}`")),
      ErrorKind::Disallowed(_) => "allow this feature in `millet.toml`, or remove its usage",
      ErrorKind::TopLevelOpen => {
        "scope the `open` inside `local ... in ... end` or `let ... in ... end`, or use qualified names"
      }
      ErrorKind::InvalidOpaqueAscription => "use transparent ascription `:` instead of `:>`",
      ErrorKind::ExceptionCopyRhsNotPath => "use an exception path on the right-hand side of `=`",
      ErrorKind::EmptyLet => {
        "replace the `let` expression with its body, or add declarations in `let ... in`"
      }
      ErrorKind::EmptyLocal => {
        "replace the `local` declaration with the declarations in `in ... end`, or add declarations in `local ... in`"
      }
      ErrorKind::EmptyRecordPatOrExp => "replace `{}` with `()`",
      ErrorKind::EmptyRecordTy => "replace `{}` with `unit`",
      ErrorKind::DiscouragedTopDecKindForSigFun => {
        "define a single matching top-level declaration, or rename the file to `.sml`"
      }
      ErrorKind::NoAsForStringEsImportSpec => "use the `as <name>` form to name the import",
    };
    Some(ret.to_owned())
  }

  /// Returns the kind of quick fix available for this error, if any.
  #[must_use]
  pub fn quick_fix_kind(&self) -> Option<QuickFixKind> {
    let ret = match self.kind {
      ErrorKind::UnnecessaryParens => QuickFixKind::RemoveParens,
      ErrorKind::UnnecessarySemicolon => QuickFixKind::RemoveSemicolon,
      ErrorKind::InvalidEqtype => QuickFixKind::ReplaceEqtypeWithType,
      ErrorKind::Trailing(Sep::Comma) => QuickFixKind::RemoveTrailingComma,
      ErrorKind::Trailing(Sep::Semi) => QuickFixKind::RemoveTrailingSemicolon,
      ErrorKind::InvalidOpaqueAscription => QuickFixKind::ReplaceOpaqueAscription,
      ErrorKind::EmptyRecordPatOrExp => QuickFixKind::ReplaceEmptyRecordWithUnit,
      ErrorKind::EmptyRecordTy => QuickFixKind::ReplaceEmptyRecordTyWithUnit,
      _ => return None,
    };
    Some(ret)
  }
}

/// A kind of quick fix for a lowering error.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickFixKind {
  /// Remove unnecessary outer parentheses.
  RemoveParens,
  /// Remove an unnecessary semicolon.
  RemoveSemicolon,
  /// Replace `eqtype` with `type`.
  ReplaceEqtypeWithType,
  /// Remove a trailing comma.
  RemoveTrailingComma,
  /// Remove a trailing semicolon.
  RemoveTrailingSemicolon,
  /// Replace `:>` with `:`.
  ReplaceOpaqueAscription,
  /// Replace `{}` with `()`.
  ReplaceEmptyRecordWithUnit,
  /// Replace `{}` with `unit`.
  ReplaceEmptyRecordTyWithUnit,
}

/// The result of lowering.
#[derive(Debug)]
pub struct Lower {
  /// The errors.
  pub errors: Vec<Error>,
  /// The arenas.
  pub arenas: sml_hir::Arenas,
  /// The pointers.
  pub ptrs: Ptrs,
  /// The top declarations.
  pub root: sml_hir::StrDecSeq,
}

#[derive(Debug)]
pub(crate) struct St<'a> {
  fresh_idx: u32,
  errors: Vec<Error>,
  arenas: sml_hir::Arenas,
  ptrs: Ptrs,
  fun_names: Vec<str_util::Name>,
  lang: &'a Language,
  file_kind: sml_file::Kind,
  level: usize,
  seen_top_level: bool,
}

#[expect(clippy::unnecessary_wraps)]
impl<'a> St<'a> {
  pub(crate) fn new(lang: &'a Language, file_kind: sml_file::Kind) -> St<'a> {
    St {
      fresh_idx: 0,
      errors: Vec::new(),
      arenas: sml_hir::Arenas::default(),
      ptrs: Ptrs::default(),
      fun_names: Vec::new(),
      lang,
      file_kind,
      level: 0,
      seen_top_level: false,
    }
  }

  /// Returns a `Name` that is both:
  /// - not writeable in user code, and will thus not collide with any identifiers in user code;
  /// - distinct from all other `Name`s returned from self thus far, and will thus not collide
  ///   with any of those.
  pub(crate) fn fresh(&mut self) -> str_util::Name {
    let ret = str_util::Name::new(format!("'{}", self.fresh_idx));
    self.fresh_idx += 1;
    ret
  }

  pub(crate) fn err(&mut self, node: &sml_syntax::kind::SyntaxNode, kind: ErrorKind) {
    self.errors.push(Error { range: sml_syntax::node_range(node), kind });
  }

  pub(crate) fn err_tok(&mut self, tok: &sml_syntax::kind::SyntaxToken, kind: ErrorKind) {
    self.errors.push(Error { range: tok.text_range(), kind });
  }

  pub(crate) fn err_wrong_num_pats(
    &mut self,
    case: &sml_syntax::ast::FunBindCase,
    want: usize,
    got: usize,
  ) {
    let range = pats_text_range(case).unwrap_or_else(|| case.syntax().text_range());
    self.errors.push(Error { range, kind: ErrorKind::FunBindWrongNumPats(want, got) });
  }

  pub(crate) fn finish(self, root: sml_hir::StrDecSeq) -> Lower {
    Lower { errors: self.errors, arenas: self.arenas, ptrs: self.ptrs, root }
  }

  pub(crate) fn str_dec(&mut self, val: sml_hir::StrDec, ptr: SyntaxNodePtr) -> sml_hir::StrDecIdx {
    let idx = self.arenas.str_dec.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    idx
  }

  pub(crate) fn str_exp(&mut self, val: sml_hir::StrExp, ptr: SyntaxNodePtr) -> sml_hir::StrExpIdx {
    let idx = self.arenas.str_exp.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    Some(idx)
  }

  pub(crate) fn sig_exp(&mut self, val: sml_hir::SigExp, ptr: SyntaxNodePtr) -> sml_hir::SigExpIdx {
    let idx = self.arenas.sig_exp.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    Some(idx)
  }

  pub(crate) fn spec(&mut self, val: sml_hir::Spec, ptr: SyntaxNodePtr) -> sml_hir::SpecIdx {
    let idx = self.arenas.spec.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    idx
  }

  pub(crate) fn exp(&mut self, val: sml_hir::Exp, ptr: SyntaxNodePtr) -> sml_hir::ExpIdx {
    let idx = self.arenas.exp.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    Some(idx)
  }

  pub(crate) fn dec(&mut self, val: sml_hir::Dec, ptr: SyntaxNodePtr) -> sml_hir::DecIdx {
    let idx = self.arenas.dec.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    idx
  }

  pub(crate) fn pat(&mut self, val: sml_hir::Pat, ptr: SyntaxNodePtr) -> sml_hir::PatIdx {
    let idx = self.arenas.pat.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    Some(idx)
  }

  pub(crate) fn ty(&mut self, val: sml_hir::Ty, ptr: SyntaxNodePtr) -> sml_hir::TyIdx {
    let idx = self.arenas.ty.alloc(val);
    self.ptrs.insert(idx.into(), ptr);
    Some(idx)
  }

  pub(crate) fn push_fun_name(&mut self, name: str_util::Name) {
    self.fun_names.push(name);
  }

  pub(crate) fn pop_fun_name(&mut self) {
    self.fun_names.pop().expect("should have pushed a fun name");
  }

  pub(crate) fn is_name_of_cur_fun(&self, name: &str) -> bool {
    self.fun_names.iter().any(|x| x.as_str() == name)
  }

  pub(crate) fn lang(&self) -> &'a Language {
    self.lang
  }

  pub(crate) fn file_kind(&self) -> sml_file::Kind {
    self.file_kind
  }

  pub(crate) fn inc_level(&mut self) {
    self.level += 1;
  }

  pub(crate) fn dec_level(&mut self) {
    self.level = self.level.checked_sub(1).expect("should have inc'd a level");
  }

  pub(crate) fn is_top_level(&self) -> bool {
    self.level == 0
  }

  pub(crate) fn mark_has_seen_top_level(&mut self) {
    self.seen_top_level = true;
  }

  /// returns whether we have already seen at least one top level dec
  pub(crate) fn seen_top_level(&self) -> bool {
    self.seen_top_level
  }
}

fn pats_text_range(case: &sml_syntax::ast::FunBindCase) -> Option<text_size_util::TextRange> {
  let mut pats = case.pats();
  let first = pats.next()?;
  let mut last = pats.next()?;
  loop {
    last = match pats.next() {
      Some(x) => x,
      None => break,
    }
  }
  Some(first.syntax().text_range().cover(last.syntax().text_range()))
}
