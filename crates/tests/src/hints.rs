//! Tests for diagnostic hints.

use crate::check::{input, raw};

fn get_diagnostics(sml: &str) -> Vec<analysis::diagnostic::Diagnostic<text_pos::RangeUtf16>> {
  let (inp, _) = input::get(raw::one_file_fs(sml));
  assert!(inp.errors.is_empty(), "{:?}", inp.errors);
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  an.get_many(&inp).into_values().flatten().collect()
}

#[test]
fn input_error_hint() {
  let (inp, _) = input::get([("a.mlb", ""), (config::file::PATH, "version = 2")]);
  assert_eq!(inp.errors.len(), 1);
  let hint = inp.errors[0].hint().expect("input error should have a hint");
  assert!(hint.contains("version = 1"), "{hint}");
}

#[test]
fn mlb_statics_hint() {
  let (inp, _) = input::get([("s.mlb", "structure Missing")]);
  assert!(inp.errors.is_empty());
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let ds: Vec<_> = an.get_many(&inp).into_values().flatten().collect();
  assert_eq!(ds.len(), 1);
  assert_eq!(ds[0].code.as_i32(), 1017);
  assert!(ds[0].hint.as_deref().is_some_and(|h| h.contains("export")), "{:?}", ds[0].hint);
}

#[test]
fn lex_error_hints() {
  let ds = get_diagnostics("val _ = ~0w1");
  assert_eq!(ds.len(), 1);
  assert!(ds[0].hint.as_deref().is_some_and(|h| h.contains("`int`")), "{:?}", ds[0].hint);

  let ds = get_diagnostics("val _foo = 1");
  assert!(!ds.is_empty());
  assert!(ds[0].hint.as_deref().is_some_and(|h| h.contains("`_`")), "{:?}", ds[0].hint);
}

#[test]
fn parse_error_hints() {
  let ds = get_diagnostics("val _ = +");
  assert!(ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("`op`"))), "{ds:?}");

  let ds = get_diagnostics("val _ = 1 + if true then 2 else 3");
  assert!(
    ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("parentheses"))),
    "{ds:?}"
  );
}

#[test]
fn lower_error_hints() {
  let ds = get_diagnostics("fun f 1 = 1 | g 2 = 2");
  assert!(ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("`f`"))), "{ds:?}");

  let ds = get_diagnostics("val _ = (1, 2,)");
  assert!(
    ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("trailing `,`"))),
    "{ds:?}"
  );

  let ds = get_diagnostics("val _ = {}");
  assert!(ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("`()`"))), "{ds:?}");
}

#[test]
fn statics_error_hints() {
  let ds = get_diagnostics("val _ = True");
  assert!(
    ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("replace `True` with `true`"))),
    "{ds:?}"
  );

  let ds = get_diagnostics("val _ = totallyUnknownName");
  assert!(ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("spelling"))), "{ds:?}");

  let ds = get_diagnostics("fun f x = x x");
  assert!(
    ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("recursive call"))),
    "{ds:?}"
  );

  let ds = get_diagnostics("val _ : int = true");
  assert!(
    ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("type annotations"))),
    "{ds:?}"
  );

  let ds = get_diagnostics("val _ = case true of true => 1 | false => 2");
  assert!(ds.iter().any(|d| d.hint.as_deref().is_some_and(|h| h.contains("`if"))), "{ds:?}");
}

#[test]
fn naive_fmt_comment_hint() {
  let d = analysis::diagnostic::Diagnostic::naive_fmt_comment(());
  assert!(d.hint.as_deref().is_some_and(|h| h.contains("comment")), "{:?}", d.hint);
}
