//! Tests for diagnostic quick fixes.

use crate::check::{input, raw};
use text_pos::RangeUtf16;

fn apply_fix(sml: &str, expected_title: &str) -> String {
  let (inp, _) = input::get(raw::one_file_fs(sml));
  assert!(inp.errors.is_empty(), "{:?}", inp.errors);
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options {
      ignore: config::init::DiagnosticsIgnore::None,
      ..analysis::diagnostic::Options::default()
    },
  );
  let got = an.get_many(&inp);
  let (&path, ds) =
    got.iter().find(|(_, ds)| !ds.is_empty()).expect("expected at least one diagnostic");
  let mut all_fixes = Vec::new();
  let mut matched = None;
  for diag in ds {
    let cursor = RangeUtf16 { start: diag.range.start, end: diag.range.start };
    for qf in an.quick_fixes(path.wrap(cursor)) {
      if qf.title == expected_title && matched.is_none() {
        matched = Some(qf);
      } else {
        all_fixes.push(qf);
      }
    }
  }
  let fix = matched.unwrap_or_else(|| {
    panic!("expected quick fix {expected_title:?}, got {all_fixes:?} for {ds:?}")
  });
  let db = an.source_pos_db(path).expect("should have pos db");
  let text_range = db.text_range_utf16(fix.range).expect("should convert range");
  let start: usize = text_range.start().into();
  let end: usize = text_range.end().into();
  let mut out = sml.to_owned();
  out.replace_range(start..end, &fix.new_text);
  out
}

#[test]
fn add_op() {
  let got = apply_fix("val _ = +", "Add `op`");
  assert_eq!(got, "val _ = op +");
}

#[test]
fn remove_op() {
  let got = apply_fix("val x = 1\nval _ = op x", "Remove unnecessary `op`");
  assert_eq!(got, "val x = 1\nval _ = x");
}

#[test]
fn wrap_in_parens() {
  let got = apply_fix("val _ = 1 + if true then 2 else 3", "Wrap expression in parentheses");
  assert_eq!(got, "val _ = 1 + (if true then 2 else 3)");
}

#[test]
fn remove_parens_exp() {
  let got = apply_fix("val _ = (1)", "Remove unnecessary parentheses");
  assert_eq!(got, "val _ = 1");
}

#[test]
fn remove_parens_pat() {
  let got = apply_fix("val (x) = 1\nval _ = x", "Remove unnecessary parentheses");
  assert_eq!(got, "val x = 1\nval _ = x");
}

#[test]
fn remove_parens_ty() {
  let got = apply_fix("type t = (int)", "Remove unnecessary parentheses");
  assert_eq!(got, "type t = int");
}

#[test]
fn remove_semicolon() {
  let got = apply_fix("val _ = 1;", "Remove unnecessary `;`");
  assert_eq!(got, "val _ = 1");
}

#[test]
fn remove_trailing_comma() {
  let got = apply_fix("val _ = (1, 2,)", "Remove trailing `,`");
  assert_eq!(got, "val _ = (1, 2)");
}

#[test]
fn remove_trailing_semicolon() {
  let got = apply_fix("val _ = (1; 2;)", "Remove trailing `;`");
  assert_eq!(got, "val _ = (1; 2)");
}

#[test]
fn replace_eqtype_with_type() {
  let got = apply_fix("eqtype t = int", "Replace `eqtype` with `type`");
  assert_eq!(got, "type t = int");
}

#[test]
fn replace_opaque_ascription() {
  let got = apply_fix("val _ :> int = 1", "Replace `:>` with `:`");
  assert_eq!(got, "val _ : int = 1");
}

#[test]
fn replace_empty_record_exp() {
  let got = apply_fix("val _ = {}", "Replace `{}` with `()`");
  assert_eq!(got, "val _ = ()");
}

#[test]
fn replace_empty_record_ty() {
  let got = apply_fix("type t = {}", "Replace `{}` with `unit`");
  assert_eq!(got, "type t = unit");
}

#[test]
fn replace_undefined_suggestion() {
  let got = apply_fix("val _ = True", "Replace `True` with `true`");
  assert_eq!(got, "val _ = true");
}

#[test]
fn eta_reduce() {
  let got = apply_fix("fun f x = x + 1\nval _ = fn y => f y", "Simplify to `f`");
  assert_eq!(got, "fun f x = x + 1\nval _ = f");
}

#[test]
fn no_fix_outside_range() {
  let sml = "val a = 1\nval _ = (2)";
  let (inp, _) = input::get(raw::one_file_fs(sml));
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let got = an.get_many(&inp);
  let (&path, _) = got.iter().find(|(_, ds)| !ds.is_empty()).unwrap();
  let line_0_start = text_pos::PositionUtf16 { line: 0, col: 0 };
  let fixes = an.quick_fixes(path.wrap(RangeUtf16 { start: line_0_start, end: line_0_start }));
  assert!(fixes.is_empty(), "{fixes:?}");
}
