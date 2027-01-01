//! Tests for SML/NJ integration (project file ordering and syntax-aware truncation up to cursor).

use crate::check::{input, raw};
use text_pos::PositionUtf16;

fn check_typechecks(sml: &str) {
  let (inp, _) = input::get(raw::one_file_fs(sml));
  assert!(inp.errors.is_empty(), "input errors: {:?}", inp.errors);
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let errors = an.get_many(&inp);
  let all: Vec<_> = errors.into_values().flatten().collect();
  assert!(all.is_empty(), "expected no errors for:\n---\n{sml}\n---\ngot: {all:#?}");
}

/// Extracts the cursor marker `<|>` from `src`, returning `(clean_src, pos)`.
fn extract_cursor(src: &str) -> (String, PositionUtf16) {
  let idx = src.find("<|>").expect("test source must contain `<|>` cursor marker");
  let before = &src[..idx];
  let clean = format!("{before}{}", &src[idx + 3..]);
  let line = u32::try_from(before.bytes().filter(|&b| b == b'\n').count()).unwrap();
  let last_line = before.rsplit('\n').next().unwrap_or(before);
  let col = u32::try_from(last_line.encode_utf16().count()).unwrap();
  (clean, PositionUtf16 { line, col })
}

fn truncate_str(src_with_cursor: &str) -> String {
  let (clean, pos) = extract_cursor(src_with_cursor);
  let an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  an.source_up_to_cursor_str(&clean, pos).expect("should truncate source")
}

#[test]
fn mlb_preceding_files_order() {
  let (inp, mut paths) = input::get([
    ("sources.mlb", "a.sml\nb.sml\nc.sml\n"),
    ("a.sml", "val a = 1\n"),
    ("b.sml", "val b = a + 1\n"),
    ("c.sml", "val c = b + 1\n"),
  ]);
  assert!(inp.errors.is_empty());
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let errors = an.get_many(&inp);
  assert!(errors.values().all(Vec::is_empty));

  let id = |name: &str, store: &mut paths::Store| {
    store.get_id(
      paths::CleanPathBuf::new(std::path::Path::new("/").join(name).as_path())
        .unwrap()
        .as_clean_path(),
    )
  };
  let a = id("a.sml", &mut paths);
  let b = id("b.sml", &mut paths);
  let c = id("c.sml", &mut paths);
  let mlb = id("sources.mlb", &mut paths);

  let ctx_a = an.smlnj_context(a, None, None);
  assert_eq!(ctx_a.root_group, Some(mlb));
  assert_eq!(ctx_a.preceding_files, vec![]);
  assert_eq!(ctx_a.project_files, vec![a, b, c]);

  let ctx_b = an.smlnj_context(b, None, None);
  assert_eq!(ctx_b.root_group, Some(mlb));
  assert_eq!(ctx_b.preceding_files, vec![a]);
  assert_eq!(ctx_b.project_files, vec![a, b, c]);

  let ctx_c = an.smlnj_context(c, None, None);
  assert_eq!(ctx_c.root_group, Some(mlb));
  assert_eq!(ctx_c.preceding_files, vec![a, b]);
  assert_eq!(ctx_c.project_files, vec![a, b, c]);
}

#[test]
fn mlb_nested_and_ignored_and_multiple_roots() {
  let (inp, mut paths) = input::get([
    ("millet.toml", "version = 1\nworkspace.root = \"*/sources.mlb\"\n"),
    ("shared.mlb", "s1.sml\ns2.sml\n"),
    ("s1.sml", "val s1 = 1\n"),
    ("s2.sml", "val s2 = s1 + 1\n"),
    (
      "bar/sources.mlb",
      "../shared.mlb\nann \"milletIgnore true\" in ignored.sml end\nlocal a.sml in b.sml end\n",
    ),
    ("bar/ignored.sml", "val bad = nope\n"),
    ("bar/a.sml", "val a = s2 + 1\n"),
    ("bar/b.sml", "val b = a + 1\n"),
    ("quz/sources.mlb", "../shared.mlb\nc.sml\n"),
    ("quz/c.sml", "val c = s2 + 1\n"),
  ]);
  assert!(inp.errors.is_empty(), "{:?}", inp.errors);
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let errors = an.get_many(&inp);
  assert!(errors.values().all(Vec::is_empty), "{errors:?}");

  let id = |name: &str, store: &mut paths::Store| {
    store.get_id(
      paths::CleanPathBuf::new(std::path::Path::new("/").join(name).as_path())
        .unwrap()
        .as_clean_path(),
    )
  };
  let s1 = id("s1.sml", &mut paths);
  let s2 = id("s2.sml", &mut paths);
  let a = id("bar/a.sml", &mut paths);
  let b = id("bar/b.sml", &mut paths);
  let c = id("quz/c.sml", &mut paths);

  // `bar/b.sml` should get `[s1, s2, bar/a.sml]` (ignoring `ignored.sml` and `quz/c.sml`).
  let ctx_b = an.smlnj_context(b, None, None);
  assert_eq!(ctx_b.preceding_files, vec![s1, s2, a]);

  // `quz/c.sml` should STILL get `[s1, s2]` even though `shared.mlb` was cached from `bar`.
  let ctx_c = an.smlnj_context(c, None, None);
  assert_eq!(ctx_c.preceding_files, vec![s1, s2]);
}

#[test]
fn cm_topological_preceding_files() {
  let (inp, mut paths) = input::get([
    ("sources.cm", "Group is\n  b.sml\n  a.sml\n"),
    ("a.sml", "structure A = struct val x = 1 end\n"),
    ("b.sml", "structure B = struct val y = A.x + 1 end\n"),
  ]);
  assert!(inp.errors.is_empty(), "{:?}", inp.errors);
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let errors = an.get_many(&inp);
  assert!(errors.values().all(Vec::is_empty), "{errors:?}");

  let id = |name: &str, store: &mut paths::Store| {
    store.get_id(
      paths::CleanPathBuf::new(std::path::Path::new("/").join(name).as_path())
        .unwrap()
        .as_clean_path(),
    )
  };
  let a = id("a.sml", &mut paths);
  let b = id("b.sml", &mut paths);
  let cm = id("sources.cm", &mut paths);

  let ctx_b = an.smlnj_context(b, None, None);
  assert_eq!(ctx_b.root_group, Some(cm));
  assert_eq!(ctx_b.preceding_files, vec![a]);
  assert_eq!(ctx_b.project_files, vec![a, b]);
}

#[test]
fn truncate_top_level_decs() {
  let got = truncate_str("val x = 1\nval y = x<|> + 2\nval z = y + 3\n");
  pretty_assertions::assert_str_eq!(got, "val x = 1\nval y = x + 2");
  check_typechecks(&got);
}

#[test]
fn truncate_blank_line_between_decs() {
  let got = truncate_str("val x = 1\n<|>\nval y = 2\n");
  pretty_assertions::assert_str_eq!(got, "val x = 1");
  check_typechecks(&got);
}

#[test]
fn truncate_before_first_dec() {
  let got = truncate_str("(* comment *)\n<|>\nval x = 1\n");
  pretty_assertions::assert_str_eq!(got, "");
}

#[test]
fn truncate_inside_structure() {
  let got = truncate_str(
    "val a = 1\nstructure Foo = struct\n  val x = a\n  val y = x + 1<|>\n  val z = y + 2\nend\nval after = Foo.z\n",
  );
  pretty_assertions::assert_str_eq!(
    got,
    "val a = 1\nstructure Foo = struct\n  val x = a\n  val y = x + 1\nend"
  );
  check_typechecks(&got);
}

#[test]
fn truncate_inside_ascribed_structure_drops_ascription_and_preserves_lines() {
  let got = truncate_str(
    "signature SIG = sig\n  val x : int\n  val z : int\nend\nstructure Foo :> SIG = struct\n  val x = 1<|>\n  val z = 2\nend\n",
  );
  pretty_assertions::assert_str_eq!(
    got,
    "signature SIG = sig\n  val x : int\n  val z : int\nend\nstructure Foo        = struct\n  val x = 1\nend"
  );
  // Check line number of `val x = 1` is unchanged (line index 5 -> 1-based line 6).
  assert_eq!(got.lines().nth(5), Some("  val x = 1"));
  check_typechecks(&got);
}

#[test]
fn truncate_multiline_ascription_preserves_line_numbers() {
  let got = truncate_str(
    "structure Foo : sig\n  val x : int\n  val z : int\nend = struct\n  val x = 1<|>\n  val z = 2\nend\n",
  );
  assert_eq!(got.lines().nth(4), Some("  val x = 1"));
  check_typechecks(&got);
}

#[test]
fn truncate_at_last_dec_of_ascribed_structure_keeps_ascription() {
  let got = truncate_str(
    "signature SIG = sig\n  val x : int\n  val z : int\nend\nstructure Foo :> SIG = struct\n  val x = 1\n  val z = 2<|>\nend\nval after = Foo.z\n",
  );
  pretty_assertions::assert_str_eq!(
    got,
    "signature SIG = sig\n  val x : int\n  val z : int\nend\nstructure Foo :> SIG = struct\n  val x = 1\n  val z = 2\nend"
  );
  check_typechecks(&got);
}

#[test]
fn truncate_nested_structures() {
  let got = truncate_str(
    "signature SA = sig val after : int end\nsignature SB = sig val y : int end\nstructure A : SA = struct\n  structure B : SB = struct\n    val x = 1<|>\n    val y = 2\n  end\n  val after = 3\nend\n",
  );
  pretty_assertions::assert_str_eq!(
    got,
    "signature SA = sig val after : int end\nsignature SB = sig val y : int end\nstructure A      = struct\n  structure B      = struct\n    val x = 1\nend\nend"
  );
  check_typechecks(&got);
}

#[test]
fn truncate_unclosed_structure() {
  let got = truncate_str("structure Foo = struct\n  val x = 1\n  val y = x + 1<|>\n");
  pretty_assertions::assert_str_eq!(
    got,
    "structure Foo = struct\n  val x = 1\n  val y = x + 1\nend"
  );
  check_typechecks(&got);

  // Nested unclosed structures with cursor on a trailing blank line.
  let got_nested = truncate_str("structure A = struct\n  structure B = struct\n    val x = 1\n<|>");
  pretty_assertions::assert_str_eq!(
    got_nested,
    "structure A = struct\n  structure B = struct\n    val x = 1\nend\nend"
  );
  check_typechecks(&got_nested);
}

#[test]
fn truncate_right_after_struct_kw() {
  let got = truncate_str("structure Foo = struct\n  <|>\n  val x = 1\nend\n");
  pretty_assertions::assert_str_eq!(got, "structure Foo = struct\nend");
  check_typechecks(&got);
}

#[test]
fn truncate_structure_and_bindings() {
  // Cursor inside A: drops `and B` and closes A.
  let got1 = truncate_str(
    "structure A = struct\n  val a1 = 1<|>\n  val a2 = 2\nend\nand B = struct\n  val b = 3\nend\n",
  );
  pretty_assertions::assert_str_eq!(got1, "structure A = struct\n  val a1 = 1\nend");
  check_typechecks(&got1);

  // Cursor on last dec of A: keeps complete A, drops trailing `and`.
  let got2 =
    truncate_str("structure A = struct\n  val a1 = 1<|>\nend\nand B = struct\n  val b = 3\nend\n");
  pretty_assertions::assert_str_eq!(got2, "structure A = struct\n  val a1 = 1\nend");
  check_typechecks(&got2);

  // Cursor inside B: keeps complete A + `and`, closes B.
  let got3 = truncate_str(
    "structure A = struct\n  val a1 = 1\nend\nand B = struct\n  val b1 = 2<|>\n  val b2 = 3\nend\n",
  );
  pretty_assertions::assert_str_eq!(
    got3,
    "structure A = struct\n  val a1 = 1\nend\nand B = struct\n  val b1 = 2\nend"
  );
  check_typechecks(&got3);
}

#[test]
fn truncate_local_dec() {
  // Cursor in `local` header: blanks `local` so local helpers are exposed at top level.
  let got_hd = truncate_str(
    "val pre = 0\nlocal\n  val a = pre + 1<|>\n  val b = 2\nin\n  val c = a + b\nend\n",
  );
  pretty_assertions::assert_str_eq!(got_hd, "val pre = 0\n     \n  val a = pre + 1");
  check_typechecks(&got_hd);

  // Cursor in `in` body: keeps `local ... in` and closes with `end`.
  let got_tl = truncate_str("local\n  val a = 1\nin\n  val b = a + 1<|>\n  val c = b + 1\nend\n");
  pretty_assertions::assert_str_eq!(got_tl, "local\n  val a = 1\nin\n  val b = a + 1\nend");
  check_typechecks(&got_tl);
}

#[test]
fn truncate_functor_and_signature() {
  let got_functor = truncate_str(
    "signature IN = sig val a : int end\nsignature OUT = sig val b : int val c : int end\nfunctor F (X : IN) : OUT = struct\n  val b = X.a<|>\n  val c = b + 1\nend\n",
  );
  pretty_assertions::assert_str_eq!(
    got_functor,
    "signature IN = sig val a : int end\nsignature OUT = sig val b : int val c : int end\nfunctor F (X : IN)       = struct\n  val b = X.a\nend"
  );
  check_typechecks(&got_functor);

  let got_sig = truncate_str(
    "signature S = sig\n  type t\n  val x : t<|>\n  val y : t\nend where type t = int\n",
  );
  pretty_assertions::assert_str_eq!(got_sig, "signature S = sig\n  type t\n  val x : t\nend");
  check_typechecks(&got_sig);
}

#[test]
fn truncate_let_str_exp() {
  let got_decs = truncate_str(
    "structure Foo = let\n  val a = 1<|>\n  val b = 2\nin\n  struct val x = a + b end\nend\n",
  );
  pretty_assertions::assert_str_eq!(
    got_decs,
    "structure Foo = let\n  val a = 1\nin struct end end"
  );
  check_typechecks(&got_decs);

  let got_body = truncate_str(
    "structure Foo = let\n  val a = 1\nin\n  struct\n    val x = a<|>\n    val y = x + 1\n  end\nend\n",
  );
  pretty_assertions::assert_str_eq!(
    got_body,
    "structure Foo = let\n  val a = 1\nin\n  struct\n    val x = a\nend\nend"
  );
  check_typechecks(&got_body);
}

#[test]
fn mlb_project_with_cursor_in_middle_file() {
  let (b_src, pos) =
    extract_cursor("structure B = struct\n  val y = A.x + 1<|>\n  val z = y + 2\nend\n");
  let (inp, mut paths) = input::get([
    ("sources.mlb", "a.sml\nb.sml\nc.sml\n"),
    ("a.sml", "structure A = struct val x = 1 end\n"),
    ("b.sml", b_src.as_str()),
    ("c.sml", "val total = B.z\n"),
  ]);
  assert!(inp.errors.is_empty());
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let errors = an.get_many(&inp);
  assert!(errors.values().all(Vec::is_empty));

  let id = |name: &str, store: &mut paths::Store| {
    store.get_id(
      paths::CleanPathBuf::new(std::path::Path::new("/").join(name).as_path())
        .unwrap()
        .as_clean_path(),
    )
  };
  let a = id("a.sml", &mut paths);
  let b = id("b.sml", &mut paths);

  let ctx = an.smlnj_context(b, Some(pos), None);
  assert_eq!(ctx.preceding_files, vec![a]);
  let truncated = ctx.source.expect("should return truncated source");
  pretty_assertions::assert_str_eq!(truncated, "structure B = struct\n  val y = A.x + 1\nend");
  // Check that `a.sml` + truncated `b.sml` typechecks cleanly together.
  let (inp2, _) = input::get([
    ("sources.mlb", "a.sml\nb.sml\n"),
    ("a.sml", "structure A = struct val x = 1 end\n"),
    ("b.sml", truncated.as_str()),
  ]);
  let mut an2 = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  let errors2 = an2.get_many(&inp2);
  assert!(errors2.values().all(Vec::is_empty), "{errors2:?}");
}
