//! Tests for signature help (parameter hints).

use crate::check::{input, raw};
use pretty_assertions::assert_eq;
use std::sync::LazyLock;

static FULL: LazyLock<analysis::StdBasis> = LazyLock::new(analysis::StdBasis::full);

#[derive(Debug, PartialEq, Eq)]
struct Want<'a> {
  label: &'a str,
  params: &'a [&'a str],
  active: Option<usize>,
  doc_contains: Option<&'a str>,
}

fn check_impl(files: &[(&str, &str)], std_basis: analysis::StdBasis, want: Option<Want<'_>>) {
  let mut cursor_file = None::<(&str, text_pos::PositionUtf16)>;
  let cleaned: Vec<(&str, String)> = files
    .iter()
    .map(|&(name, contents)| {
      if let Some(idx) = contents.find("$0") {
        assert!(cursor_file.is_none(), "multiple $0 cursors in test");
        assert!(contents[idx + 2..].find("$0").is_none(), "multiple $0 cursors in file");
        let before = &contents[..idx];
        let line = u32::try_from(before.bytes().filter(|&b| b == b'\n').count()).unwrap();
        let last_line = before.rsplit_once('\n').map_or(before, |(_, tail)| tail);
        let col = u32::try_from(last_line.encode_utf16().count()).unwrap();
        cursor_file = Some((name, text_pos::PositionUtf16 { line, col }));
        let mut s = String::with_capacity(contents.len() - 2);
        s.push_str(before);
        s.push_str(&contents[idx + 2..]);
        (name, s)
      } else {
        (name, contents.to_owned())
      }
    })
    .collect();
  let (cursor_name, pos) = cursor_file.expect("test must contain $0 cursor");
  let borrowed: Vec<(&str, &str)> = cleaned.iter().map(|(n, s)| (*n, s.as_str())).collect();
  let (inp, store) = input::get(borrowed);
  assert!(inp.errors.is_empty(), "unexpected input errors: {:?}", inp.errors);
  let mut an = analysis::Analysis::new(std_basis, analysis::diagnostic::Options::default());
  _ = an.get_many(&inp);
  let cursor_path = inp
    .sources
    .keys()
    .copied()
    .find(|&p| store.get_path(p).as_path().ends_with(cursor_name))
    .expect("should find cursor file");
  let got = an.signature_help(cursor_path.wrap(pos));
  match (got, want) {
    (None, None) => {}
    (Some(got), None) => panic!("expected no signature help, got: {got:#?}"),
    (None, Some(want)) => panic!("expected signature help {want:#?}, got None"),
    (Some(got), Some(want)) => {
      let mut prev_end = 0usize;
      for range in &got.parameters {
        assert!(range.start <= range.end, "invalid range {range:?}");
        assert!(range.end <= got.label.len(), "range {range:?} out of bounds for {:?}", got.label);
        assert!(
          prev_end <= range.start,
          "overlapping/unsorted parameter ranges: {prev_end} > {} in {:?}",
          range.start,
          got.parameters
        );
        prev_end = range.end;
      }
      if let Some(active) = got.active_parameter {
        assert!(
          active < got.parameters.len(),
          "active_parameter {active} out of bounds for {} params",
          got.parameters.len()
        );
      }
      let got_params: Vec<&str> = got.parameters.iter().map(|r| &got.label[r.clone()]).collect();
      assert_eq!(got.label, want.label);
      assert_eq!(got_params, want.params);
      assert_eq!(got.active_parameter, want.active);
      if let Some(doc_substr) = want.doc_contains {
        let got_doc = got.documentation.as_deref().unwrap_or("");
        assert!(
          got_doc.contains(doc_substr),
          "expected documentation containing {doc_substr:?}, got {got_doc:?}"
        );
      }
    }
  }
}

fn check(sml: &str, want: Option<Want<'_>>) {
  check_impl(&raw::one_file_fs(sml), analysis::StdBasis::minimal(), want);
}

fn check_with_std(sml: &str, want: Option<Want<'_>>) {
  if raw::env_var_enabled("SKIP_FULL_STD_BASIS") {
    return;
  }
  check_impl(&raw::one_file_fs(sml), FULL.clone(), want);
}

#[test]
fn tuple_complete() {
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint ($01, 10)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint (1, $010)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint (1$0, 10)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint (1,$0 10)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
}

#[test]
fn tuple_incomplete_while_typing() {
  // Auto-closed empty parens: `randint($0)`
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint($0)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // First arg typed, no comma yet: `randint(1$0)`
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint(1$0)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // After comma with auto-closed paren: `randint(1, $0)`
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint(1, $0)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Unclosed paren at EOF: `randint(1, $0`
  check(
    "fun randint (low, high) = low + high\nval _ = randint (1, $0",
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Unclosed paren right after `(` at EOF: `randint($0`
  check(
    "fun randint (low, high) = low + high\nval _ = randint ($0",
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // Unclosed paren followed by another declaration on next line
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint (1, $0
val other = 42
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Unclosed paren with newline inside
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint (
  1,
  $0
val other = 42
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Too many tuple arguments: active_parameter is None
  check(
    r#"
fun randint (low, high) = low + high
val _ = randint (1, 2, $0)
"#,
    Some(Want {
      label: "randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: None,
      doc_contains: None,
    }),
  );
}

#[test]
fn curried() {
  let decl = "fun clamp low high x = if x < low then low else if x > high then high else x\n";
  // After space, before 1st arg
  check(
    &format!("{decl}val _ = clamp $0"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // On 1st arg
  check(
    &format!("{decl}val _ = clamp 0$0"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // After 1st arg + space, waiting for 2nd arg
  check(
    &format!("{decl}val _ = clamp 0 $0"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Before 2nd arg in full call
  check(
    &format!("{decl}val _ = clamp 0 $010 5"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // After 2nd arg + space, waiting for 3rd arg
  check(
    &format!("{decl}val _ = clamp 0 10 $0"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(2),
      doc_contains: None,
    }),
  );
  // On 3rd arg
  check(
    &format!("{decl}val _ = clamp 0 10 5$0"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(2),
      doc_contains: None,
    }),
  );
  // Saturated: after 3rd arg + space -> None
  check(&format!("{decl}val _ = clamp 0 10 5 $0"), None);
}

#[test]
fn curried_multiline() {
  let decl = "fun clamp low high x = if x < low then low else if x > high then high else x\n";
  check(
    &format!("{decl}val _ = clamp\n  0\n  $010\n  5\n"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  check(
    &format!("{decl}val _ = clamp\n  0\n  10\n  5$0\n"),
    Some(Want {
      label: "clamp : (low : int) -> (high : int) -> (x : int) -> int",
      params: &["low : int", "high : int", "x : int"],
      active: Some(2),
      doc_contains: None,
    }),
  );
}

#[test]
fn curried_higher_order_arg_does_not_steal_focus() {
  // When passing a function `f` as the 1st arg to a curried HOF, space after `f` should advance
  // to the 2nd arg of `myMap`, NOT trigger signature help for `f`!
  check(
    r#"
fun myMap f xs =
  case xs of
    nil => nil
  | x :: rest => f x :: myMap f rest
fun inc n = n + 1
val _ = myMap inc $0
"#,
    Some(Want {
      label: "myMap : (f : ?a -> ?b) -> (xs : ?a list) -> ?b list",
      params: &["f : ?a -> ?b", "xs : ?a list"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Inside parens around `inc`, space after `inc` DOES trigger `inc`!
  check(
    r#"
fun inc n = n + 1
fun outer x = x + 1
val _ = outer (inc $0)
"#,
    Some(Want {
      label: "inc : (n : int) -> int",
      params: &["n : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
}

#[test]
fn hybrid_curried_and_tuple() {
  let decl = "fun foo (a : int, b : string) (c : bool) = ()\n";
  // Before opening paren: whole tuple is highlighted
  check(
    &format!("{decl}val _ = foo $0"),
    Some(Want {
      label: "foo : (a : int) * (b : string) -> (c : bool) -> unit",
      params: &["(a : int) * (b : string)", "c : bool"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // Inside tuple elem 0
  check(
    &format!("{decl}val _ = foo ($01, \"hi\")"),
    Some(Want {
      label: "foo : (a : int) * (b : string) -> (c : bool) -> unit",
      params: &["a : int", "b : string", "c : bool"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // Inside tuple elem 1
  check(
    &format!("{decl}val _ = foo (1, $0\"hi\")"),
    Some(Want {
      label: "foo : (a : int) * (b : string) -> (c : bool) -> unit",
      params: &["a : int", "b : string", "c : bool"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // After tuple + space: 2nd curried arg `c : bool`
  check(
    &format!("{decl}val _ = foo (1, \"hi\") $0"),
    Some(Want {
      label: "foo : (a : int) * (b : string) -> (c : bool) -> unit",
      params: &["(a : int) * (b : string)", "c : bool"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Unclosed paren for 1st curried arg should NOT jump to 2nd curried arg
  check(
    &format!("{decl}val _ = foo (1 $0"),
    Some(Want {
      label: "foo : (a : int) * (b : string) -> (c : bool) -> unit",
      params: &["a : int", "b : string", "c : bool"],
      active: Some(0),
      doc_contains: None,
    }),
  );
}

#[test]
fn record_arg() {
  let decl = "fun copy (arg : { di : int, dst : string, src : bool }) = ()\n";
  // Empty braces -> first field `di`
  check(
    &format!("{decl}val _ = copy {{$0}}"),
    Some(Want {
      label: "copy : { di : int, dst : string, src : bool } -> unit",
      params: &["di : int", "dst : string", "src : bool"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // Explicitly naming `src` -> highlights `src : bool`
  check(
    &format!("{decl}val _ = copy {{ src = $0true, di = 0, dst = \"a\" }}"),
    Some(Want {
      label: "copy : { di : int, dst : string, src : bool } -> unit",
      params: &["di : int", "dst : string", "src : bool"],
      active: Some(2),
      doc_contains: None,
    }),
  );
  // After `di = 0, ` -> highlights first missing field `dst : string`
  check(
    &format!("{decl}val _ = copy {{ di = 0, $0 }}"),
    Some(Want {
      label: "copy : { di : int, dst : string, src : bool } -> unit",
      params: &["di : int", "dst : string", "src : bool"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // After `di = 0, dst = "a", ` -> highlights `src : bool`
  check(
    &format!("{decl}val _ = copy {{ di = 0, dst = \"a\", $0"),
    Some(Want {
      label: "copy : { di : int, dst : string, src : bool } -> unit",
      params: &["di : int", "dst : string", "src : bool"],
      active: Some(2),
      doc_contains: None,
    }),
  );
  // Unclosed `=` -> highlights `dst : string`
  check(
    &format!("{decl}val _ = copy {{ dst = $0"),
    Some(Want {
      label: "copy : { di : int, dst : string, src : bool } -> unit",
      params: &["di : int", "dst : string", "src : bool"],
      active: Some(1),
      doc_contains: None,
    }),
  );
}

#[test]
fn single_and_unit_arg() {
  check(
    r#"
fun inc x = x + 1
val _ = inc ($03)
"#,
    Some(Want {
      label: "inc : (x : int) -> int",
      params: &["x : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  check(
    r#"
fun greet () = ()
val _ = greet ($0)
"#,
    Some(Want {
      label: "greet : unit -> unit",
      params: &["unit"],
      active: Some(0),
      doc_contains: None,
    }),
  );
}

#[test]
fn param_names_multiple_clauses_and_constructors() {
  // Clauses with constructors (`nil`, `C`) should not mistake constructors for parameter names,
  // and later clauses can fill in variable names.
  check(
    r#"
datatype opt = None | Some of int
fun f (None, _) = 0
  | f (Some _, y) = y
val _ = f (None, $01)
"#,
    Some(Want {
      label: "f : opt * (y : int) -> int",
      params: &["opt", "y : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // `val` bound to `fn`
  check(
    r#"
val sub = fn (a, b) => a - b
val _ = sub (5, $03)
"#,
    Some(Want {
      label: "sub : (a : int) * (b : int) -> int",
      params: &["a : int", "b : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Anonymous immediately-invoked `fn`
  check(
    r#"
val _ = (fn (a, b) => a + b) (1, $02)
"#,
    Some(Want {
      label: "(a : int) * (b : int) -> int",
      params: &["a : int", "b : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Single variable naming a whole tuple parameter: splits inside parens
  check(
    r#"
fun sumPair (p : int * int) = #1 p + #2 p
val _ = sumPair (1, $02)
"#,
    Some(Want {
      label: "sumPair : (p : int * int) -> int",
      params: &["int", "int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Infix fun called with `op`
  check(
    r#"
infix ++
fun lhs ++ rhs = lhs + rhs
val _ = op ++ (1, $02)
"#,
    Some(Want {
      label: "++ : (lhs : int) * (rhs : int) -> int",
      params: &["lhs : int", "rhs : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
}

#[test]
fn docs_and_signatures() {
  check(
    r#"
signature RANDOM = sig
  (*!
   * `randint (low, high)` returns a random integer in `[low, high]`.
   *)
  val randint : int * int -> int
end

structure Random : RANDOM = struct
  fun randint (low, high) = low + high
end

val _ = Random.randint (1, $010)
"#,
    Some(Want {
      label: "Random.randint : (low : int) * (high : int) -> int",
      params: &["low : int", "high : int"],
      active: Some(1),
      doc_contains: Some("returns a random integer in `[low, high]`"),
    }),
  );
}

#[test]
fn constructors_and_exceptions() {
  check(
    r#"
(*!
 * A pair wrapper.
 *)
datatype t = Pair of int * string
val _ = Pair (1, $0"hi")
"#,
    Some(Want {
      label: "Pair : int * string -> t",
      params: &["int", "string"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  check(
    r#"
(*!
 * Raised when something fails.
 *)
exception Fail of string * int
val _ = Fail ("oops", $042)
"#,
    Some(Want {
      label: "Fail : string * int -> exn",
      params: &["string", "int"],
      active: Some(1),
      doc_contains: Some("Raised when something fails."),
    }),
  );
}

#[test]
fn nested_calls() {
  let decls =
    "fun outer (a : int, b : int, c : int) = a + b + c\nfun inner (x : int, y : int) = x + y\n";
  // Inside inner
  check(
    &format!("{decls}val _ = outer (1, inner (2, $03), 4)"),
    Some(Want {
      label: "inner : (x : int) * (y : int) -> int",
      params: &["x : int", "y : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // After inner closes, still inside outer's 2nd arg
  check(
    &format!("{decls}val _ = outer (1, inner (2, 3) $0, 4)"),
    Some(Want {
      label: "outer : (a : int) * (b : int) * (c : int) -> int",
      params: &["a : int", "b : int", "c : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Inside outer's 3rd arg
  check(
    &format!("{decls}val _ = outer (1, inner (2, 3), $04)"),
    Some(Want {
      label: "outer : (a : int) * (b : int) * (c : int) -> int",
      params: &["a : int", "b : int", "c : int"],
      active: Some(2),
      doc_contains: None,
    }),
  );
  // Infix expression inside argument stays on outer
  check(
    &format!("{decls}val _ = outer (1 + $02, 3, 4)"),
    Some(Want {
      label: "outer : (a : int) * (b : int) * (c : int) -> int",
      params: &["a : int", "b : int", "c : int"],
      active: Some(0),
      doc_contains: None,
    }),
  );
}

#[test]
fn negative_cases() {
  // Cursor on function name itself
  check("fun f (x, y) = x + y\nval _ = f$0 (1, 2)\n", None);
  // Cursor right after closing paren
  check("fun f (x, y) = x + y\nval _ = f (1, 2)$0\n", None);
  // Cursor after closing paren + space (non-curried)
  check("fun f (x, y) = x + y\nval _ = f (1, 2) $0\n", None);
  // Non-function value
  check("val x = 3\nval _ = x $0\n", None);
  // Newline after function without open delimiter
  check("fun f x = x + 1\nval g = f\n$0\n", None);
  // Non-call tuple
  check("val _ = (1, $02)\n", None);
  // Non-call record
  check("val _ = { a = 1, b = $02 }\n", None);
  // Inside block comment
  check("fun f (x, y) = x + y\n(* f (1, $02) *)\n", None);
  // Inside local declaration of a `let` inside an argument
  check("fun f x = x + 1\nval _ = f (let val y = $01 in y end)\n", None);
  // Infix operator
  check("val _ = 1 + $02\n", None);
}

#[test]
fn std_basis() {
  check_with_std(
    r#"
val _ = List.nth ([1, 2, 3], $0)
"#,
    Some(Want {
      label: "List.nth : ?a list * int -> ?a",
      params: &["?a list", "int"],
      active: Some(1),
      doc_contains: Some("nth (l, i) returns"),
    }),
  );
  check_with_std(
    r#"
val _ = String.substring ("hello", 1, $0)
"#,
    Some(Want {
      label: "String.substring : string * int * int -> string",
      params: &["string", "int", "int"],
      active: Some(2),
      doc_contains: Some("See extract."),
    }),
  );
  check_with_std(
    r#"
val _ = List.foldl (fn (x, acc) => x + acc) $0
"#,
    Some(Want {
      label: "List.foldl : (?a * ?b -> ?b) -> ?b -> ?a list -> ?b",
      params: &["(?a * ?b -> ?b)", "?b", "?a list"],
      active: Some(1),
      doc_contains: Some("foldl"),
    }),
  );
  // Polymorphic return type instantiated to a function (`Fn.id (fn x => x + 1) |`)
  check_with_std(
    r#"
val _ = Fn.id (fn x => x + 1) $0
"#,
    Some(Want {
      label: "Fn.id : (int -> int) -> int -> int",
      params: &["(int -> int)", "int"],
      active: Some(1),
      doc_contains: Some("`id x` returns `x`."),
    }),
  );
}

#[test]
fn cross_file() {
  check_impl(
    &[
      ("s.mlb", "a.sml\nb.sml\n"),
      (
        "a.sml",
        r#"
(*!
 * Adds two numbers.
 *)
fun add (first, second) = first + second
"#,
      ),
      ("b.sml", "val _ = add (1, $02)\n"),
    ],
    analysis::StdBasis::minimal(),
    Some(Want {
      label: "add : (first : int) * (second : int) -> int",
      params: &["first : int", "second : int"],
      active: Some(1),
      doc_contains: Some("Adds two numbers."),
    }),
  );
}

#[test]
fn incremental_update_one() {
  let decl = "fun randint (low, high) = low + high\n";
  let (mut inp, store) = input::get(raw::one_file_fs(decl));
  let mut an = analysis::Analysis::new(
    analysis::StdBasis::minimal(),
    analysis::diagnostic::Options::default(),
  );
  _ = an.get_many(&inp);
  let path =
    inp.sources.keys().copied().find(|&p| store.get_path(p).as_path().ends_with("f.sml")).unwrap();
  // Simulate typing `val _ = randint (1, ` via `update_one` (as didChange does).
  let steps: &[(&str, Option<usize>)] = &[
    ("val _ = randint ", Some(0)),
    ("val _ = randint (", Some(0)),
    ("val _ = randint (1", Some(0)),
    ("val _ = randint (1,", Some(1)),
    ("val _ = randint (1, ", Some(1)),
    ("val _ = randint (1, 10", Some(1)),
    ("val _ = randint (1, 10)", None),
  ];
  for &(line, want_active) in steps {
    let contents = format!("{decl}{line}");
    let col = u32::try_from(line.encode_utf16().count()).unwrap();
    inp.sources.insert(path, contents);
    an.update_one(&inp, path);
    let pos = text_pos::PositionUtf16 { line: 1, col };
    let got = an.signature_help(path.wrap(pos));
    assert_eq!(got.map(|h| h.active_parameter), want_active.map(Some), "for `{line}`");
  }
}

#[test]
fn more_edge_cases() {
  // Nested tuple parameter type gets parenthesized
  check(
    r#"
fun f (p : int * string, b : bool) = ()
val _ = f ((1, "hi"), $0true)
"#,
    Some(Want {
      label: "f : (p : int * string) * (b : bool) -> unit",
      params: &["p : int * string", "b : bool"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Unnamed nested tuple parameter type gets parenthesized
  check(
    r#"
fun f ((a, b) : int * string, c : bool) = (a, b, c)
val _ = f ((1, $0"hi"), true)
"#,
    Some(Want {
      label: "f : (int * string) * (c : bool) -> int * string * bool",
      params: &["(int * string)", "c : bool"],
      active: Some(0),
      doc_contains: None,
    }),
  );
  // Function-typed tuple element gets parenthesized when unnamed
  check(
    r#"
val f : (int -> int) * string -> bool = fn _ => true
val _ = f (fn x => x, $0"hi")
"#,
    Some(Want {
      label: "f : (int -> int) * string -> bool",
      params: &["(int -> int)", "string"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Explicit type variable `'a`
  check(
    r#"
fun swap (a : 'a, b : 'b) = (b, a)
val _ = swap (1, $0"hi")
"#,
    Some(Want {
      label: "swap : (a : ?a) * (b : ?b) -> ?b * ?a",
      params: &["a : ?a", "b : ?b"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Higher-order function parameter call
  check(
    r#"
fun apply (f : int * string -> bool) = f (1, $0"hi")
"#,
    Some(Want {
      label: "f : int * string -> bool",
      params: &["int", "string"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Recursive self-call
  check(
    r#"
fun gcd (a : int, b : int) = if b = 0 then a else gcd (b, $0a mod b)
"#,
    Some(Want {
      label: "gcd : (a : int) * (b : int) -> int",
      params: &["a : int", "b : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Incomplete call inside `let`
  check(
    r#"
fun add (x, y) = x + y
fun main () =
  let
    val a = add (1, $0
  in
    a
  end
"#,
    Some(Want {
      label: "add : (x : int) * (y : int) -> int",
      params: &["x : int", "y : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
  // Extra parens around tuple argument
  check(
    r#"
fun add (x, y) = x + y
val _ = add ((1, $02))
"#,
    Some(Want {
      label: "add : (x : int) * (y : int) -> int",
      params: &["x : int", "y : int"],
      active: Some(1),
      doc_contains: None,
    }),
  );
}
