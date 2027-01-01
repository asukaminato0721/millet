//! Disallowing parts of the language.

use crate::check::{check_bad_input, check_multi, raw};

fn multi_std_basis<const N: usize>(outcome: raw::Outcome, singleton: [(&str, &str); N]) {
  let opts = raw::Opts {
    std_basis: raw::StdBasis::Full,
    outcome,
    limit: raw::Limit::First,
    min_severity: diagnostic::Severity::Warning,
    expected_input: raw::ExpectedInput::Good,
  };
  raw::get(singleton, opts);
}

#[test]
fn exp() {
  let config = r"
version = 1
language.exp.while = false
";
  let sml = r#"
val _ = 4
val _ = while true do ()
(**     ^^^^^^^^^^^^^^^^ disallowed expression: `while` *)
val _ = "hi"
"#;
  check_multi(raw::singleton(config, sml));
}

#[test]
fn dec() {
  let config = r"
version = 1
language.dec.signature = false
";
  let sml = r"
structure Str = struct end
signature SIG = sig end
(** + disallowed declaration: `signature` *)
functor F() = struct end
";
  check_multi(raw::singleton(config, sml));
}

#[test]
fn val_smoke() {
  let config = r#"
version = 1
[language.val]
"List.tabulate" = false
"#;
  let sml = r"
val tab = List.tabulate
(**       ^^^^^^^^^^^^^ disallowed value: `tabulate` *)
";
  multi_std_basis(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn val_open() {
  let config = r#"
version = 1
[language.val]
"List.tabulate" = false
"#;
  let sml = r"
local
  open List
in
  val tab = tabulate
(**         ^^^^^^^^ disallowed value: `tabulate` *)
end
";
  multi_std_basis(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn empty_path_component() {
  let config = r#"
version = 1
[language.val]
"Foo..bar" = false
"#;
  check_bad_input(
    config::file::PATH,
    "empty string in dot-separated path: `Foo..bar`",
    raw::empty(config),
  );
}

#[test]
fn empty_path() {
  let config = r#"
version = 1
[language.val]
"" = true
"#;
  check_bad_input(config::file::PATH, "empty string in dot-separated path: ``", raw::empty(config));
}

#[test]
fn no_such_path() {
  let config = r#"
version = 1
[language.val]
"Foo.bar" = false
"#;
  let opts = raw::Opts {
    std_basis: raw::StdBasis::Minimal,
    outcome: raw::Outcome::Fail,
    limit: raw::Limit::First,
    min_severity: diagnostic::Severity::Warning,
    expected_input: raw::ExpectedInput::Bad { path: config::file::PATH, msg: "no such path" },
  };
  raw::get(raw::empty(config), opts);
}

#[test]
fn disallow_fqn_disallows_alias() {
  let config = r#"
version = 1
[language.val]
"List.hd" = false
"#;
  let sml = r"
val h = hd
(**     ^^ disallowed value: `hd` *)
";
  multi_std_basis(raw::Outcome::Fail, raw::singleton(config, sml));
}

#[test]
fn disallow_alias_disallows_fqn() {
  let config = r#"
version = 1
[language.val]
"hd" = false
"#;
  let sml = r"
val h = List.hd
(**     ^^^^^^^ disallowed value: `hd` *)
";
  multi_std_basis(raw::Outcome::Fail, raw::singleton(config, sml));
}

const LIST_SHADOW: &str = r"
structure List = struct
  val hd = 3
end
val n = List.hd + 4
";

#[test]
fn shadow_fqn() {
  let config = r#"
version = 1
[language.val]
"List.hd" = false
"#;
  multi_std_basis(raw::Outcome::Pass, raw::singleton(config, LIST_SHADOW));
}

#[test]
fn shadow_alias() {
  let config = r#"
version = 1
[language.val]
"hd" = false
"#;
  let sml = r"
val hd = 3
val n = hd + 4
";
  multi_std_basis(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn shadow_multi_file() {
  let config = r#"
version = 1
[language.val]
"List.hd" = false
"#;
  let a = r"
structure List = struct
  val hd = 3
end
";
  let b = r"
val n = List.hd + 4
";
  multi_std_basis(
    raw::Outcome::Pass,
    [(config::file::PATH, config), ("s.mlb", "a.sml b.sml"), ("a.sml", a), ("b.sml", b)],
  );
}

fn no_list(sml: &str) {
  let config = r#"
version = 1
[language.structure]
"List" = false
"#;
  multi_std_basis(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn str_smoke() {
  let sml = r"
structure L = List
(**           ^^^^ disallowed structure: `List` *)
";
  no_list(sml);
}

#[test]
fn str_val() {
  let sml = r"
val tab = List.tabulate
(**       ^^^^^^^^^^^^^ disallowed structure: `List` *)
";
  no_list(sml);
}

#[test]
fn str_open() {
  let sml = r"
structure S = struct
  open List
(**  + disallowed structure: `List` *)
end
";
  no_list(sml);
}

#[test]
fn str_type() {
  let sml = r"
type 'a seq = 'a List.list
(**           ^^^^^^^^^^^^ disallowed structure: `List` *)
";
  no_list(sml);
}

#[test]
fn str_exn() {
  let sml = r"
exception Sub = List.Subscript
(** + disallowed structure: `List` *)
";
  no_list(sml);
}

#[test]
fn str_shadow() {
  no_list(LIST_SHADOW);
}

fn multi_std_basis_all<const N: usize>(outcome: raw::Outcome, singleton: [(&str, &str); N]) {
  let opts = raw::Opts {
    std_basis: raw::StdBasis::Full,
    outcome,
    limit: raw::Limit::None,
    min_severity: diagnostic::Severity::Warning,
    expected_input: raw::ExpectedInput::Good,
  };
  raw::get(singleton, opts);
}

fn no_bool(sml: &str) {
  let config = r#"
version = 1
[language.type]
"bool" = false
"#;
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_smoke() {
  no_bool(
    r"
type b = bool
(**      ^^^^ directly disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_if() {
  no_bool(
    r"
(**          v transitively disallowed type: `bool` *)
fun f x = if x then 1 else 2
(**       ^^^^^^^^^^^^^^^^^^ transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_while() {
  no_bool(
    r"
(**             v transitively disallowed type: `bool` *)
fun f x = while x do ()
(**       ^^^^^^^^^^^^^ transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_andalso() {
  no_bool(
    r"
fun f (x, y) = x andalso y
(** + transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_cmp() {
  no_bool(
    r"
val a = 1 < 2
(**     ^^^^^ transitively disallowed type: `bool` *)
val b = 1 = 2
(**     ^^^^^ transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_ctor() {
  no_bool(
    r"
val a = true
(**     ^^^^ transitively disallowed type: `bool` *)
val b = false
(**     ^^^^^ transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_struct() {
  no_bool(
    r"
val a = Bool.not
(**     ^^^^^^^^ transitively disallowed type: `bool` *)
val b = List.null
(**     ^^^^^^^^^ transitively disallowed type: `bool` *)
val c = List.filter
(**     ^^^^^^^^^^^ transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_alias_fqn() {
  no_bool(
    r"
type b = Bool.bool
(**      ^^^^^^^^^ transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_fqn_disallows_unqualified() {
  let config = r#"
version = 1
[language.type]
"Bool.bool" = false
"#;
  let sml = r"
type b = bool
(**      ^^^^ transitively disallowed type: `bool` *)
val a = true
(**     ^^^^ transitively disallowed type: `bool` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_bool_datatype_copy() {
  no_bool(
    r"
datatype b = datatype bool
(** + directly disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_poly_id() {
  no_bool(
    r"
fun id x = x
val _ = id true
(**        ^^^^ transitively disallowed type: `bool` *)
",
  );
}

#[test]
fn ty_bool_shadow() {
  no_bool(
    r"
datatype bool = Yes | No
val x : bool = Yes
structure Bool = struct
  type bool = int
end
val y : Bool.bool = 3
",
  );
}

#[test]
fn ty_ref() {
  let config = r#"
version = 1
[language.type]
"ref" = false
"#;
  let sml = r"
type 'a r = 'a ref
(**         ^^^^^^ directly disallowed type: `ref` *)
val x = ref 3
(**     ^^^ transitively disallowed type: `ref` *)
(**     v transitively disallowed type: `ref` *)
val _ = x := 4
(**     ^^^^^^ transitively disallowed type: `ref` *)
(**      v transitively disallowed type: `ref` *)
val y = !x
(**     ^ transitively disallowed type: `ref` *)
val f = fn ref z => z
(**        ^^^^^ transitively disallowed type: `ref` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_list() {
  let config = r#"
version = 1
[language.type]
"list" = false
"#;
  let sml = r"
val a = [1, 2, 3]
(**     ^^^^^^^^^ transitively disallowed type: `list` *)
val b = List.hd
(**     ^^^^^^^ transitively disallowed type: `list` *)
type 'a l = 'a List.list
(**         ^^^^^^^^^^^^ transitively disallowed type: `list` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_int_overload() {
  let config = r#"
version = 1
[language.type]
"int" = false
"#;
  let sml = r#"
val a = 1
(**     ^ transitively disallowed type: `int` *)
fun add (x, y) = x + y
(** + transitively disallowed type: `int` *)
val b : Int32.int = 1
fun addReal (x : real, y : real) = x + y
val c = "a" < "b"
val f = fn x => (x + x; x + 1.0)
"#;
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_int32() {
  let config = r#"
version = 1
[language.type]
"Int32.int" = false
"#;
  let sml = r"
val a = 1
val b = Int32.fromInt 1
(**     ^^^^^^^^^^^^^ transitively disallowed type: `int` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_real() {
  let config = r#"
version = 1
[language.type]
"real" = false
"#;
  let sml = r"
val a = 1
val b = 1.5
(**     ^^^ transitively disallowed type: `real` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_unit() {
  let config = r#"
version = 1
[language.type]
"unit" = false
"#;
  let sml = r"
val a = ()
(**     ^^ transitively disallowed type: `unit` *)
val f = fn () => 1
(**        ^^ transitively disallowed type: `unit` *)
val g = General.ignore
(**     ^^^^^^^^^^^^^^ transitively disallowed type: `unit` *)
val p = (1, 2)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_exn() {
  let config = r#"
version = 1
[language.type]
"exn" = false
"#;
  let sml = r"
exception Foo
(** + transitively disallowed type: `exn` *)
(**             v transitively disallowed type: `exn` *)
fun f e = raise e
(**       ^^^^^^^ transitively disallowed type: `exn` *)
fun g h = h () handle _ => 1
(**       ^^^^^^^^^^^^^^^^^^ transitively disallowed type: `exn` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_vector() {
  let config = r#"
version = 1
language.successor-ml.vector = true
[language.type]
"vector" = false
"#;
  let sml = r"
val v = #[1, 2]
(**     ^^^^^^^ transitively disallowed type: `vector` *)
val f = fn #[x] => x | _ => 0
(**        ^^^^ transitively disallowed type: `vector` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_alias_only() {
  let config = r#"
version = 1
[language.type]
"StringCvt.reader" = false
"#;
  let sml = r"
type 'a r = ('a, int) StringCvt.reader
(**         ^^^^^^^^^^^^^^^^^^^^^^^^^^ directly disallowed type: `reader` *)
val x = SOME 1
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_option_shadow() {
  let config = r#"
version = 1
[language.type]
"option" = false
"#;
  let sml = r"
datatype my_opt = NONE | SOME of int
val x = SOME 3
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_empty_path() {
  let config = r#"
version = 1
[language.type]
"" = false
"#;
  check_bad_input(config::file::PATH, "empty string in dot-separated path: ``", raw::empty(config));
}

#[test]
fn ty_open_and_struct_alias() {
  let config = r#"
version = 1
[language.type]
"Bool.bool" = false
"#;
  let sml = r"
local
  open Bool
in
  type b1 = bool
(**         ^^^^ directly disallowed type: `bool` *)
end
structure B = Bool
type b2 = B.bool
(**       ^^^^^^ directly disallowed type: `bool` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_exn_copy_payload() {
  let config = r#"
version = 1
[language.type]
"string" = false
"#;
  let sml = r"
exception MyFail = Fail
(** + transitively disallowed type: `string` *)
";
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_pat_scon() {
  let config = r#"
version = 1
[language.type]
"int" = false
"#;
  let sml = r#"
val f = fn 1 => "a" | _ => "b"
(**        ^ transitively disallowed type: `int` *)
val g = fn (1 : Int32.int) => "a" | _ => "b"
"#;
  multi_std_basis_all(raw::Outcome::Pass, raw::singleton(config, sml));
}

#[test]
fn ty_shadow_multi_file() {
  let config = r#"
version = 1
[language.type]
"bool" = false
"#;
  let a = r"
datatype bool = Yes | No
";
  let b = r"
val x : bool = Yes
";
  multi_std_basis_all(
    raw::Outcome::Pass,
    [(config::file::PATH, config), ("s.mlb", "a.sml b.sml"), ("a.sml", a), ("b.sml", b)],
  );
}
