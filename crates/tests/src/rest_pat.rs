//! `{a, ...}` patterns, as used in `#a`.

use crate::check::{check, fail};

#[test]
fn multi_rest() {
  check(
    r"
val _ = fn {a, ..., ...} => 3
(**        ^^^^^^^^^^^^^ multiple `...` *)
",
  );
}

#[test]
fn rest_not_last() {
  check(
    r"
val _ = fn {..., a} => 3
(**        ^^^^^^^^ `...` must come last *)
",
  );
}

#[test]
fn selector_smoke() {
  check(
    r#"
val _ : int = #1 (3, "hi")
"#,
  );
}

#[test]
fn as_rest() {
  check(
    r"
fun combine {a, b} = a + b
val f = fn x as {b, ...} => combine x + 4 + b
",
  );
}

#[test]
fn unresolved_smoke() {
  check(
    r"
val f = #foo
(**     ^^^^ cannot resolve `...` in record type: `{ foo : _, ... }` *)
",
  );
}

#[test]
fn unresolved_complex() {
  check(
    r"
fun f x = #foo x + #bar x + 1.1
(**                ^^^^ cannot resolve `...` in record type: `{ bar : real, foo : real, ... }` *)
",
  );
}

#[test]
fn resolved_complex_1() {
  check(
    r"
type t = { foo: real, bar: real }
fun f (x: t) = #foo x + #bar x + 1.1
",
  );
}

#[test]
fn resolved_complex_2() {
  check(
    r"
type t = { foo: real, bar: real }
fun f x = #foo x + #bar x + 1.1 + (x:t; 0.0)
",
  );
}

#[test]
fn update_complex() {
  check(
    r"
fun f x =
  let
    val _ = #foo x + 1
  in
    if #foo x then 1 else 2
(**    ^^^^^^ expected `bool`, found `int` *)
  end
",
  );
}

#[test]
fn infer_across_decs() {
  fail(
    r"
type bar = {x: int, y: string}
fun f b = #x bar
fun g (b : bar) = f b
",
  );
}

#[test]
fn let_val_selector_mutual_rec() {
  check(
    r"
fun foo x =
  let val a = #a x
  in a
  end
and bar () = foo {a = true}

val _ = foo
(**     ^^^ hover: { a : bool } -> bool *)
val _ = bar
(**     ^^^ hover: unit -> bool *)
",
  );
}

#[test]
fn let_val_selector_resolved_later() {
  check(
    r"
fun foo x =
  let val a = #a x
  in (a, x : {a : bool})
  end

val _ = foo
(**     ^^^ hover: { a : bool } -> bool * { a : bool } *)
",
  );
}

#[test]
fn let_val_selector_nested() {
  check(
    r"
fun foo x =
  let val a = #a (#b x)
  in a
  end
and bar () = foo {b = {a = true}}

val _ = foo
(**     ^^^ hover: { b : { a : bool } } -> bool *)
",
  );
}

#[test]
fn let_val_selector_nested_pat() {
  check(
    r"
fun foo x =
  let val a = (fn {b = {a, ...}, ...} => a) x
  in a
  end
and bar () = foo {b = {a = true}}

val _ = foo
(**     ^^^ hover: { b : { a : bool } } -> bool *)
",
  );
}

#[test]
fn let_val_selector_multi_fields() {
  check(
    r"
fun foo x =
  let
    val a = #a x
    val b = #b x
  in
    (a, b)
  end
and bar () = foo {a = true, b = 1}

val _ = foo
(**     ^^^ hover: { a : bool, b : int } -> bool * int *)
",
  );
}

#[test]
fn let_val_selector_poly() {
  check(
    r"
fun foo x =
  let
    val a1 = #a x
    val a2 = #a x
  in
    (a1, a2)
  end
and bar y = foo {a = y}

val _ = foo
(**     ^^^ hover: { a : ?a } -> ?a * ?a *)
val _ = bar
(**     ^^^ hover: ?a -> ?a * ?a *)
",
  );
}

#[test]
fn let_val_selector_reverse_unify_order() {
  check(
    r"
fun foo x =
  let
    val a = (fn r as {a, ...} => (if true then x else r; a)) x
  in
    a
  end
and bar () = foo {a = true}

val _ = foo
(**     ^^^ hover: { a : bool } -> bool *)
",
  );
}

#[test]
fn let_val_selector_still_expansive_poly() {
  check(
    r"
fun foo () =
  let val a = #a {a = (fn y => y) []}
(**           ^^^^^^^^^^^^^^^^^^^^^^^ cannot bind expansive polymorphic expression *)
  in a
  end
",
  );
}

#[test]
fn let_val_selector_unresolved_no_expansive_err() {
  check(
    r"
fun foo x =
  let val a = #a x
(**           ^^ cannot resolve `...` in record type: `{ a : _, ... }` *)
  in a
  end
",
  );
}
