//! `{a, ...}` patterns, as used in `#a`.

use crate::check::{check, check_with_warnings};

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
  check(
    r"
type bar = {x: int, y: string}
fun f b = #x b
fun g (b : bar) = f b
(**               ^ hover: { x : ?a, y : ?b } -> ?a *)
",
  );
}

#[test]
fn infer_across_decs_conflict() {
  check(
    r#"
fun f r = #x r
val _ : int = f {x = 1, y = "hi"}
val _ = f {x = 1, z = true}
(**       ^^^^^^^^^^^^^^^^^ missing 1 field: `y`, and has 1 extra field: `z` *)
"#,
  );
}

#[test]
fn infer_across_decs_poly_record() {
  check(
    r"
type 'a foo = {x: 'a, y: string}
fun f r = #x r
fun g (r : int foo) = f r
val _ = g
(**     ^ hover: { x : int, y : string } -> int *)
fun h (r : bool foo) = f r
val _ = h
(**     ^ hover: { x : bool, y : string } -> bool *)
",
  );
}

#[test]
fn infer_across_decs_poly_extra_fields() {
  check(
    r#"
fun f r = (#x r, r)
val (a, r1) = f {x = 1, y = "hi"}
val _ : int = a
val _ : {x: int, y: string} = r1
val (b, r2) = f {x = true, y = 2}
val _ : bool = b
val _ : {x: bool, y: int} = r2
"#,
  );
}

#[test]
fn infer_across_decs_chain_and_merge() {
  check(
    r#"
fun f r = #x r
fun g r = #y r
fun h r = (f r, g r)
val _ : int * string = h {x = 1, y = "hi", z = true}
val _ : bool = f {x = true, y = 2, z = ()}
val _ = f {x = 1, y = 2}
(**       ^^^^^^^^^^^^^^ missing 1 field: `z` *)
"#,
  );
}

#[test]
fn infer_across_decs_merge_missing_row() {
  check(
    r"
fun f r = #x r
fun g r = (f r; #y r)
val _ = f {x = 1, z = 2}
(**       ^^^^^^^^^^^^^^ unresolved record type is missing field: `y` *)
",
  );
}

#[test]
fn infer_across_decs_let() {
  check(
    r#"
val a : int =
  let
    fun f r = #x r
  in
    f {x = 1, y = "hi"}
  end
"#,
  );
}

#[test]
fn infer_across_decs_local() {
  check(
    r"
local
  fun f r = #x r
in
  fun g (r : {x: int, y: string}) = f r
end
",
  );
}

#[test]
fn infer_across_decs_structure_and_sig() {
  check(
    r#"
structure S : sig
  val f : {x: 'a, y: string} -> 'a
end = struct
  fun f r = #x r
  val _ = f {x = 1, y = "hi"}
end
val _ : bool = S.f {x = true, y = "ok"}
"#,
  );
}

#[test]
fn infer_across_decs_functor_ok() {
  check(
    r#"
functor F (X : sig type t end) = struct
  type r = {x: X.t, y: int}
  fun f a = (#x a : X.t)
  fun g (a : r) = f a
end
structure A = F (struct type t = string end)
val _ : string = A.f {x = "hi", y = 3}
"#,
  );
}

#[test]
fn infer_across_decs_functor_unresolved() {
  check(
    r#"
functor F () = struct
  fun f r = #x r
(**         ^^ cannot resolve `...` in record type: `{ x : _, ... }` *)
end
structure A = F ()
val _ = A.f {x = 1, y = "hi"}
"#,
  );
}

#[test]
fn infer_across_decs_nested() {
  check(
    r#"
fun f r = #y (#x r)
fun g (r : {x: {y: int, z: bool}, w: string}) = f r
fun h (r : {x: {y: string, z: unit}, w: int}) = f r
val _ : int = g {x = {y = 1, z = true}, w = "a"}
val _ : string = h {x = {y = "b", z = ()}, w = 2}
"#,
  );
}

#[test]
fn infer_across_decs_overload() {
  check(
    r#"
type r = {x: real, y: real, z: string}
fun addXY r = #x r + #y r
fun useIt (r : r) = addXY r
val _ : real = useIt {x = 1.0, y = 2.0, z = "hi"}
"#,
  );
}

#[test]
fn infer_across_decs_overload_default() {
  check(
    r#"
fun addXY r = #x r + #y r
fun useIt a b = addXY {x = a, y = b, z = "hi"}
val _ : int = useIt 1 2
"#,
  );
}

#[test]
fn infer_across_decs_equality_ok() {
  check(
    r#"
fun f r = (#x r; r = r)
val _ : bool = f {x = 1, y = "hi"}
"#,
  );
}

#[test]
fn infer_across_decs_equality_err() {
  check(
    r"
fun f r = (#x r; r = r)
val _ = f {x = 1, y = fn a => a}
(**       ^^^^^^^^^^^^^^^^^^^^^^ not an equality type *)
",
  );
}

#[test]
fn infer_across_decs_equality_local_only() {
  check(
    r#"
fun f r = #x r
fun g r = (f r; r = r)
val _ : bool = g {x = 1, y = "hi"}
val _ : int = f {x = 1, y = fn a => a}
"#,
  );
}

#[test]
fn infer_across_decs_expansive() {
  check(
    r#"
val r = ref (fn a => #x a)
val _ : int =
  case r of
    ref f => f {x = 1, y = "hi"}
"#,
  );
}

#[test]
fn infer_across_decs_mutual_rec() {
  check(
    r#"
fun f r = if #flag r then g r else #x r
and g r = f r
val _ : int = f {flag = true, x = 1, y = "hi"}
val _ : bool = g {flag = false, x = true, y = 2}
"#,
  );
}

#[test]
fn infer_across_decs_tuple_selector() {
  check(
    r#"
fun fst t = #1 t
val _ : int = fst (1, "hi")
(**           ^^^ hover: ?a * ?b -> ?a *)
val _ : bool = fst (true, 2)
"#,
  );
}

#[test]
fn infer_across_decs_outer_param_rank() {
  check(
    r"
fun outer r =
  let
    fun inner () = #x r
  in
    (inner (), r : {x: int, y: string})
  end
",
  );
}

#[test]
fn infer_across_decs_concurrent_close() {
  check(
    r#"
fun f r = #x r
fun g () =
  let
    val h = fn r => (f r, f {x = 1, y = "hi"})
  in
    h
  end
val _ : bool * int = g () {x = true, y = 2}
"#,
  );
}

#[test]
fn infer_across_decs_circularity() {
  check(
    r"
fun f r =
  if true then r else #x r
(**                   ^^^^ circular type *)
",
  );
}

#[test]
fn infer_across_decs_unused_unresolved() {
  check(
    r"
val _ = (fn r => #x r; ())
(**              ^^ cannot resolve `...` in record type: `{ x : _, ... }` *)
",
  );
}

#[test]
fn infer_across_decs_shadow_in_case() {
  check_with_warnings(
    r"
fun f r = #x r
fun g (r : {x: int, y: string}) =
  case (true, f) of
    (true, f) => f r
  | (false, _) => 0
",
  );
}

#[test]
fn infer_across_decs_ty_escape() {
  check(
    r"
val f =
  let
(** + type escapes its scope: `t` *)
    datatype t = T
    fun h r = (#x r = T; #y r)
  in
    h
  end
",
  );
}
