//! Test for getting type information on hover.

use crate::check::check;

#[test]
fn smoke() {
  check(
    r"
val _ = 123
(**     ^ hover: int *)
",
  );
}

#[test]
fn tuple() {
  check(
    r#"
datatype 'a uh = Uh of 'a
val _ = (   3, "hi", Uh false)
(**       ^ hover: int * string * bool uh *)
"#,
  );
}

#[test]
fn fully_qualified() {
  check(
    r"
structure Foo = struct datatype bar = baz end
val _ = Foo.baz
(**     ^ hover: Foo.bar *)
",
  );
}

#[test]
fn fun() {
  check(
    r"
fun foo x y = x + (if y then 3 else 4)
(** ^^^ hover: int -> bool -> int *)
",
  );
}

#[test]
fn ty_var_regular() {
  check(
    r"
fun id x = x
(**        ^ hover: ?a *)
",
  );
}

#[test]
fn ty_var_equality() {
  check(
    r"
fun eq x y = x = y
(**          ^ hover: ??a *)
",
  );
}

#[test]
fn ty_var_overload() {
  check(
    r"
fun add x y = x + y
(**           ^ hover: int *)
",
  );
}

/// not the greatest
#[test]
fn unsolved_record() {
  check(
    r"
(**               vvvv cannot resolve `...` in record type: `{ foo : bool, ... }` *)
fun getFoo x = if #foo x then 3 else 4
(**                    ^ hover: { foo : bool, ... } *)
",
  );
}

#[test]
fn swap() {
  check(
    r"
(**          v hover: ?b *)
fun swap (a, b) = (b, a)
(**       ^ hover: ?a *)
",
  );
}

#[test]
fn transparent_alias() {
  check(
    r"
signature SIG = sig
  type t
  val x : t
end

structure Str : SIG = struct
  type t = unit
  val x = ()
end

val _ = Str.x
(**         ^ hover: unit *)
",
  );
}

#[test]
fn transparent_datatype() {
  check(
    r"
signature SIG = sig
  type t
  val x : t
end

structure Str : SIG = struct
  datatype t = D
  val x = D
end

val _ = Str.x
(**         ^ hover: Str.t *)
",
  );
}

#[test]
fn opaque_alias() {
  check(
    r"
signature SIG = sig
  type t
  val x : t
end

structure Str :> SIG = struct
  type t = unit
  val x = ()
end

val _ = Str.x
(**         ^ hover: Str.t *)
",
  );
}

#[test]
fn opaque_datatype() {
  check(
    r"
signature SIG = sig
  type t
  val x : t
end

structure Str :> SIG = struct
  datatype t = D
  val x = D
end

val _ = Str.x
(**         ^ hover: Str.t *)
",
  );
}

#[test]
fn fixed_not_generalized() {
  check(
    r"
fun foo (x : 'a) =
  let
    fun bar y = (x, y)
  in
    bar
(** ^^^ hover: ?b -> 'a * ?b *)
  end
",
  );
}

#[test]
fn nested_generalize() {
  check(
    r"
(** vvv hover: ?a -> ?b -> ?a * ?b *)
fun foo x =
(**     ^ hover: ?a *)
  let
(**     vvv hover: ?b -> ?a * ?b *)
    fun bar y =
(**         ^ hover: ?b *)
(**    v hover: ?a *)
      (x, y)
(**       ^ hover: ?b *)
  in
    bar
(** ^^^ hover: ?b -> ?a * ?b *)
  end
",
  );
}

#[test]
fn nested_generalize_called_concrete() {
  check(
    r#"
fun foo x =
(**     ^ hover: ?a *)
  let
(**     vvv hover: ?b -> ?a * ?b *)
    fun bar y = (x, y)
(**         ^ hover: ?b *)
  in
(**  v hover: ?b -> ?a * ?b *)
    (bar 1, bar "hi")
(**   ^ hover: int -> ?a * int *)
  end
"#,
  );
}

#[test]
fn nested_generalize_deep() {
  check(
    r"
fun f x =
(**   ^ hover: ?a *)
  let
(**     v hover: ?b -> ?c -> ?a * ?b * ?c *)
    fun g y =
(**       ^ hover: ?b *)
      let
(**         v hover: ?c -> ?a * ?b * ?c *)
        fun h z = (x, y, z)
(**           ^ hover: ?c *)
      in
        h
(**     ^ hover: ?c -> ?a * ?b * ?c *)
      end
  in
    g
(** ^ hover: ?b -> ?c -> ?a * ?b * ?c *)
  end
",
  );
}

#[test]
fn nested_generalize_multi_outer_partial() {
  check(
    r"
(**     v hover: ?a *)
fun foo x1 x2 =
(**        ^^ hover: ?b *)
  let
(**     vvv hover: ?c -> ?b * ?c *)
    fun bar y = (x2, y)
(**         ^ hover: ?c *)
  in
    (x1, bar)
(**      ^^^ hover: ?c -> ?b * ?c *)
  end
",
  );
}

#[test]
fn nested_generalize_outer_unused_in_inner_ty() {
  check(
    r"
fun foo x =
(**     ^ hover: ?a *)
  let
(**     vvv hover: ?b -> ?b *)
    fun bar y =
(**         ^ hover: ?b *)
      let
        val z = (x, y)
(**         ^ hover: ?a * ?b *)
      in
        (z; y)
      end
  in
    bar
(** ^^^ hover: ?b -> ?b *)
  end
",
  );
}

#[test]
fn nested_generalize_outer_solved_concrete() {
  check(
    r"
fun foo x =
  let
(**     vvv hover: ?a -> int * ?a *)
    fun bar y = (x, y)
(**         ^ hover: ?a *)
    val _ = x + 1
  in
    bar
(** ^^^ hover: ?a -> int * ?a *)
  end
",
  );
}

#[test]
fn nested_generalize_outer_solved_pair() {
  check(
    r"
fun foo x =
(**     ^ hover: ?a * ?b *)
  let
(**     vvv hover: ?c -> (?a * ?b) * ?c *)
    fun bar y = (x, y)
(**         ^ hover: ?c *)
    val _ = (fn (a, b) => (a, b)) x
  in
    bar
(** ^^^ hover: ?c -> (?a * ?b) * ?c *)
  end
",
  );
}

#[test]
fn nested_generalize_equality() {
  check(
    r"
fun foo x =
(**     ^ hover: ??a *)
  let
    val _ = x = x
(**     vvv hover: ?b -> ??a * ?b *)
    fun bar y = (x, y)
(**         ^ hover: ?b *)
  in
    bar
(** ^^^ hover: ?b -> ??a * ?b *)
  end
",
  );
}

#[test]
fn nested_generalize_rec_result() {
  check(
    r"
fun f x =
(**   ^ hover: ?a *)
  let
    val r = f x
(**     ^ hover: ?b *)
(**     v hover: ?c -> ?b * ?c *)
    fun g y = (r, y)
(**       ^ hover: ?c *)
    val _ = g 1
(**         ^ hover: ?c -> ?b * ?c *)
  in
    r
  end
",
  );
}

#[test]
fn nested_generalize_explicit_inner_ty_var() {
  check(
    r#"
fun foo x =
(**     ^ hover: ?a *)
  let
    fun 'a bar (y : 'a) = (x, y)
  in
(**  v hover: ?b -> ?a * ?b *)
    (bar 1, bar "hi")
(**   ^ hover: int -> ?a * int *)
  end
"#,
  );
}

#[test]
fn mutual() {
  check(
    r"
fun f x = g x
(** ^ hover: ?a -> ?b *)
and g x = f x
(** ^ hover: ?a -> ?b *)
",
  );
}
