//! Tests targeted at the "generalize" step of the algorithm we use to implement HM.

use crate::check::check;

#[test]
fn no_over_generalize_infer_val() {
  check(
    r"
fun id x =
  let val ret = x
  in ret end

val y = id ()
val _ = y
(**     ^ hover: unit *)
val z = id 3
val _ = z
(**     ^ hover: int *)
",
  );
}

#[test]
fn no_over_generalize_infer_fun() {
  check(
    r"
fun id x =
  let fun get () = x
  in get () end

val y = id ()
val _ = y
(**     ^ hover: unit *)
val z = id 3
val _ = z
(**     ^ hover: int *)
",
  );
}

#[test]
fn no_over_generalize_fixed() {
  check(
    r"
fun 'a id (x : 'a) =
  let fun get () = x
  in get () end

val y = id ()
val _ = y
(**     ^ hover: unit *)
val z = id 3
val _ = z
(**     ^ hover: int *)
",
  );
}

#[test]
fn through_list() {
  check(
    r"
exception E

fun go x =
  let val y = (fn [a] => a | _ => raise E) [x]
  in y end
",
  );
}

#[test]
fn recurse() {
  check(
    r"
fun go n =
  if n <= 0 then ()
  else let val ret = go (n - 1) in ret end
",
  );
}

#[test]
fn no_over_generalize_rest_pat() {
  check(
    r"
fun foo x =
  let val {a, ...} = x
  in (a + 1, if a then 1 else 2)
(**             ^ expected `bool`, found `int` *)
  end
and bar () = foo {a = 1}
",
  );
}

#[test]
fn no_over_generalize_selector_fn() {
  check(
    r"
fun foo x =
  let val f = fn () => #a x
  in (f () + 1, if f () then 1 else 2)
(**                ^^^^ expected `bool`, found `int` *)
  end
and bar () = foo {a = 1}
",
  );
}
