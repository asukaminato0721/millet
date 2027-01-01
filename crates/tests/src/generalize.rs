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
fn lazy_delayed_adjustment_multi_level() {
  check(
    r"
fun outer x =
  let
    fun mid y =
      let
        val pair = (y, y)
        val _ = x pair
        fun inner z = z
      in
        (inner, pair)
      end
  in
    mid
  end

val _ = outer
(**     ^^^^^ hover: (?a * ?a -> ?b) -> ?a -> (?c -> ?c) * (?a * ?a) *)
",
  );
}

#[test]
fn sound_lazy_examples() {
  check(
    r"
fun f1 x = let val y = fn z => x z in y end
val _ = f1
(**     ^^ hover: (?a -> ?b) -> ?a -> ?b *)

fun f2 x y = let val x = x y in x y end
val _ = f2
(**     ^^ hover: (?a -> ?a -> ?b) -> ?a -> ?b *)

fun f3 x =
  let val y = let val z = x (fn x => x) in z end
  in y end
val _ = f3
(**     ^^ hover: ((?a -> ?a) -> ?b) -> ?b *)

fun f4 x y = let val x = x y in fn x => y x end
val _ = f4
(**     ^^ hover: ((?a -> ?b) -> ?c) -> (?a -> ?b) -> ?a -> ?b *)

fun f5 x y k = k (k x y) (k y x)
val _ = f5
(**     ^^ hover: ?a -> ?a -> (?a -> ?a -> ?a) -> ?a *)
",
  );
}

#[test]
fn sound_lazy_circularity() {
  check(
    r"
fun bad1 x = let val y = x in y y end
(**                           ^ circular type: `?a` occurs in `?a -> ?b` *)

fun bad2 y = y (fn z => y z)
(**          ^ circular type: `?a` occurs in `(?b -> ?a) -> ?a` *)
",
  );
}

#[test]
fn unresolved_record_delayed_resolution() {
  check(
    r"
fun f x =
  let
    val y = #foo x
    val _ = x : { foo : int, bar : bool }
  in
    y
  end

val _ = f
(**     ^ hover: { bar : bool, foo : int } -> int *)
",
  );
}

#[test]
fn fru_exponential_dag() {
  check(
    r"
structure Product = struct
  datatype ('a, 'b) product = & of 'a * 'b
  type ('a, 'b) t = ('a, 'b) product
end

structure UnOp = struct
  type 'a t = 'a -> 'a
end

structure Iso = struct
  type ('a, 'b) t = ('a -> 'b) * ('b -> 'a)
end

structure CPS = struct
  type ('a, 'b) t = ('a -> 'b) -> 'b
end

signature STATIC_SUM = sig
  type ('dL, 'cL, 'dR, 'cR, 'c) dom
  type ('dL, 'cL, 'dR, 'cR, 'c) cod
  type ('dL, 'cL, 'dR, 'cR, 'c) t =
    ('dL, 'cL, 'dR, 'cR, 'c) dom -> ('dL, 'cL, 'dR, 'cR, 'c) cod
end

signature FOLD = sig
  type ('a, 'b, 'c) t
  type ('s1, 's2, 'r) s = 's1 -> ('s2, 'r) CPS.t
  type ('a, 's1, 's2, 'r) s1 = 's1 -> 'a -> ('s2, 'r) CPS.t
  val $ : ('a, 'a, 'b) t -> 'b
end

signature FRU = sig
  structure Fold : FOLD
  structure StaticSum : STATIC_SUM
  type ('rec, 'upds) t'
  type ('rec, 'upds, 'data) t =
    (('rec, 'upds) t', ('rec, 'upds) t', 'data UnOp.t) Fold.t
  val fru :
    ( ( ( ('a -> unit) * 'b UnOp.t, 'c, 'd, 'e, 'c ) StaticSum.t
      , ( 'f, 'f, 'g, 'g
        , (('h -> 'rec UnOp.t) -> 'prod_upds) * ('h -> 'prod UnOp.t)
        ) StaticSum.t
      , ('rec, 'prod) Iso.t -> ('upds, 'prod_upds) Iso.t
        -> (('rec, 'upds, 'rec) t, 's) CPS.t
      ) Fold.t
    , 't
    ) CPS.t
  val A :
    ( ( ( 'a * 'b
        , 'c UnOp.t * ('d -> 'e -> 'd)
        , (('f -> 'g) -> 'h) * ('i -> 'j -> 'k)
        , ( (('f, 'l, 'm, 'l, 'l) StaticSum.t -> 'g) -> ('h, 'm -> 'g) Product.t )
          * ( ( 'i
              , ('j, 'n) Product.t -> ('k, 'n) Product.t
              , 'o
              , ('p, 'q) Product.t -> ('p, 'o) Product.t
              , 'r
              ) StaticSum.t -> 'r
            )
        , 's
        ) StaticSum.t
      , 't
      , 'u
      ) Fold.t
    , (('v, 'w, 's, 'x, 'x) StaticSum.t, 't, 'u) Fold.t
    , 'y
    ) Fold.s
  val U :
    ('upds -> 'val -> 'rec UnOp.t) -> 'val
    -> ( (('rec, 'upds) t', ('rec, 'upds) t', 'result) Fold.t
       , (('rec, 'upds) t', ('rec, 'upds) t', 'result) Fold.t
       , 'k
       ) Fold.s
end

functor F (FRU : FRU) = struct
  open FRU Product
  infix &

  fun f1 {a = a, b = b, c = c, d = d, e = e, f = f, g = g, h = h, i = i} =
    a & b & c & d & e & f & g & h & i

  fun f2 (a & b & c & d & e & f & g & h & i) =
    {a = a, b = b, c = c, d = d, e = e, f = f, g = g, h = h, i = i}

  val ~ = (f1, f2)

  fun u f v =
    fru A A A A A A A A A A A A A A A A A A A A A A A A A Fold.$ ~ ~ (U f v) Fold.$
end
",
  );
}
