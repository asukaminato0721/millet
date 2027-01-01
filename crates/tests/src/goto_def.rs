//! Tests for go to def.

use crate::check::check;

#[test]
fn val() {
  check(
    r"
val x = 3
(** ^ def: x *)
val y = x
(**     ^ use: x *)
",
  );
}

#[test]
fn fun() {
  check(
    r"
fun foo () = ()
(** ^^^^^^^^^^^ def: foo *)
val y = foo
(**     ^^^ use: foo *)
",
  );
}

#[test]
fn type_() {
  check(
    r"
type bar = int
(** + def: bar *)
val y : bar = 3
(**     ^^^ use: bar *)
",
  );
}

#[test]
fn datatype_con() {
  check(
    r"
datatype foo = Bar | Quz of int
(** + def: Bar *)
val y = Bar
(**     ^^^ use: Bar *)
",
  );
}

#[test]
fn structure() {
  check(
    r"
structure A = struct end
(** + def: A *)
structure B = A
(**           ^ use: A *)
",
  );
}

#[test]
fn structure_open() {
  check(
    r"
structure A1 = struct
  structure A2 = struct end
  (** + def: A2 *)
end

structure B1 = struct
  open A1
  structure B2 = A2
(**              ^^ use: A2 *)
end
",
  );
}

#[test]
fn exception_copy() {
  check(
    r"
exception A
(** + def: A *)
(**           v use: A *)
exception B = A
(** + def: B *)
val _ = B
(**     ^ use: B *)
",
  );
}

#[test]
fn exception_copy_qualified() {
  check(
    r"
structure S = struct
  exception A
  (** + def: A *)
end
exception B = S.A
(**           ^^^ use: A *)
",
  );
}

#[test]
fn datatype_copy() {
  check(
    r"
datatype a = A
(** + def: a *)
(**                   v use: a *)
datatype b = datatype a
(** + def: b *)
val _ : b = A
(**     ^ use: b *)
",
  );
}

#[test]
fn datatype_copy_spec() {
  check(
    r"
datatype a = A
(** + def: a *)
signature S = sig
(**                     v use: a *)
  datatype b = datatype a
(** + def: b *)
  val x : b
(**       ^ use: b *)
end
",
  );
}

#[test]
fn open() {
  check(
    r"
structure A = struct end
(** + def: A *)
structure B = struct end
(** + def: B *)
structure C = struct
(**    v use: A *)
  open A B
(**      ^ use: B *)
end
",
  );
}

#[test]
fn where_type() {
  check(
    r"
signature S = sig
  type t
(** + def: t *)
  structure Sub : sig
    type u
(** + def: u *)
  end
end
(**                         v use: t *)
signature S2 = S where type t = int and type Sub.u = string
(**                                          ^^^^^ use: u *)
",
  );
}

#[test]
fn where_structure() {
  check(
    r"
signature S = sig
  structure Sub : sig type t end
(** + def: Sub *)
end
structure T = struct type t = int end
(** + def: T *)
(**                    vvv use: Sub *)
signature S2 = S where Sub = T
(**                          ^ use: T *)
",
  );
}

#[test]
fn sharing_type() {
  check(
    r"
signature S = sig
  type t
(** + def: t *)
  type u
(** + def: u *)
(**            v use: t *)
  sharing type t = u
(**                ^ use: u *)
end
",
  );
}

#[test]
fn sharing_structure() {
  check(
    r"
signature S = sig
  structure A : sig type t end
(** + def: A *)
  structure B : sig type t end
(** + def: B *)
(**       v use: A *)
  sharing A = B
(**           ^ use: B *)
end
",
  );
}
