//! Test for getting documentation on hover.

use crate::check::{check, check_with_std_basis};

#[test]
fn val() {
  check(
    r"
(*!
 * Some docs.
 *)
val foo = 3
(** ^^^ hover: Some docs. *)

val f = foo
(**     ^^^ hover: Some docs. *)
",
  );
}

#[test]
fn fun() {
  check(
    r"
(*!
 * Some docs.
 *)
fun foo () = ()
(** ^^^ hover: Some docs. *)

val f = foo
(**     ^^^ hover: Some docs. *)
",
  );
}

#[test]
fn typ() {
  check(
    r"
(*!
 * Some docs.
 *)
type t = int
(**  ^ hover: Some docs. *)

type u = t
(**      ^ hover: Some docs. *)
",
  );
}

#[test]
fn datatype() {
  check(
    r"
(*!
 * Some docs.
 *)
datatype d = D
(**      ^ hover: Some docs. *)

type u = d
(**      ^ hover: Some docs. *)
",
  );
}

#[test]
fn exception() {
  check(
    r"
(*!
 * Some docs.
 *)
exception E
(**       ^ hover: Some docs. *)

val e = E
(**     ^ hover: Some docs. *)
",
  );
}

#[test]
fn exception_copy() {
  check(
    r"
(*!
 * Some docs.
 *)
exception E
(**       ^ hover: Some docs. *)

exception e = E
(**           ^ hover: Some docs. *)
",
  );
}

#[test]
fn exception_copy_own_doc() {
  check(
    r"
(*!
 * Doc for A.
 *)
exception A

(*!
 * Doc for B.
 *)
exception B = A
(**       ^ hover: Doc for B. *)

(*!
 * Doc for C.
 *)
exception C = A
(**           ^ hover: Doc for A. *)

val _ = B
(**     ^ hover: Doc for B. *)
",
  );
}

#[test]
fn datatype_copy() {
  check(
    r"
(*!
 * Doc for a.
 *)
datatype a = A

(*!
 * Doc for b.
 *)
datatype b = datatype a
(**                   ^ hover: Doc for a. *)

val _ : b = A
(**     ^ hover: Doc for b. *)
",
  );
}

#[test]
fn open() {
  check(
    r"
(*!
 * Doc for S.
 *)
structure S = struct end

structure T = struct
  open S
(**    ^ hover: Doc for S. *)
end
",
  );
}

#[test]
fn where_type() {
  check(
    r"
signature S = sig
  (*!
   * Doc for t.
   *)
  type t
end

signature S2 = S where type t = int
(**                         ^ hover: Doc for t. *)
",
  );
}

#[test]
fn where_structure() {
  check(
    r"
signature S = sig
  (*!
   * Doc for Sub.
   *)
  structure Sub : sig type t end
end

(*!
 * Doc for T.
 *)
structure T = struct type t = int end

(**                    vvv hover: Doc for Sub. *)
signature S2 = S where Sub = T
(**                          ^ hover: Doc for T. *)
",
  );
}

#[test]
fn sharing_type() {
  check(
    r"
signature S = sig
  (*!
   * Doc for t.
   *)
  type t
  (*!
   * Doc for u.
   *)
  type u
(**            v hover: Doc for t. *)
  sharing type t = u
(**                ^ hover: Doc for u. *)
end
",
  );
}

#[test]
fn sharing_structure() {
  check(
    r"
signature S = sig
  (*!
   * Doc for A.
   *)
  structure A : sig type t end
  (*!
   * Doc for B.
   *)
  structure B : sig type t end
(**       v hover: Doc for A. *)
  sharing A = B
(**           ^ hover: Doc for B. *)
end
",
  );
}

#[test]
fn primitive() {
  check(
    r"
val _ = false
(**     ^^^^^ hover: represents logical falsity *)
",
  );
  cov_mark::check("primitive_doc");
}

#[test]
fn std_basis() {
  check_with_std_basis(
    r"
val _ = List.Empty
(**          ^^^^^ hover: indicates that an empty list was given as an argument *)
",
  );
}

#[test]
fn std_basis_structure() {
  check_with_std_basis(
    r"
structure L = List
(**           ^^^^ hover: a collection of utility functions for manipulating polymorphic lists *)
",
  );
}

#[test]
fn override_sig_docs_with_structure_val() {
  check(
    r"
signature EXAMPLE = sig
  (*!
   * signature foo docs
   *)
  val foo: unit
  (** ^^^ hover: signature foo docs *)

  (*!
   * signature bar docs
   *)
  val bar: unit
  (** ^^^ hover: signature bar docs *)
end

structure Example: EXAMPLE = struct
  (*!
   * structure foo docs
   *)
  val foo = ()
  (** ^^^ hover: structure foo docs *)

  val bar = ()
  (** ^^^ hover: unit *)
end

val foo = Example.foo
(**       ^^^^^^^^^^^ hover: structure foo docs *)

val foo = Example.foo
(**       ^^^^^^^^^^^ hover: signature foo docs *)

val bar = Example.bar
(**       ^^^^^^^^^^^ hover: signature bar docs *)
",
  );
}

#[test]
fn override_sig_docs_with_structure_type() {
  check(
    r"
signature SIG = sig
  (*!
   * foo
   *)
  type t
end

structure Str : SIG = struct
  (*!
   * bar
   *)
  type t = int
end

type t = Str.t
(**      ^^^^^ hover: foo *)

type t = Str.t
(**      ^^^^^ hover: bar *)
",
  );
}
