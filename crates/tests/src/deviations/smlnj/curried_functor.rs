//! SML/NJ curried functor syntax.

use crate::check::{check, check_multi, raw};

#[track_caller]
fn check_allow(s: &str) {
  let config = r"
version = 1
language.smlnj.curried-functor = true
";
  check_multi(raw::singleton(config, s));
}

#[track_caller]
fn check_allow_warn(s: &str) {
  let config = r"
version = 1
language.smlnj.curried-functor = true
";
  let opts = raw::Opts {
    std_basis: raw::StdBasis::Minimal,
    outcome: raw::Outcome::Pass,
    limit: raw::Limit::None,
    min_severity: diagnostic::Severity::Warning,
    expected_input: raw::ExpectedInput::Good,
  };
  raw::get(raw::singleton(config, s), opts);
}

#[test]
fn default_disallow_def() {
  check(
    r"
functor F (A : sig end) (B : sig end) = struct end
(**     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ disallowed SML/NJ feature: curried `functor` *)
",
  );
}

#[test]
fn default_disallow_app() {
  check(
    r"
functor F (A : sig end) = struct end
structure S = F (struct end) (struct end)
(**           ^^^^^^^^^^^^^^^^^^^^^^^^^^^ disallowed SML/NJ feature: curried `functor` application *)
",
  );
}

#[test]
fn default_disallow_partial_app() {
  check(
    r"
functor F (A : sig end) = struct end
functor G = F
(**     ^^^^^ disallowed SML/NJ feature: curried `functor` *)
",
  );
}

#[test]
fn issue_72_example() {
  check_allow(
    r#"
signature ORD_MAP = sig
  type 'a map
end

signature ORD_SET = sig
  type set
end

functor F (M : ORD_MAP) (S : ORD_SET) :> sig
  val func : string list -> S.set M.map
end = struct
  fun func xs = func xs
end

structure MyMap = struct
  type 'a map = 'a list
end

structure MySet = struct
  type set = int
end

structure Res = F (MyMap) (MySet)
val xs : int list = Res.func ["a", "b"]
"#,
  );
}

#[test]
fn three_params_and_chained_partial() {
  check_allow(
    r#"
signature T = sig
  type t
  val x : t
end

functor F (A : T) (B : T) (C : T) = struct
  type triple = A.t * B.t * C.t
  val v : triple = (A.x, B.x, C.x)
end

structure IntT = struct type t = int val x = 1 end
structure StrT = struct type t = string val x = "hi" end
structure BoolT = struct type t = bool val x = true end

structure Full = F (IntT) (StrT) (BoolT)
val _ : int * string * bool = Full.v

functor G = F (IntT)
functor H = G (StrT)
structure Chained = H (BoolT)
val _ : int * string * bool = Chained.v

functor H2 = F (IntT) (StrT)
structure TwoThenOne = H2 (BoolT)
val _ : int * string * bool = TwoThenOne.v
"#,
  );
}

#[test]
fn dependent_param_sig() {
  check_allow(
    r#"
signature S1 = sig
  type t
  val a : t
end

signature S2 = sig
  type u
  val f : u -> int
end

functor F (A : S1) (B : S2 where type u = A.t) = struct
  val res : int = B.f A.a
end

structure A1 = struct type t = string val a = "hi" end
structure BGood = struct type u = string fun f _ = 1 end
structure BBad = struct type u = bool fun f _ = 1 end

structure Good = F (A1) (BGood)
val _ : int = Good.res

structure Bad = F (A1) (BBad)
(**                     ^^^^ expected `string`, found `bool` *)
"#,
  );
}

#[test]
fn dependent_param_sig_partial() {
  check_allow(
    r#"
signature S1 = sig
  type t
  val a : t
end

signature S2 = sig
  type u
  val f : u -> int
end

functor F (A : S1) (B : S2 where type u = A.t) = struct
  val res : int = B.f A.a
end

structure A1 = struct type t = string val a = "hi" end
functor G = F (A1)

structure BGood = struct type u = string fun f _ = 1 end
structure BBad = struct type u = bool fun f _ = 1 end

structure Good = G (BGood)
val _ : int = Good.res

structure Bad = G (BBad)
(**                ^^^^ expected `string`, found `bool` *)
"#,
  );
}

#[test]
fn dependent_datatype_in_param() {
  check_allow(
    r#"
functor F (A : sig type t end) (B : sig datatype box = Box of A.t end) = struct
  fun mk (x : A.t) : B.box = B.Box x
end

structure A1 = struct type t = int end
structure BGood = struct datatype box = Box of int end
structure BBad = struct datatype box = Box of string end

structure Good = F (A1) (BGood)
val _ : BGood.box = Good.mk 3

structure Bad = F (A1) (BBad)
(**                     ^^^^ expected `int -> BBad.box`, found `string -> BBad.box` *)
"#,
  );
}

#[test]
fn sugared_params_dependent() {
  check_allow(
    r"
functor F (type t) (val x : t) = struct
  val y : t = x
end

structure S = F (type t = int) (val x = 3)
val _ : int = S.y

functor G = F (type t = int)
structure S2 = G (val x = 4)
val _ : int = S2.y

structure SBad = G (val x = true)
(**              ^^^^^^^^^^^^^^^^ expected `int`, found `bool` *)
",
  );
}

#[test]
fn mixed_plain_and_sugared() {
  check_allow_warn(
    r"
functor F (A : sig type t end) (val x : A.t) = struct
  val y : A.t = x
end

structure IntS = struct type t = int end
structure S = F (IntS) (val x = 3)
val res : int = S.y

structure SWarn = F (IntS) (struct val x = 3 end)
(**               ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ the `functor` definition uses syntax sugar, but the `functor` application does not *)
",
  );
}

#[test]
fn generative_datatype_full_and_partial() {
  check_allow(
    r#"
functor F (A : sig type t end) (B : sig type u end) = struct
  datatype d = D of A.t * B.u
  fun get (D p) = p
end

structure IntS = struct type t = int end
structure StrS = struct type u = string end

structure Full1 = F (IntS) (StrS)
structure Full2 = F (IntS) (StrS)

val _ : int * string = Full1.get (Full1.D (1, "hi"))
val _ = Full1.get (Full2.D (1, "hi"))
(**                ^^^^^^^^^^^^^^^^^ expected `Full1.d`, found `Full2.d` *)

functor G = F (IntS)
structure Part1 = G (StrS)
structure Part2 = G (StrS)

val _ : int * string = Part1.get (Part1.D (2, "bye"))
val _ =
  case Part1.D (2, "bye") of
    Part1.D (n, s) => (n + 1, s)
val _ = Part1.get (Part2.D (2, "bye"))
(**                ^^^^^^^^^^^^^^^^^^ expected `Part1.d`, found `Part2.d` *)
"#,
  );
}

#[test]
fn opaque_ascription_generative() {
  check_allow(
    r"
signature RES = sig
  type res
  val mk : int -> res
end

functor F (A : sig type t end) (B : sig type u end) :> RES = struct
  type res = A.t * B.u * int
  fun mk x = mk x
end

structure IntS = struct type t = int end
structure StrS = struct type u = string end

functor G = F (IntS)
structure R1 = G (StrS)
structure R2 = G (StrS)

val _ : R1.res = R1.mk 1
val _ : R1.res = R2.mk 1
(** + expected `R1.res`, found `R2.res` *)
",
  );
}

#[test]
fn functor_alias_and_let() {
  check_allow(
    r"
functor F (A : sig type t end) (B : sig val x : A.t end) = struct
  val y : A.t = B.x
end

functor Alias = F
structure S1 = Alias (struct type t = int end) (struct val x = 3 end)
val _ : int = S1.y

functor PartialLet =
  let
    structure IntS = struct type t = int end
  in
    F (IntS)
  end

structure S2 = PartialLet (struct val x = 4 end)
val _ : int = S2.y
",
  );
}

#[test]
fn shadow_param_name() {
  check_allow(
    r"
functor F (A : sig type t end) (A : sig val x : A.t end) = struct
  val y = A.x
end

structure S = F (struct type t = int end) (struct val x = 5 end)
val _ : int = S.y
",
  );
}

#[test]
fn wrong_num_args() {
  check_allow(
    r"
functor F (A : sig end) (B : sig end) = struct end

structure TooFew = F (struct end)
(**                ^^^^^^^^^^^^^^ expected 2 functor arguments, found 1 *)

structure TooMany = F (struct end) (struct end) (struct end)
(**                 ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ expected 2 functor arguments, found 3 *)

functor TooManyPartial = F (struct end) (struct end) (struct end)
(**                      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ expected 2 functor arguments, found 3 *)

functor FullNotPartial = F (struct end) (struct end)
(**                      ^^^^^^^^^^^^^^^^^^^^^^^^^^^ expected a functor, found a structure *)

functor StructNotFunctor = struct end
(**                        ^^^^^^ expected a functor, found a structure *)

functor UndefAlias = Nope
(**                  ^^^^ undefined functor: `Nope` *)
",
  );
}

#[test]
fn missing_field_in_second_arg() {
  check_allow(
    r"
functor F (type t) (val x : t) = struct
  val y = x
end

structure S = F (type t = int) ()
(**                            ^^ missing value required by signature: `x` *)
",
  );
}
