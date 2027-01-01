//! SML/NJ's `lazy` keyword extension (`Control.lazysml`).

use crate::check::{check, raw};

#[track_caller]
fn check_lazy(s: &str) {
  let config = r"
version = 1
language.sml-nj.lazy = true
";
  let opts = raw::Opts {
    std_basis: raw::StdBasis::Minimal,
    outcome: raw::Outcome::Pass,
    limit: raw::Limit::First,
    min_severity: diagnostic::Severity::Error,
    expected_input: raw::ExpectedInput::Good,
  };
  raw::get(raw::singleton(config, s), opts);
}

#[track_caller]
fn check_lazy_all(s: &str, min_severity: diagnostic::Severity) {
  let config = r"
version = 1
language.sml-nj.lazy = true
";
  let opts = raw::Opts {
    std_basis: raw::StdBasis::Minimal,
    outcome: raw::Outcome::Pass,
    limit: raw::Limit::None,
    min_severity,
    expected_input: raw::ExpectedInput::Good,
  };
  raw::get(raw::singleton(config, s), opts);
}

#[test]
fn disabled_by_default_val() {
  check(
    r"
val lazy = 3
val _ : int = lazy
val rec lazy = fn x => x
val _ : int = lazy 1
",
  );
}

#[test]
fn disabled_by_default_fun_and_datatype() {
  check(
    r"
datatype lazy = Lazy of int
fun lazy (Lazy x) = x + 1
val _ : int = lazy (Lazy 2)
",
  );
}

#[test]
fn disabled_by_default_dollar_and_no_lazy_struct() {
  check(
    r"
val $ = fn x => x
val _ : int = $ 3
open Lazy
(** + undefined structure: `Lazy` *)
",
  );
}

#[test]
fn disabled_by_default_datatype_lazy_err() {
  check(
    r"
datatype lazy stream = Cons of int * stream
(** + expected a top-level item *)
",
  );
}

#[test]
fn issue_23_example() {
  check_lazy(
    r"
datatype lazy stream = Cons of int * stream
val rec lazy zeros = Cons (0, zeros)
val _ : stream = zeros
",
  );
}

#[test]
fn lazy_streams_and_fun() {
  check_lazy_all(
    r"
datatype lazy 'a stream = Nil | Cons of 'a * 'a stream

val rec lazy zeros = Cons (0, zeros)

fun lazy from n = Cons (n, from (n + 1))

fun lazy map _ Nil = Nil
  | map f (Cons (x, xs)) = Cons (f x, map f xs)

fun take (0, _) = []
  | take (_, Nil) = []
  | take (n, Cons (x, xs)) = x :: take (n - 1, xs)

val lazy nats = from 0
val evens = map (fn x => x + x) nats
val xs : int list = take (5, evens)
val ys : int list = take (3, zeros)
",
    diagnostic::Severity::Warning,
  );
}

#[test]
fn enabled_keyword_disallows_id() {
  check_lazy(
    r"
val lazy = 3
(**      ^ expected a pattern *)
",
  );
}

#[test]
fn val_lazy_not_susp() {
  check_lazy(
    r"
val lazy x = 3
(**          ^ incompatible types: `susp` is not compatible with the `int` overload: expected `_ susp`, found `int` *)
",
  );
}

#[test]
fn val_rec_lazy_not_susp() {
  check_lazy(
    r"
val rec lazy x = 3
(**              ^ incompatible types: `susp` is not compatible with the `int` overload: expected `_ susp`, found `int` *)
",
  );
}

#[test]
fn val_rec_lazy_fn_not_susp() {
  check_lazy(
    r"
val rec lazy f = fn x => f x
(**              ^^^^^^^^^^^ incompatible types: `_ susp` is a constructor type, but `?a -> ?b` is a function type: expected `_ susp`, found `?a -> ?b` *)
",
  );
}

#[test]
fn fun_lazy_not_susp() {
  check_lazy(
    r"
fun lazy bad x = x + 1
(** ^^^^^^^^^^^^^^^^^^ incompatible types: `susp` is not compatible with the `int` overload: expected `?a susp`, found `int` *)
",
  );
}

#[test]
fn fun_lazy_typed_ok_and_err() {
  check_lazy(
    r"
datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
fun lazy from (n : int) : int stream = Cons (n, from (n + 1))
val _ : int -> int stream = from
fun lazy bad (x : int) : int = x
(** ^^^^^^^^^^^^^^^^^^^^^^^^^^^^ incompatible types: `susp` and `int` are different type constructors: expected `?a susp`, found `int` *)
",
  );
}

#[test]
fn strict_datatype_in_val_rec_lazy_err() {
  check_lazy(
    r"
datatype strict = S of int
val rec lazy x = S 1
(**              ^^^ incompatible types: `susp` and `strict` are different type constructors: expected `_ susp`, found `strict` *)
",
  );
}

#[test]
fn mutual_val_rec_lazy() {
  check_lazy(
    r"
datatype lazy stream = Cons of int * stream

val rec lazy ones = Cons (1, twos)
and lazy twos = Cons (2, ones)

val rec lazy a = Cons (1, f ())
and f = fn () => a

val _ : stream = ones
val _ : stream = twos
val _ : stream = a
",
  );
}

#[test]
fn mutual_val_rec_missing_lazy_err() {
  check_lazy(
    r"
datatype lazy stream = Cons of int * stream

val rec lazy ones = Cons (1, twos)
(** + expected a `fn` expression for a `val rec` *)
and twos = Cons (2, ones)
",
  );
}

#[test]
fn mutual_fun_lazy() {
  check_lazy(
    r"
datatype lazy stream = Cons of int * stream

fun lazy even n = Cons (n, odd (n + 1))
and lazy odd n = Cons (n, even (n + 1))

fun lazy f n = g n
and g n = Cons (n, f (n + 1))

val _ : stream = even 0
val _ : stream = f 0
",
  );
}

#[test]
fn mixed_datatype_and_withtype() {
  check_lazy(
    r"
datatype lazy 'a stream = Nil | Cons of 'a * 'a pair
and 'a pair = Pair of 'a * 'a stream

datatype lazy 'a s2 = Nil2 | Cons2 of 'a * 'a tail
withtype 'a tail = 'a s2

val rec lazy s = Cons (1, Pair (2, s))
val rec lazy t = Cons2 (1, t)
",
  );
}

#[test]
fn explicit_lazy_struct() {
  check_lazy(
    r"
local
  open Lazy
in
  val s : int susp = $ (1 + 2)
  fun force ($ x) = x
  val _ : int = force s
  val lazy s2 = $ (3 + 4)
  val _ : int = force s2
  fun lazy delayAdd (x, y) = $ (x + y)
  val _ : int * int -> int susp = delayAdd
  fun lazy id x = x
  val _ : 'a susp -> 'a susp = id
end
",
  );
}

#[test]
fn mix_dollar_with_datatype_lazy() {
  check_lazy(
    r"
local
  open Lazy
in
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
  val rec lazy zeros = Cons (0, zeros)
  val ($ _) = zeros
  fun force ($ x) = x
  val _ = force zeros
end
",
  );
}

#[test]
fn lazy_not_equality_type() {
  check_lazy_all(
    r"
datatype lazy t = A | B
val _ = A = B
(**     ^^^^^ incompatible types: not an equality type because it contains a non-equality type constructor: `t! susp`: expected `_ * _`, found `t! susp * t! susp` *)
local
  open Lazy
in
  val _ = ($ 1) = ($ 1)
(**       ^^^^^^^^^^^^^ incompatible types: not an equality type because it contains a non-equality type constructor: `int susp`: expected `_ * _`, found `int susp * int susp` *)
end
",
    diagnostic::Severity::Error,
  );
}

#[test]
fn pattern_matching_exhaustiveness() {
  check_lazy_all(
    r"
datatype lazy 'a stream = Nil | Cons of 'a * 'a stream

fun hd (Cons (x, _)) = x
(** ^^^^^^^^^^^^^^^^^^^^ non-exhaustive case: missing `Nil` *)

fun headOrZero Nil = 0
  | headOrZero (Cons (x, _)) = x

fun redundant Nil = 0
  | redundant (Cons (x, _)) = x
  | redundant _ = 1
(** + unreachable pattern *)

datatype lazy inf = Inf of int * inf
fun infHd (Inf (x, _)) = x

local
  open Lazy
in
  fun onlyZero ($ 0) = 1
(** + non-exhaustive case: missing `$ _` *)

  fun force ($ x) = x
end
",
    diagnostic::Severity::Warning,
  );
}

#[test]
fn signature_matching_and_ascription() {
  check_lazy(
    r"
signature STREAM = sig
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
end

structure S1 : STREAM = struct
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
end

structure S2 :> STREAM = struct
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
end

val rec lazy z1 = S1.Cons (0, z1)
val rec lazy z2 = S2.Cons (0, z2)

fun f1 S1.Nil = 0
  | f1 (S1.Cons (x, _)) = x

fun f2 S2.Nil = 0
  | f2 (S2.Cons (x, _)) = x

functor F (X : STREAM) = struct
  val rec lazy ones = X.Cons (1, ones)
end

structure F1 = F (S1)
val _ : int S1.stream = F1.ones
",
  );
}

#[test]
fn signature_strict_impl_for_lazy_sig_err() {
  check_lazy(
    r"
signature LAZY_SIG = sig
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
end

structure Bad : LAZY_SIG = struct
(** + incompatible types *)
  datatype 'a stream = Nil | Cons of 'a * 'a stream
end
",
  );
}

#[test]
fn signature_lazy_impl_for_strict_sig_err() {
  check_lazy(
    r"
signature STRICT_SIG = sig
  datatype 'a stream = Nil | Cons of 'a * 'a stream
end

structure Bad : STRICT_SIG = struct
(** + incompatible identifier statuses *)
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
end
",
  );
}

#[test]
fn signature_abstract_type_opaque_hides_laziness() {
  check_lazy(
    r"
signature ABS = sig
  type 'a stream
  val empty : 'a stream
end

structure Trans : ABS = struct
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
  val empty = Nil
end

val lazy _ : int Trans.stream = Trans.empty

structure Opaque :> ABS = struct
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
  val empty = Nil
end

val lazy _ : int Opaque.stream = Opaque.empty
(**                              ^^^^^^^^^^^^ incompatible types: `susp` and `Opaque.stream` are different type constructors: expected `_ susp`, found `int Opaque.stream` *)
",
  );
}

#[test]
fn val_lazy_in_sig_err() {
  check_lazy(
    r"
signature S = sig
  val lazy x : int
(**   ^^^^ specification uses declaration syntax not allowed here *)
end
",
  );
}

#[test]
fn datatype_copy_preserves_lazy() {
  check_lazy(
    r"
structure S = struct
  datatype lazy 'a stream = Nil | Cons of 'a * 'a stream
end

datatype stream = datatype S.stream
val rec lazy zeros = Cons (0, zeros)
fun hd Nil = 0
  | hd (Cons (x, _)) = x
val _ : int = hd zeros
",
  );
}

#[test]
fn hover_lazy_keyword() {
  check_lazy(
    r"
datatype lazy stream = Cons of int * stream
(**      ^^^^ hover: Token: `lazy` *)
val rec lazy zeros = Cons (0, zeros)
(**     ^^^^ hover: Token: `lazy` *)
",
  );
}

#[test]
fn fun_lazy_opt_bar() {
  let config = r"
version = 1
language.sml-nj.lazy = true
language.successor-ml.opt-bar = true
";
  let opts = raw::Opts {
    std_basis: raw::StdBasis::Minimal,
    outcome: raw::Outcome::Pass,
    limit: raw::Limit::First,
    min_severity: diagnostic::Severity::Error,
    expected_input: raw::ExpectedInput::Good,
  };
  raw::get(
    raw::singleton(
      config,
      r"
datatype lazy 'a stream =
  | Nil
  | Cons of 'a * 'a stream

fun lazy
  | from n = Cons (n, from (n + 1))

val _ : int stream = from 0
",
    ),
    opts,
  );
}
