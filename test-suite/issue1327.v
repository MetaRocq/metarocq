(** Issue #1327: quoting a term with an unresolved implicit argument
    after reducing it raised an anomaly. The command now reports the
    missing argument. *)
From MetaRocq.Template Require Import Loader.

Definition one_implicit {A : nat} := A.

Fail MetaRocq Quote Definition one_impl_syn :=
  Eval unfold one_implicit in one_implicit.

(* With the implicit argument given, the term is quoted. *)
MetaRocq Quote Definition one_impl_syn :=
  Eval unfold one_implicit in (@one_implicit 0).
