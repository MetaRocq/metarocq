(** Matches compare their universe instances at the variance of the
    inductive, fully applied: matches at instances differing only at
    irrelevant levels are convertible. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Set Universe Polymorphism.

(* A level occurring only in the sort. *)
Cumulative Inductive foo@{*u} : Type@{u} := Foo.

Definition irr@{u v} :
  (fun x : foo@{u} => match x with Foo => 0 end) =
  (fun x : foo@{u} => match (x : foo@{v}) with Foo => 0 end) := eq_refl.
MetaRocq SafeCheck irr.

(* A level occurring only in the type of a parameter: the predicate
   context of the match mentions it. Unification would equate [u] and [v],
   hence [exact_no_check]: the kernel checks the conversion. *)
Cumulative Inductive phantom@{u} (A : Type@{u}) : Set := ph.

Definition irr_param@{u v} (A : Set) :
  (fun x : phantom@{u} A => match x with ph => 0 end) =
  (fun x : phantom@{u} A => match (x : phantom@{v} A) with ph => 0 end).
Proof.
  exact_no_check (@eq_refl (phantom@{u} A -> nat)
    (fun x : phantom@{u} A => match x with ph => 0 end)).
Defined.
MetaRocq SafeCheck irr_param.

(* A level of a parameter used by the constructors, with a return type and
   a branch context. *)
Cumulative Inductive pair@{u} (A : Type@{u}) : Type@{u} := mk (a b : A).

Definition irr_branch@{u v} (A : Set) :
  (fun x : pair@{u} A => match x return A with mk a _ => a end) =
  (fun x : pair@{u} A =>
    match (x : pair@{v} A) return A with mk a _ => a end).
Proof.
  exact_no_check (@eq_refl (pair@{u} A -> A)
    (fun x : pair@{u} A => match x return A with mk a _ => a end)).
Defined.
MetaRocq SafeCheck irr_branch.

