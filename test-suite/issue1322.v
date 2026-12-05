(** Issue #1322: SafeCheck accepted different universe instances on a fully
    applied constructor of a non-cumulative inductive. *)
From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
Set Universe Polymorphism.

NonCumulative Inductive P1@{u} (A : Set) : Set := p1 : P1 A.
Cumulative Inductive Q@{*w} (x : P1@{w} unit) : Prop := qc : Q x.

Unset Universe Checking.
Definition t@{u v|} : @eq Prop (Q@{u} (p1@{u} unit)) (Q@{v} (p1@{v} unit)).
Proof. exact_no_check (@eq_refl Prop (Q@{u} (p1@{u} unit))). Defined.
Set Universe Checking.

Fail MetaRocq SafeCheck t.
