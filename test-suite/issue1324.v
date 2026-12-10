(** Issue #1324: SafeCheck rejected inductive types whose arity is a
    definition. *)
From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Definition ar : Type := nat -> Prop.
Inductive I : ar := c : I 0.
MetaRocq SafeCheck I.

(* The levels of the sort occur only in the unfolded arity. *)
Definition arT : Type := nat -> Type.
Inductive J : arT := cj : J 0.
MetaRocq SafeCheck J.

(* With parameters. *)
Definition arP (A : Type) : Type := A -> Prop.
Inductive K (A : Type) : arP A := ck (a : A) : K A a.
MetaRocq SafeCheck K.
