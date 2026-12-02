(** Positivity of nested inductive types in the safe checker. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
From Stdlib Require Vector.

Inductive I : Set := foo : list I -> I.
MetaRocq SafeCheck I.

(* Under products. *)
Inductive I' : Set := foo' : (nat -> list I') -> I'.
MetaRocq SafeCheck I'.

(* Several levels of nesting. *)
Inductive I2 : Set := c2 : list (list I2) -> I2.
MetaRocq SafeCheck I2.

(* Several parameters, both uniform and strictly positive. *)
Inductive I3 : Set := c3 : prod I3 (list I3) -> I3.
MetaRocq SafeCheck I3.

(* Rose trees: the outer inductive type has a parameter. *)
Inductive tree (A : Type) : Type := node : A -> list (tree A) -> tree A.
MetaRocq SafeCheck tree.

(* A nested type with an index. *)
Inductive I4 : Set := c4 : forall n, Vector.t I4 n -> I4.
MetaRocq SafeCheck I4.

(* Nesting in a cumulative inductive type with a covariant universe is
   rejected: Rocq accepts it, but subject reduction then fails (a match on
   [bar@{u} T l0 : J@{v}] reduces to [l0 : list J@{u}], which is not of
   type [list J@{v}]). *)
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Inductive J@{u} : Type@{u+1} := bar : Type@{u} -> list J -> J.
Fail MetaRocq SafeCheck J.

(* With an irrelevant universe, it is accepted. *)
Inductive K@{u} (A : Type@{u}) : Type@{u} := baz : A -> list (K A) -> K A.
MetaRocq SafeCheck K.
