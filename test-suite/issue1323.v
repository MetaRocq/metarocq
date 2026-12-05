(** Issue #1323: SafeCheck rejected nested inductive types. *)
From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Inductive mlist (A : Set) : Set :=
  mnil : mlist A | mcons : A -> mlist A -> mlist A.
Inductive mrose : Set := MNode : mlist mrose -> mrose.

MetaRocq SafeCheck mrose.
