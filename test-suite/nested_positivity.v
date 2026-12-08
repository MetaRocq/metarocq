(** Positivity of nested inductive types in the safe checker. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
#[warnings="-stdlib-vector"]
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

(* Only the second parameter of [prod] is nested on. *)
Inductive I5 : Set := c5 : prod nat I5 -> I5.
MetaRocq SafeCheck I5.

(* Nesting at a parameter which is a type family. *)
Inductive Box (A : Type) (F : A -> Type) : Type :=
  box : forall a, F a -> Box A F.
Inductive I6 : Type := c6 : Box nat (fun _ => I6) -> I6.
MetaRocq SafeCheck I6.

(* A nested type whose constructor has a let-in. *)
Inductive LBox (A : Type) : Type := lbox : let B := A in B -> LBox A.
Inductive I7 : Type := c7 : LBox I7 -> I7.
MetaRocq SafeCheck I7.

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

(* The check computes in Rocq, through an opaque proof of accessibility
   wrapped by [nested_acc_gen] (as [check_positive_cstr] does with
   [abstract_env_nested_acc]). *)
Unset Universe Polymorphism.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICProgram.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivity.

MetaRocq Quote Recursively Definition qI2 := I2.

Definition pΣ := trans_env_env (trans_global_env (fst qI2)).

Axiom pΣ_acc : forall kn m, lookup_env pΣ kn = Some (InductiveDecl m) ->
  Acc (nested_in (lookup_env pΣ)) m.

Definition positive_I2 hacc :=
  match snd qI2 with
  | Ast.tInd ind _ =>
    match lookup_env pΣ (inductive_mind ind) with
    | Some (InductiveDecl m) =>
      alli (fun i idecl => forallb (fun cdecl =>
        positive_cstrb (lookup_env pΣ) hacc m i (cstr_type cdecl))
        (ind_ctors idecl)) 0 (ind_bodies m)
    | _ => false
    end
  | _ => false
  end.

Definition positive_I2_lazy :=
  Eval lazy in positive_I2 (nested_acc_gen _ 64 pΣ_acc).
Check (eq_refl : positive_I2_lazy = true).

(* Without the generator, the check gets stuck on the axiom (and [lazy],
   a strong reduction, then unfolds the well-founded definitions under
   binders without end). *)
Fail Check (eq_refl : positive_I2 pΣ_acc = true).
