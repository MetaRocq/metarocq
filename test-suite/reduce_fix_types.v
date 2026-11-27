(** [MetaRocq Quote Reduce Fix Types]: the types of the recursive
    arguments of fixpoints and the return types of cofixpoints are quoted
    weak-head reduced, as MetaRocq's guard conditions expect an inductive
    (resp. coinductive) type applied there, syntactically. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import All.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Definition L := list nat.

Fixpoint len (l : L) : nat :=
  match l with nil => 0 | cons _ l => S (len l) end.

CoInductive stream := Cons : nat -> stream -> stream.
Definition S' := stream.
CoFixpoint zeros : S' := Cons 0 zeros.

(* The recursive argument of [len] is of type [L], a definition. *)
Fail MetaRocq SafeCheck len.
Fail MetaRocq SafeCheck zeros.

Set MetaRocq Quote Reduce Fix Types.

MetaRocq SafeCheck len.
MetaRocq SafeCheck zeros.

MetaRocq Quote Definition q_len :=
  (fix f (l : L) : nat := match l with nil => 0 | cons _ l => S (f l) end).
Check eq_refl : match q_len with
  | tFix [{| dtype := tProd _ (tApp (tInd _ _) _) _ |}] _ => true
  | _ => false end = true.

MetaRocq Quote Definition q_zeros := (cofix z : S' := Cons 0 z).
Check eq_refl : match q_zeros with
  | tCoFix [{| dtype := tInd _ _ |}] _ => true
  | _ => false end = true.

Unset MetaRocq Quote Reduce Fix Types.

(* Without the option, the types are quoted as written. *)
MetaRocq Quote Definition q_len' :=
  (fix f (l : L) : nat := match l with nil => 0 | cons _ l => S (f l) end).
Check eq_refl : match q_len' with
  | tFix [{| dtype := tProd _ (tConst _ _) _ |}] _ => true
  | _ => false end = true.
