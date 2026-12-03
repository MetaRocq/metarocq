(** * First-order inductive types in [Set] and [Type]

  [firstorder_ind] accepts inductive types in any non-propositional sort,
  e.g. [nat] and [bool] (in [Set]), and rejects propositional ones. *)

From Stdlib Require Import Bool List.
From MetaRocq.Template Require Import All.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.PCUIC Require PCUICFirstorder.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
Import List.ListNotations.
Local Open Scope bs_scope.

Inductive tree := Leaf | Node (l : tree) (n : nat) (b : bool) (r : tree).
Inductive tyT : Type := TA | TB (b : bool).

MetaRocq Quote Recursively Definition p_tree := tree.
MetaRocq Quote Recursively Definition p_tyT := tyT.
MetaRocq Quote Recursively Definition p_True := True.

Definition fo_template (p : program) :=
  match p.2 with
  | tInd i _ => ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i
  | _ => false
  end.

Definition fo_pcuic (p : program) :=
  match p.2 with
  | tInd i _ =>
    let Σ := (PCUICProgram.trans_env_env (trans_global_env p.1), Monomorphic_ctx) in
    PCUICFirstorder.firstorder_ind Σ (PCUICFirstorder.firstorder_env Σ) i
  | _ => false
  end.

Definition nat_ind_ : inductive := {| inductive_mind := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat"); inductive_ind := 0 |}.

Example tree_fo : fo_template p_tree = true. Proof. vm_compute. reflexivity. Qed.
Example tree_fo_pcuic : fo_pcuic p_tree = true. Proof. vm_compute. reflexivity. Qed.
Example nat_fo : ErasureFirstorder.firstorder_ind p_tree.1 (ErasureFirstorder.firstorder_env p_tree.1) nat_ind_ = true.
Proof. vm_compute. reflexivity. Qed.
Example tyT_fo : fo_template p_tyT = true. Proof. vm_compute. reflexivity. Qed.
Example True_not_fo : fo_template p_True = false. Proof. vm_compute. reflexivity. Qed.
