(** [firstorder_ind_gen]: parameterised, nested, mutual, indexed and record types, proof fields. *)

From Stdlib Require Import Bool List.
From MetaRocq.Template Require Import All.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.PCUIC Require PCUICFirstorderGen.
Import List.ListNotations.
Local Open Scope bs_scope.

Inductive rose (A : Type) := node (a : A) (cs : list (rose A)).
Inductive tm (A : Type) := Var (a : A) | App (f : tm A) (args : list (tm A)) | Lam (b : bd A)
with bd (A : Type) := Bd (x : nat) (t : tm A).
Record pt (A B : Type) := mkPt { px : A; py : B; pz : nat }.
Inductive fn := Fn (f : nat -> nat).
Inductive vec (A : Type) : nat -> Type := vnil : vec A 0 | vcons n : A -> vec A n -> vec A (S n).
Inductive vecs (A : Type) := Vecs (n : nat) (v : vec A n).
Inductive tagged (A : Type) : bool -> Type := tag_t : A -> tagged A true | tag_f : nat -> tagged A false.
Record sized (n : nat) := mkSized { sz_l : {l : list nat | length l = n}; sz_tag : bool }.
Record ival := mkIval { lo : nat; hi : nat; lo_hi : lo <= hi }.
Record pf_pair (A : Type) := mkPf { pf_a : A; pf_b : A; pf_eq : pf_a = pf_b }.
Inductive sproof := SP (n : nat) (h : n = n) (t : True).
Inductive pfun := PF (f : forall n : nat, n = n).

MetaRocq Quote Recursively Definition p_llnat := (list (list nat)).
MetaRocq Quote Recursively Definition p_rose := rose.
MetaRocq Quote Recursively Definition p_tm := tm.
MetaRocq Quote Recursively Definition p_pt := pt.
MetaRocq Quote Recursively Definition p_prod := prod.
MetaRocq Quote Recursively Definition p_sig := sig.
MetaRocq Quote Recursively Definition p_fn := fn.
MetaRocq Quote Recursively Definition p_vec := vec.
MetaRocq Quote Recursively Definition p_tagged := tagged.
MetaRocq Quote Recursively Definition p_vecs := vecs.
MetaRocq Quote Recursively Definition p_True := True.
MetaRocq Quote Recursively Definition p_sized := sized.
MetaRocq Quote Recursively Definition p_ival := ival.
MetaRocq Quote Recursively Definition p_pf_pair := pf_pair.
MetaRocq Quote Recursively Definition p_sproof := sproof.
MetaRocq Quote Recursively Definition p_pfun := pfun.

Definition fo_gen (p : program) :=
  match (AstUtils.decompose_app p.2).1 with
  | tInd i _ =>
    let Σ := PCUICProgram.trans_env_env (trans_global_env p.1) in
    PCUICFirstorder.plookup_env (PCUICFirstorderGen.firstorder_env_gen Σ) (inductive_mind i)
  | _ => None
  end.

Example llnat_fo : fo_gen p_llnat = Some true. Proof. vm_compute. reflexivity. Qed.
Example rose_fo : fo_gen p_rose = Some true. Proof. vm_compute. reflexivity. Qed.
Example tm_fo : fo_gen p_tm = Some true. Proof. vm_compute. reflexivity. Qed.
Example pt_fo : fo_gen p_pt = Some true. Proof. vm_compute. reflexivity. Qed.
Example prod_fo : fo_gen p_prod = Some true. Proof. vm_compute. reflexivity. Qed.
Example sig_fo : fo_gen p_sig = Some true. Proof. vm_compute. reflexivity. Qed.
Example fn_not_fo : fo_gen p_fn = Some false. Proof. vm_compute. reflexivity. Qed.
Example vec_fo : fo_gen p_vec = Some true. Proof. vm_compute. reflexivity. Qed.
Example tagged_fo : fo_gen p_tagged = Some true. Proof. vm_compute. reflexivity. Qed.
Example vecs_not_fo : fo_gen p_vecs = Some false. Proof. vm_compute. reflexivity. Qed.
Example True_not_fo : fo_gen p_True = Some false. Proof. vm_compute. reflexivity. Qed.
Example sized_fo : fo_gen p_sized = Some true. Proof. vm_compute. reflexivity. Qed.
Example ival_fo : fo_gen p_ival = Some true. Proof. vm_compute. reflexivity. Qed.
Example pf_pair_fo : fo_gen p_pf_pair = Some true. Proof. vm_compute. reflexivity. Qed.
Example sproof_fo : fo_gen p_sproof = Some true. Proof. vm_compute. reflexivity. Qed.
(** Proof-valued functions are (conservatively) rejected. *)
Example pfun_not_fo : fo_gen p_pfun = Some false. Proof. vm_compute. reflexivity. Qed.
