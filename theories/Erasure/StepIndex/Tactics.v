(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Utf8 Program.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require PCUICWcbvEval.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils ELiftSubst ECSubst EReflect EGlobalEnv
  EWellformed EWcbvEval.
From MetaRocq.Utils Require Import bytestring MRString.
From MetaRocq.Erasure Require Import EWcbvEvalCstrsAsBlocksFixLambdaInd.
From Stdlib Require Import Relations.Relations.

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Set Default Proof Using "Type*".

(* A variant of MetaRocq's [easy] (PCUICLiftSubst.easy0) that does not try
   to solve the goal by inversion on every hypothesis, which dominates the
   time of the failing [try easy] calls of the step-index proofs.  The files
   of this directory override [easy] locally with it:
     #[local] Ltac easy ::= easy_no_inv ||
       solve [intuition eauto 3 with core terms]. *)
Ltac easy_no_inv :=
  let rec use_hyp H :=
   (match type of H with
    | _ /\ _ => exact H || destruct_hyp H
    | _ * _ => exact H || destruct_hyp H
    | _ => try (solve [ inversion H ])
    end)
  with do_intro := (let H := fresh in
                    intro H; use_hyp H)
  with destruct_hyp H := (case H; clear H; do_intro; do_intro)
  in
  let rec use_hyps :=
   (match goal with
    | H:_ /\ _ |- _ => exact H || (destruct_hyp H; use_hyps)
    | H:_ * _ |- _ => exact H || (destruct_hyp H; use_hyps)
    | _ => idtac
    end)
  in
  let do_atom := (solve [ trivial with eq_true | reflexivity
    | symmetry; trivial | contradiction | congruence]) in
  let rec do_ccl := (try do_atom; repeat (do_intro; try do_atom);
    try arith_congr; (solve [ split; do_ccl ])) in
  (solve [ do_atom | use_hyps; do_ccl ]) || fail "Cannot solve this goal".

Create HintDb rw_hints.

Ltac simple := repeat (
    assumption ||
    match goal with
    | |- All _ _ => apply Forall_All 
    | H : All _ _ |- _ => apply All_Forall in H
    | h : ?e = Some _ |- _ =>
          rewrite ->h in *
    | h : ?e = None |- _ =>
          rewrite ->h in *
    end ||
    autorewrite with rw_hints in * || 
    simpl in *
  ).


Hint Rewrite Nat.add_0_r : rw_hints.
Hint Rewrite Nat.add_succ_r : rw_hints.
Hint Rewrite <-@forallb_Forall : rw_hints.
Hint Rewrite Forall_forall : rw_hints.
Hint Rewrite @forallb_map : rw_hints.
Hint Rewrite andb_and : rw_hints.
Hint Rewrite length_map : rw_hints.
Hint Rewrite length_app : rw_hints.
Hint Rewrite <- @map_skipn : rw_hints.
Hint Rewrite @nth_error_map : rw_hints.
Hint Rewrite <-@map_repeat : rw_hints.
Hint Rewrite andb_and : rw_hints.
Hint Rewrite repeat_length : rw_hints.
Hint Rewrite length_seq : rw_hints.
Hint Rewrite if_same : rw_hints.
Hint Rewrite @skipn_0 : rw_hints.
Hint Rewrite <-map_rev : rw_hints.
Hint Rewrite head_mkApps : rw_hints.
Hint Rewrite head_tApp : rw_hints.
Hint Rewrite map_app : rw_hints.


Ltac my_discr :=
  let aux t t_head h name := 
    assert (head t = t_head) as name by now rewrite h; simple
  in
  try match goal with
  | h : mkApps ?head1 ?args1 = mkApps ?head2 ?args2 |- _ =>
      let name := fresh in
      assert ((head (mkApps head1 args1)) = (head (mkApps head2 args2))) as name by (now rewrite h);
      rewrite !head_mkApps in name 
  | h : ?t = mkApps (?t_head) _ |- _ => aux t t_head h fresh
  | h : mkApps (?t_head) _ = ?t |- _ =>
      aux t t_head (eq_sym h) fresh
  end; discriminate.
