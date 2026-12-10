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
From MetaRocq.Erasure Require Import EBoolProp.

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
Hint Rewrite repeat_length : rw_hints.
Hint Rewrite length_seq : rw_hints.
Hint Rewrite if_same : rw_hints.
Hint Rewrite @skipn_0 : rw_hints.
Hint Rewrite <-map_rev : rw_hints.
Hint Rewrite head_mkApps : rw_hints.
Hint Rewrite head_tApp : rw_hints.
Hint Rewrite map_app : rw_hints.

(* [simple] rewrites with the equations of [rw_hints] as one ssreflect
   multi-rule, [si_rules], much faster than [autorewrite with rw_hints]
   (which took most of the time of the step-index proofs). The files of
   this directory extend [si_rules] by redefinition after each
   [Hint Rewrite ... : rw_hints].
   The iff lemmas are applied as views to hypotheses (see [EBoolProp]); they
   are kept in [si_iff_hints] for [rewrite_strat], used on the goal and on
   implications (premises included, as in the induction hypotheses).
   The equations are tried before the views on hypotheses,
   as [autorewrite] did, so that e.g. [forallb_map] applies before [forallb]
   becomes a [Forall].
   ssreflect matches the arguments of the head constant of an equation up to
   conversion, so e.g. [length_app] would match [#|List.rev (a :: l)|] and
   leave the unfolded body of [List.rev]: [si_rev_cons] comes first in
   [si_rules] to rewrite it before. *)
Create HintDb si_iff_hints.

Hint Rewrite <-@forallb_Forall : si_iff_hints.
Hint Rewrite Forall_forall : si_iff_hints.
Hint Rewrite andb_and : si_iff_hints.

Lemma si_map_repeat_r {A B} (f : A -> B) a n :
  repeat (f a) n = map f (repeat a n).
Proof. now rewrite map_repeat. Qed.

Lemma si_rev_map {A B} (f : A -> B) l :
  List.rev (map f l) = map f (List.rev l).
Proof. now rewrite map_rev. Qed.

Lemma si_rev_cons {A} (a : A) l : List.rev (a :: l) = List.rev l ++ [a].
Proof. reflexivity. Qed.

Definition si_rw0 :=
  (@si_rev_cons, Nat.add_0_r, Nat.add_succ_r, @forallb_map, @length_map,
   @length_app, @skipn_map, @nth_error_map, @si_map_repeat_r, @repeat_length,
   length_seq, @if_same, @skipn_0, @si_rev_map, head_mkApps, head_tApp,
   map_app).
Ltac si_rules := constr:(si_rw0).

(* Redefined in Utils.v, once [Forall_same_In] is proven. *)
Ltac si_forall2_hyp H := fail.
(* Hook for the iff lemmas of a single file (see LogicalRelation.v). *)
Ltac si_extra_step := fail.

(* Setoid rewriting with iff fails under an implication whose conclusion is
   in [Type] (e.g. [EWcbvEval.eval]): do not try. *)
Ltac si_is_prop T := lazymatch type of T with Prop => idtac end.

Ltac si_rewrite_step :=
  let rules := si_rules in
  match goal with
  | H : _ |- _ => rewrite !rules in H
  | H : ?T |- _ => needs_b2p T; b2p H
  | H : Forall2 _ ?l ?l |- _ => si_forall2_hyp H
  | H : ?A -> ?B |- _ =>
      si_is_prop (A -> B); needs_b2p_goal (A -> B);
      rewrite_strat (topdown (hints si_iff_hints)) in H
  | |- _ => rewrite !rules
  | |- ?G =>
      si_is_prop G; needs_b2p_goal G;
      rewrite_strat (topdown (hints si_iff_hints))
  | |- context [Forall2 _ ?l ?l] =>
      rewrite_strat (topdown (hints si_iff_hints))
  end || si_extra_step.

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
    si_rewrite_step ||
    simpl in *
  ).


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
