(** The λ□ optimisations of a function, applied to an argument.

    The optimisations work on whole programs [(Σ, t)]. When [t] is a function compiled
    separately from its input (as for [CertiRocq CompileIO]), the optimised function is applied
    to an input [u] that the optimisations have not seen. These theorems show that the
    optimised function applied to [u] evaluates to a value related to the value of [tApp t u]
    in the original program: the same value ([common_subexpressions]), a value related by
    [ESpecRel.Gv] steps ([specialize_instances]), or a value of the same shape
    ([EOptimizationsShape.vshape]: the λ□ simplifications and [lift_constants]). *)

From Stdlib Require Import List Arith Lia ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EGlobalEnv EProgram
  EWcbvEval EWellformed ELiftSubst EEtaExpandedFix.
From MetaRocq.Erasure.Optimizations Require Import EExtraFlags ESpecRel EInstanceSpecialize
  ELiftConstants ECommonSubexpr ELboxOptsSimDB ELboxOpts ELboxOptsSim ELboxOptsSimEval
  ELboxOptsSimStatic ELboxOptsWf EOptimizationsFirstorder EOptimizationsShape.

Set Default Goal Selector "!".
#[local] Set Warnings "-signature-auto-inline".

(** Replacing the head of an application by a term with the same value *)
Lemma eval_tApp_head fl Σ t t' u f v :
  eval (wfl := switch_unguarded_fix fl) Σ t f ->
  eval (wfl := switch_unguarded_fix fl) Σ t' f ->
  eval (wfl := switch_unguarded_fix fl) Σ (tApp t u) v ->
  eval (wfl := switch_unguarded_fix fl) Σ (tApp t' u) v.
Proof.
  intros ef ef' ev. eapply eval_app_cong_tApp; [exact ef'|].
  have hf : eval (wfl := switch_unguarded_fix fl) Σ f f
    by eapply value_final, eval_to_value; exact ef.
  depelim ev; try (cbn in i; easy);
    match goal with h : eval _ ?t0 _, h' : eval _ ?t0 f |- _ =>
      have E := eval_deterministic h h'; subst end.
  all: [> eapply eval_box; eassumption | eapply eval_beta; eassumption
       | eapply eval_fix; eassumption | eapply eval_fix_value; eassumption
       | eapply eval_fix'; eassumption | eapply eval_cofix_value; eassumption
       | eapply eval_construct; eassumption ].
Qed.

(** ** Specialization of instances *)

Lemma gstages_app p p' u :
  gstages p p' -> closedn 0 u -> fix_ok u ->
  gstages (p.1, tApp p.2 u) (p'.1, tApp p'.2 u).
Proof.
  intros H Hc Hok. induction H as [p|p p' p'' Hst _ IH]; [constructor|].
  econstructor; [|exact IH].
  destruct Hst as [cl cl' Hind Hcst Hct HG]. split; auto.
  - cbn. now rewrite Hct Hc.
  - apply G_s, Gs_app; [exact HG|]. now apply G_refl.
Qed.

Lemma gstages_lookup_minductive p p' kn :
  gstages p p' -> lookup_minductive p'.1 kn = lookup_minductive p.1 kn.
Proof.
  induction 1 as [p|p p' p'' [_ _ Hind _ _ _] _ IH]; [reflexivity|].
  now rewrite IH Hind.
Qed.

(** The inductive types are unchanged *)
Lemma lookup_minductive_specialize (p : eprogram) kn :
  wf_eprogram extra_env_flags p ->
  lookup_minductive (specialize_instances_program p).1 kn = lookup_minductive p.1 kn.
Proof.
  intros hwf. apply gstages_lookup_minductive.
  exact (specialize_instances_program_gstages (efl := extra_env_flags) (hasapp := eq_refl) (hblocks := eq_refl) p hwf).
Qed.

Theorem specialize_instances_program_app (p : eprogram) u v :
  wf_eprogram extra_env_flags p -> wellformed (efl := extra_env_flags) p.1 0 u ->
  eval (wfl := extra_wcbv_flags) p.1 (tApp p.2 u) v ->
  let p' := specialize_instances_program p in
  exists v', ∥ eval (wfl := extra_wcbv_flags) p'.1 (tApp p'.2 u) v' ∥ /\
    gchain (p.1, tApp p.2 u) (p'.1, tApp p'.2 u) v v'.
Proof.
  intros hwf hu ev p'.
  have hs := specialize_instances_program_gstages (efl := extra_env_flags) (hasapp := eq_refl) (hblocks := eq_refl) p hwf.
  have hs' := gstages_app _ _ u hs (wellformed_closed hu) (wellformed_fix_ok _ _ _ hu).
  exact (gstages_eval _ _ hs' v (sq ev)).
Qed.

(** ** Common subexpression elimination *)

Theorem cse_program_app {efl : EEnvFlags} Σ t u v :
  wf_glob Σ -> wellformed Σ 0 t ->
  eval (wfl := extra_wcbv_flags) Σ (tApp t u) v ->
  ∥ eval (wfl := extra_wcbv_flags) (cse_env efl Σ) (tApp (cse_term efl t) u) v ∥.
Proof.
  intros hΣ ht ev.
  have hcl := wellformed_closed_env hΣ.
  have [h1 h2] := cse_sim efl Σ hcl (tApp t u) v ev.
  (* [tApp t u] and [t] evaluate in the new environment *)
  have [ev'] := h1 (tApp t u) (cse_rel_refl _ _ _).
  have [f [[evt] hft]] := h2 t (wellformed_closed ht) (ss_app_l _ _ _ (ss_refl _)).
  have [evt'] := hft t (cse_rel_refl _ _ _).
  (* [cse_term t] has the value of [t] *)
  have [evc] := cse_pres_eval efl extra_wcbv_flags Σ t f hΣ ht evt.
  sq. exact (eval_tApp_head extra_wcbv_flags _ _ _ _ _ _ evt' evc ev').
Qed.

(** ** The λ□ simplifications *)

Section Lbox.
  Context {wfl : WcbvFlags}.

  Lemma Rall_app t t' u : Rall t t' -> Rall (tApp t u) (tApp t' u).
  Proof.
    intros H. cbn [fixshape]. move/andP => [Ht Hu]. destruct (H Ht) as [Ht' HR]. split.
    - now apply/andP.
    - intros Σ'. apply R_head, Rh_app; [apply HR|now apply R_refl].
  Qed.

  Lemma itr_Rall_app n t t' u : itr Rall n t t' -> itr Rall n (tApp t u) (tApp t' u).
  Proof.
    induction n in t |- *; cbn.
    - now intros ->.
    - intros (t1 & H1 & H). exists (tApp t1 u). split; [now apply Rall_app|auto].
  Qed.
End Lbox.

Lemma wellformed_tApp_extra Σ t u :
  wellformed (efl := extra_env_flags) Σ 0 t -> wellformed (efl := extra_env_flags) Σ 0 u ->
  wellformed (efl := extra_env_flags) Σ 0 (tApp t u).
Proof. cbn. intros -> ->. reflexivity. Qed.

Theorem lbox_opts_program_app (o : lbox_opts) :
  (forall t, chain (wfl := extra_wcbv_flags) t (rewrite_node o t)) ->
  forall (p : program) u v,
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program o p) ->
  wellformed (efl := extra_env_flags) p.1 0 u ->
  wellformed (efl := extra_env_flags) (lbox_opts_program o p).1 0 u ->
  eval (wfl := extra_wcbv_flags) p.1 (tApp p.2 u) v ->
  let p' := lbox_opts_program o p in
  exists v', ∥ eval (wfl := extra_wcbv_flags) p'.1 (tApp p'.2 u) v' ∥ /\ vshape v v'.
Proof.
  intros Hnode p u v [wfΣ wft] [wfΣ' wft'] hu hu' ev p'.
  destruct (optimize_env_chain o Hnode p.1) as [n Hn].
  destruct (optimize_chain o Hnode p.2) as [[m Hm] _].
  have hwa := wellformed_tApp_extra _ _ _ wft hu.
  have hwa' := wellformed_tApp_extra _ _ _ wft' hu'.
  edestruct (chain_pres_v (wfl := extra_wcbv_flags) eq_refl eq_refl (Nat.max n m) p.1 p'.1
    (tApp p.2 u) (tApp p'.2 u) v) as (v' & [ev'] & Hobs).
  - eapply itr_pad; tea; [apply env_step_refl|lia].
  - apply itr_Rall_app. eapply itr_pad; tea; [apply Rall_refl|lia].
  - now eapply wf_glob_fixshape.
  - now eapply wellformed_fixshape.
  - now eapply wellformed_closed_env.
  - now eapply wellformed_closed.
  - exact ev.
  - exists v'. split; [now sq|].
    eapply (vshape_co_wf (efl := extra_env_flags) p'.1); [reflexivity|reflexivity| |].
    + eapply (obsv_vshape_co (wfl := extra_wcbv_flags) eq_refl eq_refl p.1); [exact Hobs|].
      eapply eval_to_value; exact ev.
    + eapply (eval_wellformed (efl := extra_env_flags)); tea. reflexivity.
Qed.

(** ** Lifting constants *)

(** The inductive types are unchanged (the converse of [same_inductives_lift_program] too) *)
Lemma lookup_minductive_lift_program {efl : EEnvFlags} p kn :
  wf_eprogram efl p -> lookup_minductive (lift_program efl p).1 kn = lookup_minductive p.1 kn.
Proof.
  unfold lift_program. destruct (lift_enabled efl p.1) eqn:He; [|reflexivity].
  unfold lift_enabled in He. move/andP: He => [/andP [HtC _] Hnl].
  apply NoLift_of in Hnl.
  destruct p as [Σ t]; cbn in *. intros [Hwg Hwt].
  have Hinv := lift_env_inv HtC Σ Hnl Hwg.
  destruct (lift_env Σ) as [Σ1 tbl]. cbn in Hinv.
  destruct Hinv as [Hok Hfr Hind Hcst Hnone Hwf1].
  destruct (lift_body_spec tbl t) as (t' & vs & -> & Hin & Hr). rewrite new_decls_nd. cbn.
  change (lookup_minductive (nd #|tbl| vs ++ Σ1) kn = lookup_minductive Σ kn).
  rewrite nd_minductive; auto.
Qed.

Theorem lift_program_app (p : program) u v :
  wf_eprogram extra_env_flags p ->
  wellformed (efl := extra_env_flags) (lift_program extra_env_flags p).1 0 u ->
  eval (wfl := extra_wcbv_flags) p.1 (tApp p.2 u) v ->
  let p' := lift_program extra_env_flags p in
  exists v', ∥ eval (wfl := extra_wcbv_flags) p'.1 (tApp p'.2 u) v' ∥ /\ vshape v v'.
Proof.
  intros hwf hu ev p'.
  have hwf' := lift_program_wf p hwf.
  suff [v' [[ev'] hrel]] : exists v',
    ∥ eval (wfl := extra_wcbv_flags) p'.1 (tApp p'.2 u) v' ∥ /\ lift_rel p'.1 v v'.
  { exists v'. split; [now sq|].
    destruct hwf' as [wfΣ' wft'].
    eapply (vshape_co_wf (efl := extra_env_flags) p'.1); [reflexivity|reflexivity| |].
    - eapply (lift_rel_vshape_co (wfl := extra_wcbv_flags) eq_refl eq_refl); [exact hrel|].
      eapply eval_to_value; exact ev'.
    - eapply (eval_wellformed (efl := extra_env_flags) p'.1 eq_refl wfΣ' (tApp p'.2 u));
        [now apply wellformed_tApp_extra|exact ev']. }
  (* As [lift_program_pres], for [tApp t u] *)
  clear hu hwf'.
  unfold p', lift_program. destruct (lift_enabled extra_env_flags p.1) eqn:He.
  2:{ exists v. split; [now sq|]. apply lift_rel_refl. }
  unfold lift_enabled in He. move/andP: He => [/andP [HtC _] Hnl].
  apply NoLift_of in Hnl.
  destruct p as [Σ t]; cbn in *. destruct hwf as [Hwg Hwt].
  have Hinv := lift_env_inv (efl := extra_env_flags) HtC Σ Hnl Hwg.
  destruct (lift_env Σ) as [Σ1 tbl]. cbn in Hinv.
  destruct Hinv as [Hok Hfr Hind Hcst Hnone Hwf1].
  destruct (lift_body_spec tbl t) as (t' & vs & -> & Hin & Hr). rewrite new_decls_nd. cbn.
  set (Σf := nd #|tbl| vs ++ Σ1).
  have Hindf : forall k, lookup_minductive Σ k = lookup_minductive Σf k.
  { intros k. unfold Σf. rewrite nd_minductive; auto. }
  have Hcstf : forall kn b, declared_constant Σ kn {| cst_body := Some b |} ->
    exists b', declared_constant Σf kn {| cst_body := Some b' |} /\ lift_rel Σf b b'.
  { apply cst_declared. intros k c E. destruct (Hcst _ _ E) as (c' & E' & Hc).
    exists c'. split; [now apply nd_env_ext|]. eapply cst_rel_mono; tea. now apply nd_env_ext. }
  have Hrel : lift_rel Σf t t'.
  { apply Hr. apply tbl_ok_register; auto.
    apply Forall_forall. intros v' Hv%Hin. now eapply collect_values_liftable. }
  have Hsim := lift_rel_simulation Σ Σf Hindf Hcstf (tApp t u) v ev.
  unfold sim_goal in Hsim.
  destruct (Hsim (tApp t' u) (lift_rel_app _ _ _ _ _ Hrel (lift_rel_refl _ u))) as (v' & ev' & Hv).
  now exists v'.
Qed.
