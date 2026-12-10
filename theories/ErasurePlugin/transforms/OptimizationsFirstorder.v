(* Distributed under the terms of the MIT license. *)
(** The optimisations preserve first-order results. *)

From Stdlib Require Import Program ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Transform.
From MetaRocq.Template Require Import Ast Typing TemplateProgram.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.PCUIC Require PCUICTyping PCUICProgram.
From MetaRocq.Erasure Require Import EProgram EWellformed EFirstorder.
From MetaRocq.Erasure Require EAst EGlobalEnv EWcbvEval EImplementBox EImplementLazyForce.
From MetaRocq.Erasure.Optimizations Require EBetaCorrect.
From MetaRocq.Erasure.Optimizations Require Import EExtraFlags EInstanceSpecialize
  ECommonSubexpr ELboxOpts ELboxOptsWf ELiftConstants EOptimizationsFirstorder.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure ErasureCorrectness ErasureFirstorder.
From MetaRocq.ErasurePlugin.transforms Require Import Optimizations.
From MetaRocq.ErasurePlugin.transforms Require ImplementBox ImplementLazyForce RebuildWfEnv Unboxing.
From MetaRocq.Erasure Require EEnvMap EUnboxing.
From MetaRocq.ErasurePlugin Require ErasureOptimized.

From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnvImpl.

Import PCUICProgram Common.Transform.Transform.

#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

Set Default Goal Selector "!".

Section Triple.
  Context {env env' term term' value value' : Type}
    {eval : program env term -> value -> Prop}
    {eval' : program env' term' -> value' -> Prop}.

  Definition fo_triple (o : Transform.t env env' term term' value value' eval eval')
    (P : program env term -> value -> Prop)
    (Q : program env' term' -> value' -> Prop) : Prop :=
    forall p (pr : pre o p) v, eval p v -> P p v ->
      exists v', eval' (transform o p pr) v' /\ Q (transform o p pr) v'.

  Lemma fo_triple_conseq o (P P' : _ -> _ -> Prop) (Q Q' : _ -> _ -> Prop) :
    (forall p v, P' p v -> P p v) ->
    (forall p v, Q p v -> Q' p v) ->
    fo_triple o P Q -> fo_triple o P' Q'.
  Proof.
    intros HP HQ H p pr v ev Hp.
    destruct (H p pr v ev (HP _ _ Hp)) as [v' [ev' Hq]].
    exists v'; split; auto.
  Qed.

  Lemma fo_triple_obseq o (P : _ -> _ -> Prop) (Q : _ -> _ -> Prop) :
    (forall p (pr : pre o p) v v', eval p v -> P p v ->
       eval' (transform o p pr) v' -> obseq o p pr (transform o p pr) v v' ->
       Q (transform o p pr) v') ->
    fo_triple o P Q.
  Proof.
    intros H p pr v ev Hp.
    destruct (preservation o p v pr ev) as [v' [ev' Hobs]].
    exists v'; split; eauto.
  Qed.
End Triple.

Section TripleCompose.
  Context {env env' env'' term term' term'' value value' value'' : Type}
    {eval : program env term -> value -> Prop}
    {eval' : program env' term' -> value' -> Prop}
    {eval'' : program env'' term'' -> value'' -> Prop}.

  Lemma fo_triple_compose
    (o : Transform.t env env' term term' value value' eval eval')
    (o' : Transform.t env' env'' term' term'' value' value'' eval' eval'') hpp
    (P : _ -> _ -> Prop) (Q : _ -> _ -> Prop) (R : _ -> _ -> Prop) :
    fo_triple o P Q -> fo_triple o' Q R -> fo_triple (compose o o' hpp) P R.
  Proof.
    intros H H' p pr v ev Hp.
    destruct (H p pr v ev Hp) as [v' [ev' Hq]].
    cbn. unfold run, time.
    destruct (H' _ (hpp _ (correctness o p pr)) v' ev' Hq) as [v'' [ev'' Hr]].
    exists v''; split; auto.
  Qed.
End TripleCompose.

Lemma fo_triple_optional {env term : Type} {eval : program env term -> term -> Prop} b
  (o : Transform.t env env term term term term eval eval)
  (P : _ -> _ -> Prop) (Q : _ -> _ -> Prop) :
  (forall p v, P p v -> Q p v) ->
  fo_triple o P Q -> fo_triple (ETransform.optional_self_transform b o) P Q.
Proof.
  intros HPQ H. destruct b; cbn; auto.
  intros p pr v ev Hp. exists v; cbn; split; auto.
Qed.

Definition fo_result (w : EAst.term) (p : eprogram) (v : EAst.term) : Prop :=
  v = w /\ fo_block_value p.1 w.

Lemma fo_triple_collapse {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.self_transform _ _ (eval_eprogram wfl) (eval_eprogram wfl)) w :
  (forall p (pr : pre o p) v v', eval_eprogram wfl p v -> fo_block_value p.1 v ->
     eval_eprogram wfl (transform o p pr) v' ->
     obseq o p pr (transform o p pr) v v' ->
     v' = v /\ same_inductives p.1 (transform o p pr).1) ->
  fo_triple o (fo_result w) (fo_result w).
Proof.
  intros H. apply fo_triple_obseq.
  intros p pr v v' ev [-> Hfo] ev' Hobs.
  destruct (H p pr w v' ev Hfo ev' Hobs) as [-> Hsame].
  split; auto. now eapply fo_block_value_same_inductives.
Qed.

Section Passes.
  Variable w : EAst.term.

  Lemma fo_specialize_instances :
    fo_triple specialize_instances_rebuild_transformation (fo_result w) (fo_result w).
  Proof.
    eapply (fo_triple_compose _ _ _ _
      (fun p v => fo_result w (EEnvMap.GlobalContextMap.global_decls p.1, p.2) v)).
    - apply fo_triple_obseq. cbn. now intros [Σ t] pr v v' _ Hv _ <-.
    - apply fo_triple_obseq. intros p pr v v' _ [-> Hfo] _ Hobs.
      cbn in Hobs. unfold spec_rel in Hobs.
      have [-> hsame] : v' = w /\ same_inductives (EEnvMap.GlobalContextMap.global_decls p.1)
        (transform specialize_instances_env_transformation p pr).1.
      { destruct Hfo as [Hfo' _]. split; [now eapply firstorder_gchain|].
        exact (same_inductives_gchain _ _ _ _ Hobs). }
      split => //. now eapply fo_block_value_same_inductives.
  Qed.

  Lemma fo_cse efl wfl : fo_triple (cse_transformation efl wfl) (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. cbn. intros p pr v v' _ _ _ ->.
    split; auto. apply same_inductives_cse.
  Qed.

  Lemma fo_iota : fo_triple iota_transformation (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. intros p pr v v' ev [Hfo _] ev' _. split.
    - exact (iota_fo _ _ _ _ pr (correctness iota_transformation p pr) Hfo ev ev').
    - apply same_inductives_optimize_env.
  Qed.

  Lemma fo_case_id : fo_triple case_id_transformation (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. intros p pr v v' ev [Hfo _] ev' _. split.
    - exact (case_id_fo _ _ _ _ pr (correctness case_id_transformation p pr) Hfo ev ev').
    - apply same_inductives_optimize_env.
  Qed.

  Lemma fo_lbox_opts o : fo_triple (lbox_opts_transformation o) (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. intros p pr v v' ev [Hfo _] ev' _. split.
    - exact (lbox_opts_fo o _ _ _ _ pr (correctness (lbox_opts_transformation o) p pr) Hfo ev ev').
    - apply same_inductives_optimize_env.
  Qed.

  Lemma fo_lift_constants efl wfl :
    fo_triple (lift_constants_transformation efl wfl) (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. cbn. intros p pr v v' _ [Hfo _] [ev'] Hobs. split.
    - eapply firstorder_lift_rel; tea. now eapply EWcbvEval.eval_to_value.
    - now apply same_inductives_lift_program.
  Qed.

  Lemma fo_implement_box :
    fo_triple implement_box_transformation (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. cbn. intros p pr v v' _ [Hfo _] _ ->. split.
    - now eapply implement_box_tree.
    - apply same_inductives_implement_box.
  Qed.

  Lemma fo_implement_lazy_force :
    fo_triple implement_lazy_force_transformation (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. cbn. intros p pr v v' _ [Hfo _] _ ->. split.
    - now eapply implement_lazy_force_tree.
    - apply same_inductives_implement_lazy_force.
  Qed.
  Lemma fo_betared efl {hasapp : has_tApp} :
    fo_triple (EBetaCorrect.betared_transformation efl (hasapp := hasapp))
      (fo_result w) (fo_result w).
  Proof.
    apply fo_triple_collapse. cbn. intros p pr v v' _ [Hfo _] _ Hobs. split.
    - now eapply firstorder_Gv.
    - destruct (EBetaCorrect.betared_program_gstage (hasapp := hasapp) p pr)
        as [_ _ Hind _ _ _].
      apply same_inductives_eq. intros; symmetry; apply Hind.
  Qed.
End Passes.

Lemma optimize_transforms_fo_triple o w :
  fo_triple (optimize_transforms o) (fo_result w) (fo_result w).
Proof.
  unfold optimize_transforms.
  repeat match goal with
  | |- fo_triple (compose _ _ _) _ _ => eapply (fo_triple_compose _ _ _ _ (fo_result w))
  end;
  apply fo_triple_optional; auto.
  - apply fo_specialize_instances.
  - apply fo_cse.
  - apply fo_iota.
  - apply fo_case_id.
  - apply fo_lbox_opts.
  - apply fo_lift_constants.
  - apply fo_implement_box.
  - apply fo_implement_lazy_force.
Qed.

Theorem optimize_transforms_firstorder o p pr v :
  eval_eprogram extra_wcbv_flags p v ->
  fo_block_value p.1 v ->
  let p' := run (optimize_transforms o) p pr in
  eval_eprogram extra_wcbv_flags p' v /\ fo_block_value p'.1 v /\
  forall v', eval_eprogram extra_wcbv_flags p' v' -> v' = v.
Proof.
  intros ev Hfo p'.
  destruct (optimize_transforms_fo_triple o v p pr v ev (conj eq_refl Hfo))
    as [v' [ev' [-> Hfo']]].
  unfold p', run, time. split; [|split]; auto.
  intros v'' [ev'']. destruct ev' as [ev'].
  exact (EWcbvEval.eval_deterministic ev'' ev').
Qed.

Theorem erasure_pipeline_mapping_optimize_firstorder econf o (p : Ast.Env.program) m pr pr' i u
  args v (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ) :
  axiom_free p.1 ->
  ∥ empty_ext p.1 ;;; [] |- p.2 : mkApps (tInd i u) args ∥ ->
  firstorder_ind p.1 (firstorder_env p.1) i ->
  eval_template_program_mapping (m, p) v ->
  let p' := run (optimize_transforms o) (run (erasure_pipeline_mapping econf) (m, p) pr) pr' in
  let v' := compile_value_box_mapping m (trans_global_env p.1) (trans (trans_global_env p.1) v) in
  eval_eprogram extra_wcbv_flags p' v' /\ fo_block_value p'.1 v' /\
  forall v'', eval_eprogram extra_wcbv_flags p' v'' -> v'' = v'.
Proof.
  intros Hax Hty Hfoi ev p' v'.
  destruct (preservation (erasure_pipeline_mapping econf) (m, p) v pr ev) as [v1 [ev1 Hobs]].
  have [Hv1 [Hfo1 Hind1]] :=
    erasure_pipeline_mapping_firstorder econf p m pr i u args v v1 Normalisation Hax Hty Hfoi ev Hobs.
  subst v1.
  exact (optimize_transforms_firstorder o _ pr' _ ev1 (conj Hfo1 Hind1)).
Qed.

Definition fo_value (p : eprogram) (v : EAst.term) : Prop := fo_block_value p.1 v.

Definition fo_value_env (p : eprogram_env) (v : EAst.term) : Prop :=
  fo_block_value (EEnvMap.GlobalContextMap.global_decls p.1) v.

Lemma fo_result_value w p v : fo_result w p v -> fo_value p v.
Proof. now intros [-> H]. Qed.

Lemma fo_triple_value {eval eval' : eprogram -> EAst.term -> Prop}
  (o : Transform.t _ _ _ _ _ _ eval eval') :
  (forall w, fo_triple o (fo_result w) (fo_result w)) -> fo_triple o fo_value fo_value.
Proof.
  intros H p pr v ev Hv.
  destruct (H v p pr v ev (conj eq_refl Hv)) as [v' [ev' [-> Hv']]].
  now exists v.
Qed.

Lemma fo_triple_optional_off {env term : Type} {eval : program env term -> term -> Prop} b
  (o : Transform.t env env term term term term eval eval) (P : _ -> _ -> Prop) :
  b = false -> fo_triple (ETransform.optional_self_transform b o) P P.
Proof. intros ->. intros p pr v ev Hp. now exists v. Qed.

Lemma unbox_fo_ind_value Σw Σ t :
  firstorder_ind_value Σw t -> firstorder_ind_value Σw (unbox_fo Σ t).
Proof.
  revert t. apply: firstorder_ind_value_rect => ind c args hco _ IH.
  have hmap : firstorder_ind_value Σw (EAst.tConstruct ind c (map (unbox_fo Σ) args)).
  { constructor => //. clear -IH. induction IH; cbn; constructor; auto. }
  cbn. destruct is_unboxable_ctor => //. destruct args as [|a [|]] => //.
  inversion IH; subst; assumption.
Qed.

Lemma same_inductives_unbox_env (Σ : EEnvMap.GlobalContextMap.t) :
  same_inductives (EEnvMap.GlobalContextMap.global_decls Σ) (EUnboxing.unbox_env Σ).
Proof. intros kn m E. rewrite EUnboxing.lookup_minductive_unbox E. now destruct m. Qed.

Lemma fo_rebuild_wf_env {wfl : EWcbvEval.WcbvFlags} {efl : EEnvFlags} b b' :
  fo_triple (RebuildWfEnv.rebuild_wf_env_transform (fl := wfl) (efl := efl) b b')
    fo_value fo_value_env.
Proof. apply fo_triple_obseq. cbn. now intros p pr v v' _ Hv _ <-. Qed.

Lemma fo_unbox efl wfl ha hc hp hl hcp hcb :
  fo_triple (@Unboxing.unbox_transformation efl wfl ha hc hp hl hcp hcb)
    fo_value_env fo_value.
Proof.
  apply fo_triple_obseq. cbn. intros p pr v v' _ [Hfo [Hind]] _ ->.
  rewrite (ErasureFirstorder.unbox_tree p.1 _ v Hfo).
  apply fo_block_value_same_inductives with (EEnvMap.GlobalContextMap.global_decls p.1).
  - apply same_inductives_unbox_env.
  - split; [now apply unbox_fo_tree|]. sq. now apply unbox_fo_ind_value.
Qed.

(** Needs inductive extraction off; without unboxing the value is unchanged. *)
Lemma optional_unsafe_transforms_fo_value econf :
  inductives_extraction (enable_unsafe econf) = false ->
  fo_triple (optional_unsafe_transforms econf) fo_value fo_value.
Proof.
  intros hext. unfold optional_unsafe_transforms.
  eapply (fo_triple_compose _ _ _ _ fo_value); [eapply (fo_triple_compose _ _ _ _ fo_value)|].
  - apply fo_triple_optional; auto.
    eapply (fo_triple_compose _ _ _ _ fo_value_env); [apply fo_rebuild_wf_env|apply fo_unbox].
  - now apply fo_triple_optional_off.
  - apply fo_triple_optional; auto.
    apply fo_triple_value => w.
    eapply (fo_triple_compose _ _ _ _ (fo_result w)); apply fo_betared.
Qed.

Lemma optional_unsafe_transforms_fo_result econf w :
  unboxing (enable_unsafe econf) = false ->
  inductives_extraction (enable_unsafe econf) = false ->
  fo_triple (optional_unsafe_transforms econf) (fo_result w) (fo_result w).
Proof.
  intros hunb hext. unfold optional_unsafe_transforms.
  eapply (fo_triple_compose _ _ _ _ (fo_result w));
    [eapply (fo_triple_compose _ _ _ _ (fo_result w))|].
  - now apply fo_triple_optional_off.
  - now apply fo_triple_optional_off.
  - apply fo_triple_optional; auto.
    eapply (fo_triple_compose _ _ _ _ (fo_result w)); apply fo_betared.
Qed.

Lemma erasure_pipeline_mapping_fo_triple econf (p : Ast.Env.program) m i u args v
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ) :
  axiom_free p.1 ->
  ∥ empty_ext p.1 ;;; [] |- p.2 : mkApps (tInd i u) args ∥ ->
  firstorder_ind p.1 (firstorder_env p.1) i ->
  fo_triple (erasure_pipeline_mapping econf) (fun q v0 => q = (m, p) /\ v0 = v)
    (fo_result (compile_value_box_mapping m (trans_global_env p.1) (trans (trans_global_env p.1) v))).
Proof.
  intros Hax Hty Hfoi. apply fo_triple_obseq.
  intros q pr v0 v1 ev [-> ->] _ Hobs.
  have [-> [Hfo Hind]] :=
    erasure_pipeline_mapping_firstorder econf p m pr i u args v v1 Normalisation Hax Hty Hfoi ev Hobs.
  now split.
Qed.

Theorem run_erase_program_untyped_firstorder econf (p : Ast.Env.program) m pr i u args v
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ) :
  inductives_extraction (enable_unsafe econf) = false ->
  axiom_free p.1 ->
  ∥ empty_ext p.1 ;;; [] |- p.2 : mkApps (tInd i u) args ∥ ->
  firstorder_ind p.1 (firstorder_env p.1) i ->
  eval_template_program_mapping (m, p) v ->
  let p' := run_erase_program_untyped econf (m, p) pr in
  exists v', eval_eprogram final_wcbv_flags p' v' /\ fo_block_value p'.1 v' /\
    (forall v'', eval_eprogram final_wcbv_flags p' v'' -> v'' = v') /\
    (unboxing (enable_unsafe econf) = false ->
      v' = compile_value_box_mapping m (trans_global_env p.1) (trans (trans_global_env p.1) v)).
Proof.
  intros Hext Hax Hty Hfoi ev p'.
  have Herase := erasure_pipeline_mapping_fo_triple econf p m i u args v Normalisation Hax Hty Hfoi.
  set (w := compile_value_box_mapping _ _ _) in *.
  unfold p', run_erase_program_untyped. clear p'. unfold run, time.
  match goal with |- context [transform (compose ?A ?B ?h1) _ ?pr] =>
    set (o' := compose A B h1) end.
  have Hval : fo_triple o' (fun q v0 => q = (m, p) /\ v0 = v) fo_value.
  { eapply fo_triple_compose.
    - eapply fo_triple_conseq; [| |exact Herase]; [now auto|apply fo_result_value].
    - now apply optional_unsafe_transforms_fo_value. }
  destruct (Hval (m, p) pr v ev (conj eq_refl eq_refl)) as [v' [ev' Hv']].
  exists v'. split; [exact ev'|]. split; [exact Hv'|]. split.
  - intros v'' [ev'']. destruct ev' as [ev']. exact (EWcbvEval.eval_deterministic ev'' ev').
  - intros hunb.
    have Hres : fo_triple o' (fun q v0 => q = (m, p) /\ v0 = v) (fo_result w).
    { eapply fo_triple_compose.
      - exact Herase.
      - now apply optional_unsafe_transforms_fo_result. }
    destruct (Hres (m, p) pr v ev (conj eq_refl eq_refl)) as [v'' [[ev''] [-> _]]].
    destruct ev' as [ev']. exact (EWcbvEval.eval_deterministic ev' ev'').
Qed.

Theorem run_erase_program_optimized_untyped_firstorder econf o (p : Ast.Env.program) m pr i u args v
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ) :
  inductives_extraction (enable_unsafe econf) = false ->
  axiom_free p.1 ->
  ∥ empty_ext p.1 ;;; [] |- p.2 : mkApps (tInd i u) args ∥ ->
  firstorder_ind p.1 (firstorder_env p.1) i ->
  eval_template_program_mapping (m, p) v ->
  let p' := ErasureOptimized.run_erase_program_optimized_untyped econf o (m, p) pr in
  exists v', eval_eprogram extra_wcbv_flags p' v' /\ fo_block_value p'.1 v' /\
    (forall v'', eval_eprogram extra_wcbv_flags p' v'' -> v'' = v') /\
    (unboxing (enable_unsafe econf) = false ->
      v' = compile_value_box_mapping m (trans_global_env p.1) (trans (trans_global_env p.1) v)).
Proof.
  intros Hext Hax Hty Hfoi ev p'.
  have Herase := erasure_pipeline_mapping_fo_triple econf p m i u args v Normalisation Hax Hty Hfoi.
  set (w := compile_value_box_mapping _ _ _) in *.
  unfold p', ErasureOptimized.run_erase_program_optimized_untyped. clear p'. unfold run, time.
  match goal with |- context [transform (compose (compose ?A ?B ?h1) ?C ?h2) _ ?pr] =>
    set (o' := compose (compose A B h1) C h2) end.
  have Hval : fo_triple o' (fun q v0 => q = (m, p) /\ v0 = v) fo_value.
  { eapply fo_triple_compose; [eapply fo_triple_compose|].
    - eapply fo_triple_conseq; [| |exact Herase]; [now auto|apply fo_result_value].
    - now apply optional_unsafe_transforms_fo_value.
    - apply fo_triple_value => w'. apply optimize_transforms_fo_triple. }
  destruct (Hval (m, p) pr v ev (conj eq_refl eq_refl)) as [v' [ev' Hv']].
  exists v'. split; [exact ev'|]. split; [exact Hv'|]. split.
  - intros v'' [ev'']. destruct ev' as [ev']. exact (EWcbvEval.eval_deterministic ev'' ev').
  - intros hunb.
    have Hres : fo_triple o' (fun q v0 => q = (m, p) /\ v0 = v) (fo_result w).
    { eapply fo_triple_compose; [eapply fo_triple_compose|].
      - exact Herase.
      - now apply optional_unsafe_transforms_fo_result.
      - apply optimize_transforms_fo_triple. }
    destruct (Hres (m, p) pr v ev (conj eq_refl eq_refl)) as [v'' [[ev''] [-> _]]].
    destruct ev' as [ev']. exact (EWcbvEval.eval_deterministic ev' ev'').
Qed.

Theorem run_erase_program_optimized_firstorder econf o (p : Ast.Env.program) m pr i u args v
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ) :
  enable_typed_erasure econf = false ->
  inductives_extraction (enable_unsafe econf) = false ->
  axiom_free p.1 ->
  ∥ empty_ext p.1 ;;; [] |- p.2 : mkApps (tInd i u) args ∥ ->
  firstorder_ind p.1 (firstorder_env p.1) i ->
  eval_template_program_mapping (m, p) v ->
  let p' := ErasureOptimized.run_erase_program_optimized econf o (m, p) pr in
  exists v', eval_eprogram extra_wcbv_flags p' v' /\ fo_block_value p'.1 v' /\
    (forall v'', eval_eprogram extra_wcbv_flags p' v'' -> v'' = v') /\
    (unboxing (enable_unsafe econf) = false ->
      v' = compile_value_box_mapping m (trans_global_env p.1) (trans (trans_global_env p.1) v)).
Proof.
  intros Htyped. revert pr.
  unfold ErasureOptimized.run_erase_program_optimized, run_erase_program_pre.
  rewrite Htyped. intros pr.
  exact (run_erase_program_optimized_untyped_firstorder econf o p m pr i u args v Normalisation).
Qed.
