(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Transform.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC Require PCUICTyping PCUICFirstorder PCUICFirstorderGen PCUICExpandLets
  PCUICExpandLetsCorrectness PCUICClassification PCUICWcbvEval PCUICProgram PCUICSN.
From MetaRocq.Erasure Require EAst EAstUtils EGlobalEnv EWcbvEval EWellformed EWcbvEvalNamed
  EConstructorsAsBlocks ERemoveParams EFirstorder EArities ErasureProperties Extract
  EEtaExpand EEtaExpandSim EEtaExpandedFix EProgram.
From MetaRocq.Erasure Require ErasureCorrectness ErasureFunction ErasureFunctionProperties.
From MetaRocq.Erasure Require Import EEnvMap.
From MetaRocq.Template Require Ast Typing TemplateProgram TypingWf.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC TemplateToPCUICCorrectness
  TemplateToPCUICWcbvEval PCUICTransform.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure ErasureCorrectness Readback
  ErasureFirstorder.
Import MetaRocq.Common.Transform.Transform.
Import PCUICFirstorderGen PCUICProgram.

#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

(** The untyped erasure pipeline on first-order values of parameterised inductive types. *)

  Lemma firstorder_value_gen_trans (Σ : global_env) v :
    PCUICTyping.wf Σ -> firstorder_value_gen Σ v ->
    firstorder_value_gen (PCUICExpandLets.trans_global_env Σ) (PCUICExpandLets.trans v).
  Proof.
    intros wfΣ. move: v. apply: firstorder_value_gen_inds.
    intros i n ui args mdecl idecl cdecl hd hlen _ IH hp hfin.
    rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
    econstructor.
    - exact (PCUICExpandLetsCorrectness.trans_declared_constructor Σ _ _ _ _ hd).
    - cbn. rewrite length_map context_assumptions_smash_context /= hlen.
      now rewrite PCUICExpandLetsCorrectness.context_assumptions_map.
    - cbn. rewrite -map_skipn. now apply Forall_map.
    - now apply isPropositional_trans.
    - exact hfin.
  Qed.

  Lemma compile_value_box_trans_gen (Σ : global_env_ext) v :
    PCUICTyping.wf Σ -> firstorder_value_gen Σ v ->
    compile_value_box (PCUICExpandLets.trans_global_env Σ.1)
      (PCUICExpandLets.trans v) [] =
    compile_value_box (PCUICExpandLets.trans_global_env Σ.1) v [].
  Proof.
    intros wfΣ. move: v. apply: firstorder_value_gen_inds.
    intros i n ui args mdecl idecl cdecl hd _ _ IH _ _.
    have hnp : pcuic_lookup_inductive_pars
      (PCUICExpandLets.trans_global_env Σ.1) i = Some (ind_npars mdecl).
    { have := pcuic_lookup_inductive_pars_declared Σ i n mdecl idecl cdecl
        wfΣ hd.
      rewrite /pcuic_lookup_inductive_pars
        PCUICExpandLetsCorrectness.trans_lookup.
      destruct PCUICAst.PCUICEnvironment.lookup_env as [[]|] => //=. }
    rewrite PCUICExpandLetsCorrectness.trans_mkApps /=
      !(compile_value_box_mkApps hnp) !app_nil_r.
    f_equal. rewrite map_map !skipn_map.
    eapply map_ext_Forall, Forall_impl; tea. now intros x.
  Qed.

Lemma erases_firstorder_value_gen (Σ : global_env_ext) (Σer : GlobalContextMap.t) v :
  PCUICTyping.wf_ext Σ -> firstorder_value_gen Σ v ->
  erase_preserves_inductives Σ Σer ->
  forall w, Extract.erases Σ [] v w ->
  EWellformed.wellformed (efl := EWellformed.all_env_flags) Σer 0 w ->
  [/\ EFirstorder.firstorder_evalue Σer w,
    ERemoveParams.compile_evalue_box_strip Σer w [] =
      compile_value_box Σ v [] &
    ∥ EFirstorder.firstorder_ind_value Σer
        (compile_value_box Σ v []) ∥].
Proof.
  intros wf fo hpres. move: v fo.
  apply: firstorder_value_gen_inds.
  intros i n ui args mdecl idecl cdecl hd hlen0 _ IH hp hf w hw hwf.
  apply ErasureProperties.erases_mkApps_inv in hw
    as [(L1 & L2 & L2' & -> & [ise] & _ & _ & _)|(f' & L' & -> & hf' & hL)].
  { exfalso. eapply EArities.isErasable_Propositional in ise => //.
    now rewrite ise in hp. }
  depelim hf'.
  2:{ exfalso. eapply (EArities.isErasable_Propositional (args := [])) in X
        => //. now rewrite X in hp. }
  rewrite (EWellformed.wellformed_mkApps (Σ := Σer)) // in hwf.
  move/andP: hwf => [hwc hwL]. cbn in hwc.
  destruct EGlobalEnv.lookup_constructor as [[[mdecl' idecl'] cdecl']|]
    eqn:hl => //.
  have hpa : EGlobalEnv.lookup_constructor_pars_args Σer i n =
    Some (EAst.ind_npars mdecl', EAst.cstr_nargs cdecl').
  { now rewrite /EGlobalEnv.lookup_constructor_pars_args hl. }
  have [enp ena] := pres_inductives_lookup Σ Σer i n mdecl idecl cdecl
    wf.1 hpres hd _ _ hpa.
  rewrite enp ena in hpa.
  have hlen : #|args| = ind_npars mdecl + cstr_arity cdecl.
  { rewrite hlen0. f_equal.
    exact (@MetaRocq.Erasure.ErasureCorrectness.declared_constructor_arity _
      Σ.1 (i, n) mdecl idecl cdecl wf.1 hd). }
  have hlen' := Forall2_length hL.
  have hnp := pcuic_lookup_inductive_pars_declared Σ i n mdecl idecl cdecl
    wf.1 hd.
  rewrite (compile_value_box_mkApps hnp) app_nil_r.
  have hnp' : GlobalContextMap.lookup_inductive_pars Σer
    (Kernames.inductive_mind i) = Some (ind_npars mdecl).
  { rewrite GlobalContextMap.lookup_inductive_pars_spec.
    now eapply lookup_constructor_pars_args_lookup_inductive_pars. }
  rewrite (ERemoveParams.compile_evalue_box_strip_mkApps hnp') app_nil_r.
  eapply (Forall2_skipn _ _ _ _ _ (ind_npars mdecl)) in hL.
  have hwL' : forallb
    (EWellformed.wellformed (efl := EWellformed.all_env_flags) Σer 0)
    (skipn (ind_npars mdecl) L').
  { rewrite -(firstn_skipn (ind_npars mdecl) L') forallb_app in hwL.
    now move/andP: hwL => []. }
  rewrite !skipn_map.
  have IH' : Forall2 (fun a w => [/\ EFirstorder.firstorder_evalue Σer w,
      ERemoveParams.compile_evalue_box_strip Σer w [] =
        compile_value_box Σ a [] &
      ∥ EFirstorder.firstorder_ind_value Σer
        (compile_value_box Σ a []) ∥])
    (skipn (ind_npars mdecl) args) (skipn (ind_npars mdecl) L').
  { clear -IH hL hwL'. move: IH hwL'. induction hL; constructor.
    - depelim IH. move/andP: hwL' => [hx _]. now apply H0.
    - depelim IH. move/andP: hwL' => [_ hl]. now apply IHhL. }
  clear IH hL hwL hwL'.
  split.
  - econstructor; tea; [|lia].
    clear -IH'. induction IH'; constructor; [now destruct H|exact IHIH'].
  - f_equal. clear -IH'.
    induction IH' as [|a w l l' [_ e _] _ IHl]; cbn [map] => //.
    f_equal; [exact e|exact IHl].
  - enough (∥ All (fun a => EFirstorder.firstorder_ind_value Σer
      (Basics.flip (compile_value_box Σ) [] a))
      (skipn (ind_npars mdecl) args) ∥) as [hall].
    { constructor. constructor; [|now eapply All_map].
      rewrite /EGlobalEnv.is_coind /EGlobalEnv.lookup_inductive_kind
        /EGlobalEnv.lookup_minductive.
      move: hl. rewrite /EGlobalEnv.lookup_constructor
        /EGlobalEnv.lookup_inductive /EGlobalEnv.lookup_minductive.
      destruct EGlobalEnv.lookup_env as [[|mdecl'']|] eqn:hle => //=.
      intros _.
      destruct hd as [[hm _] _].
      unshelve eapply PCUICTyping.declared_minductive_to_gen in hm.
      3:exact wf.1.
      rewrite /PCUICAst.declared_minductive_gen in hm.
      rewrite (hpres _ _ _ hle hm) /=.
      now destruct ind_finite. }
    clear -IH'. induction IH'; [constructor; constructor|].
    destruct H as [_ _ [h]]. destruct IHIH' as [hl].
    constructor. now constructor.
Qed.

Section PipelineLboxEta.
  Import PCUICProgram.

  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable t : term.
  Variable v : term.
  Variable Heval : ∥ PCUICWcbvEval.eval Σ t v ∥.
  Variable fov : firstorder_value_gen Σ v.
  Variable econf : erasure_configuration.

  Let v_t := compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].

  Theorem verified_lbox_eta_erasure_pipeline_firstorder_gen pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v_t ∥ /\
    EFirstorder.firstorder_evalue_block p.1 v_t /\ ∥ EFirstorder.firstorder_ind_value p.1 v_t ∥.
  Proof.
    cbn zeta.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, t) pr)
      as [pr1 [pr2 [pr3 ->]]].
    have [v1 [ev1 e1]] := preservation
      (PCUICTransform.pcuic_expand_lets_transform_noeta _) (Σ, t) v pr Heval.
    cbn [transform obseq PCUICTransform.pcuic_expand_lets_transform_noeta]
      in ev1, e1.
    subst v1.
    have [w [ev2 hw]] := preservation erase_transform_noeta _ _ pr1 ev1.
    cbn [obseq erase_transform_noeta] in hw.
    have hwf := correctness erase_transform_noeta _ pr1.
    have hpres := erase_transform_noeta_preserves_inductives _ pr1.
    pose proof (proj1 pr1) as [[wfe _]].
    have fo' : firstorder_value_gen
      (PCUICExpandLets.expand_lets_program (Σ, t)).1 (PCUICExpandLets.trans v) :=
      firstorder_value_gen_trans Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    have ecv : compile_value_box
      (PCUICExpandLets.expand_lets_program (Σ, t)).1
      (PCUICExpandLets.trans v) [] = v_t :=
      compile_value_box_trans_gen Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    move: pr2 pr3 ev2 hwf hpres.
    generalize (transform erase_transform_noeta
      (PCUICExpandLets.expand_lets_program (Σ, t)) pr1).
    intros [Σer te] pr2 pr3 ev2 hwf hpres.
    destruct hwf as [[wfg wft] _ _].
    cbn [fst snd] in *.
    have [ev2'] := ev2.
    have hww := EWcbvEval.eval_wellformed (efl := EWellformed.all_env_flags)
      Σer eq_refl wfg te w wft ev2'.
    have [fow ecomp [foi]] :=
      erases_firstorder_value_gen _ Σer _ wfe fo' hpres w hw hww.
    rewrite ecv in ecomp foi.
    have hpost3 := correctness lambdabox_eta_expand_transform (Σer, te) pr2.
    have [w3 [ev3 [[rel _] [val3]]]] :=
      preservation lambdabox_eta_expand_transform (Σer, te) w pr2 ev2.
    have [v' [ev4 obs]] :=
      preservation (verified_lambdabox_pipeline econf) _ _ pr3 ev3.
    cbn [fst] in rel, val3.
    have [fow3 ecomp3] := fo_eta_value_strip Σer _ w fow w3 rel val3.
    set (P3 := transform lambdabox_eta_expand_transform (Σer, te) pr2) in *.
    have fow3' : EFirstorder.firstorder_evalue P3.1 w3 :=
      firstorder_evalue_eta_env_gen Σer Σer w3 fow3.
    have e3 : EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip P3.1 w3) [] = v_t.
    { rewrite compile_evalue_strip //.
      rewrite (compile_evalue_box_strip_ext P3.1 Σer) ?ecomp3 //.
      intros kn. exact (lookup_inductive_pars_eta_expand_env Σer _ kn). }
    have [foi3] : ∥ EFirstorder.firstorder_ind_value P3.1
      (EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 w3) []) ∥.
    { rewrite e3. apply (EFirstorder.firstorder_ind_value_is_coind Σer); [|now constructor].
      intros kn. exact (is_coind_eta_expand_env Σer kn). }
    destruct hpost3 as [[wfg3 wft3] [expg3 expt3]].
    have [ev3'] := ev3.
    have wfw3 := EWcbvEval.eval_wellformed (efl := EWellformed.all_env_flags)
      P3.1 eq_refl wfg3 P3.2 w3 wft3 ev3'.
    have expw3 : EEtaExpandedFix.expanded P3.1 [] w3.
    { eapply EEtaExpandedFix.isEtaExp_expanded.
      eapply (EEtaExpandedFix.eval_etaexp (fl := EWcbvEval.default_wcbv_flags) (efl := EWellformed.all_env_flags)
        (wcon := eq_refl)); tea.
      - now eapply EEtaExpandedFix.expanded_global_env_isEtaExp_env.
      - now eapply EEtaExpandedFix.expanded_isEtaExp. }
    have prw : pre (verified_lambdabox_pipeline econf) (P3.1, w3).
    { split; split; cbn; tea. }
    have hv' : (transform (verified_lambdabox_pipeline econf) (P3.1, w3) prw).2 = v'.
    { eapply obseq_lambdabox_firstorder; [|exact obs|exact fow3'|exact foi3|exact foi3].
      cbn. intros kn d h; exact h. }
    have ev' : v' = v_t.
    { rewrite -hv' (transform_lambda_box_firstorder P3.1 econf w3 prw fow3' foi3).
      exact e3. }
    rewrite ev' in hv' ev4.
    have eenv := verified_lambdabox_pipeline_env_irrel econf (P3.1, w3) P3 prw pr3 eq_refl.
    destruct (transform_lambda_box_fo_evalue_block (P3.1, w3) econf prw fow3' foi3)
      as [blk [foiv]].
    move: blk foiv. cbn zeta. rewrite hv' eenv. move=> blk foiv.
    split; [exact ev4|split; [exact blk|exact (sq foiv)]].
  Qed.

  Lemma compile_value_box_expand_lets_env :
    v_t = compile_value_box Σ v [].
  Proof.
    apply compile_value_box_ext => ind.
    apply pcuic_lookup_inductive_pars_expand_lets.
  Qed.
End PipelineLboxEta.

Lemma firstorder_value_gen_eval (Σ : global_env_ext) t v T :
  PCUICTyping.wf_ext Σ ->
  PCUICTyping.typing Σ [] t T -> PCUICWcbvEval.eval Σ t v -> fo_type_inst Σ T ->
  firstorder_value_gen Σ v.
Proof.
  intros wf ty ev fo.
  eapply (firstorder_value_gen_spec (wfΣ := wf.1) v T); tea.
  - eapply (PCUICClassification.subject_reduction_eval (wfΣ := wf.1)); tea.
  - now eapply PCUICWcbvEval.eval_to_value.
Qed.

Section PipelineLboxEtaTyped.
  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable t T : term.
  Variable typing : PCUICTyping.typing Σ [] t T.
  Variable foT : fo_type_inst Σ T.
  Variable v : term.
  Variable Heval : ∥ PCUICWcbvEval.eval Σ t v ∥.
  Variable econf : erasure_configuration.

  Corollary verified_lbox_eta_erasure_pipeline_fo_type pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    let v_t := compile_value_box Σ v [] in
    ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v_t ∥ /\
    EFirstorder.firstorder_evalue_block p.1 v_t /\
    ∥ EFirstorder.firstorder_ind_value p.1 v_t ∥.
  Proof.
    have fov : firstorder_value_gen Σ v.
    { destruct Heval as [ev]. exact (firstorder_value_gen_eval Σ t v T HΣ typing ev foT). }
    cbn zeta. rewrite -(compile_value_box_expand_lets_env Σ v).
    exact (verified_lbox_eta_erasure_pipeline_firstorder_gen Σ HΣ t v Heval fov econf pr).
  Qed.
End PipelineLboxEtaTyped.

Theorem verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen (Σ : global_env_ext_map)
  (HΣ : PCUICTyping.wf_ext Σ) (t v : term)
  (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥) (fov : firstorder_value_gen Σ v) econf pr :
  let p := transform (verified_lbox_eta_erasure_pipeline_mapping econf) ([], (Σ, t)) pr in
  let v_t := compile_value_box Σ v [] in
  ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v_t ∥ /\
  EFirstorder.firstorder_evalue_block p.1 v_t /\
  ∥ EFirstorder.firstorder_ind_value p.1 v_t ∥.
Proof.
  cbn zeta.
  rewrite (verified_lbox_eta_erasure_pipeline_mapping_transform econf Σ t pr (proj2 pr)).
  rewrite -(compile_value_box_expand_lets_env Σ v).
  exact (verified_lbox_eta_erasure_pipeline_firstorder_gen Σ HΣ t v Heval fov econf _).
Qed.

Theorem erasure_pipeline_mapping_firstorder_gen econf (p : Ast.Env.program) pr v :
  let Σ1 := TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1) in
  eval_template_program_mapping ([], p) v ->
  firstorder_value_gen Σ1 (TemplateToPCUIC.trans Σ1 v) ->
  let P := run (erasure_pipeline_mapping econf) ([], p) pr in
  let v_t := compile_value_box (TemplateToPCUIC.trans_global_env p.1)
    (TemplateToPCUIC.trans (TemplateToPCUIC.trans_global_env p.1) v) [] in
  ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) P.1 P.2 v_t ∥ /\
  EFirstorder.firstorder_evalue_block P.1 v_t /\
  ∥ EFirstorder.firstorder_ind_value P.1 v_t ∥.
Proof.
  intros Σ1 hev fov.
  have hpost := correctness untyped_pre_erasure_pipeline_mapping ([], p) pr.
  have [[wfp [T0 hT0]]] : ∥ TemplateProgram.wt_template_program p ∥ := proj1 (proj2 pr).
  have wfp1 : Typing.wf p.1 by apply wfp.
  destruct hpost as [_ [[[wfΣ1 _]] _]].
  destruct hev as [hev].
  have [hwft _] := TypingWf.typing_wf (Ast.Env.empty_ext p.1) wfp1 _ _ _ hT0.
  have hev0 := TemplateToPCUICWcbvEval.trans_wcbvEval (wfΣ := wfp1) _ _ wfΣ1.1 hwft hev.
  exact (verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen Σ1 wfΣ1 _ _
    (sq hev0) fov econf _).
Qed.


Lemma eta_firstorder_evalue_strip (Σ : GlobalContextMap.t) v :
  EFirstorder.firstorder_evalue Σ v ->
  EFirstorder.firstorder_evalue Σ (EEtaExpand.eta Σ [] 0 v) /\
  ERemoveParams.compile_evalue_box_strip Σ (EEtaExpand.eta Σ [] 0 v) [] =
    ERemoveParams.compile_evalue_box_strip Σ v [].
Proof.
  move: v. apply: EFirstorder.firstorder_evalue_elim.
  intros i n args npars nargs hl _ IH hlen.
  rewrite EEtaExpand.eta_mkApps.
  { cbn [EEtaExpand.spine_missing]. rewrite hl. lia. }
  have -> : EEtaExpand.eta Σ [] (#|args| + 0) (EAst.tConstruct i n []) = EAst.tConstruct i n [].
  { cbn [EEtaExpand.eta map]. rewrite hl.
    destruct (Nat.ltb_spec (#|args| + 0) (npars + nargs)); [lia|reflexivity]. }
  have hpars : GlobalContextMap.lookup_inductive_pars Σ (Kernames.inductive_mind i) = Some npars.
  { rewrite GlobalContextMap.lookup_inductive_pars_spec.
    now eapply lookup_constructor_pars_args_lookup_inductive_pars. }
  split.
  - econstructor; tea; [|now rewrite length_map].
    rewrite skipn_map. eapply Forall_map, Forall_impl; tea. now intros x [].
  - rewrite !(ERemoveParams.compile_evalue_box_strip_mkApps hpars) !app_nil_r !skipn_map map_map.
    f_equal. eapply map_ext_Forall, Forall_impl; tea. intros x [_ e]. now rewrite /Basics.flip e.
Qed.

Lemma erase_transform_noeta_erases (p : pcuic_program) pr :
  Extract.erases p.1 [] p.2 (transform erase_transform_noeta p pr).2.
Proof.
  destruct p as [Σ t]. move: pr. cbn.
  unfold erase_program, erase_pcuic_program; cbn -[ErasureFunction.erase PCUICWfEnv.abstract_make_wf_env_ext].
  intros pr.
  match goal with
  | |- Extract.erases _ _ _ (ErasureFunction.erase ?X_type ?X ?Γ ?t ?wt) =>
    eapply (ErasureFunction.erases_erase (X_type := X_type) (X := X) wt)
  end.
  reflexivity.
Qed.

Section PipelineLboxEtaSyntactic.
  Import PCUICProgram.

  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable v : term.
  Variable fov : firstorder_value_gen Σ v.
  Variable econf : erasure_configuration.

  Theorem verified_lbox_eta_erasure_pipeline_firstorder_gen_value pr :
    (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr).2 =
    compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].
  Proof.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, v) pr)
      as [pr1 [pr2 [pr3 ->]]].
    have herase := erase_transform_noeta_erases _ pr1.
    have hwf := correctness erase_transform_noeta _ pr1.
    have hpres := erase_transform_noeta_preserves_inductives _ pr1.
    pose proof (proj1 pr1) as [[wfe _]].
    have fo' : firstorder_value_gen
      (PCUICExpandLets.expand_lets_program (Σ, v)).1 (PCUICExpandLets.trans v) :=
      firstorder_value_gen_trans Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    have ecv : compile_value_box
      (PCUICExpandLets.expand_lets_program (Σ, v)).1
      (PCUICExpandLets.trans v) [] = compile_value_box (PCUICExpandLets.trans_global_env Σ) v [] :=
      compile_value_box_trans_gen Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    move: pr2 pr3 herase hwf hpres.
    generalize (transform erase_transform_noeta
      (PCUICExpandLets.expand_lets_program (Σ, v)) pr1).
    intros [Σer te] pr2 pr3 herase hwf hpres.
    destruct hwf as [[wfg wft] _ _].
    cbn [fst snd] in *.
    have [fow ecomp [foi]] :=
      erases_firstorder_value_gen _ Σer _ wfe fo' hpres te herase wft.
    rewrite ecv in ecomp foi.
    set (P3 := transform lambdabox_eta_expand_transform (Σer, te) pr2) in *.
    have eP3 : P3.2 = EEtaExpand.eta Σer [] 0 te := eq_refl.
    have [fow3 ecomp3] := eta_firstorder_evalue_strip Σer te fow.
    rewrite -eP3 in fow3 ecomp3.
    have fow3' : EFirstorder.firstorder_evalue P3.1 P3.2 :=
      firstorder_evalue_eta_env_gen Σer Σer _ fow3.
    have e3 : EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 P3.2) [] =
      compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].
    { rewrite compile_evalue_strip //.
      rewrite (compile_evalue_box_strip_ext P3.1 Σer) ?ecomp3 //.
      intros kn. exact (lookup_inductive_pars_eta_expand_env Σer _ kn). }
    have [foi3] : ∥ EFirstorder.firstorder_ind_value P3.1
      (EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 P3.2) []) ∥.
    { rewrite e3. apply (EFirstorder.firstorder_ind_value_is_coind Σer); [|now constructor].
      intros kn. exact (is_coind_eta_expand_env Σer kn). }
    move: pr3. rewrite (surjective_pairing P3) => pr3.
    rewrite (transform_lambda_box_firstorder P3.1 econf P3.2 pr3 fow3' foi3). exact e3.
  Qed.
End PipelineLboxEtaSyntactic.
