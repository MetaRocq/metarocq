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
    PCUICTyping.wf Σ -> firstorder_value_nopf Σ v ->
    firstorder_value_nopf (PCUICExpandLets.trans_global_env Σ) (PCUICExpandLets.trans v).
  Proof.
    intros wfΣ. move: v. apply: firstorder_value_nopf_inds.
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
    PCUICTyping.wf Σ -> firstorder_value_nopf Σ v ->
    compile_value_box (PCUICExpandLets.trans_global_env Σ.1)
      (PCUICExpandLets.trans v) [] =
    compile_value_box (PCUICExpandLets.trans_global_env Σ.1) v [].
  Proof.
    intros wfΣ. move: v. apply: firstorder_value_nopf_inds.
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
  PCUICTyping.wf_ext Σ -> firstorder_value_nopf Σ v ->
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
  apply: firstorder_value_nopf_inds.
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
  Variable fov : firstorder_value_nopf Σ v.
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
    have fo' : firstorder_value_nopf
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
    have hP3 : P3.1 = GlobalContextMap.make (EEtaExpand.eta_expand_env Σer)
      (eta_expand_env_fresh_globals _ _ (GlobalContextMap.wf Σer)).
    { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
      now rewrite lambdabox_eta_expand_program_spec. }
    have fow3' : EFirstorder.firstorder_evalue P3.1 w3.
    { rewrite hP3. exact (firstorder_evalue_eta_expand_env Σer w3 fow3). }
    have e3 : EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip P3.1 w3) [] = v_t.
    { rewrite compile_evalue_strip // hP3.
      rewrite (compile_evalue_box_strip_ext _ Σer) ?ecomp3 //.
      intros kn. exact (lookup_inductive_pars_eta_expand_env Σer _ kn). }
    have [foi3] : ∥ EFirstorder.firstorder_ind_value P3.1
      (EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 w3) []) ∥.
    { rewrite e3 hP3. apply (EFirstorder.firstorder_ind_value_is_coind Σer); [|now constructor].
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

  Corollary verified_lbox_eta_erasure_pipeline_fo_type (fov : firstorder_value_nopf Σ v) pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    let v_t := compile_value_box Σ v [] in
    ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v_t ∥ /\
    EFirstorder.firstorder_evalue_block p.1 v_t /\
    ∥ EFirstorder.firstorder_ind_value p.1 v_t ∥.
  Proof.
    cbn zeta. rewrite -(compile_value_box_expand_lets_env Σ v).
    exact (verified_lbox_eta_erasure_pipeline_firstorder_gen Σ HΣ t v Heval fov econf pr).
  Qed.
End PipelineLboxEtaTyped.

Theorem verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen (Σ : global_env_ext_map)
  (HΣ : PCUICTyping.wf_ext Σ) (t v : term)
  (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥) (fov : firstorder_value_nopf Σ v) econf pr :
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
  firstorder_value_nopf Σ1 (TemplateToPCUIC.trans Σ1 v) ->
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
  Variable fov : firstorder_value_nopf Σ v.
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
    have fo' : firstorder_value_nopf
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
    have hP3 : P3.1 = GlobalContextMap.make (EEtaExpand.eta_expand_env Σer)
      (eta_expand_env_fresh_globals _ _ (GlobalContextMap.wf Σer)).
    { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
      now rewrite lambdabox_eta_expand_program_spec. }
    have eP3 : P3.2 = EEtaExpand.eta Σer [] 0 te.
    { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
      now rewrite lambdabox_eta_expand_program_spec. }
    have [fow3 ecomp3] := eta_firstorder_evalue_strip Σer te fow.
    rewrite -eP3 in fow3 ecomp3.
    have fow3' : EFirstorder.firstorder_evalue P3.1 P3.2.
    { rewrite {1}hP3. exact (firstorder_evalue_eta_expand_env Σer _ fow3). }
    have e3 : EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 P3.2) [] =
      compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].
    { rewrite compile_evalue_strip // {1}hP3.
      rewrite (compile_evalue_box_strip_ext _ Σer) ?ecomp3 //.
      intros kn. exact (lookup_inductive_pars_eta_expand_env Σer _ kn). }
    have [foi3] : ∥ EFirstorder.firstorder_ind_value P3.1
      (EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 P3.2) []) ∥.
    { rewrite e3 hP3. apply (EFirstorder.firstorder_ind_value_is_coind Σer); [|now constructor].
      intros kn. exact (is_coind_eta_expand_env Σer kn). }
    move: pr3. rewrite (surjective_pairing P3) => pr3.
    rewrite (transform_lambda_box_firstorder P3.1 econf P3.2 pr3 fow3' foi3). exact e3.
  Qed.
End PipelineLboxEtaSyntactic.

(** Compilation of values with proof fields: proofs become [tBox]. *)

Fixpoint compile_value_gen (Σ : global_env) (t : term) (acc : list EAst.term) : EAst.term :=
  match t with
  | tApp f a => compile_value_gen Σ f (compile_value_gen Σ a [] :: acc)
  | tConstruct i n _ =>
    if PCUICFirstorder.isPropositional Σ i then EAst.tBox else
    match pcuic_lookup_inductive_pars Σ i with
    | Some npars => EAst.tConstruct i n (skipn npars acc)
    | None => EAst.tVar "error"
    end
  | _ => EAst.tBox
  end.

Lemma compile_value_gen_mkApps Σ f args acc :
  compile_value_gen Σ (mkApps f args) acc =
  compile_value_gen Σ f (List.map (fun a => compile_value_gen Σ a []) args ++ acc).
Proof.
  induction args in f, acc |- * => //=.
Qed.

Lemma compile_value_gen_construct Σ i n ui args npars :
  ~~ PCUICFirstorder.isPropositional Σ i ->
  pcuic_lookup_inductive_pars Σ i = Some npars ->
  compile_value_gen Σ (mkApps (tConstruct i n ui) args) [] =
  EAst.tConstruct i n (skipn npars (List.map (fun a => compile_value_gen Σ a []) args)).
Proof.
  intros hp hnp. rewrite compile_value_gen_mkApps app_nil_r /=.
  now rewrite (negbTE hp) hnp.
Qed.

Lemma compile_value_gen_erased Σ t :
  fo_erased Σ t -> compile_value_gen Σ t [] = EAst.tBox.
Proof.
  rewrite /fo_erased. destruct (decompose_app t) as [hd args] eqn:e. cbn.
  have hna := decompose_app_notApp _ _ _ e.
  rewrite (decompose_app_inv e) compile_value_gen_mkApps.
  destruct hd => //=. now move=> ->.
Qed.

Lemma compile_value_gen_nopf (Σ : global_env_ext) v :
  PCUICTyping.wf Σ -> firstorder_value_nopf Σ v ->
  compile_value_gen Σ v [] = compile_value_box Σ v [].
Proof.
  intros wfΣ. move: v. apply: firstorder_value_nopf_inds.
  intros i n ui args mdecl idecl cdecl hd _ _ IH hp _.
  have hnp := pcuic_lookup_inductive_pars_declared Σ i n mdecl idecl cdecl wfΣ hd.
  rewrite (compile_value_gen_construct _ _ _ _ _ _ hp hnp) (compile_value_box_mkApps hnp) app_nil_r.
  f_equal. rewrite !skipn_map. eapply map_ext_Forall, Forall_impl; tea. now intros x.
Qed.

Definition fo_ccond (Σ : EAst.global_declarations) (i : inductive) (n npars nargs : nat) : Prop :=
  EGlobalEnv.lookup_constructor_pars_args Σ i n = Some (npars, nargs) /\
  EGlobalEnv.is_coind Σ (Kernames.inductive_mind i) = false.

Definition fo_ctrue (i : inductive) (n npars nargs : nat) : Prop := True.

(** Before [constructors_as_blocks]: constructor applications with parameters. *)
Inductive fo_erel (C : inductive -> nat -> nat -> nat -> Prop) : EAst.term -> EAst.term -> Prop :=
| fo_erel_box w : fo_erel C EAst.tBox w
| fo_erel_construct i n sargs args npars :
  C i n npars #|sargs| ->
  #|args| = npars + #|sargs| ->
  Forall2 (fo_erel C) sargs (skipn npars args) ->
  fo_erel C (EAst.tConstruct i n sargs) (EAst.mkApps (EAst.tConstruct i n []) args).

(** After [constructors_as_blocks]. *)
Inductive fo_erel_block (C : inductive -> nat -> nat -> nat -> Prop) :
  EAst.term -> EAst.term -> Prop :=
| fo_erel_block_box w : fo_erel_block C EAst.tBox w
| fo_erel_block_construct i n sargs args :
  C i n 0 #|sargs| ->
  Forall2 (fo_erel_block C) sargs args ->
  fo_erel_block C (EAst.tConstruct i n sargs) (EAst.tConstruct i n args).

Lemma fo_erel_ind' C (P : EAst.term -> EAst.term -> Prop) :
  (forall w, P EAst.tBox w) ->
  (forall i n sargs args npars, C i n npars #|sargs| -> #|args| = npars + #|sargs| ->
    Forall2 (fun s w => fo_erel C s w /\ P s w) sargs (skipn npars args) ->
    P (EAst.tConstruct i n sargs) (EAst.mkApps (EAst.tConstruct i n []) args)) ->
  forall s w, fo_erel C s w -> P s w.
Proof.
  intros hb hc. fix F 3. intros s w [w0|i n sargs args npars hC hl hf].
  - apply hb.
  - apply (hc i n sargs args npars) => //. clear -F hf.
    move: hf; generalize (skipn npars args) => l hf.
    induction hf; constructor; [split; [assumption|now apply F]|assumption].
Qed.

Lemma fo_erel_block_ind' C (P : EAst.term -> EAst.term -> Prop) :
  (forall w, P EAst.tBox w) ->
  (forall i n sargs args, C i n 0 #|sargs| ->
    Forall2 (fun s w => fo_erel_block C s w /\ P s w) sargs args ->
    P (EAst.tConstruct i n sargs) (EAst.tConstruct i n args)) ->
  forall s w, fo_erel_block C s w -> P s w.
Proof.
  intros hb hc. fix F 3. intros s w [w0|i n sargs args hC hf].
  - apply hb.
  - apply hc => //. clear -F hf. induction hf; constructor; [split; [assumption|now apply F]|assumption].
Qed.

Lemma fo_erel_mono C C' s w :
  (forall i n np na, C i n np na -> C' i n np na) -> fo_erel C s w -> fo_erel C' s w.
Proof.
  intros hC. move: s w. apply: fo_erel_ind'; [constructor|].
  intros i n sargs args npars hc hl IH. econstructor; eauto.
  eapply Forall2_impl; tea. now intros ? ? [].
Qed.

Lemma fo_erel_block_mono C C' s w :
  (forall i n np na, C i n np na -> C' i n np na) -> fo_erel_block C s w -> fo_erel_block C' s w.
Proof.
  intros hC. move: s w. apply: fo_erel_block_ind'; [constructor|].
  intros i n sargs args hc IH. econstructor; eauto.
  eapply Forall2_impl; tea. now intros ? ? [].
Qed.

Fixpoint has_box (t : EAst.term) : bool :=
  match t with
  | EAst.tBox => true
  | EAst.tConstruct _ _ args => existsb has_box args
  | _ => false
  end.

Lemma fo_erel_block_nobox C s w : fo_erel_block C s w -> ~~ has_box s -> w = s.
Proof.
  move: s w. apply: fo_erel_block_ind' => //.
  intros i n sargs args _ IH. cbn. intros hnb. f_equal.
  induction IH as [|a b l l' [_ hab] _ IHl]; cbn in * => //.
  move: hnb; rewrite negb_orb => /andP [ha hl]. f_equal; [now apply hab|now apply IHl].
Qed.


Lemma isPropositional_trans_eq (Σ : global_env) i :
  PCUICTyping.wf Σ ->
  PCUICFirstorder.isPropositional (PCUICExpandLets.trans_global_env Σ) i =
  PCUICFirstorder.isPropositional Σ i.
Proof. exact (isPropositional_trans_eq_wf Σ i). Qed.

Lemma fo_erased_trans (Σ : global_env) t :
  PCUICTyping.wf Σ ->
  fo_erased Σ t -> fo_erased (PCUICExpandLets.trans_global_env Σ) (PCUICExpandLets.trans t).
Proof.
  intros wfΣ.
  rewrite /fo_erased. move: (PCUICExpandLetsCorrectness.trans_decompose_app t).
  destruct decompose_app as [hd args] => /= ->. cbn.
  destruct hd => //=. now rewrite isPropositional_trans_eq.
Qed.

Lemma fo_erased_trans_env (Σ : global_env) t :
  PCUICTyping.wf Σ ->
  fo_erased Σ t -> fo_erased (PCUICExpandLets.trans_global_env Σ) t.
Proof.
  intros wfΣ. rewrite /fo_erased. destruct (decompose_app t).1 => //.
  now rewrite isPropositional_trans_eq.
Qed.

Lemma firstorder_value_gen_trans_gen (Σ : global_env) v :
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
  - cbn. rewrite -map_skipn. apply Forall_map. eapply Forall_impl; tea.
    intros a [h|h]; [left; now apply fo_erased_trans|now right].
  - now apply isPropositional_trans.
  - exact hfin.
Qed.

Lemma compile_value_gen_ext (Σ Σ' : global_env) :
  (forall i, PCUICFirstorder.isPropositional Σ i = PCUICFirstorder.isPropositional Σ' i) ->
  (forall i, pcuic_lookup_inductive_pars Σ i = pcuic_lookup_inductive_pars Σ' i) ->
  forall t acc, compile_value_gen Σ t acc = compile_value_gen Σ' t acc.
Proof.
  intros hp hpars t. induction t => acc //=.
  - now rewrite IHt2 IHt1.
  - now rewrite hp hpars.
Qed.

Lemma compile_value_gen_trans (Σ : global_env_ext) v :
  PCUICTyping.wf Σ -> firstorder_value_gen Σ v ->
  compile_value_gen (PCUICExpandLets.trans_global_env Σ.1) (PCUICExpandLets.trans v) [] =
  compile_value_gen Σ v [].
Proof.
  intros wfΣ fo.
  rewrite -(compile_value_gen_ext (PCUICExpandLets.trans_global_env Σ.1) Σ.1).
  { intros i. now apply isPropositional_trans_eq. }
  { intros i. apply pcuic_lookup_inductive_pars_expand_lets. }
  move: v fo. apply: firstorder_value_gen_inds.
  intros i n ui args mdecl idecl cdecl hd _ _ IH hp _.
  have hnp : pcuic_lookup_inductive_pars
    (PCUICExpandLets.trans_global_env Σ.1) i = Some (ind_npars mdecl).
  { have := pcuic_lookup_inductive_pars_declared Σ i n mdecl idecl cdecl wfΣ hd.
    rewrite /pcuic_lookup_inductive_pars PCUICExpandLetsCorrectness.trans_lookup.
    destruct PCUICAst.PCUICEnvironment.lookup_env as [[]|] => //=. }
  have hp' := isPropositional_trans _ _ wfΣ hp.
  rewrite PCUICExpandLetsCorrectness.trans_mkApps /=
    !(compile_value_gen_construct _ _ _ _ _ _ hp' hnp).
  f_equal. rewrite map_map !skipn_map.
  eapply map_ext_Forall, Forall_impl; tea. intros x [h|h]; [|exact h].
  rewrite !compile_value_gen_erased //.
  all: first [exact h | now apply fo_erased_trans | now apply fo_erased_trans_env].
Qed.

Lemma erases_fo_erel (Σ : global_env_ext) (Σer : GlobalContextMap.t) v :
  PCUICTyping.wf_ext Σ -> firstorder_value_gen Σ v ->
  erase_preserves_inductives Σ Σer ->
  forall w, Extract.erases Σ [] v w ->
  EWellformed.wellformed (efl := EWellformed.all_env_flags) Σer 0 w ->
  fo_erel (fo_ccond Σer) (compile_value_gen Σ v []) w.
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
  rewrite (compile_value_gen_construct _ _ _ _ _ _ hp hnp).
  have hco : EGlobalEnv.is_coind Σer (Kernames.inductive_mind i) = false.
  { rewrite /EGlobalEnv.is_coind /EGlobalEnv.lookup_inductive_kind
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
  apply (fo_erel_construct _ i n _ L' (ind_npars mdecl)).
  { split; [|exact hco]. rewrite hpa. do 2 f_equal. rewrite length_skipn length_map. lia. }
  { rewrite length_skipn length_map. lia. }
  eapply (Forall2_skipn _ _ _ _ _ (ind_npars mdecl)) in hL.
  have hwL' : forallb
    (EWellformed.wellformed (efl := EWellformed.all_env_flags) Σer 0)
    (skipn (ind_npars mdecl) L').
  { rewrite -(firstn_skipn (ind_npars mdecl) L') forallb_app in hwL.
    now move/andP: hwL => []. }
  rewrite skipn_map.
  clear -IH hL hwL'. move: IH hwL'. induction hL; cbn; constructor.
  - depelim IH. move/andP: hwL' => [hx _].
    destruct H0 as [he|hP].
    + rewrite compile_value_gen_erased //. constructor.
    + now apply hP.
  - depelim IH. move/andP: hwL' => [_ hl]. now apply IHhL.
Qed.

Lemma Forall2_snd {A B} (P Q : A -> B -> Prop) l l' :
  Forall2 (fun a b => P a b /\ Q a b) l l' -> Forall2 Q l l'.
Proof. intros h. induction h; constructor; [now apply H|exact IHh]. Qed.

Lemma fo_erel_strip (Σ : GlobalContextMap.t) s w :
  fo_erel (fo_ccond Σ) s w ->
  fo_erel (fo_ccond (ERemoveParams.strip_env Σ)) s (ERemoveParams.strip Σ w).
Proof.
  move: s w. apply: fo_erel_ind'; [intros; constructor|].
  intros i n sargs args npars [hl hco] hlen hf.
  rewrite ERemoveParams.strip_mkApps //.
  cbn -[EGlobalEnv.lookup_inductive_pars].
  rewrite (lookup_constructor_pars_args_lookup_inductive_pars _ _ _ _ _ hl).
  eapply ERemoveParams.lookup_constructor_pars_args_strip in hl.
  apply (fo_erel_construct _ i n sargs _ 0).
  - split => //. now rewrite ERemoveParams.is_coind_strip.
  - rewrite length_skipn length_map. lia.
  - rewrite skipn_0 skipn_map. apply Forall2_map_right.
    exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_erel_remove_match_on_box {efl : EWellformed.EEnvFlags} (Σ : GlobalContextMap.t) s w :
  EWellformed.wf_glob Σ -> EWellformed.has_cstr_params = false ->
  fo_erel (fo_ccond Σ) s w ->
  fo_erel (fo_ccond (EOptimizePropDiscr.remove_match_on_box_env Σ)) s
    (EOptimizePropDiscr.remove_match_on_box Σ w).
Proof.
  intros wf nopars. move: s w. apply: fo_erel_ind'; [intros; constructor|].
  intros i n sargs args npars [hl hco] hlen hf.
  have hnp := EConstructorsAsBlocks.lookup_constructor_pars_args_nopars _ _ _ _ _ wf nopars hl.
  subst npars. rewrite skipn_0 in hf.
  rewrite EOptimizePropDiscr.remove_match_on_box_mkApps /=.
  apply (fo_erel_construct _ i n sargs _ 0).
  - split.
    + move: hl. rewrite /EGlobalEnv.lookup_constructor_pars_args
        -EOptimizePropDiscr.lookup_constructor_remove_match_on_box //.
    + now rewrite -EOptimizePropDiscr.is_coind_remove_match_on_box.
  - now rewrite length_map.
  - rewrite skipn_0. apply Forall2_map_right.
    exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_erel_inline_projections {efl : EWellformed.EEnvFlags} (Σ : GlobalContextMap.t) s w :
  EWellformed.wf_glob Σ -> EWellformed.has_cstr_params = false ->
  fo_erel (fo_ccond Σ) s w ->
  fo_erel (fo_ccond (EInlineProjections.optimize_env Σ)) s (EInlineProjections.optimize Σ w).
Proof.
  intros wf nopars. move: s w. apply: fo_erel_ind'; [intros; constructor|].
  intros i n sargs args npars [hl hco] hlen hf.
  have hnp := EConstructorsAsBlocks.lookup_constructor_pars_args_nopars _ _ _ _ _ wf nopars hl.
  subst npars. rewrite skipn_0 in hf.
  rewrite EInlineProjections.optimize_mkApps /=.
  apply (fo_erel_construct _ i n sargs _ 0).
  - split.
    + move: hl. rewrite /EGlobalEnv.lookup_constructor_pars_args
        -EInlineProjections.lookup_constructor_optimize //.
    + now rewrite -EInlineProjections.is_coind_optimize.
  - now rewrite length_map.
  - rewrite skipn_0. apply Forall2_map_right.
    exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_erel_transform_blocks {efl : EWellformed.EEnvFlags} (Σ : GlobalContextMap.t) s w :
  EWellformed.wf_glob Σ -> EWellformed.has_cstr_params = false ->
  fo_erel (fo_ccond Σ) s w ->
  fo_erel_block (fo_ccond (EConstructorsAsBlocks.transform_blocks_env Σ)) s
    (EConstructorsAsBlocks.transform_blocks Σ w).
Proof.
  intros wf nopars. move: s w. apply: fo_erel_ind'; [intros; constructor|].
  intros i n sargs args npars [hl hco] hlen hf.
  have hnp := EConstructorsAsBlocks.lookup_constructor_pars_args_nopars _ _ _ _ _ wf nopars hl.
  subst npars. rewrite skipn_0 in hf.
  rewrite EConstructorsAsBlocks.transform_blocks_decompose.
  rewrite EAstUtils.decompose_app_mkApps // /=.
  rewrite hl. cbn in hlen.
  rewrite -hlen -(length_map (EConstructorsAsBlocks.transform_blocks Σ) args) EConstructorsAsBlocks.chop_firstn_skipn firstn_all skipn_all /=.
  constructor.
  - split.
    + rewrite /EGlobalEnv.lookup_constructor_pars_args
        EConstructorsAsBlocks.lookup_constructor_transform_blocks.
      exact hl.
    + now rewrite EConstructorsAsBlocks.is_coind_transform_blocks.
  - apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma Forall2_All2_comp {A B D} (P : A -> B -> Prop) (Q : A -> D -> Prop)
  (R : B -> D -> Type) l l' l'' :
  Forall2 P l l' -> All2 R l' l'' ->
  (forall a b c, P a b -> R b c -> Q a c) -> Forall2 Q l l''.
Proof.
  intros h; induction h in l'' |- *; intros ha hq; depelim ha; constructor; eauto.
Qed.

Lemma fo_erel_eta (Σ Σ' : EAst.global_declarations) s w :
  (forall i n, EGlobalEnv.lookup_constructor Σ' i n = EGlobalEnv.lookup_constructor Σ i n) ->
  (forall kn, EGlobalEnv.is_coind Σ' kn = EGlobalEnv.is_coind Σ kn) ->
  fo_erel (fo_ccond Σ) s w ->
  forall w', EEtaExpandSim.R Σ Σ' [] w w' ->
  EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) Σ' w' ->
  fo_erel (fo_ccond Σ') s w'.
Proof.
  intros hlk hcoi. move: s w. apply: fo_erel_ind'; [intros; constructor|].
  intros i n sargs args npars [hl hco] hlen hf w' hr hv.
  destruct (EEtaExpandSim.R_mkApps_construct_inv Σ Σ' i n args w' hr)
    as [[args' [-> hargs]]|[na [b [rest [-> hr']]]]].
  - eapply EEtaExpandSim.Rl_Forall2 in hargs.
    have hvargs : Forall (fun x => ∥ EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) Σ' x ∥) args'.
    { destruct args' as [|a' args'']; [constructor|].
      eapply EWcbvEval.value_mkApps_inv in hv as [[[[=] _]|[[=] _]]|[_ _ hargs']]; auto.
      clear -hargs'. induction hargs'; constructor; [now constructor|exact IHhargs']. }
    have hlen' := Forall2_length hargs.
    apply (fo_erel_construct _ i n sargs args' npars).
    + split.
      * now rewrite /EGlobalEnv.lookup_constructor_pars_args hlk.
      * now rewrite hcoi.
    + lia.
    + eapply (Forall2_skipn _ _ _ _ _ npars) in hargs.
      eapply (Forall_skipn _ npars) in hvargs.
      clear -hf hargs hvargs. move: hf hargs hvargs.
      generalize (skipn npars args) (skipn npars args') => l l' hf hargs.
      induction hf in l', hargs |- *; intros hvargs; depelim hargs; [constructor|].
      depelim hvargs. constructor.
      * destruct H as [_ H]. destruct H1. now apply H.
      * now apply IHhf.
  - exfalso. destruct rest as [|r rest].
    + destruct (hr' eq_refl) as [p [a [hl' hlt]]]. rewrite hl in hl'. noconf hl'. lia.
    + eapply EWcbvEval.value_mkApps_inv in hv as [[[[=] _]|[[=] _]]|[_ hvh _]]; auto.
      depelim hvh.
Qed.

Lemma fo_erel_block_inline C inls s w :
  fo_erel_block C s w -> fo_erel_block C s (EInlining.inline inls w).
Proof.
  move: s w. apply: fo_erel_block_ind'; [intros; constructor|].
  intros i n sargs args hC hf. simp inline. constructor => //.
  apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_ccond_inline_env {efl : EWellformed.EEnvFlags} inls Σ i n p a :
  fo_ccond Σ i n p a -> fo_ccond (EInlining.inline_env inls Σ).1 i n p a.
Proof.
  intros [hl hco]. split.
  - now rewrite (EInlining.lookup_constr_pars_args_inlining efl).
  - now rewrite EInlining.inline_is_coind.
Qed.

Lemma fo_erel_block_frel C s w :
  fo_erel_block C s w -> forall w', EPushForce.frel w w' -> fo_erel_block C s w'.
Proof.
  move: s w. apply: fo_erel_block_ind'; [intros; constructor|].
  intros i n sargs args hC hf w' h.
  eapply EPushForce.frel_construct_inv in h as [args' [-> ha]].
  constructor => //. eapply Forall2_All2_comp; tea. cbn. intros a b c [_ H] r. now apply H.
Qed.

Lemma fo_erel_block_crel {wfl : EWcbvEval.WcbvFlags} (Σ Σ' : EAst.global_declarations) s w :
  fo_erel_block (fo_ccond Σ) s w ->
  forall w', ECoInductiveToInductive.crel Σ Σ' w w' -> fo_erel_block fo_ctrue s w'.
Proof.
  move: s w. apply: fo_erel_block_ind'; [intros; constructor|].
  intros i n sargs args [hl hco] hf w' h. depelim h.
  - constructor => //. eapply Forall2_All2_comp; tea. cbn. intros x y z [_ H] r. now apply H.
  - congruence.
  - congruence.
  - apply ECoInductiveToInductive.cofix_app_rel_isApp in c. discriminate.
Qed.

Definition rel_pres {env env' term term' value value' eval eval'}
  (o : Transform.t env env' term term' value value' eval eval')
  (R : env -> value -> Prop) (R' : env' -> value' -> Prop) : Prop :=
  forall p pr v v', obseq o p pr (transform o p pr) v v' -> R p.1 v -> R' (transform o p pr).1 v'.

Lemma rel_pres_compose {env env' env'' term term' term'' value value' value'' eval eval' eval''}
  (o : Transform.t env env' term term' value value' eval eval')
  (o' : Transform.t env' env'' term' term'' value' value'' eval' eval'') hpp R R' R'' :
  rel_pres o R R' -> rel_pres o' R' R'' -> rel_pres (Transform.compose o o' hpp) R R''.
Proof.
  intros h h' p pr v v' [v'' [o1 o2]] hr.
  exact (h' _ _ _ _ o2 (h _ _ _ _ o1 hr)).
Qed.

From MetaRocq.ErasurePlugin.transforms Require GuardedToUnguardedFix RebuildWfEnv RemoveParams
  RemoveMatchOnBox InlineProjections ConstructorsAsBlocks CoInductiveToInductive PushForce Inlining.
Import GuardedToUnguardedFix RebuildWfEnv RemoveParams RemoveMatchOnBox InlineProjections
  ConstructorsAsBlocks CoInductiveToInductive PushForce Inlining.

Section PipelineRel.
  Variable s : EAst.term.
  Definition Rer (Σ : EAst.global_declarations) v := fo_erel (fo_ccond Σ) s v.
  Definition Rbl (Σ : EAst.global_declarations) v := fo_erel_block (fo_ccond Σ) s v.
  Definition Rtr {env} (_ : env) v := fo_erel_block fo_ctrue s v.
  Definition RerM (Σ : GlobalContextMap.t) v := Rer Σ v.
  Definition RblM (Σ : GlobalContextMap.t) v := Rbl Σ v.

  Lemma rp_g2u {fl wcon efl} wg :
    rel_pres (@guarded_to_unguarded_fix fl wcon efl wg) RerM RerM.
  Proof. intros p pr v v' obs hr. cbn in obs |- *. now subst v'. Qed.

  Lemma rp_strip {fl wcon} efl ha cs :
    rel_pres (@remove_params_optimization fl wcon efl ha cs) RerM Rer.
  Proof. intros p pr v v' obs hr. cbn in obs |- *. subst v'. now apply fo_erel_strip. Qed.

  Lemma rp_rebuild_exp {fl efl} :
    rel_pres (ETransform.tr (@rebuild_wf_env_etransform_exp fl efl)) Rer RerM.
  Proof. intros p pr v v' obs hr. cbn in obs |- *. now subst v'. Qed.

  Lemma rp_rmob {fl wcon efl ht hb} np :
    rel_pres (ETransform.tr (@remove_match_on_box_etransform fl wcon efl ht hb np)) RerM Rer.
  Proof.
    intros p pr v v' obs hr. cbn in obs |- *. subst v'.
    apply fo_erel_remove_match_on_box => //. apply pr.
  Qed.

  Lemma rp_inline_projections {fl wcon efl} cs np {ha ht hb} :
    rel_pres (ETransform.tr (@inline_projections_etransform fl wcon efl cs np ha ht hb)) RerM Rer.
  Proof.
    intros p pr v v' obs hr. cbn in obs |- *. subst v'.
    apply fo_erel_inline_projections => //. apply pr.
  Qed.

  Lemma rp_blocks {efl ha hr hb hp hc} :
    rel_pres (ETransform.tr (@constructors_as_blocks_etransform efl ha hr hb hp hc)) RerM Rbl.
  Proof.
    intros p pr v v' obs h. cbn in obs |- *. subst v'.
    apply fo_erel_transform_blocks => //. apply pr.
  Qed.

  Lemma rp_inline efl wfl inl ha hb :
    rel_pres (ETransform.tr (inline_etransform efl wfl inl ha hb))
      Rbl (fun Σ v => Rbl Σ.1 v).
  Proof.
    intros p pr v v' obs h. cbn in obs |- *. subst v'.
    move: (fo_ccond_inline_env (efl := efl) inl p.1). rewrite /EInlining.inline_program.
    destruct (EInlining.inline_env inl p.1) as [Σ' inls] eqn:e. cbn. intros hc.
    eapply fo_erel_block_mono; [|apply fo_erel_block_inline; exact h].
    intros; now apply hc.
  Qed.

  Lemma rp_forget efl wfl :
    rel_pres (ETransform.tr (forget_inlining_info_etransform efl wfl))
      (fun Σ v => Rbl Σ.1 v) Rbl.
  Proof. intros p pr v v' obs h. cbn in obs |- *. now subst v'. Qed.

  Lemma rp_optional b {env term eval} (o : Transform.self_transform env term eval eval) R :
    rel_pres o R R -> rel_pres (optional_self_transform b o) R R.
  Proof.
    destruct b => //. intros _ p pr v v' obs h. cbn in obs |- *. now subst v'.
  Qed.

  Lemma rp_rebuild_noexp {fl efl} wf fo eta :
    rel_pres (ETransform.tr (@rebuild_wf_env_etransform_noexp fl efl wf fo eta)) Rbl RblM.
  Proof. intros p pr v v' obs hr. cbn in obs |- *. now subst v'. Qed.

  Lemma rp_coind efl {ha hr hb hp hc hl hf} :
    rel_pres (ETransform.tr (@coinductive_to_inductive_etransform efl ha hr hb hp hc hl hf)) RblM Rtr.
  Proof.
    intros p pr v v' obs h. cbn in obs |- *. destruct obs as [[c] _].
    eapply fo_erel_block_crel; tea.
  Qed.

  Lemma rp_push_force efl wfl :
    rel_pres (ETransform.tr (push_force_etransform efl wfl)) Rtr Rtr.
  Proof.
    intros p pr v v' obs h. cbn in obs |- *. destruct obs as [[f] _].
    eapply fo_erel_block_frel; tea.
  Qed.
  Local Notation C a b := (rel_pres_compose _ _ _ _ _ _ a b).

  Lemma fo_erel_lambdabox_pipeline econf :
    rel_pres (verified_lambdabox_pipeline econf) RerM Rtr.
  Proof.
    unfold verified_lambdabox_pipeline.
    refine (C (C (rp_g2u _) (rp_strip _ _ _)) _).
    unfold verified_lambdabox_etransform.
    refine (C (C rp_rebuild_exp (rp_rmob _)) _).
    unfold verified_lambdabox_etransform_tail.
    (* Compose one transform at a time: elaborating the whole composite in
       one [refine] takes about 40s, and its proof term 25s more at Qed. *)
    refine (C _ (rp_push_force _ _)).
    refine (C _ (rp_coind _)).
    refine (C _ (rp_rebuild_noexp _ _ _)).
    refine (C _ _).
    2:{ apply rp_optional. unfold inlining_etransform.
        exact (C (rp_inline _ _ _ _ _) (rp_forget _ _)). }
    refine (C _ rp_blocks).
    refine (C _ rp_rebuild_exp).
    exact (C rp_rebuild_exp (rp_inline_projections _ _)).
  Qed.
End PipelineRel.


Section PipelineLboxEtaGen.
  Import PCUICProgram.

  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable t : term.
  Variable v : term.
  Variable Heval : ∥ PCUICWcbvEval.eval Σ t v ∥.
  Variable fov : firstorder_value_gen Σ v.
  Variable econf : erasure_configuration.

  Theorem verified_lbox_eta_erasure_pipeline_firstorder_gen_erel pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v' ∥ /\
      fo_erel_block fo_ctrue (compile_value_gen Σ v []) v'.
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
      firstorder_value_gen_trans_gen Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    have ecv : compile_value_gen (PCUICExpandLets.expand_lets_program (Σ, t)).1
      (PCUICExpandLets.trans v) [] = compile_value_gen Σ v [] :=
      compile_value_gen_trans Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    move: pr2 pr3 ev2 hwf hpres.
    generalize (transform erase_transform_noeta
      (PCUICExpandLets.expand_lets_program (Σ, t)) pr1).
    intros [Σer te] pr2 pr3 ev2 hwf hpres.
    destruct hwf as [[wfg wft] _ _].
    cbn [fst snd] in *.
    have [ev2'] := ev2.
    have hww := EWcbvEval.eval_wellformed (efl := EWellformed.all_env_flags)
      Σer eq_refl wfg te w wft ev2'.
    have hrel := erases_fo_erel _ Σer _ wfe fo' hpres w hw hww.
    rewrite ecv in hrel.
    have [w3 [ev3 [[rel _] [val3]]]] :=
      preservation lambdabox_eta_expand_transform (Σer, te) w pr2 ev2.
    have [v' [ev4 obs]] :=
      preservation (verified_lambdabox_pipeline econf) _ _ pr3 ev3.
    cbn [fst] in rel, val3.
    have hrel3 : RerM (compile_value_gen Σ v [])
      (transform lambdabox_eta_expand_transform (Σer, te) pr2).1 w3.
    { cbn [transform lambdabox_eta_expand_transform].
      rewrite lambdabox_eta_expand_program_spec /=.
      eapply fo_erel_eta; [| |exact hrel|exact rel|exact val3].
      - intros i n. exact (EEtaExpand.lookup_constructor_eta_expand_env Σer i n).
      - intros kn. apply is_coind_eta_expand_env. }
    exists v'. split; [exact ev4|].
    exact (fo_erel_lambdabox_pipeline _ econf _ pr3 _ _ obs hrel3).
  Qed.
End PipelineLboxEtaGen.

Lemma fo_erel_eta_term (Σ : GlobalContextMap.t) s w :
  fo_erel (fo_ccond Σ) s w -> fo_erel (fo_ccond Σ) s (EEtaExpand.eta Σ [] 0 w).
Proof.
  move: s w. apply: fo_erel_ind'; [intros; constructor|].
  intros i n sargs args npars [hl hco] hlen hf.
  rewrite EEtaExpand.eta_mkApps.
  { cbn [EEtaExpand.spine_missing]. rewrite hl. lia. }
  have -> : EEtaExpand.eta Σ [] (#|args| + 0) (EAst.tConstruct i n []) = EAst.tConstruct i n [].
  { cbn [EEtaExpand.eta map]. rewrite hl.
    destruct (Nat.ltb_spec (#|args| + 0) (npars + #|sargs|)); [lia|reflexivity]. }
  econstructor; [split; tea|now rewrite length_map|].
  rewrite skipn_map. apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_erel_block_coind_trans (Σ : GlobalContextMap.t) s w :
  fo_erel_block (fo_ccond Σ) s w ->
  fo_erel_block fo_ctrue s (ECoInductiveToInductive.trans Σ w).
Proof.
  move: s w. apply: fo_erel_block_ind'; [intros; constructor|].
  intros i n sargs args [hl hco] hf. cbn.
  rewrite GlobalContextMap.is_coind_spec hco.
  constructor => //. apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_erel_block_force_opt C s w :
  fo_erel_block C s w -> fo_erel_block C s (EPushForce.force_opt w).
Proof.
  move: s w. apply: fo_erel_block_ind'; [intros; constructor|].
  intros i n sargs args hC hf. cbn.
  constructor => //. apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Definition rel_tr {env env' term term' value value' eval eval'}
  (o : Transform.t env env' term term' value value' eval eval')
  (R : env -> term -> Prop) (R' : env' -> term' -> Prop) : Prop :=
  forall p pr, R p.1 p.2 -> R' (transform o p pr).1 (transform o p pr).2.

Lemma rel_tr_compose {env env' env'' term term' term'' value value' value'' eval eval' eval''}
  (o : Transform.t env env' term term' value value' eval eval')
  (o' : Transform.t env' env'' term' term'' value' value'' eval' eval'') hpp R R' R'' :
  rel_tr o R R' -> rel_tr o' R' R'' -> rel_tr (Transform.compose o o' hpp) R R''.
Proof. intros h h' p pr hr. exact (h' _ _ (h _ _ hr)). Qed.

Section PipelineTr.
  Variable s : EAst.term.

  Lemma rt_g2u {fl wcon efl} wg :
    rel_tr (@guarded_to_unguarded_fix fl wcon efl wg) (RerM s) (RerM s).
  Proof. intros p pr hr. exact hr. Qed.

  Lemma rt_strip {fl wcon} efl ha cs :
    rel_tr (@remove_params_optimization fl wcon efl ha cs) (RerM s) (Rer s).
  Proof. intros p pr hr. cbn. now apply fo_erel_strip. Qed.

  Lemma rt_rebuild_exp {fl efl} :
    rel_tr (ETransform.tr (@rebuild_wf_env_etransform_exp fl efl)) (Rer s) (RerM s).
  Proof. intros p pr hr. exact hr. Qed.

  Lemma rt_rmob {fl wcon efl ht hb} np :
    rel_tr (ETransform.tr (@remove_match_on_box_etransform fl wcon efl ht hb np)) (RerM s) (Rer s).
  Proof. intros p pr hr. cbn. apply fo_erel_remove_match_on_box => //. apply pr. Qed.

  Lemma rt_inline_projections {fl wcon efl} cs np {ha ht hb} :
    rel_tr (ETransform.tr (@inline_projections_etransform fl wcon efl cs np ha ht hb)) (RerM s) (Rer s).
  Proof. intros p pr hr. cbn. apply fo_erel_inline_projections => //. apply pr. Qed.

  Lemma rt_blocks {efl ha hr hb hp hc} :
    rel_tr (ETransform.tr (@constructors_as_blocks_etransform efl ha hr hb hp hc)) (RerM s) (Rbl s).
  Proof. intros p pr h. cbn. apply fo_erel_transform_blocks => //. apply pr. Qed.

  Lemma rt_inline efl wfl inl ha hb :
    rel_tr (ETransform.tr (inline_etransform efl wfl inl ha hb))
      (Rbl s) (fun Σ v => Rbl s Σ.1 v).
  Proof.
    intros p pr h. cbn.
    move: (fo_ccond_inline_env (efl := efl) inl p.1). rewrite /EInlining.inline_program.
    destruct (EInlining.inline_env inl p.1) as [Σ' inls] eqn:e. cbn. intros hc.
    eapply fo_erel_block_mono; [|apply fo_erel_block_inline; exact h].
    intros; now apply hc.
  Qed.

  Lemma rt_forget efl wfl :
    rel_tr (ETransform.tr (forget_inlining_info_etransform efl wfl))
      (fun Σ v => Rbl s Σ.1 v) (Rbl s).
  Proof. intros p pr h. exact h. Qed.

  Lemma rt_optional b {env term eval} (o : Transform.self_transform env term eval eval) R :
    rel_tr o R R -> rel_tr (optional_self_transform b o) R R.
  Proof. destruct b => //. intros _ p pr h. exact h. Qed.

  Lemma rt_rebuild_noexp {fl efl} wf fo eta :
    rel_tr (ETransform.tr (@rebuild_wf_env_etransform_noexp fl efl wf fo eta)) (Rbl s) (RblM s).
  Proof. intros p pr hr. exact hr. Qed.

  Lemma rt_coind efl {ha hr hb hp hc hl hf} :
    rel_tr (ETransform.tr (@coinductive_to_inductive_etransform efl ha hr hb hp hc hl hf))
      (RblM s) (Rtr s).
  Proof. intros p pr h. cbn. now apply fo_erel_block_coind_trans. Qed.

  Lemma rt_push_force efl wfl :
    rel_tr (ETransform.tr (push_force_etransform efl wfl)) (Rtr s) (Rtr s).
  Proof. intros p pr h. cbn. now apply fo_erel_block_force_opt. Qed.

  Local Notation C a b := (rel_tr_compose _ _ _ _ _ _ a b).

  Lemma fo_erel_lambdabox_pipeline_tr econf :
    rel_tr (verified_lambdabox_pipeline econf) (RerM s) (Rtr s).
  Proof.
    unfold verified_lambdabox_pipeline.
    refine (C (C (rt_g2u _) (rt_strip _ _ _)) _).
    unfold verified_lambdabox_etransform.
    refine (C (C rt_rebuild_exp (rt_rmob _)) _).
    unfold verified_lambdabox_etransform_tail.
    (* Compose one transform at a time: elaborating the whole composite in
       one [refine] takes about 40s, and its proof term 25s more at Qed. *)
    refine (C _ (rt_push_force _ _)).
    refine (C _ (rt_coind _)).
    refine (C _ (rt_rebuild_noexp _ _ _)).
    refine (C _ _).
    2:{ apply rt_optional. unfold inlining_etransform.
        exact (C (rt_inline _ _ _ _ _) (rt_forget _ _)). }
    refine (C _ rt_blocks).
    refine (C _ rt_rebuild_exp).
    exact (C rt_rebuild_exp (rt_inline_projections _ _)).
  Qed.
End PipelineTr.

Lemma fo_ccond_ext (Σ Σ' : EAst.global_declarations) i n np na :
  (forall i n, EGlobalEnv.lookup_constructor Σ' i n = EGlobalEnv.lookup_constructor Σ i n) ->
  (forall kn, EGlobalEnv.is_coind Σ' kn = EGlobalEnv.is_coind Σ kn) ->
  fo_ccond Σ i n np na -> fo_ccond Σ' i n np na.
Proof.
  intros hl hc [h1 h2]. split.
  - now rewrite /EGlobalEnv.lookup_constructor_pars_args hl.
  - now rewrite hc.
Qed.

Section PipelineLboxEtaSyntacticGen.
  Import PCUICProgram.

  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable v : term.
  Variable fov : firstorder_value_gen Σ v.
  Variable econf : erasure_configuration.

  Theorem verified_lbox_eta_erasure_pipeline_firstorder_gen_value_erel pr :
    fo_erel_block fo_ctrue (compile_value_gen Σ v [])
      (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr).2.
  Proof.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, v) pr)
      as [pr1 [pr2 [pr3 ->]]].
    have herase := erase_transform_noeta_erases _ pr1.
    have hwf := correctness erase_transform_noeta _ pr1.
    have hpres := erase_transform_noeta_preserves_inductives _ pr1.
    pose proof (proj1 pr1) as [[wfe _]].
    have fo' : firstorder_value_gen
      (PCUICExpandLets.expand_lets_program (Σ, v)).1 (PCUICExpandLets.trans v) :=
      firstorder_value_gen_trans_gen Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    have ecv : compile_value_gen (PCUICExpandLets.expand_lets_program (Σ, v)).1
      (PCUICExpandLets.trans v) [] = compile_value_gen Σ v [] :=
      compile_value_gen_trans Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
    move: pr2 pr3 herase hwf hpres.
    generalize (transform erase_transform_noeta
      (PCUICExpandLets.expand_lets_program (Σ, v)) pr1).
    intros [Σer te] pr2 pr3 herase hwf hpres.
    destruct hwf as [[wfg wft] _ _].
    cbn [fst snd] in *.
    have hrel := erases_fo_erel _ Σer _ wfe fo' hpres te herase wft.
    rewrite ecv in hrel.
    set (P3 := transform lambdabox_eta_expand_transform (Σer, te) pr2) in *.
    have hrel3 : RerM (compile_value_gen Σ v []) P3.1 P3.2.
    { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
      rewrite lambdabox_eta_expand_program_spec /=.
      have h := fo_erel_eta_term Σer _ _ hrel.
      eapply fo_erel_mono; [|exact h]. intros i n np na.
      apply fo_ccond_ext.
      - intros i' n'. exact (EEtaExpand.lookup_constructor_eta_expand_env Σer i' n').
      - intros kn. apply is_coind_eta_expand_env. }
    exact (fo_erel_lambdabox_pipeline_tr _ econf _ pr3 hrel3).
  Qed.

  Corollary verified_lbox_eta_erasure_pipeline_firstorder_gen_value_nobox pr :
    ~~ has_box (compile_value_gen Σ v []) ->
    (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr).2 =
    compile_value_gen Σ v [].
  Proof.
    intros hnb.
    exact (fo_erel_block_nobox _ _ _
      (verified_lbox_eta_erasure_pipeline_firstorder_gen_value_erel pr) hnb).
  Qed.
End PipelineLboxEtaSyntacticGen.

Section PipelineLboxEtaTypedGen.
  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable t T : term.
  Variable typing : PCUICTyping.typing Σ [] t T.
  Variable foT : fo_type_inst Σ T.
  Variable v : term.
  Variable Heval : ∥ PCUICWcbvEval.eval Σ t v ∥.
  Variable econf : erasure_configuration.

  Corollary verified_lbox_eta_erasure_pipeline_fo_type_erel pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v' ∥ /\
      fo_erel_block fo_ctrue (compile_value_gen Σ v []) v'.
  Proof.
    have fov : firstorder_value_gen Σ v.
    { destruct Heval as [ev]. exact (firstorder_value_gen_eval Σ t v T HΣ typing ev foT). }
    exact (verified_lbox_eta_erasure_pipeline_firstorder_gen_erel Σ HΣ t v Heval fov econf pr).
  Qed.

  Corollary verified_lbox_eta_erasure_pipeline_fo_type_nobox pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    ~~ has_box (compile_value_gen Σ v []) ->
    ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2
      (compile_value_gen Σ v []) ∥.
  Proof.
    cbn zeta. intros hnb.
    have [v' [ev hr]] := verified_lbox_eta_erasure_pipeline_fo_type_erel pr.
    now rewrite -(fo_erel_block_nobox _ _ _ hr hnb).
  Qed.
End PipelineLboxEtaTypedGen.

Theorem verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen_erel
  (Σ : global_env_ext_map) (HΣ : PCUICTyping.wf_ext Σ) (t v : term)
  (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥) (fov : firstorder_value_gen Σ v) econf pr :
  let p := transform (verified_lbox_eta_erasure_pipeline_mapping econf) ([], (Σ, t)) pr in
  exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v' ∥ /\
    fo_erel_block fo_ctrue (compile_value_gen Σ v []) v'.
Proof.
  cbn zeta.
  rewrite (verified_lbox_eta_erasure_pipeline_mapping_transform econf Σ t pr (proj2 pr)).
  exact (verified_lbox_eta_erasure_pipeline_firstorder_gen_erel Σ HΣ t v Heval fov econf _).
Qed.

Theorem erasure_pipeline_mapping_firstorder_gen_erel econf (p : Ast.Env.program) pr v :
  let Σ1 := TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1) in
  eval_template_program_mapping ([], p) v ->
  firstorder_value_gen Σ1 (TemplateToPCUIC.trans Σ1 v) ->
  let P := run (erasure_pipeline_mapping econf) ([], p) pr in
  exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) P.1 P.2 v' ∥ /\
    fo_erel_block fo_ctrue (compile_value_gen Σ1 (TemplateToPCUIC.trans Σ1 v) []) v'.
Proof.
  intros Σ1 hev fov.
  have hpost := correctness untyped_pre_erasure_pipeline_mapping ([], p) pr.
  have [[wfp [T0 hT0]]] : ∥ TemplateProgram.wt_template_program p ∥ := proj1 (proj2 pr).
  have wfp1 : Typing.wf p.1 by apply wfp.
  destruct hpost as [_ [[[wfΣ1 _]] _]].
  destruct hev as [hev].
  have [hwft _] := TypingWf.typing_wf (Ast.Env.empty_ext p.1) wfp1 _ _ _ hT0.
  have hev0 := TemplateToPCUICWcbvEval.trans_wcbvEval (wfΣ := wfp1) _ _ wfΣ1.1 hwft hev.
  exact (verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen_erel Σ1 wfΣ1 _ _
    (sq hev0) fov econf _).
Qed.

(** Proof-free values ([fo_no_proofs]): no boxes, exact pipeline results, read-back. *)

Lemma compile_value_gen_nopf_nobox (Σ : global_env_ext) v :
  PCUICTyping.wf Σ -> firstorder_value_nopf Σ v -> ~~ has_box (compile_value_gen Σ v []).
Proof.
  intros wfΣ. move: v. apply: firstorder_value_nopf_inds.
  intros i n ui args mdecl idecl cdecl hd _ _ IH hp _.
  have hnp := pcuic_lookup_inductive_pars_declared Σ i n mdecl idecl cdecl wfΣ hd.
  rewrite (compile_value_gen_construct _ _ _ _ _ _ hp hnp) /= skipn_map.
  move: (skipn _ args) IH. induction 1 as [|a l ha _ IHl] => //=.
  now rewrite negb_orb ha IHl.
Qed.

Lemma firstorder_value_nopf_eval (Σ : global_env_ext) t v T :
  PCUICTyping.wf_ext Σ ->
  PCUICTyping.typing Σ [] t T -> PCUICWcbvEval.eval Σ t v -> fo_type_inst_nopf Σ T ->
  firstorder_value_nopf Σ v.
Proof.
  intros wf ty ev fo.
  eapply (firstorder_value_nopf_spec (wfΣ := wf.1) (wfe := wf) v T); tea.
  - eapply (PCUICClassification.subject_reduction_eval (wfΣ := wf.1)); tea.
  - now eapply PCUICWcbvEval.eval_to_value.
Qed.

Corollary verified_lbox_eta_erasure_pipeline_nopf_value (Σ : global_env_ext_map)
  (HΣ : PCUICTyping.wf_ext Σ) v (fov : firstorder_value_nopf Σ v) econf pr :
  (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr).2 = compile_value_gen Σ v [].
Proof.
  apply (verified_lbox_eta_erasure_pipeline_firstorder_gen_value_nobox Σ HΣ v
    (firstorder_value_nopf_gen _ _ fov) econf pr).
  exact (compile_value_gen_nopf_nobox Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov).
Qed.

Section PipelineLboxEtaTypedNopf.
  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable t T : term.
  Variable typing : PCUICTyping.typing Σ [] t T.
  Variable foT : fo_type_inst_nopf Σ T.
  Variable v : term.
  Variable Heval : ∥ PCUICWcbvEval.eval Σ t v ∥.
  Variable econf : erasure_configuration.

  Lemma fo_type_nopf_value : firstorder_value_nopf Σ v.
  Proof. destruct Heval as [ev]. exact (firstorder_value_nopf_eval Σ t v T HΣ typing ev foT). Qed.

  Corollary verified_lbox_eta_erasure_pipeline_fo_type_nopf pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2
      (compile_value_gen Σ v []) ∥.
  Proof.
    exact (verified_lbox_eta_erasure_pipeline_fo_type_nobox Σ HΣ t T typing
      (fo_type_inst_nopf_gen _ _ foT) v Heval econf pr
      (compile_value_gen_nopf_nobox Σ v (PCUICTyping.wf_ext_wf _ HΣ) fo_type_nopf_value)).
  Qed.
End PipelineLboxEtaTypedNopf.

Theorem erasure_pipeline_mapping_nopf econf (p : Ast.Env.program) pr v :
  let Σ1 := TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1) in
  eval_template_program_mapping ([], p) v ->
  firstorder_value_nopf Σ1 (TemplateToPCUIC.trans Σ1 v) ->
  let P := run (erasure_pipeline_mapping econf) ([], p) pr in
  ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) P.1 P.2
    (compile_value_gen Σ1 (TemplateToPCUIC.trans Σ1 v) []) ∥.
Proof.
  intros Σ1 hev fov. cbv zeta.
  have [v' [ev hr]] := erasure_pipeline_mapping_firstorder_gen_erel econf p pr v hev
    (firstorder_value_nopf_gen _ _ fov).
  have hpost := correctness untyped_pre_erasure_pipeline_mapping ([], p) pr.
  destruct hpost as [_ [[[wfΣ1 _]] _]].
  have hnb := compile_value_gen_nopf_nobox Σ1 _ (PCUICTyping.wf_ext_wf _ wfΣ1) fov.
  now rewrite -(fo_erel_block_nobox _ _ _ hr hnb).
Qed.

(** Read-back with full information: [readback_at] (type-directed, recovering parameters and
  universe instances from [T]) inverts [compile_value_gen] on proof-free values. *)
Lemma readback_at_compile_value_gen (Σ : global_env_ext) T v :
  PCUICTyping.wf Σ -> firstorder_value_nopf Σ v -> fo_value_at Σ T v ->
  readback_at Σ T (compile_value_gen Σ v []) = Some v.
Proof.
  intros wfΣ fov h. rewrite compile_value_gen_nopf //. now apply readback_at_compile.
Qed.

Corollary verified_lbox_eta_erasure_pipeline_fo_type_nopf_readback (Σ : global_env_ext_map)
  (HΣ : PCUICTyping.wf_ext Σ) t T (typing : PCUICTyping.typing Σ [] t T)
  (foT : fo_type_inst_nopf Σ T) v (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥)
  (hv : fo_value_at Σ T v) econf pr :
  let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
  exists w, ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 w ∥ /\
    readback_at Σ T w = Some v.
Proof.
  exists (compile_value_gen Σ v []). split.
  - exact (verified_lbox_eta_erasure_pipeline_fo_type_nopf Σ HΣ t T typing foT v Heval econf pr).
  - apply readback_at_compile_value_gen => //; [exact (PCUICTyping.wf_ext_wf _ HΣ)|].
    exact (fo_type_nopf_value Σ HΣ t T typing foT v Heval).
Qed.

(** Untyped injectivity: equal compilations agree up to parameters and universe instances. *)
Inductive fo_eq_upto_params (Σ : global_env) : term -> term -> Prop :=
| fo_eq_upto_params_C i n u u' npars args args' :
  pcuic_lookup_inductive_pars Σ i = Some npars ->
  npars <= #|args| -> #|args| = #|args'| ->
  Forall2 (fo_eq_upto_params Σ) (skipn npars args) (skipn npars args') ->
  fo_eq_upto_params Σ (mkApps (tConstruct i n u) args) (mkApps (tConstruct i n u') args').

Lemma Forall2_map_inj {A B} (f : A -> B) (Q : A -> Prop) (R : A -> A -> Prop) l l' :
  Forall (fun a => forall b, Q b -> f a = f b -> R a b) l -> Forall Q l' ->
  List.map f l = List.map f l' -> Forall2 R l l'.
Proof.
  induction 1 as [|a l ha _ IH] in l' |- *; intros hq e; destruct l' as [|b l'];
    cbn in e; try discriminate; [constructor|].
  depelim hq. injection e as e1 e2. constructor; [now apply ha|now apply IH].
Qed.

Lemma compile_value_gen_inj (Σ : global_env_ext) v v' :
  PCUICTyping.wf Σ -> firstorder_value_nopf Σ v -> firstorder_value_nopf Σ v' ->
  compile_value_gen Σ v [] = compile_value_gen Σ v' [] -> fo_eq_upto_params Σ v v'.
Proof.
  intros wfΣ fov. move: v fov v'. apply: firstorder_value_nopf_inds.
  intros i n ui args mdecl idecl cdecl hd hl _ IH hp _ v' fov'.
  destruct fov' as [i' n' ui' args' mdecl' idecl' cdecl' hd' hl' hf' hp' _].
  have hnp := pcuic_lookup_inductive_pars_declared Σ i n mdecl idecl cdecl wfΣ hd.
  have hnp' := pcuic_lookup_inductive_pars_declared Σ i' n' mdecl' idecl' cdecl' wfΣ hd'.
  rewrite (compile_value_gen_construct _ _ _ _ _ _ hp hnp)
    (compile_value_gen_construct _ _ _ _ _ _ hp' hnp').
  move=> [= ei en e]. subst i' n'.
  rewrite hnp in hnp'. injection hnp' as enp. rewrite -enp in e hf'.
  have hlen := f_equal (@List.length _) e. rewrite !length_skipn !length_map in hlen.
  econstructor; tea; [lia|lia|].
  rewrite !skipn_map in e.
  exact (Forall2_map_inj _ _ _ _ _ IH hf' e).
Qed.
