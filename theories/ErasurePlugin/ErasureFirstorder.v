(* Distributed under the terms of the MIT license. *)
(** * First-order values through MetaRocq's untyped erasure pipeline, from Template programs

    MetaRocq's [ErasureCorrectness.verified_erasure_pipeline_theorem] states that, for a PCUIC
    program of a first-order inductive type, the verified erasure pipeline computes the erasure
    of its value. This file proves a Template-level variant of it, for the untyped pipeline
    [Erasure.erasure_pipeline_mapping], with any inductive mapping, in terms of the
    observational relation of the pipeline. That pipeline does not eta-expand Template programs:
    it eta-expands the erased program on λ□ ([ETransform.lambdabox_eta_expand_transform]). The
    proof is a composition of:

    - a Template-level notion of first-order inductive types ([firstorder_ind], mirroring
      [PCUICFirstorder]) and of axiom-free environments, preserved by the translation to PCUIC
      ([trans_firstorder_ind], [trans_axiom_free]);
    - the PCUIC-level result for [verified_lbox_eta_erasure_pipeline]
      ([verified_lbox_eta_erasure_pipeline_firstorder]): erasure maps the first-order value to
      [compile_value_erase v []] ([erases_firstorder']), a tree of fully applied constructors
      ([erase_ctor_tree]), which the λ□ eta-expansion leaves unchanged
      ([EEtaExpandSim.eta_value_rel_ctor_tree]); the rest of the λ□ pipeline then computes
      [compile_value_box] of it ([obseq_lambdabox_firstorder]). Its corollaries
      [verified_lbox_eta_erasure_pipeline_theorem] and
      [verified_lbox_eta_erasure_pipeline_firstorder_evalue_block] are the analogues of
      [verified_erasure_pipeline_theorem] and [verified_erasure_pipeline_firstorder_evalue_block],
      without the expandedness hypotheses ([lbox_eta_precond]);
    - its extension to the mapping variant [verified_lbox_eta_erasure_pipeline_mapping]
      ([verified_lbox_eta_erasure_pipeline_mapping_firstorder]): the passes up to the λ□
      eta-expansion are the same ([lbox_eta_prefix_firstorder]), then the renumbering of
      constructors by the mapping [m] keeps the value first-order ([firstorder_evalue_reorder],
      [firstorder_ind_value_reorder]) and commutes with its translation to blocks
      ([compile_evalue_box_strip_reorder]), so the value is [compile_value_box_mapping m], the
      renumbering of [compile_value_box].

    The final theorem is [erasure_pipeline_mapping_firstorder]. Besides the erased value, it
    states that this value is a first-order value of the erased environment
    ([firstorder_evalue_block]) none of whose constructors belongs to a coinductive type
    ([EFirstorder.firstorder_ind_value]). It does not depend on the axioms on Template
    eta-expansion ([Erasure.assume_welltyped_template_program_expansion]).

    The last section describes the passes that may follow MetaRocq's pipeline on first-order
    values: constant-to-value translation, lazy and box implementation and the translation of
    coinductive types leave them unchanged, while
    unboxing unboxes their singleton constructors ([unbox_fo]). *)

From Stdlib Require Import Program ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Transform.
From MetaRocq.Template Require Import Ast Typing WcbvEval EtaExpand TemplateProgram.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC TemplateToPCUICCorrectness
  TemplateToPCUICWcbvEval PCUICTransform.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICFirstorder PCUICClassification
  PCUICWcbvEval PCUICProgram.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnvImpl.
From MetaRocq.Erasure Require EAst EGlobalEnv ErasureFunctionProperties EReorderCstrs.
From MetaRocq.Erasure Require Import EFirstorder.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure ErasureCorrectness.
From MetaRocq.ErasurePlugin.transforms Require Import RebuildWfEnv ReorderCstrs.
From MetaRocq.Erasure Require EEnvMap EConstantsToValues EImplementBox EImplementLazyForce
  ECoInductiveToInductive EUnboxing.
From MetaRocq.SafeChecker Require PCUICSafeReduce.
From MetaRocq.Erasure Require EEtaExpand EEtaExpandSim.

Import PCUICProgram Common.Transform.Transform.

Local Set Warnings "-notation-overridden".

#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

(** ** First-order inductive types in Template programs

    These definitions mirror the ones of [PCUICFirstorder] on Template environments. *)

Section TemplateFirstorder.
  Context {Σb : list (kername × bool)}.

  Definition firstorder_type (n k : nat) (t : term) :=
    match (AstUtils.decompose_app t).1, (AstUtils.decompose_app t).2 with
    | tInd (mkInd nm i) u, [] =>
      match PCUICFirstorder.plookup_env Σb nm with Some b => b | None => false end
    | tRel i, [] => (k <=? i) && (i <? n + k)
    | _, _ => false
    end.

  Definition firstorder_con mind (c : constructor_body) :=
    let inds := #|mind.(ind_bodies)| in
    alli (fun k '({| decl_body := b ; decl_type := t ; decl_name := n|}) =>
      firstorder_type inds k t) 0
      (List.rev (c.(cstr_args) ++ mind.(ind_params)))%list.

  Definition firstorder_oneind mind (ind : one_inductive_body) :=
    forallb (firstorder_con mind) ind.(ind_ctors) && negb (Universe.is_propositional (ind_univ ind)).

  Definition firstorder_mutind (mind : mutual_inductive_body) :=
    ~~ (mind.(ind_finite) == CoFinite) &&
    forallb (firstorder_oneind mind) mind.(ind_bodies).

End TemplateFirstorder.

Definition firstorder_ind (Σ : global_env) (Σb : list (kername × bool)) (i : inductive) :=
  match lookup_env Σ (inductive_mind i) with
  | Some (InductiveDecl mind) => @firstorder_mutind Σb mind
  | _ => false
  end.

Fixpoint firstorder_env' (Σ : global_declarations) :=
  match Σ with
  | nil => []
  | (nm, ConstantDecl _) :: Σ' =>
    let Σb := firstorder_env' Σ' in
    ((nm, false) :: Σb)
  | (nm, InductiveDecl mind) :: Σ' =>
    let Σb := firstorder_env' Σ' in
    ((nm, @firstorder_mutind Σb mind) :: Σb)
  end.

Definition firstorder_env (Σ : global_env) :=
  firstorder_env' Σ.(declarations).

(** Template programs without axioms *)
Definition axiom_free (Σ : global_env) :=
  forall c decl, declared_constant Σ c decl -> cst_body decl <> None.


Lemma firstorder_con_types {Σb} mind c :
  @firstorder_con Σb mind c =
  alli (fun k t => @firstorder_type Σb #|ind_bodies mind| k t) 0
    (map decl_type (List.rev (cstr_args c ++ ind_params mind))).
Proof.
  rewrite /firstorder_con alli_map. apply alli_ext => k [] //.
Qed.


(** *** Preservation by the translation to PCUIC *)

Module PE := PCUICAst.PCUICEnvironment.

Lemma trans_global_env_lookup (Σ : global_env) kn :
  match lookup_env Σ kn with
  | Some d => exists Σ', PE.lookup_env (trans_global_env Σ) kn = Some (trans_global_decl Σ' d)
  | None => PE.lookup_env (trans_global_env Σ) kn = None
  end.
Proof.
  destruct Σ as [univs decls retro].
  rewrite /lookup_env /PE.lookup_env /trans_global_env /=.
  induction decls as [|[kn' d] decls IH] => //=.
  destruct (kn == kn') => //. now eexists.
Qed.

Lemma trans_firstorder_type {Σb Σb'} T n k t :
  (forall kn, PCUICFirstorder.plookup_env Σb kn = Some true ->
    PCUICFirstorder.plookup_env Σb' kn = Some true) ->
  @firstorder_type Σb n k t -> @PCUICFirstorder.firstorder_type Σb' n k (trans T t).
Proof.
  intros hle. rewrite /firstorder_type /PCUICFirstorder.firstorder_type.
  destruct t => //=.
  - destruct args; [|by destruct t0 => //=; destruct ind]. cbn. destruct t0 => //=.
    destruct ind as [nm i]. destruct PCUICFirstorder.plookup_env as [[]|] eqn:hl => //.
    now rewrite (hle _ hl).
  - destruct ind as [nm i]. destruct PCUICFirstorder.plookup_env as [[]|] eqn:hl => //.
    now rewrite (hle _ hl).
Qed.

Lemma pcuic_firstorder_con_types {Σb} mind c :
  @PCUICFirstorder.firstorder_con Σb mind c =
  alli (fun k t => @PCUICFirstorder.firstorder_type Σb #|PE.ind_bodies mind| k t) 0
    (map decl_type (List.rev (PE.cstr_args c ++ PE.ind_params mind))).
Proof.
  rewrite /PCUICFirstorder.firstorder_con alli_map. apply alli_ext => k [] //.
Qed.

Lemma map_decl_type_trans_local T Γ :
  map decl_type (trans_local T Γ) = map (trans T) (map decl_type Γ).
Proof. rewrite /trans_local !map_map //. Qed.

Lemma trans_firstorder_mutind {Σb Σb'} T m :
  (forall kn, PCUICFirstorder.plookup_env Σb kn = Some true ->
    PCUICFirstorder.plookup_env Σb' kn = Some true) ->
  @firstorder_mutind Σb m -> @PCUICFirstorder.firstorder_mutind Σb' (trans_minductive_body T m).
Proof.
  intros hle. rewrite /firstorder_mutind /PCUICFirstorder.firstorder_mutind /=.
  move/andP => [-> hb] /=. rewrite forallb_map. solve_all.
  move: H. rewrite /firstorder_oneind /PCUICFirstorder.firstorder_oneind /=.
  move/andP => [hc ->]. rewrite andb_true_r forallb_map. solve_all.
  move: H. rewrite firstorder_con_types pcuic_firstorder_con_types /= length_map.
  rewrite !map_rev !map_app !map_decl_type_trans_local -!map_app -map_rev alli_map.
  rewrite -map_rev alli_map -map_rev alli_map.
  apply alli_impl => k ty. now apply trans_firstorder_type.
Qed.

Lemma trans_firstorder_env' (Σ : global_env) :
  forall kn, PCUICFirstorder.plookup_env (firstorder_env Σ) kn = Some true ->
  PCUICFirstorder.plookup_env
    (PCUICFirstorder.firstorder_env' (PE.declarations (trans_global_env Σ))) kn = Some true.
Proof.
  destruct Σ as [univs decls retro]. rewrite /firstorder_env /trans_global_env /=.
  induction decls as [|[kn' []] decls IH] => kn //=.
  - destruct (kn == kn') => //. apply IH.
  - destruct (kn == kn'); [|apply IH]. intros [= h]. f_equal.
    eapply trans_firstorder_mutind; [exact IH|exact h].
Qed.

Lemma trans_firstorder_ind (Σ : global_env) univs i :
  firstorder_ind Σ (firstorder_env Σ) i ->
  PCUICFirstorder.firstorder_ind (trans_global (Σ, univs))
    (PCUICFirstorder.firstorder_env (trans_global (Σ, univs))) i.
Proof.
  rewrite /firstorder_ind /PCUICFirstorder.firstorder_ind /=.
  have := trans_global_env_lookup Σ (inductive_mind i).
  destruct lookup_env as [[|m]|] => //. intros [Σ' ->] => /=.
  eapply trans_firstorder_mutind, trans_firstorder_env'.
Qed.

Lemma trans_axiom_free (Σ : global_env) :
  axiom_free Σ -> PCUICClassification.axiom_free (trans_global_env Σ).
Proof.
  destruct Σ as [univs decls retro].
  rewrite /axiom_free /PCUICClassification.axiom_free /declared_constant
    /PCUICAst.declared_constant /trans_global_env /=.
  induction decls as [|[kn' d] decls IH] => /= ax c decl //.
  intros [heq|hin].
  - destruct d as [cb|m]; cbn in heq; try discriminate. injection heq as <- <-.
    move: (ax kn' cb (or_introl eq_refl)). cbn. now destruct cst_body.
  - refine (IH _ c decl hin). intros c' d' hin'. apply (ax c' d'). now right.
Qed.

Lemma reorder_nil t : EReorderCstrs.reorder [] t = t.
Proof.
  induction t using EInduction.term_forall_list_ind; simp reorder; f_equal; solve_all.
  rewrite /EReorderCstrs.reorder_branches /=. solve_all.
Qed.

Lemma reorder_env_nil Σ : EReorderCstrs.reorder_env [] Σ = Σ.
Proof.
  rewrite /EReorderCstrs.reorder_env.
  induction Σ as [|[kn []] Σ IH] => //=; rewrite IH; f_equal.
  - rewrite /EReorderCstrs.reorder_decl /= /EReorderCstrs.reorder_constant_decl.
    destruct c as [[b|]] => //=. now rewrite reorder_nil.
  - rewrite /EReorderCstrs.reorder_decl /= /EReorderCstrs.reorder_inductive_decl.
    destruct m as [fin np bds]; cbn. do 3 f_equal.
    rewrite /EReorderCstrs.reorder_one_ind /=. clear. rewrite /mapi. generalize 0.
    induction bds => //= n. now rewrite IHbds.
Qed.

Lemma transform_eq {env env' term term' value value' : Type} {eval eval'}
  (o : Transform.t env env' term term' value value' eval eval') x y px py :
  x = y -> transform o x px = transform o y py.
Proof. intros ->. f_equal. apply proof_irrelevance. Qed.

Lemma obseq_eq {env env' term term' value value' : Type} {eval eval'}
  (o : Transform.t env env' term term' value value' eval eval') x y px py p1 p2 v1 v2 v' :
  x = y -> p1 = p2 -> v1 = v2 -> obseq o x px p1 v1 v' -> obseq o y py p2 v2 v'.
Proof. intros -> -> ->. now have -> : px = py by apply proof_irrelevance. Qed.

Lemma obseq_compose_inv {env env' env'' term term' term'' value value' value'' : Type}
  {eval : Transform.program env term -> value -> Prop}
  {eval' : Transform.program env' term' -> value' -> Prop}
  {eval'' : Transform.program env'' term'' -> value'' -> Prop}
  (o : Transform.t env env' term term' value value' eval eval')
  (o' : Transform.t env' env'' term' term'' value' value'' eval' eval'') hpp g pr g' v v' :
  obseq (Transform.compose o o' hpp) g pr g' v v' ->
  exists v'', obseq o g pr (run o g pr) v v'' /\
    obseq o' (run o g pr) (hpp _ (correctness o _ pr)) g' v'' v'.
Proof. intros [v'' [h1 h2]]. now exists v''. Qed.

Lemma compile_value_box_ext Σ Σ' t acc :
  (forall ind, pcuic_lookup_inductive_pars Σ ind = pcuic_lookup_inductive_pars Σ' ind) ->
  compile_value_box Σ t acc = compile_value_box Σ' t acc.
Proof.
  intros hΣ. induction t in acc |- *; cbn => //.
  - rewrite IHt1 IHt2 //.
  - now rewrite hΣ.
Qed.

(** The λ□ value of a first-order value [v] once the constructors are
    renumbered by the inductives mapping [m]: what the [_mapping]
    pipelines produce. With [m = []] it is [compile_value_box Σ v []]. *)
Definition compile_value_box_mapping (m : EProgram.inductives_mapping) Σ (v : PCUICAst.term) : EAst.term :=
  EReorderCstrs.reorder m (compile_value_box Σ v []).

(** ** Renumbering constructors preserves first-order values *)

Lemma lookup_constructor_pars_args_reorder Σ m i n :
  EReorderCstrs.wf_inductives_mapping Σ m ->
  EGlobalEnv.lookup_constructor_pars_args (EReorderCstrs.reorder_env m Σ) i
    (EReorderCstrs.lookup_constructor_ordinal m i n) =
  EGlobalEnv.lookup_constructor_pars_args Σ i n.
Proof.
  move=> wfm.
  rewrite /EGlobalEnv.lookup_constructor_pars_args -(EReorderCstrs.lookup_constructor_reorder Σ m wfm).
  by case: EGlobalEnv.lookup_constructor => [[[mib oib] c]|].
Qed.

Lemma lookup_inductive_pars_reorder Σ m kn :
  EGlobalEnv.lookup_inductive_pars (EReorderCstrs.reorder_env m Σ) kn =
  EGlobalEnv.lookup_inductive_pars Σ kn.
Proof.
  rewrite /EGlobalEnv.lookup_inductive_pars /EGlobalEnv.lookup_minductive EReorderCstrs.lookup_env_reorder.
  by case: EGlobalEnv.lookup_env => [[]|].
Qed.

Lemma firstorder_evalue_reorder Σ m t :
  EReorderCstrs.wf_inductives_mapping Σ m ->
  firstorder_evalue Σ t ->
  firstorder_evalue (EReorderCstrs.reorder_env m Σ) (EReorderCstrs.reorder m t).
Proof.
  move=> wfm; move: t; apply: firstorder_evalue_elim => ind n args npars nargs hl _ ih hlen.
  rewrite EReorderCstrs.optimize_mkApps.
  change (EReorderCstrs.reorder m (EAst.tConstruct ind n [])) with
    (EAst.tConstruct ind (EReorderCstrs.lookup_constructor_ordinal m ind n) []).
  econstructor.
  - rewrite lookup_constructor_pars_args_reorder //. exact hl.
  - rewrite -map_skipn. by apply Forall_map.
  - by rewrite length_map.
Qed.

Lemma firstorder_ind_value_reorder Σ m t :
  EFirstorder.firstorder_ind_value Σ t ->
  EFirstorder.firstorder_ind_value (EReorderCstrs.reorder_env m Σ) (EReorderCstrs.reorder m t).
Proof.
  move: t; apply: EFirstorder.firstorder_ind_value_rect => ind c args hco _ ih.
  change (EReorderCstrs.reorder m (EAst.tConstruct ind c args)) with
    (EAst.tConstruct ind (EReorderCstrs.lookup_constructor_ordinal m ind c) (map (EReorderCstrs.reorder m) args)).
  constructor; first by rewrite EReorderCstrs.is_coind_reorder.
  exact (All_map ih).
Qed.

Import EEnvMap.

Lemma compile_evalue_box_strip_reorder (Σ Σ' : GlobalContextMap.t) m t :
  GlobalContextMap.global_decls Σ' = EReorderCstrs.reorder_env m (GlobalContextMap.global_decls Σ) ->
  EReorderCstrs.wf_inductives_mapping Σ m ->
  firstorder_evalue Σ t ->
  ERemoveParams.compile_evalue_box_strip Σ' (EReorderCstrs.reorder m t) [] =
  EReorderCstrs.reorder m (ERemoveParams.compile_evalue_box_strip Σ t []).
Proof.
  move=> eΣ wfm; move: t; apply: firstorder_evalue_elim => ind n args npars nargs hl _ ih hlen.
  have hp := lookup_constructor_pars_args_lookup_inductive_pars _ _ _ _ _ hl.
  rewrite EReorderCstrs.optimize_mkApps.
  change (EReorderCstrs.reorder m (EAst.tConstruct ind n [])) with
    (EAst.tConstruct ind (EReorderCstrs.lookup_constructor_ordinal m ind n) []).
  rewrite (ERemoveParams.compile_evalue_box_strip_mkApps (npars := npars)).
  { by rewrite GlobalContextMap.lookup_inductive_pars_spec eΣ lookup_inductive_pars_reorder. }
  rewrite (ERemoveParams.compile_evalue_box_strip_mkApps (npars := npars)).
  { by rewrite GlobalContextMap.lookup_inductive_pars_spec. }
  rewrite !app_nil_r.
  change (EReorderCstrs.reorder m (EAst.tConstruct ind n ?l)) with
    (EAst.tConstruct ind (EReorderCstrs.lookup_constructor_ordinal m ind n) (map (EReorderCstrs.reorder m) l)).
  f_equal. rewrite map_map -!map_skipn map_map.
  apply map_ext_Forall. exact ih.
Qed.

Lemma erase_preserves_inductives_eta_env_gen Σ Σ0 Σ' :
  erase_preserves_inductives Σ Σ' ->
  erase_preserves_inductives Σ (EEtaExpand.eta_env_gen Σ0 Σ').
Proof.
  intros h kn decl decl' hl hl'. rewrite EEtaExpand.lookup_env_eta_env_gen in hl.
  destruct (EGlobalEnv.lookup_env Σ' kn) as [[]|] eqn:hl0; cbn in hl; try discriminate.
  noconf hl. eapply h; tea.
Qed.

Lemma verified_lambdabox_pipeline_env_irrel econf p p' pr pr' :
  p.1 = p'.1 ->
  (transform (verified_lambdabox_pipeline econf) p pr).1 =
  (transform (verified_lambdabox_pipeline econf) p' pr').1.
Proof.
  intros e. unfold verified_lambdabox_pipeline.
  cbn [transform compose]. unfold run, time.
  apply (ETransform.transform_env_irrel (verified_lambdabox_etransform econf)).
  cbn [transform compose]. unfold run, time.
  cbn [transform GuardedToUnguardedFix.guarded_to_unguarded_fix
    RemoveParams.remove_params_optimization ERemoveParams.strip_program fst snd].
  destruct p as [Σ t], p' as [Σ' t']. cbn in e |- *. subst Σ'.
  f_equal. all: try apply EEnvMap.GlobalContextMap.make_irrel.
Qed.

Lemma transform_lambda_box_fo_evalue_block
  (p : Transform.program EEnvMap.GlobalContextMap.t EAst.term) econf pre :
  firstorder_evalue p.1 p.2 ->
  EFirstorder.firstorder_ind_value p.1
    (EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip p.1 p.2) []) ->
  let tr := transform (verified_lambdabox_pipeline econf) p pre in
  firstorder_evalue_block tr.1 tr.2 /\ ∥ EFirstorder.firstorder_ind_value tr.1 tr.2 ∥.
Proof.
  destruct p as [Σer p]. cbn [fst snd].
  intros fo foi.
  unfold verified_lambdabox_pipeline.
  cbn [transform compose]. unfold run, time.
  set (E := verified_lambdabox_etransform econf).
  match goal with
  | |- context [transform (ETransform.tr E) ?q ?hq] =>
    set (Q := q) in *; set (HQ := hq) in *
  end.
  have foq : fo_evalue Q by exact (fo_evalue_strip Σer p fo foi).
  rewrite (ETransform.transform_fo E _ HQ foq).
  exact (ETransform.preserves_fo E Q HQ foq).
Qed.

Section pipeline_obseq_lbox_eta.
  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.
  Variable t : PCUICAst.term.
  Variable axfree : PCUICClassification.axiom_free Σ.
  Variable v : PCUICAst.term.
  Variable i : Kernames.inductive.
  Variable u : Levels.Instance.t.
  Variable args : list PCUICAst.term.
  Variable Normalisation : (forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ).
  Variable typing : ∥PCUICTyping.typing Σ [] t (PCUICAst.mkApps (PCUICAst.tInd i u) args)∥.
  Variable fo : @PCUICFirstorder.firstorder_ind Σ (PCUICFirstorder.firstorder_env Σ) i.
  Variable Heval : ∥PCUICWcbvEval.eval Σ t v∥.
  Variable econf : erasure_configuration.

  Let v_t := compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].

  (** What the passes up to η-expansion make of [v]: a first-order value, well formed
      and expanded, whose translation to blocks is [v_t]. *)
  Lemma lbox_eta_prefix_firstorder (P1 : Transform.program global_env_ext_map PCUICAst.term)
    (P2 P3 : Transform.program GlobalContextMap.t EAst.term) prE v2 v3 :
    P1 = PCUICExpandLets.expand_lets_program (Σ, t) ->
    P2 = transform (erase_transform_noeta (guard := fake_guard_impl)) P1 prE ->
    P3 = lambdabox_eta_expand_program P2 ->
    post (erase_transform_noeta (guard := fake_guard_impl)) P2 ->
    post lambdabox_eta_expand_transform P3 ->
    Extract.erases P1.1 [] (PCUICExpandLets.trans v) v2 ->
    EEtaExpandSim.eta_value_rel P2.1 v2 v3 /\ ∥ EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) (EEtaExpand.eta_expand_env P2.1) v3 ∥ ->
    [/\ firstorder_evalue P3.1 v3,
      @EWellformed.wellformed EWellformed.all_env_flags P3.1 0 v3,
      EEtaExpandedFix.expanded P3.1 [] v3,
      EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 v3) [] = v_t &
      ∥ EFirstorder.firstorder_ind_value P3.1 v_t ∥].
  Proof.
    move=> eP1 eP2 eP3 hpost2 hpost3 obsR obsE.
    subst P1. set (P1 := PCUICExpandLets.expand_lets_program (Σ, t)) in *.
    (* Let expansion *)
    have hv := fo_v Σ HΣ t v i u args typing fo Heval.
    have eqtr : PCUICExpandLets.trans v = v.
    { clear -hv. move: v hv. eapply PCUICFirstorder.firstorder_value_inds.
      intros. rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
      f_equal. ELiftSubst.solve_all. }
    have hvt : PCUICFirstorder.firstorder_value (PCUICExpandLets.trans_global_env Σ.1, Σ.2) [] v.
    { eapply PCUICExpandLetsCorrectness.expand_lets_preserves_fo in hv; eauto. now rewrite eqtr in hv. }
    have wft : PCUICTyping.wf_ext (PCUICExpandLets.trans_global Σ).
    { exact (@PCUICExpandLetsCorrectness.trans_wf_ext extraction_checker_flags Σ HΣ). }
    rewrite eqtr in obsR.
    (* Erasure *)
    have ev2 : v2 = ErasureFunctionProperties.compile_value_erase v [].
    { eapply ErasureFunctionProperties.erases_firstorder'; [|exact hvt|exact obsR].
      exact wft. }
    subst v2.
    destruct typing as [ty], Heval as [ev].
    have nin : PCUICSN.NormalizationIn P1.1.
    { apply Normalisation. exact wft. }
    have ty1 : PCUICTyping.typing P1.1 [] P1.2
      (PCUICAst.mkApps (PCUICAst.tInd i u) (map PCUICExpandLets.trans args)).
    { pose proof (PCUICExpandLetsCorrectness.expand_lets_sound ty) as X1.
      rewrite PCUICExpandLetsCorrectness.trans_mkApps in X1. exact X1. }
    have ax1 : PCUICClassification.axiom_free P1.1.
    { now eapply (PCUICExpandLetsCorrectness.trans_axiom_free Σ). }
    have fo1 : PCUICFirstorder.firstorder_ind P1.1 (PCUICFirstorder.firstorder_env P1.1) i.
    { cbn. eapply (PCUICExpandLetsCorrectness.trans_firstorder_ind Σ); eauto. }
    have ev1 : PCUICWcbvEval.eval P1.1 P1.2 v.
    { rewrite -eqtr. cbn.
      unshelve eapply (PCUICExpandLetsCorrectness.trans_wcbveval (cf := extraction_checker_flags)
        (Σ := (Σ.1, Σ.2))).
      all: first [exact ev | apply HΣ | now eapply PCUICExpandLetsCorrectness.trans_wf, HΣ
        | now eapply PCUICClosedTyp.subject_closed in ty]. }
    destruct (erase_tranform_noeta_firstorder (p := P1) (pr := prE) (normalization_in := nin)
      ty1 ax1 fo1 ev1 P2 (eq_sym eP2)) as (hpres & [ev2] & fo2).
    destruct hpost2 as [[wfg2 wft2] lf2 lft2].
    have wfv2 : @EWellformed.wellformed EWellformed.all_env_flags P2.1 0 (ErasureFunctionProperties.compile_value_erase v [])
      := @EWcbvEval.eval_wellformed EWellformed.all_env_flags EWcbvEval.default_wcbv_flags P2.1 eq_refl wfg2 _ _ wft2 ev2.
    have ctor2 : EEtaExpandSim.ctor_tree P2.1 (ErasureFunctionProperties.compile_value_erase v []).
    { exact (erase_ctor_tree (PCUICExpandLets.trans_global Σ) P2.1 v (fst wft) hvt hpres). }
    (* η-expansion *)
    destruct obsE as [rel [val3]].
    have e3 : v3 = ErasureFunctionProperties.compile_value_erase v [].
    { eapply EEtaExpandSim.eta_value_rel_ctor_tree; tea. }
    subst v3.
    set (w := ErasureFunctionProperties.compile_value_erase v []) in *.
    have hP3 : P3.1 = EEnvMap.GlobalContextMap.make (EEtaExpand.eta_expand_env P2.1)
      (eta_expand_env_fresh_globals _ _ (EEnvMap.GlobalContextMap.wf P2.1)).
    { rewrite eP3 lambdabox_eta_expand_program_spec //. }
    have fo3 : firstorder_evalue P3.1 w.
    { rewrite hP3. exact (firstorder_evalue_eta_expand_env _ _ fo2). }
    have hpres3 : erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) P3.1.
    { rewrite hP3 /= EEtaExpand.eta_expand_env_spec. exact (erase_preserves_inductives_eta_env_gen _ _ _ hpres). }
    have wf3 : @EWellformed.wellformed EWellformed.all_env_flags P3.1 0 w.
    { rewrite hP3. exact (@EEtaExpandSim.ctor_tree_wellformed_eta_env EWellformed.all_env_flags P2.1 w
           eq_refl eq_refl eq_refl eq_refl wfv2 ctor2). }
    have exp3 : EEtaExpandedFix.expanded P3.1 [] w.
    { apply (@EEtaExpandSim.ctor_tree_expanded EWellformed.all_env_flags P3.1 w eq_refl eq_refl wf3).
      rewrite hP3 /= EEtaExpand.eta_expand_env_spec. exact (EEtaExpandSim.ctor_tree_eta_env_gen P2.1 P2.1 w ctor2). }
    have E : EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 w) [] = v_t.
    { rewrite compile_evalue_strip //. subst w v_t.
      apply (compile_evalue_erase (PCUICExpandLets.trans_global Σ) P3.1) => //. apply wft. }
    have foi := v_t_firstorder_ind Σ HΣ t v i u args (sq ty) fo (sq ev) _ hpres3.
    by split.
  Qed.

  Lemma verified_lbox_eta_erasure_pipeline_firstorder pr v' :
    obseq (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr
      (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr) v v' ->
    let Σ' := (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr).1 in
    v' = v_t /\ firstorder_evalue_block Σ' v' /\ ∥ EFirstorder.firstorder_ind_value Σ' v' ∥.
  Proof.
    intros obs Σ'. subst Σ'.
    unfold verified_lbox_eta_erasure_pipeline in *.
    apply obseq_compose_inv in obs as (v3 & obs3 & obsL).
    apply obseq_compose_inv in obs3 as (v2 & obs2 & obsE).
    apply obseq_compose_inv in obs2 as (v1 & obs1 & obsR).
    cbn [obseq pcuic_expand_lets_transform_noeta erase_transform_noeta lambdabox_eta_expand_transform] in obs1, obsR, obsE.
    cbn [transform compose].
    set (P1 := run (pcuic_expand_lets_transform_noeta _) (Σ, t) pr) in *.
    set (P2 := run (Transform.compose _ erase_transform_noeta _) (Σ, t) pr) in *.
    match type of obsL with obseq _ ?P _ _ _ _ => set (P3 := P) in * end.
    have hpost2 : post erase_transform_noeta P2
      by match goal with [ P2 := run ?o ?p ?h |- _ ] => exact (correctness o p h) end.
    have hpost3 : post lambdabox_eta_expand_transform P3
      by match goal with [ P3 := run ?o ?p ?h |- _ ] => exact (correctness o p h) end.
    have [prE eP2] : exists prE, P2 = transform erase_transform_noeta P1 prE := ex_intro _ _ eq_refl.
    have eP3 : P3 = lambdabox_eta_expand_program P2 := eq_refl.
    have eP1 : P1 = PCUICExpandLets.expand_lets_program (Σ, t) := eq_refl.
    subst v1.
    have [fo3 wf3 exp3 E [foi]] :=
      lbox_eta_prefix_firstorder P1 P2 P3 prE v2 v3 eP1 eP2 eP3 hpost2 hpost3 obsR obsE.
    destruct hpost3 as [[wfg3 _] [expg3 _]].
    have prw : pre (verified_lambdabox_pipeline econf) (P3.1, v3).
    { split; split; cbn; tea. }
    (* λ□ pipeline *)
    rewrite -E in foi.
    have hv' : (transform (verified_lambdabox_pipeline econf) (P3.1, v3) prw).2 = v'.
    { eapply obseq_lambdabox_firstorder; [|exact obsL|exact fo3|exact foi|exact foi].
      cbn. intros kn d h; exact h. }
    have eenv := fun pr' => verified_lambdabox_pipeline_env_irrel econf (P3.1, v3) P3 prw pr' eq_refl.
    destruct (transform_lambda_box_fo_evalue_block (P3.1, v3) econf prw fo3 foi) as [blk [foiv]].
    move: blk foiv. cbn zeta. rewrite hv'. move=> blk foiv.
    unfold run, time in *.
    split; [|split].
    - rewrite -hv' (transform_lambda_box_firstorder P3.1 econf v3 prw fo3 foi). exact E.
    - erewrite <- eenv. exact blk.
    - erewrite <- eenv. exact (sq foiv).
  Qed.

  (** With an inductives mapping [m]: the λ□ value is [v_t] with its constructors renumbered. *)
  Lemma lbox_eta_mapping_firstorder m pr v' :
    obseq (verified_lbox_eta_erasure_pipeline_mapping econf) (m, (Σ, t)) pr
      (transform (verified_lbox_eta_erasure_pipeline_mapping econf) (m, (Σ, t)) pr) v v' ->
    let Σ' := (transform (verified_lbox_eta_erasure_pipeline_mapping econf) (m, (Σ, t)) pr).1 in
    v' = EReorderCstrs.reorder m v_t /\ firstorder_evalue_block Σ' v' /\
    ∥ EFirstorder.firstorder_ind_value Σ' v' ∥.
  Proof.
    intros obs Σ'. subst Σ'.
    unfold verified_lbox_eta_erasure_pipeline_mapping in *.
    apply obseq_compose_inv in obs as (v3 & obs3 & obsL).
    apply obseq_compose_inv in obs3 as (v2 & obs2 & obsE).
    apply obseq_compose_inv in obs2 as (v1 & obs1 & obsR).
    cbn [obseq pcuic_expand_lets_transform_noeta_mapping erase_transform_noeta_mapping
      lambdabox_eta_expand_transform_mapping pcuic_expand_lets_transform_noeta
      erase_transform_noeta lambdabox_eta_expand_transform] in obs1, obsR, obsE.
    unfold verified_lambdabox_pipeline_mapping in obsL.
    apply obseq_compose_inv in obsL as (v5 & obs5 & obsL).
    apply obseq_compose_inv in obs5 as (v4 & obs4 & obsRb).
    cbn [obseq reorder_cstrs_transformation rebuild_wf_env_transform] in obs4, obsRb.
    subst v5 v4 v1.
    (* The programs after η-expansion ([Q3]) and after reordering and rebuilding ([R]) *)
    match type of obsL with obseq _ (run _ ?Q _) _ _ (EReorderCstrs.reorder ?mm _) _ =>
      change mm with m in obsL; set (Q3 := Q) in * end.
    match type of obsL with obseq _ ?X _ _ _ _ => set (R := X) in * end.
    set (Q1 := run (pcuic_expand_lets_transform_noeta_mapping _) (m, (Σ, t)) pr) in *.
    lazymatch type of obsE with EEtaExpandSim.eta_value_rel ?X _ _ /\ _ =>
      match X with context [run ?o ?p ?h] => set (Q2 := run o p h) in * end end.
    have hpost2 : post erase_transform_noeta_mapping Q2
      by match goal with [ Q2 := run ?o ?p ?h |- _ ] => exact (correctness o p h) end.
    have hpost3 : post lambdabox_eta_expand_transform_mapping Q3
      by match goal with [ Q3 := run ?o ?p ?h |- _ ] => exact (correctness o p h) end.
    have [prE eP2] : exists prE, Q2.2 = transform erase_transform_noeta Q1.2 prE := ex_intro _ _ eq_refl.
    have eP3 : Q3.2 = lambdabox_eta_expand_program Q2.2 := eq_refl.
    have eP1 : Q1.2 = PCUICExpandLets.expand_lets_program (Σ, t) := eq_refl.
    have eR : GlobalContextMap.global_decls R.1 =
      EReorderCstrs.reorder_env m (GlobalContextMap.global_decls Q3.2.1) := eq_refl.
    have [fo3 wf3 exp3 E [foi]] :=
      lbox_eta_prefix_firstorder Q1.2 Q2.2 Q3.2 prE v2 v3 eP1 eP2 eP3 (proj2 hpost2) (proj2 hpost3) obsR obsE.
    destruct hpost3 as [wfm3 [[wfg3 _] [expg3 _]]].
    change (is_true (EReorderCstrs.wf_inductives_mapping Q3.2.1 m)) in wfm3.
    (* Reordering *)
    set (w := EReorderCstrs.reorder m v3) in *.
    have foR : firstorder_evalue R.1 w.
    { rewrite eR. exact (firstorder_evalue_reorder _ m _ wfm3 fo3). }
    have ER : EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip R.1 w) [] =
      EReorderCstrs.reorder m v_t.
    { rewrite compile_evalue_strip //.
      rewrite (compile_evalue_box_strip_reorder Q3.2.1 R.1 m v3 eR wfm3 fo3).
      by rewrite -compile_evalue_strip // E. }
    have foiR : EFirstorder.firstorder_ind_value R.1
      (EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip R.1 w) []).
    { rewrite ER eR. exact (firstorder_ind_value_reorder _ m _ foi). }
    have wfR : @EWellformed.wellformed EWellformed.all_env_flags R.1 0 w.
    { rewrite eR.
      exact (@EReorderCstrs.wf_optimize _ m wfm3 EWellformed.all_env_flags eq_refl v3 0 wfg3 wf3). }
    have expR : EEtaExpandedFix.expanded R.1 [] w.
    { rewrite eR. exact (EReorderCstrs.optimize_expanded_fix v3 wfm3 exp3). }
    have expgR : EEtaExpandedFix.expanded_global_env R.1.
    { rewrite eR.
      exact (EReorderCstrs.reorder_env_expanded_fix (efl := EWellformed.all_env_flags) wfm3 wfg3 expg3). }
    have prw : pre (verified_lambdabox_pipeline econf) (R.1, w).
    { split; split; cbn [fst snd]; tea.
      match goal with [ R := run ?o ?p ?h |- _ ] => have hpostR := correctness o p h end.
      by destruct hpostR as [[wfgR _] _]. }
    (* λ□ pipeline. Unification must not unfold [R]: equations between its projections are
       proved by [cbn [fst]]. *)
    have e1 : (R.1, w).1 = R.1 by cbn [fst]; reflexivity.
    have ext : EGlobalEnv.extends (R.1, w).1 R.1 by rewrite e1 => kn d h.
    have hv' : (transform (verified_lambdabox_pipeline econf) (R.1, w) prw).2 = v'.
    { match type of obsL with obseq _ _ ?prX ?p' _ _ =>
        exact (obseq_lambdabox_firstorder R (R.1, w) econf prX prw p' v' ext obsL foR foiR foiR) end. }
    destruct (transform_lambda_box_fo_evalue_block (R.1, w) econf prw foR foiR) as [blk [foiv]].
    move: blk foiv. cbn zeta. rewrite hv'. move=> blk foiv.
    have eenv := fun pr' => verified_lambdabox_pipeline_env_irrel econf (R.1, w) R prw pr' e1.
    split; [|split].
    - rewrite -hv' (transform_lambda_box_firstorder R.1 econf w prw foR foiR). exact ER.
    - cbn [transform compose].
      match goal with |- context [run (verified_lambdabox_pipeline_mapping econf) ?X ?pX] =>
        change (run (verified_lambdabox_pipeline_mapping econf) X pX) with
          (transform (verified_lambdabox_pipeline_mapping econf) X pX) end.
      unfold verified_lambdabox_pipeline_mapping. cbn [transform compose].
      match goal with |- context [run (verified_lambdabox_pipeline econf) ?X ?pX] =>
        change (run (verified_lambdabox_pipeline econf) X pX) with
          (transform (verified_lambdabox_pipeline econf) R pX) end.
      rewrite -eenv. exact blk.
    - cbn [transform compose].
      match goal with |- context [run (verified_lambdabox_pipeline_mapping econf) ?X ?pX] =>
        change (run (verified_lambdabox_pipeline_mapping econf) X pX) with
          (transform (verified_lambdabox_pipeline_mapping econf) X pX) end.
      unfold verified_lambdabox_pipeline_mapping. cbn [transform compose].
      match goal with |- context [run (verified_lambdabox_pipeline econf) ?X ?pX] =>
        change (run (verified_lambdabox_pipeline econf) X pX) with
          (transform (verified_lambdabox_pipeline econf) R pX) end.
      rewrite -eenv. exact (sq foiv).
  Qed.

  Lemma lbox_eta_precond : pre (verified_lbox_eta_erasure_pipeline econf) (Σ, t).
  Proof.
    hnf. destruct typing. repeat eapply conj; sq; cbn; eauto.
    - red. cbn. eauto.
    - intros. red. intros. now eapply Normalisation.
  Qed.

  Theorem verified_lbox_eta_erasure_pipeline_theorem pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v_t ∥.
  Proof.
    destruct (preservation (verified_lbox_eta_erasure_pipeline econf) (Σ, t) v pr Heval)
      as [v' [ev obs]].
    destruct (verified_lbox_eta_erasure_pipeline_firstorder pr v' obs) as [-> _].
    exact ev.
  Qed.

  Theorem verified_lbox_eta_erasure_pipeline_firstorder_evalue_block pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    firstorder_evalue_block p.1 v_t.
  Proof.
    destruct (preservation (verified_lbox_eta_erasure_pipeline econf) (Σ, t) v pr Heval)
      as [v' [ev obs]].
    destruct (verified_lbox_eta_erasure_pipeline_firstorder pr v' obs) as [-> [blk _]].
    exact blk.
  Qed.
End pipeline_obseq_lbox_eta.

Lemma rebuild_reorder_lambdabox_eta_expand_program {efl : EWellformed.EEnvFlags} p w :
  rebuild_wf_env (efl := efl)
    (EReorderCstrs.reorder_program [] (to_program (lambdabox_eta_expand_program p))) w =
  lambdabox_eta_expand_program p.
Proof.
  rewrite /rebuild_wf_env /EReorderCstrs.reorder_program /=.
  move: (EProgram.wf_glob_fresh _ _). rewrite reorder_env_nil reorder_nil.
  rewrite /lambdabox_eta_expand_program /=. intros f. f_equal.
  apply EEnvMap.GlobalContextMap.make_irrel.
Qed.

Lemma verified_lbox_eta_erasure_pipeline_mapping_transform econf (Σ : global_env_ext_map) t pr pr' :
  transform (verified_lbox_eta_erasure_pipeline_mapping econf) ([], (Σ, t)) pr =
  transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr'.
Proof.
  unfold verified_lbox_eta_erasure_pipeline_mapping, verified_lbox_eta_erasure_pipeline,
    verified_lambdabox_pipeline_mapping.
  do 5 (cbn [transform compose]; unfold run, time).
  cbn [transform pcuic_expand_lets_transform_noeta_mapping erase_transform_noeta_mapping
    lambdabox_eta_expand_transform_mapping lambdabox_eta_expand_transform
    reorder_cstrs_transformation rebuild_wf_env_transform pcuic_expand_lets_transform_noeta
    erase_transform_noeta fst snd].
  apply transform_eq. rewrite rebuild_reorder_lambdabox_eta_expand_program.
  f_equal. f_equal; apply proof_irrelevance.
Qed.

Theorem verified_lbox_eta_erasure_pipeline_mapping_firstorder (Σ : global_env_ext_map)
  (HΣ : PCUICTyping.wf_ext Σ) (t : PCUICAst.term)
  (axfree : PCUICClassification.axiom_free Σ) (v : PCUICAst.term) i u args
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ)
  (typing : ∥ PCUICTyping.typing Σ [] t (PCUICAst.mkApps (PCUICAst.tInd i u) args) ∥)
  (fo : @PCUICFirstorder.firstorder_ind Σ (PCUICFirstorder.firstorder_env Σ) i)
  (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥) econf m pr v' :
  obseq (verified_lbox_eta_erasure_pipeline_mapping econf) (m, (Σ, t)) pr
    (transform (verified_lbox_eta_erasure_pipeline_mapping econf) (m, (Σ, t)) pr) v v' ->
  let Σ' := (transform (verified_lbox_eta_erasure_pipeline_mapping econf) (m, (Σ, t)) pr).1 in
  v' = compile_value_box_mapping m (PCUICExpandLets.trans_global_env Σ) v /\
  firstorder_evalue_block Σ' v' /\
  ∥ EFirstorder.firstorder_ind_value Σ' v' ∥.
Proof.
  exact (lbox_eta_mapping_firstorder Σ HΣ t axfree v i u args Normalisation typing fo Heval econf m pr v').
Qed.

Lemma pcuic_lookup_inductive_pars_expand_lets (Σ : PCUICAst.PCUICEnvironment.global_env) ind :
  pcuic_lookup_inductive_pars (PCUICExpandLets.trans_global_env Σ) ind =
  pcuic_lookup_inductive_pars Σ ind.
Proof.
  rewrite /pcuic_lookup_inductive_pars PCUICExpandLetsCorrectness.trans_lookup.
  destruct PCUICAst.PCUICEnvironment.lookup_env as [[]|] => //.
Qed.

Lemma template_noeta_firstorder_core econf (p : Ast.Env.program) m
  (PP : Transform.program EProgram.inductives_mapping pcuic_program) pr i u args v va v' P'
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ) :
  let Σ1 := trans_global (empty_ext p.1) in
  PP = (m, (Σ1, trans Σ1 p.2)) ->
  va = trans Σ1 v ->
  P' = transform (verified_lbox_eta_erasure_pipeline_mapping econf) PP pr ->
  ∥ wt_template_program p ∥ ->
  ∥ wt_pcuic_program PP.2 ∥ ->
  axiom_free p.1 ->
  ∥ empty_ext p.1 ;;; [] |- p.2 : mkApps (tInd i u) args ∥ ->
  firstorder_ind p.1 (firstorder_env p.1) i ->
  eval_template_program p v ->
  obseq (verified_lbox_eta_erasure_pipeline_mapping econf) PP pr P' va v' ->
  let Σ' := P'.1 in
  v' = compile_value_box_mapping m (trans_global_env p.1) (trans (trans_global_env p.1) v) /\
  firstorder_evalue_block Σ' v' /\
  ∥ EFirstorder.firstorder_ind_value Σ' v' ∥.
Proof.
  intros Σ1 -> -> -> [[wfp [T0 hT0]]] [[wfΣ1 [T1 hT1]]] hax [hty] hfo [hev] obs Σ'.
  cbn [fst snd] in *.
  have wfp1 : wf p.1 by apply wfp.
  have hty0 := template_to_pcuic_typing (Σ := empty_ext p.1) [] _ _ wfp1 hty.
  change (PCUICTyping.typing Σ1 [] (trans Σ1 p.2) (trans Σ1 (mkApps (tInd i u) args))) in hty0.
  rewrite trans_mkApps in hty0. cbn [trans] in hty0.
  have [hwft _] := TypingWf.typing_wf (empty_ext p.1) wfp1 _ _ _ hty.
  have hev0 := trans_wcbvEval (wfΣ := wfp1) _ _ wfΣ1.1 hwft hev.
  have hfo1 := trans_firstorder_ind p.1 Monomorphic_ctx i hfo.
  have hax1 : PCUICClassification.axiom_free Σ1 by apply trans_axiom_free.
  destruct (verified_lbox_eta_erasure_pipeline_mapping_firstorder Σ1 wfΣ1 _ hax1 _ i u _
    Normalisation (sq hty0) hfo1 (sq hev0) econf m pr v' obs) as [-> rest].
  split => //. rewrite /compile_value_box_mapping. f_equal.
  apply compile_value_box_ext => ind. apply pcuic_lookup_inductive_pars_expand_lets.
Qed.

Theorem erasure_pipeline_mapping_firstorder econf (p : Ast.Env.program) m pr i u args v v'
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ) :
  axiom_free p.1 ->
  ∥ empty_ext p.1 ;;; [] |- p.2 : mkApps (tInd i u) args ∥ ->
  firstorder_ind p.1 (firstorder_env p.1) i ->
  eval_template_program_mapping (m, p) v ->
  obseq (erasure_pipeline_mapping econf) (m, p) pr
    (run (erasure_pipeline_mapping econf) (m, p) pr) v v' ->
  let Σ' := (run (erasure_pipeline_mapping econf) (m, p) pr).1 in
  v' = compile_value_box_mapping m (trans_global_env p.1) (trans (trans_global_env p.1) v) /\
  firstorder_evalue_block Σ' v' /\
  ∥ EFirstorder.firstorder_ind_value Σ' v' ∥.
Proof.
  intros hax hty hfo hev obs Σ'.
  have hpost := correctness untyped_pre_erasure_pipeline_mapping (m, p) pr.
  have hwt : ∥ wt_template_program p ∥ := proj1 (proj2 pr).
  unfold erasure_pipeline_mapping in obs, Σ'.
  apply obseq_compose_inv in obs as (va & obspre & obs).
  set (PP := run untyped_pre_erasure_pipeline_mapping (m, p) pr) in *.
  cbn [obseq untyped_pre_erasure_pipeline_mapping template_to_pcuic_noeta_mapping
    template_to_pcuic_transform_noeta] in obspre.
  subst va.
  match type of obs with
  | obseq _ _ ?prx ?P' ?va _ =>
    apply (template_noeta_firstorder_core econf p m PP prx i u args v va v' P' Normalisation)
  end; first [assumption | reflexivity | apply hpost].
Qed.


(** * The λ□ passes on trees of constructors *)

(** Whether constructor [c] of [ind] is unboxed by [EUnboxing] in the erased environment [Σ] *)
Definition is_unboxable_ctor (Σ : EAst.global_context) (ind : inductive) (c : nat) : bool :=
  match c with
  | O =>
    match EGlobalEnv.lookup_constructor Σ ind 0%nat with
    | Some (_, idecl, cdecl) => EUnboxing.unboxable idecl cdecl
    | None => false
    end
  | S _ => false
  end.

(** [EUnboxing.unbox], on trees of constructors *)
Fixpoint unbox_fo (Σ : EAst.global_context) (t : EAst.term) : EAst.term :=
  match t with
  | EAst.tConstruct ind c args =>
    if is_unboxable_ctor Σ ind c then
      match args with
      | [a] => unbox_fo Σ a
      | _ => EAst.tConstruct ind c (map (unbox_fo Σ) args)
      end
    else EAst.tConstruct ind c (map (unbox_fo Σ) args)
  | _ => t
  end.

Lemma unbox_fo_constr Σ ind c args :
  ~~ (is_unboxable_ctor Σ ind c && (#|args| =? 1)%nat) ->
  unbox_fo Σ (EAst.tConstruct ind c args) = EAst.tConstruct ind c (map (unbox_fo Σ) args).
Proof.
  cbn. destruct is_unboxable_ctor => //. now destruct args as [|? []].
Qed.

Lemma map_id_tree (f : EAst.term -> EAst.term) l :
  Forall (fun x => f x = x) l -> map f l = l.
Proof. induction 1; cbn; congruence. Qed.

Lemma consts_to_values_tree Σw t :
  firstorder_evalue_block Σw t -> EConstantsToValues.consts_to_values t = t.
Proof.
  induction 1 using firstorder_evalue_block_elim. cbn. f_equal. now apply map_id_tree.
Qed.

Lemma implement_lazy_force_tree Σw t :
  firstorder_evalue_block Σw t -> EImplementLazyForce.implement_lazy_force t = t.
Proof.
  induction 1 using firstorder_evalue_block_elim. simp implement_lazy_force. rewrite ?map_InP_spec.
  f_equal. now apply map_id_tree.
Qed.

Lemma implement_box_tree Σw t :
  firstorder_evalue_block Σw t -> EImplementBox.implement_box t = t.
Proof.
  induction 1 using firstorder_evalue_block_elim. simp implement_box. rewrite ?map_InP_spec.
  f_equal. now apply map_id_tree.
Qed.

Lemma coinductive_trans_tree (Σ : EEnvMap.GlobalContextMap.t) t :
  EFirstorder.firstorder_ind_value
    (EEnvMap.GlobalContextMap.global_decls Σ) t ->
  ECoInductiveToInductive.trans Σ t = t.
Proof.
  revert t. apply: EFirstorder.firstorder_ind_value_rect => ind c args hco _ IH.
  cbn. rewrite EEnvMap.GlobalContextMap.is_coind_spec hco map_id_tree //.
  now apply All_Forall.
Qed.

Lemma unbox_tree (Σ : EEnvMap.GlobalContextMap.t) Σw t :
  firstorder_evalue_block Σw t ->
  EUnboxing.unbox Σ t = unbox_fo (EEnvMap.GlobalContextMap.global_decls Σ) t.
Proof.
  induction 1 using firstorder_evalue_block_elim. rename i into ind, n into c. simp unbox.
  have hu : EUnboxing.is_unboxable Σ ind c =
    is_unboxable_ctor (EEnvMap.GlobalContextMap.global_decls Σ) ind c.
  { destruct c; simp is_unboxable => //=. rewrite EEnvMap.GlobalContextMap.lookup_constructor_spec.
    destruct EGlobalEnv.lookup_constructor as [[[]]|] => //. }
  destruct (PCUICSafeReduce.inspect (EUnboxing.is_unboxable Σ ind c)) as [[] hunb].
  all: have e := eq_trans hunb hu; cbn [unbox_fo]; rewrite -e.
  all: have hmap : map (EUnboxing.unbox Σ) args =
    map (unbox_fo (EEnvMap.GlobalContextMap.global_decls Σ)) args
    by (clear -H1; induction H1; cbn; congruence).
  - destruct args as [|a [|a' args]]; simp unbox; rewrite ?hmap //. now inversion H1.
  - simp unbox. now rewrite hmap.
Qed.

(** The constructor environment seen by [is_unboxable_ctor] is preserved by maps on
    declarations that keep the bodies of inductive declarations *)
Lemma is_unboxable_ctor_map (f : EAst.global_decl -> EAst.global_decl) Σ ind c :
  (forall d, match d, f d with
    | EAst.InductiveDecl m, EAst.InductiveDecl m' => EAst.ind_bodies m' = EAst.ind_bodies m
    | EAst.ConstantDecl _, EAst.ConstantDecl _ => True
    | _, _ => False
    end) ->
  is_unboxable_ctor (map (on_snd f) Σ) ind c = is_unboxable_ctor Σ ind c.
Proof.
  intros hf. destruct c as [|c] => //. cbn.
  unfold EGlobalEnv.lookup_constructor, EGlobalEnv.lookup_inductive, EGlobalEnv.lookup_minductive.
  rewrite ECoInductiveToInductive.lookup_env_map_snd.
  destruct EGlobalEnv.lookup_env as [d|] => //=.
  specialize (hf d). destruct d as [cb|m]; destruct (f _) as [cb'|m'] => //=.
  rewrite hf. destruct nth_error => //=. destruct EAst.ind_ctors => //.
Qed.

Lemma unbox_fo_tree Σw Σ t :
  firstorder_evalue_block Σw t -> firstorder_evalue_block Σw (unbox_fo Σ t).
Proof.
  induction 1 using firstorder_evalue_block_elim. cbn.
  have hmap : Forall (firstorder_evalue_block Σw) (map (unbox_fo Σ) args).
  { clear -H1. induction H1; constructor; auto. }
  have hcstr : firstorder_evalue_block Σw (EAst.tConstruct i n (map (unbox_fo Σ) args))
    by constructor; rewrite ?length_map.
  destruct is_unboxable_ctor; [destruct args as [|a [|]]|] => //.
  now inversion H1.
Qed.

Lemma unbox_fo_ext Σ Σ' Σw t :
  (forall ind c, is_unboxable_ctor Σ ind c = is_unboxable_ctor Σ' ind c) ->
  firstorder_evalue_block Σw t -> unbox_fo Σ t = unbox_fo Σ' t.
Proof.
  intros hΣ. induction 1 using firstorder_evalue_block_elim. cbn. rewrite hΣ.
  have -> : map (unbox_fo Σ) args = map (unbox_fo Σ') args.
  { clear -H1. induction H1; cbn; congruence. }
  destruct is_unboxable_ctor => //. destruct args as [|a [|]] => //. now inversion H1.
Qed.

Lemma is_unboxable_ctor_consts_to_values Σ ind c :
  is_unboxable_ctor (EConstantsToValues.consts_to_values_env Σ) ind c = is_unboxable_ctor Σ ind c.
Proof.
  apply (is_unboxable_ctor_map EConstantsToValues.consts_to_values_global_decl). by case.
Qed.
