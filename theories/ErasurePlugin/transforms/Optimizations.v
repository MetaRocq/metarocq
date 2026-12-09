(* Distributed under the terms of the MIT license. *)
(** Optional verified λ□ optimisations; generalised iota must run before constant lifting. *)

From Stdlib Require Import Program ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Transform config.
From MetaRocq.Erasure Require Import EProgram EWellformed EWcbvEval.
From MetaRocq.Erasure Require EInduction EPrimitive EImplementBox EImplementLazyForce.
From MetaRocq.Erasure Require Import EInduction ELiftSubst.
From MetaRocq.Erasure.Optimizations Require Import EExtraFlags EInstanceSpecialize
  ECommonSubexpr ELboxOpts ELboxOptsWf ELiftConstants.
From MetaRocq.ErasurePlugin Require Import ETransform.
From MetaRocq.ErasurePlugin.transforms Require ImplementBox ImplementLazyForce RebuildWfEnv.
From MetaRocq.Erasure Require EEnvMap.

Import Common.Transform.Transform.

Record optimizations := {
  specialize_instances : bool;
  common_subexpressions : bool;
  lambdabox_simplifications : lbox_opts;
  lift_constants : bool;
  implement_boxes : bool;
  implement_lazy_force : bool }.

Definition no_optimizations :=
  {| specialize_instances := false;
     common_subexpressions := false;
     lambdabox_simplifications := no_lbox_opts;
     lift_constants := false;
     implement_boxes := false;
     implement_lazy_force := false |}.

Lemma switch_off_box_wf env t l :
  @wellformed (EImplementBox.switch_off_box extra_env_flags) env l t ->
  @wellformed extra_env_flags env l t.
Proof.
  cbn.
  generalize dependent l.
  induction t using EInduction.term_forall_list_ind; auto; try discriminate; intro l'; try (simpl; rtoProp; solve_all).
  all: cbn in *; try assumption.
  all: try solve [match goal with X : All _ ?l, h : is_true (forallb _ ?l) |- is_true (forallb _ ?l) =>
      move: h; clear -X; induction X; cbn; auto; move/andP => [a b]; apply/andP; split; auto end].
  - unfold wf_fix, wf_fix_gen in *.
    rtoProp.
    solve_all. apply All_forallb. eapply All_impl; [exact H1|]. cbn. intros x [? [? ?]]. unfold EAst.test_def in *. eauto.
  - inversion X; auto; subst.
    destruct X0.
    cbn in *. unfold EPrimitive.test_array_model in *.
    rtoProp. solve_all. apply All_forallb. eapply All_impl; [exact a0|]. cbn. intros x [? ?]. eauto.
Qed.

Lemma switch_off_box_wf_glob env :
  @wf_glob (EImplementBox.switch_off_box extra_env_flags) env ->
  @wf_glob extra_env_flags env.
Proof.
  induction env.
  - constructor.
  - destruct a. cbn.
    intros.
    inversion H; subst.
    constructor; auto.
    destruct g.
    + destruct c as [[b|]]; cbn in *; auto.
      now apply switch_off_box_wf.
    + cbn.
      assumption.
Qed.

Lemma switch_off_box_wf_eprogram p :
  wf_eprogram (EImplementBox.switch_off_box extra_env_flags) p ->
  wf_eprogram extra_env_flags p.
Proof.
  intros [].
  split.
  - now apply switch_off_box_wf_glob.
  - now apply switch_off_box_wf.
Qed.

Program Definition implement_box_transformation :=
  ImplementBox.implement_box_transformation extra_env_flags _ _ _ eq_refl eq_refl false.

Program Definition implement_lazy_force_transformation :=
  ImplementLazyForce.implement_lazy_force_transformation extra_env_flags _ _ _ eq_refl eq_refl false.

(** Instance specialization looks up constants and inductives in the map of
    the environment, rebuilt by [RebuildWfEnv.rebuild_wf_env_transform]. *)
Definition specialize_instances_program_env (p : eprogram_env) : eprogram :=
  drive_env_gen p.1.(EEnvMap.GlobalContextMap.global_decls)
    (EEnvMap.GlobalContextMap.lookup_constant p.1)
    (EEnvMap.GlobalContextMap.lookup_inductive p.1) p.2.

Lemma specialize_instances_program_env_spec p :
  specialize_instances_program_env p =
  specialize_instances_program (p.1.(EEnvMap.GlobalContextMap.global_decls), p.2).
Proof.
  apply drive_env_gen_ext => kn.
  - apply EEnvMap.GlobalContextMap.lookup_constant_spec.
  - apply EEnvMap.GlobalContextMap.lookup_inductive_spec.
Qed.

Program Definition specialize_instances_env_transformation :
  Transform.t _ _ EAst.term EAst.term _ _
    (eval_eprogram_env extra_wcbv_flags) (eval_eprogram extra_wcbv_flags) :=
  {| name := "instance specialization";
     transform p _ := specialize_instances_program_env p;
     pre p := wf_eprogram_env extra_env_flags p;
     post p := wf_eprogram extra_env_flags p;
     obseq p _ p' v v' := spec_rel (p.1.(EEnvMap.GlobalContextMap.global_decls), p.2) p' v v' |}.
Next Obligation.
  rewrite specialize_instances_program_env_spec.
  exact (correctness specialize_instances_transformation (_, _) p).
Qed.
Next Obligation.
  subst p'. rewrite specialize_instances_program_env_spec.
  exact (preservation specialize_instances_transformation (_, _) v pr H).
Qed.

Program Definition specialize_instances_rebuild_transformation :=
  RebuildWfEnv.rebuild_wf_env_transform (fl := extra_wcbv_flags) (efl := extra_env_flags) false false ▷
  specialize_instances_env_transformation.

Lemma specialize_instances_rebuild_transformation_spec p pr :
  transform specialize_instances_rebuild_transformation p pr = specialize_instances_program p.
Proof.
  change (specialize_instances_program_env (RebuildWfEnv.rebuild_wf_env p (proj1 pr)) =
    specialize_instances_program p).
  rewrite specialize_instances_program_env_spec.
  now destruct p.
Qed.

#[local] Ltac solve_optimizations o :=
  cbn; intros;
  destruct o as [[] [] [[] [] [] [] []] [] [] []]; cbn in *;
  unfold ImplementBox.conditionally in *;
  intuition (try assumption; try (apply switch_off_box_wf_eprogram; assumption)).

Program Definition optimize_transforms (o : optimizations) :=
  let efl := extra_env_flags in
  let lbox := o.(lambdabox_simplifications) in
  ETransform.optional_self_transform o.(specialize_instances)
    specialize_instances_rebuild_transformation ▷
  ETransform.optional_self_transform o.(common_subexpressions)
    (cse_transformation efl EImplementBox.block_wcbv_flags) ▷
  ETransform.optional_self_transform lbox.(lbox_iota)
    iota_transformation ▷
  ETransform.optional_self_transform lbox.(lbox_case_id)
    case_id_transformation ▷
  ETransform.optional_self_transform (any_lbox_opts (without_case_id lbox))
    (lbox_opts_transformation lbox) ▷
  ETransform.optional_self_transform o.(lift_constants)
    (lift_constants_transformation efl EImplementBox.block_wcbv_flags) ▷
  ETransform.optional_self_transform o.(implement_boxes) implement_box_transformation ▷
  ETransform.optional_self_transform o.(implement_lazy_force) implement_lazy_force_transformation.
Solve All Obligations with solve_optimizations o.
