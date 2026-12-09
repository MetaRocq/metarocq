(* Distributed under the terms of the MIT license. *)

(** Erasure followed by the verified λ□ optimisations. *)

From Stdlib Require Import Program ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Transform config.
From MetaRocq.Template Require Import TemplateProgram.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICProgram PCUICSN.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnvImpl.
From MetaRocq.Erasure Require EAst EAstUtils EGlobalEnv EPretty.
From MetaRocq.Erasure Require Import EProgram.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure.
From MetaRocq.ErasurePlugin.transforms Require Import Optimizations.

Import PCUICProgram.
Import Common.Transform.Transform.

#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

#[local] Obligation Tactic := program_simpl.

Lemma final_wcbv_flags_block : final_wcbv_flags = EImplementBox.block_wcbv_flags.
Proof. reflexivity. Qed.

Program Definition run_erase_program_optimized_untyped {guard : abstract_guard_impl}
  (econf : erasure_configuration) (o : optimizations)
  (p : Transform.program inductives_mapping template_program) :
  pre untyped_pre_erasure_pipeline_mapping p -> Transform.program EAst.global_context EAst.term :=
  run (erasure_pipeline_mapping econf ▷ optional_unsafe_transforms econf ▷ optimize_transforms o) p.
Next Obligation.
Proof.
  unfold optional_unsafe_transforms; cbn.
  destruct econf as [[[] ? ?] ? ? [] ? ?]=> //; cbn in *; intuition eauto.
Qed.
Next Obligation.
Proof.
  (* The output of [optional_unsafe_transforms] is well-formed at [extra_env_flags]. *)
  destruct (specialize_instances o), (betared (enable_unsafe econf)); cbn in *;
    first [exact H | apply H | exact (proj1 H) | tauto |
           (split; [first [exact H | exact (proj1 H)] | discriminate])].
Qed.

Program Definition run_erase_program_optimized {guard : abstract_guard_impl}
  (econf : erasure_configuration) (o : optimizations)
  (p : Transform.program inductives_mapping template_program) :
  run_erase_program_pre econf p -> Transform.program EAst.global_context EAst.term :=
  if econf.(enable_typed_erasure) as b
    return (if b then pre pre_erasure_pipeline_mapping p else pre untyped_pre_erasure_pipeline_mapping p) ->
      Transform.program EAst.global_context EAst.term then
    run (typed_erasure_pipeline econf ▷ optional_unsafe_transforms econf ▷ optimize_transforms o) p
  else
    run_erase_program_optimized_untyped econf o p.
Next Obligation.
Proof.
  unfold optional_unsafe_transforms; cbn.
  destruct econf as [[[] ? ?] ? ? [] ? ?]=> //; cbn in *; intuition eauto.
Qed.
Next Obligation.
Proof.
  destruct (specialize_instances o), (betared (enable_unsafe econf)); cbn in *;
    first [exact H | apply H | exact (proj1 H) | tauto |
           (split; [first [exact H | exact (proj1 H)] | discriminate])].
Qed.

Program Definition erase_and_print_template_program_optimized econf (o : optimizations)
  (m : inductives_mapping) (p : Ast.Env.program) : string :=
  let p' := run_erase_program_optimized econf o (m, p) _ in
  time "Pretty printing" EPretty.print_program p'.
Next Obligation.
  unfold run_erase_program_pre.
  destruct enable_typed_erasure;
  (split;
  [now eapply assume_that_we_only_erase_on_wellformed_inductive_mappings|];
  split;
  [now eapply assume_that_we_only_erase_on_welltyped_programs|];
  cbv [PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn untyped_normalization_pre];
  pose proof @PCUICSN.normalization;
  split; typeclasses eauto).
Qed.
