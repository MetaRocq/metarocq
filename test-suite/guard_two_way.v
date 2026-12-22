(* The guard check of the type checker, for two-way and for one-way guard implementations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSN PCUICSafeLemmata BDTyping.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnv PCUICWfEnvImpl PCUICTypeChecker.

Section TwoWay.
  Context {cf : checker_flags} {nor : normalizing_flags}.
  Context (impl : FixCoFix -> global_env_ext -> context -> mfixpoint term -> bool)
    (correct : forall fix_cofix Σ Γ mfix, guard fix_cofix Σ Γ mfix <-> impl fix_cofix Σ Γ mfix).
  Let X_type := @optimized_abstract_env_impl cf (two_way_guard_impl impl correct).
  Context (X : X_type.π2.π1)
    {normalization_in : forall Σ, wf_ext Σ -> Σ ∼_ext X -> NormalizationIn Σ}.

  (* With a two-way guard, every error comes with a proof that the term is ill-typed. *)
  Definition infer_two_way Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_local Σ Γ ∥) t
    : typing_result_comp ({ A : term & forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ |- t ▹ A ∥ }) :=
    typing_result_comp2_two_way (infer X_type X Γ HΓ t).
End TwoWay.

(* A guard implementation that is only sound: it accepts nothing. *)
Program Definition refuse_all_guard : abstract_guard_impl :=
  {| guard_impl := fun _ _ _ _ => false ; guard_two_way := false |}.
