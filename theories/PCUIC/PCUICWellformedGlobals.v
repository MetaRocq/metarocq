(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Program ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive
  PCUICGlobalEnv PCUICTyping.
From Equations.Prop Require Import DepElim.

(** * Global references of terms

  [wellformed Σ t] checks that the global references of [t] (constants,
  inductive types, constructors and projections) are declared in [Σ], that
  the branches of matches are as many as the constructors and that
  fixpoints have lambdas as bodies. Typed terms are well formed
  ([typing_wellformed]).

  It is used to prove that erased terms are well formed, and by the
  positivity checker: the inductive types nested in the constructors of a
  well-formed declaration are declared before it. *)

Section wellscoped.
  Import PCUICAst PCUICGlobalEnv.

  Definition lookup_constant Σ kn :=
    match PCUICEnvironment.lookup_env Σ kn with
    | Some (ConstantDecl d) => Some d
    | _ => None
    end.
  Import MonadNotation.

  Section Def.
  Context (Σ : global_env).
  Import ssrbool.

  Definition wf_brs ind brsl :=
    match lookup_inductive Σ ind with
    | Some (mib, oib) => #|oib.(ind_ctors)| == brsl
    | None => false
    end.

  Fixpoint wellformed (t : term) : bool :=
  match t with
  | tRel i => true
  | tPrim p => test_prim wellformed p
  | tEvar ev args => false
  | tLambda _ N M => wellformed N && wellformed M
  | tApp u v => wellformed u && wellformed v
  | tLetIn na b ty b' => wellformed b && wellformed ty && wellformed b'
  | tCase ind p c brs =>
    let brs' := forallb (wellformed ∘ bbody) brs in
    wf_brs ind.(ci_ind) #|brs| && wellformed c && brs'
  | tProj p c => isSome (lookup_projection Σ p) && wellformed c
  | tFix mfix idx =>
    (idx <? #|mfix|) &&
    List.forallb (test_def (wellformed) (fun b => (isLambda b) && wellformed b)) mfix
  | tCoFix mfix idx =>
    (idx <? #|mfix|) &&
    List.forallb (test_def wellformed wellformed) mfix
  | tConst kn _ => isSome (lookup_constant Σ kn)
  | tConstruct ind c _ => isSome (lookup_constructor Σ ind c)
  | tVar _ => false
  | tInd ind _  => isSome (lookup_inductive Σ ind)
  | tUniv _ => true
  | tProd na ty1 ty2 => wellformed ty1 && wellformed ty2
  end.
  End Def.

  Arguments lookup_projection : simpl never.
  Lemma typing_wellformed {cf : checker_flags} :
    env_prop (fun Σ Γ a A => wellformed Σ a)
        (fun Σ _ j => lift_wfb_term (wellformed Σ) j)
        (fun Σ Γ => True).
  Proof.
    eapply typing_ind_env; cbn; intros => //.
    { destruct X as (Htm & _ & (_ & Hty) & _). unfold lift_wfb_term. rewrite Hty andb_true_r. destruct j_term => //. apply Htm. }
    all:try unfold lift_wfb_term in *; rtoProp; intuition auto.
    - unshelve eapply declared_constant_to_gen in H0; eauto.
      red in H0. rewrite /lookup_constant /lookup_constant_gen H0 //.
    - unshelve eapply declared_inductive_to_gen in isdecl; eauto.
      unfold lookup_inductive. now rewrite (declared_inductive_lookup_gen isdecl).
    - unshelve eapply declared_constructor_to_gen in isdecl; eauto.
      unfold lookup_constructor. rewrite (declared_constructor_lookup_gen isdecl) //.
    - unshelve eapply declared_inductive_to_gen in isdecl; eauto.
      rewrite /wf_brs.
      unfold lookup_inductive. rewrite (declared_inductive_lookup_gen isdecl).
      red in H9. apply Forall2_length in H9. now apply Nat.eqb_eq.
    - red in H9. eapply Forall2_All2 in H9.
      eapply All2i_All2_mix_left in X4; tea. clear H9.
      solve_all.
    - unshelve eapply declared_projection_to_gen in isdecl; eauto.
      unfold lookup_projection. now rewrite (declared_projection_lookup_gen isdecl).
    - now eapply nth_error_Some_length, Nat.ltb_lt in H0.
    - move/andb_and: H2 => [] hb _.
      unfold on_def_body, on_def_type, test_def in *. cbn in *.
      solve_all.
    - now eapply nth_error_Some_length, Nat.ltb_lt in H0.
    - unfold on_def_body, on_def_type, test_def in *. cbn in *.
      solve_all.
    - depelim X0; solve_all; constructor; eauto.
  Qed.

  Lemma welltyped_wellformed {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} {Γ a} : welltyped Σ Γ a -> wellformed Σ a.
  Proof.
    intros []. eapply typing_wellformed; tea.
  Qed.

End wellscoped.
