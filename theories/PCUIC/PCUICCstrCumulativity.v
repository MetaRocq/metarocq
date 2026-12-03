(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Utf8.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics
  PCUICInduction PCUICLiftSubst PCUICTyping PCUICSigmaCalculus PCUICClosed
  PCUICSubstitution.
From Equations.Prop Require Import DepElim.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.

(** * Occurrences of an inductive block in its constructor types

  The strict positivity judgments of [EnvironmentTyping] ([positive_cstr],
  with [nestable]) are what the kernel checks. The metatheory only needs a
  weaker property of constructor types, stated here on terms whose let-ins
  are unfolded: the block occurs in conclusions, and in the parameters of
  nested inductive types, which are themselves of this shape, allowing
  lambdas, when [nested_variance_ok] holds. Nothing is required of the
  declarations of the nested inductive types.

  [cstr_arg_cumulativity] is strictly weaker than positivity: a nested
  occurrence only requires the instances of the parameters of the nested
  inductive type to be of the same shape, whatever the nested type does
  with its parameters. For instance, with
  [Inductive Neg (A : Type) := neg : (A -> False) -> Neg A],
  [Inductive I := c : Neg I -> I] satisfies [cstr_cumulativity], but it
  is not positive: [Neg] is not [nestable] at [A]. Likewise, nothing
  forbids arguments depending on previous recursive arguments (the [rc]
  of [positive_cstr]), and lambdas may occur in any parameter instance,
  not only at strictly positive uniform parameters.

  This is what makes constructor argument types cumulative when the
  universe instance of the block changes along its variance
  ([cstr_arg_cumulativity_subst] in [PCUICInductiveInversion]), and the
  indices of constructor conclusions closed. The strict judgments imply
  it ([cstr_cumulativity_of]). Only the length of the context [Γ]
  matters. *)

Local Set SimplIsCbn.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

#[local] Hint Rewrite reln_length : len.

Definition mdecl_at_i mdecl i (Γ : context) k : Prop :=
  #|Γ| <= k /\ k < #|Γ| + #|mdecl.(ind_bodies)| /\
  nth_error (List.rev mdecl.(ind_bodies)) (k - #|Γ|) = Some i.

Inductive cstr_arg_cumulativity (Σ : global_env) mdecl (Γ : context) :
  term -> Type :=
| ca_closed ty :
  closedn #|Γ| ty ->
  cstr_arg_cumulativity Σ mdecl Γ ty
| ca_concl l k i :
  (** Mutual inductive references in the conclusion are ok *)
  #|l| = ind_realargs i -> All (closedn #|Γ|) l ->
  mdecl_at_i mdecl i Γ k ->
  cstr_arg_cumulativity Σ mdecl Γ (mkApps (tRel k) l)
| ca_let na b ty t :
  cstr_arg_cumulativity Σ mdecl Γ (t {0 := b}) ->
  cstr_arg_cumulativity Σ mdecl Γ (tLetIn na b ty t)
| ca_ass na ty t :
  closedn #|Γ| ty ->
  cstr_arg_cumulativity Σ mdecl (vass na ty :: Γ) t ->
  cstr_arg_cumulativity Σ mdecl Γ (tProd na ty t)
| ca_lam na ty t :
  (** In instances of parameters of nested inductive types only *)
  nested_variance_ok mdecl ->
  closedn #|Γ| ty ->
  cstr_arg_cumulativity Σ mdecl (vass na ty :: Γ) t ->
  cstr_arg_cumulativity Σ mdecl Γ (tLambda na ty t)
| ca_nested ind u pars idx mdecl' idecl' :
  declared_inductive Σ ind mdecl' idecl' ->
  All (closedn #|Γ|) idx ->
  nested_variance_ok mdecl ->
  All (cstr_arg_cumulativity Σ mdecl Γ) pars ->
  cstr_arg_cumulativity Σ mdecl Γ (mkApps (tInd ind u) (pars ++ idx)).

Inductive cstr_cumulativity (Σ : global_env) mdecl i (Γ : context) :
  term -> Type :=
| cc_concl l (headrel := (#|mdecl.(ind_bodies)| - S i + #|Γ|)%nat) :
  All (closedn #|Γ|) l ->
  cstr_cumulativity Σ mdecl i Γ (mkApps (tRel headrel) l)
| cc_let na b ty t :
  cstr_cumulativity Σ mdecl i Γ (t {0 := b}) ->
  cstr_cumulativity Σ mdecl i Γ (tLetIn na b ty t)
| cc_ass na ty t :
  cstr_arg_cumulativity Σ mdecl Γ ty ->
  cstr_cumulativity Σ mdecl i (vass na ty :: Γ) t ->
  cstr_cumulativity Σ mdecl i Γ (tProd na ty t).

Derive Signature for cstr_cumulativity.

(** Substitution of a closed let-in body. *)
Lemma cstr_arg_cumulativity_subst_let {Σ mdecl} b :
  forall Γ t, cstr_arg_cumulativity Σ mdecl Γ t ->
  forall m n Γ', #|Γ| = S (m + n) -> #|Γ'| = m + n -> closedn n b ->
  cstr_arg_cumulativity Σ mdecl Γ' (subst [b] m t).
Proof.
  fix aux 3.
  intros Γ t h m n Γ' hΓ hΓ' clb.
  destruct h as [ty cl|l k i e a mi|na b' ty t h|na ty t cl h|na ty t hv cl h
    |ind u pars idx mdecl' idecl' hd hidx hv hpars].
  - constructor 1. rewrite hΓ'. rewrite Nat.add_comm.
    eapply closedn_subst; cbn; [now rewrite clb|]. rewrite hΓ in cl.
    eapply closed_upwards; tea; lia.
  - rewrite subst_mkApps /=. destruct mi as [hle [hlt hnth]].
    rewrite hΓ in hle hlt hnth.
    destruct (leb_spec_Set m k); [|lia].
    destruct (nth_error [b] (k - m)) eqn:hb.
    { eapply nth_error_Some_length in hb. cbn in hb. lia. }
    eapply ca_concl with i; len.
    + eapply All_map, (All_impl a); intros x clx. rewrite hΓ'.
      rewrite Nat.add_comm. eapply closedn_subst; cbn; [now rewrite clb|].
      rewrite hΓ in clx. eapply closed_upwards; tea; lia.
    + red. rewrite hΓ'. split; [lia|split; [lia|]].
      rewrite -hnth. lia_f_equal.
  - cbn. constructor 3.
    specialize (aux _ _ h m n Γ' hΓ hΓ' clb).
    rewrite distr_subst /= in aux. exact aux.
  - cbn. constructor 4.
    + rewrite hΓ'. rewrite Nat.add_comm. eapply closedn_subst; cbn;
        [now rewrite clb|]. rewrite hΓ in cl. eapply closed_upwards; tea; lia.
    + eapply (aux _ _ h (S m) n); cbn; tea; lia.
  - cbn. constructor 5 => //.
    + rewrite hΓ'. rewrite Nat.add_comm. eapply closedn_subst; cbn;
        [now rewrite clb|]. rewrite hΓ in cl. eapply closed_upwards; tea; lia.
    + eapply (aux _ _ h (S m) n); cbn; tea; lia.
  - rewrite subst_mkApps map_app /=. eapply ca_nested; tea.
    + eapply All_map, (All_impl hidx); intros x clx. rewrite hΓ'.
      rewrite Nat.add_comm. eapply closedn_subst; cbn; [now rewrite clb|].
      rewrite hΓ in clx. eapply closed_upwards; tea; lia.
    + clear -aux hpars hΓ hΓ' clb. induction hpars; cbn; constructor; auto.
      exact (aux _ _ p m n Γ' hΓ hΓ' clb).
Qed.

Lemma cstr_arg_cumulativity_it_mkProd_or_LetIn {Σ mdecl Γ Δ t} :
  closedn_ctx #|Γ| Δ ->
  cstr_arg_cumulativity Σ mdecl (Γ ,,, Δ) t ->
  cstr_arg_cumulativity Σ mdecl Γ (it_mkProd_or_LetIn Δ t).
Proof.
  induction Δ as [|[na [b|] ty] Δ IH] in t |- *; cbn; auto.
  all: move/andb_and => [clΔ cld] h; apply IH => //; cbn in cld.
  - move/andb_and: cld => [clb clty]. constructor 3.
    eapply (cstr_arg_cumulativity_subst_let b _ _ h 0 #|Γ ,,, Δ|); len.
  - constructor 4 => //. now len.
Qed.

Lemma cstr_arg_cumulativity_it_mkLambda_or_LetIn {Σ mdecl Γ Δ t} :
  nested_variance_ok mdecl ->
  closedn_ctx #|Γ| Δ ->
  cstr_arg_cumulativity Σ mdecl (Γ ,,, Δ) t ->
  cstr_arg_cumulativity Σ mdecl Γ (it_mkLambda_or_LetIn Δ t).
Proof.
  intros hv.
  induction Δ as [|[na [b|] ty] Δ IH] in t |- *; cbn; auto.
  all: move/andb_and => [clΔ cld] h; apply IH => //; cbn in cld.
  - move/andb_and: cld => [clb clty]. constructor 3.
    eapply (cstr_arg_cumulativity_subst_let b _ _ h 0 #|Γ ,,, Δ|); len.
  - constructor 5 => //. now len.
Qed.

Lemma notin_ctx_closedn_ctx sp rc k Δ :
  notin_ctx sp rc k Δ -> closedn_ctx k Δ.
Proof.
  rewrite /notin_ctx. induction Δ as [|d Δ IH]; cbn; auto.
  move/andb_and => [h hd]. apply/andb_and; split; auto.
  move: hd; rewrite /test_decl /notin; destruct decl_body; cbn;
    rtoProp; intuition auto.
Qed.

Lemma notin_closedn sp rc k t : notin sp rc k t -> closedn k t.
Proof. now move/andb_and => []. Qed.

(** The views of positive arguments, without strictly positive uniform
    parameters, are positive argument types. *)
Fixpoint positive_argument_cumulativity {Σ mdecl sp rc k lax a}
  (h : positive_argument Σ mdecl sp rc k lax a) {struct h} :
  sp = [] -> forall Γ, #|Γ| = k ->
  cstr_arg_cumulativity Σ mdecl Γ
    (argument_to_term #|ind_bodies mdecl| #|sp| k a)
with positive_inst_cumulativity {Σ mdecl sp rc k mdecl' sp' j l}
  (h : positive_inst Σ mdecl sp rc k mdecl' sp' j l) {struct h} :
  sp = [] -> nested_variance_ok mdecl -> forall Γ, #|Γ| = k ->
  All (cstr_arg_cumulativity Σ mdecl Γ)
    (map (fun p => it_mkLambda_or_LetIn p.1
      (argument_to_term #|ind_bodies mdecl| #|sp| (k + #|p.1|) p.2)) l).
Proof.
  - destruct h; intros -> Γ hΓ; cbn.
    + constructor 1. rewrite hΓ. now eapply notin_closedn.
    + now destruct j.
    + apply cstr_arg_cumulativity_it_mkProd_or_LetIn.
      { rewrite hΓ. now eapply notin_ctx_closedn_ctx. }
      eapply ca_concl with idecl.
      * now cbn in e0.
      * solve_all. len. rewrite hΓ Nat.add_comm. now eapply notin_closedn.
      * red; len. rewrite hΓ. eapply nth_error_Some_length in e as hi.
        split; [lia|split; [lia|]].
        replace (_ - _ + _ - _) with (#|ind_bodies mdecl| - S i) by lia.
        rewrite -nth_error_rev //.
    + apply cstr_arg_cumulativity_it_mkProd_or_LetIn.
      { rewrite hΓ. now eapply notin_ctx_closedn_ctx. }
      eapply ca_nested; tea.
      * solve_all. len. rewrite hΓ Nat.add_comm. now eapply notin_closedn.
      * exact (positive_inst_cumulativity _ _ _ _ _ _ _ _ _ p eq_refl i
          (Γ ,,, largs) ltac:(len; lia)).
  - destruct h; intros -> hv Γ hΓ; cbn; constructor.
    + apply cstr_arg_cumulativity_it_mkLambda_or_LetIn => //.
      { rewrite hΓ. now eapply notin_ctx_closedn_ctx. }
      exact (positive_argument_cumulativity _ _ _ _ _ _ _ p eq_refl (Γ ,,, ll)
        ltac:(len; lia)).
    + exact (positive_inst_cumulativity _ _ _ _ _ _ _ _ _ h eq_refl hv Γ hΓ).
Qed.

Lemma cstr_cumulativity_of {Σ mdecl i k rc t} :
  positive_cstr Σ mdecl [] false i k rc t ->
  forall Γ, #|Γ| = k -> cstr_cumulativity Σ mdecl i Γ t.
Proof.
  intros h. remember [] as sp eqn:hsp. remember false as rcm eqn:hrcm.
  induction h; intros Γ hΓ; subst.
  - constructor 3; [now constructor 1|]. eapply IHh; cbn; auto.
  - constructor 2. eapply IHh; auto.
  - constructor 3.
    + exact (positive_argument_cumulativity p eq_refl Γ eq_refl).
    + eapply IHh; cbn; auto.
  - constructor 1. solve_all.
Qed.

Lemma on_ctype_cumulativity {cf}
  {Pcmp P Σ mdecl i idecl ind_indices cdecl cs} :
  on_constructor Pcmp P Σ mdecl i idecl ind_indices cdecl cs ->
  cstr_cumulativity Σ.1 mdecl i [] (cstr_type cdecl).
Proof.
  intros onc. exact (cstr_cumulativity_of onc.(on_ctype_positive) [] eq_refl).
Qed.

Lemma cstr_cumulativity_it_mkProd_or_LetIn Σ mdecl i Γ Δ t :
  cstr_cumulativity Σ mdecl i Γ (it_mkProd_or_LetIn Δ t) ->
  All_local_env
    (fun Δ j => cstr_arg_cumulativity Σ mdecl (Γ ,,, Δ) (j_typ j))
    (smash_context [] Δ) *
  cstr_cumulativity Σ mdecl i (Γ ,,, smash_context [] Δ) (expand_lets Δ t).
Proof.
  revert Γ t; unfold expand_lets, expand_lets_k;
   induction Δ as [|[na [b|] ty] Δ] using ctx_length_rev_ind; intros Γ t.
  - simpl; intuition auto. now rewrite subst_empty lift0_id.
  - rewrite it_mkProd_or_LetIn_app /=; intros H; depelim H.
    solve_discr. rewrite smash_context_app_def.
    rewrite /subst1 subst_it_mkProd_or_LetIn in H.
    specialize (X (subst_context [b] 0 Δ) ltac:(len; lia) _ _ H).
    simpl; len in X. len.
    destruct X; split; auto. simpl.
    rewrite extended_subst_app /= !subst_empty !lift0_id lift0_context.
    rewrite subst_app_simpl; len => /=.
    simpl.
    epose proof (distr_lift_subst_rec _ [b] (context_assumptions Δ) #|Δ| 0).
    rewrite !Nat.add_0_r in H0. now erewrite <- H0.
  - rewrite it_mkProd_or_LetIn_app /=; intros H; depelim H.
    solve_discr. rewrite smash_context_app_ass.
    specialize (X Δ ltac:(len; lia) _ _ H).
    simpl; len.
    destruct X; split; auto. simpl.
    eapply All_local_env_app.
    constructor; auto.
    eapply (All_local_env_impl _ _ _ a). intros; auto.
    now rewrite app_context_assoc. simpl.
    rewrite extended_subst_app /=.
    rewrite subst_app_simpl; len => /=.
    simpl.
    rewrite subst_context_lift_id // lift0_context.
    rewrite Nat.add_comm Nat.add_1_r subst_reli_lift_id.
    apply context_assumptions_length_bound. now rewrite app_context_assoc.
Qed.
