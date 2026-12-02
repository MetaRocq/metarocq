(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICTyping PCUICReflect
  PCUICGlobalEnv PCUICEquality PCUICPrimitive.
From Equations Require Import Equations.

(** * Stored contexts of matches are the declaration's

  PCUIC matches store their predicate and branch contexts, while Template
  matches only store binder names and take the contexts from the
  declaration. In well-typed terms, the stored contexts are the
  declaration's ones, up to names, and there is one branch per constructor.
  [stored_ctxs_ok Σ t] checks this for every match of [t], including the
  ones in stored contexts. It is used to translate the comparison of
  stored contexts (see [eq_case_ctxs]) to Template, where it is a
  comparison of the declaration's contexts. See CASESVARIANCE.md. *)

Definition ctx_terms (Γ : context) : list (option term × term) :=
  map (fun d => (decl_body d, decl_type d)) Γ.

Definition stored_case_ok (Σ : global_env) (ci : case_info)
  (p : predicate term) (brs : list (branch term)) : bool :=
  match lookup_inductive Σ ci.(ci_ind) with
  | Some (mdecl, idecl) =>
    (ctx_terms p.(pcontext) ==
      ctx_terms (ind_predicate_context ci.(ci_ind) mdecl idecl)) &&
    forallb2 (fun cdecl br => ctx_terms br.(bcontext) ==
      ctx_terms (cstr_branch_context ci.(ci_ind) mdecl cdecl))
      idecl.(ind_ctors) brs
  | None => false
  end.

Fixpoint stored_ctxs_ok (Σ : global_env) (t : term) : bool :=
  match t with
  | tEvar _ args => forallb (stored_ctxs_ok Σ) args
  | tApp f a | tProd _ f a | tLambda _ f a =>
    stored_ctxs_ok Σ f && stored_ctxs_ok Σ a
  | tLetIn _ b ty b' =>
    [&& stored_ctxs_ok Σ b, stored_ctxs_ok Σ ty & stored_ctxs_ok Σ b']
  | tCase ci p c brs =>
    [&& stored_case_ok Σ ci p brs,
      forallb (stored_ctxs_ok Σ) p.(pparams),
      test_context (stored_ctxs_ok Σ) p.(pcontext),
      stored_ctxs_ok Σ p.(preturn),
      stored_ctxs_ok Σ c &
      forallb (fun br => test_context (stored_ctxs_ok Σ) br.(bcontext) &&
        stored_ctxs_ok Σ br.(bbody)) brs]
  | tProj _ c => stored_ctxs_ok Σ c
  | tFix mfix _ | tCoFix mfix _ =>
    forallb (fun d => stored_ctxs_ok Σ d.(dtype) &&
      stored_ctxs_ok Σ d.(dbody)) mfix
  | tPrim p => test_primu (fun _ => true) (stored_ctxs_ok Σ) p
  | _ => true
  end.

Lemma stored_case_ok_map Σ ci p p' brs brs' :
  pcontext p' = pcontext p ->
  map bcontext brs' = map bcontext brs ->
  stored_case_ok Σ ci p' brs' = stored_case_ok Σ ci p brs.
Proof.
  rewrite /stored_case_ok => -> hbrs.
  destruct lookup_inductive as [[mdecl idecl]|] => //. f_equal.
  induction (ind_ctors idecl) in brs, brs', hbrs |- *;
    destruct brs, brs'; cbn in *; try congruence.
  injection hbrs => hb ->. now rewrite (IHl _ _ hb).
Qed.

Lemma stored_ctxs_ok_subst_instance Σ u t :
  stored_ctxs_ok Σ t@[u] = stored_ctxs_ok Σ t.
Proof.
  induction t using term_forall_list_ind; cbn; rewrite ?forallb_map;
    try solve [ rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 //; f_equal; solve_all ].
  all: try solve [solve_all].
  - destruct X as [hpars [hctx hret]].
    rewrite (stored_case_ok_map _ _ p _ l) //.
    1: now rewrite map_map.
    rewrite IHt hret /id.
    have -> : forallb (fun x => stored_ctxs_ok Σ x@[u]) (pparams p) =
      forallb (stored_ctxs_ok Σ) (pparams p) by solve_all.
    have -> : forallb (fun x : branch term =>
       test_context (stored_ctxs_ok Σ)
         (bcontext (map_branch (subst_instance u) (fun x0 => x0) x)) &&
       stored_ctxs_ok Σ
         (bbody (map_branch (subst_instance u) (fun x0 => x0) x)))
      l = forallb (fun br : branch term =>
       test_context (stored_ctxs_ok Σ) (bcontext br) &&
       stored_ctxs_ok Σ (bbody br)) l.
    { solve_all. }
    reflexivity.
  - destruct p as [? []]; cbn in X |- *; rewrite ?IHt //.
    destruct X as [h1 [h2 h3]]. rewrite h1 h2 forallb_map. f_equal.
    f_equal. solve_all.
Qed.

Lemma stored_ctxs_ok_subst_inv Σ s k t :
  stored_ctxs_ok Σ (subst s k t) -> stored_ctxs_ok Σ t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn;
    rewrite ?forallb_map; intros; rtoProp;
    try solve [ intuition eauto; solve_all ].
  - destruct X as [hpars [hctx hret]].
    rewrite (stored_case_ok_map _ _ p _ l) in H.
    1: reflexivity.
    1: now rewrite map_map.
    repeat split; eauto.
    1: solve_all.
    solve_all; move: H4 => /andP [] //.
  - destruct p as [? []]; cbn in X, H |- *; rtoProp; intuition eauto.
    rewrite forallb_map in H. solve_all.
Qed.

Lemma stored_ctxs_ok_lift Σ n k t :
  stored_ctxs_ok Σ (lift n k t) = stored_ctxs_ok Σ t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn;
    rewrite ?forallb_map;
    try solve [ rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 //; f_equal; solve_all ].
  all: try solve [solve_all].
  - destruct X as [hpars [hctx hret]].
    rewrite (stored_case_ok_map _ _ p _ l) //.
    1: now rewrite map_map.
    rewrite IHt hret /id.
    have -> : forallb (fun x => stored_ctxs_ok Σ (lift n k x)) (pparams p) =
      forallb (stored_ctxs_ok Σ) (pparams p) by solve_all.
    have -> : forallb (fun x : branch term =>
       test_context (stored_ctxs_ok Σ)
         (bcontext (map_branch_k (lift n) id k x)) &&
       stored_ctxs_ok Σ (bbody (map_branch_k (lift n) id k x)))
      l = forallb (fun br : branch term =>
       test_context (stored_ctxs_ok Σ) (bcontext br) &&
       stored_ctxs_ok Σ (bbody br)) l.
    { solve_all. cbn. now rewrite b. }
    reflexivity.
  - solve_all; cbn; now rewrite a b.
  - solve_all; cbn; now rewrite a b.
  - destruct p as [? []]; cbn in X |- *; rewrite ?IHt //.
    destruct X as [h1 [h2 h3]]. rewrite h1 h2 forallb_map. f_equal.
    f_equal. solve_all.
Qed.

Lemma ctx_terms_eq_names Γ Δ :
  eq_context_upto_names Γ Δ -> ctx_terms Γ = ctx_terms Δ.
Proof.
  induction 1; cbn; auto. f_equal; auto.
  destruct r; subst; reflexivity.
Qed.

Lemma test_context_ctx_terms f Γ Δ :
  ctx_terms Γ = ctx_terms Δ -> test_context f Γ = test_context f Δ.
Proof.
  induction Γ in Δ |- *; destruct Δ; cbn; try discriminate; auto.
  move=> [=] hb ht /IHΓ ->. rewrite /test_decl hb ht //.
Qed.

Lemma test_context_map2_set_binder_name f (nas : list aname) Γ :
  #|nas| = #|Γ| ->
  test_context f (map2 set_binder_name nas Γ) = test_context f Γ.
Proof.
  intros hl. apply test_context_ctx_terms.
  induction nas in Γ, hl |- *; destruct Γ; cbn in *; try lia; auto.
  f_equal. apply IHnas. lia.
Qed.

Lemma test_context_stored_subst_inv Σ s k Γ :
  test_context (stored_ctxs_ok Σ) (subst_context s k Γ) ->
  test_context (stored_ctxs_ok Σ) Γ.
Proof.
  induction Γ as [|d Γ IH]; cbn; auto.
  rewrite subst_context_snoc /= => /andP [] h hd.
  apply/andP; split; [now apply IH|].
  move: hd. destruct d as [na [b|] ty]; rewrite /test_decl /=;
    intros; rtoProp; intuition eauto using stored_ctxs_ok_subst_inv.
Qed.

Lemma test_context_stored_subst_instance Σ u Γ :
  test_context (stored_ctxs_ok Σ) Γ@[u] = test_context (stored_ctxs_ok Σ) Γ.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH]; cbn; auto;
    rewrite /test_decl /= ?stored_ctxs_ok_subst_instance IH //.
Qed.

Lemma test_context_inst_case_inv Σ (nas : list aname) pars u ctx stored :
  #|nas| = #|ctx| -> eq_context_upto_names ctx stored ->
  test_context (stored_ctxs_ok Σ)
    (map2 set_binder_name nas (inst_case_context pars u ctx)) ->
  test_context (stored_ctxs_ok Σ) stored.
Proof.
  intros hl eq.
  rewrite test_context_map2_set_binder_name.
  { rewrite /inst_case_context; now len. }
  move/test_context_stored_subst_inv.
  rewrite test_context_stored_subst_instance.
  now rewrite (test_context_ctx_terms _ _ _ (ctx_terms_eq_names _ _ eq)).
Qed.

Lemma ctx_inst_stored {cf : checker_flags} {Σ : global_env_ext} {Γ ts Ts} :
  ctx_inst (fun Γ t T => (Σ ;;; Γ |- t : T) * stored_ctxs_ok Σ t) Γ ts Ts ->
  forallb (stored_ctxs_ok Σ) ts.
Proof.
  induction 1; cbn; auto. destruct t0 as [_ ->]; auto.
Qed.

(** Well-typed terms satisfy [stored_ctxs_ok]: the typing rule of matches
    relates the stored contexts to the declaration's ones, and types the
    instantiated contexts, from which the stored ones are recovered. *)
Theorem typing_stored_ctxs_ok {cf : checker_flags} :
  env_prop (fun Σ Γ t T => stored_ctxs_ok Σ t)
    (fun Σ Γ j =>
      option_default (stored_ctxs_ok Σ) (j_term j) true &&
      stored_ctxs_ok Σ (j_typ j))
    (fun Σ Γ => test_context (stored_ctxs_ok Σ) Γ).
Proof.
  apply typing_ind_env; intros; cbn; auto.
  - destruct X as (Htm & s & [Hty HP] & _).
    apply/andP; split; [|exact HP].
    destruct (j_term j); cbn in *; auto.
    destruct Htm; auto.
  - clear X wfΓ. induction X0; cbn; auto; cbn in *; rtoProp;
      rewrite /test_decl /=; intuition auto; now apply/andP.
  - cbn in H0. rtoProp. repeat (apply/andP; split); auto.
  - have hlk : lookup_inductive Σ ci = Some (mdecl, idecl).
    { apply declared_inductive_lookup_gen.
      unshelve eapply declared_inductive_to_gen; eauto. }
    have hpars := ctx_inst_stored X2.
    rewrite forallb_app in hpars. move/andP: hpars => [hpars _].
    move: H4; rewrite test_context_app => /andP [] _ hpred.
    have hp := test_context_inst_case_inv Σ (forget_types (pcontext p))
      (pparams p) (puinst p) (ind_predicate_context ci mdecl idecl)
      (pcontext p) ltac:(now rewrite length_map (All2_length X0))
      ltac:(now symmetry) hpred.
    rewrite hpars hp H3 H7 /=.
    apply/andP; split.
    + rewrite /stored_case_ok hlk (ctx_terms_eq_names _ _ X0) eqb_refl /=.
      clear -X4. induction X4; cbn; auto.
      rewrite (ctx_terms_eq_names _ _ r0.1) eqb_refl /=. auto.
    + eapply All_forallb, (All2i_All_right X4). cbn.
      intros i cdecl br [eqbr [hbr [[_ hbody] _]]].
      move: hbr; rewrite test_context_app => /andP [] _ hbr.
      have hb := test_context_inst_case_inv Σ (forget_types (bcontext br))
        (pparams p) (puinst p) (cstr_branch_context ci mdecl cdecl)
        (bcontext br) ltac:(now rewrite length_map (All2_length eqbr))
        ltac:(now symmetry) hbr.
      now rewrite hb hbody.
  - eapply All_forallb.
    eapply All_impl; [eapply All_mix; [exact X0|exact X2]|].
    cbn. intros d [h1 h2]. rewrite /on_def_type /on_def_body /= in h1 h2.
    rtoProp. now apply/andP.
  - eapply All_forallb.
    eapply All_impl; [eapply All_mix; [exact X0|exact X2]|].
    cbn. intros d [h1 h2]. rewrite /on_def_type /on_def_body /= in h1 h2.
    rtoProp. now apply/andP.
  - destruct X0; cbn; auto.
    rewrite hty hdef /= !andb_true_r. now eapply All_forallb.
Qed.

Lemma typing_stored_ctxs_ok_term {cf : checker_flags} {Σ : global_env_ext}
  {Γ t T} : wf Σ -> Σ ;;; Γ |- t : T -> stored_ctxs_ok Σ t.
Proof.
  intros wfΣ ht. eapply (env_prop_typing typing_stored_ctxs_ok); eauto.
Qed.

Lemma isType_stored_ctxs_ok {cf : checker_flags} {Σ : global_env_ext}
  {Γ T} : wf Σ -> isType Σ Γ T -> stored_ctxs_ok Σ T.
Proof.
  intros wfΣ (_ & s & hs & _). now eapply typing_stored_ctxs_ok_term.
Qed.
