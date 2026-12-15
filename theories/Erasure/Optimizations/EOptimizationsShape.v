(** The λ□ optimisations keep the shape of values.

    [vshape v v'] says that [v'] has the shape of [v]: constructor blocks of the same
    constructor whose arguments have the same shapes, the same primitive integers, floats and
    strings, primitive arrays whose default values and elements have the same shapes, and
    otherwise values with heads of the same kind: boxes, functions (λ-abstractions and
    fixpoints) or lazy values. The values of the programs optimised by
    the λ□ simplifications ([iota_shape], [case_id_shape], [lbox_opts_shape]) and by
    [lift_constants] ([lift_constants_shape]) have the shapes of the values of the original
    programs. ([common_subexpressions] keeps the values, and [specialize_instances] relates
    them by [ESpecRel.Gv] steps, which keep the heads of values.)

    The relations [R] of the λ□ simplifications and the steps of the static chains may relate a
    constructor block to a cofixpoint application: the intermediate relation [vshape_co]
    allows them, and the well-formedness of the final value (without cofixpoints) rules them
    out, as in [EOptimizationsFirstorder]. *)

From Stdlib Require Import List Arith Lia ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames BasicAst Primitive.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EGlobalEnv EProgram
  EWcbvEval EWellformed ELiftSubst.
From MetaRocq.Erasure.Optimizations Require Import EExtraFlags ESpecRel ELiftConstants
  ECommonSubexpr ELboxOptsSimDB ELboxOpts ELboxOptsSim ELboxOptsSimEval
  ELboxOptsSimStatic ELboxOptsWf EOptimizationsFirstorder.

Set Default Goal Selector "!".
#[local] Set Warnings "-signature-auto-inline".

(** ** Shapes of values *)

Definition is_prim_array (p : prim_val term) : bool :=
  match prim_val_tag p with primArray => true | _ => false end.

(** Heads of the same kind, for the values that are neither constructor blocks nor primitive
    values *)
Definition same_head_kind (h h' : term) : bool :=
  match h, h' with
  | tBox, tBox => true
  | (tLambda _ _ | tFix _ _), (tLambda _ _ | tFix _ _) => true
  | tLazy _, tLazy _ => true
  | _, _ => false
  end.

Lemma same_head_kind_trans h1 h2 h3 :
  same_head_kind h1 h2 -> same_head_kind h2 h3 -> same_head_kind h1 h3.
Proof.
  destruct h1, h2 => //; destruct h3 => //=.
Qed.

Inductive vshape : term -> term -> Prop :=
| vshape_refl v : vshape v v
| vshape_construct ind c args args' :
    Forall2 vshape args args' -> vshape (tConstruct ind c args) (tConstruct ind c args')
| vshape_head v v' : same_head_kind (head v) (head v') -> vshape v v'
| vshape_array d d' vs vs' :
    vshape d d' -> Forall2 vshape vs vs' ->
    vshape (tPrim (prim_array {| array_default := d; array_value := vs |}))
      (tPrim (prim_array {| array_default := d'; array_value := vs' |})).

(** The intermediate relation, which also relates any value to a cofixpoint application *)
Inductive vshape_co : term -> term -> Prop :=
| vshape_co_refl v : vshape_co v v
| vshape_co_construct ind c args args' :
    Forall2 vshape_co args args' -> vshape_co (tConstruct ind c args) (tConstruct ind c args')
| vshape_co_head v v' : same_head_kind (head v) (head v') -> vshape_co v v'
| vshape_co_cofix v v' : isCoFix (head v') -> vshape_co v v'
| vshape_co_array d d' vs vs' :
    vshape_co d d' -> Forall2 vshape_co vs vs' ->
    vshape_co (tPrim (prim_array {| array_default := d; array_value := vs |}))
      (tPrim (prim_array {| array_default := d'; array_value := vs' |})).

Lemma vshape_ind' (P : term -> term -> Prop) :
  (forall v, P v v) ->
  (forall ind c args args', Forall2 vshape args args' -> Forall2 P args args' ->
     P (tConstruct ind c args) (tConstruct ind c args')) ->
  (forall v v', same_head_kind (head v) (head v') -> P v v') ->
  (forall d d' vs vs', vshape d d' -> P d d' -> Forall2 vshape vs vs' -> Forall2 P vs vs' ->
     P (tPrim (prim_array {| array_default := d; array_value := vs |}))
       (tPrim (prim_array {| array_default := d'; array_value := vs' |}))) ->
  forall v v', vshape v v' -> P v v'.
Proof.
  intros Hr Hc Hh Ha. fix F 3.
  intros v v' [v0|ind c args args' Hargs|v0 v0' H|d d' vs vs' Hd Hvs].
  - apply Hr.
  - apply Hc; auto. induction Hargs; constructor; auto.
  - now apply Hh.
  - apply Ha; auto. induction Hvs; constructor; auto.
Qed.

Lemma vshape_co_ind' (P : term -> term -> Prop) :
  (forall v, P v v) ->
  (forall ind c args args', Forall2 vshape_co args args' -> Forall2 P args args' ->
     P (tConstruct ind c args) (tConstruct ind c args')) ->
  (forall v v', same_head_kind (head v) (head v') -> P v v') ->
  (forall v v', isCoFix (head v') -> P v v') ->
  (forall d d' vs vs', vshape_co d d' -> P d d' -> Forall2 vshape_co vs vs' -> Forall2 P vs vs' ->
     P (tPrim (prim_array {| array_default := d; array_value := vs |}))
       (tPrim (prim_array {| array_default := d'; array_value := vs' |}))) ->
  forall v v', vshape_co v v' -> P v v'.
Proof.
  intros Hr Hc Hh Hco Ha. fix F 3.
  intros v v' [v0|ind c args args' Hargs|v0 v0' H|v0 v0' H|d d' vs vs' Hd Hvs].
  - apply Hr.
  - apply Hc; auto. induction Hargs; constructor; auto.
  - now apply Hh.
  - now apply Hco.
  - apply Ha; auto. induction Hvs; constructor; auto.
Qed.

Lemma vshape_vshape_co v v' : vshape v v' -> vshape_co v v'.
Proof.
  induction 1 using vshape_ind'.
  - apply vshape_co_refl.
  - now apply vshape_co_construct.
  - now apply vshape_co_head.
  - now apply vshape_co_array.
Qed.

Lemma same_head_kind_construct h ind c args : same_head_kind h (tConstruct ind c args) = false.
Proof. destruct h => //. Qed.

Lemma same_head_kind_prim h p : same_head_kind h (tPrim p) = false.
Proof. destruct h => //. Qed.

Lemma same_head_kind_prim_l p h : same_head_kind (tPrim p) h = false.
Proof. destruct h => //. Qed.

(** The elements of an array value are values *)
Lemma value_prim_array_inv {wfl : WcbvFlags} Σ d vs :
  value Σ (tPrim (prim_array {| array_default := d; array_value := vs |})) ->
  value Σ d × All (value Σ) vs.
Proof.
  intros Hv.
  change (value Σ (mkApps (tPrim (prim_array {| array_default := d; array_value := vs |})) []))
    in Hv.
  apply value_mkApps_inv in Hv as [[[_ Hat]|[_ Hc]]|[Hne _ _]] => //.
  - depelim Hat; cbn in *; try discriminate.
    match goal with H : primitive_value _ _ |- _ => depelim H end. split; assumption.
  - destruct Hc as (? & ? & ? & ? & ? & ? & [_ _ [=] _ _]).
Qed.

Lemma vshape_co_cofix_inv v v' : vshape_co v v' -> isCoFix (head v) -> isCoFix (head v').
Proof.
  destruct 1 => //; cbn; auto.
  destruct (head v) => //.
Qed.

Lemma vshape_co_trans v1 v2 v3 : vshape_co v1 v2 -> vshape_co v2 v3 -> vshape_co v1 v3.
Proof.
  intros H; revert v3. induction H using vshape_co_ind'; intros v3 H'; auto.
  - inversion H' as [|ind' c' args0 args'' H2| v0 v0' Hk|v0 v0' Hc|]; subst.
    + now constructor.
    + constructor. clear -H0 H2. induction H0 in args'', H2 |- *; inversion H2; subst;
        constructor; auto.
    + apply vshape_co_head. cbn in Hk |- *. now destruct (head v3).
    + now apply vshape_co_cofix.
  - destruct H' as [|ind c args args' H2|v0 v0' Hk|v0 v0' Hc|d d' vs vs' Hd Hvs].
    + now apply vshape_co_head.
    + cbn in H. now rewrite same_head_kind_construct in H.
    + apply vshape_co_head. eapply same_head_kind_trans; tea.
    + now apply vshape_co_cofix.
    + cbn in H. now rewrite same_head_kind_prim in H.
  - apply vshape_co_cofix. eapply vshape_co_cofix_inv; tea.
  - inversion H' as [| |v0 v0' Hk|v0 v0' Hc|d0 d'' vs0 vs'' Hd' Hvs']; subst.
    + now apply vshape_co_array.
    + cbn in Hk. now destruct (head v3).
    + now apply vshape_co_cofix.
    + constructor; [now apply IHvshape_co|].
      clear -H1 Hvs'. induction H1 in vs'', Hvs' |- *; inversion Hvs'; subst;
        constructor; auto.
Qed.

Lemma vshape_trans v1 v2 v3 : vshape v1 v2 -> vshape v2 v3 -> vshape v1 v3.
Proof.
  intros H; revert v3. induction H using vshape_ind'; intros v3 H'; auto.
  - inversion H' as [|ind' c' args0 args'' H2| v0 v0' Hk|]; subst.
    + now constructor.
    + constructor. clear -H0 H2. induction H0 in args'', H2 |- *; inversion H2; subst;
        constructor; auto.
    + apply vshape_head. cbn in Hk |- *. now destruct (head v3).
  - destruct H' as [|ind c args args' H2|v0 v0' Hk|d d' vs vs' Hd Hvs].
    + now apply vshape_head.
    + cbn in H. now rewrite same_head_kind_construct in H.
    + apply vshape_head. eapply same_head_kind_trans; tea.
    + cbn in H. now rewrite same_head_kind_prim in H.
  - inversion H' as [| |v0 v0' Hk|d0 d'' vs0 vs'' Hd' Hvs']; subst.
    + now apply vshape_array.
    + cbn in Hk. now destruct (head v3).
    + constructor; [now apply IHvshape|].
      clear -H1 Hvs'. induction H1 in vs'', Hvs' |- *; inversion Hvs'; subst;
        constructor; auto.
Qed.

Lemma wellformed_head_cofix {efl : EEnvFlags} Σ t k :
  isCoFix (head t) -> wellformed Σ k t -> has_tCoFix.
Proof.
  induction t in k |- *; intros Hh Hw; cbn in Hh, Hw; try discriminate.
  - rewrite head_tApp in Hh. rtoProp. eauto.
  - now rtoProp.
Qed.

(** Without cofixpoints in the final value, [vshape_co] is [vshape] *)
Lemma vshape_co_wf {efl : EEnvFlags} Σ v v' :
  has_tCoFix = false -> cstr_as_blocks ->
  vshape_co v v' -> wellformed Σ 0 v' -> vshape v v'.
Proof.
  intros Hco Hbl. induction 1 using vshape_co_ind'; intros Hwf; try now constructor.
  - constructor. cbn in Hwf. rewrite Hbl in Hwf. move/and3P: Hwf => [_ _ Hargs].
    clear -H0 Hargs. induction H0; constructor; cbn in Hargs; rtoProp; auto.
  - exfalso. rewrite (wellformed_head_cofix _ _ _ H Hwf) in Hco. discriminate.
  - cbn in Hwf. move/andP: Hwf => [_ Hwf]. rewrite /test_array_model /= in Hwf.
    move/andP: Hwf => [Hd Hl]. apply vshape_array; [now apply IHvshape_co|].
    clear -H1 Hl. induction H1; constructor; cbn in Hl; rtoProp; auto.
Qed.

(** ** Values with the flags of the λ□ optimisations *)

Section Values.
  Context {wfl : WcbvFlags}.
  Hypothesis Hguard : with_guarded_fix = false.
  Hypothesis Hblock : with_constructor_as_block = true.

  (** With unguarded fixpoints and constructor blocks, the applications that are values are
      applications of cofixpoints *)
  Lemma value_app_cofix Σ f a : value Σ (tApp f a) -> isCoFix (head f).
  Proof.
    have E : tApp f a = mkApps (head f) (spine f ++ [a]).
    { by rewrite mkApps_app /= mkApps_head_spine. }
    rewrite E. intros Hv. apply value_mkApps_inv in Hv; [|apply head_nApp].
    destruct Hv as [[[Hl _]|[Hl _]]|[_ Hh _]].
    - now destruct (spine f).
    - now destruct (spine f).
    - destruct Hh as [? ? ? ? ? Hb| |? ? ? ? ? Hf]; cbn; auto.
      + congruence.
      + rewrite Hguard in Hf. destruct Hf.
  Qed.

  Lemma vshape_co_lambda s na b na' b' :
    vshape_co s (tLambda na b) -> vshape_co s (tLambda na' b').
  Proof.
    intros H. inversion H; subst; apply vshape_co_head => //.
  Qed.

  Lemma fun_head_same_kind na b w : fun_head w -> same_head_kind (tLambda na b) (head w).
  Proof.
    rewrite /fun_head /isFixApp. move/orP => [|].
    - destruct w => //.
    - now destruct (head w).
  Qed.

  Ltac not_value H :=
    solve [ apply value_shape in H; cbn in H; contradiction
          | apply value_app_cofix in H; cbn in H; discriminate ].

  (** [R] keeps the shapes of values *)
  Lemma R_vshape_co Σ' :
    (forall s t, R Σ' s t -> forall Σ, value Σ s -> value Σ' t -> vshape_co s t) /\
    (forall s t, Rh Σ' s t -> forall Σ, value Σ s -> value Σ' t -> vshape_co s t) /\
    (forall l l', Rs Σ' l l' -> forall Σ, All (value Σ) l -> All (value Σ') l' ->
       Forall2 vshape_co l l') /\
    (forall l l', Rbrs Σ' l l' -> True) /\
    (forall l l', Rdefs Σ' l l' -> True).
  Proof.
    apply R_mutind.
    all: try solve [intros; exact I].
    all: try solve [intros; constructor].
    all: try solve [intros; match goal with H : value _ _ |- _ => not_value H end].
    all: try solve [intros; apply vshape_co_head; reflexivity].
    - (* R_head *) intros t t' _ IH. exact IH.
    - (* R_cofix *) intros. apply vshape_co_cofix. now rewrite head_mkApps_nApp.
    - (* R_eval *) intros t v0 t' _ IH [ev] _ _ Σ Hv Hv'.
      have E : t' = v0 by eapply eval_value; eassumption.
      subst t'. eapply IH; eassumption.
    - (* R_exp *) intros ys s u t' _ IH Hred _ _ Σ Hv Hv'.
      destruct ys as [|y ys]; cbn [mk_lambdas] in *.
      + apply value_shape in Hv'. destruct Hred; cbn in Hv'; contradiction.
      + eapply vshape_co_lambda, IH; [exact Hv|]. now do 2 constructor.
    - (* R_fix_part: [tarity] says that [w] is a function *)
      intros x xs mf idx cs args t0 w _ _ _ Har _ _ _ _ Σ _ _.
      apply vshape_co_head. refine (fun_head_same_kind x _ w _). destruct #|xs|; apply Har.
    - (* Rh_app *) intros f f' a a' _ IHf _ _ Σ Hv Hv'.
      apply vshape_co_cofix. rewrite head_tApp.
      eapply vshape_co_cofix_inv; [|exact (value_app_cofix _ _ _ Hv)].
      eapply IHf; eapply value_app_head; tea.
    - (* Rh_cofix *) intros. now apply vshape_co_cofix.
    - (* Rh_construct *) intros ind c args args' _ IH Σ Hv Hv'.
      constructor. eapply IH; eapply value_construct_args; eassumption.
    - (* Rh_prim_array *) intros d d' v v' _ IHd _ IHv Σ Hv Hv'.
      apply value_prim_array_inv in Hv as [Hd Hvs].
      apply value_prim_array_inv in Hv' as [Hd' Hvs'].
      apply vshape_co_array; [exact (IHd _ Hd Hd')|exact (IHv _ Hvs Hvs')].
    - (* Rh_app_dead *) intros f t0 a' _ _ Hd _ _ _ _ _ Σ Hv _.
      apply value_app_cofix in Hv. apply dead_head_shape in Hd.
      exfalso. destruct (head f) => //.
    - (* Rs_cons *) intros t t' l l' _ IH _ IHl Σ Hl Hl'.
      depelim Hl. depelim Hl'. constructor; eauto.
  Qed.

  (** [lift_rel] keeps the shapes of values *)
  Lemma lift_rel_vshape_co Σ' v v' : lift_rel Σ' v v' -> value Σ' v' -> vshape_co v v'.
  Proof.
    revert v v'. fix IH 3. intros v v' H Hv'.
    destruct H; try solve [constructor|not_value Hv'|apply vshape_co_head; reflexivity].
    - apply vshape_co_cofix. rewrite head_tApp. exact (value_app_cofix _ _ _ Hv').
    - now apply vshape_co_cofix.
    - constructor. apply value_construct_args in Hv'. clear -IH H Hv'.
      induction H; depelim Hv'; constructor; auto.
    - apply value_prim_array_inv in Hv' as [Hd Hvs].
      apply vshape_co_array; [now apply IH|].
      clear -IH H0 Hvs. induction H0; depelim Hvs; constructor; auto.
  Qed.

  (** The chains of [R] steps between values keep their shapes *)
  Lemma obsv_vshape_co Σ v v'' : obsv v v'' -> value Σ v -> vshape_co v v''.
  Proof.
    intros H. induction H as [v|Σ' v v' v'' HR [Hval] Hobs IH] in Σ |- *; intros Hv.
    - apply vshape_co_refl.
    - eapply vshape_co_trans; [|exact (IH _ Hval)].
      exact (proj1 (R_vshape_co Σ') _ _ HR _ Hv Hval).
  Qed.
End Values.

(** ** The λ□ simplifications keep the shapes of values *)

Lemma lbox_opts_program_shape_gen {wfl : WcbvFlags} {efl : EEnvFlags} (o : lbox_opts) :
  with_guarded_fix = false -> with_prop_case = false -> with_constructor_as_block = true ->
  has_tApp -> has_tCoFix = false -> cstr_as_blocks ->
  (forall t, chain t (rewrite_node o t)) ->
  forall (p : program) (v v' : term),
  wf_eprogram efl p ->
  wf_eprogram efl (lbox_opts_program o p) ->
  eval_eprogram wfl p v ->
  eval_eprogram wfl (lbox_opts_program o p) v' ->
  vshape v v'.
Proof.
  intros Hguard Hprop Hblock Happ Hco Hbl Hnode p v v' [wfΣ wft] [wfΣ' wft'] [ev] [ev'].
  assert (Hpres : exists v1, ∥ eval (lbox_opts_program o p).1 (lbox_opts_program o p).2 v1 ∥
                         /\ obsv v v1).
  { refine (lbox_opts_program_pres_v Hguard Hprop o Hnode p v _ _ _ _ ev).
    - now eapply wellformed_closed_env.
    - now eapply wellformed_closed.
    - now eapply wf_glob_fixshape.
    - now eapply wellformed_fixshape. }
  destruct Hpres as (v1 & [ev1] & Hobs).
  rewrite (eval_deterministic ev' ev1).
  eapply (vshape_co_wf (efl := efl) (lbox_opts_program o p).1); [exact Hco|exact Hbl| |].
  - eapply (obsv_vshape_co Hguard Hblock p.1); [exact Hobs|].
    eapply eval_to_value; exact ev.
  - eapply (eval_wellformed (efl := efl)); tea.
Qed.

Lemma lbox_opts_program_shape (o : lbox_opts) :
  (forall t, chain (wfl := extra_wcbv_flags) t (rewrite_node o t)) ->
  forall (p : program) (v v' : term),
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program o p) ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program o p) v' ->
  vshape v v'.
Proof.
  intros Hnode. exact (lbox_opts_program_shape_gen (wfl := extra_wcbv_flags)
    (efl := extra_env_flags) o eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hnode).
Qed.

Lemma case_id_shape p v v' :
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program case_id_opts p) ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program case_id_opts p) v' ->
  vshape v v'.
Proof. apply lbox_opts_program_shape, case_id_node. Qed.

Lemma iota_shape p v v' :
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program iota_opts p) ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program iota_opts p) v' ->
  vshape v v'.
Proof. apply lbox_opts_program_shape. intros; apply lbox_node. Qed.

Lemma lbox_opts_shape o p v v' :
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program (without_case_id o) p) ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program (without_case_id o) p) v' ->
  vshape v v'.
Proof. apply lbox_opts_program_shape. intros; apply lbox_node. Qed.

(** ** Lifting constants keeps the shapes of values *)

Lemma lift_rel_shape_gen {wfl : WcbvFlags} {efl : EEnvFlags} :
  with_guarded_fix = false -> with_constructor_as_block = true ->
  has_tApp -> has_tCoFix = false -> cstr_as_blocks ->
  forall (p : program) (v v' : term),
  wf_eprogram efl (lift_program efl p) ->
  eval_eprogram wfl (lift_program efl p) v' ->
  lift_rel (lift_program efl p).1 v v' ->
  vshape v v'.
Proof.
  intros Hguard Hblock Happ Hco Hbl p v v' [wfΣ' wft'] [ev'] Hrel.
  eapply (vshape_co_wf (efl := efl) (lift_program efl p).1); [exact Hco|exact Hbl| |].
  - eapply (lift_rel_vshape_co Hguard Hblock); [exact Hrel|].
    eapply eval_to_value; exact ev'.
  - eapply (eval_wellformed (efl := efl)); tea.
Qed.

Lemma lift_constants_shape p v v' :
  wf_eprogram extra_env_flags (lift_program extra_env_flags p) ->
  eval_eprogram extra_wcbv_flags (lift_program extra_env_flags p) v' ->
  lift_rel (lift_program extra_env_flags p).1 v v' ->
  vshape v v'.
Proof.
  exact (lift_rel_shape_gen (wfl := extra_wcbv_flags) (efl := extra_env_flags)
    eq_refl eq_refl eq_refl eq_refl eq_refl p v v').
Qed.
