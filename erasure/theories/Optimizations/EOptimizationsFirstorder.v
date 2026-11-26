(** The λ□ optimisations collapse on first-order values. *)

From Stdlib Require Import List Arith Lia ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EGlobalEnv EProgram
  EWcbvEval EWellformed ELiftSubst EFirstorder.
From MetaRocq.Erasure Require EImplementBox EImplementLazyForce.
From MetaRocq.Erasure.Optimizations Require Import EExtraFlags ESpecRel ELiftConstants
  ECommonSubexpr ELboxOptsSimDB ELboxOpts ELboxOptsSim ELboxOptsSimEval
  ELboxOptsSimStatic ELboxOptsWf.

Set Default Goal Selector "!".
#[local] Set Warnings "-signature-auto-inline".

Definition same_inductives (Σ Σ' : global_declarations) : Prop :=
  forall kn mdecl, lookup_minductive Σ kn = Some mdecl -> lookup_minductive Σ' kn = Some mdecl.

Lemma same_inductives_refl Σ : same_inductives Σ Σ.
Proof. now intros kn m. Qed.

Lemma same_inductives_trans Σ Σ' Σ'' :
  same_inductives Σ Σ' -> same_inductives Σ' Σ'' -> same_inductives Σ Σ''.
Proof. intros H H' kn m E. now apply H', H. Qed.

Lemma same_inductives_eq Σ Σ' :
  (forall kn, lookup_minductive Σ' kn = lookup_minductive Σ kn) -> same_inductives Σ Σ'.
Proof. intros H kn m E. now rewrite H. Qed.

Lemma extends_same_inductives Σ Σ' : extends Σ Σ' -> same_inductives Σ Σ'.
Proof.
  intros H kn m. unfold lookup_minductive.
  destruct (lookup_env Σ kn) as [d|] eqn:E => //.
  now rewrite (H _ _ E).
Qed.

Lemma lookup_constructor_pars_args_minductive Σ ind c r :
  lookup_constructor_pars_args Σ ind c = Some r ->
  exists mdecl, lookup_minductive Σ (inductive_mind ind) = Some mdecl.
Proof.
  rewrite /lookup_constructor_pars_args /lookup_constructor /lookup_inductive.
  destruct lookup_minductive as [m|] => //. now exists m.
Qed.

Lemma same_inductives_lookup_constructor_pars_args Σ Σ' ind c r :
  same_inductives Σ Σ' ->
  lookup_constructor_pars_args Σ ind c = Some r ->
  lookup_constructor_pars_args Σ' ind c = Some r.
Proof.
  intros H.
  rewrite /lookup_constructor_pars_args /lookup_constructor /lookup_inductive.
  destruct (lookup_minductive Σ (inductive_mind ind)) as [m|] eqn:E => //.
  now rewrite (H _ _ E).
Qed.

Lemma firstorder_evalue_block_same_inductives Σ Σ' t :
  same_inductives Σ Σ' -> firstorder_evalue_block Σ t -> firstorder_evalue_block Σ' t.
Proof.
  intros H; move: t.
  apply: firstorder_evalue_block_elim => i n args hl _ ih.
  constructor => //. now eapply same_inductives_lookup_constructor_pars_args.
Qed.

Lemma firstorder_ind_value_same_inductives Σ Σ' t :
  same_inductives Σ Σ' -> firstorder_evalue_block Σ t ->
  ∥ firstorder_ind_value Σ t ∥ -> ∥ firstorder_ind_value Σ' t ∥.
Proof.
  intros H fo [h]. revert h. move: t fo.
  apply: firstorder_evalue_block_elim => ind c args hl _ IH h.
  inversion h as [? ? ? hco hargs]; subst.
  assert (∥ All (firstorder_ind_value Σ') args ∥) as [hargs'].
  { clear -IH hargs. induction hargs as [|a l ha hl IHl]; [now sq; constructor|].
    inversion IH as [|? ? Ha IH']; subst.
    destruct (Ha ha) as [ha']. destruct (IHl IH') as [hl']. sq; now constructor. }
  sq. constructor => //.
  destruct (lookup_constructor_pars_args_minductive _ _ _ _ hl) as [m E].
  move: hco. rewrite /is_coind /lookup_inductive_kind E (H _ _ E) //.
Qed.

Definition fo_block_value (Σ : global_declarations) (t : term) : Prop :=
  firstorder_evalue_block Σ t /\ ∥ firstorder_ind_value Σ t ∥.

Lemma fo_block_value_same_inductives Σ Σ' t :
  same_inductives Σ Σ' -> fo_block_value Σ t -> fo_block_value Σ' t.
Proof.
  intros H [fo hi]. split.
  - now eapply firstorder_evalue_block_same_inductives.
  - now eapply firstorder_ind_value_same_inductives.
Qed.

Lemma same_inductives_gchain p p' v v' : gchain p p' v v' -> same_inductives p.1 p'.1.
Proof.
  induction 1 as [|p p' p'' v v' v'' [_ _ Hind _ _ _] _ _ IH].
  - apply same_inductives_refl.
  - eapply same_inductives_trans; tea. apply same_inductives_eq. now intros.
Qed.

Lemma same_inductives_cse efl Σ : same_inductives Σ (cse_env efl Σ).
Proof. apply same_inductives_eq. intros. apply lookup_minductive_cse. Qed.

Lemma same_inductives_optimize_env o Σ : same_inductives Σ (optimize_env o Σ).
Proof. apply same_inductives_eq. intros. apply lookup_minductive_optimize_env. Qed.

Lemma same_inductives_lift_program {efl : EEnvFlags} p :
  wf_eprogram efl p -> same_inductives p.1 (lift_program efl p).1.
Proof.
  unfold lift_program. destruct (lift_enabled efl p.1) eqn:He.
  2:{ intros _. apply same_inductives_refl. }
  unfold lift_enabled in He. move/andP: He => [/andP [HtC _] Hnl].
  apply NoLift_of in Hnl.
  destruct p as [Σ t]; cbn in *. intros [Hwg Hwt].
  have Hinv := lift_env_inv HtC Σ Hnl Hwg.
  destruct (lift_env Σ) as [Σ1 tbl]. cbn in Hinv.
  destruct Hinv as [Hok Hfr Hind Hcst Hnone Hwf1].
  destruct (lift_body_spec tbl t) as (t' & vs & -> & Hin & Hr). rewrite new_decls_nd. cbn.
  apply same_inductives_eq. intros k. rewrite nd_minductive; auto.
Qed.

Lemma same_inductives_implement_box Σ : same_inductives Σ (EImplementBox.implement_box_env Σ).
Proof.
  apply same_inductives_eq. intros kn. unfold lookup_minductive.
  rewrite EImplementBox.lookup_env_implement_box.
  destruct lookup_env as [[]|]; cbn; congruence.
Qed.

Lemma same_inductives_implement_lazy_force Σ :
  same_inductives Σ (EImplementLazyForce.implement_lazy_force_env Σ).
Proof.
  apply same_inductives_eq. intros kn. unfold lookup_minductive.
  rewrite EImplementLazyForce.lookup_env_implement_lazy_force.
  destruct lookup_env as [[]|]; cbn; congruence.
Qed.

Lemma Forall2_collapse {A} (R : A -> A -> Prop) l l' :
  Forall (fun x => forall y, R x y -> y = x) l -> Forall2 R l l' -> l' = l.
Proof.
  intros H H2; induction H2; inversion H; subst; f_equal; auto.
Qed.

Lemma firstorder_Gv Σw Σ Σ' v v' : firstorder_evalue_block Σw v -> Gv Σ Σ' v v' -> v' = v.
Proof.
  intros H; revert v'. induction H using firstorder_evalue_block_elim; intros v' HG.
  depelim HG. f_equal. eapply Forall2_collapse; tea.
Qed.

Lemma firstorder_gchain Σw p p' v v' : firstorder_evalue_block Σw v -> gchain p p' v v' -> v' = v.
Proof.
  intros H Hc; induction Hc as [|p p' p'' v v' v'' Hst HG Hc IH]; auto.
  eapply firstorder_Gv in HG; tea. subst. auto.
Qed.

Section Values.
  Context {wfl : WcbvFlags}.

  Lemma value_construct_args Σ ind c args :
    value Σ (tConstruct ind c args) -> All (value Σ) args.
  Proof.
    intros Hv.
    change (value Σ (mkApps (tConstruct ind c args) [])) in Hv.
    apply value_mkApps_inv in Hv as [[[_ Hat]|[_ Hc]]|[Hne _ _]] => //.
    - destruct args; [constructor|]. depelim Hat; cbn in *; try discriminate;
        depelim p.
    - destruct Hc as (ind' & c' & mdecl & idecl & cdecl & args' & [_ _ [= _ _ <-] _ Hall]).
      exact Hall.
  Qed.

  Lemma value_not_const Σ kn : value Σ (tConst kn) -> False.
  Proof.
    intros Hv. change (value Σ (mkApps (tConst kn) [])) in Hv.
    apply value_mkApps_inv in Hv as [[[_ Hat]|[_ Hc]]|[Hne _ _]] => //.
    - depelim Hat; cbn in *; try discriminate; depelim p.
    - destruct Hc as (? & ? & ? & ? & ? & ? & [_ _ [=] _ _]).
  Qed.

  Lemma firstorder_lift_rel Σw Σ' v v' :
    firstorder_evalue_block Σw v -> value Σ' v' -> lift_rel Σ' v v' -> v' = v.
  Proof.
    intros H; revert v'. induction H using firstorder_evalue_block_elim; intros v' Hv HG.
    depelim HG.
    - exfalso. eapply value_not_const; tea.
    - f_equal. apply value_construct_args in Hv.
      match goal with
      | [ IH : Forall _ args, HF : Forall2 _ args _ |- _ ] =>
          clear -IH HF Hv; induction HF; inversion IH; subst; depelim Hv; f_equal; auto
      end.
  Qed.
End Values.

(** [R] may relate a block to a cofixpoint application, hence the detour through [S]. *)

Inductive S : term -> term -> Prop :=
| S_construct ind c args args' :
    Forall2 S args args' -> S (tConstruct ind c args) (tConstruct ind c args')
| S_app f f' a a' : S f f' -> S a a' -> S (tApp f a) (tApp f' a')
| S_cofix s t : isCoFix (head t) -> S s t.

Lemma S_ind' (P : term -> term -> Prop) :
  (forall ind c args args', Forall2 S args args' -> Forall2 P args args' ->
     P (tConstruct ind c args) (tConstruct ind c args')) ->
  (forall f f' a a', S f f' -> P f f' -> S a a' -> P a a' -> P (tApp f a) (tApp f' a')) ->
  (forall s t, isCoFix (head t) -> P s t) ->
  forall s t, S s t -> P s t.
Proof.
  intros Hc Ha Hco.
  fix F 3. intros s t [ind c args args' Hargs | f f' a a' Hf Ha' | s' t' H].
  - apply Hc; auto.
    induction Hargs as [|x y l l' Hx Hl IH]; constructor; auto.
  - apply Ha; auto.
  - now apply Hco.
Qed.

Lemma firstorder_S Σw t : firstorder_evalue_block Σw t -> S t t.
Proof.
  move: t. apply: firstorder_evalue_block_elim => i n args _ _ IH.
  constructor. clear -IH. induction IH; constructor; auto.
Qed.

Lemma S_wf_eq {efl : EEnvFlags} Σ s t :
  has_tApp -> has_tCoFix = false ->
  S s t -> wellformed Σ 0 t -> s = t.
Proof.
  intros Happ Hco. induction 1 using S_ind'; intros Hwf; auto.
  - f_equal. cbn in Hwf.
    assert (Hargs : forallb (wellformed Σ 0) args').
    { move: Hwf. destruct cstr_as_blocks; rtoProp; intuition auto.
      destruct args'; cbn in *; auto. }
    match goal with [ H : Forall2 (fun x y => _ -> x = y) _ _ |- _ ] =>
      clear -H Hargs; induction H; cbn in Hargs; rtoProp; f_equal; intuition auto end.
  - cbn in Hwf. rtoProp. f_equal; intuition auto.
  - exfalso. rewrite -(mkApps_head_spine t) wellformed_mkApps // in Hwf.
    destruct (head t); cbn in *; try discriminate.
    rewrite Hco in Hwf. cbn in Hwf. discriminate.
Qed.

Lemma S_head s t : S s t ->
  match head t with
  | tConstruct _ _ _ | tCoFix _ _ => True
  | _ => False
  end.
Proof.
  induction 1 using S_ind'; rewrite ?head_tApp; auto; try exact I.
  destruct (head t); cbn in *; auto; discriminate.
Qed.

Lemma dead_head_shape f : dead_head f ->
  match head f with tLambda _ _ | tFix _ _ => True | _ => False end.
Proof.
  intros [(na & d & ->)|(mf & idx & cs & -> & _)]; rewrite ?head_mkApps; exact I.
Qed.

Section LboxFO.
  Context {wfl : WcbvFlags}.
  Hypothesis Hguard : with_guarded_fix = false.
  Hypothesis Hprop : with_prop_case = false.

  Lemma value_shape Σ t :
    value Σ t ->
    match t with
    | tBox | tLambda _ _ | tConstruct _ _ _ | tFix _ _ | tCoFix _ _ | tPrim _
    | tLazy _ | tApp _ _ => True
    | _ => False
    end.
  Proof.
    intros [t' Hat|ind c mdecl idecl cdecl args ? ? ? ?|f args Hh Hne Hall]; auto.
    - destruct Hat as [t0 i|]; [destruct t0; cbn in i; auto; try easy|cbn; auto].
    - destruct args using rev_case; [congruence|]. rewrite mkApps_app /= //.
  Qed.

  Lemma value_app_arg Σ f a : value Σ (tApp f a) -> value Σ a.
  Proof.
    intros H. remember (tApp f a) as t eqn:E.
    destruct H as [? X|? ? ? ? ? ? ? ? ? ?|f0 args vh nn al].
    - exfalso. destruct X as [? i|?]; subst; [cbn in i|]; discriminate.
    - discriminate.
    - destruct (exists_last nn) as (l & x & ->). rewrite mkApps_app in E. cbn in E.
      injection E as <- <-. apply All_app in al as [_ al]. now depelim al.
  Qed.

  Definition PS Σ' (s t : term) : Prop :=
    value Σ' t ->
    (isCoFix (head s) -> isCoFix (head t)) /\ (forall s0, S s0 s -> S s t).

  Lemma PS_cofix Σ' s t : isCoFix (head t) -> PS Σ' s t.
  Proof. intros H Hv; split; intros; [exact H|now apply S_cofix]. Qed.

  Ltac triv :=
    unfold PS; intros; split;
    [rewrite ?head_tApp; cbn; intros Hc; discriminate Hc
    |intros s0 Hs0; exfalso; apply S_head in Hs0; rewrite ?head_tApp in Hs0; exact Hs0].

  Ltac leaf :=
    unfold PS; intros; split;
    [rewrite ?head_tApp; cbn; intros Hc; solve [discriminate Hc|exact Hc]
    |intros s0 Hs0; inversion Hs0; subst; cbn in *; try discriminate; try contradiction;
     solve [constructor; auto|apply S_cofix; reflexivity]].

  Lemma R_S Σ' :
    (forall s t, R Σ' s t -> PS Σ' s t) /\
    (forall s t, Rh Σ' s t -> PS Σ' s t) /\
    (forall l l', Rs Σ' l l' ->
       Forall (fun a => exists s0, S s0 a) l -> All (value Σ') l' -> Forall2 S l l') /\
    (forall l l', Rbrs Σ' l l' -> True) /\
    (forall l l', Rdefs Σ' l l' -> True).
  Proof.
    apply R_mutind.
    all: try solve [intros; exact I].
    all: try solve [intros; assumption].
    all: try solve [triv].
    all: try solve [leaf].
    all: try solve [intros; constructor].
    - (* R_cofix *) intros. apply PS_cofix. now rewrite head_mkApps.
    - (* R_eval *) intros t v0 t' _ IH [ev] _ _ Hv.
      assert (t' = v0) as -> by (eapply eval_value; eassumption). exact (IH Hv).
    - (* R_exp *) intros ys s u t' _ IH Hred _ _ Hv.
      destruct ys as [|y ys]; cbn in *.
      + apply value_shape in Hv. destruct Hred; cbn in Hv; contradiction.
      + assert (Hl : value Σ' (tLambda y (mk_lambdas ys u))) by (now do 2 constructor).
        destruct (IH Hl) as [H1 H2]. split.
        * intros Hc. specialize (H1 Hc). cbn in H1. discriminate.
        * intros s0 Hs0. specialize (H2 _ Hs0). apply S_head in H2. destruct H2.
    - (* Rh_app *) intros f f' a a' _ IHf _ IHa Hv.
      destruct (IHf (value_app_head Hguard _ _ _ Hv)) as [F1 F2].
      destruct (IHa (value_app_arg _ _ _ Hv)) as [_ A2].
      split; [rewrite !head_tApp; exact F1|].
      intros s0 Hs0. destruct (isCoFix (head f)) eqn:Hc.
      + apply S_cofix. rewrite head_tApp. now apply F1.
      + inversion Hs0; subst; [apply S_app; eauto|].
        match goal with
        | [ H : is_true (isCoFix _) |- _ ] => rewrite head_tApp Hc in H; discriminate H
        end.
    - (* Rh_construct *) intros ind c args args' _ IH Hv.
      split; [cbn; intros Hc; discriminate Hc|]. intros s0 Hs0.
      constructor. apply IH.
      + inversion Hs0; subst; [|cbn in *; discriminate].
        match goal with
        | [ HF : Forall2 S _ args |- _ ] => clear -HF; induction HF; constructor; eauto
        end.
      + now apply value_construct_args in Hv.
    - (* Rh_app_dead *) intros f t0 a' _ _ Hd _ _ _ _ Hv.
      apply dead_head_shape in Hd. split.
      + rewrite !head_tApp. intros Hc. exfalso. revert Hc Hd.
        destruct (head f); cbn; intros; try discriminate; contradiction.
      + intros s0 Hs0. exfalso. apply S_head in Hs0. rewrite head_tApp in Hs0.
        revert Hs0 Hd. destruct (head f); cbn; intros; contradiction.
    - (* Rs_cons *) intros t t' l l' _ IH _ IHl Hl Hv.
      inversion Hl as [|? ? [s0 Hs0] Hl']; subst. depelim Hv.
      constructor; [|now eauto]. destruct (IH v) as [_ H2]. eauto.
  Qed.

  Inductive obsv : term -> term -> Prop :=
  | obsv_refl v : obsv v v
  | obsv_step Σ' v v' v'' :
      R Σ' v v' -> ∥ value Σ' v' ∥ -> obsv v' v'' -> obsv v v''.

  Lemma obsv_fo v v'' :
    obsv v v'' -> (exists s, S s v) ->
    (forall s, S s v'' -> s = v'') -> v = v''.
  Proof.
    induction 1 as [v|Σ' v v' v'' HR [Hval] Hobs IH]; intros [s Hs] Hfo; auto.
    pose proof (proj2 (proj1 (R_S Σ') _ _ HR Hval) _ Hs) as HS.
    assert (v' = v'') as -> by (apply IH; eauto).
    now apply Hfo.
  Qed.

  Lemma chain_pres_v n : forall Σ Σ' t t' v,
    itr env_step n Σ Σ' -> itr Rall n t t' -> fixshape_env Σ -> fixshape t ->
    closed_env Σ -> closedn 0 t ->
    eval Σ t v ->
    exists v', ∥ eval Σ' t' v' ∥ /\ obsv v v'.
  Proof.
    induction n; cbn; intros Σ Σ' t t' v He Ht Hfe Hft Hcl Hct ev.
    - subst. exists v. split; [now sq|constructor].
    - destruct He as (Σ1 & He1 & He), Ht as (t1 & Ht1 & Ht).
      destruct (step_pres Hguard Hprop _ _ _ _ _ He1 Ht1 Hfe Hft Hcl Hct ev)
        as [((Hfe1 & Hft1) & (Hcl1 & Hct1)) (v1 & [ev1] & Hv1)].
      destruct (IHn _ _ _ _ _ He Ht Hfe1 Hft1 Hcl1 Hct1 ev1) as (v' & ev' & Hv').
      exists v'. split; auto. econstructor; tea.
      sq. eapply eval_to_value; eassumption.
  Qed.

  Variable o : lbox_opts.
  Hypothesis Hnode : forall t, chain t (rewrite_node o t).

  Lemma lbox_opts_program_pres_v (p : program) v :
    closed_env p.1 -> closedn 0 p.2 -> fixshape_env p.1 -> fixshape p.2 ->
    eval p.1 p.2 v ->
    exists v', ∥ eval (lbox_opts_program o p).1 (lbox_opts_program o p).2 v' ∥ /\ obsv v v'.
  Proof.
    intros Hcl Hct Hfe Hft ev.
    destruct (optimize_env_chain o Hnode p.1) as [n Hn].
    destruct (optimize_chain o Hnode p.2) as [[m Hm] _].
    eapply (chain_pres_v (Nat.max n m)); tea.
    - eapply itr_pad; tea; [apply env_step_refl|lia].
    - eapply itr_pad; tea; [apply Rall_refl|lia].
  Qed.
End LboxFO.

Lemma lbox_opts_program_fo_gen {wfl : WcbvFlags} {efl : EEnvFlags} (o : lbox_opts) :
  with_guarded_fix = false -> with_prop_case = false ->
  has_tApp -> has_tCoFix = false ->
  (forall t, chain t (rewrite_node o t)) ->
  forall (p : program) (v v' : term),
  wf_eprogram efl p ->
  wf_eprogram efl (lbox_opts_program o p) ->
  (exists s, S s v) ->
  eval_eprogram wfl p v ->
  eval_eprogram wfl (lbox_opts_program o p) v' ->
  v' = v.
Proof.
  intros Hguard Hprop Happ Hco Hnode p v v' [wfΣ wft] [wfΣ' wft'] Hfo [ev] [ev'].
  assert (Hpres : exists v1, ∥ eval (lbox_opts_program o p).1 (lbox_opts_program o p).2 v1 ∥
                         /\ obsv v v1).
  { refine (lbox_opts_program_pres_v Hguard Hprop o Hnode p v _ _ _ _ ev).
    - now eapply wellformed_closed_env.
    - now eapply wellformed_closed.
    - now eapply wf_glob_fixshape.
    - now eapply wellformed_fixshape. }
  destruct Hpres as (v1 & [ev1] & Hobs).
  rewrite (eval_deterministic ev' ev1). symmetry.
  eapply (obsv_fo Hguard); tea.
  intros s Hs.
  eapply (S_wf_eq (efl := efl)); [exact Happ|exact Hco|exact Hs|].
  eapply (eval_wellformed (efl := efl)); tea.
Qed.

Lemma lbox_opts_program_fo (o : lbox_opts) :
  (forall t, chain (wfl := extra_wcbv_flags) t (rewrite_node o t)) ->
  forall Σw (p : program) (v v' : term),
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program o p) ->
  firstorder_evalue_block Σw v ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program o p) v' ->
  v' = v.
Proof.
  intros Hnode Σw p v v' wf wf' Hfo ev ev'.
  refine (lbox_opts_program_fo_gen (wfl := extra_wcbv_flags) (efl := extra_env_flags) o
            eq_refl eq_refl eq_refl eq_refl Hnode p v v' wf wf' _ ev ev').
  eexists. now eapply firstorder_S.
Qed.

Lemma case_id_fo Σw p v v' :
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program case_id_opts p) ->
  firstorder_evalue_block Σw v ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program case_id_opts p) v' ->
  v' = v.
Proof. apply lbox_opts_program_fo, case_id_node. Qed.

Lemma iota_fo Σw p v v' :
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program iota_opts p) ->
  firstorder_evalue_block Σw v ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program iota_opts p) v' ->
  v' = v.
Proof. apply lbox_opts_program_fo. intros; apply lbox_node. Qed.

Lemma lbox_opts_fo o Σw p v v' :
  wf_eprogram extra_env_flags p ->
  wf_eprogram extra_env_flags (lbox_opts_program (without_case_id o) p) ->
  firstorder_evalue_block Σw v ->
  eval_eprogram extra_wcbv_flags p v ->
  eval_eprogram extra_wcbv_flags (lbox_opts_program (without_case_id o) p) v' ->
  v' = v.
Proof. apply lbox_opts_program_fo. intros; apply lbox_node. Qed.
