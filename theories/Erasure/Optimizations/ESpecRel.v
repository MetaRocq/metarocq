(** Simulation relation for proving [EInstanceSpecialize] correct. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EInduction ELiftSubst
  ECSubst EGlobalEnv EWcbvEval EProgram EImplementBox.
From MetaRocq.Erasure Require EWellformed.
From MetaRocq.Erasure.Optimizations Require Import ELiftConstants EStaticArgs.
Import ListNotations.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Local Existing Instance block_wcbv_flags.

Definition brs_rel (R : term -> term -> Prop) : list (list name × term) -> list (list name × term) -> Prop :=
  Forall2 (fun br br' => br.1 = br'.1 /\ R br.2 br'.2).

Definition fix_rel (R : term -> term -> Prop) : mfixpoint term -> mfixpoint term -> Prop :=
  Forall2 (fun d d' => dname d = dname d' /\ rarg d = rarg d' /\ R (dbody d) (dbody d')).

(** Needed to simulate [eval_force_fix]. *)
Definition fix_shape (mf mf' : mfixpoint term) : Prop :=
  Forall2 (fun d d' => (isLambda (dbody d) || isLazy (dbody d)) /\
    (isLazy (dbody d) -> isLazy (dbody d'))) mf mf'.

Fixpoint fix_ok (t : term) : bool :=
  match t with
  | tEvar _ l => forallb fix_ok l
  | tLambda _ b => fix_ok b
  | tLetIn _ b b' => fix_ok b && fix_ok b'
  | tApp f a => fix_ok f && fix_ok a
  | tCase _ d brs => fix_ok d && forallb (fun br => fix_ok br.2) brs
  | tProj _ c => fix_ok c
  | tFix mf _ => forallb (fun d => (isLambda (dbody d) || isLazy (dbody d)) && fix_ok (dbody d)) mf
  | tCoFix mf _ => forallb (fun d => fix_ok (dbody d)) mf
  | tConstruct _ _ args => forallb fix_ok args
  | tPrim p => test_prim fix_ok p
  | tLazy u => fix_ok u
  | tForce u => fix_ok u
  | _ => true
  end.

Lemma wellformed_fix_ok {efl : EWellformed.EEnvFlags} Σ k t :
  EWellformed.wellformed Σ k t -> fix_ok t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros hw; rtoProp; eauto.
  - solve_all.
  - destruct EWellformed.cstr_as_blocks; rtoProp; [solve_all|now destruct args].
  - unfold EWellformed.wf_brs in *. destruct lookup_inductive; [|discriminate]. rtoProp. split; eauto. solve_all.
  - unfold EWellformed.wf_fix_gen in *. rtoProp. solve_all.
    apply/andP; split; [|unfold test_def in *; eauto].
    destruct (dbody x), EWellformed.has_tLazy_Force => //.
  - unfold EWellformed.wf_fix_gen in *. rtoProp. solve_all.
  - depelim X; cbn in *; rtoProp; auto. unfold test_array_model in *; cbn in *. rtoProp; solve_all.
    apply All_forallb. eapply All_impl; [exact (All_mix b H1)|]. cbn. intros x [hx hw]. eauto.
Qed.

Lemma fix_shape_subst σ σ' k k' mf mf' : fix_shape mf mf' ->
  fix_shape (map (map_def (subst σ k)) mf) (map (map_def (subst σ' k')) mf').
Proof.
  induction 1 as [|d d' l l' [Hok Hl] H IH]; cbn; constructor; auto.
  destruct d as [na b ra], d' as [na' b' ra']; cbn in *.
  destruct b; cbn in Hok |- *; try discriminate.
  - split; [reflexivity|]. intros [=].
  - split; [reflexivity|]. intros _. specialize (Hl eq_refl).
    destruct b'; cbn in Hl |- *; try discriminate; reflexivity.
Qed.

Lemma fix_shape_refl mf :
  forallb (fun d => isLambda (dbody d) || isLazy (dbody d)) mf -> fix_shape mf mf.
Proof. induction mf; cbn; intros; rtoProp; constructor; [split; auto|now apply IHmf]. Qed.

Section Rel.
  Variables Σ Σ' : global_declarations.

  Inductive Gs : term -> term -> Prop :=
  | Gs_box : Gs tBox tBox
  | Gs_rel n : Gs (tRel n) (tRel n)
  | Gs_var na : Gs (tVar na) (tVar na)
  | Gs_const kn : Gs (tConst kn) (tConst kn)
  | Gs_evar n ts ts' : Forall2 G ts ts' -> Gs (tEvar n ts) (tEvar n ts')
  | Gs_lambda na b b' : G b b' -> Gs (tLambda na b) (tLambda na b')
  | Gs_letin na v v' b b' : G v v' -> G b b' -> Gs (tLetIn na v b) (tLetIn na v' b')
  | Gs_app f f' a a' : G f f' -> G a a' -> Gs (tApp f a) (tApp f' a')
  | Gs_case ci d d' brs brs' : G d d' -> brs_rel G brs brs' -> Gs (tCase ci d brs) (tCase ci d' brs')
  | Gs_proj p u u' : G u u' -> Gs (tProj p u) (tProj p u')
  | Gs_fix mf mf' idx : fix_rel G mf mf' -> fix_shape mf mf' -> Gs (tFix mf idx) (tFix mf' idx)
  | Gs_cofix mf mf' idx : fix_rel G mf mf' -> Gs (tCoFix mf idx) (tCoFix mf' idx)
  | Gs_construct ind c args args' : Forall2 G args args' -> Gs (tConstruct ind c args) (tConstruct ind c args')
  | Gs_prim_int i : Gs (tPrim (prim_int i)) (tPrim (prim_int i))
  | Gs_prim_float f : Gs (tPrim (prim_float f)) (tPrim (prim_float f))
  | Gs_prim_string s : Gs (tPrim (prim_string s)) (tPrim (prim_string s))
  | Gs_prim_array d d' v v' :
      G d d' -> Forall2 G v v' ->
      Gs (tPrim (prim_array {| array_default := d; array_value := v |}))
         (tPrim (prim_array {| array_default := d'; array_value := v' |}))
  | Gs_lazy u u' : G u u' -> Gs (tLazy u) (tLazy u')
  | Gs_force u u' : G u u' -> Gs (tForce u) (tForce u')
  (* unfolding a source constant *)
  | Gs_unfold c decl b u :
      declared_constant Σ c decl -> cst_body decl = Some b -> closedn 0 u ->
      G b u -> Gs (tConst c) u
  (* beta with an arbitrary argument *)
  | Gs_beta f a na b' a' :
      G f (tLambda na b') -> G a a' -> Gs (tApp f a) (subst [a'] 0 b')
  (* unfolding an applied fixpoint *)
  | Gs_fix_unfold f a mfix' idx n fn' a' :
      G f (tFix mfix' idx) -> closedn 0 (tFix mfix' idx) ->
      cunfold_fix mfix' idx = Some (n, fn') -> G a a' ->
      Gs (tApp f a) (tApp fn' a')
  | Gs_iota ind npar d brs i c cargs' brs' br' :
      G d (tConstruct i c cargs') -> brs_rel G brs brs' ->
      nth_error brs' c = Some br' -> #|skipn npar cargs'| = #|br'.1| ->
      Gs (tCase (ind, npar) d brs) (subst (List.rev (skipn npar cargs')) 0 br'.2)
  (* a fixpoint applied to the dictionaries that its recursive calls pass on, and to
     one more argument, against its static argument transformation *)
  | Gs_sat mfix ds a F' a' :
      static_fix mfix 0 ds = Some F' -> closedn 0 (tFix mfix 0) -> fix_ok (tFix mfix 0) ->
      forallb fix_ok ds -> Forall (fun d => ∥ eval Σ d d ∥) ds -> G a a' ->
      Gs (tApp (mkApps (tFix mfix 0) ds) a) (tApp F' a')

  with G : term -> term -> Prop :=
  | G_s t u : Gs t u -> G t u
  (* folding into a target constant *)
  | G_fold fn decl' b' t :
      declared_constant Σ' fn decl' -> cst_body decl' = Some b' -> closedn 0 t ->
      G t b' -> G t (tConst fn)
  (* a closed value against a closed term evaluating to a related value *)
  | G_val va a' va' :
      closedn 0 va -> closedn 0 a' -> ∥ eval Σ va va ∥ -> ∥ eval Σ' a' va' ∥ ->
      Gv va va' -> G va a'

  with Gv : term -> term -> Prop :=
  | Gv_box : Gv tBox tBox
  | Gv_lambda na b b' : G b b' -> Gv (tLambda na b) (tLambda na b')
  | Gv_fix mf mf' idx : fix_rel G mf mf' -> fix_shape mf mf' -> Gv (tFix mf idx) (tFix mf' idx)
  | Gv_cofix mf mf' idx : fix_rel G mf mf' -> Gv (tCoFix mf idx) (tCoFix mf' idx)
  | Gv_lazy u u' : G u u' -> Gv (tLazy u) (tLazy u')
  | Gv_prim_int i : Gv (tPrim (prim_int i)) (tPrim (prim_int i))
  | Gv_prim_float f : Gv (tPrim (prim_float f)) (tPrim (prim_float f))
  | Gv_prim_string s : Gv (tPrim (prim_string s)) (tPrim (prim_string s))
  | Gv_prim_array d d' v v' :
      Gv d d' -> Forall2 Gv v v' ->
      Gv (tPrim (prim_array {| array_default := d; array_value := v |}))
         (tPrim (prim_array {| array_default := d'; array_value := v' |}))
  | Gv_construct ind c args args' : Forall2 Gv args args' -> Gv (tConstruct ind c args) (tConstruct ind c args')
  | Gv_app f f' a a' : Gv f f' -> Gv a a' -> Gv (tApp f a) (tApp f' a').

  Lemma Gv_G v v' : Gv v v' -> G v v'.
  Proof.
    revert v v'. fix IH 3. intros v v' H.
    destruct H; apply G_s; try (constructor; auto; fail).
    - constructor; auto.
      revert v v' H0. fix aux 3. intros ? ? []; constructor; auto.
    - constructor.
      revert args args' H. fix aux 3. intros ? ? []; constructor; auto.
  Qed.

  Lemma Forall2_Gv_G l l' : Forall2 Gv l l' -> Forall2 G l l'.
  Proof. induction 1; constructor; auto using Gv_G. Qed.

  Lemma G_refl t : fix_ok t -> G t t.
  Proof.
    induction t using term_forall_list_ind; cbn; intros Hok; rtoProp; apply G_s; try now constructor.
    all: try (constructor; eauto; solve_all; eapply All_Forall2_refl; tea; cbn; intuition eauto; fail).
    - constructor.
      2:{ apply fix_shape_refl. solve_all. }
      unfold fix_rel. solve_all. apply All_All2_refl. eapply All_impl; [exact Hok|].
      cbn. intros x [hx hy]. rtoProp. intuition eauto.
    - destruct p as [? []]; try constructor. depelim X. destruct p as [Hd Hv].
      destruct a; cbn in *. unfold test_array_model in Hok; cbn in Hok. rtoProp.
      constructor; auto. apply All2_Forall2, All_All2_refl.
      eapply All_impl; [exact (All_mix Hv (forallb_All _ _ H0))|]. cbn. intros y [hx hy]. auto.
  Qed.

  Lemma Forall2_G_refl l : forallb fix_ok l -> Forall2 G l l.
  Proof. induction l; cbn; intros; rtoProp; constructor; auto using G_refl. Qed.

  Lemma G_lazy_inv b b' : G (tLazy b) (tLazy b') -> G b b'.
  Proof.
    intros H. inversion H; subst.
    - match goal with Hs : Gs _ _ |- _ => now inversion Hs end.
    - match goal with ev : ∥ eval Σ' (tLazy b') _ ∥ |- _ => destruct ev as [ev]; depelim ev end.
      match goal with Hv : Gv _ _ |- _ => now inversion Hv end.
  Qed.

  Lemma G_mkApps f f' args args' :
    G f f' -> Forall2 G args args' -> G (mkApps f args) (mkApps f' args').
  Proof.
    intros Hf H. induction H in f, f', Hf |- *; cbn; auto.
    apply IHForall2. now apply G_s; constructor.
  Qed.

  Definition closed_pres (t : term) := forall k u, closedn k t -> G t u -> closedn k u.

  Lemma closed_pres_list l l' k :
    All closed_pres l -> forallb (closedn k) l -> Forall2 G l l' -> forallb (closedn k) l'.
  Proof.
    intros X Hc H. induction H in X, Hc |- *; cbn in *; auto.
    depelim X. move/andP: Hc => [Hx Hl]. apply/andP; split; eauto.
  Qed.

  Lemma closed_pres_brs (l l' : list (list name × term)) k :
    All (fun x => closed_pres x.2) l ->
    forallb (fun br => closedn (#|br.1| + k) br.2) l -> brs_rel G l l' ->
    forallb (fun br => closedn (#|br.1| + k) br.2) l'.
  Proof.
    intros X Hc H. induction H in X, Hc |- *; cbn in *; auto.
    depelim X. move/andP: Hc => [Hx Hl]. destruct H as [e Hr]. apply/andP; split; eauto.
    rewrite -e. eauto.
  Qed.

  Lemma closed_pres_mfix (m m' : mfixpoint term) k :
    All (fun d => closed_pres (dbody d)) m ->
    forallb (test_def (closedn k)) m -> fix_rel G m m' ->
    forallb (test_def (closedn k)) m'.
  Proof.
    intros X Hc H. induction H in X, Hc |- *; cbn in *; auto.
    depelim X. move/andP: Hc => [Hx Hl]. destruct H as (? & ? & Hr). apply/andP; split; eauto.
  Qed.

  Lemma G_closed t : closed_pres t.
  Proof.
    induction t using term_forall_list_ind; intros k u Hc H;
      (inversion H as [? ? Hs | | ]; subst;
       [inversion Hs; subst | reflexivity | eapply closed_upwards; tea; lia ]).
    all: cbn in Hc |- *; rtoProp; auto.
    all: try (eapply closed_upwards; tea; lia).
    - eapply closed_pres_list; tea.
    - (* beta *)
      match goal with H : G t1 (tLambda _ _) |- _ => specialize (IHt1 _ _ H0 H); cbn in IHt1 end.
      eapply closedn_subst; cbn; rewrite ?andb_true_r; eauto.
    - (* fix unfold *)
      split; eauto. eapply closed_upwards; [eapply closed_cunfold_fix; tea|lia].
    - (* static argument transformation *)
      split; eauto. eapply closed_upwards; [eapply closed_static_fix; tea|lia].
    - eapply closed_pres_list; tea.
    - split; eauto. eapply closed_pres_brs; tea.
    - (* iota *)
      match goal with H : G t (tConstruct _ _ _) |- _ => specialize (IHt _ _ H0 H); cbn in IHt end.
      match goal with H : brs_rel G _ _ |- _ => pose proof (closed_pres_brs _ _ _ X H1 H) as Hbrs end.
      eapply closedn_subst.
      + rewrite forallb_rev. now apply forallb_skipn.
      + rewrite List.length_rev. eapply (forallb_nth_error _ _ c) in Hbrs.
        rewrite H6 in Hbrs. cbn in Hbrs. rewrite H7. exact Hbrs.
    - match goal with H : fix_rel G _ _ |- _ => rewrite -(Forall2_length H); eapply closed_pres_mfix; tea end.
    - match goal with H : fix_rel G _ _ |- _ => rewrite -(Forall2_length H); eapply closed_pres_mfix; tea end.
    - depelim X. destruct p as [Hd Hv]. cbn in *. unfold test_array_model in *; cbn in *.
      rtoProp; split; eauto. eapply closed_pres_list; tea.
  Qed.

  Section Subst.
    Variables σ σ' : list term.
    Hypothesis Hσ : Forall2 G σ σ'.
    Hypothesis clσ : forallb (closedn 0) σ.
    Hypothesis clσ' : forallb (closedn 0) σ'.

    Definition subst_pres (t : term) := forall k u, G t u -> G (subst σ k t) (subst σ' k u).

    Lemma subst_pres_list l l' k :
      All subst_pres l -> Forall2 G l l' ->
      Forall2 G (map (subst σ k) l) (map (subst σ' k) l').
    Proof.
      intros X H. induction H in X |- *; cbn; constructor; depelim X; eauto.
    Qed.

    Lemma subst_pres_brs (l l' : list (list name × term)) k :
      All (fun x => subst_pres x.2) l -> brs_rel G l l' ->
      brs_rel G (map (fun br => (br.1, subst σ (#|br.1| + k) br.2)) l)
                (map (fun br => (br.1, subst σ' (#|br.1| + k) br.2)) l').
    Proof.
      intros X H. induction H as [|x y l l' [e Hr] H IH] in X |- *; cbn; constructor; depelim X.
      - cbn. split; auto. rewrite -e. now apply s.
      - now apply IH.
    Qed.

    Lemma subst_pres_mfix (m m' : mfixpoint term) k :
      All (fun d => subst_pres (dbody d)) m -> fix_rel G m m' ->
      fix_rel G (map (map_def (subst σ k)) m) (map (map_def (subst σ' k)) m').
    Proof.
      intros X H. induction H as [|x y l l' (e1 & e2 & Hr) H IH] in X |- *; cbn; constructor; depelim X.
      - cbn. repeat split; auto.
      - now apply IH.
    Qed.

    Lemma G_subst t : subst_pres t.
    Proof.
      induction t using term_forall_list_ind; intros k u H;
        (inversion H as [? ? Hs | ? ? ? ? ? ? Hcl | ? ? ? Hcl Hcl' ]; subst;
         [inversion Hs; subst
         | rewrite (subst_closed _ k _ (closed_upwards k Hcl ltac:(lia))); exact H
         | rewrite (subst_closed _ k _ (closed_upwards k Hcl ltac:(lia)))
                   (subst_closed _ k _ (closed_upwards k Hcl' ltac:(lia))); exact H ]).
      all: try (cbn; apply G_s; constructor; eauto; fail).
      - (* rel *)
        cbn. destruct (Nat.leb_spec k n); [|now apply G_refl].
        destruct (nth_error σ (n - k)) eqn:e.
        + destruct (Forall2_nth_error_l _ _ _ _ _ Hσ e) as (t' & e' & Ht). rewrite e'.
          rewrite !lift_closed; auto.
          * pose proof (forallb_nth_error _ _ (n - k) clσ) as Hc. rewrite e in Hc. exact Hc.
          * pose proof (forallb_nth_error _ _ (n - k) clσ') as Hc. rewrite e' in Hc. exact Hc.
        + pose proof (Forall2_length Hσ) as el.
          apply nth_error_None in e. rewrite el in e. apply nth_error_None in e. rewrite e -el.
          now apply G_refl.
      - cbn. apply G_s; constructor. now apply subst_pres_list.
      - (* beta *)
        rewrite distr_subst. cbn. apply G_s. eapply Gs_beta; eauto.
        match goal with H : G t1 (tLambda _ _) |- _ => apply (IHt1 k) in H; cbn in H; exact H end.
      - (* fix unfold *)
        cbn.
        pose proof H3 as Hfx; pose proof H4 as Hcu.
        assert (Hfn : closed fn') by (eapply closed_cunfold_fix; [exact Hfx|exact Hcu]).
        rewrite (subst_closed _ k fn' (closed_upwards k Hfn ltac:(lia))).
        apply G_s; eapply Gs_fix_unfold; [|exact Hfx|exact Hcu|eauto].
        match goal with H : G t1 (tFix _ _) |- _ =>
          apply (IHt1 k) in H; rewrite (subst_closed _ k _ (closed_upwards k Hfx ltac:(lia))) in H; exact H end.
      - (* static argument transformation *)
        have HcF' := closed_static_fix _ _ _ _ H2 H3.
        have Hcds : forallb (closedn 0) ds by (now move/static_fix_inv: H2 => [? [? [_ [_ [_ [_ [? _]]]]]]]).
        have Hch : closedn 0 (mkApps (tFix mfix 0) ds) by rewrite closedn_mkApps H3 Hcds.
        cbn. rewrite (subst_closed _ k _ (closed_upwards k Hch ltac:(lia)))
          (subst_closed _ k _ (closed_upwards k HcF' ltac:(lia))).
        apply G_s; eapply Gs_sat; eauto.
      - (* unfold *)
        match goal with Hc : is_true (closed u) |- _ =>
          rewrite (subst_closed _ k _ (closed_upwards k Hc ltac:(lia))) end. exact H.
      - cbn. apply G_s; constructor. now apply subst_pres_list.
      - cbn. apply G_s; constructor; eauto. now apply subst_pres_brs.
      - (* iota *)
        rewrite distr_subst. cbn. rewrite map_rev map_skipn List.length_rev.
        match goal with e : #|skipn _ _| = #|_| |- _ => rewrite e end.
        apply G_s.
        eapply (Gs_iota _ _ _ _ _ _ _ _ (br'.1, subst σ' (#|br'.1| + k) br'.2)).
        + match goal with H : G t (tConstruct _ _ _) |- _ => apply (IHt k) in H; cbn in H; exact H end.
        + now apply subst_pres_brs.
        + rewrite nth_error_map. match goal with e : nth_error _ _ = Some _ |- _ => rewrite e end. reflexivity.
        + cbn. rewrite -map_skipn length_map. assumption.
      - cbn. apply G_s; constructor; [|now apply fix_shape_subst].
        match goal with H : fix_rel G _ _ |- _ => rewrite -(Forall2_length H) end. now apply subst_pres_mfix.
      - cbn. apply G_s; constructor.
        match goal with H : fix_rel G _ _ |- _ => rewrite -(Forall2_length H) end. now apply subst_pres_mfix.
      - depelim X. destruct p as [Hd Hv]. cbn in *. apply G_s; constructor; eauto.
        now apply subst_pres_list.
    Qed.
  End Subst.

  Lemma G_subst0 σ σ' t u :
    Forall2 G σ σ' -> forallb (closedn 0) σ -> forallb (closedn 0) σ' ->
    G t u -> G (subst σ 0 t) (subst σ' 0 u).
  Proof. intros. now apply G_subst. Qed.

  Lemma G_csubst a a' b b' :
    G a a' -> closedn 0 a -> closedn 0 a' -> G b b' -> G (csubst a 0 b) (csubst a' 0 b').
  Proof.
    intros Ha Hc Hc' Hb. rewrite !closed_subst //.
    apply G_subst0; auto; cbn; rewrite ?Hc ?Hc' //.
  Qed.

  Lemma G_substl σ σ' t u :
    Forall2 G σ σ' -> forallb (closedn 0) σ -> forallb (closedn 0) σ' ->
    G t u -> G (substl σ t) (substl σ' u).
  Proof. intros. rewrite !substl_subst //. now apply G_subst0. Qed.

  Lemma G_fix_subst mf mf' : fix_rel G mf mf' -> fix_shape mf mf' ->
    Forall2 G (fix_subst mf) (fix_subst mf').
  Proof.
    intros H Hs. unfold fix_subst. rewrite (Forall2_length H).
    induction #|mf'|; constructor; auto. apply G_s. now constructor.
  Qed.

  Lemma G_cofix_subst mf mf' : fix_rel G mf mf' -> Forall2 G (cofix_subst mf) (cofix_subst mf').
  Proof.
    intros H. unfold cofix_subst. rewrite (Forall2_length H).
    induction #|mf'|; constructor; auto. apply G_s. now constructor.
  Qed.

  Lemma G_cunfold_fix mf mf' idx narg fn :
    fix_rel G mf mf' -> fix_shape mf mf' -> closedn 0 (tFix mf idx) -> closedn 0 (tFix mf' idx) ->
    cunfold_fix mf idx = Some (narg, fn) ->
    exists fn', cunfold_fix mf' idx = Some (narg, fn') /\ G fn fn'.
  Proof.
    intros H Hs Hc Hc'. unfold cunfold_fix. destruct nth_error eqn:E; [|discriminate].
    intros [= <- <-]. destruct (Forall2_nth_error_l _ _ _ _ _ H E) as (d' & -> & ? & Hr & Hb).
    eexists; split; [now rewrite Hr|]. apply G_substl; auto.
    - now apply G_fix_subst.
    - now apply closed_fix_subst.
    - now apply closed_fix_subst.
  Qed.

  Lemma G_cunfold_cofix mf mf' idx narg fn :
    fix_rel G mf mf' -> closedn 0 (tCoFix mf idx) -> closedn 0 (tCoFix mf' idx) ->
    cunfold_cofix mf idx = Some (narg, fn) ->
    exists fn', cunfold_cofix mf' idx = Some (narg, fn') /\ G fn fn'.
  Proof.
    intros H Hc Hc'. unfold cunfold_cofix. destruct nth_error eqn:E; [|discriminate].
    intros [= <- <-]. destruct (Forall2_nth_error_l _ _ _ _ _ H E) as (d' & -> & ? & Hr & Hb).
    eexists; split; [now rewrite Hr|]. apply G_substl; auto.
    - now apply G_cofix_subst.
    - now apply closed_cofix_subst.
    - now apply closed_cofix_subst.
  Qed.

  Lemma G_cunfold_fix_lazy mf mf' idx narg b :
    fix_rel G mf mf' -> fix_shape mf mf' -> closedn 0 (tFix mf idx) -> closedn 0 (tFix mf' idx) ->
    cunfold_fix mf idx = Some (narg, tLazy b) ->
    exists b', cunfold_fix mf' idx = Some (narg, tLazy b') /\ G b b'.
  Proof.
    intros H Hs Hc Hc' e.
    destruct (G_cunfold_fix _ _ _ _ _ H Hs Hc Hc' e) as (fn' & e' & Hfn).
    move: e e'. unfold cunfold_fix. destruct (nth_error mf idx) as [d|] eqn:E; [|discriminate].
    destruct (Forall2_nth_error_l _ _ _ _ _ Hs E) as (d' & -> & Hok & Hl).
    rewrite !substl_subst; try (now apply closed_fix_subst).
    intros [= _ eb] [= en' efn]. subst fn'.
    destruct (dbody d) eqn:Ed; cbn in Hok, eb; try discriminate.
    specialize (Hl eq_refl). destruct (dbody d') eqn:Ed'; cbn in Hl; try discriminate.
    cbn in Hfn |- *. rewrite en'. eexists; split; [reflexivity|]. injection eb as <-. now apply G_lazy_inv.
  Qed.

  Lemma cofix_arity_rel R mf mf' idx : fix_rel R mf mf' -> cofix_arity mf idx = cofix_arity mf' idx.
  Proof.
    intros H. unfold cofix_arity. destruct (nth_error mf idx) eqn:E.
    - destruct (Forall2_nth_error_l _ _ _ _ _ H E) as (d' & -> & _ & Hr & _). cbn. now rewrite Hr.
    - apply nth_error_None in E. rewrite (Forall2_length H) in E. apply nth_error_None in E. now rewrite E.
  Qed.

  (** The body of a fixpoint against its static argument transformation: the
      recursive calls [F ds a ..] against [F' a ..]. *)
  Lemma G_strip_rec mfix ds F' :
    static_fix mfix 0 ds = Some F' -> closedn 0 (tFix mfix 0) -> fix_ok (tFix mfix 0) ->
    forallb fix_ok ds -> Forall (fun d => ∥ eval Σ d d ∥) ds ->
    forall t n sp sp', static_args ds n sp t -> fix_ok t ->
    Forall2 (fun s s' => G (subst [tFix mfix 0] n s) (subst [F'] n s')) sp sp' ->
    G (subst [tFix mfix 0] n (mkApps t sp)) (subst [F'] n (strip_rec #|ds| n sp' t)).
  Proof.
    intros hsf hcl hok hdok hev.
    have hcF' := closed_static_fix _ _ _ _ hsf hcl.
    have hcds : forallb (closedn 0) ds by (now move/static_fix_inv: hsf => [? [? [_ [_ [_ [_ [? _]]]]]]]).
    have hk : 0 < #|ds| by (now move/static_fix_inv: hsf => [? [? [_ [_ [? _]]]]]).
    set (F := tFix mfix 0) in *.
    induction t using term_forall_list_ind; intros n' sp sp' hs hok' hsp; cbn in hs, hok'.
    all: try (cbn [strip_rec]; rewrite !subst_mkApps; apply G_mkApps; [|now apply Forall2_map]).
    - cbn. apply G_s; constructor.
    - cbn [strip_rec]. destruct (Nat.eqb_spec n n').
      + (* a recursive call *)
        subst n. move/andP: hs => [/Nat.ltb_lt hlt /list_eqb_eq heq].
        have e : sp = ds ++ skipn #|ds| sp by rewrite -{1}(firstn_skipn #|ds| sp) heq.
        have hsk := Forall2_skipn _ _ _ _ _ #|ds| hsp.
        destruct (skipn #|ds| sp) as [|r rest] eqn:hskl.
        { have := length_skipn #|ds| sp. rewrite hskl /=. lia. }
        destruct (skipn #|ds| sp') as [|r' rest'] eqn:hskl'; [now inversion hsk|].
        inversion hsk as [|? ? ? ? hr hrest]; subst.
        rewrite !subst_mkApps map_app.
        have hmds : map (subst [F] n') ds = ds.
        { clear -hcds. induction ds; cbn in *; rtoProp; f_equal; auto.
          apply subst_closed. eapply closed_upwards; tea; lia. }
        rewrite hmds. cbn [map]. rewrite mkApps_app.
        have hFn : forall G0, closed G0 -> subst [G0] n' (tRel n') = G0.
        { intros G0 hc. cbn. rewrite Nat.leb_refl Nat.sub_diag /=. now rewrite lift_closed. }
        rewrite !hFn //.
        apply (G_mkApps (tApp (mkApps F ds) _) (tApp F' _)); [|now apply Forall2_map].
        apply G_s. eapply Gs_sat; eauto.
      + have hrel : subst [F] n' (tRel n) = subst [F'] n' (tRel n).
        { cbn. destruct (Nat.leb_spec n' n) => //. destruct (n - n') eqn:? => //. lia. }
        rewrite !subst_mkApps hrel. apply G_mkApps; [|now apply Forall2_map].
        apply G_refl. cbn. destruct (Nat.leb_spec n' n) => //. destruct (n - n') eqn:?; [lia|].
        cbn. now rewrite nth_error_nil.
    - cbn. apply G_s; constructor.
    - cbn. apply G_s; constructor. clear -X hs hok'. induction X; cbn in *; rtoProp; constructor; auto.
      exact (p n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - cbn. apply G_s; constructor. exact (IHt (S n') [] [] hs hok' (Forall2_nil _)).
    - cbn. rtoProp. apply G_s; constructor.
      + exact (IHt1 n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
      + exact (IHt2 (S n') [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - change (mkApps (tApp t1 t2) sp) with (mkApps t1 (t2 :: sp)). cbn [strip_rec]. rtoProp.
      apply IHt1; auto. constructor; auto.
      exact (IHt2 n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - cbn. apply G_s; constructor.
    - cbn. apply G_s; constructor. clear -X hs hok'. induction X; cbn in *; rtoProp; constructor; auto.
      exact (p n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - cbn. rtoProp. apply G_s; constructor.
      + exact (IHt n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
      + clear -X H0 H2. induction X; cbn in *; rtoProp; constructor; [|now apply IHX].
        split; auto. exact (p (#|x.1| + n') [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - cbn. apply G_s; constructor. exact (IHt n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - cbn. rewrite length_map. remember #|m| as len eqn:hlen. clear hlen. apply G_s; constructor.
      + clear -X hs hok'. induction X; cbn in *; rtoProp; constructor; [|now apply IHX].
        repeat split; auto. exact (p (len + n') [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
      + clear -hok'. induction m as [|[na0 b0 ra0] m IHm]; cbn in *; rtoProp; constructor; [|now apply IHm].
        cbn. destruct b0 => //=.
    - cbn. rewrite length_map. remember #|m| as len eqn:hlen. clear hlen. apply G_s; constructor.
      clear -X hs hok'. induction X; cbn in *; rtoProp; constructor; [|now apply IHX].
      repeat split; auto. exact (p (len + n') [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - destruct p as [? []]; cbn; try (apply G_s; constructor; fail).
      inversion X as [| | | ? X0]; subst. destruct X0 as [hd hv].
      cbn in hs, hok'. unfold test_array_model in *; cbn in *. rtoProp.
      apply G_s; constructor.
      + exact (hd n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
      + clear -hv H0 H2. destruct a as [ad av]; cbn in *.
        induction hv; cbn in *; rtoProp; constructor; [|now apply IHhv].
        exact (p n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - cbn. apply G_s; constructor. exact (IHt n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
    - cbn. apply G_s; constructor. exact (IHt n' [] [] ltac:(assumption) ltac:(assumption) (Forall2_nil _)).
  Qed.

End Rel.

Lemma eval_construct_block_inv Σ ind c args w :
  eval Σ (tConstruct ind c args) w ->
  exists args', w = tConstruct ind c args' /\ ∥ All2_Set (eval Σ) args args' ∥.
Proof.
  intros ev. depelim ev.
  - eexists; split; [reflexivity|]. now sq.
  - destruct args; cbn in i; discriminate.
Qed.

(** With constructors as blocks, a well-formed [syn_value] evaluates to itself. *)
Lemma eval_syn_value {efl : EWellformed.EEnvFlags} Σs Σa d :
  EWellformed.cstr_as_blocks -> extends Σs Σa ->
  syn_value d -> EWellformed.wellformed Σs 0 d -> ∥ eval Σa d d ∥.
Proof.
  intros hbl hext.
  induction d using term_forall_list_ind; cbn [syn_value EWellformed.wellformed] => //;
    intros hv hw.
  1-2: sq; now apply eval_atom.
  move/andP: hw => [/andP [_ hl]]. rewrite hbl.
  destruct (lookup_constructor Σs i n) as [[[mdecl idecl] cdecl]|] eqn:hlc => //.
  rewrite (lookup_constructor_pars_args_cstr_arity _ _ _ _ _ _ hlc).
  move/andP => [harity hargs].
  have hlc' : lookup_constructor Σa i n = Some (mdecl, idecl, cdecl).
  { move: hlc. rewrite /lookup_constructor /lookup_inductive /lookup_minductive.
    destruct (lookup_env Σs (inductive_mind i)) eqn:hle => //. now rewrite (hext _ _ hle). }
  have [ha] : ∥ All2_Set (eval Σa) args args ∥.
  { clear -X hv hargs. induction X; cbn in *; [sq; constructor|].
    move/andP: hv => [hv1 hv2]. move/andP: hargs => [ha1 ha2].
    destruct (p hv1 ha1) as [e1]. destruct (IHX hv2 ha2) as [e2]. sq. now constructor. }
  sq. eapply eval_construct_block; tea.
  all: first [reflexivity | rewrite /cstr_arity; move: harity; case: eqb_spec => //].
Qed.

Lemma eval_mkApps_head Σ f f' l v :
  eval Σ f f' -> eval Σ (mkApps f' l) v -> eval Σ (mkApps f l) v.
Proof.
  revert v; induction l using rev_ind; cbn; intros v evf ev.
  { have hv := eval_to_value _ _ evf. have e := eval_deterministic ev (value_final _ hv). now subst. }
  rewrite mkApps_app in ev |- *. cbn in ev |- *. rewrite mkApps_app /=.
  depelim ev; try (cbn in i; discriminate); have IH := IHl _ evf ev1;
    first [ solve [eapply eval_box; tea] | solve [eapply eval_beta; tea] | solve [eapply eval_fix; tea]
          | solve [eapply eval_fix_value; tea] | solve [eapply eval_fix'; tea]
          | solve [eapply eval_cofix_value; tea] | solve [eapply eval_construct; tea] ].
Qed.

Lemma subst_lams s k nas t : subst s k (lams nas t) = lams nas (subst s (#|nas| + k) t).
Proof. induction nas in k |- *; cbn => //. rewrite IHnas. now rewrite Nat.add_succ_r. Qed.

Lemma eval_mkApps_lams Σ nas body ds v :
  #|nas| = #|ds| -> Forall (fun d => ∥ eval Σ d d ∥) ds -> forallb (closedn 0) ds ->
  ∥ eval Σ (subst0 (List.rev ds) body) v ∥ -> ∥ eval Σ (mkApps (lams nas body) ds) v ∥.
Proof.
  induction ds as [|d ds IH] in nas, body |- *; intros hl hv hc [ev].
  - destruct nas => //. cbn in *. rewrite subst_empty in ev. now sq.
  - destruct nas as [|na nas] => //. cbn in hl, hc. injection hl as hl. move/andP: hc => [hcd hcds].
    inversion hv as [|? ? [evd] hvs]; subst.
    have e : subst0 (List.rev (d :: ds)) body = subst0 (List.rev ds) (subst [d] #|nas| body).
    { cbn. rewrite subst_app_simpl /= List.length_rev hl //. }
    rewrite e in ev.
    destruct ds as [|d2 ds].
    + destruct nas => //. cbn in *. rewrite subst_empty in ev. sq.
      eapply eval_beta; [eapply eval_atom; reflexivity|exact evd|]. now rewrite closed_subst.
    + destruct nas as [|na2 nas] => //.
      have [ev'] := IH (na2 :: nas) (subst [d] #|na2 :: nas| body) ltac:(cbn in *; lia) hvs hcds (sq ev).
      sq. change (mkApps (lams (na :: na2 :: nas) body) (d :: d2 :: ds)) with
        (mkApps (tApp (lams (na :: na2 :: nas) body) d) (d2 :: ds)).
      eapply eval_mkApps_head; [|exact ev'].
      eapply eval_beta; [eapply eval_atom; reflexivity|exact evd|].
      change (eval Σ (csubst d 0 (lams (na2 :: nas) body)) (lams (na2 :: nas) (subst [d] #|na2 :: nas| body))).
      rewrite closed_subst // subst_lams Nat.add_0_r. now eapply eval_atom.
Qed.

Lemma subst_static_body (F : term) ds inner : closedn 0 F -> forallb (closedn 0) ds ->
  subst0 (List.rev ds) (subst [F] #|ds| inner) = subst [F] 0 (subst0 (List.rev ds) inner).
Proof.
  intros hF hds.
  rewrite -(List.length_rev ds) -[subst0 (List.rev ds) (subst _ _ _)](subst_app_simpl _ _ 0) /=.
  rewrite subst_app_decomp. f_equal. f_equal.
  rewrite -{2}(map_id (List.rev ds)). apply map_ext_in. intros x hin.
  apply lift_closed. apply In_rev in hin. now move/forallb_forall: hds => /(_ x hin).
Qed.

(** A fixpoint applied to the values [ds] that its static argument transformation
    removes evaluates to its body, where they are substituted. *)
Lemma eval_static_fix_head Σ d nas inner ds :
  #|nas| = #|ds| -> 0 < #|ds| -> isLambda inner -> forallb (closedn 0) ds ->
  Forall (fun d => ∥ eval Σ d d ∥) ds -> closedn 0 (tFix [d] 0) -> dbody d = lams nas inner ->
  ∥ eval Σ (mkApps (tFix [d] 0) ds) (subst [tFix [d] 0] 0 (subst0 (List.rev ds) inner)) ∥.
Proof.
  intros hl hk hlam hcds hev hcF hb.
  set (Fx := tFix [d] 0).
  destruct ds as [|d1 ds']; [cbn in hk; lia|]. destruct nas as [|na nas']; [discriminate|].
  inversion hev as [|? ? [evd1] hvs]; subst.
  set (V := subst [Fx] 0 (subst0 (List.rev (d1 :: ds')) inner)).
  have hV : isLambda V by (destruct inner => //).
  have [evall] : ∥ eval Σ (mkApps (lams (na :: nas') (subst [Fx] #|d1 :: ds'| inner)) (d1 :: ds')) V ∥.
  { apply eval_mkApps_lams => //. rewrite subst_static_body //. sq.
    apply eval_atom. destruct V => //. }
  cbn [mkApps] in evall |- *.
  destruct (eval_mkApps_inv _ _ _ evall) as [f' [evh evr]].
  sq. eapply eval_mkApps_head; [|exact evr].
  eapply eval_fix'; [reflexivity|eapply eval_atom; reflexivity| |exact evd1|].
  { unfold cunfold_fix. cbn. reflexivity. }
  rewrite closed_subst //. rewrite hb subst_lams Nat.add_0_r hl. exact evh.
Qed.

Section Sim.
  Variables Σ Σ' : global_declarations.
  Hypothesis clΣ : closed_env Σ.
  Hypothesis clΣ' : closed_env Σ'.
  Hypothesis Hind : forall kn, lookup_minductive Σ kn = lookup_minductive Σ' kn.
  Hypothesis Hcst : forall c decl b,
    declared_constant Σ c decl -> cst_body decl = Some b ->
    exists decl' b', declared_constant Σ' c decl' /\ cst_body decl' = Some b' /\ G Σ Σ' b b'.

  Notation G := (G Σ Σ').
  Notation Gs := (Gs Σ Σ').
  Notation Gv := (Gv Σ Σ').

  Definition simQ (v u : term) := exists v', ∥ eval Σ' u v' ∥ /\ Gv v v'.
  Definition sim_s (t v : term) := closedn 0 t -> forall u, Gs t u -> simQ v u.
  Definition sim_g (t v : term) := closedn 0 t -> forall u, G t u -> simQ v u.

  Lemma sim_lift t v : eval Σ t v -> sim_s t v -> sim_g t v.
  Proof.
    intros ev Hs Hc u H. revert ev Hs Hc.
    induction H as [t u H | fn decl' b' t Hd Hb Hcl H IH | va a' va' Hcl Hcl' [ev1] [ev2] Hv];
      intros ev Hs Hc.
    - now apply Hs.
    - destruct (IH ev Hs Hc) as (v' & [ev'] & Hv). exists v'. split; auto.
      sq. eapply eval_delta; tea.
    - have e := eval_deterministic ev ev1. subst v.
      exists va'. split; auto. now sq.
  Qed.

  Lemma is_coind_sim kn : is_coind Σ kn -> is_coind Σ' kn.
  Proof. unfold is_coind, lookup_inductive_kind. now rewrite Hind. Qed.

  Lemma Gv_head_shape v w : Gv v w ->
    [/\ isLambda v = isLambda w, isFix v = isFix w, isBox v = isBox w,
        isConstructApp v = isConstructApp w, isPrimApp v = isPrimApp w & isLazyApp v = isLazyApp w].
  Proof.
    unfold isConstructApp, isPrimApp, isLazyApp.
    induction 1; try (split; reflexivity).
    rewrite !head_tApp. destruct IHGv1. split; auto.
  Qed.

  Lemma Gv_mkApps_cofix mfix idx args w :
    Gv (mkApps (tCoFix mfix idx) args) w ->
    exists mfix' args', w = mkApps (tCoFix mfix' idx) args' /\ fix_rel G mfix mfix' /\ Forall2 Gv args args'.
  Proof.
    revert w; induction args as [|a args IH] using rev_ind; intros w H.
    - cbn in H. inversion H; subst. exists mf', []. cbn. auto.
    - rewrite mkApps_app in H. cbn in H. inversion H; subst.
      match goal with H : Gv (mkApps _ _) _ |- _ => destruct (IH _ H) as (mf' & args' & -> & ? & ?) end.
      eexists mf', (args' ++ [_]). rewrite mkApps_app. split; [reflexivity|split; auto].
      apply Forall2_app; auto.
  Qed.

  Lemma sim_args args args' (a : All2_Set (eval Σ) args args') :
    All2_over a (fun x y _ => sim_s x y) -> forallb (closedn 0) args ->
    forall args0, Forall2 G args args0 ->
    exists args1, ∥ All2_Set (eval Σ') args0 args1 ∥ /\ Forall2 Gv args' args1.
  Proof.
    induction a; cbn; intros iha Hc args0 H.
    - inversion H; subst. exists []. split; [sq; constructor | constructor].
    - destruct iha as [hx hl]. move/andP: Hc => [Hc1 Hc2]. inversion H; subst.
      match goal with ev : eval Σ ?x ?y, HG : G ?x _ |- _ =>
        destruct (sim_lift _ _ ev hx Hc1 _ HG) as (y' & [evy] & Hy) end.
      match goal with HG : Forall2 G _ _ |- _ =>
        destruct (IHa hl Hc2 _ HG) as (lr & [evl] & Hl) end.
      exists (y' :: lr). split; [sq; now constructor | now constructor].
  Qed.

  Lemma Gcl t u : closedn 0 t -> G t u -> closedn 0 u.
  Proof. apply G_closed. Qed.
  Lemma evcl t v : closedn 0 t -> eval Σ t v -> closedn 0 v.
  Proof. now apply eval_closed. Qed.
  Lemma evcl' t v : closedn 0 t -> eval Σ' t v -> closedn 0 v.
  Proof. now apply eval_closed. Qed.

  Lemma atom_eval_eq t w : atom Σ' t -> eval Σ' t w -> w = t.
  Proof. intros Ha ev. exact (eval_deterministic ev (eval_atom _ _ Ha)). Qed.

  Lemma All2_Set_diag (P : term -> term -> Set) l : All2_Set P l l -> Forall (fun x => ∥ P x x ∥) l.
  Proof.
    induction l; intros H; depelim H; constructor; auto. now sq.
  Qed.

  Lemma All2_Set_Forall2 (P : term -> term -> Set) l l' : All2_Set P l l' -> Forall2 (fun x y => ∥ P x y ∥) l l'.
  Proof. induction 1; constructor; auto. now sq. Qed.

  Lemma G_val_list args cargs args1 :
    Forall2 Gv args args1 -> Forall2 (fun x y => ∥ eval Σ' x y ∥) cargs args1 ->
    Forall (fun x => ∥ eval Σ x x ∥) args ->
    forallb (closedn 0) args -> forallb (closedn 0) cargs ->
    Forall2 G args cargs.
  Proof.
    intros H; revert cargs. induction H; intros cargs H2 Hv Hc Hc'; inversion H2; subst; constructor.
    - cbn in Hc, Hc'. rtoProp. inversion Hv; subst. eapply G_val; tea.
    - cbn in Hc, Hc'. rtoProp. inversion Hv; subst. eapply IHForall2; tea.
  Qed.

  Lemma value_args_diag ind c args v :
    eval Σ v (tConstruct ind c args) -> Forall (fun x => ∥ eval Σ x x ∥) args.
  Proof.
    intros ev. apply eval_to_value in ev. apply value_final in ev.
    apply eval_construct_block_inv in ev as (args' & [= <-] & [H]).
    now apply All2_Set_diag.
  Qed.

  Lemma mkApps_cofix_not_construct mfix idx args i c l :
    tConstruct i c l = mkApps (tCoFix mfix idx) args -> False.
  Proof.
    destruct args using rev_case; [discriminate|]. rewrite mkApps_app. discriminate.
  Qed.

  Ltac lft := repeat match goal with
    | ev : eval Σ ?t ?v, IH : sim_s ?t ?v, Hc : is_true (closedn 0 ?t), HG : ESpecRel.G Σ Σ' ?t ?u |- _ =>
      let w := fresh "w" in let evw := fresh "evw" in let Hw := fresh "Hw" in
      destruct (sim_lift _ _ ev IH Hc _ HG) as (w & [evw] & Hw); clear IH end.

  Lemma fix_ok_subst s k t : forallb (closedn 0) s -> forallb fix_ok s -> fix_ok t -> fix_ok (subst s k t).
  Proof.
    intros hc hs. induction t using term_forall_list_ind in k |- *; cbn; intros h; rtoProp; auto.
    all: try solve [solve_all].
    - destruct (Nat.leb_spec k n) => //. destruct nth_error eqn:e => //.
      rewrite lift_closed. { eapply nth_error_forallb in hc; tea. }
      eapply nth_error_forallb in hs; tea.
    - split; auto. solve_all.
    - solve_all. unfold map_def; cbn. rtoProp; split; auto. destruct (dbody x) => //.
    - destruct p as [? []]; cbn in *; auto. inversion X as [| | | ? X0]; subst. destruct X0 as [hd hv].
      unfold test_array_model in *; cbn in *. rtoProp. split; auto. solve_all.
  Qed.

  Lemma fix_ok_lams nas t : fix_ok (lams nas t) = fix_ok t.
  Proof. induction nas; cbn; auto. Qed.

  (** The fixpoint of [Gs_sat] applied to its dictionaries evaluates to the
      unfolded body of the fixpoint, a λ-abstraction. *)
  Lemma static_fix_head_eval mfix ds F' w :
    static_fix mfix 0 ds = Some F' -> closedn 0 (tFix mfix 0) -> Forall (fun d => ∥ eval Σ d d ∥) ds ->
    eval Σ (mkApps (tFix mfix 0) ds) w ->
    exists d na body, mfix = [d] /\ w = tLambda na (subst [tFix mfix 0] 1 body) /\
      F' = tFix [{| dname := dname d; dbody := tLambda na (strip_rec #|ds| 1 [] body);
                    rarg := rarg d - #|ds| |}] 0 /\
      static_args ds 1 [] body /\ (fix_ok (tFix mfix 0) -> forallb fix_ok ds -> fix_ok body).
  Proof.
    intros hsf hcl hev ev.
    move/static_fix_inv: hsf => [d [inner [em [_ [hk [hr [hcds [hv [hl [hlam [hs ->]]]]]]]]]]]. subst mfix.
    apply lam_body_lams in hl as (nas & hnas & hb).
    have [ev'] := eval_static_fix_head Σ d nas inner ds hnas hk hlam hcds hev hcl hb.
    have e := eval_deterministic ev ev'. subst w.
    destruct inner as [| | | |na0 b0| | | | | | | | | | |] => //.
    cbn in hs |- *. exists d, na0, (subst (List.rev ds) 1 b0). repeat split => //.
    intros hok hdok. cbn in hok. rewrite andb_true_r in hok. move/andP: hok => [_ hok].
    rewrite hb fix_ok_lams /= in hok.
    apply fix_ok_subst => //; rewrite forallb_rev //.
  Qed.

  (** The β-reduction of [Gs_sat]: the body of the source fixpoint against the
      unfolding of its static argument transformation. *)
  Lemma sim_sat_beta mfix ds F' na b av a0 w res :
    static_fix mfix 0 ds = Some F' -> closedn 0 (tFix mfix 0) -> fix_ok (tFix mfix 0) -> forallb fix_ok ds ->
    Forall (fun d => ∥ eval Σ d d ∥) ds ->
    eval Σ (mkApps (tFix mfix 0) ds) (tLambda na b) ->
    closedn 0 av -> closedn 0 w -> Gv av w -> eval Σ' a0 w ->
    eval Σ (csubst av 0 b) res -> sim_s (csubst av 0 b) res ->
    simQ res (tApp F' a0).
  Proof.
    intros hsf hcl hok hdok hev evh hcav hcw hGv evw ev3 IH.
    have hcF' := closed_static_fix _ _ _ _ hsf hcl.
    have hcds : forallb (closedn 0) ds by (now move/static_fix_inv: hsf => [? [? [_ [_ [_ [_ [? _]]]]]]]).
    have hcm : closedn 0 (mkApps (tFix mfix 0) ds) by rewrite closedn_mkApps hcl hcds.
    have hclam := evcl _ _ hcm evh.
    pose proof hsf as hsf'.
    destruct (static_fix_head_eval _ _ _ _ hsf hcl hev evh) as (d & na0 & body & -> & e & -> & hsa & hfo).
    injection e as -> ->.
    have HGb := G_strip_rec Σ Σ' [d] ds _ hsf' hcl hok hdok hev body 1 [] [] hsa (hfo hok hdok) (Forall2_nil _).
    cbn [mkApps] in HGb.
    have HG3 := G_csubst Σ Σ' _ _ _ _ (Gv_G _ _ _ _ hGv) hcav hcw HGb.
    have hc3 : closedn 0 (csubst av 0 (subst [tFix [d] 0] 1 body)) by (apply closed_csubst => //).
    destruct (sim_lift _ _ ev3 IH hc3 _ HG3) as (v' & [ev'] & hv').
    exists v'. split; auto. sq.
    eapply eval_fix'; [reflexivity|eapply eval_atom; reflexivity| |exact evw|].
    { unfold cunfold_fix. cbn. reflexivity. }
    cbn. rewrite closed_subst //.
    eapply eval_beta; [eapply eval_atom; reflexivity|eapply value_final, eval_to_value; exact evw|].
    exact ev'.
  Qed.

  Lemma G_simulation_s t v (ev : eval Σ t v) : sim_s t v.
  Proof.
    induction ev using eval_rect; intros Hc u Hs.
    all: try (match goal with
              | H : context [with_guarded_fix] |- _ => cbv in H; discriminate H
              | H : context [with_constructor_as_block] |- _ => cbv in H; discriminate H
              | H : context [with_prop_case] |- _ => cbv in H; discriminate H end).
    all: cbn in Hc; rtoProp; inversion Hs; subst; lft.
    (* the static argument transformation: the head [mkApps F ds] evaluates to a
       λ-abstraction, so only the β-reduction rule applies *)
    all: try (match goal with
      | hsf : static_fix _ 0 _ = Some _, ev1 : eval Σ (mkApps (tFix _ 0) _) _,
        HGa : ESpecRel.G Σ Σ' ?a ?a0, evw : eval Σ' ?a0 ?w, ev2 : eval Σ ?a ?av,
        Hca : is_true (closedn 0 ?a) |- _ =>
        have hcav := evcl _ _ Hca ev2; have hcw := evcl' _ _ (Gcl _ _ Hca HGa) evw;
        first [ solve [eapply (sim_sat_beta _ _ _ _ _ av _ w); tea]
              | destruct (static_fix_head_eval _ _ _ _ hsf ltac:(assumption) ltac:(assumption) ev1)
                  as (? & ? & ? & _ & e & _);
                solve [ discriminate e
                      | match type of e with mkApps _ ?l = _ =>
                          destruct l using rev_case; [discriminate e|rewrite mkApps_app in e; discriminate e] end ] ]
      end).
    (* atoms *)
    all: try (match goal with i : is_true (atom _ (tConstruct _ _ ?args)) |- _ => destruct args; cbn in i; discriminate i end).
    all: try (match goal with i : is_true (atom _ _) |- _ => cbn in i; discriminate i end).
    all: try (match goal with i : is_true (atom _ _) |- _ =>
              eexists; split; [sq; eapply eval_atom; exact i | constructor; eassumption] end).
    (* box *)
    - inversion Hw0; subst. exists tBox. split; [|constructor]. sq. eapply eval_box; tea.
    - apply atom_eval_eq in evw0; [|reflexivity]. subst. inversion Hw0.
    - apply atom_eval_eq in evw0; [|reflexivity]. subst. inversion Hw0.
    (* beta *)
    - match goal with HGf : G f0 ?f', HGa : G a ?a0 |- _ =>
        have Hcf' := Gcl _ _ H HGf; have Hca0 := Gcl _ _ H0 HGa end.
      have Hcl := evcl _ _ H ev1. have Hca' := evcl _ _ H0 ev2.
      have Hcw := evcl' _ _ Hca0 evw. have Hcw0 := evcl' _ _ Hcf' evw0.
      inversion Hw0; subst.
      match goal with HGb : G b ?b' |- _ =>
        have HG3 : G (csubst a' 0 b) (csubst w 0 b') by (apply G_csubst; auto using Gv_G) end.
      have Hc3 : closedn 0 (csubst a' 0 b) by now apply closed_csubst.
      lft. eexists. split; [|eassumption]. sq. eapply eval_beta; tea.
    - match goal with HGf : G f0 ?f', HGa : G a ?a0 |- _ =>
        have Hcf' := Gcl _ _ H HGf; have Hca0 := Gcl _ _ H0 HGa end.
      have Hcl := evcl _ _ H ev1. have Hca' := evcl _ _ H0 ev2.
      apply atom_eval_eq in evw0; [|reflexivity]. subst. inversion Hw0; subst.
      match goal with HGb : G b ?b' |- _ =>
        have HG3 : G (csubst a' 0 b) (subst0 [a'0] b') end.
      { rewrite closed_subst //. apply G_subst0; cbn; rewrite ?Hca' ?Hca0 //.
        constructor; [|constructor]. eapply (G_val _ _ a' a'0 w); auto; [sq; apply value_final; eapply eval_to_value; tea | now sq]. }
      have Hc3 : closedn 0 (csubst a' 0 b) by now apply closed_csubst.
      lft. eexists. split; [|eassumption]. now sq.
    - apply atom_eval_eq in evw0; [|reflexivity]. subst. inversion Hw0.
    (* zeta *)
    - match goal with HG0 : G b0 ?v' |- _ => have Hcv' := Gcl _ _ H HG0 end.
      have Hcb0' := evcl _ _ H ev1. have Hcw := evcl' _ _ Hcv' evw.
      match goal with HG1 : G b1 ?b' |- _ =>
        have HG3 : G (csubst b0' 0 b1) (csubst w 0 b') by (apply G_csubst; auto using Gv_G) end.
      have Hc3 : closedn 0 (csubst b0' 0 b1) by now apply closed_csubst.
      lft. eexists; split; [|eassumption]. sq. eapply eval_zeta; tea.
    (* iota *)
    - inversion Hw; subst.
      match goal with HG0 : G discr ?d' |- _ => have Hcd' := Gcl _ _ H HG0 end.
      have Hca := evcl _ _ H ev1. have Hca' := evcl' _ _ Hcd' evw. cbn in Hca, Hca'.
      match goal with Hb : brs_rel G brs _ |- _ =>
        destruct (Forall2_nth_error_l _ _ _ _ _ Hb e2) as (br' & e2' & Hb1 & Hb2) end.
      have HG3 : G (iota_red pars args br) (iota_red pars args' br').
      { unfold iota_red. apply G_substl; auto.
        - apply Forall2_List_rev, Forall2_skipn. now apply Forall2_Gv_G.
        - now rewrite forallb_rev forallb_skipn.
        - now rewrite forallb_rev forallb_skipn. }
      have Hc3 : closedn 0 (iota_red pars args br).
      { unfold iota_red. apply closed_substl; [now rewrite forallb_rev forallb_skipn|].
        rewrite List.length_rev e4. eapply (forallb_nth_error _ _ c) in H0. rewrite e2 in H0. exact H0. }
      lft. eexists; split; [|eassumption]. sq.
      match goal with Ha : Forall2 Gv args args' |- _ => have Hlen := Forall2_length Ha end.
      eapply eval_iota_block; tea.
      + rewrite -(same_constructor_isprop_pars_decl _ _ Hind). eassumption.
      + now rewrite -Hlen.
      + rewrite -Hb1 -e4 !length_skipn Hlen //.
    - apply eval_construct_block_inv in evw as (args1 & -> & [Hargs1]).
      inversion Hw; subst.
      match goal with HG0 : G discr ?d' |- _ => have Hcd' := Gcl _ _ H HG0 end.
      have Hca := evcl _ _ H ev1. cbn in Hca, Hcd'.
      match goal with Hb : brs_rel G brs _ |- _ =>
        destruct (Forall2_nth_error_l _ _ _ _ _ Hb e2) as (br'' & e2' & Hb1 & Hb2) end.
      match goal with Hn : nth_error brs' _ = Some br' |- _ => rewrite Hn in e2'; injection e2' as <- end.
      have HG3 : G (iota_red pars args br) (subst0 (List.rev (skipn pars cargs')) br'.2).
      { unfold iota_red. rewrite substl_subst; [now rewrite forallb_rev forallb_skipn|].
        apply G_subst0; auto.
        - apply Forall2_List_rev, Forall2_skipn. eapply G_val_list; tea.
          + now apply All2_Set_Forall2.
          + eapply value_args_diag; tea.
        - now rewrite forallb_rev forallb_skipn.
        - now rewrite forallb_rev forallb_skipn. }
      have Hc3 : closedn 0 (iota_red pars args br).
      { unfold iota_red. apply closed_substl; [now rewrite forallb_rev forallb_skipn|].
        rewrite List.length_rev e4. eapply forallb_nth_error in H0. erewrite e2 in H0. exact H0. }
      lft. eexists; split; [|eassumption]. now sq.
    (* fix *)
    - inversion Hw0; subst.
      match goal with HG0 : G f7 ?f' |- _ => have Hcf' := Gcl _ _ H HG0 end.
      match goal with HG0 : G a ?a' |- _ => have Hca0 := Gcl _ _ H0 HG0 end.
      have Hcfx := evcl _ _ H ev1. have Hcfx' := evcl' _ _ Hcf' evw0.
      have Hcav := evcl _ _ H0 ev2.
      match goal with Hf : fix_rel G mfix ?m, Hsh : fix_shape mfix ?m |- _ =>
        destruct (G_cunfold_fix _ _ _ _ _ _ _ Hf Hsh Hcfx Hcfx' e0) as (fn' & e0' & Hfn) end.
      have HG3 : G (tApp fn av) (tApp fn' w) by (apply G_s; constructor; auto using Gv_G).
      have Hc3 : closedn 0 (tApp fn av) by (cbn; rewrite Hcav (closed_cunfold_fix _ _ _ _ Hcfx e0) //).
      lft. eexists; split; [|eassumption]. sq. eapply eval_fix'; tea.
    - apply atom_eval_eq in evw0; [|reflexivity]. subst. inversion Hw0.
    - apply atom_eval_eq in evw0; [|reflexivity]. subst. inversion Hw0; subst.
      match goal with HG0 : G a ?a' |- _ => have Hca0 := Gcl _ _ H0 HG0 end.
      have Hcfx := evcl _ _ H ev1. have Hcav := evcl _ _ H0 ev2.
      match goal with Hf : fix_rel G mfix ?m, Hsh : fix_shape mfix ?m, Hcfx' : is_true (closed (tFix mfix' _)) |- _ =>
        destruct (G_cunfold_fix _ _ _ _ _ _ _ Hf Hsh Hcfx Hcfx' e0) as (fn'' & e0' & Hfn) end.
      match goal with Hn : cunfold_fix mfix' _ = Some (n, fn') |- _ => rewrite Hn in e0'; injection e0' as -> <- end.
      have HG3 : G (tApp fn av) (tApp fn' a').
      { apply G_s; constructor; auto. eapply (G_val _ _ av a' w); auto; [sq; apply value_final; eapply eval_to_value; tea | now sq]. }
      have Hc3 : closedn 0 (tApp fn av) by (cbn; rewrite Hcav (closed_cunfold_fix _ _ _ _ Hcfx e0) //).
      lft. eexists; split; [|eassumption]. now sq.
    (* cofix case *)
    - rename H into HCD.
      destruct (Gv_mkApps_cofix _ _ _ _ Hw) as (mfix' & args' & -> & Hmf & Hargs).
      match goal with HG0 : G discr ?d' |- _ => have Hcd' := Gcl _ _ HCD HG0 end.
      have Hcv := evcl _ _ HCD ev1. have Hcv' := evcl' _ _ Hcd' evw.
      rewrite closedn_mkApps in Hcv. rewrite closedn_mkApps in Hcv'.
      move/andP: Hcv => [Hcf Hcargs]. move/andP: Hcv' => [Hcf' Hcargs'].
      destruct (G_cunfold_cofix _ _ _ _ _ _ _ Hmf Hcf Hcf' e0) as (fn' & e0' & Hfn).
      have Hcfn := closed_cunfold_cofix _ _ _ _ Hcf e0.
      have HG2 : G (mkApps fn args) (mkApps fn' args') by (apply G_mkApps; auto using Forall2_Gv_G).
      have Hc2 : closedn 0 (mkApps fn args) by rewrite closedn_mkApps Hcfn Hcargs.
      have Hcbv := evcl _ _ Hc2 ev2.
      lft.
      match goal with Hb : Gv bv ?bv' |- _ =>
        have HG3 : G (tCase ip bv brs) (tCase ip bv' brs') by (apply G_s; constructor; auto using Gv_G) end.
      have Hc3 : closedn 0 (tCase ip bv brs) by (cbn; rewrite Hcbv H0 //).
      lft. eexists; split; [|eassumption]. sq. eapply eval_cofix_case; tea. now apply is_coind_sim.
    - apply eval_construct_block_inv in evw as (args1 & -> & _).
      destruct (Gv_mkApps_cofix _ _ _ _ Hw) as (mfix' & args' & E & _).
      now apply mkApps_cofix_not_construct in E.
    (* cofix proj *)
    - rename Hc into HCD.
      destruct (Gv_mkApps_cofix _ _ _ _ Hw) as (mfix' & args' & -> & Hmf & Hargs).
      match goal with HG0 : G discr ?d' |- _ => have Hcd' := Gcl _ _ HCD HG0 end.
      have Hcv := evcl _ _ HCD ev1. have Hcv' := evcl' _ _ Hcd' evw.
      rewrite closedn_mkApps in Hcv. rewrite closedn_mkApps in Hcv'.
      move/andP: Hcv => [Hcf Hcargs]. move/andP: Hcv' => [Hcf' Hcargs'].
      destruct (G_cunfold_cofix _ _ _ _ _ _ _ Hmf Hcf Hcf' e0) as (fn' & e0' & Hfn).
      have Hcfn := closed_cunfold_cofix _ _ _ _ Hcf e0.
      have HG2 : G (mkApps fn args) (mkApps fn' args') by (apply G_mkApps; auto using Forall2_Gv_G).
      have Hc2 : closedn 0 (mkApps fn args) by rewrite closedn_mkApps Hcfn Hcargs.
      have Hcbv := evcl _ _ Hc2 ev2.
      lft.
      match goal with Hb : Gv bv ?bv' |- _ =>
        have HG3 : G (tProj p bv) (tProj p bv') by (apply G_s; constructor; auto using Gv_G) end.
      have Hc3 : closedn 0 (tProj p bv) by (cbn; exact Hcbv).
      lft. eexists; split; [|eassumption]. sq. eapply eval_cofix_proj; tea. now apply is_coind_sim.
    (* cofix value *)
    - match goal with Hw : Gv (mkApps (tCoFix _ _) _) _ |- _ =>
        destruct (Gv_mkApps_cofix _ _ _ _ Hw) as (mfix' & args' & -> & Hmf & Hargs) end.
      eexists. split.
      + sq. eapply eval_cofix_value; tea.
        * rewrite -(cofix_arity_rel _ _ _ _ Hmf). eassumption.
        * rewrite -(Forall2_length Hargs). assumption.
      + eapply Gv_app; eassumption.
    - match goal with ev : eval Σ' (tLambda _ _) _ |- _ => apply atom_eval_eq in ev; [|reflexivity]; subst end.
      match goal with Hw : Gv (mkApps (tCoFix _ _) _) _ |- _ =>
        destruct (Gv_mkApps_cofix _ _ _ _ Hw) as (? & ? & E & _) end.
      match goal with E : _ = mkApps (tCoFix _ _) ?l |- _ =>
        destruct l using rev_case; [discriminate E|rewrite mkApps_app in E; discriminate E] end.
    - match goal with ev : eval Σ' (tFix _ _) _ |- _ => apply atom_eval_eq in ev; [|reflexivity]; subst end.
      match goal with Hw : Gv (mkApps (tCoFix _ _) _) _ |- _ =>
        destruct (Gv_mkApps_cofix _ _ _ _ Hw) as (? & ? & E & _) end.
      match goal with E : _ = mkApps (tCoFix _ _) ?l |- _ =>
        destruct l using rev_case; [discriminate E|rewrite mkApps_app in E; discriminate E] end.
    (* delta *)
    - destruct (Hcst _ _ _ isdecl e) as (decl' & b' & Hd' & Hb' & HG).
      have Hcb := lookup_env_closed clΣ isdecl. cbn in Hcb. rewrite e in Hcb. cbn in Hcb.
      lft. eexists; split; [|eassumption]. sq. eapply eval_delta; tea.
    - unfold declared_constant in *.
      match goal with Hd : lookup_env Σ c = Some (ConstantDecl decl0) |- _ =>
        rewrite isdecl in Hd; injection Hd as <- end.
      match goal with Hb : cst_body decl = Some b |- _ => rewrite e in Hb; injection Hb as <- end.
      have Hcb := lookup_env_closed clΣ isdecl. cbn in Hcb. rewrite e in Hcb. cbn in Hcb.
      lft. eexists; split; [|eassumption]. now sq.
    (* proj block *)
    - inversion Hw; subst.
      match goal with Ha : Forall2 Gv args ?args' |- _ =>
        have Hlen := Forall2_length Ha;
        destruct (Forall2_nth_error_l _ _ _ _ _ Ha e3) as (a' & e3' & Ha') end.
      have Hca := evcl _ _ Hc ev1. cbn in Hca.
      eapply forallb_nth_error in Hca. erewrite e3 in Hca. cbn in Hca.
      apply Gv_G in Ha'.
      lft. eexists; split; [|eassumption]. sq. eapply eval_proj_block; tea.
      + rewrite -(same_constructor_isprop_pars_decl _ _ Hind). eassumption.
      + now rewrite -Hlen.
    (* construct block *)
    - match goal with Ha : Forall2 G args _ |- _ =>
        have Hlen := Forall2_length Ha;
        destruct (sim_args _ _ a iha Hc _ Ha) as (args1 & [evs] & Hargs1) end.
      eexists. split; [|constructor; eassumption].
      sq. eapply eval_construct_block; tea.
      + rewrite -(same_lookup_constructor _ _ Hind). eassumption.
      + now rewrite -Hlen.
    (* prim *)
    - depelim X. eexists. split; [sq; eapply eval_prim; constructor|constructor].
    - depelim X. eexists. split; [sq; eapply eval_prim; constructor|constructor].
    - depelim X. eexists. split; [sq; eapply eval_prim; constructor|constructor].
    - depelim X. cbn in Hc. move/andP: Hc => [Hcd Hcv].
      match goal with ev : All2_Set _ ?v _, a : All2_over ?ev _, H : Forall2 _ ?v _ |- _ =>
        destruct (sim_args _ _ ev a Hcv _ H) as (v1 & [evs] & Hv1) end.
      lft.
      eexists (tPrim (prim_array {| array_default := _; array_value := v1 |})).
      split; [sq; eapply eval_prim; now constructor|now constructor].
    (* force *)
    - inversion Hw; subst.
      have Hct' := evcl _ _ Hc ev1. cbn in Hct'.
      lft. eexists; split; [|eassumption]. sq. eapply eval_force; tea.
    (* force fix *)
    - match goal with Hw : Gv (tFix _ _) _ |- _ => inversion Hw; subst end.
      match goal with ev : eval Σ ?t (tFix _ _), HG0 : G ?t ?u', ev' : eval Σ' ?u' (tFix _ _) |- _ =>
        have Hct' := evcl _ _ Hc ev; have Hcu := evcl' _ _ (Gcl _ _ Hc HG0) ev' end.
      match goal with Hf : fix_rel G mfix ?m, Hsh : fix_shape mfix ?m,
          e : cunfold_fix mfix idx = Some (_, tLazy b) |- _ =>
        destruct (G_cunfold_fix_lazy _ _ _ _ _ _ _ Hf Hsh Hct' Hcu e) as (b' & e' & Hb);
        have Hcb : closedn 0 b by (have := closed_cunfold_fix _ _ _ _ Hct' e; cbn; auto) end.
      lft. eexists; split; [|eassumption]. sq. eapply eval_force_fix; tea.
  Qed.
End Sim.

Lemma G_simulation Σ Σ' :
  closed_env Σ -> closed_env Σ' ->
  (forall kn, lookup_minductive Σ kn = lookup_minductive Σ' kn) ->
  (forall c decl b, declared_constant Σ c decl -> cst_body decl = Some b ->
     exists decl' b', declared_constant Σ' c decl' /\ cst_body decl' = Some b' /\ G Σ Σ' b b') ->
  forall t u v, closedn 0 t -> G Σ Σ' t u -> eval Σ t v ->
  exists v', ∥ eval Σ' u v' ∥ /\ Gv Σ Σ' v v'.
Proof.
  intros cl cl' Hind Hcst t u v Hc HG ev.
  eapply (sim_lift Σ Σ' t v ev); eauto.
  eapply G_simulation_s; eauto.
Qed.

Definition gstage (p p' : program) : Prop :=
  [/\ closed_env p.1, closed_env p'.1,
      (forall kn, lookup_minductive p.1 kn = lookup_minductive p'.1 kn),
      (forall c decl b, declared_constant p.1 c decl -> cst_body decl = Some b ->
         exists decl' b', declared_constant p'.1 c decl' /\ cst_body decl' = Some b' /\ G p.1 p'.1 b b'),
      closedn 0 p.2 & G p.1 p'.1 p.2 p'.2].

Inductive gstages : program -> program -> Prop :=
| gstages_refl p : gstages p p
| gstages_step p p' p'' : gstage p p' -> gstages p' p'' -> gstages p p''.

Lemma gstages_trans p p' p'' : gstages p p' -> gstages p' p'' -> gstages p p''.
Proof. induction 1; auto. intros. econstructor; eauto. Qed.

Lemma gstages_one p p' : gstage p p' -> gstages p p'.
Proof. intros. econstructor; eauto. constructor. Qed.

Inductive gchain : program -> program -> term -> term -> Prop :=
| gchain_refl p v : gchain p p v v
| gchain_step p p' p'' v v' v'' :
    gstage p p' -> Gv p.1 p'.1 v v' -> gchain p' p'' v' v'' -> gchain p p'' v v''.

Theorem gstages_eval p p' : gstages p p' ->
  forall v, ∥ eval p.1 p.2 v ∥ -> exists v', ∥ eval p'.1 p'.2 v' ∥ /\ gchain p p' v v'.
Proof.
  induction 1 as [p | p p' p'' Hst Hsts IH]; intros v [ev].
  - exists v. split; [now sq | constructor].
  - destruct Hst as [cl cl' Hind Hcst Hc HG].
    destruct (G_simulation _ _ cl cl' Hind Hcst _ _ _ Hc HG ev) as (v' & ev' & Hv).
    destruct (IH _ ev') as (v'' & ev'' & Hch).
    exists v''. split; auto. econstructor; eauto. split; auto.
Qed.

Lemma lookup_env_mid pre kn d d' lo c x :
  lookup_env (pre ++ (kn, d) :: lo) c = Some x ->
  lookup_env (pre ++ (kn, d') :: lo) c = Some x \/
  (x = d /\ lookup_env (pre ++ (kn, d') :: lo) c = Some d').
Proof.
  induction pre as [|[kn' d0] pre IH]; cbn.
  - destruct (eqb_spec c kn); [intros [= <-]; right; auto | intros; left; auto].
  - destruct (eqb_spec c kn'); [intros; left; auto | auto].
Qed.

Lemma closed_env_app Σ1 Σ2 : closed_env (Σ1 ++ Σ2) = closed_env Σ1 && closed_env Σ2.
Proof. unfold closed_env. now rewrite forallb_app. Qed.

Definition fix_ok_decl (d : global_decl) : bool :=
  match d with
  | ConstantDecl cb => option_default fix_ok cb.(cst_body) true
  | InductiveDecl _ => true
  end.

Definition fix_ok_env (Σ : global_declarations) : bool :=
  forallb (test_snd fix_ok_decl) Σ.

Lemma fix_ok_env_app Σ1 Σ2 : fix_ok_env (Σ1 ++ Σ2) = fix_ok_env Σ1 && fix_ok_env Σ2.
Proof. unfold fix_ok_env. now rewrite forallb_app. Qed.

Lemma fix_ok_env_lookup Σ c decl b : fix_ok_env Σ ->
  declared_constant Σ c decl -> cst_body decl = Some b -> fix_ok b.
Proof.
  unfold declared_constant. induction Σ as [|[kn d] Σ IH]; cbn => //.
  move/andP => [hd hΣ]. destruct (eqb_spec c kn).
  - intros [= ->] hb. cbn in hd. now rewrite hb in hd.
  - now apply IH.
Qed.

Lemma wf_glob_fix_ok_env {efl : EWellformed.EEnvFlags} Σ : EWellformed.wf_glob Σ -> fix_ok_env Σ.
Proof.
  induction 1; cbn => //. apply/andP; split; [|exact IHwf_glob].
  destruct d as [[[b|]]|] => //=. cbn in H0. now eapply wellformed_fix_ok.
Qed.

Lemma gstage_one pre lo kn B B' t :
  let Σa := pre ++ (kn, ConstantDecl {| cst_body := Some B |}) :: lo in
  let Σb := pre ++ (kn, ConstantDecl {| cst_body := Some B' |}) :: lo in
  closed_env Σa -> fix_ok_env Σa -> closedn 0 t -> fix_ok t -> G Σa Σb B B' -> gstage (Σa, t) (Σb, t).
Proof.
  intros Σa Σb cl Hok Hc Hokt HG.
  have clB : closedn 0 B.
  { subst Σa. rewrite closed_env_app in cl. move/andP: cl => [_ cl]. cbn in cl. now move/andP: cl => [cl _]. }
  have clB' := G_closed _ _ _ _ _ clB HG.
  split; cbn [fst snd]; auto.
  - subst Σa Σb. rewrite closed_env_app in cl. rewrite closed_env_app.
    move/andP: cl => [cl1 cl2]. rewrite cl1. cbn in cl2 |- *.
    move/andP: cl2 => [_ cl2]. now rewrite clB' cl2.
  - intros c. unfold lookup_minductive. subst Σa Σb.
    destruct (lookup_env (pre ++ (kn, ConstantDecl {| cst_body := Some B |}) :: lo) c) eqn:E.
    + destruct (lookup_env_mid _ _ _ (ConstantDecl {| cst_body := Some B' |}) _ _ _ E) as [-> | [-> ->]]; reflexivity.
    + destruct (lookup_env (pre ++ (kn, ConstantDecl {| cst_body := Some B' |}) :: lo) c) eqn:E'; auto.
      destruct (lookup_env_mid _ _ _ (ConstantDecl {| cst_body := Some B |}) _ _ _ E') as [E2 | [-> E2]];
        rewrite E in E2; discriminate.
  - intros c decl b Hd Hb. unfold declared_constant in *.
    destruct (lookup_env_mid _ _ _ (ConstantDecl {| cst_body := Some B' |}) _ _ _ Hd) as [E | [[= ->] E]].
    + exists decl, b. repeat split; auto. apply G_refl. eapply fix_ok_env_lookup; tea.
    + cbn in Hb. injection Hb as <-. eexists _, B'. repeat split; eauto.
  - now apply G_refl.
Qed.
