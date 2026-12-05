(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ProofIrrelevance ssreflect ssrbool btauto.Algebra.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICTactics
     PCUICReflect PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
     PCUICCumulativity PCUICEquality PCUICWfUniverses
     PCUICInduction.

From Equations.Prop Require Import DepElim.
From Equations Require Import Equations.
Set Equations Transparent.

Local Set Keyed Unification.

Set Default Goal Selector "!".

(* TODO move*)

Lemma consistent_instance_wf_ulvl `{checker_flags} Σ uctx u :
  consistent_instance_ext Σ uctx u ->
  Forall (wf_ulvl Σ) u.
Proof.
  move => /consistent_instance_ext_wf /wf_instanceP.
  rewrite -wf_ulvlb_instance_forall.
  move => /forallb_Forall ?.
  eapply Forall_impl ; tea.
  move => ? /wf_ulvlP //.
Qed.

Lemma ctx_inst_on_ulvls Σ Γ ts Ts :
  ctx_inst (fun _ t _ => wf_ulvls Σ t) Γ ts Ts ->
  Forall (wf_ulvls Σ) ts.
Proof.
  induction 1.
  - constructor.
  - now constructor.
  - assumption.
Qed.

(** ** Comparing instantiated terms

  The stored contexts of a match are compared once instantiated at the
  instance of their match. The boolean comparison does not build these
  instantiated contexts: it compares the stored contexts with comparison
  functions on levels composed with the instantiation. *)

Definition inst_cmp_ulvl (R : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop)
  (u u' : Instance.t) : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop :=
  fun pb l l' => R pb l@[u] l'@[u'].

Definition inst_cmp_univ (R : conv_pb -> Universe.t -> Universe.t -> Prop)
  (u u' : Instance.t) : conv_pb -> Universe.t -> Universe.t -> Prop :=
  fun pb s s' => R pb s@[u] s'@[u'].

Lemma cmp_ulvl_instance_inst R u u' i i' :
  cmp_ulvl_instance R i@[u] i'@[u'] <->
  cmp_ulvl_instance (fun l l' => R l@[u] l'@[u']) i i'.
Proof.
  rewrite /cmp_ulvl_instance /subst_instance /= /subst_instance_instance.
  split.
  - induction i in i' |- *; destruct i'; cbn; intros h; depelim h;
      constructor; auto.
  - induction 1; cbn; constructor; auto.
Qed.

Lemma cmp_opt_variance_inst R pb v u u' i i' :
  cmp_opt_variance R pb v i@[u] i'@[u'] <->
  cmp_opt_variance (inst_cmp_ulvl R u u') pb v i i'.
Proof.
  destruct v as [| |v]; cbn.
  - apply cmp_ulvl_instance_inst.
  - rewrite /subst_instance /= /subst_instance_instance !length_map //.
  - rewrite cmp_ulvl_instance_inst. apply or_iff_compat_l.
    rewrite /cmp_ulvl_instance_variance /subst_instance /=
      /subst_instance_instance.
    split.
    + induction v in i, i' |- *; destruct i, i'; cbn; intros h; depelim h;
        constructor; auto.
    + induction 1; cbn; constructor; auto.
Qed.

Lemma eq_context_gen_inst (R0 R1 : term -> term -> Type) u u' Γ Δ :
  onctx (fun t => forall t', R0 t@[u] t'@[u'] <~> R1 t t') Γ ->
  eq_context_gen (fun _ => R0) Conv Γ@[u] Δ@[u'] <~>
  eq_context_gen (fun _ => R1) Conv Γ Δ.
Proof.
  induction 1 as [|d Γ [hb ht] onΓ IH] in Δ |- *; destruct Δ as [|d' Δ];
    cbn; split; intros h; depelim h; try constructor.
  - now apply IH.
  - destruct d as [na [b|] ty], d' as [na' [b'|] ty']; cbn in *; depelim c;
      constructor; auto; first [now apply ht|now apply hb].
  - now apply IH.
  - destruct d as [na [b|] ty], d' as [na' [b'|] ty']; cbn in *; depelim c;
      constructor; auto; first [now apply ht|now apply hb].
Qed.

Lemma All2_map_iff {A B} (f : A -> B) (g : A -> B) (R0 : B -> B -> Type)
  (R1 : A -> A -> Type) l l' :
  All (fun x => forall y, R0 (f x) (g y) <~> R1 x y) l ->
  All2 R0 (map f l) (map g l') <~> All2 R1 l l'.
Proof.
  induction 1 in l' |- *; destruct l'; cbn; split; intros h; depelim h;
    constructor; try now apply p. all: now apply IHX.
Qed.

Lemma eq_term_upto_univ_inst Σ R Ru pb napp u u' t t' :
  eq_term_upto_univ_napp Σ R Ru pb napp t@[u] t'@[u'] <~>
  eq_term_upto_univ_napp Σ (inst_cmp_ulvl R u u') (inst_cmp_univ Ru u u')
    pb napp t t'.
Proof.
  induction t in pb, napp, u, u', t' |- *
    using PCUICInduction.term_forall_list_ind_inst;
    destruct t'; cbn; split; intros h; depelim h; constructor.
  all: try solve [first [now apply IHt|now apply IHt1|now apply IHt2
    |now apply IHt3]].
  all: try assumption.
  all: try solve [eapply (All2_map_iff (subst_instance u)
    (subst_instance u')); tea; solve_all; now eapply X].
  all: try solve [eapply cmp_ulvl_instance_inst; tea].
  all: try solve [eapply cmp_opt_variance_inst; tea].
  all: match goal with
    | |- eq_predicate _ _ _ _ => idtac
    | |- eq_branches _ _ _ => idtac
    | |- eq_case_contexts _ _ _ _ _ => idtac
    | |- _ => shelve end.
  all: destruct X as [Xp [Xc Xr]].
  1,4: destruct e as [ep [ei [ec er]]]; cbn in *; repeat split; tas;
    [eapply (All2_map_iff (subst_instance u) (subst_instance u')); tea;
      solve_all; now eapply Xp
    |eapply cmp_opt_variance_inst; tea
    |now eapply Xr].
  1,3: unfold eq_branches in *;
    eapply (All2_map_iff (map_branch (subst_instance u) id)
      (map_branch (subst_instance u') id)); tea;
    eapply All_impl; [exact X0|]; intros br [Xc' Xb] br';
    rewrite /eq_branch /=; split; intros []; split; tas; now eapply Xb.
  all: have hctx : forall Γ Γ' v v',
      (forall w, onctx (fun t => forall pb napp u0 u' t',
       eq_term_upto_univ_napp Σ R Ru pb napp t@[u0] t'@[u'] <~>
       eq_term_upto_univ_napp Σ (inst_cmp_ulvl R u0 u')
         (inst_cmp_univ Ru u0 u') pb napp t t') Γ@[w]) ->
      eq_context_gen (fun _ => eq_term_upto_univ_napp Σ R Ru Conv 0) Conv
        Γ@[subst_instance_instance u v] Γ'@[subst_instance_instance u' v']
      <~>
      eq_context_gen (fun _ => eq_term_upto_univ_napp Σ
        (inst_cmp_ulvl R u u') (inst_cmp_univ Ru u u') Conv 0) Conv
        Γ@[v] Γ'@[v'];
    [intros Γ Γ' v v' hΓ;
     rewrite -(PCUICUnivSubstitutionConv.subst_instance_two_context u v)
       -(PCUICUnivSubstitutionConv.subst_instance_two_context u' v');
     apply eq_context_gen_inst;
     eapply All_impl; [exact (hΓ v)|]; intros d [h1 h2]; split;
     [destruct (decl_body d); cbn in *; try exact tt|];
     intros t'0; first [exact (h1 _ _ _ _ _)|exact (h2 _ _ _ _ _)]|].
  all: destruct e1 as [ep ebrs]; split; [now eapply hctx|].
  all: eapply (All2_map_iff (map_branch (subst_instance u) id)
    (map_branch (subst_instance u') id)); tea.
  all: eapply All_impl; [exact X2|]; intros br hbr br'; cbn;
    now eapply hctx.
  Unshelve.
  1-4: unfold eq_mfixpoint in *;
    eapply (All2_map_iff (map_def (subst_instance u) (subst_instance u))
      (map_def (subst_instance u') (subst_instance u'))); tea;
    eapply All_impl; [exact X|]; intros d [hty hbo] d'; cbn; split;
    intros (h1 & h2 & h3 & h4); repeat split; tas;
    first [now eapply hty|now eapply hbo].
  all: destruct p as [? []]; destruct prim as [? []]; cbn in *; depelim o;
    try constructor.
  all: destruct X as [Xt [Xd Xv]]; cbn in *; tas.
  all: try solve [first [now eapply Xd|now eapply Xt]].
  all: eapply (All2_map_iff (subst_instance u) (subst_instance u')); tea;
    solve_all; now eapply Xv.
Qed.

(** ** Boolean of equality **  *)

Definition compare_ulvl_variance (cmpu : conv_pb -> UnivLvl.t -> UnivLvl.t -> bool) pb v u u' :=
  match v with
  | Variance.Irrelevant => true
  | Variance.Covariant => cmpu pb u u'
  | Variance.Invariant => cmpu Conv u u'
  end.

Definition compare_ulvl_instance equ (u u' : Instance.t) :=
  forallb2 equ u u'.

Definition compare_ulvl_instance_variance cmpu pb v u u' :=
  forallb3 (compare_ulvl_variance cmpu pb) v u u'.

Definition compare_global_instance lookup cmpu pb gr napp u u' :=
  match global_variance_gen lookup gr napp with
  | AllEqual => compare_ulvl_instance (cmpu Conv) u u'
  | Variance v =>
    compare_ulvl_instance_variance cmpu pb v u u' || compare_ulvl_instance (cmpu Conv) u u'
  | AllIrrelevant => #|u| == #|u'|
  end.

(** The instances of matches are compared with [case_variance]. *)
Definition compare_opt_variance cmpu pb v (u u' : Instance.t) :=
  match v with
  | AllEqual => compare_ulvl_instance (cmpu Conv) u u'
  | Variance v =>
    compare_ulvl_instance_variance cmpu pb v u u' ||
    compare_ulvl_instance (cmpu Conv) u u'
  | AllIrrelevant => #|u| == #|u'|
  end.

Definition compare_case_instance lookup cmpu (ci : case_info) u u' :=
  compare_opt_variance cmpu Conv (ind_full_variance_gen lookup ci.(ci_ind))
    u u'.

Definition eqb_binder_annots (x y : list aname) : bool :=
  forallb2 eqb_binder_annot x y.

Definition eqb_decl_upto_names (d d' : context_decl) : bool :=
  match d, d' with
  | {| decl_name := na; decl_body := None; decl_type := T |},
    {| decl_name := na'; decl_body := None; decl_type := T' |} =>
    eqb_binder_annot na na' && eqb T T'
  | {| decl_name := na; decl_body := Some b; decl_type := T |},
    {| decl_name := na'; decl_body := Some b'; decl_type := T' |} =>
    eqb_binder_annot na na' && eqb b b' && eqb T T'
  | _, _ => false
  end.

Notation eqb_context_upto_names := (forallb2 eqb_decl_upto_names).

(* generic equality for contexts *)

Definition eqb_decl_gen eqb_term pb (d d' : context_decl) : bool :=
  match d, d' with
  | {| decl_name := na; decl_body := None; decl_type := T |},
    {| decl_name := na'; decl_body := None; decl_type := T' |} =>
    eqb_binder_annot na na' && eqb_term pb T T'
  | {| decl_name := na; decl_body := Some b; decl_type := T |},
    {| decl_name := na'; decl_body := Some b'; decl_type := T' |} =>
    eqb_binder_annot na na' && eqb_term Conv b b' && eqb_term pb T T'
  | _, _ => false
  end.

Notation eqb_context_gen eqb_term pb := (forallb2 (eqb_decl_gen eqb_term pb)).

(** The comparison functions, composed with the instantiation of the levels
  of the compared terms at [u] and [u'] (see [inst_cmp_ulvl]). *)

Definition inst_cmpu (cmpu : conv_pb -> UnivLvl.t -> UnivLvl.t -> bool)
  (u u' : Instance.t) : conv_pb -> UnivLvl.t -> UnivLvl.t -> bool :=
  fun pb l l' => cmpu pb l@[u] l'@[u'].

Definition inst_cmps (cmps : conv_pb -> Universe.t -> Universe.t -> bool)
  (u u' : Instance.t) : conv_pb -> Universe.t -> Universe.t -> bool :=
  fun pb s s' => cmps pb s@[u] s'@[u'].

Definition inst_gen_compare_global_instance
  (gen_compare_global_instance : conv_pb -> global_reference -> nat ->
    Instance.t -> Instance.t -> bool) (u u' : Instance.t) :=
  fun pb gr napp i i' => gen_compare_global_instance pb gr napp i@[u] i'@[u'].

Definition inst_gen_compare_case_instance
  (gen_compare_case_instance : case_info -> Instance.t -> Instance.t -> bool)
  (u u' : Instance.t) :=
  fun ci i i' => gen_compare_case_instance ci i@[u] i'@[u'].

Fixpoint eqb_term_upto_univ_napp
  (cmpu : conv_pb -> UnivLvl.t -> UnivLvl.t -> bool)
  (cmps : conv_pb -> Universe.t -> Universe.t -> bool)
  (gen_compare_global_instance : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  (gen_compare_case_instance : case_info -> Instance.t -> Instance.t -> bool)
  pb napp (u v : term) : bool :=
  match u, v with
  | tRel n, tRel m =>
    eqb n m

  | tEvar e args, tEvar e' args' =>
    eqb e e' &&
    forallb2 (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0) args args'

  | tVar id, tVar id' =>
    eqb id id'

  | tUniv u, tUniv u' =>
    cmps pb u u'

  | tApp u v, tApp u' v' =>
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance pb (S napp) u u' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 v v'

  | tConst c u, tConst c' u' =>
    eqb c c' &&
    compare_ulvl_instance (cmpu Conv) u u'

  | tInd i u, tInd i' u' =>
    eqb i i' &&
    gen_compare_global_instance pb (IndRef i) napp u u'

  | tConstruct i k u, tConstruct i' k' u' =>
    eqb i i' &&
    eqb k k' &&
    gen_compare_global_instance pb (ConstructRef i k) napp u u'

  | tLambda na A t, tLambda na' A' t' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 A A' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 t t'

  | tProd na A B, tProd na' A' B' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 A A' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance pb 0 B B'

  | tLetIn na B b u, tLetIn na' B' b' u' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 B B' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 b b' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 u u'

  | tCase indp p c brs, tCase indp' p' c' brs' =>
    eqb indp indp' &&
    eqb_predicate_gen
      (gen_compare_case_instance indp)
      eqb_decl_upto_names
      (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        gen_compare_case_instance Conv 0) p p' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 c c' &&
    forallb2 (fun x y =>
      forallb2
        eqb_decl_upto_names x.(bcontext) y.(bcontext) &&
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        gen_compare_case_instance Conv 0 (bbody x) (bbody y)
    ) brs brs' &&
    (* The stored contexts, instantiated at the instances of the matches *)
    eqb_context_gen (fun _ => eqb_term_upto_univ_napp
      (inst_cmpu cmpu p.(puinst) p'.(puinst))
      (inst_cmps cmps p.(puinst) p'.(puinst))
      (inst_gen_compare_global_instance gen_compare_global_instance
        p.(puinst) p'.(puinst))
      (inst_gen_compare_case_instance gen_compare_case_instance
        p.(puinst) p'.(puinst)) Conv 0) Conv p.(pcontext) p'.(pcontext) &&
    forallb2 (fun x y =>
      eqb_context_gen (fun _ => eqb_term_upto_univ_napp
        (inst_cmpu cmpu p.(puinst) p'.(puinst))
        (inst_cmps cmps p.(puinst) p'.(puinst))
        (inst_gen_compare_global_instance gen_compare_global_instance
          p.(puinst) p'.(puinst))
        (inst_gen_compare_case_instance gen_compare_case_instance
          p.(puinst) p'.(puinst)) Conv 0) Conv x.(bcontext) y.(bcontext)
    ) brs brs'

  | tProj p c, tProj p' c' =>
    eqb p p' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0 c c'

  | tFix mfix idx, tFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        gen_compare_case_instance Conv 0 x.(dtype) y.(dtype) &&
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        gen_compare_case_instance Conv 0 x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb_binder_annot x.(dname) y.(dname)
    ) mfix mfix'

  | tCoFix mfix idx, tCoFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        gen_compare_case_instance Conv 0 x.(dtype) y.(dtype) &&
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        gen_compare_case_instance Conv 0 x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb_binder_annot x.(dname) y.(dname)
    ) mfix mfix'

  | tPrim p, tPrim p' => eqb_prim_val (equ := fun l l' => compare_ulvl_instance (cmpu Conv) [l] [l'])
    (req := eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance Conv 0) p p'

  | _, _ => false
  end.

Notation eqb_term_upto_univ cmpu cmps gen_compare_global_instance
    gen_compare_case_instance pb :=
  (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
    gen_compare_case_instance pb 0).

Definition conv_pb_relb_gen {T} (eq leq : T -> T -> bool) pb :=
    match pb with
    | Conv => eq
    | Cumul => leq
    end.

Lemma equiv_reflect P p :
  ssrbool.reflect P p <~>
  (P <-> p).
Proof.
  split.
  - destruct 1; split; intro; eauto.
    now exfalso.
  - destruct p; intros []; constructor; auto.
Qed.

Lemma reflect_cmp_ulvl_instance (pl pr : UnivLvl.t -> bool) cmpu cmp_universe
  ui ui' :
  (forall u u', pl u -> pr u' -> reflect (cmp_universe u u') (cmpu u u')) ->
  forallb pl ui ->
  forallb pr ui' ->
  reflect (cmp_ulvl_instance cmp_universe ui ui')
    (compare_ulvl_instance cmpu ui ui').
Proof.
  intros he hui hui'.
  apply equiv_reflect; split.
  all: unfold cmp_ulvl_instance, compare_ulvl_instance in *.
  all: solve_all.
  - now apply/he.
  - now apply/he.
Qed.

Lemma reflect_cmp_ulvl_instance_variance (pl pr : UnivLvl.t -> bool) cmpu
  cmp_universe pb v ui ui' :
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  forallb pl ui ->
  forallb pr ui' ->
  reflect (cmp_ulvl_instance_variance cmp_universe pb v ui ui')
    (compare_ulvl_instance_variance cmpu pb v ui ui').
Proof.
  intros he hle hui hui'.
  apply equiv_reflect; split.
  all: unfold cmp_ulvl_instance_variance, compare_ulvl_instance_variance in *.
  - induction 1 in hui, hui' |- *; cbnr.
    cbn in hui, hui'; rtoProp.
    split; auto.
    destruct x; cbnr.
    + now apply/hle.
    + now apply/he.
  - intro X. apply forallb3_Forall3 in X.
    induction X in hui, hui' |- *; cbnr; try solve [ constructor ].
    cbn in hui, hui'; rtoProp.
    constructor; auto.
    destruct x; cbnr.
    + now apply/hle.
    + now apply/he.
Qed.

Lemma reflect_cmp_global_instance' lookup (pl pr : UnivLvl.t -> bool) cmpu
  cmp_universe pb gr napp ui ui' :
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  forallb pl ui ->
  forallb pr ui' ->
  reflect (cmp_global_instance_gen lookup cmp_universe pb gr napp ui ui')
    (compare_global_instance lookup cmpu pb gr napp ui ui').
Proof.
  intros he hle hui hui'.
  rewrite /compare_global_instance /cmp_global_instance_gen /cmp_opt_variance.
  destruct (global_variance_gen _ gr napp) as [| |v].
  - eapply reflect_cmp_ulvl_instance; tea.
  - apply eqb_specT.
  - apply equiv_reflect; split.
    + intros [X|X]; apply orb_true_iff; [right|left].
      * now apply/reflect_cmp_ulvl_instance.
      * now apply/reflect_cmp_ulvl_instance_variance.
    + intros [X|X]%orb_true_iff; [right|left].
      * now apply/reflect_cmp_ulvl_instance_variance.
      * now apply/reflect_cmp_ulvl_instance.
Qed.

Lemma reflect_cmp_global_instance Σ lookup (pl pr : UnivLvl.t -> bool) cmpu
  cmp_universe pb gr napp ui ui' :
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  (forall kn, lookup_env Σ kn = lookup kn) ->
  forallb pl ui ->
  forallb pr ui' ->
  reflect (cmp_global_instance Σ cmp_universe pb gr napp ui ui')
    (compare_global_instance lookup cmpu pb gr napp ui ui').
Proof.
  intros he hleh hlookup hui hui'.
  pose proof (Hglobal := reflect_cmp_global_instance' lookup pl pr
        cmpu cmp_universe pb gr napp ui ui' he hleh hui hui').
  rewrite /cmp_global_instance_gen /compare_global_instance /cmp_opt_variance.
  rewrite /global_variance_gen /lookup_constructor_gen /lookup_inductive_gen
    /lookup_minductive_gen.
  destruct gr; auto; now repeat rewrite hlookup.
Qed.

Lemma forallb_true {A : Type} (l : list A) : forallb xpredT l.
Proof.
  now induction l.
Qed.

Lemma compare_global_instance_impl Σ lookup cmpu cmp_universe pb gr napp :
  (forall u u', reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  (forall kn, lookup_env Σ kn = lookup kn) ->
  subrelation (compare_global_instance lookup cmpu pb gr napp) (cmp_global_instance Σ cmp_universe pb gr napp).
Proof.
  intros hre hrle hlookup x y.
  move/reflect_cmp_global_instance => H. eapply H.
  all: intros; eauto.
  all: apply forallb_true.
Qed.

Lemma reflect_cmp_opt_variance (pl pr : UnivLvl.t -> bool) cmpu cmp_universe pb
  v ui ui' :
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  forallb pl ui ->
  forallb pr ui' ->
  reflect (cmp_opt_variance cmp_universe pb v ui ui')
    (compare_opt_variance cmpu pb v ui ui').
Proof.
  intros he hle hui hui'.
  destruct v as [| |v]; cbn.
  - eapply reflect_cmp_ulvl_instance; tea.
  - apply eqb_specT.
  - apply equiv_reflect; split.
    + intros [X|X]; apply orb_true_iff; [right|left].
      * now apply/reflect_cmp_ulvl_instance.
      * now apply/reflect_cmp_ulvl_instance_variance.
    + intros [X|X]%orb_true_iff; [right|left].
      * now apply/reflect_cmp_ulvl_instance_variance.
      * now apply/reflect_cmp_ulvl_instance.
Qed.

Lemma reflect_cmp_case_instance Σ lookup (pl pr : UnivLvl.t -> bool) cmpu
  cmp_universe ci ui ui' :
  (forall u u', pl u -> pr u' ->
    reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall kn, lookup_env Σ kn = lookup kn) ->
  forallb pl ui ->
  forallb pr ui' ->
  reflect (cmp_case_instance Σ cmp_universe ci ui ui')
    (compare_case_instance lookup cmpu ci ui ui').
Proof.
  intros he hlookup hui hui'.
  rewrite /cmp_case_instance_gen /compare_case_instance.
  have -> : ind_full_variance_gen (lookup_env Σ) (ci_ind ci) =
    ind_full_variance_gen lookup (ci_ind ci).
  { rewrite /ind_full_variance_gen /lookup_inductive_gen
      /lookup_minductive_gen hlookup //. }
  eapply reflect_cmp_opt_variance; tea.
Qed.

Lemma compare_case_instance_impl Σ lookup cmpu cmp_universe ci :
  (forall u u', reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall kn, lookup_env Σ kn = lookup kn) ->
  subrelation (compare_case_instance lookup cmpu ci)
    (cmp_case_instance Σ cmp_universe ci).
Proof.
  intros hre hlookup x y.
  move/(reflect_cmp_case_instance Σ lookup xpredT xpredT) => H. eapply H.
  all: intros; eauto.
  all: apply forallb_true.
Qed.

Lemma Forall2_forallb2:
  forall (A : Type) (p : A -> A -> bool) (l l' : list A),
  Forall2 (fun x y : A => p x y) l l' -> forallb2 p l l'.
Proof.
  induction 1; simpl; auto.
Qed.

Lemma eqb_annot_spec {A} na na' : eqb_binder_annot na na' <-> @eq_binder_annot A A na na'.
Proof.
  unfold eqb_binder_annot, eq_binder_annot.
  now destruct Classes.eq_dec.
Qed.

Lemma eqb_annot_reflect {A} na na' : reflect (@eq_binder_annot A A na na') (eqb_binder_annot na na').
Proof.
  unfold eqb_binder_annot, eq_binder_annot.
  destruct Classes.eq_dec; constructor; auto.
Qed.

Lemma eqb_annot_refl {A} n : @eqb_binder_annot A n n.
Proof.
  apply eqb_annot_spec. reflexivity.
Qed.

Lemma eqb_annots_spec nas nas' : eqb_binder_annots nas nas' <-> Forall2 (on_rel eq binder_relevance) nas nas'.
Proof.
  unfold eqb_binder_annots, eq_binder_annot.
  split; intros.
  - eapply forallb2_Forall2 in H.
    eapply (Forall2_impl H). unfold on_rel. apply eqb_annot_spec.
  - eapply Forall2_forallb2, (Forall2_impl H); apply eqb_annot_spec.
Qed.

Lemma eqb_annots_reflect nas nas' : reflectT (All2 (on_rel eq binder_relevance) nas nas') (eqb_binder_annots nas nas').
Proof.
  unfold eqb_binder_annots, eq_binder_annot.
  destruct forallb2 eqn:H; constructor.
  - eapply Forall2_All2. now apply eqb_annots_spec.
  - intros H'; apply All2_Forall2, eqb_annots_spec in H'.
    red in H'. unfold eqb_binder_annots in H'. congruence.
Qed.

Lemma reflect_eq_decl_upto_names d d' :
  reflectT (eq_decl_upto_names d d') (eqb_decl_upto_names d d').
Proof.
  destruct d as [na [b|] ty], d' as [na' [b'|] ty'] => //=.
  2,3: constructor; intro X; inv X.
  all: eapply equiv_reflectT; intro X; [inv X|]; rtoProp.
  - repeat split; tas. 1: now apply/eqb_annot_reflect. all: apply eqb_refl.
  - apply eqb_eq in H0 as <-, H1 as <-. apply eqb_annot_spec in H.
    now constructor.
  - repeat split; tas. 1: now apply/eqb_annot_reflect. all: apply eqb_refl.
  - apply eqb_eq in H0 as <-. apply eqb_annot_spec in H.
    now constructor.
Qed.

Lemma reflect_eq_context_upto_names Γ Δ :
  reflectT (eq_context_upto_names Γ Δ) (eqb_context_upto_names Γ Δ).
Proof.
  eapply All2P, reflect_eq_decl_upto_names.
Qed.

Definition eqb_univ_reflect : forall u u' : Universe.t, reflectProp (u = u') (eqb u u').
Proof.
  intros u u'.
  destruct (eqb_spec u u'); constructor; auto.
Qed.

Lemma eq_dec_to_bool_refl {A} {ea : Classes.EqDec A} (x : A) :
  eq_dec_to_bool x x.
Proof.
  unfold eq_dec_to_bool.
  now destruct (Classes.eq_dec x x).
Qed.

Lemma on_ulvls_trivial (fu : UnivLvl.t -> bool) (t : term) :
  (forall l, fu l) -> on_ulvls fu (fun _ => xpredT) t.
Proof.
  have hctx : forall (fu : UnivLvl.t -> bool) Γ,
    (forall l, fu l) ->
    onctx (fun t => forall fu : UnivLvl.t -> bool, (forall l, fu l) ->
      on_ulvls fu (fun _ => xpredT) t) Γ ->
    test_context (on_ulvls fu (fun _ => xpredT)) Γ.
  { intros fu' Γ hfu onΓ.
    induction onΓ as [|d Γ [hb ht] onΓ IH]; cbn; auto.
    rewrite IH /test_decl /= (ht _ hfu) /=.
    destruct (decl_body d) => //=. cbn in hb. now rewrite (hb _ hfu). }
  induction t in fu |- * using term_forall_list_ind => /= hfu;
    have hinst : forall ins, forallb fu ins
      by (let x := fresh in intros x; apply forallb_forall; intros;
        apply hfu).
  all: rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 ?hinst //.
  all: try solve [solve_all].
  all: try (now apply hfu).
  - destruct X as [? [? ?]]. rewrite hctx //. 1: solve_all.
    rewrite /test_branch. rtoProp; split; eauto.
  - destruct p as [? []]; cbn in *; rtoProp; intuition eauto.
    solve_all.
Qed.

Lemma on_ulvls_true (t : term) : on_ulvls xpredT (fun _ => xpredT) t.
Proof. now apply on_ulvls_trivial. Qed.

Ltac eqspec :=
  lazymatch goal with
  | |- context [ eqb ?u ?v ] =>
    destruct (eqb_specT u v) ; nodec ; subst
  end.

Ltac eqspecs :=
  repeat eqspec.

Local Ltac equspec equ pb h :=
  repeat lazymatch goal with
  | |- context [ equ pb ?x ?y ] =>
    destruct (h x y); tas ; nodec ; subst
  end.

Local Ltac ih :=
  repeat lazymatch goal with
  | ih : forall (pl pr : UnivLvl.t -> bool) cmpu cmps cmp_ulvl cmp_univ gcgi
      gcci pb napp he hle hs hspb hgl hglpb hcase t' ht ht',
      reflectT (eq_term_upto_univ_napp _ _ _ pb napp ?t _) _
    |- context [ eqb_term_upto_univ_napp ?cmpu ?cmps ?gcgi ?gcci ?pb ?napp
      ?t ?t' ] =>
    destruct (ih _ _ cmpu cmps _ _ gcgi gcci pb napp ltac:(eassumption)
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) t'
      ltac:(eassumption) ltac:(eassumption)); eauto;
      nodec ; subst
  end.

Arguments eqb : simpl never.

Lemma reflectT_change_left2 P1 P2 R p1 p2 :
  CRelationClasses.iffT (P1 × P2) R -> reflectT P1 p1 -> reflectT P2 p2 -> reflectT R (p1 && p2).
Proof.
  intros [H H'] [] []; constructor.
  1: apply H; now split.
  all: intro HR; destruct (H' HR); now apply f.
Qed.

Lemma reflectT_change_left3 P1 P2 P3 R p1 p2 p3 :
  CRelationClasses.iffT [× P1, P2 & P3] R -> reflectT P1 p1 -> reflectT P2 p2 -> reflectT P3 p3 -> reflectT R (p1 && p2 && p3).
Proof.
  intros [H H'] [] [] []; constructor.
  1: apply H; now split.
  all: intro HR; destruct (H' HR); now apply f.
Qed.

Lemma reflectT_change_left4 P1 P2 P3 P4 R p1 p2 p3 p4 :
  CRelationClasses.iffT [× P1, P2, P3 & P4] R -> reflectT P1 p1 -> reflectT P2 p2 -> reflectT P3 p3 -> reflectT P4 p4 -> reflectT R (p1 && p2 && p3 && p4).
Proof.
  intros [H H'] [] [] [] []; constructor.
  1: apply H; now split.
  all: intro HR; destruct (H' HR); now apply f.
Qed.

Lemma eq_context_gen_eq_term_inst Σ R Ru u u' Γ Δ :
  eq_context_gen (fun _ => eq_term_upto_univ_napp Σ R Ru Conv 0) Conv
    Γ@[u] Δ@[u'] <~>
  eq_context_gen (fun _ => eq_term_upto_univ_napp Σ (inst_cmp_ulvl R u u')
    (inst_cmp_univ Ru u u') Conv 0) Conv Γ Δ.
Proof.
  apply eq_context_gen_inst.
  induction Γ; constructor; auto.
  split; [destruct decl_body; cbn; [|exact tt]|]; intros;
    apply eq_term_upto_univ_inst.
Qed.

Lemma reflect_eqb_context_gen (R : term -> term -> Type)
  (f : term -> term -> bool) (Pl Pr : term -> bool) Γ Δ :
  onctx (fun t => forall t', Pl t -> Pr t' -> reflectT (R t t') (f t t')) Γ ->
  test_context Pl Γ -> test_context Pr Δ ->
  reflectT (eq_context_gen (fun _ => R) Conv Γ Δ)
    (eqb_context_gen (fun _ => f) Conv Γ Δ).
Proof.
  induction 1 as [|d Γ [hb ht] onΓ IH] in Δ |- *; destruct Δ as [|d' Δ];
    cbn; try (constructor; constructor);
    try (constructor; intros h; depelim h; fail).
  move/andP => [hΓ hd] /andP[hΔ hd'].
  eapply (reflectT_change_left2 (compare_decls (fun _ => R) Conv d d')
    (eq_context_gen (fun _ => R) Conv Γ Δ)).
  { split. 1: intros [h1 h2]; constructor; tas.
    intros h; depelim h. split; tas. }
  2: now apply IH.
  move: hd hd'; rewrite /test_decl.
  destruct d as [na [b|] ty], d' as [na' [b'|] ty']; cbn in *;
    try (constructor; intros h; depelim h; fail).
  - move/andP => [hb1 ht1] /andP[hb2 ht2].
    eapply (reflectT_change_left3 (eq_binder_annot na na') (R b b')
      (R ty ty')).
    { split. 1: intros [h1 h2 h3]; constructor; tas.
      intros h; depelim h. split; tas. }
    + apply reflect_reflectT, eqb_annot_reflect.
    + now apply hb.
    + now apply ht.
  - intros ht1 ht2.
    eapply (reflectT_change_left2 (eq_binder_annot na na') (R ty ty')).
    { split. 1: intros [h1 h2]; constructor; tas.
      intros h; depelim h. split; tas. }
    + apply reflect_reflectT, eqb_annot_reflect.
    + now apply ht.
Qed.

Lemma cmp_global_instance_inst Σ R pb gr napp u u' i i' :
  cmp_global_instance Σ R pb gr napp i@[u] i'@[u'] <->
  cmp_global_instance Σ (inst_cmp_ulvl R u u') pb gr napp i i'.
Proof. apply cmp_opt_variance_inst. Qed.

Lemma cmp_case_instance_inst Σ R ci u u' i i' :
  cmp_case_instance Σ R ci i@[u] i'@[u'] <->
  cmp_case_instance Σ (inst_cmp_ulvl R u u') ci i i'.
Proof. apply cmp_opt_variance_inst. Qed.

Lemma forallb_subst_instance (f : UnivLvl.t -> bool) u (i : Instance.t) :
  forallb f i@[u] = forallb (fun l => f l@[u]) i.
Proof.
  now rewrite /subst_instance /= /subst_instance_instance forallb_map.
Qed.

Lemma reflectT_change_left5 P1 P2 P3 P4 P5 R p1 p2 p3 p4 p5 :
  CRelationClasses.iffT [× P1, P2, P3, P4 & P5] R -> reflectT P1 p1 ->
  reflectT P2 p2 -> reflectT P3 p3 -> reflectT P4 p4 -> reflectT P5 p5 ->
  reflectT R (p1 && p2 && p3 && p4 && p5).
Proof.
  intros [H H'] [] [] [] [] []; constructor.
  1: apply H; now split.
  all: intro HR; destruct (H' HR); now apply f.
Qed.

Transparent eqb_prim_val eqb_prim_model.

Lemma reflect_eq_term_upto_univ Σ (pl pr : UnivLvl.t -> bool)
  (q : nat -> term -> bool) cmpu cmps cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat ->
    Instance.t -> Instance.t -> bool)
  (gen_compare_case_instance : case_info -> Instance.t -> Instance.t -> bool)
  pb napp :
  (forall u u', pl u -> pr u' ->
    reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
  (forall u u', pl u -> pr u' -> reflect (cmp_ulvl pb u u') (cmpu pb u u')) ->
  (forall s s', pl (ulvl s) -> pr (ulvl s') ->
    reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
  (forall s s', pl (ulvl s) -> pr (ulvl s') ->
    reflect (cmp_univ pb s s') (cmps pb s s')) ->
  (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
    reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui')
      (gen_compare_global_instance Conv gr napp ui ui')) ->
  (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
    reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui')
      (gen_compare_global_instance pb gr napp ui ui')) ->
  (forall ci ui ui', forallb pl ui -> forallb pr ui' ->
    reflect (cmp_case_instance Σ cmp_ulvl ci ui ui')
      (gen_compare_case_instance ci ui ui')) ->
  forall t t',
    on_ulvls pl q t ->
    on_ulvls pr q t' ->
    reflectT (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t')
             (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
               gen_compare_case_instance pb napp t t').
Proof.
  intros he hle hs hspb hgl hglpb hcase t.
  revert pl pr cmpu cmps cmp_ulvl cmp_univ gen_compare_global_instance
    gen_compare_case_instance pb napp he hle hs hspb hgl hglpb hcase.
  induction t using term_forall_list_ind;
  intros pl pr cmpu cmps cmp_ulvl cmp_univ gcgi gcci pb napp he hle hs hspb
    hgl hglpb hcase t' ht ht'.
  all: destruct t' ; nodec.
  all: move: ht => /= ; (repeat move => /andP [?]) ; move => ht.
  all: move: ht' => /= ; (repeat move => /andP [?]) ; move => ht'.
  all: cbn - [eqb]; eqspecs;
    try solve [ ih => //; constructor; constructor; assumption ].
  all: try solve [ match goal with |- context [eqb_binder_annot ?na ?na'] =>
        destruct (eqb_annot_reflect na na'); ih => //=; constructor;
        constructor; assumption end ].

  - eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    eapply All_reflect_reflect_All2. 2: now apply forallb_All.
    apply forallb_All in ht. eapply All_mix in X; tea. eapply All_impl; tea.
    cbn. intros x [hx ih] y hy. eapply ih; eauto.
  - equspec cmps pb hspb.
    constructor. constructor. assumption.
  - eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    apply reflect_reflectT. eapply reflect_cmp_ulvl_instance; eauto.
  - eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    apply reflect_reflectT. now eapply hglpb.
  - eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    apply reflect_reflectT. now eapply hglpb.

  - (* The stored contexts are compared at their instances. *)
    have hctxs : forall u u' Γ Δ,
      onctx (fun t => forall (pl pr : UnivLvl.t -> bool) cmpu cmps cmp_ulvl
        cmp_univ gcgi gcci pb napp,
        (forall u u', pl u -> pr u' ->
          reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
        (forall u u', pl u -> pr u' ->
          reflect (cmp_ulvl pb u u') (cmpu pb u u')) ->
        (forall s s', pl (ulvl s) -> pr (ulvl s') ->
          reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
        (forall s s', pl (ulvl s) -> pr (ulvl s') ->
          reflect (cmp_univ pb s s') (cmps pb s s')) ->
        (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
          reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui')
            (gcgi Conv gr napp ui ui')) ->
        (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
          reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui')
            (gcgi pb gr napp ui ui')) ->
        (forall ci ui ui', forallb pl ui -> forallb pr ui' ->
          reflect (cmp_case_instance Σ cmp_ulvl ci ui ui') (gcci ci ui ui')) ->
        forall t', on_ulvls pl q t -> on_ulvls pr q t' ->
        reflectT (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t')
          (eqb_term_upto_univ_napp cmpu cmps gcgi gcci pb napp t t')) Γ ->
      test_context (fun t => q #|u| t &&
        on_ulvls (fun l => pl l@[u]) q t) Γ ->
      test_context (fun t => q #|u'| t &&
        on_ulvls (fun l => pr l@[u']) q t) Δ ->
      reflectT (eq_context_gen (fun _ =>
          eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0) Conv
          Γ@[u] Δ@[u'])
        (eqb_context_gen (fun _ => eqb_term_upto_univ_napp
          (inst_cmpu cmpu u u') (inst_cmps cmps u u')
          (inst_gen_compare_global_instance gcgi u u')
          (inst_gen_compare_case_instance gcci u u') Conv 0) Conv Γ Δ).
    { intros u u' Γ Δ onΓ hΓ hΔ.
      eapply reflectT_change_left.
      { split; apply eq_context_gen_eq_term_inst. }
      eapply reflect_eqb_context_gen; tea.
      eapply All_impl; tea. intros d [hb hty].
      have hgen : forall t, (forall (pl pr : UnivLvl.t -> bool) cmpu cmps
        cmp_ulvl cmp_univ gcgi gcci pb napp,
        (forall u u', pl u -> pr u' ->
          reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
        (forall u u', pl u -> pr u' ->
          reflect (cmp_ulvl pb u u') (cmpu pb u u')) ->
        (forall s s', pl (ulvl s) -> pr (ulvl s') ->
          reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
        (forall s s', pl (ulvl s) -> pr (ulvl s') ->
          reflect (cmp_univ pb s s') (cmps pb s s')) ->
        (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
          reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui')
            (gcgi Conv gr napp ui ui')) ->
        (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
          reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui')
            (gcgi pb gr napp ui ui')) ->
        (forall ci ui ui', forallb pl ui -> forallb pr ui' ->
          reflect (cmp_case_instance Σ cmp_ulvl ci ui ui') (gcci ci ui ui')) ->
        forall t', on_ulvls pl q t -> on_ulvls pr q t' ->
        reflectT (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t')
          (eqb_term_upto_univ_napp cmpu cmps gcgi gcci pb napp t t')) ->
        forall t', q #|u| t && on_ulvls (fun l => pl l@[u]) q t ->
        q #|u'| t' && on_ulvls (fun l => pr l@[u']) q t' ->
        reflectT (eq_term_upto_univ_napp Σ (inst_cmp_ulvl cmp_ulvl u u')
          (inst_cmp_univ cmp_univ u u') Conv 0 t t')
          (eqb_term_upto_univ_napp (inst_cmpu cmpu u u')
          (inst_cmps cmps u u') (inst_gen_compare_global_instance gcgi u u')
          (inst_gen_compare_case_instance gcci u u') Conv 0 t t').
      { intros t0 ih t'0 h1 h2.
        move/andP: h1 => [_ h1]; move/andP: h2 => [_ h2].
        eapply ih; tea.
        all: try (intros ?? h h'; exact (he _ _ h h')).
        all: try (intros s s' h h'; exact (hs s@[u] s'@[u'] h h')).
        all: try (intros gr na ui ui' hi hi';
          have r := hgl gr na ui@[u] ui'@[u']
            (eq_ind _ is_true hi _ (eq_sym (forallb_subst_instance _ _ _)))
            (eq_ind _ is_true hi' _ (eq_sym (forallb_subst_instance _ _ _)));
          eapply equivP; [exact r|]; apply cmp_global_instance_inst).
        all: (intros ci ui ui' hi hi';
          have r := hcase ci ui@[u] ui'@[u']
            (eq_ind _ is_true hi _ (eq_sym (forallb_subst_instance _ _ _)))
            (eq_ind _ is_true hi' _ (eq_sym (forallb_subst_instance _ _ _)));
          eapply equivP; [exact r|]; apply cmp_case_instance_inst). }
      split.
      { destruct (decl_body d); cbn in *; [|exact tt]. now apply hgen. }
      now apply hgen. }
    rewrite andb_true_l.
    eapply (reflectT_change_left5
      (eq_predicate (fun t t' => Σ ⊢ t <==[Conv,0] t')
        (cmp_case_instance Σ cmp_ulvl indn) p p0)
      (Σ ⊢ t <==[Conv,0] t')
      (eq_branches (fun t t' => Σ ⊢ t <==[Conv,0] t') l brs)
      (eq_context_gen (fun _ => eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ
        Conv 0) Conv (pcontext p)@[puinst p] (pcontext p0)@[puinst p0])
      (All2 (fun br br' => eq_context_gen (fun _ =>
        eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0) Conv
        (bcontext br)@[puinst p] (bcontext br')@[puinst p0]) l brs)).
    { split; intros XE.
      1: destruct XE as [XE1 XE2 XE3 XE4 XE5]; eapply eq_Case; tea;
        split; tea.
      depelim XE.
      match goal with h : eq_case_contexts _ _ _ _ _ |- _ => destruct h end.
      now split. }
    + eapply reflectT_change_left4.
      { split; intros XE.
        1: destruct XE as [XE1 XE2 XE3 XE4]; repeat split;
          [apply XE1|apply XE2|apply XE3|apply XE4].
        now depelim XE. }
      * eapply All_reflect_reflect_All2.
        2: apply forallb_All; eassumption.
        eapply All_impl; [eapply All_mix;
          [exact X.1|eapply forallb_All; eassumption]|].
        intros x [ihx hx] y hy. eapply ihx; tea.
      * apply reflect_reflectT. now eapply hcase.
      * apply reflect_eq_context_upto_names.
      * eapply X.2.2; tea.
    + eapply IHt; tea.
    + eapply All_reflect_reflect_All2. 2: now apply forallb_All.
      eapply All_impl; [eapply All_mix; [exact X0|eapply forallb_All, ht]|].
      intros br [[_ ihb] htb] br' htb'. unfold test_branch in htb, htb'.
      move/andP: htb => [_ hb]; move/andP: htb' => [_ hb'].
      eapply (reflectT_change_left2
        (eq_context_upto_names (bcontext br) (bcontext br'))
        (Σ ⊢ bbody br <==[Conv,0] bbody br')).
      { split; intros XE. 1: destruct XE as [XE1 XE2]; split; tea.
        now destruct XE. }
      1: apply reflect_eq_context_upto_names. eapply ihb; tea.
    + eapply hctxs; [exact X.2.1|eassumption|eassumption].
    + eapply All_reflect_reflect_All2. 2: now apply forallb_All.
      eapply All_impl; [eapply All_mix; [exact X0|eapply forallb_All, ht]|].
      intros br [[onb _] htb] br' htb'. unfold test_branch in htb, htb'.
      move/andP: htb => [hc _]; move/andP: htb' => [hc' _].
      now eapply hctxs.

  - rewrite andb_true_l.
    eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    eapply All_reflect_reflect_All2. 2: now apply forallb_All.
    eapply All_impl; [eapply All_mix; [exact X|eapply forallb_All, ht]|].
    intros d [[iht ihb] hd] d' hd'.
    move/andP: hd => [hdt hdb]; move/andP: hd' => [hdt' hdb'].
    eapply reflectT_change_left4.
    { split; intros XE.
      1: destruct XE as [XE1 XE2 XE3 XE4]; repeat split;
        [apply XE1|apply XE2|apply XE3|apply XE4].
      now depelim XE. }
    + eapply iht; tea.
    + eapply ihb; tea.
    + apply reflect_reflectT, eqb_specT.
    + apply reflect_reflectT, eqb_annot_reflect.

  - rewrite andb_true_l.
    eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    eapply All_reflect_reflect_All2. 2: now apply forallb_All.
    eapply All_impl; [eapply All_mix; [exact X|eapply forallb_All, ht]|].
    intros d [[iht ihb] hd] d' hd'.
    move/andP: hd => [hdt hdb]; move/andP: hd' => [hdt' hdb'].
    eapply reflectT_change_left4.
    { split; intros XE.
      1: destruct XE as [XE1 XE2 XE3 XE4]; repeat split;
        [apply XE1|apply XE2|apply XE3|apply XE4].
      now depelim XE. }
    + eapply iht; tea.
    + eapply ihb; tea.
    + apply reflect_reflectT, eqb_specT.
    + apply reflect_reflectT, eqb_annot_reflect.

  - destruct p as [? []], prim as [? []];
    cbn in X, ht, ht';
    rewrite /eqb_prim_val /eqb_prim_model; cbn -[eqb]; try eqspecs;
    try repeat constructor.
    1-15:intros e; depelim e; try depelim o; intuition eauto.
    rtoProp. destruct X as (hty & hdef & harr).
    eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    eapply reflectT_change_left4.
    { split; intros XE.
      1: destruct XE as [XE1 XE2 XE3 XE4]; constructor;
        [apply XE1|apply XE3|apply XE4|apply XE2].
      now depelim XE. }
    3,4:  ih => //; constructor; assumption.
    + rewrite andb_true_r. eapply reflect_reflectT. eauto.
    + eapply All_reflect_reflect_All2. 2: now apply forallb_All.
      solve_all.
Qed.

Lemma eqb_term_upto_univ_impl Σ (pl pr : UnivLvl.t -> bool)
  (q : nat -> term -> bool) cmpu cmps cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat ->
    Instance.t -> Instance.t -> bool)
  (gen_compare_case_instance : case_info -> Instance.t -> Instance.t -> bool)
  pb napp :
  (forall u u', pl u -> pr u' ->
    reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
  (forall u u', pl u -> pr u' -> reflect (cmp_ulvl pb u u') (cmpu pb u u')) ->
  (forall s s', pl (ulvl s) -> pr (ulvl s') ->
    reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
  (forall s s', pl (ulvl s) -> pr (ulvl s') ->
    reflect (cmp_univ pb s s') (cmps pb s s')) ->
  (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
    reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui')
      (gen_compare_global_instance Conv gr napp ui ui')) ->
  (forall gr napp ui ui', forallb pl ui -> forallb pr ui' ->
    reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui')
      (gen_compare_global_instance pb gr napp ui ui')) ->
  (forall ci ui ui', forallb pl ui -> forallb pr ui' ->
    reflect (cmp_case_instance Σ cmp_ulvl ci ui ui')
      (gen_compare_case_instance ci ui ui')) ->
  forall t t', on_ulvls pl q t -> on_ulvls pr q t' ->
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance pb napp t t' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t'.
Proof.
  intros he hle hs hspb hgl hglpb hcase t t' ht ht'.
  eapply elimT, reflect_eq_term_upto_univ.
  all: eassumption.
Qed.

Definition compare_global_instance_proper lookup cmpu cmpu' :
  (forall pb u u', cmpu pb u u' = cmpu' pb u u') ->
  forall ref pb n l l',
      compare_global_instance lookup cmpu pb ref n l l' =
      compare_global_instance lookup cmpu' pb ref n l l'.
Proof.
  intros Hequ ref pb n l l'.
  apply eq_true_iff_eq. etransitivity.
  - symmetry. eapply reflect_iff.
    eapply reflect_cmp_global_instance' with (pl := xpredT) (pr := xpredT)
      (cmp_universe := cmpu); intros; eauto.
    1-2: apply idP.
    1-2: apply forallb_true.
  - eapply reflect_iff.
    eapply reflect_cmp_global_instance' with (pl := xpredT) (pr := xpredT);
      intros; eauto.
    3-4: apply forallb_true.
    1-2: rewrite Hequ; apply idP.
Defined.

Definition eqb_term_upto_univ_proper Σ cmpu cmpu' cmps cmps'
  (gen_compare_global_instance gen_compare_global_instance' : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  (gen_compare_case_instance gen_compare_case_instance' : case_info ->
    Instance.t -> Instance.t -> bool)
  pb napp (t u : term) :
  (forall pb u u', wf_ulvl Σ u -> wf_ulvl Σ u' -> cmpu pb u u' = cmpu' pb u u') ->
  (forall pb s s', wf_univ Σ s -> wf_univ Σ s' -> cmps pb s s' = cmps' pb s s') ->
  (forall ref pb n l l', compare_global_instance (lookup_env Σ) cmpu pb ref n l l' = gen_compare_global_instance pb ref n l l') ->
  (forall ref pb n l l', gen_compare_global_instance ref pb n l l' =
                          gen_compare_global_instance' ref pb n l l') ->
  (forall ci l l', compare_case_instance (lookup_env Σ) cmpu ci l l' =
    gen_compare_case_instance ci l l') ->
  (forall ci l l', gen_compare_case_instance ci l l' =
    gen_compare_case_instance' ci l l') ->
  wf_ulvls Σ t -> wf_ulvls Σ u ->
  eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
    gen_compare_case_instance pb napp t u =
  eqb_term_upto_univ_napp cmpu' cmps' gen_compare_global_instance'
    gen_compare_case_instance' pb napp t u.
Proof.
  intros Hequ Heqs Hcompare Hgen_compare Hcase Hgen_case Ht Hu.
  apply eq_true_iff_eq.
  eassert _ as X.
  2: split; [apply introT|apply elimT]; apply X.
  eapply reflectT_change_left.
  2: eapply reflect_eq_term_upto_univ with (Σ := Σ) (pl := wf_ulvlb Σ)
    (pr := wf_ulvlb Σ) (cmp_ulvl := cmpu) (cmp_univ := cmps).
  1: eassert _ as X; [eapply reflect_eq_term_upto_univ with (Σ := Σ)
    (pl := wf_ulvlb Σ) (pr := wf_ulvlb Σ) (cmp_ulvl := cmpu)
    (cmp_univ := cmps) | split; [apply introT|apply elimT]; eapply X].
  all: intros; eauto.
  1-4: apply idP.
  1-2: rewrite -Hcompare; eapply reflect_cmp_global_instance; intros; eauto using idP.
  1: rewrite -Hcase; eapply reflect_cmp_case_instance; intros;
    eauto using idP.
  1-2: rewrite Hequ; eauto using idP.
  1-4: now apply/wf_ulvlP.
  1-2: rewrite Heqs; eauto using idP.
  1-4: now apply/wf_univ_reflect.
  1-2: rewrite -Hgen_compare -Hcompare; eapply reflect_cmp_global_instance; intros; eauto using idP.
  rewrite -Hgen_case -Hcase; eapply reflect_cmp_case_instance; intros;
    eauto using idP.
Defined.


Lemma compare_global_instance_refl :
  forall Σ (cmpu : conv_pb -> UnivLvl.t -> UnivLvl.t -> bool) gr pb napp u,
    (forall u, cmpu Conv u u) ->
    (forall u, cmpu pb u u) ->
    compare_global_instance Σ cmpu pb gr napp u u.
Proof.
  intros Σ cmpu gr pb napp u cmpu_refl cmpu_refl'.
  rewrite /compare_global_instance.
  destruct global_variance_gen as [| |v].
  - apply All2_forallb2, All2_refl; auto.
  - apply eqb_refl.
  - apply orb_true_iff. right.
    apply All2_forallb2, All2_refl; auto.
Qed.

Lemma All_All2_diag {A} {P : A -> A -> Prop} {l} :
  All (fun x => P x x) l -> All2 P l l.
Proof.
  induction 1; constructor; auto.
Qed.

Lemma Forall_Forall2_diag {A} {P : A -> A -> Prop} {l} :
  Forall (fun x => P x x) l -> Forall2 P l l.
Proof.
  induction 1; constructor; auto.
Qed.

Lemma cmp_ulvl_instance_refl_wf Σ (cmp_ulvl : UnivLvl.t -> UnivLvl.t -> Prop) l :
  (forall u, wf_ulvl Σ u -> cmp_ulvl u u) ->
  forallb (wf_ulvlb Σ) l  ->
  cmp_ulvl_instance cmp_ulvl l l.
Proof.
  intros rRE Hl.
  unfold cmp_ulvl_instance. solve_all.
  eapply All_All2; tea. intros. apply rRE.
  now apply/wf_ulvlP.
Qed.

Lemma cmp_global_instance_refl_wf Σ (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop) gr pb napp l :
  (forall u, wf_ulvl Σ u -> cmp_ulvl Conv u u) ->
  forallb (wf_ulvlb Σ) l  ->
  cmp_global_instance Σ cmp_ulvl pb gr napp l l.
Proof.
  intros rRE Hl.
  rewrite /cmp_global_instance_gen.
  destruct global_variance_gen as [| |v] => //=. 2: left. all: now eapply cmp_ulvl_instance_refl_wf.
Qed.

Lemma cmp_case_instance_refl_wf Σ
  (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop) ci l :
  (forall u, wf_ulvl Σ u -> cmp_ulvl Conv u u) ->
  forallb (wf_ulvlb Σ) l  ->
  cmp_case_instance Σ cmp_ulvl ci l l.
Proof.
  intros rRE Hl.
  rewrite /cmp_case_instance_gen.
  destruct ind_full_variance_gen as [| |v] => //=. 2: left.
  all: now eapply cmp_ulvl_instance_refl_wf.
Qed.

Lemma cmp_ulvl_instance_refl_on (P : UnivLvl.t -> bool)
  (cmp_ulvl : UnivLvl.t -> UnivLvl.t -> Prop) l :
  (forall u, P u -> cmp_ulvl u u) -> forallb P l ->
  cmp_ulvl_instance cmp_ulvl l l.
Proof.
  intros hP hl. unfold cmp_ulvl_instance. solve_all.
Qed.

Lemma cmp_opt_variance_refl_on (P : UnivLvl.t -> bool)
  (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop) pb v l :
  (forall u, P u -> cmp_ulvl Conv u u) -> forallb P l ->
  cmp_opt_variance cmp_ulvl pb v l l.
Proof.
  intros hP hl. destruct v as [| |v] => //=. 2: left.
  all: now eapply cmp_ulvl_instance_refl_on.
Qed.

Lemma eq_context_gen_refl_on (R : term -> term -> Type) (P : term -> bool)
  Γ :
  onctx (fun t => P t -> R t t) Γ -> test_context P Γ ->
  eq_context_gen (fun _ => R) Conv Γ Γ.
Proof.
  induction 1 as [|d Γ [hb ht] onΓ IH]; cbn; [constructor|].
  move/andP => [hΓ hd]. constructor; auto.
  move: hd hb ht; rewrite /test_decl.
  destruct d as [na [b|] ty]; cbn.
  - move/andP => [hb' ht'] hb ht. constructor; auto.
  - intros ht' _ ht. constructor; auto.
Qed.

(** Reflexivity on terms whose levels satisfy [P]. It is stated for any [P]
    because the stored contexts of a match are compared at its instance:
    their levels satisfy [P] only once instantiated. *)
Definition eq_term_upto_univ_refl_on Σ (P : UnivLvl.t -> bool)
  (q : nat -> term -> bool) (cmp_ulvl : forall _ _ _, Prop)
  (cmp_univ : forall _ _ _, Prop) pb napp :
  (forall u, P u -> cmp_ulvl Conv u u) ->
  (forall s, P (ulvl s) -> cmp_univ Conv s s) ->
  (forall s, P (ulvl s) -> cmp_univ pb s s) ->
  forall t, on_ulvls P q t ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t.
Proof.
  intros hU hS hS' t wt.
  induction t in P, cmp_ulvl, cmp_univ, hU, hS, pb, napp, hS', wt |- *
    using term_forall_list_ind.
  all: repeat (cbn in wt; apply andb_and in wt as [? wt]).
  all: try constructor. all: eauto.
  - apply forallb_All in wt; eapply All_mix in wt; try exact X;
    eapply All_All2 ; try exact wt; intros ? [? ?]; eauto.
  - eapply cmp_ulvl_instance_refl_on; eauto.
  - eapply cmp_opt_variance_refl_on; eauto.
  - eapply cmp_opt_variance_refl_on; eauto.
  - destruct X as [? [? ?]].
    unfold eq_predicate. repeat split; eauto.
    + solve_all. eapply All_All2; tea. solve_all.
    + eapply cmp_opt_variance_refl_on; eauto.
    + reflexivity.
  - solve_all.
    eapply All_All2; tea. solve_all.
    unfold test_branch in *. rtoProp.
    split. 1: reflexivity.
    eapply b0; tea.
  - have hinst : forall Γ, onctx (fun t => forall (P : UnivLvl.t -> bool)
        (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop)
        (cmp_univ : conv_pb -> Universe.t -> Universe.t -> Prop) pb napp,
        (forall u, P u -> cmp_ulvl Conv u u) ->
        (forall s, P (ulvl s) -> cmp_univ Conv s s) ->
        (forall s, P (ulvl s) -> cmp_univ pb s s) ->
        on_ulvls P q t ->
        eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t) Γ ->
      test_context (fun t => q #|puinst p| t &&
        on_ulvls (fun l => P l@[puinst p]) q t) Γ ->
      eq_context_gen (fun _ => eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ
        Conv 0) Conv Γ@[puinst p] Γ@[puinst p].
    { intros Γ onΓ hΓ.
      eapply eq_context_gen_eq_term_inst.
      eapply eq_context_gen_refl_on; [|exact hΓ].
      eapply All_impl; [exact onΓ|]. intros d [hb ht].
      have hgen : forall t, (forall (P : UnivLvl.t -> bool)
        (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop)
        (cmp_univ : conv_pb -> Universe.t -> Universe.t -> Prop) pb napp,
        (forall u, P u -> cmp_ulvl Conv u u) ->
        (forall s, P (ulvl s) -> cmp_univ Conv s s) ->
        (forall s, P (ulvl s) -> cmp_univ pb s s) ->
        on_ulvls P q t ->
        eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t) ->
        q #|puinst p| t && on_ulvls (fun l => P l@[puinst p]) q t ->
        eq_term_upto_univ_napp Σ (inst_cmp_ulvl cmp_ulvl (puinst p)
          (puinst p)) (inst_cmp_univ cmp_univ (puinst p) (puinst p))
          Conv 0 t t.
      { intros t0 ih; move/andP => [_ h]. eapply ih; tea.
        - intros ? hl; exact (hU _ hl).
        - intros s hs; exact (hS s@[puinst p] hs).
        - intros s hs; exact (hS s@[puinst p] hs). }
      split.
      { destruct (decl_body d); cbn in *; [|exact tt]. now apply hgen. }
      now apply hgen. }
    split.
    + eapply hinst; [exact X.2.1|eassumption].
    + apply forallb_All in wt. eapply All_mix in wt; [|exact X0].
      eapply All_All2; [exact wt|]. intros br [[onb _] htb].
      unfold test_branch in htb; move/andP: htb => [hc _].
      now eapply hinst.
  - eapply forallb_All in wt; eapply All_mix in X; try apply wt; clear wt.
    eapply All_All2; eauto; simpl; intuition eauto;
    apply andb_and in a as [? ?]; eauto.
  - eapply forallb_All in wt; eapply All_mix in X; try apply wt; clear wt.
    eapply All_All2; eauto; simpl; intuition eauto;
    apply andb_and in a as [? ?]; eauto.
  - destruct p as [? []]; cbn -[UnivLvl.of_level] in X, wt; rtoProp;
    intuition eauto; constructor; eauto.
    + solve_all. eapply All_All2; eauto; simpl; intuition eauto.
Defined.

Definition eq_term_upto_univ_refl_wf Σ (cmp_ulvl : forall _ _ _, Prop)
  (cmp_univ : forall _ _ _, Prop) pb napp :
  (forall u, wf_ulvl Σ u -> cmp_ulvl Conv u u) ->
  (forall s, wf_univ Σ s -> cmp_univ Conv s s) ->
  (forall s, wf_univ Σ s -> cmp_univ pb s s) ->
  forall t, wf_ulvls Σ t ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t.
Proof.
  intros hU hS hS' t wt.
  eapply eq_term_upto_univ_refl_on; tea.
  - intros u hu; apply hU; now apply/wf_ulvlP.
  - intros s hs; apply hS; now apply/wf_univ_reflect.
  - intros s hs; apply hS'; now apply/wf_univ_reflect.
Defined.

Lemma eqb_term_upto_univ_refl Σ (cmpu : forall _ _ _, bool)
    (cmps : forall _ _ _, bool) gen_compare_global_instance
    gen_compare_case_instance pb napp t :
    (forall u, wf_ulvl Σ u -> cmpu Conv u u) ->
    (forall s, wf_univ Σ s -> cmps Conv s s) ->
    (forall s, wf_univ Σ s -> cmps pb s s) ->
    (forall gr napp ui ui', forallb (wf_ulvlb Σ) ui -> forallb (wf_ulvlb Σ) ui' -> reflect (cmp_global_instance Σ cmpu Conv gr napp ui ui') (gen_compare_global_instance Conv gr napp ui ui')) ->
    (forall gr napp ui ui', forallb (wf_ulvlb Σ) ui -> forallb (wf_ulvlb Σ) ui' -> reflect (cmp_global_instance Σ cmpu pb gr napp ui ui') (gen_compare_global_instance pb gr napp ui ui')) ->
    (forall ci ui ui', forallb (wf_ulvlb Σ) ui ->
      forallb (wf_ulvlb Σ) ui' ->
      reflect (cmp_case_instance Σ cmpu ci ui ui')
        (gen_compare_case_instance ci ui ui')) ->
    wf_ulvls Σ t ->
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
      gen_compare_case_instance pb napp t t.
Proof.
  intros eqb_refl leqb_refl eqRe Hglobal Hglobal' Hcase Ht.
  eapply introT.
  2: eapply eq_term_upto_univ_refl_wf; eauto.
  1: eapply reflect_eq_term_upto_univ with (pl := wf_ulvlb Σ)
    (pr := wf_ulvlb Σ) (cmp_ulvl := cmpu) (cmp_univ := cmps); eauto.
  1-4: intros; apply idP.
  all: cbn; tas.
Qed.


Definition eqb_ctx_upto cmpu cmps gen_compare_global_instance
  gen_compare_case_instance pb : context -> context -> bool :=
  eqb_context_gen (fun pb => eqb_term_upto_univ cmpu cmps
    gen_compare_global_instance gen_compare_case_instance pb) pb.

Lemma eqb_binder_annot_spec {A} na na' : eqb_binder_annot (A:=A) na na' -> eq_binder_annot (A:=A) na na'.
Proof. case: eqb_annot_reflect => //. Qed.

Section reflectContext.
  Context Σ (p : UnivLvl.t -> bool) (q : nat -> term -> bool) cmpu (cmps : conv_pb -> Universe.t -> Universe.t -> bool) cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  pb
  (hu : forall u u', p u -> p u' -> reflect (cmp_ulvl Conv u u') (cmpu Conv u u'))
  (hu' : forall u u', p u -> p u' -> reflect (cmp_ulvl pb u u') (cmpu pb u u'))
  (hs : forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ Conv s s') (cmps Conv s s'))
  (hs' : forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ pb s s') (cmps pb s s'))
  (hglobal : forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui') (gen_compare_global_instance Conv gr napp ui ui'))
  (hglobal' : forall gr napp ui ui', forallb p ui -> forallb p ui' ->
    reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui')
      (gen_compare_global_instance pb gr napp ui ui'))
  (gen_compare_case_instance : case_info -> Instance.t -> Instance.t -> bool)
  (hcase : forall ci ui ui', forallb p ui -> forallb p ui' ->
    reflect (cmp_case_instance Σ cmp_ulvl ci ui ui')
      (gen_compare_case_instance ci ui ui')).

  Lemma reflect_eqb_decl_gen :
    forall d d',
      on_decl_ulvls p q d ->
      on_decl_ulvls p q d' ->
      reflectT (compare_decls (fun pb => eq_term_upto_univ Σ cmp_ulvl cmp_univ pb) pb d d')
        (eqb_decl_gen (fun pb => eqb_term_upto_univ cmpu cmps
          gen_compare_global_instance gen_compare_case_instance pb) pb d d').
  Proof.
    unfold on_decl_ulvls, compare_decls.
    move => [na [b|] A] [na' [b'|] A'] /= ond ond'.
    2,3: constructor; intro X; depelim X.
    all: rtoProp.
    - eapply reflectT_change_left3. 1: { split; intros XE. 1: destruct XE as [XE1 XE2 XE3]; constructor; [apply XE1|apply XE2|apply XE3]. now depelim XE. }
      + apply reflect_reflectT, eqb_annot_reflect.
      + eapply reflect_eq_term_upto_univ; tea.
      + eapply reflect_eq_term_upto_univ; tea.
    - eapply reflectT_change_left2. 1: { split; intros XE. 1: destruct XE as [XE1 XE2]; constructor; [apply XE1|apply XE2]. now depelim XE. }
      + apply reflect_reflectT, eqb_annot_reflect.
      + eapply reflect_eq_term_upto_univ; tea.
  Qed.

  Lemma reflect_eqb_ctx_gen :
    forall Γ Δ,
      on_ctx_ulvls p q Γ ->
      on_ctx_ulvls p q Δ ->
      reflectT (eq_context_upto Σ cmp_ulvl cmp_univ pb Γ Δ)
        (eqb_ctx_upto cmpu cmps gen_compare_global_instance
          gen_compare_case_instance pb Γ Δ).
  Proof.
    intros.
    eapply reflectT_change_left. 1: { split; apply All2_fold_All2. }
    eapply All_reflect_reflect_All2. 2: apply forallb_All in H0; apply H0.
    apply forallb_All in H. solve_all.
    now apply reflect_eqb_decl_gen.
  Qed.
End reflectContext.

Definition eqb_ctx_gen_proper Σ cmpu cmpu' cmps cmps'
  (gen_compare_global_instance gen_compare_global_instance' : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  (gen_compare_case_instance gen_compare_case_instance' : case_info ->
    Instance.t -> Instance.t -> bool)
  pb :
  (forall pb u u', wf_ulvl Σ u -> wf_ulvl Σ u' -> cmpu pb u u' = cmpu' pb u u') ->
  (forall pb s s', wf_univ Σ s -> wf_univ Σ s' -> cmps pb s s' = cmps' pb s s') ->
  (forall ref pb n l l', compare_global_instance (lookup_env Σ) cmpu pb ref n l l' = gen_compare_global_instance pb ref n l l') ->
  (forall ref pb n l l', gen_compare_global_instance ref pb n l l' =
                          gen_compare_global_instance' ref pb n l l') ->
  (forall ci l l', compare_case_instance (lookup_env Σ) cmpu ci l l' =
    gen_compare_case_instance ci l l') ->
  (forall ci l l', gen_compare_case_instance ci l l' =
    gen_compare_case_instance' ci l l') ->
  forall Γ Δ,
    wf_ctx_ulvls Σ Γ -> wf_ctx_ulvls Σ Δ ->
    eqb_ctx_upto cmpu cmps gen_compare_global_instance
      gen_compare_case_instance pb Γ Δ =
    eqb_ctx_upto cmpu' cmps' gen_compare_global_instance'
      gen_compare_case_instance' pb Γ Δ.
Proof.
  intros hu hs hglob hglob' hcase hcase'.
  induction Γ; destruct Δ; simpl; eauto.
  intros HΓ HΔ. rtoProp; f_equal; eauto.
  destruct a as [na [b|] ty], c as [na' [b'|] ty']; cbnr.
  all: unfold wf_decl_ulvls, on_decl_ulvls in *; rtoProp; cbn in *.
  all: repeat apply (f_equal2 andb); cbnr.
  all: eapply eqb_term_upto_univ_proper; tea.
Defined.

(** Checking equality *)
(*
Lemma wf_gc_of_uctx {cf:checker_flags} {Σ : global_env} (HΣ : ∥ wf Σ ∥)
: ∑ uctx', push_uctx (global_uctx Σ) = Some uctx'.
Proof.
assert (consistent (global_uctx Σ).2) as HC.
{ sq; apply (wf_consistent _ HΣ). }
unfold gc_of_uctx; simpl in *.
apply gc_consistent_iff in HC.
destruct (gc_of_constraints (global_constraints Σ)).
- eexists; reflexivity.
- contradiction HC.
Defined. *)

Import UnivLoopChecking.UnivLoopChecking.

Lemma init_constraints_of_clean_uctx uctx : init_constraints_of_levels (uctx.1) =_ucset init_constraints_of_levels (clean_uctx uctx).1.
Proof.
  destruct uctx; cbn -[init_constraints_of_levels].
  intros cl.
  split.
  - move/init_constraints_of_levels_spec_inv => [l [hin heq]].
    eapply init_constraints_of_levels_spec; tea.
    apply LevelSet.remove_spec. split => //.
    destruct l; noconf heq; intros eq; congruence.
  - move/init_constraints_of_levels_spec_inv => [l [hin heq]].
    eapply init_constraints_of_levels_spec; tea.
    now apply LevelSet.remove_spec in hin as [].
Qed.

Lemma model_of_clean_uctx m uctx : model_of_uctx m (clean_uctx uctx) <-> model_of_uctx m uctx.
Proof.
  unfold model_of_uctx. cbn -[init_constraints_of_levels].
  rewrite [LevelSet.union (LevelSet.remove _ _) _]LevelSetProp.union_sym.
    rewrite -LevelSetProp.add_union_singleton levelset_add_remove LevelSetProp.add_union_singleton
      LevelSetProp.union_sym.
    rewrite -init_constraints_of_clean_uctx. reflexivity.
Qed.

Equations? graph_of_wf {cf:checker_flags} {Σ : global_env} (HΣ : ∥ wf Σ ∥) : ∑ G, model_of_uctx G (global_uctx Σ) :=
  graph_of_wf HΣ with inspect (push_uctx init_model (clean_uctx (global_uctx Σ))) :=
  | exist (Some u) hp := existT _ u _
  | exist None hp => False_rect _ _.
Proof.
  - apply push_uctx_init_model_sat in hp.
    now apply model_of_clean_uctx.
  - apply push_uctx_init_model_unsat in hp; tea.
    * destruct HΣ. apply hp.
      assert (consistent (global_uctx Σ).2) as HC.
      { sq; apply (wf_consistent _ X). }
      destruct HC as [v sat]. now exists v.
    * destruct HΣ. eapply wf_global_uctx_invariants. exact X.
Qed.

Equations? graph_of_wf_ext {cf:checker_flags} {Σ : global_env_ext} (HΣ : ∥ wf_ext Σ ∥) : ∑ G, model_of_uctx G (global_ext_uctx Σ) :=
  graph_of_wf_ext HΣ with inspect (push_uctx init_model (clean_uctx (global_ext_uctx Σ))) :=
  | exist (Some u) hp := existT _ u _
  | exist None hp => False_rect _ _.
Proof.
  - apply push_uctx_init_model_sat in hp.
    now apply model_of_clean_uctx.
  - apply push_uctx_init_model_unsat in hp; tea.
    * exfalso. destruct HΣ. apply hp.
      assert (consistent (global_ext_uctx Σ).2) as HC.
      { sq. now apply (wf_ext_consistent _ X). }
      destruct HC as [v sat]. now exists v.
    * destruct HΣ. eapply wf_ext_global_uctx_invariants. exact X.
Qed.

(* Lemma uctx'_eq {cf:checker_flags} {Σ} (wfΣ : ∥ wf_ext Σ ∥) :
  let G := graph_of_wf_ext wfΣ in
  (wf_ext_gc_of_uctx wfΣ).π1 = uctx' G.π1 (global_ext_uctx Σ) G.π2.
Proof.
  sq. Opaque gc_of_constraints.
  unfold wf_ext_gc_of_uctx, uctx'. destruct Σ. cbn.
  match goal with | |- (_ ?X).π1 = _ ?Y => set (prf := X) ; set (prf' := Y) end.
  clearbody prf prf'. cbn in *. revert prf prf'.
  set (G := graph_of_wf_ext _). destruct G as [G HG].
  unfold is_graph_of_uctx in *. cbn in *.
  Transparent gc_of_constraints.
  set (gc_of_constraints ((g, u):global_env_ext)) in *.
  now destruct o.
Qed. *)

Lemma valid_cstr_eq {cf : config.checker_flags} cstrs u v : valid_cstr cstrs (u, UnivConstraintType.ConstraintType.Eq, v) <-> eq_ulvl cstrs u v.
Proof.
  unfold valid_cstr, eq_ulvl.
  cbn; split.
  - destruct check_univs => //=.
    move=> val hval /val he; now depelim he.
  - destruct check_univs => //=.
    move=> val hval /val he; now constructor.
Qed.

Lemma valid_cstr_le {cf : config.checker_flags} cstrs u v : valid_cstr cstrs (u, UnivConstraintType.ConstraintType.Le, v) <-> leq_ulvl cstrs u v.
Proof.
  unfold valid_cstr, leq_ulvl.
  cbn; split.
  - destruct check_univs => //=.
    move=> val hval /val he; now depelim he.
  - destruct check_univs => //=.
    move=> val hval /val he; now constructor.
Qed.

Lemma wf_ulvl_declared {cf : checker_flags} Σ u :
  wf_ulvl Σ u ->
  levels_declared (clean_uctx (global_ext_uctx Σ)) u.
Proof.
  move=> wf l /wf.
  rewrite /expr_declared //= levelset_add_remove.
  destruct l; cbn. lsets.
Qed.

Lemma wf_ulvl_subset {cf : checker_flags} Σ u :
  wf_ulvl Σ u ->
  LevelSet.Subset (UnivLvl.levels u) (LevelSet.add Level.lzero (clean_uctx (global_ext_uctx Σ)).1).
Proof.
  move=> wf. now apply levels_declared_uctx, wf_ulvl_declared.
Qed.

Lemma wf_univ_declared {cf : checker_flags} Σ u :
  wf_univ Σ u ->
  levels_declared_univ (clean_uctx (global_ext_uctx Σ)) u.
Proof.
  destruct u; cbn => //.
  move/wf_ulvl_declared.
  move=> le hin le'. red.
  now apply le in le'.
Qed.

Lemma check_spec_clean uctx check : check_spec (clean_uctx uctx) check <-> check_spec uctx check.
Proof.
  split.
  - unfold check_spec.
    intros. apply H.
    rewrite /clean_uctx //=. red. destruct c as [[l d] r]. rewrite levelset_add_remove.
    apply H0.
  - unfold check_spec.
    intros. apply H.
    rewrite /clean_uctx //=. red. destruct c as [[l d] r]. cbn in H0. rewrite levelset_add_remove in H0.
    apply H0.
Qed.

Section EqualityDecGen.
  Context {cf : checker_flags}.
  Context (Σ : global_env_ext).
  Context (hΣ : ∥ wf_ext Σ ∥).

  Let uctx := global_ext_uctx Σ.

  Let G := (graph_of_wf_ext hΣ).π1.

  Let HG := (graph_of_wf_ext hΣ).π2.

  Lemma eq_ulvlP_gen checkb
    (check_correct : check_spec uctx checkb)
    u u' :
    wf_ulvl Σ u ->
    wf_ulvl Σ u' ->
    reflect (eq_ulvl Σ u u') (check_eqb_ulvl_gen checkb u u').
  Proof using hΣ.
    intros. destruct Σ as [Σ' φ].
    apply (equivP idP).
    rewrite -valid_cstr_eq.
     pose proof hΣ as hΣ' ; sq.
    eapply check_eqb_ulvl_spec_gen
         with (uctx := clean_uctx (global_ext_uctx (Σ', φ))) ; eauto.
    + now eapply wf_ext_global_uctx_invariants.
    + eapply model_of_clean_uctx. apply HG.
    + now apply check_spec_clean.
    + split; eapply wf_ulvl_subset; tea.
  Qed.

  Lemma leq_ulvlP_gen checkb
    (check_correct : check_spec uctx checkb)
    u u' :
    wf_ulvl Σ u ->
    wf_ulvl Σ u' ->
    reflect (leq_ulvl Σ u u') (check_leqb_ulvl_gen checkb u u').
  Proof using hΣ.
    intros. destruct Σ as [Σ' φ].
    apply (equivP idP).
    rewrite -valid_cstr_le.
     pose proof hΣ as hΣ' ; sq.
    eapply check_leqb_ulvl_spec_gen
         with (uctx := clean_uctx (global_ext_uctx (Σ', φ))) ; eauto.
    + now eapply wf_ext_global_uctx_invariants.
    + eapply model_of_clean_uctx. apply HG.
    + now apply check_spec_clean.
    + split; eapply wf_ulvl_subset; tea.
  Qed.

  Definition check_cmpb_ulvl_gen checkb :=
    (conv_pb_relb_gen (check_eqb_ulvl_gen checkb) (check_leqb_ulvl_gen checkb)).

  Lemma compare_ulvlP_gen checkb
    (check_correct : check_spec uctx checkb) pb u u' :
    wf_ulvl Σ u ->
    wf_ulvl Σ u' ->
    reflect (compare_ulvl Σ pb u u') (check_cmpb_ulvl_gen checkb pb u u').
  Proof.
    destruct pb.
    - now apply eq_ulvlP_gen.
    - now apply leq_ulvlP_gen.
  Qed.

  Lemma eq_univP_gen checkb
    (check_correct : check_spec uctx checkb)
    s s' :
    wf_univ Σ s ->
    wf_univ Σ s' ->
    reflect (eq_univ Σ s s') (check_eqb_univ_gen checkb s s').
  Proof using hΣ.
    apply check_spec_clean in check_correct.
    intros. destruct Σ as [Σ' φ].
    apply (equivP idP); split; sq.
    all: pose proof hΣ as hΣ' ; sq.
    - intros e.
      eapply check_eqb_univ_spec_gen
        with (uctx := clean_uctx (global_ext_uctx (Σ', φ))) in e ; eauto.
      + now eapply wf_ext_global_uctx_invariants.
      + eapply model_of_clean_uctx. apply HG.
      + now apply wf_univ_declared in H.
      + now apply wf_univ_declared in H0.
    - intros e.
      eapply check_eqb_univ_spec_gen
        with (uctx := clean_uctx (global_ext_uctx (Σ', φ))); eauto.
      + now eapply wf_ext_global_uctx_invariants.
      + eapply model_of_clean_uctx. apply HG.
      + now apply wf_univ_declared in H.
      + now apply wf_univ_declared in H0.
  Qed.

  Lemma leq_univP_gen checkb
    (check_correct : check_spec uctx checkb)
    s s' :
    wf_univ Σ s ->
    wf_univ Σ s' ->
    reflect (leq_univ Σ s s') (check_leqb_univ_gen checkb s s').
  Proof using hΣ.
    apply check_spec_clean in check_correct.
    intros. destruct Σ as [Σ' φ].
    apply (equivP idP); split; sq.
    all: pose proof hΣ as hΣ' ; sq.
    - intros e.
      eapply check_leqb_univ_spec_gen
        with (uctx := clean_uctx (global_ext_uctx (Σ', φ))) in e ; eauto.
      + now eapply wf_ext_global_uctx_invariants.
      + eapply model_of_clean_uctx. apply HG.
      + now apply wf_univ_declared in H.
      + now apply wf_univ_declared in H0.
    - intros e.
      eapply check_leqb_univ_spec_gen
        with (uctx := clean_uctx (global_ext_uctx (Σ', φ))); eauto.
      + now eapply wf_ext_global_uctx_invariants.
      + eapply model_of_clean_uctx. apply HG.
      + now apply wf_univ_declared in H.
      + now apply wf_univ_declared in H0.
  Qed.

  Definition check_cmpb_univ_gen checkb :=
    (conv_pb_relb_gen (check_eqb_univ_gen checkb) (check_leqb_univ_gen checkb)).

  Lemma compare_univP_gen checkb
    (check_correct : check_spec uctx checkb) pb s s' :
    wf_univ Σ s ->
    wf_univ Σ s' ->
    reflect (compare_univ Σ pb s s') (check_cmpb_univ_gen checkb pb s s').
  Proof.
    destruct pb.
    - now apply eq_univP_gen.
    - now apply leq_univP_gen.
  Qed.

  Definition eqb_ctx checkb :=
      eqb_ctx_upto (check_cmpb_ulvl_gen checkb) (check_cmpb_univ_gen checkb)
        (compare_global_instance (lookup_env Σ) (check_cmpb_ulvl_gen checkb))
        (compare_case_instance (lookup_env Σ) (check_cmpb_ulvl_gen checkb)).

  Definition eqb_termp_napp checkb :=
    eqb_term_upto_univ_napp (check_cmpb_ulvl_gen checkb) (check_cmpb_univ_gen checkb)
    (compare_global_instance (lookup_env Σ) (check_cmpb_ulvl_gen checkb))
    (compare_case_instance (lookup_env Σ) (check_cmpb_ulvl_gen checkb)).

  Lemma reflect_eqb_termp_napp pb checkb
    (check_correct : check_spec uctx checkb) napp t u :
    wf_ulvls Σ t ->
    wf_ulvls Σ u ->
    reflectT (eq_termp_napp Σ pb napp t u) (eqb_termp_napp checkb pb napp t u).
  Proof using hΣ.
    apply reflect_eq_term_upto_univ.
    - move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
      now apply compare_ulvlP_gen.
    - move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
      now apply compare_ulvlP_gen.
    - move => ? ? /wf_univ_reflect ? - /wf_univ_reflect ?.
      now apply compare_univP_gen.
    - move => ? ? /wf_univ_reflect ? - /wf_univ_reflect ?.
      now apply compare_univP_gen.
    - intros.
      eapply reflect_cmp_global_instance; eauto.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
    - intros.
      eapply reflect_cmp_global_instance; eauto.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
    - intros.
      eapply reflect_cmp_case_instance; eauto.
      move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
      now apply compare_ulvlP_gen.
  Qed.

  Lemma eqb_termp_napp_spec pb checkb
  (check_correct : check_spec uctx checkb) napp t u :
    wf_ulvls Σ t ->
    wf_ulvls Σ u ->
    eqb_termp_napp checkb pb napp t u ->
    eq_termp_napp Σ pb napp t u.
  Proof using hΣ.
    intros.
    eapply elimT. 1: apply reflect_eqb_termp_napp.
    all: eassumption.
  Qed.

  Definition eqb_termp pb leq := (eqb_termp_napp leq pb 0).
  Definition eqb_term := (eqb_termp Conv).
  Definition leqb_term := (eqb_termp Cumul).

  Lemma eqb_term_spec checkb
    (check_correct : check_spec uctx checkb) t u :
    wf_ulvls Σ t -> wf_ulvls Σ u ->
    eqb_term checkb t u ->
    eq_term Σ Σ t u.
  Proof using hΣ.
    intros.
    eapply (eqb_termp_napp_spec Conv) ; tea.
  Qed.

  Lemma leqb_term_spec checkb
    (check_correct : check_spec uctx checkb)
    t u :
    wf_ulvls Σ t -> wf_ulvls Σ u ->
    leqb_term checkb t u ->
    leq_term Σ Σ t u.
  Proof using hΣ.
    intros.
    eapply (eqb_termp_napp_spec Cumul) ; tea.
  Qed.

  Lemma reflect_leq_term checkb
    (check_correct : check_spec uctx checkb) t u :
    wf_ulvls Σ t ->
    wf_ulvls Σ u ->
    reflectT (leq_term Σ Σ t u) (leqb_term checkb t u).
  Proof using hΣ.
    intros.
    now eapply (reflect_eqb_termp_napp Cumul).
  Qed.

  Notation eq_term Σ t u := (eq_term Σ Σ t u).

  Lemma reflect_eq_term checkb
  (check_correct : check_spec uctx checkb) t u :
    wf_ulvls Σ t ->
    wf_ulvls Σ u ->
    reflectT (eq_term Σ t u) (eqb_term checkb t u).
  Proof using hΣ.
    intros.
    now eapply (reflect_eqb_termp_napp Conv).
  Qed.

  Lemma eqb_term_refl checkb
  (check_correct : check_spec uctx checkb) :
    forall t, wf_ulvls Σ t -> eqb_term checkb t t.
  Proof using hΣ.
    intro t. eapply eqb_term_upto_univ_refl.
    4-6: intros; first [eapply reflect_cmp_global_instance|
      eapply reflect_cmp_case_instance]; tea; intros; cbnr; try apply idP.
    - intros. cbn. unfold check_eqb_ulvl_gen; toProp; left. toProp. right. apply eqb_refl.
    - intros. eapply check_eqb_univ_refl_gen; eauto.
    - intros. eapply check_eqb_univ_refl_gen; eauto.
  Qed.

  Lemma eqb_ctx_spec checkb
  (check_correct : check_spec uctx checkb) :
    forall pb Γ Δ,
      wf_ctx_ulvls Σ Γ ->
      wf_ctx_ulvls Σ Δ ->
      eqb_ctx checkb pb Γ Δ ->
      eq_context_upto Σ (compare_ulvl Σ) (compare_univ Σ) pb Γ Δ.
  Proof using hΣ.
    intros pb Γ Δ hΓ hΔ h. eapply elimT.
    1: eapply reflect_eqb_ctx_gen; eauto. 8: tea.
    - move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
      now apply compare_ulvlP_gen.
    - move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
      now apply compare_ulvlP_gen.
    - move => ? ? /wf_univ_reflect ? - /wf_univ_reflect ?.
      now apply compare_univP_gen.
    - move => ? ? /wf_univ_reflect ? - /wf_univ_reflect ?.
      now apply compare_univP_gen.
    - intros.
      eapply reflect_cmp_global_instance; eauto.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
    - intros.
      eapply reflect_cmp_global_instance; eauto.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
      + move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
        now apply compare_ulvlP_gen.
    - intros.
      eapply reflect_cmp_case_instance; eauto.
      move => ? ? /wf_ulvlP ? - /wf_ulvlP ?.
      now apply compare_ulvlP_gen.
  Qed.

  (*
  Definition eqb_opt_term leq (t u : option term) :=
    match t, u with
    | Some t, Some u => eqb_term leq t u
    | None, None => true
    | _, _ => false
    end.


  Lemma eqb_opt_term_spec t u
    : eqb_opt_term t u -> compare_opt_term Conv Σ (global_ext_constraints Σ) t u.
  Proof.
    destruct t, u; try discriminate; cbn => //.
    apply eqb_term_spec; tea.
  Qed.

  Definition eqb_decl (d d' : context_decl) :=
    eqb_binder_annot d.(decl_name) d'.(decl_name) &&
    eqb_opt_term d.(decl_body) d'.(decl_body) && eqb_term d.(decl_type) d'.(decl_type).

  Lemma eqb_decl_spec d d'
    : eqb_decl d d' -> eq_decl Σ (global_ext_constraints Σ) d d'.
  Proof.
    unfold eqb_decl, eq_decl.
    intro H. rtoProp. apply eqb_opt_term_spec in H1.
    eapply eqb_term_spec in H0; tea.
    eapply eqb_binder_annot_spec in H.
    destruct d as [na [b|] ty], d' as [na' [b'|] ty']; simpl in * => //;
    repeat constructor; eauto.
  Qed.

  Definition eqb_context (Γ Δ : context) := forallb2 eqb_decl Γ Δ.

  Lemma eqb_context_spec Γ Δ
    : eqb_context Γ Δ -> eq_context Σ (global_ext_constraints Σ) Γ Δ.
  Proof.
    unfold eqb_context, eq_context.
    intro HH. apply forallb2_All2 in HH.
    eapply All2_fold_All2.
    eapply All2_impl; try eassumption.
    cbn. apply eqb_decl_spec.
  Qed. *)



End EqualityDecGen.
