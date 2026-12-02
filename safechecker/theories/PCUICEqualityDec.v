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

(** [eqb_term_upto_univ_napp_inst u1 u2 t t'] compares [t@[u1]] with
    [t'@[u2]], recursing on the uninstantiated terms. The instantiated
    contexts stored in a case are compared with it: they are not subterms
    of the case, but the uninstantiated ones are. *)
Fixpoint eqb_term_upto_univ_napp_inst
  (cmpu : conv_pb -> UnivLvl.t -> UnivLvl.t -> bool)
  (cmps : conv_pb -> Universe.t -> Universe.t -> bool)
  (gen_compare_global_instance : conv_pb -> global_reference -> nat ->
    Instance.t -> Instance.t -> bool)
  (u1 u2 : Instance.t) pb napp (u v : term) : bool :=
  match u, v with
  | tRel n, tRel m =>
    eqb n m

  | tEvar e args, tEvar e' args' =>
    eqb e e' &&
    forallb2 (eqb_term_upto_univ_napp_inst cmpu cmps
      gen_compare_global_instance u1 u2 Conv 0) args args'

  | tVar id, tVar id' =>
    eqb id id'

  | tUniv u, tUniv u' =>
    cmps pb (subst_instance_univ u1 u) (subst_instance_univ u2 u')

  | tApp u v, tApp u' v' =>
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 pb (S napp) u u' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 v v'

  | tConst c u, tConst c' u' =>
    eqb c c' &&
    compare_ulvl_instance (cmpu Conv)
      (subst_instance_instance u1 u) (subst_instance_instance u2 u')

  | tInd i u, tInd i' u' =>
    eqb i i' &&
    gen_compare_global_instance pb (IndRef i) napp
      (subst_instance_instance u1 u) (subst_instance_instance u2 u')

  | tConstruct i k u, tConstruct i' k' u' =>
    eqb i i' &&
    eqb k k' &&
    gen_compare_global_instance pb (ConstructRef i k) napp
      (subst_instance_instance u1 u) (subst_instance_instance u2 u')

  | tLambda na A t, tLambda na' A' t' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 A A' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 t t'

  | tProd na A B, tProd na' A' B' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 A A' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 pb 0 B B'

  | tLetIn na B b u, tLetIn na' B' b' u' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 B B' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 b b' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 u u'

  | tCase indp p c brs, tCase indp' p' c' brs' =>
    let w := subst_instance_instance u1 p.(puinst) in
    let w' := subst_instance_instance u2 p'.(puinst) in
    eqb indp indp' &&
    eqb_predicate_gen
      (fun i i' => gen_compare_global_instance Conv (IndRef indp.(ci_ind))
        (case_napp indp p)
        (subst_instance_instance u1 i) (subst_instance_instance u2 i'))
      eqb_decl_upto_names
      (eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
        u1 u2 Conv 0) p p' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 c c' &&
    forallb2 (fun x y =>
      forallb2
        eqb_decl_upto_names x.(bcontext) y.(bcontext) &&
      eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
        u1 u2 Conv 0 (bbody x) (bbody y)
    ) brs brs' &&
    eqb_context_gen (fun pb => eqb_term_upto_univ_napp_inst cmpu cmps
      gen_compare_global_instance w w' pb 0) Conv
      p.(pcontext) p'.(pcontext) &&
    forallb2 (fun x y =>
      eqb_context_gen (fun pb => eqb_term_upto_univ_napp_inst cmpu cmps
        gen_compare_global_instance w w' pb 0) Conv
        x.(bcontext) y.(bcontext)) brs brs'

  | tProj p c, tProj p' c' =>
    eqb p p' &&
    eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
      u1 u2 Conv 0 c c'

  | tFix mfix idx, tFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
        u1 u2 Conv 0 x.(dtype) y.(dtype) &&
      eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
        u1 u2 Conv 0 x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb_binder_annot x.(dname) y.(dname)
    ) mfix mfix'

  | tCoFix mfix idx, tCoFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
        u1 u2 Conv 0 x.(dtype) y.(dtype) &&
      eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
        u1 u2 Conv 0 x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb_binder_annot x.(dname) y.(dname)
    ) mfix mfix'

  | tPrim p, tPrim p' => eqb_prim_val
    (equ := fun l l' => compare_ulvl_instance (cmpu Conv)
      [subst_instance_univ_lvl u1 l] [subst_instance_univ_lvl u2 l'])
    (req := eqb_term_upto_univ_napp_inst cmpu cmps
      gen_compare_global_instance u1 u2 Conv 0) p p'

  | _, _ => false
  end.

(** Comparison of the instantiated contexts stored in a case, as required
    by [eq_case_ctxs]. *)
Definition eqb_case_ctxs cmpu cmps gen_compare_global_instance
  (p p' : predicate term) (brs brs' : list (branch term)) :=
  eqb_context_gen (fun pb => eqb_term_upto_univ_napp_inst cmpu cmps
    gen_compare_global_instance p.(puinst) p'.(puinst) pb 0) Conv
    p.(pcontext) p'.(pcontext) &&
  forallb2 (fun x y =>
    eqb_context_gen (fun pb => eqb_term_upto_univ_napp_inst cmpu cmps
      gen_compare_global_instance p.(puinst) p'.(puinst) pb 0) Conv
      x.(bcontext) y.(bcontext)) brs brs'.

Fixpoint eqb_term_upto_univ_napp
  (cmpu : conv_pb -> UnivLvl.t -> UnivLvl.t -> bool)
  (cmps : conv_pb -> Universe.t -> Universe.t -> bool)
  (gen_compare_global_instance : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  pb napp (u v : term) : bool :=
  match u, v with
  | tRel n, tRel m =>
    eqb n m

  | tEvar e args, tEvar e' args' =>
    eqb e e' &&
    forallb2 (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0) args args'

  | tVar id, tVar id' =>
    eqb id id'

  | tUniv u, tUniv u' =>
    cmps pb u u'

  | tApp u v, tApp u' v' =>
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb (S napp) u u' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 v v'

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
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 A A' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 t t'

  | tProd na A B, tProd na' A' B' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 A A' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb 0 B B'

  | tLetIn na B b u, tLetIn na' B' b' u' =>
    eqb_binder_annot na na' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 B B' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 b b' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 u u'

  | tCase indp p c brs, tCase indp' p' c' brs' =>
    eqb indp indp' &&
    eqb_predicate_gen
      (gen_compare_global_instance Conv (IndRef indp.(ci_ind))
        (case_napp indp p))
      eqb_decl_upto_names
      (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0) p p' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 c c' &&
    forallb2 (fun x y =>
      forallb2
        eqb_decl_upto_names x.(bcontext) y.(bcontext) &&
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 (bbody x) (bbody y)
    ) brs brs' &&
    eqb_case_ctxs cmpu cmps gen_compare_global_instance p p' brs brs'

  | tProj p c, tProj p' c' =>
    eqb p p' &&
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 c c'

  | tFix mfix idx, tFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 x.(dtype) y.(dtype) &&
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb_binder_annot x.(dname) y.(dname)
    ) mfix mfix'

  | tCoFix mfix idx, tCoFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 x.(dtype) y.(dtype) &&
      eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0 x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb_binder_annot x.(dname) y.(dname)
    ) mfix mfix'

  | tPrim p, tPrim p' => eqb_prim_val (equ := fun l l' => compare_ulvl_instance (cmpu Conv) [l] [l'])
    (req := eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance Conv 0) p p'

  | _, _ => false
  end.

Notation eqb_term_upto_univ cmpu cmps gen_compare_global_instance pb :=
  (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb 0).

Lemma forallb2_ext_All {A B} (P : A -> Type) (f g : A -> B -> bool) l l' :
  All P l -> (forall x y, P x -> f x y = g x y) ->
  forallb2 f l l' = forallb2 g l l'.
Proof.
  intros a h. induction a in l' |- *; destruct l'; cbn; auto.
  now rewrite h // IHa.
Qed.

Lemma eqb_term_upto_univ_napp_inst_spec cmpu cmps gen_compare_global_instance
  u1 u2 pb napp t t' :
  eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
    u1 u2 pb napp t t' =
  eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb napp
    t@[u1] t'@[u2].
Proof.
  induction t using term_forall_list_ind in pb, napp, t' |- *;
    destruct t'; cbn; try reflexivity.
  all: rewrite ?forallb2_map; try solve [
    rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 //; f_equal;
    eapply forallb2_ext_All; tea; cbn; intros ?? h; rewrite ?h //;
    destruct h as [h1 h2]; now rewrite h1 h2 ].
  - unfold eqb_predicate_gen, eqb_case_ctxs; cbn. rewrite !forallb2_map /=.
    destruct X as (IHpars & IHctx & IHret). rewrite IHt IHret.
    erewrite (forallb2_ext_All _ (eqb_term_upto_univ_napp_inst cmpu cmps
      gen_compare_global_instance u1 u2 Conv 0));
      [| exact IHpars | intros ?? h; exact (h _ _ _)].
    erewrite (forallb2_ext_All _ (fun x y =>
      eqb_context_upto_names (bcontext x) (bcontext y) &&
      eqb_term_upto_univ_napp_inst cmpu cmps gen_compare_global_instance
        u1 u2 Conv 0 (bbody x) (bbody y)));
      [| exact X0 | intros ?? [_ h]; cbn; now rewrite h].
    rewrite !andb_assoc. reflexivity.
  - destruct p as [? []], prim as [? []]; cbn in X;
      simp eqb_prim_val mapu_prim; cbn; try reflexivity.
    simp eqb_prim_model; cbn. rewrite /eqb_array /mapu_array_model /=.
    destruct X as (hty & hdef & hval). rewrite hty hdef forallb2_map.
    erewrite (forallb2_ext_All _ (eqb_term_upto_univ_napp_inst cmpu cmps
      gen_compare_global_instance u1 u2 Conv 0));
      [| exact hval | intros ?? h; exact (h _ _ _)].
    reflexivity.
Qed.

(** The case-context check, on the instantiated contexts. *)
Lemma eqb_case_ctxs_spec cmpu cmps gen_compare_global_instance p p' brs brs' :
  eqb_case_ctxs cmpu cmps gen_compare_global_instance p p' brs brs' =
  eqb_context_gen (fun pb => eqb_term_upto_univ cmpu cmps
    gen_compare_global_instance pb) Conv
    (pcontext p)@[puinst p] (pcontext p')@[puinst p'] &&
  forallb2 (fun x y =>
    eqb_context_gen (fun pb => eqb_term_upto_univ cmpu cmps
      gen_compare_global_instance pb) Conv
      (bcontext x)@[puinst p] (bcontext y)@[puinst p']) brs brs'.
Proof.
  assert (hctx : forall u u' Γ Δ,
    eqb_context_gen (fun pb => eqb_term_upto_univ_napp_inst cmpu cmps
      gen_compare_global_instance u u' pb 0) Conv Γ Δ =
    eqb_context_gen (fun pb => eqb_term_upto_univ cmpu cmps
      gen_compare_global_instance pb) Conv Γ@[u] Δ@[u']).
  { intros u u' Γ Δ.
    rewrite /subst_instance /= /subst_instance_context /map_context
      forallb2_map.
    induction Γ in Δ |- *; destruct Δ; cbn; auto. rewrite IHΓ. f_equal.
    destruct a as [na [b|] ty], c as [na' [b'|] ty']; cbn;
      rewrite ?eqb_term_upto_univ_napp_inst_spec //. }
  unfold eqb_case_ctxs. rewrite hctx. f_equal.
  induction brs in brs' |- *; destruct brs'; cbn; auto.
  now rewrite hctx IHbrs.
Qed.

(** Validity of the universes of the instantiated contexts stored in the
    cases of a term, at every depth. [case_ctxs_valid_inst fu u t] is
    [case_ctxs_valid fu t@[u]], recursing on [t]. *)
Fixpoint case_ctxs_valid_inst (fu : UnivLvl.t -> bool) (u : Instance.t)
  (t : term) : bool :=
  match t with
  | tEvar _ args => forallb (case_ctxs_valid_inst fu u) args
  | tApp f a | tProd _ f a | tLambda _ f a =>
    case_ctxs_valid_inst fu u f && case_ctxs_valid_inst fu u a
  | tLetIn _ b ty b' =>
    [&& case_ctxs_valid_inst fu u b, case_ctxs_valid_inst fu u ty &
      case_ctxs_valid_inst fu u b']
  | tCase _ p c brs =>
    let w := subst_instance_instance u p.(puinst) in
    [&& forallb (case_ctxs_valid_inst fu u) p.(pparams),
      on_ctx_ulvls fu (fun _ _ => true) (pcontext p)@[w],
      test_context (case_ctxs_valid_inst fu w) p.(pcontext),
      case_ctxs_valid_inst fu u p.(preturn),
      case_ctxs_valid_inst fu u c &
      forallb (fun br =>
        [&& on_ctx_ulvls fu (fun _ _ => true) (bcontext br)@[w],
          test_context (case_ctxs_valid_inst fu w) br.(bcontext) &
          case_ctxs_valid_inst fu u br.(bbody)]) brs]
  | tProj _ c => case_ctxs_valid_inst fu u c
  | tFix mfix _ | tCoFix mfix _ =>
    forallb (fun d => case_ctxs_valid_inst fu u d.(dtype) &&
      case_ctxs_valid_inst fu u d.(dbody)) mfix
  | tPrim p => test_primu (fun _ => true) (case_ctxs_valid_inst fu u) p
  | _ => true
  end.

Fixpoint case_ctxs_valid (fu : UnivLvl.t -> bool) (t : term) : bool :=
  match t with
  | tEvar _ args => forallb (case_ctxs_valid fu) args
  | tApp f a | tProd _ f a | tLambda _ f a =>
    case_ctxs_valid fu f && case_ctxs_valid fu a
  | tLetIn _ b ty b' =>
    [&& case_ctxs_valid fu b, case_ctxs_valid fu ty & case_ctxs_valid fu b']
  | tCase _ p c brs =>
    [&& forallb (case_ctxs_valid fu) p.(pparams),
      on_ctx_ulvls fu (fun _ _ => true) (pcontext p)@[puinst p],
      test_context (case_ctxs_valid_inst fu (puinst p)) p.(pcontext),
      case_ctxs_valid fu p.(preturn),
      case_ctxs_valid fu c &
      forallb (fun br =>
        [&& on_ctx_ulvls fu (fun _ _ => true) (bcontext br)@[puinst p],
          test_context (case_ctxs_valid_inst fu (puinst p)) br.(bcontext) &
          case_ctxs_valid fu br.(bbody)]) brs]
  | tProj _ c => case_ctxs_valid fu c
  | tFix mfix _ | tCoFix mfix _ =>
    forallb (fun d => case_ctxs_valid fu d.(dtype) &&
      case_ctxs_valid fu d.(dbody)) mfix
  | tPrim p => test_primu (fun _ => true) (case_ctxs_valid fu) p
  | _ => true
  end.

Lemma forallb_ext_All {A} (P : A -> Type) (f g : A -> bool) l :
  All P l -> (forall x, P x -> f x = g x) -> forallb f l = forallb g l.
Proof. intros a h. induction a; cbn; auto. now rewrite h // IHa. Qed.

Lemma case_ctxs_valid_inst_spec fu u t :
  case_ctxs_valid_inst fu u t = case_ctxs_valid fu t@[u].
Proof.
  induction t using term_forall_list_ind; cbn; rewrite ?forallb_map;
    try solve [ rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 //; f_equal; solve_all ].
  - eapply forallb_ext_All; tea. now intros.
  - destruct X as (h1 & h2 & h3). rewrite IHt h3.
    rewrite (forallb_ext_All _ _ (fun x => case_ctxs_valid fu x@[u]) _ h1
      (fun x hx => hx)).
    rewrite /on_ctx_ulvls /subst_instance /= /subst_instance_context
      /map_context ?forallb_map.
    do 5 (apply (f_equal2 andb); [reflexivity|]).
    eapply forallb_ext_All; [exact X0|]. intros x [_ hb]. cbn.
    now rewrite hb.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. cbn. now rewrite h1 h2.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. cbn. now rewrite h1 h2.
  - rewrite test_primu_mapu. destruct p as [? []]; cbn in X |- *;
      simp test_primu; cbn; auto.
    destruct X as (hty & hdef & hval).
    rewrite hty hdef (forallb_ext_All _ _ (fun x => case_ctxs_valid fu x@[u])
      _ hval (fun x hx => hx)).
    reflexivity.
Qed.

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

Lemma reflect_cmp_ulvl_instance (p : UnivLvl.t -> bool) cmpu cmp_universe ui ui' :
  (forall u u', p u -> p u' -> reflect (cmp_universe u u') (cmpu u u')) ->
  forallb p ui ->
  forallb p ui' ->
  reflect (cmp_ulvl_instance cmp_universe ui ui') (compare_ulvl_instance cmpu ui ui').
Proof.
  intros he hui hui'.
  apply equiv_reflect; split.
  all: unfold cmp_ulvl_instance, compare_ulvl_instance in *.
  all: solve_all.
  - now apply/he.
  - now apply/he.
Qed.

Lemma reflect_cmp_ulvl_instance_variance (p : UnivLvl.t -> bool) cmpu cmp_universe pb v ui ui' :
  (forall u u', p u -> p u' -> reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', p u -> p u' -> reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  forallb p ui ->
  forallb p ui' ->
  reflect (cmp_ulvl_instance_variance cmp_universe pb v ui ui') (compare_ulvl_instance_variance cmpu pb v ui ui').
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

Lemma reflect_cmp_global_instance' lookup (p : UnivLvl.t -> bool) cmpu cmp_universe pb gr napp ui ui' :
  (forall u u', p u -> p u' -> reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', p u -> p u' -> reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  forallb p ui ->
  forallb p ui' ->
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

Lemma reflect_cmp_global_instance Σ lookup (p : UnivLvl.t -> bool) cmpu cmp_universe pb gr napp ui ui' :
  (forall u u', p u -> p u' -> reflect (cmp_universe Conv u u') (cmpu Conv u u')) ->
  (forall u u', p u -> p u' -> reflect (cmp_universe pb u u') (cmpu pb u u')) ->
  (forall kn, lookup_env Σ kn = lookup kn) ->
  forallb p ui ->
  forallb p ui' ->
  reflect (cmp_global_instance Σ cmp_universe pb gr napp ui ui')
    (compare_global_instance lookup cmpu pb gr napp ui ui').
Proof.
  intros he hleh hlookup hui hui'.
  pose proof (Hglobal := reflect_cmp_global_instance' lookup p
        cmpu cmp_universe pb gr napp ui ui' he hleh hui hui').
  rewrite /cmp_global_instance_gen /compare_global_instance /cmp_opt_variance.
  rewrite /global_variance_gen /lookup_constructor_gen /lookup_inductive_gen /lookup_minductive_gen.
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

Lemma on_ulvls_true (t : term) : on_ulvls xpredT (fun _ => xpredT) t.
Proof.
  induction t using term_forall_list_ind => //=.
  - now apply All_forallb.
  - now rewrite IHt1 IHt2.
  - now rewrite IHt1 IHt2.
  - now rewrite IHt1 IHt2 IHt3.
  - now rewrite IHt1 IHt2.
  - now apply forallb_true.
  - now apply forallb_true.
  - now apply forallb_true.
  - rewrite forallb_true IHt /=.
    destruct X as [? [? ->]].
    rewrite All_forallb //=.
    apply/andP ; split.
    + clear.
      induction (pcontext p) as [|[? [] ?]] => //=.
      all: now intuition.
    + apply All_forallb.
      eapply All_impl ; tea.
      cbn.
      move => [] /= bcontext ? [? ?].
      apply /andP ; split => //=.
      clear.
      induction bcontext as [|[? [] ?]] => //=.
      all: now intuition.

  - apply All_forallb.
    eapply All_impl ; tea.
    move => ? [? ?].
    now apply /andP.
  - apply All_forallb.
    eapply All_impl ; tea.
    move => ? [? ?].
    now apply /andP.
  - destruct p as [? []]; cbn in *; rtoProp; intuition eauto.
    solve_all.
Qed.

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
  | ih : forall pb napp hle hspb hglpb t' ht ht', reflectT (eq_term_upto_univ_napp _ _ _ pb napp ?t _) _
    |- context [ eqb_term_upto_univ_napp _ _ _ ?pb ?napp ?t ?t' ] =>
    destruct (ih pb napp ltac:(assumption) ltac:(assumption) ltac:(assumption) t'); eauto;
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

Transparent eqb_prim_val eqb_prim_model.

Lemma on_universes_fc_true p q t :
  on_ulvls p q t -> on_ulvls p (fun _ _ => true) t.
Proof.
  induction t using term_forall_list_ind; cbn; rtoProp; intuition auto;
    solve_all.
  - rewrite /test_branch in b |- *. move/andP: b => [] _ hb.
    apply/andP; split; [|now apply b0]. clear.
    induction (bcontext x) as [|[? [] ?]] => //=; now rewrite IHl.
  - destruct p0 as [? []]; cbn in X, H |- *; simp test_primu in *;
      cbn in *; rtoProp; intuition auto; solve_all.
Qed.

Lemma reflect_eqb_context_onctx (cmp : conv_pb -> term -> term -> Type)
  (eqbt : conv_pb -> term -> term -> bool) (V : term -> bool) Γ Δ :
  onctx (fun t => forall t', V t -> V t' ->
    reflectT (cmp Conv t t') (eqbt Conv t t')) Γ ->
  test_context V Γ -> test_context V Δ ->
  reflectT (eq_context_gen cmp Conv Γ Δ) (eqb_context_gen eqbt Conv Γ Δ).
Proof.
  intros onc vΓ vΔ.
  induction Γ in Δ, onc, vΓ, vΔ |- *; destruct Δ; cbn.
  1: now constructor; constructor.
  1,2: now constructor; intro h; depelim h.
  depelim onc. cbn in vΓ, vΔ.
  move/andP: vΓ => [vΓ va]. move/andP: vΔ => [vΔ vc].
  eapply (reflectT_change_left2 (compare_decls cmp Conv a c)).
  1: { split; [intros [h1 h2]; now constructor
              | intros h; depelim h; now split]. }
  2: now apply IHΓ.
  destruct o as [ob ot].
  destruct a as [na [b|] ty], c as [na' [b'|] ty'];
    rewrite /test_decl /= in va vc; cbn in *; rtoProp.
  2,3: constructor; intro h; depelim h.
  - eapply reflectT_change_left3.
    1: { split; intros XE.
         1: destruct XE as [XE1 XE2 XE3]; constructor;
           [apply XE1|apply XE2|apply XE3].
         now depelim XE. }
    + apply reflect_reflectT, eqb_annot_reflect.
    + now apply ob.
    + now apply ot.
  - eapply reflectT_change_left2.
    1: { split; intros XE.
         1: destruct XE as [XE1 XE2]; constructor; [apply XE1|apply XE2].
         now depelim XE. }
    + apply reflect_reflectT, eqb_annot_reflect.
    + now apply ot.
Qed.

Lemma onctx_impl_gen (P Q : term -> Type) Γ :
  onctx P Γ -> (forall t, P t -> Q t) -> onctx Q Γ.
Proof.
  intros h hpq. eapply All_impl; tea.
  intros [na [b|] ty] [hb ht]; cbn in *; split; cbn; auto.
Qed.

Lemma test_context_valid_inst p w Γ :
  on_ctx_ulvls p (fun _ _ => true) Γ@[w] ->
  test_context (case_ctxs_valid_inst p w) Γ ->
  test_context (fun t => on_ulvls p (fun _ _ => true) t &&
    case_ctxs_valid p t) Γ@[w].
Proof.
  induction Γ as [|[na [b|] ty] Γ]; cbn; auto;
    rewrite /on_decl_ulvls /test_decl /= => h1 h2.
  all: rtoProp; rewrite -!case_ctxs_valid_inst_spec; intuition auto.
Qed.

Lemma All_valid p l :
  forallb (on_ulvls p (fun _ _ => true)) l ->
  forallb (case_ctxs_valid p) l ->
  All (fun y => on_ulvls p (fun _ _ => true) y && case_ctxs_valid p y) l.
Proof.
  induction l as [|a l IH]; cbn; [constructor|].
  move=> /andP [] h1 h2 /andP [] h3 h4.
  constructor; [now rewrite h1 h3|auto].
Qed.

Local Ltac ihv :=
  repeat lazymatch goal with
  | ih : forall pb napp hle hspb hglpb t' ht ht' hv hv',
      reflectT (eq_term_upto_univ_napp _ _ _ pb napp ?t _) _
    |- context [ eqb_term_upto_univ_napp _ _ _ ?pb ?napp ?t ?t' ] =>
    destruct (ih pb napp ltac:(assumption) ltac:(assumption)
      ltac:(assumption) t'); eauto; nodec ; subst
  end.

Lemma reflect_eq_term_upto_univ_valid Σ (p : UnivLvl.t -> bool)
  cmpu cmps cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat ->
    Instance.t -> Instance.t -> bool)
  pb napp :
  (forall u u', p u -> p u' -> reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
  (forall u u', p u -> p u' -> reflect (cmp_ulvl pb u u') (cmpu pb u u')) ->
  (forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
  (forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ pb s s') (cmps pb s s')) ->
  (forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui') (gen_compare_global_instance Conv gr napp ui ui')) ->
  (forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui') (gen_compare_global_instance pb gr napp ui ui')) ->
  forall t t',
    on_ulvls p (fun _ _ => true) t ->
    on_ulvls p (fun _ _ => true) t' ->
    case_ctxs_valid p t -> case_ctxs_valid p t' ->
    reflectT (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t')
      (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        pb napp t t').
Proof.
  intros he hle hs hspb hgl hglpb t t' ht ht' hv hv'.
  induction t in t', pb, napp, hle, hspb, hglpb, ht, ht', hv, hv' |- *
    using term_forall_list_ind_univ.
  all: destruct t' ; nodec.
  all: move: ht => /= ; (repeat move => /andP [?]) ; move => ht.
  all: move: ht' => /= ; (repeat move => /andP [?]) ; move => ht'.
  all: move: hv => /= ; (repeat move => /andP [?]) ; move => hv.
  all: move: hv' => /= ; (repeat move => /andP [?]) ; move => hv'.
  all: cbn - [eqb]; eqspecs;
    try solve [ ihv => //; constructor; constructor; assumption ].
  all: try solve [ match goal with |- context [eqb_binder_annot ?na ?na'] =>
        destruct (eqb_annot_reflect na na'); ihv => //=;
        constructor; constructor; assumption end ].
  - eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    eapply (All_reflect_reflect_All2 (fun y =>
      on_ulvls p (fun _ _ => true) y && case_ctxs_valid p y)).
    2: apply All_valid; assumption.
    eapply All_impl; [eapply All_mix; [exact X|exact (All_valid p l
      ltac:(assumption) ltac:(assumption))]|]. cbn.
    intros x [ih hx] y hy. move/andP: hx => [hx1 hx2].
    move/andP: hy => [hy1 hy2]. eapply ih; eauto.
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
  - destruct X as (IHpars & IHctx & IHret).
    eapply reflectT_change_left4.
    { split; intros XE.
      1: destruct XE as [XE1 XE2 XE3 XE4]; constructor;
        [apply XE1|apply XE2|apply XE3|apply XE4].
      now depelim XE. }
    + eapply reflectT_change_left4.
      { split; intros XE.
        1: destruct XE as [XE1 XE2 XE3 XE4]; repeat split;
          [apply XE1|apply XE2|apply XE3|apply XE4].
        now depelim XE. }
      * eapply (All_reflect_reflect_All2 (fun y =>
          on_ulvls p (fun _ _ => true) y && case_ctxs_valid p y)).
        2: apply All_valid; assumption.
        eapply All_impl; [eapply All_mix; [exact IHpars|exact (All_valid p
          (pparams p0) ltac:(assumption) ltac:(assumption))]|]. cbn.
        intros x [ih hx] y hy. move/andP: hx => [hx1 hx2].
        move/andP: hy => [hy1 hy2]. eapply ih; eauto.
      * apply reflect_reflectT. eapply hgl; eauto.
      * apply reflect_eq_context_upto_names.
      * eapply IHret; eauto.
    + eapply IHt; eauto.
    + eapply (All_reflect_reflect_All2 (fun y =>
        test_branch xpredT (on_ulvls p (fun _ _ => true)) y &&
        [&& on_ctx_ulvls p (fun _ _ => true) (bcontext y)@[puinst p1],
          test_context (case_ctxs_valid_inst p (puinst p1)) (bcontext y) &
          case_ctxs_valid p (bbody y)])).
      2: { eapply forallb_All in ht', hv'.
           eapply All_impl; [eapply All_mix; [exact ht'|exact hv']|]. cbn.
           intros x [h1 h2]. now rewrite h1 h2. }
      eapply forallb_All in ht, hv.
      eapply All_impl; [eapply All_mix;
        [exact X1|eapply All_mix; [exact ht|exact hv]]|]. cbn.
      intros x [[ihctx ihb] [htx hvx]] y hy.
      move/andP: hy => [hty hvy]. unfold test_branch in htx, hty. rtoProp.
      eapply reflectT_change_left2.
      { split; intros XE.
        1: destruct XE as [XE1 XE2]; constructor; [apply XE1|apply XE2].
        now depelim XE. }
      1: apply reflect_eq_context_upto_names.
      eapply ihb; eauto.
    + rewrite eqb_case_ctxs_spec.
      eapply reflectT_change_left2.
      { split; intros XE; destruct XE as [XE1 XE2]; split;
          [exact XE1|exact XE2|exact XE1|exact XE2]. }
      * eapply (reflect_eqb_context_onctx _ _ (fun t =>
          on_ulvls p (fun _ _ => true) t && case_ctxs_valid p t)).
        -- eapply onctx_impl_gen; [exact (X0 (puinst p0))|].
          intros t0 ih t1 h0 h1. move/andP: h0 => [h0 h0'].
          move/andP: h1 => [h1 h1']. eapply ih; eauto.
        -- now apply test_context_valid_inst.
        -- now apply test_context_valid_inst.
      * eapply (All_reflect_reflect_All2 (fun y =>
          [&& on_ctx_ulvls p (fun _ _ => true) (bcontext y)@[puinst p1],
            test_context (case_ctxs_valid_inst p (puinst p1)) (bcontext y) &
            case_ctxs_valid p (bbody y)])).
        2: now apply forallb_All.
        eapply forallb_All in hv.
        eapply All_impl; [eapply All_mix; [exact X2|exact hv]|]. cbn.
        intros x [ihx hvx] y hy. rtoProp.
        eapply (reflect_eqb_context_onctx _ _ (fun t =>
          on_ulvls p (fun _ _ => true) t && case_ctxs_valid p t)).
        -- eapply onctx_impl_gen; [exact (ihx (puinst p0))|].
          intros t0 ih t1 h0 h1. move/andP: h0 => [h0 h0'].
          move/andP: h1 => [h1 h1']. eapply ih; eauto.
        -- now apply test_context_valid_inst.
        -- now apply test_context_valid_inst.
  - eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    eapply (All_reflect_reflect_All2 (fun d =>
      (on_ulvls p (fun _ _ => true) (dtype d) &&
       on_ulvls p (fun _ _ => true) (dbody d)) &&
      (case_ctxs_valid p (dtype d) && case_ctxs_valid p (dbody d)))).
    2: { eapply forallb_All in ht', hv'.
         eapply All_impl; [eapply All_mix; [exact ht'|exact hv']|]. cbn.
         intros x [h1 h2]. now rewrite h1 h2. }
    eapply forallb_All in ht, hv.
    eapply All_impl; [eapply All_mix;
      [exact X|eapply All_mix; [exact ht|exact hv]]|]. cbn.
    intros x [[ihty ihbo] [htx hvx]] y hy. rtoProp.
    eapply reflectT_change_left4.
    { split; intros XE.
      1: destruct XE as [XE1 XE2 XE3 XE4]; repeat split;
        [apply XE1|apply XE2|apply XE3|apply XE4].
      now depelim XE. }
    1: eapply ihty; eauto. 1: eapply ihbo; eauto.
    + apply reflect_reflectT, eqb_specT.
    + apply reflect_reflectT, eqb_annot_reflect.
  - eapply reflectT_change_left.
    { split; intros XE. 1: constructor; now apply XE. now depelim XE. }
    eapply (All_reflect_reflect_All2 (fun d =>
      (on_ulvls p (fun _ _ => true) (dtype d) &&
       on_ulvls p (fun _ _ => true) (dbody d)) &&
      (case_ctxs_valid p (dtype d) && case_ctxs_valid p (dbody d)))).
    2: { eapply forallb_All in ht', hv'.
         eapply All_impl; [eapply All_mix; [exact ht'|exact hv']|]. cbn.
         intros x [h1 h2]. now rewrite h1 h2. }
    eapply forallb_All in ht, hv.
    eapply All_impl; [eapply All_mix;
      [exact X|eapply All_mix; [exact ht|exact hv]]|]. cbn.
    intros x [[ihty ihbo] [htx hvx]] y hy. rtoProp.
    eapply reflectT_change_left4.
    { split; intros XE.
      1: destruct XE as [XE1 XE2 XE3 XE4]; repeat split;
        [apply XE1|apply XE2|apply XE3|apply XE4].
      now depelim XE. }
    1: eapply ihty; eauto. 1: eapply ihbo; eauto.
    + apply reflect_reflectT, eqb_specT.
    + apply reflect_reflectT, eqb_annot_reflect.
  - destruct p0 as [? []], prim as [? []];
    cbn in X, ht, ht', hv, hv';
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
    3: eapply hdef; eauto. 3: eapply hty; eauto.
    + rewrite andb_true_r. eapply reflect_reflectT. eauto.
    + eapply (All_reflect_reflect_All2 (fun y =>
        on_ulvls p (fun _ _ => true) y && case_ctxs_valid p y)).
      2: apply All_valid; assumption.
      eapply All_impl; [eapply All_mix; [exact harr|exact (All_valid p
        (array_value a) ltac:(assumption) ltac:(assumption))]|]. cbn.
      intros v [ih hx] y hy. rtoProp. eapply ih; eauto.
Qed.

Lemma reflect_eq_term_upto_univ Σ (p : UnivLvl.t -> bool) (q : nat -> term -> bool) cmpu cmps cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  pb napp :
  (forall u u', p u -> p u' -> reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
  (forall u u', p u -> p u' -> reflect (cmp_ulvl pb u u') (cmpu pb u u')) ->
  (forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
  (forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ pb s s') (cmps pb s s')) ->
  (forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui') (gen_compare_global_instance Conv gr napp ui ui')) ->
  (forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui') (gen_compare_global_instance pb gr napp ui ui')) ->
  forall t t',
    on_ulvls p q t ->
    on_ulvls p q t' ->
    case_ctxs_valid p t -> case_ctxs_valid p t' ->
    reflectT (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t')
             (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb napp t t').
Proof.
  intros he hle hs hspb hgl hglpb t t' ht ht' hv hv'.
  eapply reflect_eq_term_upto_univ_valid; eauto using on_universes_fc_true.
Qed.

Lemma eqb_term_upto_univ_impl Σ (p : UnivLvl.t -> bool) (q : nat -> term -> bool) cmpu cmps cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  pb napp :
  (forall u u', p u -> p u' -> reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
  (forall u u', p u -> p u' -> reflect (cmp_ulvl pb u u') (cmpu pb u u')) ->
  (forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
  (forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ pb s s') (cmps pb s s')) ->
  (forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui') (gen_compare_global_instance Conv gr napp ui ui')) ->
  (forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui') (gen_compare_global_instance pb gr napp ui ui')) ->
  forall t t', on_ulvls p q t -> on_ulvls p q t' ->
    case_ctxs_valid p t -> case_ctxs_valid p t' ->
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb napp t t' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t'.
Proof.
  intros he hle hs hspb hgl hglpb t t' ht ht' hv hv'.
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
    eapply reflect_cmp_global_instance' with (p := xpredT) (cmp_universe := cmpu); intros; eauto.
    1-2: apply idP.
    1-2: apply forallb_true.
  - eapply reflect_iff.
    eapply reflect_cmp_global_instance' with (p := xpredT); intros; eauto.
    3-4: apply forallb_true.
    1-2: rewrite Hequ; apply idP.
Defined.

Definition eqb_term_upto_univ_proper Σ cmpu cmpu' cmps cmps'
  (gen_compare_global_instance gen_compare_global_instance' : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  pb napp (t u : term) :
  (forall pb u u', wf_ulvl Σ u -> wf_ulvl Σ u' -> cmpu pb u u' = cmpu' pb u u') ->
  (forall pb s s', wf_univ Σ s -> wf_univ Σ s' -> cmps pb s s' = cmps' pb s s') ->
  (forall ref pb n l l', compare_global_instance (lookup_env Σ) cmpu pb ref n l l' = gen_compare_global_instance pb ref n l l') ->
  (forall ref pb n l l', gen_compare_global_instance ref pb n l l' =
                          gen_compare_global_instance' ref pb n l l') ->
  wf_ulvls Σ t -> wf_ulvls Σ u ->
  case_ctxs_valid (wf_ulvlb Σ) t -> case_ctxs_valid (wf_ulvlb Σ) u ->
  eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb napp t u =
  eqb_term_upto_univ_napp cmpu' cmps' gen_compare_global_instance' pb napp t u.
Proof.
  intros Hequ Heqs Hcompare Hgen_compare Ht Hu Hvt Hvu.
  apply eq_true_iff_eq.
  eassert _ as X.
  2: split; [apply introT|apply elimT]; apply X.
  eapply reflectT_change_left.
  2: eapply reflect_eq_term_upto_univ with (cmp_ulvl := cmpu) (cmp_univ := cmps).
  1: eassert _ as X; [eapply reflect_eq_term_upto_univ with (cmp_ulvl := cmpu) (cmp_univ := cmps) | split; [apply introT|apply elimT]; eapply X].
  all: intros; eauto.
  1-4: apply idP.
  1-2: rewrite -Hcompare; eapply reflect_cmp_global_instance; intros; eauto using idP.
  1-2: rewrite Hequ; eauto using idP.
  1-4: now apply/wf_ulvlP.
  1-2: rewrite Heqs; eauto using idP.
  1-4: now apply/wf_univ_reflect.
  1-2: rewrite -Hgen_compare -Hcompare; eapply reflect_cmp_global_instance; intros; eauto using idP.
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

Lemma eq_ctx_refl_valid (V : term -> bool)
  (cmp : conv_pb -> term -> term -> Type) Γ :
  onctx (fun t => V t -> cmp Conv t t) Γ -> test_context V Γ ->
  eq_context_gen cmp Conv Γ Γ.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH]; cbn; intros onc hv; depelim onc;
    [constructor| |]; rewrite /test_decl /= in hv; rtoProp;
    destruct o as [ob ot]; cbn in *; constructor; auto; constructor; auto;
    reflexivity.
Qed.

Definition eq_term_upto_univ_refl_valid Σ (cmp_ulvl : forall _ _ _, Prop)
  (cmp_univ : forall _ _ _, Prop) pb napp :
  (forall u, wf_ulvl Σ u -> cmp_ulvl Conv u u) ->
  (forall s, wf_univ Σ s -> cmp_univ Conv s s) ->
  (forall s, wf_univ Σ s -> cmp_univ pb s s) ->
  forall t, on_ulvls (wf_ulvlb Σ) (fun _ _ => true) t ->
    case_ctxs_valid (wf_ulvlb Σ) t ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t.
Proof.
  intros hU hS hS' t wt hv.
  induction t in pb, napp, hS', wt, hv |- * using term_forall_list_ind_univ.
  all: repeat (cbn in wt; apply andb_and in wt as [? wt]).
  all: repeat (cbn in hv; apply andb_and in hv as [? hv]).
  all: cbn in wt, hv.
  all: try constructor. all: eauto.
  - eapply All_All2; [eapply All_mix; [exact X|eapply All_mix;
      [exact (forallb_All _ _ wt)|exact (forallb_All _ _ hv)]]|]. cbn.
    intros x [ih [h1 h2]]. eapply ih; eauto.
  - move/wf_univ_reflect: wt. eauto.
  - eapply cmp_ulvl_instance_refl_wf; eauto.
  - apply cmp_global_instance_refl_wf; auto.
  - apply cmp_global_instance_refl_wf; auto.
  - destruct X as [IHpars [_ IHret]].
    unfold eq_predicate. repeat split; eauto.
    + eapply All_All2; [eapply All_mix; [exact IHpars|eapply All_mix;
        [exact (forallb_All _ _ H0)|exact (forallb_All _ _ H4)]]|]. cbn.
      intros x [ih [h1 h2]]. eapply ih; eauto.
    + apply cmp_global_instance_refl_wf; auto.
    + reflexivity.
  - eapply All_All2; [eapply All_mix; [exact X1|eapply All_mix;
      [exact (forallb_All _ _ wt)|exact (forallb_All _ _ hv)]]|]. cbn.
    intros x [[ihc ihb] [htx hvx]]. unfold test_branch in htx. rtoProp.
    split; [reflexivity|eapply ihb; eauto].
  - split.
    + eapply (eq_ctx_refl_valid (fun t =>
        on_ulvls (wf_ulvlb Σ) (fun _ _ => true) t &&
        case_ctxs_valid (wf_ulvlb Σ) t)).
      * eapply onctx_impl_gen; [exact (X0 (puinst p))|].
        intros t0 ih h. move/andP: h => [h1 h2]. eapply ih; eauto.
      * now apply test_context_valid_inst.
    + eapply All_All2; [eapply All_mix; [exact X2|exact (forallb_All _ _ hv)]|].
      cbn. intros x [ihx hvx]. rtoProp.
      eapply (eq_ctx_refl_valid (fun t =>
        on_ulvls (wf_ulvlb Σ) (fun _ _ => true) t &&
        case_ctxs_valid (wf_ulvlb Σ) t)).
      * eapply onctx_impl_gen; [exact (ihx (puinst p))|].
        intros t0 ih h. move/andP: h => [h1 h2]. eapply ih; eauto.
      * now apply test_context_valid_inst.
  - eapply All_All2; [eapply All_mix; [exact X|eapply All_mix;
      [exact (forallb_All _ _ wt)|exact (forallb_All _ _ hv)]]|]. cbn.
    intros x [[ih1 ih2] [h1 h2]]. rtoProp.
    repeat split; [eapply ih1|eapply ih2|..]; eauto; reflexivity.
  - eapply All_All2; [eapply All_mix; [exact X|eapply All_mix;
      [exact (forallb_All _ _ wt)|exact (forallb_All _ _ hv)]]|]. cbn.
    intros x [[ih1 ih2] [h1 h2]]. rtoProp.
    repeat split; [eapply ih1|eapply ih2|..]; eauto; reflexivity.
  - destruct p as [? []]; cbn -[UnivLvl.of_level] in X, wt, hv; rtoProp;
      intuition eauto; constructor; eauto.
    + eapply hU. now apply/wf_ulvlP.
    + eapply All_All2; [eapply All_mix; [exact b0|eapply All_mix;
        [exact (forallb_All _ _ H5)|exact (forallb_All _ _ H)]]|]. cbn.
      intros v [ih [h1 h2]]. eapply ih; eauto.
Defined.

Definition eq_term_upto_univ_refl_wf Σ (cmp_ulvl : forall _ _ _, Prop) (cmp_univ : forall _ _ _, Prop) pb napp :
  (forall u, wf_ulvl Σ u -> cmp_ulvl Conv u u) ->
  (forall s, wf_univ Σ s -> cmp_univ Conv s s) ->
  (forall s, wf_univ Σ s -> cmp_univ pb s s) ->
  forall t, wf_ulvls Σ t -> case_ctxs_valid (wf_ulvlb Σ) t ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t.
Proof.
  intros hU hS hS' t wt hv.
  eapply eq_term_upto_univ_refl_valid; eauto using on_universes_fc_true.
Defined.

Lemma eqb_term_upto_univ_refl Σ (cmpu : forall _ _ _, bool) (cmps : forall _ _ _, bool) gen_compare_global_instance pb napp t :
    (forall u, wf_ulvl Σ u -> cmpu Conv u u) ->
    (forall s, wf_univ Σ s -> cmps Conv s s) ->
    (forall s, wf_univ Σ s -> cmps pb s s) ->
    (forall gr napp ui ui', forallb (wf_ulvlb Σ) ui -> forallb (wf_ulvlb Σ) ui' -> reflect (cmp_global_instance Σ cmpu Conv gr napp ui ui') (gen_compare_global_instance Conv gr napp ui ui')) ->
    (forall gr napp ui ui', forallb (wf_ulvlb Σ) ui -> forallb (wf_ulvlb Σ) ui' -> reflect (cmp_global_instance Σ cmpu pb gr napp ui ui') (gen_compare_global_instance pb gr napp ui ui')) ->
    wf_ulvls Σ t -> case_ctxs_valid (wf_ulvlb Σ) t ->
    eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance pb napp t t.
Proof.
  intros eqb_refl leqb_refl eqRe Hglobal Hglobal' Ht Hv.
  eapply introT.
  2: eapply eq_term_upto_univ_refl_wf; eauto.
  1: eapply reflect_eq_term_upto_univ with (p := wf_ulvlb Σ) (cmp_ulvl := cmpu) (cmp_univ := cmps); eauto.
  1-4: intros; apply idP.
  all: cbn; tas.
Qed.

(* generic equality for contexts *)

Definition eqb_ctx_upto cmpu cmps gen_compare_global_instance pb : context -> context -> bool :=
  eqb_context_gen (fun pb => eqb_term_upto_univ cmpu cmps gen_compare_global_instance pb) pb.

Lemma eqb_binder_annot_spec {A} na na' : eqb_binder_annot (A:=A) na na' -> eq_binder_annot (A:=A) na na'.
Proof. case: eqb_annot_reflect => //. Qed.

Lemma test_context_All (f : term -> bool) (Γ : context) :
  test_context f Γ -> All (test_decl f) Γ.
Proof.
  induction Γ; cbn; [constructor|]. move/andP=> [] h1 h2.
  constructor; auto.
Qed.

Section reflectContext.
  Context Σ (p : UnivLvl.t -> bool) (q : nat -> term -> bool) cmpu (cmps : conv_pb -> Universe.t -> Universe.t -> bool) cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  pb
  (hu : forall u u', p u -> p u' -> reflect (cmp_ulvl Conv u u') (cmpu Conv u u'))
  (hu' : forall u u', p u -> p u' -> reflect (cmp_ulvl pb u u') (cmpu pb u u'))
  (hs : forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ Conv s s') (cmps Conv s s'))
  (hs' : forall s s', p (ulvl s) -> p (ulvl s') -> reflect (cmp_univ pb s s') (cmps pb s s'))
  (hglobal : forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui') (gen_compare_global_instance Conv gr napp ui ui'))
  (hglobal' : forall gr napp ui ui', forallb p ui -> forallb p ui' -> reflect (cmp_global_instance Σ cmp_ulvl pb gr napp ui ui') (gen_compare_global_instance pb gr napp ui ui')).

  Lemma reflect_eqb_decl_gen :
    forall d d',
      on_decl_ulvls p q d ->
      on_decl_ulvls p q d' ->
      test_decl (case_ctxs_valid p) d -> test_decl (case_ctxs_valid p) d' ->
      reflectT (compare_decls (fun pb => eq_term_upto_univ Σ cmp_ulvl cmp_univ pb) pb d d')
        (eqb_decl_gen (fun pb => eqb_term_upto_univ cmpu cmps gen_compare_global_instance pb) pb d d').
  Proof.
    unfold on_decl_ulvls, compare_decls, test_decl.
    move => [na [b|] A] [na' [b'|] A'] /= ond ond' vd vd'.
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
      test_context (case_ctxs_valid p) Γ ->
      test_context (case_ctxs_valid p) Δ ->
      reflectT (eq_context_upto Σ cmp_ulvl cmp_univ pb Γ Δ)
        (eqb_ctx_upto cmpu cmps gen_compare_global_instance pb Γ Δ).
  Proof.
    intros Γ Δ H H0 hv hv'.
    eapply reflectT_change_left. 1: { split; apply All2_fold_All2. }
    eapply (All_reflect_reflect_All2 (fun d => on_decl_ulvls p q d &&
      test_decl (case_ctxs_valid p) d)).
    2: { apply forallb_All in H0. eapply All_impl;
         [eapply All_mix; [exact H0|exact (test_context_All _ _ hv')]|].
         cbn. intros d [h1 h2]. now rewrite h1 h2. }
    apply forallb_All in H. eapply All_impl;
      [eapply All_mix; [exact H|exact (test_context_All _ _ hv)]|].
    cbn. intros d [h1 h2] d' h'. move/andP: h' => [h1' h2'].
    now apply reflect_eqb_decl_gen.
  Qed.
End reflectContext.

Definition eqb_ctx_gen_proper Σ cmpu cmpu' cmps cmps'
  (gen_compare_global_instance gen_compare_global_instance' : conv_pb -> global_reference -> nat -> Instance.t -> Instance.t -> bool)
  pb :
  (forall pb u u', wf_ulvl Σ u -> wf_ulvl Σ u' -> cmpu pb u u' = cmpu' pb u u') ->
  (forall pb s s', wf_univ Σ s -> wf_univ Σ s' -> cmps pb s s' = cmps' pb s s') ->
  (forall ref pb n l l', compare_global_instance (lookup_env Σ) cmpu pb ref n l l' = gen_compare_global_instance pb ref n l l') ->
  (forall ref pb n l l', gen_compare_global_instance ref pb n l l' =
                          gen_compare_global_instance' ref pb n l l') ->
  forall Γ Δ,
    wf_ctx_ulvls Σ Γ -> wf_ctx_ulvls Σ Δ ->
    test_context (case_ctxs_valid (wf_ulvlb Σ)) Γ ->
    test_context (case_ctxs_valid (wf_ulvlb Σ)) Δ ->
    eqb_ctx_upto cmpu cmps gen_compare_global_instance pb Γ Δ =
    eqb_ctx_upto cmpu' cmps' gen_compare_global_instance' pb Γ Δ.
Proof.
  intros hu hs hglob hglob'.
  induction Γ; destruct Δ; simpl; eauto.
  intros HΓ HΔ HvΓ HvΔ. rtoProp; f_equal; eauto.
  destruct a as [na [b|] ty], c as [na' [b'|] ty']; cbnr.
  all: unfold wf_decl_ulvls, on_decl_ulvls, test_decl in *;
    rtoProp; cbn in *.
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
        (compare_global_instance (lookup_env Σ) (check_cmpb_ulvl_gen checkb)).

  Definition eqb_termp_napp checkb :=
    eqb_term_upto_univ_napp (check_cmpb_ulvl_gen checkb) (check_cmpb_univ_gen checkb)
    (compare_global_instance (lookup_env Σ) (check_cmpb_ulvl_gen checkb)).

  Lemma reflect_eqb_termp_napp pb checkb
    (check_correct : check_spec uctx checkb) napp t u :
    wf_ulvls Σ t ->
    wf_ulvls Σ u ->
    case_ctxs_valid (wf_ulvlb Σ) t ->
    case_ctxs_valid (wf_ulvlb Σ) u ->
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
  Qed.

  Lemma eqb_termp_napp_spec pb checkb
  (check_correct : check_spec uctx checkb) napp t u :
    wf_ulvls Σ t ->
    wf_ulvls Σ u ->
    case_ctxs_valid (wf_ulvlb Σ) t ->
    case_ctxs_valid (wf_ulvlb Σ) u ->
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
    case_ctxs_valid (wf_ulvlb Σ) t ->
    case_ctxs_valid (wf_ulvlb Σ) u ->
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
    case_ctxs_valid (wf_ulvlb Σ) t ->
    case_ctxs_valid (wf_ulvlb Σ) u ->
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
    case_ctxs_valid (wf_ulvlb Σ) t ->
    case_ctxs_valid (wf_ulvlb Σ) u ->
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
    case_ctxs_valid (wf_ulvlb Σ) t ->
    case_ctxs_valid (wf_ulvlb Σ) u ->
    reflectT (eq_term Σ t u) (eqb_term checkb t u).
  Proof using hΣ.
    intros.
    now eapply (reflect_eqb_termp_napp Conv).
  Qed.

  Lemma eqb_term_refl checkb
  (check_correct : check_spec uctx checkb) :
    forall t, wf_ulvls Σ t -> case_ctxs_valid (wf_ulvlb Σ) t ->
      eqb_term checkb t t.
  Proof using hΣ.
    intro t. eapply eqb_term_upto_univ_refl.
    4,5: intros; eapply reflect_cmp_global_instance; tea; intros; cbnr; try apply idP.
    - intros. cbn. unfold check_eqb_ulvl_gen; toProp; left. toProp. right. apply eqb_refl.
    - intros. eapply check_eqb_univ_refl_gen; eauto.
    - intros. eapply check_eqb_univ_refl_gen; eauto.
  Qed.

  Lemma eqb_ctx_spec checkb
  (check_correct : check_spec uctx checkb) :
    forall pb Γ Δ,
      wf_ctx_ulvls Σ Γ ->
      wf_ctx_ulvls Σ Δ ->
      test_context (case_ctxs_valid (wf_ulvlb Σ)) Γ ->
      test_context (case_ctxs_valid (wf_ulvlb Σ)) Δ ->
      eqb_ctx checkb pb Γ Δ ->
      eq_context_upto Σ (compare_ulvl Σ) (compare_univ Σ) pb Γ Δ.
  Proof using hΣ.
    intros pb Γ Δ hΓ hΔ hvΓ hvΔ h. eapply elimT.
    1: eapply reflect_eqb_ctx_gen; eauto. 7: tea.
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

(** ** Validity of the instantiated case contexts of well-typed terms *)

Lemma case_ctxs_valid_subst_inv fu s k t :
  case_ctxs_valid fu (subst s k t) -> case_ctxs_valid fu t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn; auto; rtoProp;
    intuition eauto; solve_all.
  destruct p as [? []]; cbn in *; simp test_primu in *; cbn in *; rtoProp;
    intuition eauto; solve_all.
Qed.

Lemma on_universes_subst_inv fu fc s k t :
  on_ulvls fu fc (subst s k t) -> on_ulvls fu fc t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn; auto; rtoProp;
    intuition eauto; solve_all.
  all: try (destruct p as [? []]; cbn in *; simp test_primu in *; cbn in *;
    rtoProp; intuition eauto; solve_all).
  all: rewrite /test_branch /= in b |- *; move/andP: b => [] hb1 hb2;
    apply/andP; split; [exact hb1|eapply b0; eauto].
Qed.

Definition valid_term fu t :=
  on_ulvls fu (fun _ _ => true) t && case_ctxs_valid fu t.

Lemma test_context_subst_inv (f : term -> bool) s k Γ :
  (forall t k, f (subst s k t) -> f t) ->
  test_context f (subst_context s k Γ) -> test_context f Γ.
Proof.
  intros hf. induction Γ as [|[na [b|] ty] Γ IH]; cbn; auto;
    rewrite subst_context_snoc /= /test_decl /=;
    move=> /andP [] h1 /andP [] h2 h3 || move=> /andP [] h1 h3; rtoProp;
    intuition eauto.
Qed.

Lemma test_context_map2_set_binder_name (f : term -> bool) (nas : list aname)
  Γ :
  #|nas| = #|Γ| -> test_context f (map2 set_binder_name nas Γ) ->
  test_context f Γ.
Proof.
  induction Γ in nas |- *; destruct nas; cbn; auto; try discriminate.
  move=> [=] hl /andP [] h1 h2. rewrite (IHΓ nas) //.
Qed.

Lemma test_context_eq_names_inst (f : term -> bool) u Γ Δ :
  eq_context_upto_names Γ Δ -> test_context f Γ@[u] -> test_context f Δ@[u].
Proof.
  induction 1; cbn; auto. move=> /andP [] h1 h2. rewrite IHX //=.
  destruct r; subst; cbn in *; auto.
Qed.

Lemma valid_ctx_inst_split fu u Γ :
  test_context (valid_term fu) Γ@[u] ->
  on_ctx_ulvls fu (fun _ _ => true) Γ@[u] &&
  test_context (case_ctxs_valid_inst fu u) Γ.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH]; cbn; auto;
    rewrite /test_decl /on_decl_ulvls /valid_term /=;
    rewrite ?case_ctxs_valid_inst_spec; intros; rtoProp.
  all: move: (IH H) => /andP [] h1 h2;
    rewrite /on_ctx_ulvls /on_decl_ulvls in h1; intuition auto.
Qed.

Lemma inst_case_valid fu (nas : list aname) pars u ctx stored :
  #|nas| = #|ctx| -> eq_context_upto_names ctx stored ->
  test_context (valid_term fu)
    (map2 set_binder_name nas (inst_case_context pars u ctx)) ->
  on_ctx_ulvls fu (fun _ _ => true) stored@[u] &&
  test_context (case_ctxs_valid_inst fu u) stored.
Proof.
  intros hl eq h. apply valid_ctx_inst_split.
  eapply test_context_eq_names_inst; [exact eq|].
  eapply test_context_subst_inv;
    [|eapply test_context_map2_set_binder_name; [|exact h]].
  - intros t k. rewrite /valid_term => /andP [] h1 h2.
    now rewrite (on_universes_subst_inv _ _ _ _ _ h1)
      (case_ctxs_valid_subst_inv _ _ _ _ h2).
  - rewrite /inst_case_context; now len.
Qed.

Lemma valid_term_typing {cf : checker_flags} {Σ : global_env_ext} {Γ t T} :
  wf Σ -> Σ ;;; Γ |- t : T -> case_ctxs_valid (wf_ulvlb Σ) t ->
  valid_term (wf_ulvlb Σ) t.
Proof.
  intros wfΣ ht hv. apply typing_wf_ulvls in ht; auto.
  move/andP: ht => [h _].
  rewrite /valid_term (on_universes_fc_true _ _ _ h) hv //.
Qed.

Lemma ctx_inst_case_ctxs_valid {cf : checker_flags} {Σ : global_env_ext}
  {Γ ts Ts} :
  ctx_inst (fun Γ t T => (Σ ;;; Γ |- t : T) *
    case_ctxs_valid (wf_ulvlb Σ) t) Γ ts Ts ->
  forallb (case_ctxs_valid (wf_ulvlb Σ)) ts.
Proof.
  induction 1; cbn; auto. destruct t0 as [_ ->]; auto.
Qed.

Theorem typing_case_ctxs_valid {cf : checker_flags} :
  env_prop (fun Σ Γ t T => case_ctxs_valid (wf_ulvlb Σ) t)
    (fun Σ Γ j =>
      option_default (valid_term (wf_ulvlb Σ)) (j_term j) true &&
      valid_term (wf_ulvlb Σ) (j_typ j))
    (fun Σ Γ => test_context (valid_term (wf_ulvlb Σ)) Γ).
Proof.
  apply typing_ind_env; intros; cbn; auto.
  - destruct X as (Htm & s & [Hty HP] & _).
    apply/andP; split; [|now eapply valid_term_typing].
    destruct (j_term j); cbn in *; auto.
    destruct Htm; now eapply valid_term_typing.
  - clear X wfΓ. induction X0; cbn; auto; cbn in *; rtoProp;
      rewrite /test_decl /=; intuition auto; now apply/andP.
  - cbn in H0. rewrite /valid_term in H0. rtoProp.
    repeat (apply/andP; split); auto.
  - cbn in H0. rewrite /valid_term in H0. rtoProp.
    repeat (apply/andP; split); auto.
  - cbn in H0. rewrite /valid_term in H0. rtoProp.
    repeat (apply/andP; split); auto.
  - move: H4; rewrite test_context_app => /andP [] _ hpred.
    have hp := inst_case_valid (wf_ulvlb Σ) (forget_types (pcontext p))
      (pparams p) (puinst p) (ind_predicate_context ci mdecl idecl)
      (pcontext p) ltac:(now rewrite length_map (All2_length X0))
      ltac:(now symmetry) hpred.
    move/andP: hp => [hp1 hp2].
    have hpars := ctx_inst_case_ctxs_valid X2.
    rewrite forallb_app in hpars. move/andP: hpars => [hpars _].
    rewrite hpars hp1 hp2 H3 H7 /=.
    eapply All_forallb, (All2i_All_right X4). cbn.
    intros i cdecl br [eqbr [hbr [[_ hbody] _]]].
    move: hbr; rewrite test_context_app => /andP [] _ hbr.
    have hb := inst_case_valid (wf_ulvlb Σ) (forget_types (bcontext br))
      (pparams p) (puinst p) (cstr_branch_context ci mdecl cdecl)
      (bcontext br) ltac:(now rewrite length_map (All2_length eqbr))
      ltac:(now symmetry) hbr.
    move/andP: hb => [hb1 hb2]. now rewrite hb1 hb2 hbody.
  - eapply All_forallb. eapply All_impl; [eapply All_mix; [exact X0|exact X2]|].
    cbn. intros d [h1 h2]. rewrite /on_def_type /on_def_body /= in h1 h2.
    rewrite /valid_term in h1 h2. rtoProp. now apply/andP.
  - eapply All_forallb. eapply All_impl; [eapply All_mix; [exact X0|exact X2]|].
    cbn. intros d [h1 h2]. rewrite /on_def_type /on_def_body /= in h1 h2.
    rewrite /valid_term in h1 h2. rtoProp. now apply/andP.
  - depelim X0; cbn; simp test_primu; cbn; auto.
    rewrite hty hdef /= !andb_true_r. now eapply All_forallb.
Qed.

Lemma welltyped_case_ctxs_valid {cf : checker_flags} {Σ : global_env_ext}
  {Γ t} :
  wf Σ -> welltyped Σ Γ t -> case_ctxs_valid (wf_ulvlb Σ) t.
Proof.
  intros wfΣ [T ht]. eapply (env_prop_typing typing_case_ctxs_valid); eauto.
Qed.

Lemma reflect_eqb_case_ctxs Σ (p : UnivLvl.t -> bool)
  cmpu cmps cmp_ulvl cmp_univ
  (gen_compare_global_instance : conv_pb -> global_reference -> nat ->
    Instance.t -> Instance.t -> bool) :
  (forall u u', p u -> p u' ->
    reflect (cmp_ulvl Conv u u') (cmpu Conv u u')) ->
  (forall s s', p (ulvl s) -> p (ulvl s') ->
    reflect (cmp_univ Conv s s') (cmps Conv s s')) ->
  (forall gr napp ui ui', forallb p ui -> forallb p ui' ->
    reflect (cmp_global_instance Σ cmp_ulvl Conv gr napp ui ui')
      (gen_compare_global_instance Conv gr napp ui ui')) ->
  forall ci ci' pr pr' c c' brs brs',
    case_ctxs_valid p (tCase ci pr c brs) ->
    case_ctxs_valid p (tCase ci' pr' c' brs') ->
    reflectT (eq_case_ctxs (fun pb0 t t' =>
      eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb0 0 t t')
      pr pr' brs brs')
      (eqb_case_ctxs cmpu cmps gen_compare_global_instance pr pr' brs brs').
Proof.
  intros he hs hgl ci ci' pr pr' c c' brs brs' hv hv'.
  cbn in hv, hv'. rtoProp.
  have hctx : forall Γ, onctx (fun t => forall t', valid_term p t ->
    valid_term p t' ->
    reflectT (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 t t')
      (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
        Conv 0 t t')) Γ.
  { intros Γ.
    have ht : forall t t', valid_term p t -> valid_term p t' ->
      reflectT (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 t t')
        (eqb_term_upto_univ_napp cmpu cmps gen_compare_global_instance
          Conv 0 t t').
    { intros t t' h h'. move/andP: h => [h1 h2]. move/andP: h' => [h1' h2'].
      now eapply reflect_eq_term_upto_univ_valid. }
    induction Γ as [|[na [b|] ty] Γ IH]; constructor; auto;
      split; cbn; auto. }
  rewrite eqb_case_ctxs_spec.
  eapply reflectT_change_left2.
  { split; intros XE; destruct XE as [XE1 XE2]; split;
      [exact XE1|exact XE2|exact XE1|exact XE2]. }
  - eapply (reflect_eqb_context_onctx _ _ (valid_term p)); [apply hctx| |];
      now apply test_context_valid_inst.
  - eapply (All_reflect_reflect_All2 (fun y =>
      [&& on_ctx_ulvls p (fun _ _ => true) (bcontext y)@[puinst pr'],
        test_context (case_ctxs_valid_inst p (puinst pr')) (bcontext y) &
        case_ctxs_valid p (bbody y)])).
    2: now apply forallb_All.
    match goal with H : is_true (forallb _ brs) |- _ =>
      eapply forallb_All in H;
      eapply All_impl; [exact H|] end.
    cbn. intros x hx y hy. rtoProp.
    eapply (reflect_eqb_context_onctx _ _ (valid_term p)); [apply hctx| |];
      now apply test_context_valid_inst.
Qed.

(** Validity only depends on the values of the universe test. *)

Lemma on_universes_ext fu fu' fc t :
  (forall u, fu u = fu' u) -> on_ulvls fu fc t = on_ulvls fu' fc t.
Proof.
  intros h. induction t using term_forall_list_ind; cbn;
    rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 //.
  all: try now apply forallb_ext.
  all: try (destruct s; cbn; auto).
  - eapply forallb_ext_All; tea. now intros.
  - destruct X as (h1 & h2 & h3).
    rewrite h3 (forallb_ext_All _ _ (on_ulvls fu' fc) _ h1
      (fun x hx => hx)).
    rewrite (forallb_ext fu fu'); [intros ?; apply h|].
    f_equal. f_equal. f_equal. f_equal. f_equal.
    eapply forallb_ext_All; tea. intros x [_ hb]. now rewrite /test_branch hb.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. now rewrite h1 h2.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. now rewrite h1 h2.
  - destruct p as [? []]; cbn in X |- *; simp test_primu; cbn; auto.
    destruct X as (hty & hdef & hval).
    rewrite h hty hdef (forallb_ext_All _ _ (on_ulvls fu' fc) _ hval
      (fun x hx => hx)).
    reflexivity.
Qed.

Lemma on_ctx_universes_ext fu fu' fc Γ :
  (forall u, fu u = fu' u) ->
  on_ctx_ulvls fu fc Γ = on_ctx_ulvls fu' fc Γ.
Proof.
  intros h. rewrite /on_ctx_ulvls. apply forallb_ext.
  intros [na [b|] ty]; rewrite /on_decl_ulvls /= !(on_universes_ext fu fu')
    //.
Qed.

Lemma test_context_ext_onctx (f g : term -> bool) Γ :
  onctx (fun t => f t = g t) Γ -> test_context f Γ = test_context g Γ.
Proof.
  induction 1 as [|d Γ [hb ht] onc IH]; cbn; auto.
  rewrite IH /test_decl ht. destruct (decl_body d); cbn in *; now rewrite ?hb.
Qed.

Lemma case_ctxs_valid_inst_ext fu fu' w t :
  (forall u, fu u = fu' u) ->
  case_ctxs_valid_inst fu w t = case_ctxs_valid_inst fu' w t.
Proof.
  intros h. induction t in w |- * using term_forall_list_ind; cbn;
    rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 //.
  - eapply forallb_ext_All; tea. intros x hx. apply hx.
  - destruct X as (h1 & h2 & h3).
    rewrite h3 (on_ctx_universes_ext fu fu') //
      (test_context_ext_onctx _ _ _ (onctx_impl_gen _ _ _ h2
        (fun t0 ht => ht _)))
      (forallb_ext_All _ _ (case_ctxs_valid_inst fu' w) _ h1
        (fun x hx => hx _)).
    do 5 (apply (f_equal2 andb); [reflexivity|]).
    eapply forallb_ext_All; tea. intros x [hc hb].
    rewrite (on_ctx_universes_ext fu fu') // hb
      (test_context_ext_onctx _ _ _ (onctx_impl_gen _ _ _ hc
        (fun t ht => ht _))).
    reflexivity.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. now rewrite h1 h2.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. now rewrite h1 h2.
  - destruct p as [? []]; cbn in X |- *; simp test_primu; cbn; auto.
    destruct X as (hty & hdef & hval).
    rewrite hty hdef (forallb_ext_All _ _ (case_ctxs_valid_inst fu' w) _ hval
      (fun x hx => hx _)).
    reflexivity.
Qed.

Lemma onctx_of_forall (P : term -> Type) Γ : (forall t, P t) -> onctx P Γ.
Proof.
  intros h. induction Γ as [|[na [b|] ty] Γ IH]; constructor; auto;
    split; cbn; auto.
Qed.

Lemma case_ctxs_valid_ext fu fu' t :
  (forall u, fu u = fu' u) -> case_ctxs_valid fu t = case_ctxs_valid fu' t.
Proof.
  intros h.
  have hctx : forall w Γ, test_context (case_ctxs_valid_inst fu w) Γ =
    test_context (case_ctxs_valid_inst fu' w) Γ.
  { intros w Γ. apply test_context_ext_onctx, onctx_of_forall.
    intros t0; now apply case_ctxs_valid_inst_ext. }
  induction t using term_forall_list_ind; cbn;
    rewrite ?IHt ?IHt1 ?IHt2 ?IHt3 //.
  - eapply forallb_ext_All; tea. now intros.
  - destruct X as (h1 & h2 & h3).
    rewrite h3 (on_ctx_universes_ext fu fu') // hctx
      (forallb_ext_All _ _ (case_ctxs_valid fu') _ h1 (fun x hx => hx)).
    do 5 (apply (f_equal2 andb); [reflexivity|]).
    eapply forallb_ext_All; tea. intros x [_ hb].
    now rewrite (on_ctx_universes_ext fu fu') // hb hctx.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. now rewrite h1 h2.
  - eapply forallb_ext_All; tea. intros x [h1 h2]. now rewrite h1 h2.
  - destruct p as [? []]; cbn in X |- *; simp test_primu; cbn; auto.
    destruct X as (hty & hdef & hval).
    rewrite hty hdef (forallb_ext_All _ _ (case_ctxs_valid fu') _ hval
      (fun x hx => hx)).
    reflexivity.
Qed.
