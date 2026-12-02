(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import CMorphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Reflect Environment EnvironmentTyping.
From MetaRocq.Template Require Import Ast AstUtils Induction.

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From Equations Require Import Equations.
Set Equations With UIP.

Definition cmp_ulvl_instance (cmp_ulvl : UnivLvl.t -> UnivLvl.t -> Prop) : Instance.t -> Instance.t -> Prop :=
  Forall2 cmp_ulvl.

(** Cumulative inductive types:

  To simplify the development, we allow the variance list to not exactly
  match the instances, so as to keep syntactic equality an equivalence relation
  even on ill-formed terms. It corresponds to the right notion on well-formed terms.
*)

Definition cmp_ulvl_variance (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop) pb v u u' :=
  match v with
  | Variance.Irrelevant => True
  | Variance.Covariant => cmp_ulvl pb u u'
  | Variance.Invariant => cmp_ulvl Conv u u'
  end.

Definition cmp_ulvl_instance_variance cmp_ulvl pb v u u' :=
  Forall3 (cmp_ulvl_variance cmp_ulvl pb) v u u'.

Definition global_variance_gen lookup gr napp :=
  match gr with
  | IndRef ind =>
    match lookup_inductive_gen lookup ind with
    | Some (mdecl, idecl) =>
      match destArity [] idecl.(ind_type) with
      | Some (ctx, _) => if (context_assumptions ctx) <=? napp then
          match mdecl.(ind_variance) with
          | Some var => Variance var
          | None => AllEqual
          end
        else AllEqual
      | None => AllEqual
      end
    | None => AllEqual
    end
  | ConstructRef ind k =>
    match lookup_constructor_gen lookup ind k with
    | Some (mdecl, idecl, cdecl) =>
      if (cdecl.(cstr_arity) + mdecl.(ind_npars))%nat <=? napp then
        (** Fully applied constructors are always compared at the same supertype,
          which implies that no universe ws_cumul_pb needs to be checked here.
          We will still check that the instances have the same length. *)
        AllIrrelevant
      else AllEqual
    | _ => AllEqual
    end
  | _ => AllEqual
  end.

Notation global_variance Σ := (global_variance_gen (lookup_env Σ)).

Definition cmp_opt_variance cmp_ulvl pb v :=
  match v with
  | AllEqual => cmp_ulvl_instance (cmp_ulvl Conv)
  | AllIrrelevant => fun l l' => #|l| = #|l'|
  | Variance v => fun u u' => cmp_ulvl_instance (cmp_ulvl Conv) u u' \/ cmp_ulvl_instance_variance cmp_ulvl pb v u u'
  end.

Lemma cmp_instance_opt_variance cmp_ulvl pb v :
  RelationClasses.subrelation (cmp_opt_variance cmp_ulvl pb AllEqual) (cmp_opt_variance cmp_ulvl pb v).
Proof.
  intros u u' H.
  destruct v as [| |v] => //=.
  1: now apply Forall2_length in H.
  now left.
Qed.

Lemma cmp_ulvl_ulvl_variance (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop) pb v u u' :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl pb) ->
  cmp_ulvl Conv u u' -> cmp_ulvl_variance cmp_ulvl pb v u u'.
Proof.
  destruct v => //=.
  intros H H1; apply H, H1.
Qed.

Lemma cmp_instance_variance cmp_ulvl pb v u u' :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl pb) ->
  #|v| = #|u| ->
  cmp_ulvl_instance (cmp_ulvl Conv) u u' -> cmp_ulvl_instance_variance cmp_ulvl pb v u u'.
Proof.
  intros Hsub Hlen Hu.
  apply Forall2_triv in Hlen.
  eapply Forall2_Forall2_Forall3 in Hu; tea.
  apply Forall3_impl with (1 := Hu) => v1 u1 u1' [] _ H1.
  now apply cmp_ulvl_ulvl_variance.
Qed.

Lemma cmp_opt_variance_var_dec cmp_ulvl pb v ui ui' :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl pb) ->
  cmp_ulvl_instance (cmp_ulvl Conv) ui ui' \/ cmp_ulvl_instance_variance cmp_ulvl pb v ui ui' ->
  { cmp_ulvl_instance (cmp_ulvl Conv) ui ui' } + { cmp_ulvl_instance_variance cmp_ulvl pb v ui ui' }.
Proof.
  intros subr H.
  elim:(eq_dec #|v| #|ui|).
  - right.
    destruct H as [|]; tas.
    now eapply cmp_instance_variance.
  - left.
    destruct H as [|]; tas.
    eapply @Forall3_Forall2_left with (Q := fun _ _ => True) in H => //.
    apply Forall2_length in H.
    now exfalso.
Qed.

Definition cmp_global_instance_gen Σ cmp_ulvl pb gr napp :=
  cmp_opt_variance cmp_ulvl pb (global_variance_gen Σ gr napp).

Notation cmp_global_instance Σ := (cmp_global_instance_gen (lookup_env Σ)).

Lemma cmp_ulvl_instance_impl R R' :
  RelationClasses.subrelation R R' ->
  RelationClasses.subrelation (cmp_ulvl_instance R) (cmp_ulvl_instance R').
Proof.
  intros H x y xy. eapply Forall2_impl; tea; unfold on_rel; auto.
Qed.

Lemma cmp_ulvl_instance_impl' R R' :
  RelationClasses.subrelation R R' ->
  forall u u', cmp_ulvl_instance R u u' -> cmp_ulvl_instance R' u u'.
Proof.
  intros H x y xy. eapply Forall2_impl; tea; unfold on_rel; auto.
Qed.

Lemma cmp_ulvl_instance_variance_impl R R' pb pb' v :
  RelationClasses.subrelation (R Conv) (R' Conv) ->
  RelationClasses.subrelation (R pb) (R' pb') ->
  RelationClasses.subrelation (cmp_ulvl_instance_variance R pb v) (cmp_ulvl_instance_variance R' pb' v).
Proof.
  intros HConv Hpb x y xy.
  eapply Forall3_impl; tea. clear v x y xy.
  intros v u u'.
  destruct v => //=.
  all: unfold on_rel; now auto.
Qed.


Inductive eq_decl_upto_names : context_decl -> context_decl -> Type :=
  | compare_vass {na na' T} :
    eq_binder_annot na na' -> eq_decl_upto_names (vass na T) (vass na' T)
  | compare_vdef {na na' b T} :
    eq_binder_annot na na' -> eq_decl_upto_names (vdef na b T) (vdef na' b T).

Derive Signature NoConfusion for eq_decl_upto_names.
Notation eq_context_upto_names := (All2 eq_decl_upto_names).

Lemma alpha_eq_context_assumptions {Γ Δ} :
  eq_context_upto_names Γ Δ ->
  context_assumptions Γ = context_assumptions Δ.
Proof.
  induction 1 in |- *; cbn; auto.
  destruct r; subst; cbn; auto.
Qed.

Lemma alpha_eq_extended_subst {Γ Δ k} :
  eq_context_upto_names Γ Δ ->
  extended_subst Γ k = extended_subst Δ k.
Proof.
  induction 1 in k |- *; cbn; auto.
  destruct r; subst; cbn; f_equal; auto.
  rewrite IHX. now rewrite (alpha_eq_context_assumptions X).
Qed.

Lemma expand_lets_eq {Γ Δ t} :
  eq_context_upto_names Γ Δ ->
  expand_lets Γ t = expand_lets Δ t.
Proof.
  intros. rewrite /expand_lets /expand_lets_k.
  now rewrite (All2_length X) (alpha_eq_context_assumptions X) (alpha_eq_extended_subst X).
Qed.

Lemma alpha_eq_subst_context {Γ Δ s k} :
  eq_context_upto_names Γ Δ ->
  eq_context_upto_names (subst_context s k Γ) (subst_context s k Δ).
Proof.
  intros.
  rewrite /subst_context.
  induction X.
  - cbn; auto.
  - rewrite !fold_context_k_snoc0. constructor; auto.
    rewrite -(All2_length X).
    destruct r; subst; constructor; cbn; auto.
Qed.

(** ** Comparison of the universe instances of matches

  Template matches store only the binder names of their contexts: the
  contexts come from the declaration, as in Rocq's kernel. Two matches on
  [ind] at instances [u] and [u'] are related either when the instances are
  strictly related, or when they are related by the variance of [ind] and
  the contexts of the declaration, instantiated at [u] and [u'], are
  related. See CASESVARIANCE.md. *)

Inductive eq_decl_gen (cmp : term -> term -> Type) :
  context_decl -> context_decl -> Type :=
| eq_decl_vass na na' T T' :
    eq_binder_annot na na' -> cmp T T' ->
    eq_decl_gen cmp (vass na T) (vass na' T')
| eq_decl_vdef na na' b b' T T' :
    eq_binder_annot na na' -> cmp b b' -> cmp T T' ->
    eq_decl_gen cmp (vdef na b T) (vdef na' b' T').

Notation eq_ctx_gen cmp := (All2 (eq_decl_gen cmp)).

Inductive eq_case_univs Σ
  (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop)
  (cmp : term -> term -> Type) (ind : inductive) (napp : nat)
  (u u' : Instance.t) : Type :=
| eq_case_strict :
    cmp_ulvl_instance (cmp_ulvl Conv) u u' ->
    eq_case_univs Σ cmp_ulvl cmp ind napp u u'
| eq_case_variance mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    cmp_global_instance Σ cmp_ulvl Conv (IndRef ind) napp u u' ->
    eq_ctx_gen cmp (subst_instance u (ind_predicate_context ind mdecl idecl))
      (subst_instance u' (ind_predicate_context ind mdecl idecl)) ->
    All (fun cdecl =>
      eq_ctx_gen cmp (subst_instance u (cstr_branch_context ind mdecl cdecl))
        (subst_instance u' (cstr_branch_context ind mdecl cdecl)))
      (ind_ctors idecl) ->
    eq_case_univs Σ cmp_ulvl cmp ind napp u u'.

(** Transparent maps, so that fixpoints can recurse through them. *)
Fixpoint All2_map_rel {A B} {R S : A -> B -> Type}
  (f : forall x y, R x y -> S x y) {l l'} (a : All2 R l l') : All2 S l l' :=
  match a with
  | All2_nil => All2_nil
  | All2_cons x y l l' r a => All2_cons (f x y r) (All2_map_rel f a)
  end.

Fixpoint All_map_rel {A} {R S : A -> Type}
  (f : forall x, R x -> S x) {l} (a : All R l) : All S l :=
  match a with
  | All_nil => All_nil
  | All_cons x l r a => All_cons (f x r) (All_map_rel f a)
  end.

Definition eq_decl_gen_map {cmp cmp' : term -> term -> Type}
  (f : forall x y, cmp x y -> cmp' x y) {d d'}
  (e : eq_decl_gen cmp d d') : eq_decl_gen cmp' d d' :=
  match e with
  | eq_decl_vass na na' T T' ea eT =>
    eq_decl_vass _ na na' T T' ea (f _ _ eT)
  | eq_decl_vdef na na' b b' T T' ea eb eT =>
    eq_decl_vdef _ na na' b b' T T' ea (f _ _ eb) (f _ _ eT)
  end.

Definition eq_case_univs_map {Σ cmp_ulvl ind napp u u'}
  {cmp cmp' : term -> term -> Type} (f : forall x y, cmp x y -> cmp' x y)
  (e : eq_case_univs Σ cmp_ulvl cmp ind napp u u') :
  eq_case_univs Σ cmp_ulvl cmp' ind napp u u' :=
  match e with
  | eq_case_strict h => eq_case_strict _ _ _ _ _ _ _ h
  | eq_case_variance mdecl idecl d g hp hb =>
    eq_case_variance _ _ _ _ _ _ _ mdecl idecl d g
      (All2_map_rel (fun _ _ => eq_decl_gen_map f) hp)
      (All_map_rel (fun _ => All2_map_rel (fun _ _ => eq_decl_gen_map f)) hb)
  end.

(** ** Syntactic equality up-to universes
  We don't look at printing annotations *)

(** Equality is indexed by a natural number that counts the number of applications
  that surround the current term, used to implement cumulativity of inductive types
  correctly (only fully applied constructors and inductives benefit from it). *)

Inductive eq_term_upto_univ_napp Σ
  (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop)
  (cmp_univ : conv_pb -> Universe.t -> Universe.t -> Prop)
  (pb : conv_pb) (napp : nat) : term -> term -> Type :=
| eq_Rel n  :
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tRel n) (tRel n)

| eq_Evar e args args' :
    All2 (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0) args args' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tEvar e args) (tEvar e args')

| eq_Var id :
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tVar id) (tVar id)

| eq_Univ s s' :
    cmp_univ pb s s' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tUniv s) (tUniv s')

| eq_App t t' u u' :
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb (#|u| + napp) t t' ->
    All2 (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0) u u' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tApp t u) (tApp t' u')

| eq_Const c u u' :
    cmp_ulvl_instance (cmp_ulvl Conv) u u' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tConst c u) (tConst c u')

| eq_Ind i u u' :
    cmp_global_instance Σ cmp_ulvl pb (IndRef i) napp u u' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tInd i u) (tInd i u')

| eq_Construct i k u u' :
    cmp_global_instance Σ cmp_ulvl pb (ConstructRef i k) napp u u' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tConstruct i k u) (tConstruct i k u')

| eq_Lambda na na' ty ty' t t' :
    eq_binder_annot na na' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 ty ty' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 t t' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tLambda na ty t) (tLambda na' ty' t')

| eq_Prod na na' a a' b b' :
    eq_binder_annot na na' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 a a' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb 0 b b' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tProd na a b) (tProd na' a' b')

| eq_LetIn na na' t t' ty ty' u u' :
    eq_binder_annot na na' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 t t' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 ty ty' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 u u' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tLetIn na t ty u) (tLetIn na' t' ty' u')

| eq_Case ind p p' c c' brs brs' :
    All2 (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0) p.(pparams) p'.(pparams) ->
    eq_case_univs Σ cmp_ulvl
      (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0)
      ind.(ci_ind) (ind.(ci_npar) + #|p.(pcontext)|) p.(puinst) p'.(puinst) ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 p.(preturn) p'.(preturn) ->
    All2 eq_binder_annot p.(pcontext) p'.(pcontext) ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 c c' ->
    All2 (fun x y =>
      All2 (eq_binder_annot) (bcontext x) (bcontext y) *
      eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 (bbody x) (bbody y)
    ) brs brs' ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tCase ind p c brs) (tCase ind p' c' brs')

| eq_Proj p c c' :
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 c c' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tProj p c) (tProj p c')

| eq_Fix mfix mfix' idx :
    All2 (fun x y =>
      eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 x.(dtype) y.(dtype) *
      eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 x.(dbody) y.(dbody) *
      (x.(rarg) = y.(rarg)) *
      eq_binder_annot x.(dname) y.(dname)
    )%type mfix mfix' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tFix mfix idx) (tFix mfix' idx)

| eq_CoFix mfix mfix' idx :
    All2 (fun x y =>
      eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 x.(dtype) y.(dtype) *
      eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 x.(dbody) y.(dbody) *
      (x.(rarg) = y.(rarg)) *
      eq_binder_annot x.(dname) y.(dname)
    ) mfix mfix' ->
    eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tCoFix mfix idx) (tCoFix mfix' idx)

| eq_Cast t1 c t2 t1' c' t2' :
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 t1 t1' ->
  eq_cast_kind c c' ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 t2 t2' ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tCast t1 c t2) (tCast t1' c' t2')

| eq_Int i : eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tInt i) (tInt i)
| eq_Float f : eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tFloat f) (tFloat f)
| eq_String s : eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tString s) (tString s)
| eq_Array u u' arr arr' def def' ty ty' :
  cmp_ulvl_instance (cmp_ulvl Conv) [u] [u'] ->
  All2 (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0) arr arr' ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 def def' ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv 0 ty ty' ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (tArray u arr def ty) (tArray u' arr' def' ty').

Notation eq_term_upto_univ Σ cmp_ulvl cmp_univ pb := (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb 0).

Section EqTermInd.
  Context (Σ : global_env)
    (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop)
    (cmp_univ : conv_pb -> Universe.t -> Universe.t -> Prop)
    (P : conv_pb -> nat -> term -> term -> Type).
  Local Notation E := (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ).
  Local Notation EP pb napp :=
    (fun x y => (E pb napp x y × P pb napp x y)%type).

  (** Induction on derivations, with induction hypotheses for the
      comparisons of the declaration's contexts in [eq_case_univs], which
      are not subterms of the compared terms. *)
  Lemma eq_term_upto_univ_napp_ind_gen :
    (forall pb napp n, P pb napp (tRel n) (tRel n)) ->
    (forall pb napp e args args', All2 (EP Conv 0) args args' ->
      P pb napp (tEvar e args) (tEvar e args')) ->
    (forall pb napp id, P pb napp (tVar id) (tVar id)) ->
    (forall pb napp s s', cmp_univ pb s s' ->
      P pb napp (tUniv s) (tUniv s')) ->
    (forall pb napp t t' u u', EP pb (#|u| + napp) t t' ->
      All2 (EP Conv 0) u u' -> P pb napp (tApp t u) (tApp t' u')) ->
    (forall pb napp c u u',
      cmp_ulvl_instance (cmp_ulvl Conv) u u' ->
      P pb napp (tConst c u) (tConst c u')) ->
    (forall pb napp i u u',
      cmp_global_instance Σ cmp_ulvl pb (IndRef i) napp u u' ->
      P pb napp (tInd i u) (tInd i u')) ->
    (forall pb napp i k u u',
      cmp_global_instance Σ cmp_ulvl pb (ConstructRef i k) napp u u' ->
      P pb napp (tConstruct i k u) (tConstruct i k u')) ->
    (forall pb napp na na' ty ty' t t', eq_binder_annot na na' ->
      EP Conv 0 ty ty' -> EP Conv 0 t t' ->
      P pb napp (tLambda na ty t) (tLambda na' ty' t')) ->
    (forall pb napp na na' a a' b b', eq_binder_annot na na' ->
      EP Conv 0 a a' -> EP pb 0 b b' ->
      P pb napp (tProd na a b) (tProd na' a' b')) ->
    (forall pb napp na na' t t' ty ty' u u', eq_binder_annot na na' ->
      EP Conv 0 t t' -> EP Conv 0 ty ty' -> EP Conv 0 u u' ->
      P pb napp (tLetIn na t ty u) (tLetIn na' t' ty' u')) ->
    (forall pb napp ind p p' c c' brs brs',
      All2 (EP Conv 0) p.(pparams) p'.(pparams) ->
      eq_case_univs Σ cmp_ulvl (EP Conv 0) ind.(ci_ind)
        (ind.(ci_npar) + #|p.(pcontext)|) p.(puinst) p'.(puinst) ->
      EP Conv 0 p.(preturn) p'.(preturn) ->
      All2 eq_binder_annot p.(pcontext) p'.(pcontext) ->
      EP Conv 0 c c' ->
      All2 (fun x y =>
        All2 eq_binder_annot (bcontext x) (bcontext y) *
        EP Conv 0 (bbody x) (bbody y)) brs brs' ->
      P pb napp (tCase ind p c brs) (tCase ind p' c' brs')) ->
    (forall pb napp p c c', EP Conv 0 c c' ->
      P pb napp (tProj p c) (tProj p c')) ->
    (forall pb napp mfix mfix' idx,
      All2 (fun x y =>
        ((EP Conv 0 x.(dtype) y.(dtype) × EP Conv 0 x.(dbody) y.(dbody)) ×
        (x.(rarg) = y.(rarg))) × eq_binder_annot x.(dname) y.(dname))%type
        mfix mfix' ->
      P pb napp (tFix mfix idx) (tFix mfix' idx)) ->
    (forall pb napp mfix mfix' idx,
      All2 (fun x y =>
        ((EP Conv 0 x.(dtype) y.(dtype) × EP Conv 0 x.(dbody) y.(dbody)) ×
        (x.(rarg) = y.(rarg))) × eq_binder_annot x.(dname) y.(dname))%type
        mfix mfix' ->
      P pb napp (tCoFix mfix idx) (tCoFix mfix' idx)) ->
    (forall pb napp t1 c t2 t1' c' t2', EP Conv 0 t1 t1' ->
      eq_cast_kind c c' -> EP Conv 0 t2 t2' ->
      P pb napp (tCast t1 c t2) (tCast t1' c' t2')) ->
    (forall pb napp i, P pb napp (tInt i) (tInt i)) ->
    (forall pb napp f, P pb napp (tFloat f) (tFloat f)) ->
    (forall pb napp s, P pb napp (tString s) (tString s)) ->
    (forall pb napp u u' arr arr' def def' ty ty',
      cmp_ulvl_instance (cmp_ulvl Conv) [u] [u'] ->
      All2 (EP Conv 0) arr arr' -> EP Conv 0 def def' -> EP Conv 0 ty ty' ->
      P pb napp (tArray u arr def ty) (tArray u' arr' def' ty')) ->
    forall pb napp t u, E pb napp t u -> P pb napp t u.
  Proof.
    intros hRel hEvar hVar hSort hApp hConst hInd hConstruct hLambda hProd
      hLetIn hCase hProj hFix hCoFix hCast hInt hFloat hString hArray.
    fix aux 5. intros pb napp t u e.
    destruct e as [n|e args args' a|id|s s' h|t t' u u' e a|c u u' h
      |i u u' h|i k u u' h|na na' ty ty' t t' h e1 e2
      |na na' a a' b b' h e1 e2|na na' t t' ty ty' u u' h e1 e2 e3
      |ind p p' c c' brs brs' a e e1 h e2 a1|p c c' e|mfix mfix' idx a
      |mfix mfix' idx a|t1 c t2 t1' c' t2' e1 h e2|i|f|s
      |u u' arr arr' def def' ty ty' h a e1 e2].
    - apply hRel.
    - apply hEvar.
      exact (All2_map_rel (fun x y h => (h, aux _ _ x y h)) a).
    - apply hVar.
    - now apply hSort.
    - apply hApp; [exact (e, aux _ _ _ _ e)|].
      exact (All2_map_rel (fun x y h => (h, aux _ _ x y h)) a).
    - now apply hConst.
    - now apply hInd.
    - now apply hConstruct.
    - apply hLambda; [assumption|exact (e1, aux _ _ _ _ e1)
        |exact (e2, aux _ _ _ _ e2)].
    - apply hProd; [assumption|exact (e1, aux _ _ _ _ e1)
        |exact (e2, aux _ _ _ _ e2)].
    - apply hLetIn; [assumption|exact (e1, aux _ _ _ _ e1)
        |exact (e2, aux _ _ _ _ e2)|exact (e3, aux _ _ _ _ e3)].
    - apply hCase.
      + exact (All2_map_rel (fun x y h => (h, aux _ _ x y h)) a).
      + exact (eq_case_univs_map (fun x y h => (h, aux _ _ x y h)) e).
      + exact (e1, aux _ _ _ _ e1).
      + assumption.
      + exact (e2, aux _ _ _ _ e2).
      + exact (All2_map_rel (fun x y h =>
          (fst h, (snd h, aux _ _ _ _ (snd h)))) a1).
    - apply hProj. exact (e, aux _ _ _ _ e).
    - apply hFix.
      exact (All2_map_rel (fun x y h =>
        match h with (((h1, h2), h3), h4) =>
          ((h1, aux _ _ _ _ h1), (h2, aux _ _ _ _ h2), h3, h4) end) a).
    - apply hCoFix.
      exact (All2_map_rel (fun x y h =>
        match h with (((h1, h2), h3), h4) =>
          ((h1, aux _ _ _ _ h1), (h2, aux _ _ _ _ h2), h3, h4) end) a).
    - apply hCast; [exact (e1, aux _ _ _ _ e1)|assumption
        |exact (e2, aux _ _ _ _ e2)].
    - apply hInt.
    - apply hFloat.
    - apply hString.
    - apply hArray; [assumption
        |exact (All2_map_rel (fun x y h => (h, aux _ _ x y h)) a)
        |exact (e1, aux _ _ _ _ e1)|exact (e2, aux _ _ _ _ e2)].
  Defined.
End EqTermInd.

(* ** Syntactic conversion/cumulativity up-to universes *)

Definition compare_term `{checker_flags} Σ φ (pb : conv_pb) :=
  eq_term_upto_univ Σ (compare_ulvl φ) (compare_univ φ) pb.

Notation eq_term Σ φ := (compare_term Σ φ Conv).
Notation leq_term Σ φ := (compare_term Σ φ Cumul).

Lemma cmp_ulvl_instance_refl cmp_ulvl :
  RelationClasses.Reflexive cmp_ulvl ->
  forall u, cmp_ulvl_instance cmp_ulvl u u.
Proof.
  intros refl_univ u.
  apply Forall2_same; reflexivity.
Qed.

Lemma cmp_global_instance_refl Σ cmp_ulvl pb gr napp :
  RelationClasses.Reflexive (cmp_ulvl Conv) ->
  RelationClasses.Reflexive (cmp_ulvl pb) ->
  forall u, cmp_global_instance Σ cmp_ulvl pb gr napp u u.
Proof.
  intros rRE rRle.
  unfold cmp_global_instance_gen.
  destruct global_variance_gen as [| |v] => //= u.
  - now apply cmp_ulvl_instance_refl.
  - left. now apply cmp_ulvl_instance_refl.
Qed.

#[global] Instance eq_binder_annot_equiv {A} : RelationClasses.Equivalence (@eq_binder_annot A A).
Proof.
  split.
  - red. reflexivity.
  - red; now symmetry.
  - intros x y z; unfold eq_binder_annot.
    congruence.
Qed.

Definition eq_binder_annot_refl {A} x : @eq_binder_annot A A x x.
Proof. reflexivity. Qed.
#[global] Hint Resolve eq_binder_annot_refl : core.

#[global] Instance eq_binder_annots_refl {A} : CRelationClasses.Equivalence (All2 (@eq_binder_annot A A)).
Proof.
  split.
  intros x. apply All2_reflexivity; tc.
  * intros l. reflexivity.
  * intros l l' H. eapply All2_symmetry => //.
  * intros l l' H. eapply All2_transitivity => //.
    intros ? ? ? ? ?. now etransitivity.
Qed.

Lemma eq_term_upto_univ_refl Σ cmp_ulvl cmp_univ pb :
  RelationClasses.Reflexive (cmp_ulvl Conv) ->
  RelationClasses.Reflexive (cmp_ulvl pb) ->
  RelationClasses.Reflexive (cmp_univ Conv) ->
  RelationClasses.Reflexive (cmp_univ pb) ->
  forall napp t, eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t t.
Proof.
  intros refl_univ refl_univ' refl_sort refl_sort' napp t.
  induction t in napp, pb, refl_univ', refl_sort' |- * using term_forall_list_rect; simpl;
    try constructor; try apply Forall_Forall2; try apply All_All2 ; try easy;
      try now (try apply Forall_All ; apply Forall_True).
  - eapply All_All2. 1: eassumption.
    intros. simpl in X0. easy.
  - destruct c; constructor.
  - eapply All_All2. 1: eassumption.
    intros. easy.
  - now apply cmp_global_instance_refl.
  - now apply cmp_global_instance_refl.
  - destruct X as [Ppars Preturn]. eapply All_All2. 1:eassumption.
    intros; easy.
  - apply eq_case_strict. now apply cmp_ulvl_instance_refl.
  - destruct X as [Ppars Preturn]. now apply Preturn.
  - red in X0. eapply All_All2_refl. solve_all. reflexivity.
  - eapply All_All2. 1: eassumption.
    intros x [? ?]. repeat split ; auto.
  - eapply All_All2. 1: eassumption.
    intros x [? ?]. repeat split ; auto.
  - eapply All_All2; tea. cbn. eauto.
Qed.

Lemma eq_term_refl `{checker_flags} Σ φ t : eq_term Σ φ t t.
Proof.
  apply eq_term_upto_univ_refl.
  - apply eq_ulvl_refl.
  - apply eq_ulvl_refl.
  - apply eq_univ_refl.
  - apply eq_univ_refl.
Qed.


Lemma leq_term_refl `{checker_flags} Σ φ t : leq_term Σ φ t t.
Proof.
  apply eq_term_upto_univ_refl.
  - apply eq_ulvl_refl.
  - apply leq_ulvl_refl.
  - intro; apply eq_univ_refl.
  - intro; apply leq_univ_refl.
Qed.
(*
Lemma eq_term_leq_term `{checker_flags} Σ φ napp t u :
  eq_term_upto_univ_napp Σ napp φ t u -> leq_term Σ φ t u.
Proof.
  induction t in u |- * using term_forall_list_rect; simpl; inversion 1;
    subst; constructor; try (now unfold eq_term, leq_term in * );
  try eapply Forall2_impl' ; try eapply All2_impl' ; try easy.
  now apply eq_sort_leq_sort.
  all: try (apply Forall_True, eq_sort_leq_sort).
  apply IHt.
Qed. *)

#[global] Instance cmp_global_instance_impl_same_napp Σ cmp_ulvl cmp_ulvl' pb pb' gr napp :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl' Conv) ->
  RelationClasses.subrelation (cmp_ulvl pb) (cmp_ulvl' pb') ->
  subrelation (cmp_global_instance Σ cmp_ulvl pb gr napp) (cmp_global_instance Σ cmp_ulvl' pb' gr napp).
Proof.
  intros sub_conv sub_pb u u'.
  unfold cmp_global_instance_gen, cmp_opt_variance.
  destruct global_variance_gen as [| |v] => //.
  1: now apply cmp_ulvl_instance_impl.

  intros [H | H]; [left | right].
  1: eapply cmp_ulvl_instance_impl; tea.

  eapply Forall3_impl; tea. clear v u u' H.
  intros v u u'.
  destruct v => //=.
  all: unfold on_rel; now auto.
Qed.

Lemma global_variance_napp_mon Σ gr {napp napp'} :
  napp <= napp' ->
  match global_variance Σ gr napp with
  | Variance v => global_variance Σ gr napp' = Variance v
  | AllEqual => True
  | AllIrrelevant => global_variance Σ gr napp' = AllIrrelevant
  end.
Proof.
  intros hnapp.
  rewrite /global_variance_gen.
  destruct gr => //=.
  - destruct lookup_inductive_gen as [[mdecl idec]|] => //=.
    destruct destArity as [[ctx s]|] => //=.
    elim: Nat.leb_spec => // cass.
    destruct ind_variance => //=.
    elim: Nat.leb_spec => //. lia.
  - destruct lookup_constructor_gen as [[[mdecl idecl] cdecl]|] => //=.
    elim: Nat.leb_spec => // cass.
    elim: Nat.leb_spec => //. lia.
Qed.

#[global]
Instance cmp_global_instance_impl Σ cmp_ulvl cmp_ulvl' pb pb' gr napp napp' :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl' Conv) ->
  RelationClasses.subrelation (cmp_ulvl pb) (cmp_ulvl' pb') ->
  napp <= napp' ->
  subrelation (cmp_global_instance Σ cmp_ulvl pb gr napp) (cmp_global_instance Σ cmp_ulvl' pb' gr napp').
Proof.
  intros sub_conv sub_pb lenapp u u'.
  unfold cmp_global_instance_gen.
  move: (global_variance_napp_mon Σ gr lenapp).
  destruct global_variance_gen as [| |v] => //.
  all: [> intros _ | intros ->; cbn ..]; auto.
  1: intro H; apply: cmp_instance_opt_variance; move: H => /=.
  - now apply cmp_ulvl_instance_impl.
  - intros [H | H]; [left | right].
    1: eapply cmp_ulvl_instance_impl; tea.
    eapply cmp_ulvl_instance_variance_impl; eassumption.
Qed.

#[global] Instance eq_term_upto_univ_impl Σ cmp_ulvl cmp_ulvl' cmp_univ cmp_univ' pb pb' napp napp' :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl' Conv) ->
  RelationClasses.subrelation (cmp_ulvl pb) (cmp_ulvl' pb') ->
  RelationClasses.subrelation (cmp_univ Conv) (cmp_univ' Conv) ->
  RelationClasses.subrelation (cmp_univ pb) (cmp_univ' pb') ->
  napp <= napp' ->
  subrelation (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp) (eq_term_upto_univ_napp Σ cmp_ulvl' cmp_univ' pb' napp').
Proof.
  intros univ_sub_conv univ_sub_pb sort_sub_conv sort_sub_pb hnapp t t' e.
  revert pb' napp' univ_sub_pb sort_sub_pb hnapp.
  induction e using eq_term_upto_univ_napp_ind_gen;
    intros pb' napp' hu hs hn.
  all: repeat match goal with
    | H : Trel_conj _ _ _ _ |- _ => destruct H
    | H : (_ × _)%type |- _ => destruct H
    end.
  all: constructor; eauto using cmp_ulvl_instance_impl'.
  all: try solve [eapply All2_impl; tea; cbn; intros ? ? [? ih];
    eapply ih; auto].
  all: try solve [eapply cmp_global_instance_impl; [..|eassumption]; auto].
  all: try solve [match goal with ih : forall pb' napp', _ -> _ -> _ -> _
    |- _ => eapply ih; auto with arith end].
  - destruct X0 as [h|mdecl idecl d g hp hb].
    + constructor. eapply cmp_ulvl_instance_impl'; tea.
    + econstructor 2; tea.
      * eapply cmp_global_instance_impl; [..|eassumption]; auto.
      * eapply All2_impl; tea. intros ? ? []; constructor; tas;
          repeat match goal with h : (_ × _)%type |- _ => destruct h end;
          match goal with ih : forall pb' napp', _ -> _ -> _ ->
            eq_term_upto_univ_napp _ _ _ pb' napp' ?x ?y
            |- eq_term_upto_univ_napp _ _ _ _ _ ?x ?y => eapply ih; auto end.
      * eapply All_impl; tea. intros ? hc. cbn in hc.
        eapply All2_impl; [exact hc|].
        intros ? ? []; constructor; tas;
          repeat match goal with h : (_ × _)%type |- _ => destruct h end;
          match goal with ih : forall pb' napp', _ -> _ -> _ ->
            eq_term_upto_univ_napp _ _ _ pb' napp' ?x ?y
            |- eq_term_upto_univ_napp _ _ _ _ _ ?x ?y => eapply ih; auto end.
  - eapply All2_impl; tea. cbn. intros ? ? [? [? ih]]. split; auto.
  - eapply All2_impl; tea. cbn. intros ? ? [[[[? ih1] [? ih2]] ?] ?].
    repeat split; auto.
  - eapply All2_impl; tea. cbn. intros ? ? [[[[? ih1] [? ih2]] ?] ?].
    repeat split; auto.
Qed.

Lemma eq_term_upto_univ_morphism0 Σ cmp_ulvl cmp_ulvl' cmp_univ cmp_univ' :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl' Conv) ->
  RelationClasses.subrelation (cmp_univ Conv) (cmp_univ' Conv) ->
  forall t u napp, eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ Conv napp t u -> eq_term_upto_univ_napp Σ cmp_ulvl' cmp_univ' Conv napp t u.
Proof.
  intros univ_sub sort_sub t u napp.
  apply eq_term_upto_univ_impl.
  5: auto with arith. all: auto.
Qed.

Lemma eq_term_upto_univ_morphism Σ cmp_ulvl cmp_ulvl' cmp_univ cmp_univ' pb pb' :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl' Conv) ->
  RelationClasses.subrelation (cmp_ulvl pb) (cmp_ulvl' pb') ->
  RelationClasses.subrelation (cmp_univ Conv) (cmp_univ' Conv) ->
  RelationClasses.subrelation (cmp_univ pb) (cmp_univ' pb') ->
  forall t u napp, eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp t u -> eq_term_upto_univ_napp Σ cmp_ulvl' cmp_univ' pb' napp t u.
Proof.
  intros univ_sub univ_sub_pb sort_sub sort_sub_pb t u napp.
  apply eq_term_upto_univ_impl.
  5: auto with arith. all: auto.
Qed.

Lemma eq_term_leq_term `{checker_flags} Σ φ t u :
  eq_term Σ φ t u -> leq_term Σ φ t u.
Proof.
  eapply eq_term_upto_univ_morphism.
  - reflexivity.
  - apply eq_leq_ulvl.
  - reflexivity.
  - apply eq_leq_univ.
Qed.

Lemma eq_term_upto_univ_App `{checker_flags} Σ cmp_ulvl cmp_univ pb napp f f' :
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp f f' ->
  isApp f = isApp f'.
Proof.
  inversion 1; reflexivity.
Qed.

Lemma eq_term_App `{checker_flags} Σ φ f f' :
  eq_term Σ φ f f' ->
  isApp f = isApp f'.
Proof.
  inversion 1; reflexivity.
Qed.

Lemma eq_term_upto_univ_mkApps `{checker_flags} Σ cmp_ulvl cmp_univ pb napp f l f' l' :
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb (#|l| + napp) f f' ->
  All2 (eq_term_upto_univ Σ cmp_ulvl cmp_univ Conv) l l' ->
  eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ pb napp (mkApps f l) (mkApps f' l').
Proof.
  induction l in f, f' |- *; intro e; inversion_clear 1.
  - assumption.
  - pose proof (eq_term_upto_univ_App _ _ _ _ _ _ _ e).
    case_eq (isApp f).
    + intro X; rewrite X in H0.
      destruct f; try discriminate.
      destruct f'; try discriminate.
      cbn. inversion_clear e. constructor.
      rewrite length_app /= -Nat.add_assoc //.
      apply All2_app. assumption.
      now constructor.
    + intro X; rewrite X in H0.
      eapply negbT in X. symmetry in H0; eapply negbT in H0.
      rewrite - !mkApps_tApp //.
      constructor. simpl. now simpl in e.
      now constructor.
Qed.

Lemma leq_term_mkApps `{checker_flags} Σ φ f l f' l' :
  leq_term Σ φ f f' ->
  All2 (eq_term Σ φ) l l' ->
  leq_term Σ φ (mkApps f l) (mkApps f' l').
Proof.
  intros.
  eapply eq_term_upto_univ_mkApps. 2: assumption.
  eapply eq_term_upto_univ_impl. 6:eauto. 5:auto with arith.
  all:typeclasses eauto.
Qed.

Lemma leq_term_App `{checker_flags} Σ φ f f' :
  leq_term Σ φ f f' ->
  isApp f = isApp f'.
Proof.
  inversion 1; reflexivity.
Qed.
