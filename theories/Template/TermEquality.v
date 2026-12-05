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
        (** Fully applied constructors of a cumulative inductive are compared
          at the same supertype, so no universe ws_cumul_pb needs to be checked
          for them; we still check that the instances have the same length. A
          constructor of a non-cumulative inductive is compared by instance
          equality even when fully applied, as Rocq's kernel does (function
          [convert_constructors_gen] of kernel/conversion.ml). *)
        match mdecl.(ind_variance) with
        | Some _ => AllIrrelevant
        | None => AllEqual
        end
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

(** ** Comparison of matches

  A match stores only the binder names of its contexts: its predicate and
  branch contexts are the ones of the declaration of the inductive,
  instantiated at the instance of the match. Two matches compare their
  instances at the variance of the fully applied inductive, as in Rocq's
  kernel (see [inductive_cumulativity_arguments] in kernel/conversion.ml).
  Their contexts must also be related: the declaration's contexts,
  instantiated at the two instances, are compared (see [eq_Case]). This is
  the comparison PCUIC does on the contexts it stores. *)

(** The variance of a fully applied inductive type, as given by
    [global_variance_gen] once all its arguments are given. *)
Definition ind_full_variance_gen lookup ind :=
  match lookup_inductive_gen lookup ind with
  | Some (mdecl, _) =>
    match mdecl.(ind_variance) with
    | Some var => Variance var
    | None => AllEqual
    end
  | None => AllEqual
  end.

Definition cmp_case_instance_gen lookup cmp_ulvl ind :=
  cmp_opt_variance cmp_ulvl Conv (ind_full_variance_gen lookup ind).

Notation cmp_case_instance Σ := (cmp_case_instance_gen (lookup_env Σ)).

(** Comparison of declarations and contexts, given a comparison of terms. *)
Inductive compare_decl (eqt : term -> term -> Type) :
  context_decl -> context_decl -> Type :=
| compare_decl_vass na na' T T' :
    eq_binder_annot na na' -> eqt T T' ->
    compare_decl eqt (vass na T) (vass na' T')
| compare_decl_vdef na na' b b' T T' :
    eq_binder_annot na na' -> eqt b b' -> eqt T T' ->
    compare_decl eqt (vdef na b T) (vdef na' b' T').

Derive Signature NoConfusion for compare_decl.

Notation compare_context eqt := (All2_fold (fun _ _ => compare_decl eqt)).

(** A context instantiated at two instances. *)
Definition compare_context_inst eqt (Γ : context) u u' :=
  compare_context eqt Γ@[u] Γ@[u'].

(** The predicate and branch contexts of the declaration of [ind],
    instantiated at the two instances, are related. *)
Definition eq_case_decl_contexts_gen lookup (eqt : term -> term -> Type)
  ind u u' :=
  forall mdecl idecl, lookup_inductive_gen lookup ind = Some (mdecl, idecl) ->
  compare_context_inst eqt (ind_predicate_context ind mdecl idecl) u u' ×
  All (fun cdecl =>
    compare_context_inst eqt (cstr_branch_context ind mdecl cdecl) u u')
    idecl.(ind_ctors).

Notation eq_case_decl_contexts Σ :=
  (eq_case_decl_contexts_gen (lookup_env Σ)).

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
    cmp_case_instance Σ cmp_ulvl ind.(ci_ind) p.(puinst) p'.(puinst) ->
    (* The contexts of the two matches are related: either the instances
       are related pointwise, or the declaration's contexts instantiated at
       them are. *)
    (cmp_ulvl_instance (cmp_ulvl Conv) p.(puinst) p'.(puinst) +
      eq_case_decl_contexts Σ (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ
        Conv 0) ind.(ci_ind) p.(puinst) p'.(puinst)) ->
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

(** ** Induction on comparison derivations

  The declaration's contexts compared by [eq_Case] are not subterms of the
  matches, so proofs about [eq_term_upto_univ_napp] go by induction on the
  derivation. The following maps are transparent, so that the guard
  condition sees the recursive calls they are given. *)

Definition All2_map_rel {A B} {R Q : A -> B -> Type}
  (f : forall x y, R x y -> Q x y) :=
  fix aux l l' (a : All2 R l l') : All2 Q l l' :=
  match a with
  | All2_nil => All2_nil
  | All2_cons _ _ _ _ r a => All2_cons (f _ _ r) (aux _ _ a)
  end.

Definition All_map_pred {A} {R Q : A -> Type} (f : forall x, R x -> Q x) :=
  fix aux l (a : All R l) : All Q l :=
  match a with
  | All_nil => All_nil
  | All_cons _ _ r a => All_cons (f _ r) (aux _ a)
  end.

Definition compare_decl_map {R Q : term -> term -> Type}
  (f : forall x y, R x y -> Q x y) d d' (c : compare_decl R d d') :
  compare_decl Q d d' :=
  match c with
  | compare_decl_vass _ _ _ _ na T =>
    compare_decl_vass _ _ _ _ _ na (f _ _ T)
  | compare_decl_vdef _ _ _ _ _ _ na b T =>
    compare_decl_vdef _ _ _ _ _ _ _ na (f _ _ b) (f _ _ T)
  end.

Definition compare_context_map {R Q : term -> term -> Type}
  (f : forall x y, R x y -> Q x y) :=
  fix aux Γ Δ (a : compare_context R Γ Δ) : compare_context Q Γ Δ :=
  match a with
  | All2_fold_nil => @All2_fold_nil _ _
  | All2_fold_cons _ _ _ _ a d =>
    @All2_fold_cons _ _ _ _ _ _ (aux _ _ a) (compare_decl_map f _ _ d)
  end.

Definition eq_case_decl_contexts_map lookup {R Q : term -> term -> Type}
  (f : forall x y, R x y -> Q x y) ind u u'
  (h : eq_case_decl_contexts_gen lookup R ind u u') :
  eq_case_decl_contexts_gen lookup Q ind u u' :=
  fun mdecl idecl e =>
    let '(hp, hbrs) := h mdecl idecl e in
    (compare_context_map f _ _ hp,
      All_map_pred (fun cdecl hc => compare_context_map f _ _ hc) _ hbrs).

Section EqTermNestedRect.
  Context (Σ : global_env)
    (cmp_ulvl : conv_pb -> UnivLvl.t -> UnivLvl.t -> Prop)
    (cmp_univ : conv_pb -> Universe.t -> Universe.t -> Prop)
    (P : conv_pb -> nat -> term -> term -> Type).

  Local Notation eqt := (eq_term_upto_univ_napp Σ cmp_ulvl cmp_univ).
  (** A comparison together with its induction hypothesis. *)
  Local Notation IH pb napp :=
    (fun t u => eqt pb napp t u × P pb napp t u)%type.

  Context
    (HRel : forall pb napp n, P pb napp (tRel n) (tRel n))
    (HEvar : forall pb napp e args args', All2 (IH Conv 0) args args' ->
      P pb napp (tEvar e args) (tEvar e args'))
    (HVar : forall pb napp id, P pb napp (tVar id) (tVar id))
    (HUniv : forall pb napp s s', cmp_univ pb s s' ->
      P pb napp (tUniv s) (tUniv s'))
    (HApp : forall pb napp t t' u u', IH pb (#|u| + napp) t t' ->
      All2 (IH Conv 0) u u' -> P pb napp (tApp t u) (tApp t' u'))
    (HConst : forall pb napp c u u', cmp_ulvl_instance (cmp_ulvl Conv) u u' ->
      P pb napp (tConst c u) (tConst c u'))
    (HInd : forall pb napp i u u',
      cmp_global_instance Σ cmp_ulvl pb (IndRef i) napp u u' ->
      P pb napp (tInd i u) (tInd i u'))
    (HConstruct : forall pb napp i k u u',
      cmp_global_instance Σ cmp_ulvl pb (ConstructRef i k) napp u u' ->
      P pb napp (tConstruct i k u) (tConstruct i k u'))
    (HLambda : forall pb napp na na' ty ty' t t', eq_binder_annot na na' ->
      IH Conv 0 ty ty' -> IH Conv 0 t t' ->
      P pb napp (tLambda na ty t) (tLambda na' ty' t'))
    (HProd : forall pb napp na na' a a' b b', eq_binder_annot na na' ->
      IH Conv 0 a a' -> IH pb 0 b b' ->
      P pb napp (tProd na a b) (tProd na' a' b'))
    (HLetIn : forall pb napp na na' t t' ty ty' u u',
      eq_binder_annot na na' -> IH Conv 0 t t' -> IH Conv 0 ty ty' ->
      IH Conv 0 u u' -> P pb napp (tLetIn na t ty u) (tLetIn na' t' ty' u'))
    (HCase : forall pb napp ind p p' c c' brs brs',
      All2 (IH Conv 0) p.(pparams) p'.(pparams) ->
      cmp_case_instance Σ cmp_ulvl ind.(ci_ind) p.(puinst) p'.(puinst) ->
      (cmp_ulvl_instance (cmp_ulvl Conv) p.(puinst) p'.(puinst) +
        eq_case_decl_contexts Σ (IH Conv 0) ind.(ci_ind) p.(puinst)
          p'.(puinst)) ->
      IH Conv 0 p.(preturn) p'.(preturn) ->
      All2 eq_binder_annot p.(pcontext) p'.(pcontext) ->
      IH Conv 0 c c' ->
      All2 (fun x y => All2 eq_binder_annot (bcontext x) (bcontext y) ×
        IH Conv 0 (bbody x) (bbody y)) brs brs' ->
      P pb napp (tCase ind p c brs) (tCase ind p' c' brs'))
    (HProj : forall pb napp p c c', IH Conv 0 c c' ->
      P pb napp (tProj p c) (tProj p c'))
    (HFix : forall pb napp mfix mfix' idx,
      All2 (fun x y => ((IH Conv 0 x.(dtype) y.(dtype) ×
        IH Conv 0 x.(dbody) y.(dbody)) × (x.(rarg) = y.(rarg))) ×
        eq_binder_annot x.(dname) y.(dname)) mfix mfix' ->
      P pb napp (tFix mfix idx) (tFix mfix' idx))
    (HCoFix : forall pb napp mfix mfix' idx,
      All2 (fun x y => ((IH Conv 0 x.(dtype) y.(dtype) ×
        IH Conv 0 x.(dbody) y.(dbody)) × (x.(rarg) = y.(rarg))) ×
        eq_binder_annot x.(dname) y.(dname)) mfix mfix' ->
      P pb napp (tCoFix mfix idx) (tCoFix mfix' idx))
    (HCast : forall pb napp t1 c t2 t1' c' t2', IH Conv 0 t1 t1' ->
      eq_cast_kind c c' -> IH Conv 0 t2 t2' ->
      P pb napp (tCast t1 c t2) (tCast t1' c' t2'))
    (HInt : forall pb napp i, P pb napp (tInt i) (tInt i))
    (HFloat : forall pb napp f, P pb napp (tFloat f) (tFloat f))
    (HString : forall pb napp s, P pb napp (tString s) (tString s))
    (HArray : forall pb napp u u' arr arr' def def' ty ty',
      cmp_ulvl_instance (cmp_ulvl Conv) [u] [u'] ->
      All2 (IH Conv 0) arr arr' -> IH Conv 0 def def' -> IH Conv 0 ty ty' ->
      P pb napp (tArray u arr def ty) (tArray u' arr' def' ty')).

  Fixpoint eq_term_upto_univ_napp_nested_rect pb napp t u
    (e : eqt pb napp t u) {struct e} : P pb napp t u.
  Proof.
    set (rec := eq_term_upto_univ_napp_nested_rect).
    set (h := fun pb napp t u (e : eqt pb napp t u) =>
      (e, rec pb napp t u e) : IH pb napp t u).
    destruct e;
      first [apply HRel|apply HEvar|apply HVar|apply HUniv|apply HApp|
        apply HConst|apply HInd|apply HConstruct|apply HLambda|apply HProd|
        apply HLetIn|apply HCase|apply HProj|apply HFix|apply HCoFix|
        apply HCast|apply HInt|apply HFloat|apply HString|apply HArray].
    all: try assumption.
    all: try match goal with
      | H : eqt _ _ _ _ |- (_ × _)%type => exact (h _ _ _ _ H)
      end.
    all: try match goal with
      | a : All2 (eqt _ _) _ _ |- All2 _ _ _ =>
        exact (All2_map_rel (h _ _) _ _ a)
      end.
    all: try match goal with
      | s : (_ + eq_case_decl_contexts _ _ _ _ _)%type |- _ =>
        destruct s as [s|s]; [left; exact s|right];
        exact (eq_case_decl_contexts_map _ (h _ _) _ _ _ s)
      end.
    (* Branches, and fixpoints *)
    all: match goal with
      | a : All2 _ ?l ?l' |- All2 _ ?l ?l' =>
        first [
          exact (All2_map_rel (fun x y '(hb, eb) => (hb, h _ _ _ _ eb)) _ _ a)
        | exact (All2_map_rel (fun x y '(ty, bo, ra, na) =>
            (h _ _ _ _ ty, h _ _ _ _ bo, ra, na)) _ _ a) ]
      end.
  Defined.
End EqTermNestedRect.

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

Lemma cmp_case_instance_refl Σ cmp_ulvl ind :
  RelationClasses.Reflexive (cmp_ulvl Conv) ->
  forall u, cmp_case_instance Σ cmp_ulvl ind u u.
Proof.
  intros rRE. unfold cmp_case_instance_gen.
  destruct ind_full_variance_gen as [| |v] => //= u.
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
  - now apply cmp_case_instance_refl.
  - left. now apply cmp_ulvl_instance_refl.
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

Lemma cmp_case_instance_impl Σ cmp_ulvl cmp_ulvl' ind :
  RelationClasses.subrelation (cmp_ulvl Conv) (cmp_ulvl' Conv) ->
  subrelation (cmp_case_instance Σ cmp_ulvl ind)
    (cmp_case_instance Σ cmp_ulvl' ind).
Proof.
  intros sub_conv u u'.
  unfold cmp_case_instance_gen, cmp_opt_variance.
  destruct ind_full_variance_gen as [| |v] => //.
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
    destruct ind_variance => //=.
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
  revert pb napp t t' e.
  apply (eq_term_upto_univ_napp_nested_rect Σ cmp_ulvl cmp_univ
    (fun pb napp t u => forall pb' napp',
      RelationClasses.subrelation (cmp_ulvl pb) (cmp_ulvl' pb') ->
      RelationClasses.subrelation (cmp_univ pb) (cmp_univ' pb') ->
      napp <= napp' ->
      eq_term_upto_univ_napp Σ cmp_ulvl' cmp_univ' pb' napp' t u)).
  all: intros; repeat match goal with H : (_ × _)%type |- _ => destruct H end.
  all: constructor.
  all: try solve [eauto using cmp_ulvl_instance_impl'].
  all: try match goal with
    | ih : forall pb' napp', _ -> _ -> _ ->
        eq_term_upto_univ_napp _ _ _ pb' napp' ?t ?u
      |- eq_term_upto_univ_napp _ _ _ _ _ ?t ?u =>
      apply ih; auto; lia
    end.
  all: try match goal with
    | a : All2 _ ?l ?l' |- All2 _ ?l ?l' =>
      eapply All2_impl; [exact a|]; cbn; intros ?? [? ih];
      apply ih; auto
    end.
  all: try solve [eapply cmp_global_instance_impl; [..|eassumption]; auto].
  all: try solve [eapply cmp_case_instance_impl; eauto].
  all: try match goal with
    | s : (_ + eq_case_decl_contexts _ _ _ _ _)%type |- _ =>
      destruct s as [s|s]; [left; eapply cmp_ulvl_instance_impl; eauto|right];
      exact (eq_case_decl_contexts_map _ (fun x y '(_, ih) =>
        ih Conv 0 univ_sub_conv sort_sub_conv (le_n 0)) _ _ _ s)
    end.
  all: match goal with
    | a : All2 _ ?l ?l' |- All2 _ ?l ?l' =>
      eapply All2_impl; [exact a|]; cbn;
      intuition auto
    end.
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
