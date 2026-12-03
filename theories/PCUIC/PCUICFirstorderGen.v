(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Program ssreflect ssrbool List.
From MetaRocq.Utils Require Import utils MRRelations.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive
  PCUICReduction PCUICLiftSubst PCUICSigmaCalculus PCUICClosed PCUICClosedTyp
  PCUICReflect PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICTyping PCUICGlobalEnv PCUICInversion PCUICGeneration
  PCUICConfluence PCUICConversion PCUICContextSubst PCUICSubstitution
  PCUICCumulativity PCUICSR PCUICSafeLemmata
  PCUICValidity PCUICPrincipality PCUICElimination
  PCUICOnFreeVars PCUICWellScopedCumulativity PCUICSN PCUICClassification
  PCUICArities PCUICSpine PCUICInductives PCUICInductiveInversion PCUICContexts PCUICFirstorder.
From MetaRocq.PCUIC Require PCUICWcbvEval.

(** First-order values of parameterised, nested, mutual and indexed inductive types. *)

Definition is_sort (t : term) :=
  match t with tUniv _ => true | _ => false end.

Definition assumption_ctxb (Γ : context) :=
  forallb (fun d => match decl_body d with None => true | Some _ => false end) Γ.

Lemma assumption_ctxb_spec Γ : assumption_ctxb Γ -> assumption_context Γ.
Proof.
  induction Γ as [|[na [b|] ty] Γ IH] => //=; [constructor|].
  move=> h; constructor; auto.
Qed.

(** Arities of propositions. Arguments headed by a parameter or inductive of such an arity
  are proofs. *)
Fixpoint is_prop_arity (t : term) : bool :=
  match t with
  | tProd _ _ b => is_prop_arity b
  | tLetIn _ _ _ b => is_prop_arity b
  | tUniv s => Universe.is_propositional s
  | _ => false
  end.

Lemma is_prop_arity_subst s k t : is_prop_arity t -> is_prop_arity (subst s k t).
Proof. induction t in k |- * => //=; eauto. Qed.

Lemma is_prop_arity_subst_instance u t : is_prop_arity t -> is_prop_arity (subst_instance u t).
Proof. induction t => //=. Qed.

Lemma is_prop_arity_red1 Σ Γ t u : red1 Σ Γ t u -> is_prop_arity t -> is_prop_arity u.
Proof.
  induction 1 => //=; eauto. all: try apply is_prop_arity_subst.
  destruct args using rev_case => //. now rewrite mkApps_app.
Qed.

Lemma is_prop_arity_red Σ Γ t u : red Σ Γ t u -> is_prop_arity t -> is_prop_arity u.
Proof.
  induction 1; eauto using is_prop_arity_red1.
Qed.

Lemma is_prop_arity_isArity t : is_prop_arity t -> isArity t.
Proof. induction t => //=. Qed.

Lemma isArity_destArity_None Γ t : isArity t -> destArity Γ t = None -> False.
Proof. induction t in Γ |- * => //=; eauto. Qed.

Lemma is_prop_arity_destArity Γ t : is_prop_arity t ->
  exists ctx s, destArity Γ t = Some (ctx, s) /\ Universe.is_propositional s.
Proof. induction t in Γ |- * => //=; eauto. Qed.

Definition prop_ind_gen (Σ : global_declarations) (i : inductive) :=
  match lookup_global Σ (inductive_mind i) with
  | Some (InductiveDecl m) =>
    match nth_error (ind_bodies m) (inductive_ind i) with
    | Some b => is_prop_arity (ind_type b)
    | None => false
    end
  | _ => false
  end.

(** Unconstrained argument positions: parameters of propositional, non-sort arity (the [P] of
  [sig]) and indices (the [n] of [vec A n]). *)
Definition free_arg_gen (Σ : global_declarations) (kn : kername) (j : nat) :=
  match lookup_global Σ kn with
  | Some (InductiveDecl m) =>
    match nth_error (List.rev (ind_params m)) j with
    | Some d => is_prop_arity (decl_type d) && ~~ is_sort (decl_type d)
    | None => true
    end
  | _ => false
  end.

Fixpoint env_head_args (t : term) : option (kername × nat) :=
  match t with
  | tInd i _ => Some (inductive_mind i, 0)
  | tApp f _ => option_map (fun '(kn, j) => (kn, S j)) (env_head_args f)
  | _ => None
  end.

(** Mode switch: [fo_proofs] allows proof fields. The global default allows them; with
  [fo_no_proofs] values carry no proofs, so their erasure is box-free and determines them. *)
Class fo_flags := { fo_proofs : bool }.
Definition fo_with_proofs : fo_flags := {| fo_proofs := true |}.
Definition fo_no_proofs : fo_flags := {| fo_proofs := false |}.
#[global] Existing Instance fo_with_proofs.

Section fo_scheme.
  Context (Σb : list (kername × bool)) (Σd : global_declarations) (ninds : nat) (params : context).

  Definition env_free_arg (f : term) :=
    match env_head_args f with
    | Some (kn, j) => free_arg_gen Σd kn j
    | None => false
    end.

  (** The block parameter [m] (context order) is of propositional, non-sort arity. *)
  Definition block_free_arg (m : nat) :=
    match nth_error params m with
    | Some d => is_prop_arity (decl_type d) && ~~ is_sort (decl_type d)
    | None => false
    end.

  Definition is_type_param (k : nat) (t : term) :=
    match t with
    | tRel x => (k <=? x) && (x <? k + #|params|) &&
      match nth_error params (x - k) with
      | Some d => is_sort (decl_type d)
      | None => false
      end
    | _ => false
    end.

  (** [Some None]: a first-order inductive of the environment, free at [env_free_arg];
    [Some (Some m)]: an inductive of the block still expecting [m] parameters, free at
    [block_free_arg]. Indices of the block are arbitrary. *)
  Fixpoint fo_spine (k : nat) (t : term) : option (option nat) :=
    match t with
    | tRel x =>
      if (k + #|params| <=? x) && (x <? k + #|params| + ninds) then Some (Some #|params|)
      else None
    | tInd (mkInd kn _) _ =>
      match plookup_env Σb kn with Some true => Some None | _ => None end
    | tApp f a =>
      let sch := is_type_param k a || isSome (fo_spine k a) in
      match fo_spine k f with
      | Some (Some 0) => Some (Some 0)
      | Some (Some (S m)) => if sch || block_free_arg m then Some (Some m) else None
      | Some None => if sch || env_free_arg f then Some None else None
      | None => None
      end
    | _ => None
    end.

  Definition fo_shead k t := isSome (fo_spine k t).

  (** Types of proofs. *)
  Fixpoint prop_head (k : nat) (t : term) : bool :=
    match t with
    | tRel x => (k <=? x) && (x <? k + #|params|) &&
      match nth_error params (x - k) with
      | Some d => is_prop_arity (decl_type d)
      | None => false
      end
    | tInd i _ => prop_ind_gen Σd i
    | tApp f _ => prop_head k f
    | _ => false
    end.

  Definition fo_scheme {fl : fo_flags} k t :=
    is_type_param k t || fo_shead k t || fo_proofs && prop_head k t.

End fo_scheme.

Definition firstorder_con_gen {fl : fo_flags} Σb Σd mind (c : constructor_body) :=
  assumption_ctxb c.(cstr_args) &&
  alli (fun k d => fo_scheme Σb Σd #|mind.(ind_bodies)| mind.(ind_params) k d.(decl_type)) 0
    (List.rev c.(cstr_args)).

Definition firstorder_oneind_gen {fl : fo_flags} Σb Σd mind (ind : one_inductive_body) :=
  forallb (firstorder_con_gen Σb Σd mind) ind.(ind_ctors) &&
  negb (Universe.is_propositional (ind_univ ind)).

Definition firstorder_mutind_gen {fl : fo_flags} Σb Σd (mind : mutual_inductive_body) :=
  ~~ (mind.(ind_finite) == CoFinite) &&
  assumption_ctxb mind.(ind_params) &&
  forallb (firstorder_oneind_gen Σb Σd mind) mind.(ind_bodies).

Fixpoint firstorder_env_gen' {fl : fo_flags} (Σ : global_declarations) :=
  match Σ with
  | nil => []
  | (nm, ConstantDecl _) :: Σ' => (nm, false) :: firstorder_env_gen' Σ'
  | (nm, InductiveDecl mind) :: Σ' =>
    let Σb := firstorder_env_gen' Σ' in
    (nm, firstorder_mutind_gen Σb Σ' mind) :: Σb
  end.

Definition firstorder_env_gen {fl : fo_flags} (Σ : global_env) := firstorder_env_gen' Σ.(declarations).

Definition firstorder_ind_gen {fl : fo_flags} (Σ : global_env) (i : inductive) :=
  plookup_env (firstorder_env_gen Σ) (inductive_mind i) = Some true.

(** First-order inductives applied to first-order types at their type parameters. *)
Inductive fo_type_inst {cf : checker_flags} {fl : fo_flags} (Σ : global_env_ext) : term -> Prop :=
| fo_type_inst_C T ind u args mdecl :
  Σ ;;; [] ⊢ T = mkApps (tInd ind u) args ->
  firstorder_ind_gen Σ ind ->
  lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
  (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
    nth_error (List.rev (firstn #|ind_params mdecl| args)) p = Some a ->
    fo_type_inst Σ a) ->
  fo_type_inst Σ T.

(** Positions erased to [tBox]. *)
Definition fo_erased (Σ : global_env) (t : term) : bool :=
  match (decompose_app t).1 with
  | tConstruct i _ _ => isPropositional Σ i
  | _ => true
  end.

(** Parameters are unconstrained, proof fields arbitrary (only if [fo_proofs]). *)
Inductive firstorder_value_gen {fl : fo_flags} (Σ : global_env) : term -> Prop :=
| firstorder_value_gen_C i n ui args mdecl idecl cdecl :
  declared_constructor Σ (i, n) mdecl idecl cdecl ->
  #|args| = ind_npars mdecl + context_assumptions (cstr_args cdecl) ->
  Forall (fun a => fo_proofs && fo_erased Σ a \/ firstorder_value_gen Σ a) (skipn (ind_npars mdecl) args) ->
  ~~ isPropositional Σ i ->
  ind_finite mdecl <> CoFinite ->
  firstorder_value_gen Σ (mkApps (tConstruct i n ui) args).

Lemma firstorder_value_gen_inds {fl : fo_flags} (Σ : global_env) (P : term -> Prop) :
  (forall i n ui args mdecl idecl cdecl,
    declared_constructor Σ (i, n) mdecl idecl cdecl ->
    #|args| = ind_npars mdecl + context_assumptions (cstr_args cdecl) ->
    Forall (fun a => fo_proofs && fo_erased Σ a \/ firstorder_value_gen Σ a) (skipn (ind_npars mdecl) args) ->
    Forall (fun a => fo_proofs && fo_erased Σ a \/ P a) (skipn (ind_npars mdecl) args) ->
    ~~ isPropositional Σ i ->
    ind_finite mdecl <> CoFinite ->
    P (mkApps (tConstruct i n ui) args)) ->
  forall t, firstorder_value_gen Σ t -> P t.
Proof.
  intros H. fix rec 2. intros t [i n ui args mdecl idecl cdecl d hl hf hp hfin].
  eapply H; eauto. clear -hf rec. induction hf as [|x l [hx|hx]]; constructor; eauto.
Qed.

(** Values without proof fields. *)
Inductive firstorder_value_nopf (Σ : global_env) : term -> Prop :=
| firstorder_value_nopf_C i n ui args mdecl idecl cdecl :
  declared_constructor Σ (i, n) mdecl idecl cdecl ->
  #|args| = ind_npars mdecl + context_assumptions (cstr_args cdecl) ->
  Forall (firstorder_value_nopf Σ) (skipn (ind_npars mdecl) args) ->
  ~~ isPropositional Σ i ->
  ind_finite mdecl <> CoFinite ->
  firstorder_value_nopf Σ (mkApps (tConstruct i n ui) args).

Lemma firstorder_value_nopf_inds (Σ : global_env) (P : term -> Prop) :
  (forall i n ui args mdecl idecl cdecl,
    declared_constructor Σ (i, n) mdecl idecl cdecl ->
    #|args| = ind_npars mdecl + context_assumptions (cstr_args cdecl) ->
    Forall (firstorder_value_nopf Σ) (skipn (ind_npars mdecl) args) ->
    Forall P (skipn (ind_npars mdecl) args) ->
    ~~ isPropositional Σ i ->
    ind_finite mdecl <> CoFinite ->
    P (mkApps (tConstruct i n ui) args)) ->
  forall t, firstorder_value_nopf Σ t -> P t.
Proof.
  intros H. fix rec 2. intros t [i n ui args mdecl idecl cdecl d hl hf hp hfin].
  eapply H; eauto. clear -hf rec. induction hf; constructor; eauto.
Qed.

Lemma firstorder_value_nopf_gen Σ t : firstorder_value_nopf Σ t -> firstorder_value_gen Σ t.
Proof.
  move: t. apply: firstorder_value_nopf_inds.
  intros i n ui args mdecl idecl cdecl hd hl _ IH hp hfin.
  econstructor; tea. eapply Forall_impl; tea. now right.
Qed.

Lemma plookup_env_gen_lookup_env {fl : fo_flags} {Σ : global_env} kn b :
  plookup_env (firstorder_env_gen Σ) kn = Some b ->
  ∑ Σ' decl, lookup_env Σ kn = Some decl ×
    strictly_extends_decls Σ' Σ ×
    match decl with
    | ConstantDecl _ => b = false
    | InductiveDecl mind => b = firstorder_mutind_gen (firstorder_env_gen Σ')
        (declarations Σ') mind
    end.
Proof.
  destruct Σ as [univs Σ retro].
  induction Σ; cbn => //.
  destruct a as [kn' d] => //. cbn.
  case: eqb_specT.
  * intros ->.
    destruct d => //; cbn; rewrite eqb_refl => [=] <-;
    exists {| ulvls := univs; declarations := Σ; retroknowledge := retro |};
    eexists; (split; [reflexivity|]); split => //;
    red; split => //; eexists (_ :: []); cbn; trea.
  * intros neq h.
    have h' : plookup_env (firstorder_env_gen' Σ) kn = Some b.
    { move: h. destruct d => /=; apply neqb in neq; rewrite (negbTE neq) //. }
    specialize (IHΣ h') as [Σ' [decl [Hdecl [ext' ?]]]].
    exists Σ', decl; split => //. split => //.
    destruct ext' as [equ [Σ'' eq] eqr]. split => //.
    eexists (_ :: Σ''). cbn in *. rewrite eq. trea.
Qed.

Lemma plookup_env_gen_Some_not_fresh {fl : fo_flags} g kn b :
  plookup_env (firstorder_env_gen' g) kn = Some b ->
  ~ PCUICGlobalMaps.fresh_global kn g.
Proof.
  induction g as [|[kn' d] g IH]; cbn => //.
  destruct d; cbn; case: eqb_specT.
  1,3: intros -> _ hf; depelim hf; now cbn in H.
  all: move=> neq hl hf; apply IH => //; now depelim hf.
Qed.

Lemma plookup_env_gen_extends {cf : checker_flags} {fl : fo_flags} {Σ Σ' : global_env} kn b :
  strictly_extends_decls Σ' Σ ->
  wf Σ ->
  plookup_env (firstorder_env_gen Σ') kn = Some b ->
  plookup_env (firstorder_env_gen Σ) kn = Some b.
Proof.
  intros [equ [Σ'' eq] eqr]. rewrite /firstorder_env_gen eq.
  clear equ eqr. intros []. clear o.
  rewrite eq in o0. clear eq. move: o0.
  generalize (declarations Σ'). clear Σ'.
  induction Σ''.
  - cbn => //.
  - cbn. destruct a as [kn' d] => //. intros gs ong.
    depelim ong. specialize (IHΣ'' _ ong).
    destruct o as [f ? ? ?].
    intros hl. specialize (IHΣ'' hl).
    eapply plookup_env_gen_Some_not_fresh in hl.
    destruct d; cbn; case: eqb_spec; try now intros neq.
    all: intros <-; apply fresh_global_app in f as []; contradiction.
Qed.

Section Mon.
  Context (Σd Σd' : global_declarations).
  Context (hd : forall kn d, lookup_global Σd kn = Some d -> lookup_global Σd' kn = Some d).

  Lemma prop_ind_gen_mon i : prop_ind_gen Σd i -> prop_ind_gen Σd' i.
  Proof.
    rewrite /prop_ind_gen. destruct (lookup_global Σd _) as [d|] eqn:hl => //.
    now rewrite (hd _ _ hl).
  Qed.

  Lemma free_arg_gen_mon kn j : free_arg_gen Σd kn j -> free_arg_gen Σd' kn j.
  Proof.
    rewrite /free_arg_gen. destruct (lookup_global Σd _) as [d|] eqn:hl => //.
    now rewrite (hd _ _ hl).
  Qed.

  Lemma env_free_arg_mon f : env_free_arg Σd f -> env_free_arg Σd' f.
  Proof.
    rewrite /env_free_arg. destruct env_head_args as [[]|] => //. apply free_arg_gen_mon.
  Qed.

  Lemma fo_spine_mon Σb Σb' n params k t r :
    (forall kn, plookup_env Σb kn = Some true -> plookup_env Σb' kn = Some true) ->
    fo_spine Σb Σd n params k t = Some r -> fo_spine Σb' Σd' n params k t = Some r.
  Proof.
    intros hle. induction t in r |- * => //=.
    - case h1: (fo_spine Σb Σd n params k t1) => [r1|] //.
      rewrite (IHt1 _ h1).
      have hsch : is_type_param params k t2 || isSome (fo_spine Σb Σd n params k t2) ->
        is_type_param params k t2 || isSome (fo_spine Σb' Σd' n params k t2).
      { move/orP => [->|] //. case h2: (fo_spine Σb Σd n params k t2) => [o|] // _.
        now rewrite (IHt2 _ h2) orb_true_r. }
      destruct r1 as [[|m]|] => //.
      + case: ifP => // /orP [h|h] [= <-].
        * now rewrite hsch.
        * now rewrite h orb_true_r.
      + case: ifP => // /orP [h|h] [= <-].
        * now rewrite hsch.
        * now rewrite (env_free_arg_mon _ h) orb_true_r.
    - destruct ind as [kn i]. destruct plookup_env as [[]|] eqn:hl => //.
      now rewrite (hle _ hl).
  Qed.

  Lemma fo_shead_mon Σb Σb' n params k t :
    (forall kn, plookup_env Σb kn = Some true -> plookup_env Σb' kn = Some true) ->
    fo_shead Σb Σd n params k t -> fo_shead Σb' Σd' n params k t.
  Proof.
    rewrite /fo_shead => hle. destruct fo_spine eqn:h => //.
    now rewrite (fo_spine_mon _ _ _ _ _ _ _ hle h).
  Qed.

  Lemma prop_head_mon params k t : prop_head Σd params k t -> prop_head Σd' params k t.
  Proof.
    induction t => //=. apply prop_ind_gen_mon.
  Qed.

  Lemma firstorder_mutind_gen_mon_fl (fl fl' : fo_flags) Σb Σb' m :
    (@fo_proofs fl -> @fo_proofs fl') ->
    (forall kn, plookup_env Σb kn = Some true -> plookup_env Σb' kn = Some true) ->
    firstorder_mutind_gen (fl := fl) Σb Σd m -> firstorder_mutind_gen (fl := fl') Σb' Σd' m.
  Proof.
    intros hfl hle. rewrite /firstorder_mutind_gen.
    move/andP => [/andP [-> ->]] /=. apply forallb_impl => x _.
    rewrite /firstorder_oneind_gen.
    move/andP => [h ->] /=; rewrite andb_true_r.
    eapply forallb_impl; tea => c _.
    rewrite /firstorder_con_gen. move/andP => [-> h'] /=.
    eapply alli_impl; tea => i d. rewrite /fo_scheme.
    move/orP => [/orP [->|h'']|h''] //.
    - now rewrite (fo_shead_mon _ _ _ _ _ _ hle h'') orb_true_r.
    - move/andP: h'' => [/hfl hp /prop_head_mon h''].
      now rewrite hp h'' !orb_true_r.
  Qed.

  Lemma firstorder_mutind_gen_mon {fl : fo_flags} Σb Σb' m :
    (forall kn, plookup_env Σb kn = Some true -> plookup_env Σb' kn = Some true) ->
    firstorder_mutind_gen Σb Σd m -> firstorder_mutind_gen Σb' Σd' m.
  Proof. exact (firstorder_mutind_gen_mon_fl fl fl Σb Σb' m id). Qed.
End Mon.

Lemma lookup_global_strictly_extends {cf : checker_flags} {Σ Σ' : global_env} kn d :
  strictly_extends_decls Σ' Σ ->
  wf Σ ->
  lookup_global (declarations Σ') kn = Some d -> lookup_global (declarations Σ) kn = Some d.
Proof.
  intros [equ [Σ'' eq] eqr]. rewrite eq.
  clear equ eqr. intros []. clear o.
  rewrite eq in o0. clear eq. move: o0.
  generalize (declarations Σ'). clear Σ'.
  induction Σ'' as [|[kn' d'] Σ'' IH] => //= gs ong hl.
  depelim ong. destruct o as [f ? ? ?].
  specialize (IH _ ong hl).
  case: eqb_specT => [e|_] //.
  exfalso. cbn in e. subst kn'. now apply (lookup_global_Some_fresh _ _ _ IH).
Qed.

Lemma firstorder_ind_gen_spec {cf : checker_flags} {fl : fo_flags} {Σ : global_env} {wfΣ : wf Σ} kn :
  plookup_env (firstorder_env_gen Σ) kn = Some true ->
  ∑ mind, lookup_env Σ kn = Some (InductiveDecl mind) ×
    firstorder_mutind_gen (firstorder_env_gen Σ) (declarations Σ) mind.
Proof.
  move/plookup_env_gen_lookup_env => [Σ' [decl [hl [ext hb]]]].
  destruct decl as [|m] => //. exists m; split => //.
  unshelve eapply (firstorder_mutind_gen_mon (declarations Σ') (declarations Σ) _ (firstorder_env_gen Σ')).
  - intros kn' d h. exact (lookup_global_strictly_extends kn' d ext wfΣ h).
  - intros kn' h. exact (plookup_env_gen_extends kn' true ext wfΣ h).
  - now rewrite -hb.
Qed.

Section Spec.
  Context {cf : checker_flags} {fl : fo_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

  Lemma fo_type_inst_conv T T' :
    Σ ;;; [] ⊢ T = T' -> fo_type_inst Σ T' -> fo_type_inst Σ T.
  Proof.
    intros c h. inversion h as [T'' ind u args mdecl c' hfo hl hpars]; subst.
    econstructor. 2-4: tea. eapply ws_cumul_pb_trans; tea.
  Qed.

  Lemma context_subst_assumptions_rev Γ a s :
    context_subst Γ a s -> assumption_context Γ -> s = List.rev a.
  Proof.
    induction 1; intros ha; cbn => //.
    - depelim ha. rewrite rev_app_distr /= IHX //.
    - depelim ha.
  Qed.

  Lemma fo_type_inst_inv t T :
    Σ ;;; [] |- t : T -> fo_type_inst Σ T ->
    exists ind u args mdecl, ∥ Σ ;;; [] |- t : mkApps (tInd ind u) args ∥ /\
      firstorder_ind_gen Σ ind /\
      lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) /\
      (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
        nth_error (List.rev (firstn #|ind_params mdecl| args)) p = Some a ->
        fo_type_inst Σ a).
  Proof.
    intros ht hT. inversion hT as [T' ind u args mdecl c hfo hl hpars]; subst.
    eapply ws_cumul_pb_Ind_r_inv in c as [u' [l' [red _ conv]]].
    exists ind, u', l', mdecl. split; [sq; eapply type_reduction; tea; apply red|].
    split => //. split => //.
    intros p d a hp hs hn.
    have conv' : ws_cumul_pb_terms Σ [] (List.rev (firstn #|ind_params mdecl| l'))
      (List.rev (firstn #|ind_params mdecl| args)).
    { eapply All2_rev. now eapply All2_firstn. }
    destruct (All2_nth_error_Some _ _ conv' hn) as [a' [hn' ca]].
    eapply fo_type_inst_conv; tea. eapply hpars; tea.
  Qed.

  Lemma fo_type_inst_mkApps ind u l :
    closedn 0 (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    Forall (fo_type_inst Σ) l ->
    fo_type_inst Σ (mkApps (tInd ind u) l).
  Proof.
    intros cl hfo hl.
    destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hfo) as [mind [hlk _]].
    econstructor; tea.
    - apply ws_cumul_pb_refl; [now cbn|]. now eapply closedn_on_free_vars.
    - intros p d a _ _ hn. eapply nth_error_In in hn.
      apply in_rev in hn. eapply Forall_forall in hl; [exact hl|].
      rewrite -(firstn_skipn #|ind_params mind| l). apply in_or_app; now left.
  Qed.

  Lemma fo_type_inst_mkApps_pars ind u l mdecl :
    closedn 0 (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
    Forall (fo_type_inst Σ) (firstn #|ind_params mdecl| l) ->
    fo_type_inst Σ (mkApps (tInd ind u) l).
  Proof.
    intros cl hfo hlk hl.
    econstructor; tea.
    - apply ws_cumul_pb_refl; [now cbn|]. now eapply closedn_on_free_vars.
    - intros p d a _ _ hn. eapply nth_error_In in hn.
      apply in_rev in hn. eapply Forall_forall in hl; [exact hl|exact hn].
  Qed.

  Lemma isType_mkApps_Ind_pars ind u l mdecl :
    isType Σ [] (mkApps (tInd ind u) l) ->
    lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
    assumption_context (ind_params mdecl) ->
    #|firstn #|ind_params mdecl| l| = #|ind_params mdecl| ×
    subslet Σ [] (List.rev (firstn #|ind_params mdecl| l)) (subst_instance u (ind_params mdecl)).
  Proof.
    intros hty hl ha.
    have hty' := hty. destruct hty' as (_ & s0 & Hs & _).
    eapply PCUICValidity.inversion_mkApps in Hs as [A' [hA _]].
    eapply inversion_Ind in hA as (mdecl' & idecl & wfΓ & decl & cu & _); auto.
    have dm : declared_minductive Σ (inductive_mind ind) mdecl'.
    { exact decl.p1. }
    have em : mdecl' = mdecl.
    { unshelve epose proof (dm_ := declared_minductive_to_gen dm); eauto.
      red in dm_. rewrite hl in dm_. now injection dm_. }
    subst mdecl'.
    destruct (isType_mkApps_Ind_inv wfΣ decl wfΓ hty) as [parsubst [argsubst [sp _ hlen _ _]]].
    have hnp : ind_npars mdecl = #|ind_params mdecl|.
    { rewrite (declared_minductive_ind_npars dm). now apply assumption_context_length. }
    rewrite hnp in sp hlen.
    split => //.
    have e := context_subst_assumptions_rev _ _ _ (inst_ctx_subst sp)
      (assumption_context_subst_instance _ _ ha).
    rewrite -e. exact (inst_subslet sp).
  Qed.

  Lemma fo_type_inst_mkApps_gen ind u l mdecl :
    isType Σ [] (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
    (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
      nth_error (List.rev (firstn #|ind_params mdecl| l)) p = Some a ->
      isType Σ [] a -> fo_type_inst Σ a) ->
    fo_type_inst Σ (mkApps (tInd ind u) l).
  Proof.
    intros hty hfo hlk hl.
    destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hfo) as [m [hlk' hm]].
    rewrite hlk in hlk'. injection hlk' as <-.
    have ha : assumption_context (ind_params mdecl).
    { move/andP: hm => [/andP [_ ha] _]. now apply assumption_ctxb_spec. }
    destruct (isType_mkApps_Ind_pars _ _ _ _ hty hlk ha) as [hlen sl].
    econstructor; tea.
    - apply ws_cumul_pb_refl; [now cbn|]. now eapply isType_is_open_term.
    - intros p d a hp hs hn. eapply hl; tea.
      have hp' : nth_error (subst_instance u (ind_params mdecl)) p = Some (map_decl (subst_instance u) d).
      { rewrite /subst_instance /= /subst_instance_context /map_context nth_error_map hp //. }
      destruct (subslet_nth_error sl hp') as [t [ht [tyt _]]].
      rewrite hn in ht. injection ht as <-.
      move: tyt. cbn. destruct (decl_type d) => //= tyt.
      now eapply has_univ_isType.
  Qed.

  (** Arguments at parameters of non-sort type are unconstrained. *)
  Lemma fo_type_inst_mkApps_free ind u l mdecl :
    isType Σ [] (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
    (forall j a, j < #|ind_params mdecl| -> nth_error l j = Some a ->
      (isType Σ [] a -> fo_type_inst Σ a) \/
      exists d, nth_error (ind_params mdecl) (#|ind_params mdecl| - S j) = Some d /\
        ~~ is_sort (decl_type d)) ->
    fo_type_inst Σ (mkApps (tInd ind u) l).
  Proof.
    intros hty hfo hlk hl.
    destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hfo) as [m [hlk' hm]].
    rewrite hlk in hlk'. injection hlk' as <-.
    have ha : assumption_context (ind_params mdecl).
    { move/andP: hm => [/andP [_ ha] _]. now apply assumption_ctxb_spec. }
    destruct (isType_mkApps_Ind_pars _ _ _ _ hty hlk ha) as [hlen _].
    eapply fo_type_inst_mkApps_gen; tea.
    intros p d a hp hs hn hta.
    have hpm : p < #|ind_params mdecl| by apply nth_error_Some_length in hp.
    rewrite nth_error_rev_inv in hn; [lia|].
    rewrite hlen in hn. apply nth_error_firstn in hn.
    destruct (hl (#|ind_params mdecl| - S p) a ltac:(lia) hn) as [h|[d' [hd' hs']]]; [now apply h|].
    exfalso. have e : #|ind_params mdecl| - S (#|ind_params mdecl| - S p) = p by lia.
    rewrite e hp in hd'. injection hd' as <-. now rewrite hs in hs'.
  Qed.

  Lemma fo_type_inst_mkApps_env ind u l :
    isType Σ [] (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    (forall j a, nth_error l j = Some a ->
      (isType Σ [] a -> fo_type_inst Σ a) \/ free_arg_gen (declarations Σ) (inductive_mind ind) j) ->
    fo_type_inst Σ (mkApps (tInd ind u) l).
  Proof.
    intros hty hfo hl.
    destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hfo) as [m [hlk hm]].
    eapply fo_type_inst_mkApps_free; tea.
    intros j a hj hn. destruct (hl _ _ hn) as [h|h]; [now left|right].
    move: h. rewrite /free_arg_gen.
    change (lookup_global (declarations Σ)) with (lookup_env Σ). rewrite hlk.
    rewrite nth_error_rev_inv; [lia|].
    case hd: (nth_error (ind_params m) _) => [d|].
    - move/andP => [_ h]. now exists d.
    - apply nth_error_None in hd. lia.
  Qed.

  Lemma fo_type_inst_mkApps_pars' ind u l mdecl :
    isType Σ [] (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
    Forall (fun a => isType Σ [] a -> fo_type_inst Σ a) (firstn #|ind_params mdecl| l) ->
    fo_type_inst Σ (mkApps (tInd ind u) l).
  Proof.
    intros hty hfo hlk hl.
    eapply fo_type_inst_mkApps_gen; tea.
    intros p d a _ _ hn. eapply nth_error_In in hn.
    apply in_rev in hn. eapply Forall_forall in hl; [exact hl|exact hn].
  Qed.

  Lemma type_mkApps_prop_arity (wfe : wf_ext Σ) Γ h Ar args :
    Σ ;;; Γ |- h : Ar -> is_prop_arity Ar -> isType Σ Γ (mkApps h args) ->
    exists s, ∥ Σ ;;; Γ |- mkApps h args : tUniv s ∥ /\ Universe.is_propositional s.
  Proof.
    intros hAr hpa (_ & s0 & Hs & _).
    eapply PCUICValidity.inversion_mkApps in Hs as [A [hA sp]].
    destruct (principal_type _ wfe hA) as [P hP].
    destruct (hP _ hA) as [cPA hP'].
    destruct (hP _ hAr) as [cPAr _].
    have [ar [[red] isar]] : Is_conv_to_Arity Σ Γ P.
    { eapply invert_cumul_arity_r; tea. now apply is_prop_arity_isArity. }
    have har : Σ ;;; Γ |- h : ar by eapply type_reduction; [exact hP'|exact (clrel_rel red)].
    have car : Σ ;;; Γ ⊢ ar ≤ Ar.
    { etransitivity; [eapply red_ws_cumul_pb_inv; exact red|exact cPAr]. }
    destruct (destArity [] ar) as [[ctx sc]|] eqn:da.
    2:{ exfalso. now eapply isArity_destArity_None. }
    have := invert_cumul_arity_l (wfΣ := wfe) _ _ _ car. rewrite da.
    intros X. destruct X as [T' [ctx' [s' [rT' daT' _ leq]]]].
    have pT' := is_prop_arity_red _ _ _ _ (clrel_rel rT') hpa.
    destruct (is_prop_arity_destArity [] T' pT') as [ctx'' [s'' [daT'' ps'']]].
    rewrite daT' in daT''. injection daT'' as -> ->.
    have psc : Universe.is_propositional sc by destruct sc as [[] ?], s'' as [[] ?]; cbn in leq, ps'' |- *.
    exists sc; split => //. constructor.
    have ear := destArity_spec_Some _ _ _ _ da. cbn in ear. rewrite ear in har.
    have sp' : typing_spine Σ Γ ar args (tUniv s0).
    { eapply typing_spine_strengthen; tea.
      - now eapply validity in har.
      - etransitivity; [eapply red_ws_cumul_pb_inv; exact red|exact cPA]. }
    rewrite ear in sp'.
    eapply arity_typing_spine in sp' as [_ _ [inst spi]].
    eapply type_mkApps_arity; tea.
    eapply arity_spine_it_mkProd_or_LetIn_Univ; tea.
    - eapply validity, isType_it_mkProd_or_LetIn_inv in har as (_ & ? & Hsc & _).
      now eapply inversion_Univ in Hsc as (_ & ? & _).
    - reflexivity.
  Qed.

  Context (Σb : list (kername × bool)) (Σd : global_declarations) (n : nat) (params : context)
    (mind : kername) (u : Instance.t) (iss ps : list term).
  Context (wfe : wf_ext Σ) (hΣb : forall kn, plookup_env Σb kn = Some true ->
    plookup_env (firstorder_env_gen Σ) kn = Some true)
    (hΣd : forall kn d, lookup_global Σd kn = Some d -> lookup_global (declarations Σ) kn = Some d)
    (hmind : plookup_env (firstorder_env_gen Σ) mind = Some true)
    (his : #|iss| = n)
    (hisind : forall b t, nth_error iss b = Some t -> exists j ui, t = tInd (mkInd mind j) ui)
    (hmindp : forall m, lookup_env Σ mind = Some (InductiveDecl m) -> ind_params m = params)
    (hps : #|ps| = #|params|)
    (hpars : forall p d a, nth_error params p = Some d -> is_sort (decl_type d) ->
      nth_error ps p = Some a -> fo_type_inst Σ a)
    (hppars : forall p d a, nth_error params p = Some d -> is_prop_arity (decl_type d) ->
      nth_error ps p = Some a -> exists Ar, ∥ Σ ;;; [] |- a : Ar ∥ /\ is_prop_arity Ar).

  Definition fo_inst s k A := subst0 s (subst ps k (subst iss (#|params| + k) (subst_instance u A))).

  Lemma is_type_param_inst s k A :
    #|s| = k -> is_type_param params k A -> fo_type_inst Σ (fo_inst s k A).
  Proof.
    intros hs. destruct A => //=. move/andP => [/andP [/Nat.leb_le h1 /Nat.ltb_lt h2]].
    destruct nth_error as [d|] eqn:hd => // hsort.
    rewrite /fo_inst. have -> : subst_instance u (tRel n0) = tRel n0 by reflexivity.
    rewrite subst_rel_lt; [lia|].
    destruct (nth_error ps (n0 - k)) as [a|] eqn:ha.
    2:{ apply nth_error_None in ha. lia. }
    rewrite (subst_rel_eq _ _ _ _ _ ha); [lia|].
    rewrite simpl_subst_k //. eapply hpars; tea.
  Qed.

  Lemma fo_type_inst_mkApps_blk ind ui l :
    isType Σ [] (mkApps (tInd ind ui) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    inductive_mind ind = mind ->
    (forall j a, j < #|params| -> nth_error l j = Some a ->
      (isType Σ [] a -> fo_type_inst Σ a) \/ block_free_arg params (#|params| - S j)) ->
    fo_type_inst Σ (mkApps (tInd ind ui) l).
  Proof.
    intros hty hfo hm hl.
    destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hfo) as [m' [hlk _]].
    have ep := hmindp m' ltac:(now rewrite -hm).
    eapply fo_type_inst_mkApps_free; tea.
    rewrite ep. intros j a hj hn. destruct (hl _ _ hj hn) as [h|h]; [now left|right].
    move: h. rewrite /block_free_arg. case: (nth_error params _) => [d|] //.
    move/andP => [_ h]. now exists d.
  Qed.

  Lemma fo_spine_inst s k A r :
    #|s| = k -> fo_spine Σb Σd n params k A = Some r ->
    exists ind ui l, fo_inst s k A = mkApps (tInd ind ui) l /\
      plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true /\
      match r with
      | None => env_head_args A = Some (inductive_mind ind, #|l|) /\
        forall j a, nth_error l j = Some a ->
          (isType Σ [] a -> fo_type_inst Σ a) \/ free_arg_gen (declarations Σ) (inductive_mind ind) j
      | Some m => inductive_mind ind = mind /\ m = #|params| - #|l| /\
        forall j a, j < #|params| -> nth_error l j = Some a ->
          (isType Σ [] a -> fo_type_inst Σ a) \/ block_free_arg params (#|params| - S j)
      end.
  Proof.
    intros hs. induction A in r |- * => //=.
    - case: ifP => // /andP [/Nat.leb_le h1 /Nat.ltb_lt h2] [= <-].
      destruct (nth_error iss (n0 - (#|params| + k))) as [t|] eqn:ht.
      2:{ apply nth_error_None in ht. lia. }
      destruct (hisind _ _ ht) as [j [ui ->]].
      exists (mkInd mind j), ui, []. split.
      { rewrite /fo_inst. have -> : subst_instance u (tRel n0) = tRel n0 by reflexivity.
        rewrite (subst_rel_eq _ _ _ _ _ ht); [lia|]. reflexivity. }
      split; [exact hmind|]. cbn. split; [reflexivity|]. split; [lia|].
      by move=> [|j'] a _.
    - case hf: (fo_spine Σb Σd n params k A1) => [r1|] // hr.
      destruct (IHA1 _ hf) as [ind [ui [l [eq [hl hfo]]]]].
      have hsch : is_type_param params k A2 || isSome (fo_spine Σb Σd n params k A2) ->
        isType Σ [] (fo_inst s k A2) -> fo_type_inst Σ (fo_inst s k A2).
      { move/orP => [ha|]; [now intros; apply is_type_param_inst|].
        case ha: (fo_spine Σb Σd n params k A2) => [r2|] // _ hty.
        destruct (IHA2 _ ha) as [ind' [ui' [l' [eq' [hl' hfo']]]]].
        rewrite eq' in hty |- *. destruct r2 as [m'|].
        - destruct hfo' as [hm' [_ hfo']]. now eapply fo_type_inst_mkApps_blk.
        - apply fo_type_inst_mkApps_env => //. apply hfo'. }
      exists ind, ui, (l ++ [fo_inst s k A2]).
      have eqa : fo_inst s k (tApp A1 A2) = mkApps (tInd ind ui) (l ++ [fo_inst s k A2]).
      { rewrite mkApps_app -eq. reflexivity. }
      split; [exact eqa|]. split; [exact hl|].
      destruct r1 as [[|m]|].
      + move: hr => [= <-].
        destruct hfo as [hm [hfo1 hfo2]]. repeat split => //.
        * rewrite length_app /=. lia.
        * intros j a hj hn. apply hfo2 => //. rewrite nth_error_app_lt // in hn. lia.
      + move: hr. case: ifP => // hs' [= <-].
        destruct hfo as [hm [hfo1 hfo2]]. repeat split => //.
        * rewrite length_app /=. lia.
        * intros j a hj hn.
          destruct (Nat.lt_ge_cases j #|l|) as [lt|ge].
          { rewrite nth_error_app_lt // in hn. now apply hfo2. }
          rewrite nth_error_app_ge // in hn.
          destruct (j - #|l|) as [|[]] eqn:ej; cbn in hn; try discriminate. injection hn as <-.
          move/orP: hs' => [h|h]; [left; now apply hsch|right].
          have -> : #|params| - S j = m by lia. exact h.
      + move: hr. case: ifP => // hs' [= <-].
        destruct hfo as [hea hfo]. split.
        * cbn. rewrite hea /=. now rewrite length_app /= Nat.add_1_r.
        * intros j a hj.
          destruct (Nat.lt_ge_cases j #|l|) as [lt|ge].
          { rewrite nth_error_app_lt // in hj. now apply hfo. }
          rewrite nth_error_app_ge // in hj.
          destruct (j - #|l|) as [|[]] eqn:ej; cbn in hj; try discriminate. injection hj as <-.
          have -> : j = #|l| by lia.
          move/orP: hs' => [h|h]; [left; now apply hsch|right].
          move: h. rewrite /env_free_arg hea. apply free_arg_gen_mon, hΣd.
    - destruct ind as [kn j] => /=. case hl: (plookup_env Σb kn) => [[]|] // [= <-].
      exists (mkInd kn j), (subst_instance u ui), []. split => //. split.
      + exact (hΣb _ hl).
      + split => //. intros [] ? [=].
  Qed.

  Lemma prop_head_inst s k A :
    #|s| = k -> prop_head Σd params k A ->
    exists h args, fo_inst s k A = mkApps h args /\
      ((exists Ar, ∥ Σ ;;; [] |- h : Ar ∥ /\ is_prop_arity Ar) \/
       (exists i ui, h = tInd i ui /\ prop_ind_gen (declarations Σ) i)).
  Proof.
    intros hs. induction A => //=.
    - move/andP => [/andP [/Nat.leb_le h1 /Nat.ltb_lt h2]].
      destruct nth_error as [d|] eqn:hd => // hpa.
      destruct (nth_error ps (n0 - k)) as [a|] eqn:ha.
      2:{ apply nth_error_None in ha. apply nth_error_Some_length in hd. lia. }
      exists a, []. split.
      + rewrite /fo_inst. have -> : subst_instance u (tRel n0) = tRel n0 by reflexivity.
        rewrite subst_rel_lt; [lia|].
        rewrite (subst_rel_eq _ _ _ _ _ ha); [lia|].
        rewrite simpl_subst_k //.
      + left. eapply hppars; tea.
    - intros h. destruct (IHA1 h) as [hd [args [eq hh]]].
      exists hd, (args ++ [fo_inst s k A2]). split => //.
      rewrite mkApps_app -eq. reflexivity.
    - intros h. exists (tInd ind (subst_instance u ui)), []. split => //.
      right. do 2 eexists; split; [reflexivity|]. exact (prop_ind_gen_mon _ _ hΣd _ h).
  Qed.

  Lemma prop_head_type s k A :
    #|s| = k -> isType Σ [] (fo_inst s k A) -> prop_head Σd params k A ->
    exists s', ∥ Σ ;;; [] |- fo_inst s k A : tUniv s' ∥ /\ Universe.is_propositional s'.
  Proof.
    intros hs hty hp.
    destruct (prop_head_inst s k A hs hp) as [h [args [eq [[Ar [[hAr] hpa]]|[i [ui [-> hi]]]]]]];
      rewrite eq in hty |- *.
    - eapply type_mkApps_prop_arity; tea.
    - have hty' := hty. destruct hty' as (_ & s0 & Hs & _).
      eapply PCUICValidity.inversion_mkApps in Hs as [A' [hA _]].
      eapply inversion_Ind in hA as (mdecl & idecl & wfΓ & decl & cu & _); auto.
      eapply type_mkApps_prop_arity; tea.
      + eapply type_Ind; tea.
      + apply is_prop_arity_subst_instance.
        unshelve epose proof (decl_ := declared_inductive_to_gen decl); eauto.
        destruct decl_ as [d1 d2]. red in d1.
        move: hi. rewrite /prop_ind_gen. change (lookup_global (declarations Σ)) with (lookup_env Σ).
        now rewrite d1 d2.
  Qed.

  Lemma fo_scheme_inst s k A :
    #|s| = k -> isType Σ [] (fo_inst s k A) ->
    fo_scheme Σb Σd n params k A ->
    fo_type_inst Σ (fo_inst s k A) \/ fo_proofs /\
    exists s', ∥ Σ ;;; [] |- fo_inst s k A : tUniv s' ∥ /\ Universe.is_propositional s'.
  Proof.
    intros hs hty. move/orP => [/orP [h|h]|/andP [hp h]]; [now left; apply is_type_param_inst| |
      now right; split => //; apply prop_head_type].
    left.
    move: h. rewrite /fo_shead. case h: (fo_spine Σb Σd n params k A) => [r|] // _.
    destruct (fo_spine_inst s k A r hs h) as [ind [ui [l [eq [hl hfo]]]]].
    rewrite eq in hty |- *. destruct r as [m|].
    - destruct hfo as [hm [_ hfo]]. now eapply fo_type_inst_mkApps_blk.
    - apply fo_type_inst_mkApps_env => //. apply hfo.
  Qed.

  Lemma fo_fields (Δ : context) s :
    subslet Σ [] s (subst_context ps 0 (subst_context iss #|params| (subst_instance u Δ))) ->
    assumption_context Δ ->
    alli (fun k d => fo_scheme Σb Σd n params k (decl_type d)) 0 (List.rev Δ) ->
    Forall (fun f => exists F, ∥ Σ ;;; [] |- f : F ∥ /\ (fo_type_inst Σ F \/ fo_proofs /\
      exists s', ∥ Σ ;;; [] |- F : tUniv s' ∥ /\ Universe.is_propositional s')) s.
  Proof.
    induction Δ as [|d Δ IH] in s |- *.
    - intros sl _ _. cbn in sl. depelim sl. constructor.
    - intros sl ha hal. depelim ha.
      have e : subst_instance u (vass na t :: Δ) = vass na (subst_instance u t) :: subst_instance u Δ
        by reflexivity.
      rewrite e !subst_context_snoc in sl.
      cbn [subst_decl map_decl option_map decl_body decl_type decl_name] in sl.
      depelim sl.
      have eq1 : #|subst_context iss #|params| (subst_instance u Δ)| + 0 = #|Δ| by len.
      have eq2 : #|subst_instance u Δ| + #|params| = #|params| + #|Δ| by len; lia.
      rewrite eq1 eq2 in t1.
      have hs : #|s| = #|Δ| by rewrite (subslet_length sl); len.
      rewrite /= alli_app /= in hal. move/andP: hal => [hal /andP [hd _]].
      rewrite List.length_rev in hd.
      constructor.
      + exists (fo_inst s #|Δ| t); split; [now sq|].
        apply fo_scheme_inst => //. now eapply validity.
        cbn in hd. now rewrite Nat.add_0_r in hd.
      + now apply IH.
  Qed.

End Spec.
Lemma firstorder_ind_gen_propositional {cf : checker_flags} {fl : fo_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  i mind oind :
  declared_inductive Σ i mind oind ->
  firstorder_ind_gen Σ i ->
  ~~ isPropositional Σ i /\ ind_finite mind <> CoFinite.
Proof.
  intros d h. unshelve epose proof (d_ := declared_inductive_to_gen d); eauto.
  pose proof d_ as [d1 d2]. red in d1.
  destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ h) as [m [hl hm]].
  rewrite d1 in hl. injection hl as <-.
  move/andP: hm => [/andP [hfin _] hb]. split.
  - rewrite /isPropositional /lookup_inductive /lookup_inductive_gen /lookup_minductive_gen d1 d2.
    eapply forallb_nth_error in hb; tea. erewrite d2 in hb. cbn in hb.
    move/andP: hb => [_ hs].
    eapply PCUICInductives.declared_inductive_type in d.
    rewrite d /isPropositionalArity destArity_it_mkProd_or_LetIn //.
  - intros e. by rewrite e eqb_refl in hfin.
Qed.

Section SpecMain.
  Context {cf : checker_flags} {fl : fo_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {wfe : wf_ext Σ}.

  Lemma proof_construct_propositional ind n u args T s :
    Σ ;;; [] |- mkApps (tConstruct ind n u) args : T -> Σ ;;; [] |- T : tUniv s ->
    Universe.is_propositional s -> isPropositional Σ ind.
  Proof.
    intros HT Ts isp.
    unfold isPropositional.
    eapply PCUICValidity.inversion_mkApps in HT as (? & ? & ?); auto.
    eapply inversion_Construct in t as (? & ? & ? & ? & ? & ? & ?); auto.
    unshelve epose proof (d_ := declared_constructor_to_gen d); eauto.
    unfold lookup_inductive. rewrite (declared_inductive_lookup_gen d_.p1).
    destruct (on_declared_constructor d).
    destruct p as [onind oib].
    rewrite oib.(ind_arity_eq).
    rewrite /isPropositionalArity !destArity_it_mkProd_or_LetIn /=.
    eapply PCUICSpine.typing_spine_strengthen in t0; eauto.
    unfold type_of_constructor in t0.
    destruct s0 as [indctors [nthcs onc]].
    rewrite onc.(cstr_eq) in t0.
    rewrite !PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn !PCUICLiftSubst.subst_it_mkProd_or_LetIn in t0.
    len in t0.
    rewrite subst_cstr_concl_head in t0. destruct d as [decli declc].
    destruct decli as [declm decli]. now eapply nth_error_Some_length.
    rewrite -it_mkProd_or_LetIn_app in t0.
    eapply PCUICElimination.typing_spine_proofs in Ts; eauto.
    destruct Ts as [_ Hs].
    specialize (Hs _ _ d c) as [Hs _].
    specialize (Hs isp). move: isp Hs.
    by destruct s as [[] ?], (ind_univ x1) as [[] ?].
    eapply validity. econstructor; tea.
  Qed.

  Lemma proof_fo_erased t T s :
    Σ ;;; [] |- t : T -> Σ ;;; [] |- T : tUniv s -> Universe.is_propositional s -> fo_erased Σ t.
  Proof.
    intros ht hT hs. rewrite /fo_erased.
    destruct (decompose_app t) as [hd l] eqn:da. cbn.
    destruct hd => //.
    apply decompose_app_inv in da. subst t.
    eapply proof_construct_propositional; tea.
  Qed.

  Lemma fo_gen_construct ind n ui args i u targs mdecl :
    Σ ;;; [] |- mkApps (tConstruct ind n ui) args : mkApps (tInd i u) targs ->
    firstorder_ind_gen Σ i ->
    lookup_env Σ (inductive_mind i) = Some (InductiveDecl mdecl) ->
    (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
      nth_error (List.rev (firstn #|ind_params mdecl| targs)) p = Some a -> fo_type_inst Σ a) ->
    Forall (fun a => forall T, Σ ;;; [] |- a : T -> fo_type_inst Σ T ->
      firstorder_value_gen Σ a) args ->
    firstorder_value_gen Σ (mkApps (tConstruct ind n ui) args).
  Proof.
    intros Hty Hfo Hl Hpars IH.
    move: (Construct_Ind_ind_eq' wfΣ Hty) => [mdecl' [idecl [cdecl H]]].
    destruct H as [decl [[[[[ei _] _] _] hlen]
      [parsubst [argsubst [parsubst' [argsubst' [sp _ sa _ [s [_ [cpars _]]]]]]]]]].
    subst i.
    unshelve epose proof (decl_ := declared_constructor_to_gen decl); eauto.
    destruct decl_ as [[d1 d2] d3]. red in d1.
    rewrite d1 in Hl. injection Hl as ->.
    have hdi := firstorder_ind_gen_propositional (wfΣ := wfΣ) _ _ _ (proj1 decl) Hfo.
    destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ Hfo) as [m [hl hm]].
    rewrite d1 in hl. injection hl as <-.
    move/andP: hm => [/andP [hfin hpa] hb].
    eapply forallb_nth_error in hb; tea. erewrite d2 in hb. cbn in hb.
    move/andP: hb => [hc _].
    eapply forallb_nth_error in hc; tea. erewrite d3 in hc. cbn in hc.
    move/andP: hc => [hca hcal].
    apply assumption_ctxb_spec in hca, hpa.
    have hnp : ind_npars mdecl = #|ind_params mdecl|.
    { rewrite (declared_minductive_ind_npars (proj1 (proj1 decl))) PCUICContexts.assumption_context_length //. }
    have epars : parsubst = List.rev (firstn (ind_npars mdecl) args).
    { eapply context_subst_assumptions_rev; [exact (inst_ctx_subst sp)|].
      now apply assumption_context_subst_instance. }
    have eargs : argsubst = List.rev (skipn (ind_npars mdecl) args).
    { eapply context_subst_assumptions_rev; [exact (inst_ctx_subst sa)|].
      rewrite /subst_context. do 2 apply PCUICContexts.assumption_context_fold.
      now apply assumption_context_subst_instance. }
    have hisind : forall b t', nth_error (inds (inductive_mind ind) ui (ind_bodies mdecl)) b = Some t' ->
      exists j ui', t' = tInd (mkInd (inductive_mind ind) j) ui'.
    { intros b t' hb. have hlt : b < #|ind_bodies mdecl|.
      { apply nth_error_Some_length in hb. now rewrite inds_length in hb. }
      rewrite (nth_error_inds hlt) in hb. injection hb as <-. now do 2 eexists. }
    have hps : #|parsubst| = #|ind_params mdecl|.
    { rewrite epars List.length_rev length_firstn hlen -hnp. lia. }
    have hpars' : forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
      nth_error parsubst p = Some a -> fo_type_inst Σ a.
    { intros p d a hp hs hn. rewrite epars in hn.
      have conv : ws_cumul_pb_terms Σ [] (List.rev (firstn (ind_npars mdecl) args))
        (List.rev (firstn (ind_npars mdecl) targs)) by now apply All2_rev.
      destruct (All2_nth_error_Some _ _ conv hn) as [a' [hn' ca]].
      eapply fo_type_inst_conv; tea. eapply Hpars; tea. now rewrite -hnp. }
    have hmindp : forall m, lookup_env Σ (inductive_mind ind) = Some (InductiveDecl m) ->
      ind_params m = ind_params mdecl.
    { intros m hm. destruct decl as [[decl _] _].
      have := declared_minductive_to_gen (wfΣ := wfΣ) decl. unfold declared_minductive_gen.
      cbn. rewrite hm. now intros [= ->]. }
    have hppars : forall p d a, nth_error (ind_params mdecl) p = Some d ->
      is_prop_arity (decl_type d) -> nth_error parsubst p = Some a ->
      exists Ar, ∥ Σ ;;; [] |- a : Ar ∥ /\ is_prop_arity Ar.
    { intros p d a hp hpar hn.
      have hp' : nth_error (subst_instance ui (ind_params mdecl)) p =
        Some (map_decl (subst_instance ui) d).
      { rewrite /subst_instance /= /subst_instance_context /map_context nth_error_map hp //. }
      destruct (subslet_nth_error (inst_subslet sp) hp') as [a' [hn' [ta _]]].
      rewrite hn in hn'. injection hn' as <-.
      eexists; split; [now sq|].
      apply is_prop_arity_subst. cbn. now apply is_prop_arity_subst_instance, hpar. }
    have hf := fo_fields (firstorder_env_gen Σ) (declarations Σ)
      #|ind_bodies mdecl| (ind_params mdecl)
      (inductive_mind ind) ui (inds (inductive_mind ind) ui (ind_bodies mdecl)) parsubst
      wfe (fun kn h => h) (fun kn d h => h) Hfo (inds_length _ _ _) hisind hmindp hps hpars' hppars
      (cstr_args cdecl) argsubst (inst_subslet sa) hca hcal.
    eapply firstorder_value_gen_C; tea; try apply hdi.
    apply Forall_forall => x hx.
    have hx' : In x args.
    { rewrite -(firstn_skipn (ind_npars mdecl) args). apply in_or_app; now right. }
    have IH1 := proj1 (Forall_forall _ _) IH. have hf1 := proj1 (Forall_forall _ _) (hf wfΣ).
    have [F [[tyF] [hF|[hpf [s' [[tyF'] hs']]]]]] : exists F, ∥ Σ ;;; [] |- x : F ∥ /\
      (fo_type_inst Σ F \/ fo_proofs /\
        exists s', ∥ Σ ;;; [] |- F : tUniv s' ∥ /\ Universe.is_propositional s').
    { apply hf1. rewrite eargs. now apply (in_rev (skipn (ind_npars mdecl) args) x). }
    - right. exact (IH1 x hx' F tyF hF).
    - left. rewrite hpf /=. eapply proof_fo_erased; tea.
  Qed.

  Theorem firstorder_value_gen_spec t T :
    Σ ;;; [] |- t : T -> PCUICWcbvEval.value Σ t -> fo_type_inst Σ T ->
    firstorder_value_gen Σ t.
  Proof.
    intros Hty Hvalue. revert T Hty.
    induction Hvalue as [ t Hvalue | p pv ih | t args' Hhead Hargs IH ]
      using PCUICWcbvEval.value_values_ind;
      intros T Hty0 HT;
      destruct (fo_type_inst_inv (wfΣ := wfΣ) _ _ Hty0 HT) as
        [i [u [args [mdecl [[Hty] [Hfo [Hl Hpars]]]]]]]; clear Hty0 HT.
    - destruct t; inversion_clear Hvalue.
      + exfalso. eapply inversion_Univ in Hty as (? & ? & Hcumul); eauto.
        now eapply invert_cumul_univ_ind in Hcumul.
      + exfalso. eapply inversion_Prod in Hty as (? & ? & ? & ? & Hcumul); eauto.
        now eapply invert_cumul_univ_ind in Hcumul.
      + exfalso. eapply inversion_Lambda in Hty as (? & ? & ? & Hcumul); eauto.
        now eapply invert_cumul_prod_ind in Hcumul.
      + exfalso. eapply inversion_Ind in Hty as (? & ? & ? & ? & ? & ?); eauto.
        eapply PCUICInductives.declared_inductive_type in d.
        rewrite d in w.
        destruct (ind_params x ,,, ind_indices x0) as [ | [? [] ?] ? _] using rev_ind.
        * cbn in w. now eapply invert_cumul_univ_ind in w.
        * rewrite it_mkProd_or_LetIn_app in w. cbn in w.
          eapply ws_cumul_pb_LetIn_l_inv in w.
          rewrite /subst1 PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn
            PCUICLiftSubst.subst_it_mkProd_or_LetIn in w.
          now eapply invert_cumul_it_mkProd_or_LetIn_Sort_Ind in w.
        * rewrite it_mkProd_or_LetIn_app in w. cbn in w.
          now eapply invert_cumul_prod_ind in w.
      + match goal with |- firstorder_value_gen _ (tConstruct ?i ?n ?u) =>
          change (tConstruct i n u) with (mkApps (tConstruct i n u) []) in Hty |- * end.
        eapply fo_gen_construct; tea. constructor.
      + exfalso. eapply invert_fix_ind with (args := []) in Hty as [].
        destruct unfold_fix as [ [] | ]; auto. eapply nth_error_nil.
      + exfalso. eapply (typing_cofix_coind (args := [])) in Hty.
        destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ Hfo) as [m [hl hm]].
        rewrite /check_recursivity_kind hl in Hty.
        move/andP: hm => [/andP [hfin _] _]. by rewrite Hty in hfin.
    - eapply inversion_Prim in Hty as [prim_ty [cdecl [wf hp hdecl inv ty cum]]]; eauto.
      now eapply invert_cumul_prim_type_ind in cum; tea.
    - destruct t; inv Hhead.
      + exfalso. now eapply invert_ind_ind in Hty.
      + eapply fo_gen_construct; tea. now eapply All_Forall.
      + exfalso.
        destruct PCUICWcbvEval.cunfold_fix as [[] | ] eqn:E; inversion H.
        eapply invert_fix_ind in Hty. auto.
        unfold unfold_fix. unfold PCUICWcbvEval.cunfold_fix in E.
        destruct (nth_error mfix idx); auto.
        inversion E; subst; clear E.
        eapply nth_error_None. lia.
      + exfalso. eapply (typing_cofix_coind (args := args')) in Hty.
        destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ Hfo) as [m [hl hm]].
        rewrite /check_recursivity_kind hl in Hty.
        move/andP: hm => [/andP [hfin _] _]. by rewrite Hty in hfin.
  Qed.

End SpecMain.

(** Proof-free mode. *)

Notation firstorder_env_nopf := (firstorder_env_gen (fl := fo_no_proofs)).
Notation firstorder_ind_nopf := (firstorder_ind_gen (fl := fo_no_proofs)).
Notation fo_type_inst_nopf Σ := (fo_type_inst (fl := fo_no_proofs) Σ).

Lemma firstorder_value_gen_nopf_iff Σ t :
  firstorder_value_gen (fl := fo_no_proofs) Σ t <-> firstorder_value_nopf Σ t.
Proof.
  split.
  - move: t. apply: firstorder_value_gen_inds.
    intros i n ui args mdecl idecl cdecl hd hl _ IH hp hfin.
    econstructor; tea. eapply Forall_impl; tea. now intros a [].
  - move: t. apply: firstorder_value_nopf_inds.
    intros i n ui args mdecl idecl cdecl hd hl _ IH hp hfin.
    econstructor; tea. eapply Forall_impl; tea. now right.
Qed.

Section FlagsMon.
  Context (fl fl' : fo_flags) (hfl : @fo_proofs fl -> @fo_proofs fl').

  Lemma firstorder_env_gen'_mon g kn :
    plookup_env (firstorder_env_gen' (fl := fl) g) kn = Some true ->
    plookup_env (firstorder_env_gen' (fl := fl') g) kn = Some true.
  Proof.
    induction g as [|[kn' d] g IH] in kn |- * => //=.
    destruct d => /=; case: eqb_spec => // _; try apply IH.
    move=> [=] h. f_equal. exact (firstorder_mutind_gen_mon_fl g g (fun _ _ h => h) fl fl' _ _ _ hfl IH h).
  Qed.

  Lemma firstorder_ind_gen_mon Σ i :
    firstorder_ind_gen (fl := fl) Σ i -> firstorder_ind_gen (fl := fl') Σ i.
  Proof. apply firstorder_env_gen'_mon. Qed.

  Lemma fo_type_inst_mon {cf : checker_flags} Σ T :
    fo_type_inst (fl := fl) Σ T -> fo_type_inst (fl := fl') Σ T.
  Proof.
    induction 1. econstructor; tea; [now apply firstorder_ind_gen_mon|..]; eauto.
  Qed.

  Lemma firstorder_value_gen_mon Σ t :
    firstorder_value_gen (fl := fl) Σ t -> firstorder_value_gen (fl := fl') Σ t.
  Proof.
    move: t. apply: firstorder_value_gen_inds.
    intros i n ui args mdecl idecl cdecl hd hl _ IH hp hfin.
    econstructor; tea. eapply Forall_impl; tea. intros a [h|h]; [left|now right].
    move/andP: h => [/hfl -> ->]. reflexivity.
  Qed.
End FlagsMon.

Lemma firstorder_ind_nopf_gen Σ i : firstorder_ind_nopf Σ i -> firstorder_ind_gen Σ i.
Proof. now apply firstorder_ind_gen_mon. Qed.

Lemma fo_type_inst_nopf_gen {cf : checker_flags} Σ T : fo_type_inst_nopf Σ T -> fo_type_inst Σ T.
Proof. now apply fo_type_inst_mon. Qed.

Theorem firstorder_value_nopf_spec {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {wfe : wf_ext Σ} t T :
  Σ ;;; [] |- t : T -> PCUICWcbvEval.value Σ t -> fo_type_inst_nopf Σ T ->
  firstorder_value_nopf Σ t.
Proof.
  intros ty v fo. apply firstorder_value_gen_nopf_iff.
  exact (firstorder_value_gen_spec (fl := fo_no_proofs) (wfΣ := wfΣ) (wfe := wfe) t T ty v fo).
Qed.
