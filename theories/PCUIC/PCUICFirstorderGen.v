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
  PCUICArities PCUICSpine PCUICInductiveInversion PCUICFirstorder.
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

Section fo_scheme.
  Context (Σb : list (kername × bool)) (ninds : nat) (params : context).

  Definition is_type_param (k : nat) (t : term) :=
    match t with
    | tRel x => (k <=? x) && (x <? k + #|params|) &&
      match nth_error params (x - k) with
      | Some d => is_sort (decl_type d)
      | None => false
      end
    | _ => false
    end.

  (** [Some None]: a first-order inductive of the environment; [Some (Some m)]: an inductive of
    the block still expecting [m] parameters. Indices of the block are arbitrary. *)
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
      | Some (Some (S m)) => if sch then Some (Some m) else None
      | Some None => if sch then Some None else None
      | None => None
      end
    | _ => None
    end.

  Definition fo_shead k t := isSome (fo_spine k t).

  Definition fo_scheme k t := is_type_param k t || fo_shead k t.

End fo_scheme.

Definition firstorder_con_gen Σb mind (c : constructor_body) :=
  assumption_ctxb c.(cstr_args) &&
  alli (fun k d => fo_scheme Σb #|mind.(ind_bodies)| mind.(ind_params) k d.(decl_type)) 0
    (List.rev c.(cstr_args)).

Definition firstorder_oneind_gen Σb mind (ind : one_inductive_body) :=
  forallb (firstorder_con_gen Σb mind) ind.(ind_ctors) &&
  negb (Universe.is_propositional (ind_univ ind)).

Definition firstorder_mutind_gen Σb (mind : mutual_inductive_body) :=
  ~~ (mind.(ind_finite) == CoFinite) &&
  assumption_ctxb mind.(ind_params) &&
  forallb (firstorder_oneind_gen Σb mind) mind.(ind_bodies).

Fixpoint firstorder_env_gen' (Σ : global_declarations) :=
  match Σ with
  | nil => []
  | (nm, ConstantDecl _) :: Σ' => (nm, false) :: firstorder_env_gen' Σ'
  | (nm, InductiveDecl mind) :: Σ' =>
    let Σb := firstorder_env_gen' Σ' in
    (nm, firstorder_mutind_gen Σb mind) :: Σb
  end.

Definition firstorder_env_gen (Σ : global_env) := firstorder_env_gen' Σ.(declarations).

Definition firstorder_ind_gen (Σ : global_env) (i : inductive) :=
  plookup_env (firstorder_env_gen Σ) (inductive_mind i) = Some true.

(** First-order inductives applied to first-order types at their type parameters. *)
Inductive fo_type_inst {cf : checker_flags} (Σ : global_env_ext) : term -> Prop :=
| fo_type_inst_C T ind u args mdecl :
  Σ ;;; [] ⊢ T = mkApps (tInd ind u) args ->
  firstorder_ind_gen Σ ind ->
  lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
  (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
    nth_error (List.rev (firstn #|ind_params mdecl| args)) p = Some a ->
    fo_type_inst Σ a) ->
  fo_type_inst Σ T.

(** Parameters are unconstrained. *)
Inductive firstorder_value_gen (Σ : global_env) : term -> Prop :=
| firstorder_value_gen_C i n ui args mdecl idecl cdecl :
  declared_constructor Σ (i, n) mdecl idecl cdecl ->
  #|args| = ind_npars mdecl + context_assumptions (cstr_args cdecl) ->
  Forall (firstorder_value_gen Σ) (skipn (ind_npars mdecl) args) ->
  ~~ isPropositional Σ i ->
  ind_finite mdecl <> CoFinite ->
  firstorder_value_gen Σ (mkApps (tConstruct i n ui) args).

Lemma firstorder_value_gen_inds (Σ : global_env) (P : term -> Prop) :
  (forall i n ui args mdecl idecl cdecl,
    declared_constructor Σ (i, n) mdecl idecl cdecl ->
    #|args| = ind_npars mdecl + context_assumptions (cstr_args cdecl) ->
    Forall (firstorder_value_gen Σ) (skipn (ind_npars mdecl) args) ->
    Forall P (skipn (ind_npars mdecl) args) ->
    ~~ isPropositional Σ i ->
    ind_finite mdecl <> CoFinite ->
    P (mkApps (tConstruct i n ui) args)) ->
  forall t, firstorder_value_gen Σ t -> P t.
Proof.
  intros H. fix rec 2. intros t [i n ui args mdecl idecl cdecl d hl hf hp hfin].
  eapply H; eauto. clear -hf rec. induction hf; constructor; eauto.
Qed.

Lemma plookup_env_gen_lookup_env {Σ : global_env} kn b :
  plookup_env (firstorder_env_gen Σ) kn = Some b ->
  ∑ Σ' decl, lookup_env Σ kn = Some decl ×
    strictly_extends_decls Σ' Σ ×
    match decl with
    | ConstantDecl _ => b = false
    | InductiveDecl mind => b = firstorder_mutind_gen (firstorder_env_gen Σ') mind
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

Lemma plookup_env_gen_Some_not_fresh g kn b :
  plookup_env (firstorder_env_gen' g) kn = Some b ->
  ~ PCUICGlobalMaps.fresh_global kn g.
Proof.
  induction g as [|[kn' d] g IH]; cbn => //.
  destruct d; cbn; case: eqb_specT.
  1,3: intros -> _ hf; depelim hf; now cbn in H.
  all: move=> neq hl hf; apply IH => //; now depelim hf.
Qed.

Lemma plookup_env_gen_extends {cf : checker_flags} {Σ Σ' : global_env} kn b :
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

Lemma fo_spine_mon Σb Σb' n params k t r :
  (forall kn, plookup_env Σb kn = Some true -> plookup_env Σb' kn = Some true) ->
  fo_spine Σb n params k t = Some r -> fo_spine Σb' n params k t = Some r.
Proof.
  intros hle. induction t in r |- * => //=.
  - case h1: (fo_spine Σb n params k t1) => [r1|] //.
    rewrite (IHt1 _ h1).
    have hsch : is_type_param params k t2 || isSome (fo_spine Σb n params k t2) ->
      is_type_param params k t2 || isSome (fo_spine Σb' n params k t2).
    { move/orP => [->|] //. case h2: (fo_spine Σb n params k t2) => [o|] // _.
      now rewrite (IHt2 _ h2) orb_true_r. }
    destruct r1 as [[|m]|] => //.
    all: destruct (is_type_param params k t2 || isSome (fo_spine Σb n params k t2)) => //.
    all: now rewrite hsch.
  - destruct ind as [kn i]. destruct plookup_env as [[]|] eqn:hl => //.
    now rewrite (hle _ hl).
Qed.

Lemma fo_shead_mon Σb Σb' n params k t :
  (forall kn, plookup_env Σb kn = Some true -> plookup_env Σb' kn = Some true) ->
  fo_shead Σb n params k t -> fo_shead Σb' n params k t.
Proof.
  rewrite /fo_shead => hle. destruct fo_spine eqn:h => //.
  now rewrite (fo_spine_mon _ _ _ _ _ _ _ hle h).
Qed.

Lemma firstorder_mutind_gen_mon Σb Σb' m :
  (forall kn, plookup_env Σb kn = Some true -> plookup_env Σb' kn = Some true) ->
  firstorder_mutind_gen Σb m -> firstorder_mutind_gen Σb' m.
Proof.
  intros hle. rewrite /firstorder_mutind_gen.
  move/andP => [/andP [-> ->]] /=. apply forallb_impl => x _.
  rewrite /firstorder_oneind_gen.
  move/andP => [h ->] /=; rewrite andb_true_r.
  eapply forallb_impl; tea => c _.
  rewrite /firstorder_con_gen. move/andP => [-> h'] /=.
  eapply alli_impl; tea => i d. rewrite /fo_scheme.
  move/orP => [->|h''] //. now rewrite (fo_shead_mon _ _ _ _ _ _ hle h'') orb_true_r.
Qed.

Lemma firstorder_ind_gen_spec {cf : checker_flags} {Σ : global_env} {wfΣ : wf Σ} kn :
  plookup_env (firstorder_env_gen Σ) kn = Some true ->
  ∑ mind, lookup_env Σ kn = Some (InductiveDecl mind) ×
    firstorder_mutind_gen (firstorder_env_gen Σ) mind.
Proof.
  move/plookup_env_gen_lookup_env => [Σ' [decl [hl [ext hb]]]].
  destruct decl as [|m] => //. exists m; split => //.
  eapply (firstorder_mutind_gen_mon (firstorder_env_gen Σ')); [|now rewrite -hb].
  intros kn' h. exact (plookup_env_gen_extends kn' true ext wfΣ h).
Qed.

Section Spec.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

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

  Context (Σb : list (kername × bool)) (n : nat) (params : context) (mind : kername)
    (u : Instance.t) (iss ps : list term).
  Context (hΣb : forall kn, plookup_env Σb kn = Some true ->
    plookup_env (firstorder_env_gen Σ) kn = Some true)
    (hmind : plookup_env (firstorder_env_gen Σ) mind = Some true)
    (his : #|iss| = n)
    (hisind : forall b t, nth_error iss b = Some t -> exists j ui, t = tInd (mkInd mind j) ui)
    (hmindp : forall m, lookup_env Σ mind = Some (InductiveDecl m) -> #|ind_params m| = #|params|)
    (hps : #|ps| = #|params|)
    (hpars : forall p d a, nth_error params p = Some d -> is_sort (decl_type d) ->
      nth_error ps p = Some a -> fo_type_inst Σ a).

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

  Lemma fo_spine_inst s k A r :
    #|s| = k -> closedn 0 (fo_inst s k A) -> fo_spine Σb n params k A = Some r ->
    exists ind ui l, fo_inst s k A = mkApps (tInd ind ui) l /\
      plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true /\
      match r with
      | None => Forall (fo_type_inst Σ) l
      | Some m => inductive_mind ind = mind /\ m = #|params| - #|l| /\
        Forall (fo_type_inst Σ) (firstn #|params| l)
      end.
  Proof.
    intros hs. induction A in r |- * => //=.
    - intros _. case: ifP => // /andP [/Nat.leb_le h1 /Nat.ltb_lt h2] [= <-].
      destruct (nth_error iss (n0 - (#|params| + k))) as [t|] eqn:ht.
      2:{ apply nth_error_None in ht. lia. }
      destruct (hisind _ _ ht) as [j [ui ->]].
      exists (mkInd mind j), ui, []. split.
      { rewrite /fo_inst. have -> : subst_instance u (tRel n0) = tRel n0 by reflexivity.
        rewrite (subst_rel_eq _ _ _ _ _ ht); [lia|]. reflexivity. }
      split; [exact hmind|]. cbn. split; [reflexivity|]. split; [lia|].
      rewrite firstn_nil. constructor.
    - rewrite /fo_inst /= => /andP [clf cla].
      case hf: (fo_spine Σb n params k A1) => [r1|] // hr.
      destruct (IHA1 _ clf hf) as [ind [ui [l [eq [hl hfo]]]]].
      have hsch : is_type_param params k A2 || isSome (fo_spine Σb n params k A2) ->
        fo_type_inst Σ (fo_inst s k A2).
      { move/orP => [ha|]; [now apply is_type_param_inst|].
        case ha: (fo_spine Σb n params k A2) => [r2|] // _.
        destruct (IHA2 _ cla ha) as [ind' [ui' [l' [eq' [hl' hfo']]]]].
        rewrite eq'. destruct r2 as [m'|].
        - destruct hfo' as [hm' [_ hfo']].
          destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hl') as [m'' [hlk _]].
          eapply fo_type_inst_mkApps_pars; tea; [now rewrite -eq'|].
          rewrite (hmindp m'') //. now rewrite -hm'.
        - apply fo_type_inst_mkApps => //. now rewrite -eq'. }
      exists ind, ui, (l ++ [fo_inst s k A2]).
      have eqa : subst0 s (subst ps k (subst iss (#|params| + k) (subst_instance u (tApp A1 A2)))) =
        mkApps (tInd ind ui) (l ++ [fo_inst s k A2]).
      { rewrite mkApps_app -eq. reflexivity. }
      destruct r1 as [[|m]|].
      + move: hr => [= <-]. split => //. split => //.
        destruct hfo as [hm [hfo1 hfo2]]. repeat split => //.
        * rewrite length_app /=. lia.
        * rewrite firstn_app. have -> : #|params| - #|l| = 0 by lia.
          apply app_Forall => //.
      + move: hr. case: ifP => // hs' [= <-]. split => //. split => //.
        destruct hfo as [hm [hfo1 hfo2]]. repeat split => //.
        * rewrite length_app /=. lia.
        * rewrite firstn_app. have -> : #|params| - #|l| = S m by lia.
          cbn [firstn]. rewrite firstn_nil. apply app_Forall => //.
          constructor => //. now apply hsch.
      + move: hr. case: ifP => // hs' [= <-]. split => //. split => //.
        apply app_Forall => //. constructor => //. now apply hsch.
    - destruct ind as [kn j] => _ /=. case hl: (plookup_env Σb kn) => [[]|] // [= <-].
      exists (mkInd kn j), (subst_instance u ui), []. split => //. split => //.
      exact (hΣb _ hl).
  Qed.

  Lemma fo_scheme_inst s k A :
    #|s| = k -> closedn 0 (fo_inst s k A) -> fo_scheme Σb n params k A ->
    fo_type_inst Σ (fo_inst s k A).
  Proof.
    intros hs cl. move/orP => [h|h]; [now apply is_type_param_inst|].
    move: h. rewrite /fo_shead. case h: (fo_spine Σb n params k A) => [r|] // _.
    destruct (fo_spine_inst s k A r hs cl h) as [ind [ui [l [eq [hl hfo]]]]].
    rewrite eq. destruct r as [m|].
    - destruct hfo as [hm [_ hfo]].
      destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hl) as [m'' [hlk _]].
      eapply fo_type_inst_mkApps_pars; tea; [now rewrite -eq|].
      rewrite (hmindp m'') //. now rewrite -hm.
    - apply fo_type_inst_mkApps => //. now rewrite -eq.
  Qed.

  Lemma fo_fields (Δ : context) s :
    subslet Σ [] s (subst_context ps 0 (subst_context iss #|params| (subst_instance u Δ))) ->
    assumption_context Δ ->
    alli (fun k d => fo_scheme Σb n params k (decl_type d)) 0 (List.rev Δ) ->
    Forall (fun f => exists F, ∥ Σ ;;; [] |- f : F ∥ /\ fo_type_inst Σ F) s.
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
        apply fo_scheme_inst => //. exact (type_closed t1). cbn in hd. now rewrite Nat.add_0_r in hd.
      + now apply IH.
  Qed.

End Spec.
Lemma firstorder_ind_gen_propositional {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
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
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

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
      #|ind_params m| = #|ind_params mdecl|.
    { intros m hm. destruct decl as [[decl _] _].
      have := declared_minductive_to_gen (wfΣ := wfΣ) decl. unfold declared_minductive_gen.
      cbn. rewrite hm. now intros [= ->]. }
    have hf := fo_fields (firstorder_env_gen Σ) #|ind_bodies mdecl| (ind_params mdecl)
      (inductive_mind ind) ui (inds (inductive_mind ind) ui (ind_bodies mdecl)) parsubst
      (fun kn h => h) Hfo (inds_length _ _ _) hisind hmindp hps hpars' (cstr_args cdecl) argsubst
      (inst_subslet sa) hca hcal.
    eapply firstorder_value_gen_C; tea; try apply hdi.
    apply Forall_forall => x hx.
    have hx' : In x args.
    { rewrite -(firstn_skipn (ind_npars mdecl) args). apply in_or_app; now right. }
    have IH1 := proj1 (Forall_forall _ _) IH. have hf1 := proj1 (Forall_forall _ _) (hf wfΣ).
    have [F [[tyF] hF]] : exists F, ∥ Σ ;;; [] |- x : F ∥ /\ fo_type_inst Σ F.
    { apply hf1. rewrite eargs. now apply (in_rev (skipn (ind_npars mdecl) args) x). }
    exact (IH1 x hx' F tyF hF).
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
