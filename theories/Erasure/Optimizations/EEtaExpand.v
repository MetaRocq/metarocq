(** Eta-expansion of λ□ programs. *)

From Stdlib Require Import List Arith Lia ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames EnvMap.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EInduction ELiftSubst ECSubst
  EGlobalEnv EWellformed EProgram EEnvMap.
From MetaRocq.Erasure Require EEtaExpandedFix.
From Equations Require Import Equations.

Import ListNotations.

(** Lazy bodies are not wrapped; [isLambda] (not [~~ isLazy]) is stable under substitution. *)
Definition fix_arity (d : def term) : nat :=
  if isLambda d.(dbody) then S d.(rarg) else 0.

(** The pass is generic in the lookup of the numbers of parameters and arguments of the
    constructors. The proofs use the lookup of [EGlobalEnv] in the list of declarations
    ([eta Σ]); the pass uses the lookup of [GlobalContextMap], in logarithmic time instead
    of linear ([eta_map], equal to [eta] by [eta_map_spec]). *)
Section Eta.
  Context (pars_args : inductive -> nat -> option (nat × nat)).

  Fixpoint spine_missing_gen (Γ : list nat) (t : term) : nat :=
    match t with
    | tApp u _ => Nat.pred (spine_missing_gen Γ u)
    | tRel i =>
      match nth_error Γ i with
      | Some m => m
      | None => 0
      end
    | tConstruct ind c [] =>
      match pars_args ind c with
      | Some (p, a) => p + a
      | None => 0
      end
    | tFix mfix idx =>
      match nth_error mfix idx with
      | Some d => fix_arity d
      | None => 0
      end
    | _ => 0
    end.

  Fixpoint eta_gen (Γ : list nat) (napp : nat) (t : term) {struct t} : term :=
    match t with
    | tRel i =>
      match nth_error Γ i with
      | Some m => if napp <? m then eta_wrap m t else t
      | None => t
      end
    | tEvar n args => tEvar n (map (eta_gen Γ 0) args)
    | tLambda na b => tLambda na (eta_gen (0 :: Γ) 0 b)
    | tLetIn na b b' => tLetIn na (eta_gen Γ 0 b) (eta_gen (0 :: Γ) 0 b')
    | tApp u v =>
      (* [fun xs => h us xs], not [(fun ys xs => h ys xs) us] *)
      let k := spine_missing_gen Γ t in
      if napp <? k then eta_wrap k (tApp (eta_gen Γ (S k) u) (eta_gen Γ 0 v))
      else tApp (eta_gen Γ (S napp) u) (eta_gen Γ 0 v)
    | tConstruct ind c args =>
      let t' := tConstruct ind c (map (eta_gen Γ 0) args) in
      match args, pars_args ind c with
      | [], Some (p, a) => if napp <? p + a then eta_wrap (p + a) t' else t'
      | _, _ => t'
      end
    | tCase ci d brs =>
      tCase ci (eta_gen Γ 0 d) (map (fun br => (br.1, eta_gen (repeat 0 #|br.1| ++ Γ) 0 br.2)) brs)
    | tProj p c => tProj p (eta_gen Γ 0 c)
    | tFix mfix idx =>
      let Γ' := rev_map fix_arity mfix ++ Γ in
      let t' := tFix (map (map_def (eta_gen Γ' 0)) mfix) idx in
      match nth_error mfix idx with
      | Some d =>
        if isLambda d.(dbody) && (napp <=? d.(rarg)) then eta_wrap (S d.(rarg)) t' else t'
      | None => t'
      end
    | tCoFix mfix idx => tCoFix (map (map_def (eta_gen (repeat 0 #|mfix| ++ Γ) 0)) mfix) idx
    | tPrim p => tPrim (map_prim (eta_gen Γ 0) p)
    | tLazy t => tLazy (eta_gen Γ 0 t)
    | tForce t => tForce (eta_gen Γ 0 t)
    | tBox | tVar _ | tConst _ => t
    end.

  Definition eta_constant_decl_gen (cb : constant_body) : constant_body :=
    {| cst_body := option_map (eta_gen [] 0) cb.(cst_body) |}.

  Definition eta_decl_gen (d : global_decl) : global_decl :=
    match d with
    | ConstantDecl cb => ConstantDecl (eta_constant_decl_gen cb)
    | InductiveDecl idecl => d
    end.
End Eta.

Notation spine_missing Σ := (spine_missing_gen (lookup_constructor_pars_args Σ)).
Notation eta Σ := (eta_gen (lookup_constructor_pars_args Σ)).
Notation eta_constant_decl Σ := (eta_constant_decl_gen (lookup_constructor_pars_args Σ)).
Notation eta_decl Σ := (eta_decl_gen (lookup_constructor_pars_args Σ)).

(** The pass depends only on the values of the lookup *)
Lemma spine_missing_gen_ext f g Γ t :
  (forall i c, f i c = g i c) -> spine_missing_gen f Γ t = spine_missing_gen g Γ t.
Proof.
  intros e. induction t in Γ |- *; cbn [spine_missing_gen]; try reflexivity.
  - now rewrite IHt1.
  - destruct args; [now rewrite e|reflexivity].
Qed.

Lemma eta_gen_ext f g Γ napp t :
  (forall i c, f i c = g i c) -> eta_gen f Γ napp t = eta_gen g Γ napp t.
Proof.
  intros e. induction t in Γ, napp |- * using term_forall_list_ind; cbn [eta_gen]; try reflexivity.
  all: try solve [f_equal; solve_all; eauto].
  - rewrite (spine_missing_gen_ext f g Γ (tApp t1 t2) e) IHt1 IHt2. now rewrite IHt1.
  - rewrite e. replace (map (eta_gen f Γ 0) args) with (map (eta_gen g Γ 0) args); [reflexivity|].
    solve_all.
  - destruct nth_error as [d|]; [destruct (_ && _)|];
      (replace (map (map_def (eta_gen f (rev_map fix_arity m ++ Γ) 0)) m) with
        (map (map_def (eta_gen g (rev_map fix_arity m ++ Γ) 0)) m) by (solve_all; unfold map_def; f_equal; eauto));
      reflexivity.
Qed.

Lemma eta_decl_gen_ext f g d :
  (forall i c, f i c = g i c) -> eta_decl_gen f d = eta_decl_gen g d.
Proof.
  intros e. destruct d as [[[b|]]|]; cbn; try reflexivity.
  rewrite /eta_constant_decl_gen /=. now rewrite (eta_gen_ext f g [] 0 b e).
Qed.

(** The pass on a [GlobalContextMap] *)
Definition eta_map (Σ : GlobalContextMap.t) : list nat -> nat -> term -> term :=
  eta_gen (GlobalContextMap.lookup_constructor_pars_args Σ).

Definition eta_expand_env_map (Σ : GlobalContextMap.t) : global_declarations :=
  map (on_snd (eta_decl_gen (GlobalContextMap.lookup_constructor_pars_args Σ))) Σ.(GlobalContextMap.global_decls).

Lemma eta_map_spec Σ Γ napp t : eta_map Σ Γ napp t = eta Σ Γ napp t.
Proof.
  apply eta_gen_ext. intros i c. now rewrite GlobalContextMap.lookup_constructor_pars_args_spec.
Qed.

(** The arities of constructors read from an [EnvMap] of the declarations, for
    environments given as a list: [eta_expand_env] builds the map once
    ([EnvMap.of_global_env], no freshness proof needed) instead of searching the
    list at every constructor. [eta_expand_env_spec] relates it to [eta_env_gen]. *)
Definition cstr_pars_args (m : EnvMap.t global_decl) (ind : inductive) (c : nat) : option (nat × nat) :=
  match EnvMap.lookup (inductive_mind ind) m with
  | Some (InductiveDecl mdecl) =>
    match nth_error mdecl.(ind_bodies) (inductive_ind ind) with
    | Some idecl =>
      match nth_error idecl.(ind_ctors) c with
      | Some cdecl => Some (mdecl.(ind_npars), cdecl.(cstr_nargs))
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

Definition eta_expand_env (Σ : global_declarations) : global_declarations :=
  map (on_snd (eta_decl_gen (cstr_pars_args (EnvMap.of_global_env Σ)))) Σ.

Definition eta_expand_program (p : program) : program :=
  (eta_expand_env p.1, eta p.1 [] 0 p.2).

Definition eta_env_gen (Σ0 Σ : global_declarations) : global_declarations :=
  map (on_snd (eta_decl Σ0)) Σ.

Lemma lookup_of_global_env Σ kn :
  EnvMap.lookup kn (EnvMap.of_global_env Σ) = lookup_env Σ kn.
Proof.
  induction Σ as [|[kn' d] Σ IH]; [reflexivity|].
  change (EnvMap.of_global_env ((kn', d) :: Σ)) with (EnvMap.add kn' d (EnvMap.of_global_env Σ)).
  cbn [lookup_env fst snd]. destruct (eqb_spec kn kn') as [->|neq].
  - apply EnvMap.lookup_add.
  - rewrite EnvMap.lookup_add_other //.
Qed.

Lemma cstr_pars_args_spec Σ ind c :
  cstr_pars_args (EnvMap.of_global_env Σ) ind c = lookup_constructor_pars_args Σ ind c.
Proof.
  rewrite /cstr_pars_args lookup_of_global_env /lookup_constructor_pars_args
    /lookup_constructor /lookup_inductive /lookup_minductive.
  destruct lookup_env as [[]|]; cbn; try reflexivity.
  destruct nth_error; cbn; try reflexivity.
  destruct nth_error; reflexivity.
Qed.

(** [eta_expand_env Σ] expands every body of [Σ] with [eta Σ]. *)
Lemma eta_expand_env_spec Σ : eta_expand_env Σ = eta_env_gen Σ Σ.
Proof.
  apply map_ext. intros [kn d]. rewrite /on_snd /=. f_equal.
  apply eta_decl_gen_ext, cstr_pars_args_spec.
Qed.

Lemma eta_expand_env_map_spec Σ : eta_expand_env_map Σ = eta_expand_env Σ.
Proof.
  rewrite eta_expand_env_spec.
  apply map_ext. intros [kn d]. rewrite /on_snd /=. f_equal.
  apply eta_decl_gen_ext. intros i c. now rewrite GlobalContextMap.lookup_constructor_pars_args_spec.
Qed.

Lemma lookup_env_eta_env_gen Σ0 Σ kn :
  lookup_env (eta_env_gen Σ0 Σ) kn = option_map (eta_decl Σ0) (lookup_env Σ kn).
Proof.
  induction Σ as [|[kn' d] Σ IH]; cbn; auto.
  destruct (eqb_spec kn kn'); auto.
Qed.

Lemma lookup_minductive_eta_env_gen Σ0 Σ kn :
  lookup_minductive (eta_env_gen Σ0 Σ) kn = lookup_minductive Σ kn.
Proof.
  rewrite /lookup_minductive lookup_env_eta_env_gen.
  destruct lookup_env as [[]|]; cbn; auto.
Qed.

Lemma lookup_constant_eta_env_gen Σ0 Σ kn :
  lookup_constant (eta_env_gen Σ0 Σ) kn = option_map (eta_constant_decl Σ0) (lookup_constant Σ kn).
Proof.
  rewrite /lookup_constant lookup_env_eta_env_gen.
  destruct lookup_env as [[]|]; cbn; auto.
Qed.

Lemma lookup_inductive_eta_env_gen Σ0 Σ ind :
  lookup_inductive (eta_env_gen Σ0 Σ) ind = lookup_inductive Σ ind.
Proof. now rewrite /lookup_inductive lookup_minductive_eta_env_gen. Qed.

Lemma lookup_constructor_eta_env_gen Σ0 Σ ind c :
  lookup_constructor (eta_env_gen Σ0 Σ) ind c = lookup_constructor Σ ind c.
Proof. now rewrite /lookup_constructor lookup_inductive_eta_env_gen. Qed.

Lemma lookup_constructor_eta_expand_env Σ ind c :
  lookup_constructor (eta_expand_env Σ) ind c = lookup_constructor Σ ind c.
Proof. now rewrite eta_expand_env_spec lookup_constructor_eta_env_gen. Qed.

Lemma lookup_projection_eta_env_gen Σ0 Σ p :
  lookup_projection (eta_env_gen Σ0 Σ) p = lookup_projection Σ p.
Proof. now rewrite /lookup_projection lookup_constructor_eta_env_gen. Qed.

Lemma rels_down_length n : #|rels_down n| = n.
Proof. induction n; cbn; congruence. Qed.

Lemma eta_tApp Σ Γ napp u v :
  eta Σ Γ napp (tApp u v) =
  let k := spine_missing Σ Γ (tApp u v) in
  if napp <? k then eta_wrap k (tApp (eta Σ Γ (S k) u) (eta Σ Γ 0 v))
  else tApp (eta Σ Γ (S napp) u) (eta Σ Γ 0 v).
Proof. reflexivity. Qed.

Lemma spine_missing_mkApps Σ Γ f args :
  spine_missing Σ Γ (mkApps f args) = spine_missing Σ Γ f - #|args|.
Proof.
  induction args in f |- *; cbn; [lia|]. rewrite IHargs /=. lia.
Qed.

Lemma eta_mkApps Σ Γ napp f args :
  spine_missing Σ Γ f <= #|args| + napp ->
  eta Σ Γ napp (mkApps f args) = mkApps (eta Σ Γ (#|args| + napp) f) (map (eta Σ Γ 0) args).
Proof.
  revert f napp; induction args as [|x args IH] using rev_ind; intros f napp H; [reflexivity|].
  rewrite mkApps_app. cbn [mkApps]. rewrite eta_tApp. cbv zeta.
  rewrite length_app /= in H.
  replace (spine_missing Σ Γ (tApp (mkApps f args) x)) with (spine_missing Σ Γ f - S #|args|)
    by (cbn [spine_missing_gen]; rewrite spine_missing_mkApps; lia).
  destruct (Nat.ltb_spec napp (spine_missing Σ Γ f - S #|args|)); [lia|].
  rewrite IH; [lia|].
  rewrite map_app mkApps_app length_app. cbn [mkApps map List.length].
  now replace (#|args| + 1 + napp) with (#|args| + S napp) by lia.
Qed.

Lemma eta_mkApps_wrap Σ Γ napp f args k :
  args <> [] -> spine_missing Σ Γ f = #|args| + k -> napp < k ->
  eta Σ Γ napp (mkApps f args) =
  eta_wrap k (mkApps (eta Σ Γ (#|args| + k) f) (map (eta Σ Γ 0) args)).
Proof.
  intros hne hm hn. destruct args as [|args x] using rev_case; [congruence|].
  rewrite mkApps_app. cbn [mkApps]. rewrite eta_tApp. cbv zeta.
  replace (spine_missing Σ Γ (tApp (mkApps f args) x)) with k
    by (cbn [spine_missing_gen]; rewrite spine_missing_mkApps; rewrite length_app /= in hm; lia).
  destruct (Nat.ltb_spec napp k); [|lia]. f_equal.
  rewrite length_app /= in hm |- *.
  rewrite eta_mkApps; [lia|].
  rewrite map_app mkApps_app. cbn [mkApps map].
  now replace (#|args| + 1 + k) with (#|args| + S k) by lia.
Qed.

Lemma rev_map_rarg_map (f : term -> term) (g : def term -> nat) mfix :
  (forall d, g (map_def f d) = g d) ->
  rev_map g (map (map_def f) mfix) = rev_map g mfix.
Proof.
  intros Hg. rewrite !rev_map_spec map_map. f_equal. now apply map_ext.
Qed.

Lemma eta_wrap_0 t : eta_wrap 0 t = t.
Proof. rewrite /eta_wrap /=. apply lift0_id. Qed.

Lemma isLazy_eta_wrap n t : ~~ isLazy t -> isLazy (eta_wrap n t) = false.
Proof. destruct n; [rewrite eta_wrap_0; now destruct isLazy|reflexivity]. Qed.

Lemma eta_isLazy Σ Γ napp t : isLazy (eta Σ Γ napp t) = isLazy t.
Proof.
  destruct t; cbn [eta_gen]; try reflexivity.
  - destruct nth_error; [destruct Nat.ltb|]; try reflexivity. now rewrite isLazy_eta_wrap.
  - destruct Nat.ltb; try reflexivity. now rewrite isLazy_eta_wrap.
  - match goal with |- context [tConstruct _ _ (map _ ?l)] => destruct l end; [|reflexivity]. cbn [map].
    destruct lookup_constructor_pars_args as [[p a]|]; [|reflexivity].
    destruct Nat.ltb; [now rewrite isLazy_eta_wrap|reflexivity].
  - destruct nth_error as [d|]; [|reflexivity].
    destruct (_ && _); [now rewrite isLazy_eta_wrap|reflexivity].
Qed.

Lemma eta_isLambdas n Σ Γ napp t : isLambdas n t -> isLambdas n (eta Σ Γ napp t).
Proof.
  induction n in t, Γ, napp |- *; [reflexivity|].
  intros H. destruct t; try discriminate H. cbn [eta_gen]. cbn in H. now apply IHn.
Qed.

Section Wf.
  Context {efl : EEnvFlags}.
  Context (hlam : has_tLambda) (happ : has_tApp) (hrel : has_tRel).
  Context (hblocks : cstr_as_blocks = false).

  Lemma eta_isLambda Σ0 Γ napp t : isLambda t -> isLambda (eta Σ0 Γ napp t).
  Proof. destruct t; cbn; auto. Qed.

  Lemma eta_wellformed Σ0 Σ t k Γ napp :
    wellformed Σ k t -> wellformed (eta_env_gen Σ0 Σ) k (eta Σ0 Γ napp t).
  Proof using hlam happ hrel hblocks.
    induction t in k, Γ, napp |- * using term_forall_list_ind; cbn [eta_gen]; intros wf.
    all: try (cbn in wf |- *; rtoProp; intuition (solve_all; eauto); fail).
    - destruct nth_error; [destruct Nat.ltb|]; auto.
      now apply wellformed_eta_wrap.
    - destruct Nat.ltb; [apply wellformed_eta_wrap; auto|]; cbn in wf |- *; rtoProp; intuition auto.
    - cbn in wf |- *. rewrite /lookup_constant lookup_env_eta_env_gen.
      rewrite /lookup_constant in wf.
      destruct lookup_env as [[[[]]|]|]; cbn in *; rtoProp; intuition auto.
    - cbn -[lookup_constructor lookup_constructor_pars_args] in wf. rewrite hblocks in wf. rtoProp. destruct args; [|easy].
      assert (wf' : wellformed (eta_env_gen Σ0 Σ) k (tConstruct i n [])).
      { cbn -[lookup_constructor lookup_constructor_pars_args]. rewrite hblocks lookup_constructor_eta_env_gen. rtoProp; intuition auto. }
      cbn [map]. destruct lookup_constructor_pars_args as [[p a]|]; auto.
      destruct Nat.ltb; auto. now apply wellformed_eta_wrap.
    - cbn -[lookup_inductive] in wf |- *. rtoProp. repeat split; auto.
      + now rewrite /wf_brs lookup_inductive_eta_env_gen length_map.
      + solve_all.
    - cbn -[lookup_projection] in wf |- *. rewrite lookup_projection_eta_env_gen. rtoProp; intuition auto.
    - assert (wf' : wellformed (eta_env_gen Σ0 Σ) k
        (tFix (map (map_def (eta Σ0 (rev_map fix_arity m ++ Γ) 0)) m) n)).
      { cbn in wf |- *. move/andP: wf => [/andP [hfix hl] hwf]. rewrite hfix /=. apply/andP; split.
        - rewrite forallb_map. solve_all. cbn. rewrite eta_isLazy.
          match goal with H : is_true (isLambda _ || _) |- _ =>
            move/orP: H => [H|H]; apply/orP; [left; now apply eta_isLambda|right; exact H] end.
        - rewrite /wf_fix_gen length_map. move/andP: hwf => [-> hb] /=. solve_all. now apply a. }
      destruct nth_error as [d|]; [destruct (_ && _)|]; auto.
      now apply wellformed_eta_wrap.
    - cbn in wf |- *. move/andP: wf => [/andP [-> hl] hwf] /=. apply/andP; split.
      + rewrite forallb_map. solve_all. now apply eta_isLambdas.
      + rewrite /wf_fix_gen length_map. move/andP: hwf => [-> hb] /=. solve_all. now apply a.
    - cbn in wf |- *. rewrite has_prim_map_prim. rtoProp. split; [intuition auto|]. solve_all.
      depelim H1; cbn; constructor. destruct p as [[IHd wd] IHv]. split; cbn; [now apply IHd|]. solve_all.
  Qed.

  Lemma fresh_global_eta_env_gen Σ0 Σ kn : fresh_global kn Σ -> fresh_global kn (eta_env_gen Σ0 Σ).
  Proof. rewrite /fresh_global /eta_env_gen. intros H. solve_all. Qed.

  Lemma eta_env_gen_wf Σ0 Σ : wf_glob Σ -> wf_glob (eta_env_gen Σ0 Σ).
  Proof using hlam happ hrel hblocks.
    induction 1; cbn; constructor; auto.
    - destruct d as [[[b|]]|]; cbn in *; auto. now apply eta_wellformed.
    - now apply fresh_global_eta_env_gen.
  Qed.

  Theorem eta_expand_program_wf (p : eprogram) :
    wf_eprogram efl p -> wf_eprogram efl (eta_expand_program p).
  Proof using hlam happ hrel hblocks.
    intros [wfe wft]. rewrite /eta_expand_program eta_expand_env_spec. split; cbn.
    - now apply eta_env_gen_wf.
    - now apply eta_wellformed.
  Qed.
End Wf.

Import EEtaExpandedFix.

Lemma lookup_constructor_declared_constructor Σ ind c mdecl idecl cdecl :
  lookup_constructor Σ ind c = Some (mdecl, idecl, cdecl) ->
  declared_constructor Σ (ind, c) mdecl idecl cdecl.
Proof.
  rewrite /lookup_constructor /lookup_inductive /lookup_minductive.
  rewrite /declared_constructor /declared_inductive /declared_minductive /=.
  destruct lookup_env as [[]|] => //=.
  destruct (nth_error (ind_bodies _) _) eqn:E1 => //=.
  destruct (nth_error (ind_ctors _) _) eqn:E2 => //=.
  intros [= <- <- <-]. auto.
Qed.

Lemma expanded_eta_wrap Σ n Γ h :
  (forall args, #|args| = n -> Forall (expanded Σ (repeat 0 n ++ Γ)) args ->
     expanded Σ (repeat 0 n ++ Γ) (mkApps (lift0 n h) args)) ->
  expanded Σ Γ (eta_wrap n h).
Proof.
  intros H. apply expanded_mk_lams, H; [apply rels_down_length|apply expanded_rels_down].
Qed.

Lemma expanded_mkApps_lambda Σ Γ f args :
  isLambda f -> expanded Σ Γ f -> Forall (expanded Σ Γ) args -> expanded Σ Γ (mkApps f args).
Proof.
  intros Hl Hf Ha. apply expanded_mkApps; auto. now destruct f.
Qed.

Lemma eta_wrap_isLambda n t : 0 < n -> isLambda (eta_wrap n t).
Proof. destruct n; [lia|reflexivity]. Qed.

Lemma expanded_mkApps_replace Σ Γ f l l' :
  expanded Σ Γ (mkApps f l) -> #|l| = #|l'| -> Forall (expanded Σ Γ) l' -> expanded Σ Γ (mkApps f l').
Proof.
  intros h hl hl'. apply isEtaExp_expanded. apply expanded_isEtaExp in h.
  have el' : forallb (isEtaExp Σ Γ) l' by solve_all; now apply expanded_isEtaExp.
  destruct (decompose_app f) as [hd us] eqn:da.
  have na := decompose_app_notApp _ _ _ da.
  rewrite (decompose_app_inv da) -!mkApps_app in h |- *.
  rewrite isEtaExp_mkApps // in h. rewrite isEtaExp_mkApps //.
  destruct (expanded_head_viewc hd); rewrite ?length_app -?hl ?forallb_app in h |- *; rtoProp; intuition auto.
Qed.

Lemma rev_map_fix_arity_lambdas mfix :
  forallb (fun d => isLambda (dbody d)) mfix ->
  rev_map fix_arity mfix = rev_map (fun d => S (rarg d)) mfix.
Proof.
  intros H. rewrite !rev_map_spec. f_equal.
  induction mfix as [|d mfix IH]; cbn in *; auto. move/andP: H => [Hd H].
  now rewrite IH // /fix_arity Hd.
Qed.

Section Expanded.
  Context {efl : EEnvFlags}.
  Context (hblocks : cstr_as_blocks = false).
  Context (hnolazy : has_tLazy_Force = false).
  Context (Σ0 Σ Σ' : global_declarations).
  Context (Hctor0 : forall ind c b, lookup_constructor Σ ind c = Some b -> lookup_constructor Σ0 ind c = Some b).
  Context (Hctor' : forall ind c, lookup_constructor Σ' ind c = lookup_constructor Σ ind c).

  Lemma eta_expanded t Γ napp args :
    wellformed Σ #|Γ| t ->
    Forall (expanded Σ' Γ) args -> napp <= #|args| ->
    expanded Σ' Γ (mkApps (eta Σ0 Γ napp t) args).
  Proof using hblocks hnolazy Hctor0 Hctor'.
    induction t in Γ, napp, args |- * using term_forall_list_ind; cbn [eta_gen]; intros wf Hargs Hnapp.
    all: try lazymatch goal with
      | |- expanded _ _ (mkApps (tApp _ _) _) => idtac
      | |- _ => eapply expanded_mkApps; [reflexivity| |assumption]
      end.
    all: try (constructor; fail).
    - (* tRel *)
      cbn in wf. move/andP: wf => [_ /Nat.ltb_lt wf].
      destruct (nth_error Γ n) as [m|] eqn:E; [|apply nth_error_None in E; lia].
      destruct (Nat.ltb_spec napp m).
      + apply expanded_mkApps_lambda; [apply eta_wrap_isLambda; lia| |assumption].
        apply expanded_eta_wrap. intros args' Hlen Hargs'. cbn.
        eapply expanded_tRel_app; [|rewrite Hlen; reflexivity|assumption].
        rewrite nth_error_app2 repeat_length; [lia|].
        now replace (m + n - m) with n by lia.
      + eapply expanded_tRel_app; tea. lia.
    - (* tEvar *)
      cbn in wf. rtoProp. constructor. solve_all. now apply (a Γ 0 []).
    - (* tLambda *)
      cbn in wf. rtoProp. constructor. now apply (IHt (0 :: Γ) 0 []).
    - (* tLetIn *)
      cbn in wf. rtoProp. constructor; [now apply (IHt1 Γ 0 [])|now apply (IHt2 (0 :: Γ) 0 [])].
    - (* tApp *)
      cbn in wf. rtoProp.
      have IH2 : expanded Σ' Γ (eta Σ0 Γ 0 t2) by apply (IHt2 Γ 0 []); intuition auto.
      set (k := spine_missing Σ0 Γ (tApp t1 t2)).
      destruct (Nat.ltb_spec napp k).
      + apply expanded_mkApps_lambda; [apply eta_wrap_isLambda; lia| |assumption].
        apply expanded_eta_wrap. intros args' hlen hargs'.
        have h0 : expanded Σ' Γ (mkApps (tApp (eta Σ0 Γ (S k) t1) (eta Σ0 Γ 0 t2)) (repeat tBox k)).
        { change (expanded Σ' Γ (mkApps (eta Σ0 Γ (S k) t1) (eta Σ0 Γ 0 t2 :: repeat tBox k))).
          apply IHt1; [intuition auto| |cbn; rewrite repeat_length; lia].
          constructor; [exact IH2|]. apply Forall_forall. intros x hx.
          apply repeat_spec in hx. subst x. constructor. }
        have h1 := expanded_lift Σ' Γ (repeat 0 k) [] _ h0. cbn [app List.length] in h1.
        rewrite repeat_length lift_mkApps in h1.
        eapply expanded_mkApps_replace; [exact h1| |exact hargs'].
        now rewrite length_map repeat_length hlen.
      + change (expanded Σ' Γ (mkApps (eta Σ0 Γ (S napp) t1) (eta Σ0 Γ 0 t2 :: args))).
        apply IHt1; [intuition auto| |cbn; lia].
        constructor; auto.
    - (* tConstruct *)
      cbn -[lookup_constructor lookup_constructor_pars_args] in wf. rewrite hblocks in wf.
      move/andP: wf => [/andP [_ hl] hnil]. destruct args0; [|easy]. cbn [map].
      destruct (lookup_constructor Σ i n) as [[[mdecl idecl] cdecl]|] eqn:E; [|easy].
      have E0 := Hctor0 _ _ _ E.
      have Hd : declared_constructor Σ' (i, n) mdecl idecl cdecl.
      { apply lookup_constructor_declared_constructor. now rewrite Hctor'. }
      rewrite /lookup_constructor_pars_args E0 /=.
      destruct (Nat.ltb_spec napp (ind_npars mdecl + cstr_nargs cdecl)).
      + apply expanded_mkApps_lambda; [apply eta_wrap_isLambda; lia| |assumption].
        apply expanded_eta_wrap. intros args' Hlen Hargs'. cbn.
        eapply expanded_tConstruct_app; tea. lia.
      + eapply expanded_tConstruct_app; tea. lia.
    - (* tCase *)
      cbn -[lookup_inductive] in wf. rtoProp. destruct p as [ind pars]. constructor.
      + apply (IHt Γ 0 []); intuition auto.
      + solve_all. apply (a (repeat 0 #|x.1| ++ Γ) 0 []); auto.
        now rewrite length_app repeat_length.
    - (* tProj *)
      cbn -[lookup_projection] in wf. rtoProp. constructor. apply (IHt Γ 0 []); intuition auto.
    - (* tFix *)
      cbn in wf. move/andP: wf => [/andP [_ hl0] /andP [/Nat.ltb_lt hidx hwf]].
      have hl : forallb (fun d => isLambda (dbody d)) m.
      { eapply forallb_impl; [|exact hl0]. intros x _. now rewrite hnolazy orb_false_r. }
      clear hl0. rewrite (rev_map_fix_arity_lambdas m hl).
      set (Γ' := rev_map (fun d => S (rarg d)) m ++ Γ).
      set (m' := map (map_def (eta Σ0 Γ' 0)) m).
      have HΓ' : rev_map (fun d => 1 + rarg d) m' = rev_map (fun d => S (rarg d)) m.
      { subst m'. now rewrite rev_map_rarg_map. }
      have Hbodies : Forall (fun d => isLambda (dbody d) /\
          let ctx := rev_map (fun d => 1 + rarg d) m' in expanded Σ' (ctx ++ Γ) (dbody d)) m'.
      { cbn zeta. rewrite HΓ'. subst m'. apply Forall_map. solve_all.
        - now apply eta_isLambda.
        - apply (a Γ' 0 []); auto.
          now rewrite /Γ' length_app rev_map_spec List.length_rev length_map. }
      destruct (nth_error m n) as [d|] eqn:E; [|apply nth_error_None in E; lia].
      have E' : nth_error m' n = Some (map_def (eta Σ0 Γ' 0) d).
      { subst m'. now rewrite nth_error_map E. }
      have Hdl : isLambda (dbody d) := nth_error_forallb E hl.
      rewrite Hdl andb_true_l.
      destruct (Nat.leb_spec napp (rarg d)).
      + apply expanded_mkApps_lambda; [reflexivity| |assumption].
        apply expanded_eta_wrap. intros args' Hlen Hargs'. cbn [lift].
        eapply expanded_tFix.
        * cbn zeta. rewrite rev_map_rarg_map //. rewrite HΓ'.
          apply Forall_map. eapply Forall_impl; [exact Hbodies|].
          cbn. intros x [Hx1 Hx2]. split; [now destruct (dbody x)|].
          rewrite HΓ' in Hx2. rewrite length_map.
          have -> : #|m| + 0 = #|rev_map (fun d => S (rarg d)) m|
            by rewrite rev_map_spec List.length_rev length_map; lia.
          set (r := repeat 0 (S (rarg d))).
          have -> : S (rarg d) = #|r| by rewrite /r repeat_length.
          exact (expanded_lift Σ' Γ r _ (dbody x) Hx2).
        * assumption.
        * destruct args'; [discriminate|congruence].
        * rewrite nth_error_map E'. reflexivity.
        * cbn. lia.
      + eapply expanded_tFix; tea.
        * destruct args; [cbn in Hnapp; lia|congruence].
        * cbn. lia.
    - (* tCoFix *)
      cbn in wf. move/andP: wf => [_ /andP [_ hwf]]. constructor.
      rewrite length_map. apply Forall_map. solve_all.
      apply (a (repeat 0 #|m| ++ Γ) 0 []); auto.
      now rewrite length_app repeat_length.
    - (* tPrim *)
      cbn in wf. move/andP: wf => [_ hwf]. constructor.
      depelim X; cbn; constructor. destruct p as [IHd IHv]. cbn in hwf. move/andP: hwf => [hd hv].
      split; cbn; [now apply (IHd Γ 0 [])|]. solve_all. now apply (a0 Γ 0 []).
    - (* tLazy *)
      cbn in wf. rtoProp. constructor. apply (IHt Γ 0 []); intuition auto.
    - (* tForce *)
      cbn in wf. rtoProp. constructor. apply (IHt Γ 0 []); intuition auto.
  Qed.
End Expanded.

Lemma extends_tail kn d Σ Σ0 :
  fresh_global kn Σ -> extends ((kn, d) :: Σ) Σ0 -> extends Σ Σ0.
Proof.
  intros Hf Hext kn' decl Hl. apply Hext. cbn.
  destruct (eqb_spec kn' kn); auto. subst.
  now apply lookup_env_Some_fresh in Hl.
Qed.

Lemma eta_env_gen_expanded {efl : EEnvFlags} Σ0 Σ :
  cstr_as_blocks = false -> has_tLazy_Force = false ->
  wf_glob Σ0 -> extends Σ Σ0 -> wf_glob Σ ->
  expanded_global_env (eta_env_gen Σ0 Σ).
Proof.
  intros hblocks hnolazy wf0 Hext wf. induction wf; cbn; constructor.
  - apply IHwf. eapply extends_tail; tea.
  - destruct d as [[[b|]]|]; cbn in *; auto.
    have Hext' : extends Σ Σ0 by (eapply extends_tail; tea).
    apply (eta_expanded hblocks hnolazy Σ0 Σ (eta_env_gen Σ0 Σ)
             (fun ind c b => extends_lookup_constructor wf0 Hext' ind c b)
             (lookup_constructor_eta_env_gen Σ0 Σ) b [] 0 []); auto.
Qed.

Theorem eta_expand_program_expanded {efl : EEnvFlags} (p : eprogram) :
  cstr_as_blocks = false -> has_tLazy_Force = false ->
  wf_eprogram efl p -> expanded_eprogram (eta_expand_program p).
Proof.
  intros hblocks hnolazy [wfe wft]. rewrite /eta_expand_program eta_expand_env_spec. split; cbn.
  - apply eta_env_gen_expanded; auto. now intros ? ?.
  - apply (eta_expanded hblocks hnolazy p.1 p.1 (eta_env_gen p.1 p.1) (fun _ _ _ H => H)
             (lookup_constructor_eta_env_gen p.1 p.1) p.2 [] 0 []); auto.
Qed.

Corollary eta_expand_program_expanded_lazy_free {efl : EEnvFlags} (p : eprogram) :
  cstr_as_blocks = false ->
  wf_eprogram efl p -> lazy_free_env p.1 -> lazy_free p.2 ->
  expanded_eprogram (eta_expand_program p).
Proof.
  intros hblocks [wfe wft] lfe lft.
  apply (eta_expand_program_expanded (efl := switch_off_lazy efl)); auto.
  split; [now apply wf_glob_switch_off_lazy|now apply wellformed_switch_off_lazy].
Qed.

Lemma Forall_map_id {A} (f : A -> A) l : Forall (fun x => f x = x) l -> map f l = l.
Proof. induction 1; cbn; congruence. Qed.

Section Identity.
  Context (Σ0 Σ : global_declarations).
  Context (Hctor : forall ind c mdecl idecl cdecl,
    declared_constructor Σ (ind, c) mdecl idecl cdecl ->
    lookup_constructor Σ0 ind c = Some (mdecl, idecl, cdecl)).

  Lemma eta_expanded_id_gen Γ t : expanded Σ Γ t ->
    spine_missing Σ0 Γ t = 0 /\ forall napp, eta Σ0 Γ napp t = t.
  Proof using Hctor.
    induction 1 using expanded_ind.
    - (* rel *)
      have hs : spine_missing Σ0 Γ (tRel n) <= #|args| by cbn; rewrite H; lia.
      split; [rewrite spine_missing_mkApps; lia|intros napp].
      rewrite eta_mkApps; [lia|]. cbn [eta_gen]. rewrite H.
      replace (#|args| + napp <? m) with false by (symmetry; apply Nat.ltb_ge; lia).
      f_equal. eapply Forall_map_id; solve_all.
    - split; [reflexivity|reflexivity].
    - split; [reflexivity|intros napp]. cbn. f_equal. eapply Forall_map_id; solve_all.
    - split; [reflexivity|intros napp]. cbn. f_equal. now apply IHexpanded.
    - split; [reflexivity|intros napp]. cbn. f_equal; [now apply IHexpanded1|now apply IHexpanded2].
    - (* other head *)
      destruct IHexpanded as [hs hf].
      split; [rewrite spine_missing_mkApps hs; lia|intros napp].
      rewrite eta_mkApps; [lia|]. rewrite hf.
      f_equal. eapply Forall_map_id; solve_all.
    - split; reflexivity.
    - split; [reflexivity|intros napp]. cbn. destruct IHexpanded as [_ ->].
      f_equal. rewrite -{2}(map_id branches).
      eapply map_ext_Forall. solve_all; destruct x; cbn in *; f_equal; auto.
    - split; [reflexivity|intros napp]. cbn. f_equal. now apply IHexpanded.
    - (* fix *)
      have hl : forallb (fun d => isLambda (dbody d)) mfix.
      { solve_all; now destruct H. }
      have hd : isLambda (dbody d) := nth_error_forallb H4 hl.
      have hs : spine_missing Σ0 Γ (tFix mfix idx) <= #|args|.
      { cbn. rewrite H4 /fix_arity hd. lia. }
      split; [rewrite spine_missing_mkApps; lia|intros napp].
      rewrite eta_mkApps; [lia|]. cbn [eta_gen]. rewrite H4.
      rewrite (rev_map_fix_arity_lambdas mfix hl).
      replace (#|args| + napp <=? rarg d) with false.
      2:{ symmetry; apply Nat.leb_gt; lia. }
      rewrite andb_false_r. f_equal; [|eapply Forall_map_id; solve_all].
      f_equal. eapply Forall_map_id. solve_all.
    - split; [reflexivity|intros napp]. cbn. f_equal. eapply Forall_map_id. solve_all.
    - (* constructor *)
      have hl : lookup_constructor_pars_args Σ0 ind idx = Some (ind_npars mind, cstr_nargs cdecl).
      { rewrite /lookup_constructor_pars_args (Hctor _ _ _ _ _ H) //. }
      have hs : spine_missing Σ0 Γ (tConstruct ind idx []) <= #|args|.
      { cbn -[lookup_constructor_pars_args]. rewrite hl. lia. }
      split; [rewrite spine_missing_mkApps; lia|intros napp].
      rewrite eta_mkApps; [lia|]. cbn [eta_gen map]. rewrite hl.
      replace (#|args| + napp <? _) with false.
      2:{ symmetry; apply Nat.ltb_ge; lia. }
      f_equal. eapply Forall_map_id; solve_all.
    - split; [reflexivity|intros napp]. cbn. f_equal. eapply map_prim_id_prop; tea. cbn. intuition auto.
    - split; [reflexivity|intros napp]. cbn. f_equal. now apply IHexpanded.
    - split; [reflexivity|intros napp]. cbn. f_equal. now apply IHexpanded.
    - split; reflexivity.
  Qed.

  Lemma eta_expanded_id Γ t : expanded Σ Γ t -> forall napp, eta Σ0 Γ napp t = t.
  Proof using Hctor. intros h. exact (proj2 (eta_expanded_id_gen Γ t h)). Qed.
End Identity.

Lemma eta_env_gen_expanded_id {efl : EEnvFlags} Σ0 Σ :
  wf_glob Σ0 -> extends Σ Σ0 -> wf_glob Σ ->
  expanded_global_env Σ -> eta_env_gen Σ0 Σ = Σ.
Proof.
  intros wf0 Hext wf. induction wf; cbn; auto.
  intros hexp; depelim hexp. f_equal.
  - destruct d as [[[b|]]|]; cbn in *; auto.
    have Hext' : extends Σ Σ0 by (eapply extends_tail; tea).
    unfold on_snd, eta_decl, eta_constant_decl; cbn [fst snd option_map cst_body].
    rewrite (eta_expanded_id Σ0 Σ _ [] b); tea; try reflexivity.
    intros ind c mdecl' idecl cdecl hd.
    eapply extends_lookup_constructor; tea.
    now apply declared_constructor_lookup in hd.
  - apply IHwf; auto. eapply extends_tail; tea.
Qed.

Lemma eta_expand_program_id {efl : EEnvFlags} (p : eprogram) :
  wf_glob p.1 -> expanded_eprogram p -> eta_expand_program p = p.
Proof.
  intros wf [expΣ expt]. destruct p as [Σ t]; rewrite /eta_expand_program /= eta_expand_env_spec.
  f_equal.
  - eapply eta_env_gen_expanded_id; tea. now intros ? ?.
  - eapply eta_expanded_id; tea.
    intros ind c mdecl' idecl cdecl hd. now apply declared_constructor_lookup in hd.
Qed.

Section EtaExt.
  Context {efl : EEnvFlags} (Σ Σ' : global_declarations).
  Hypothesis Hl : forall ind c, isSome (lookup_constructor Σ ind c) ->
    lookup_constructor_pars_args Σ ind c = lookup_constructor_pars_args Σ' ind c.

  Lemma spine_missing_ext k Γ t : wellformed Σ k t -> spine_missing Σ Γ t = spine_missing Σ' Γ t.
  Proof.
    induction t in k |- *; cbn -[lookup_constructor_pars_args lookup_constructor]; intros wf;
      rtoProp; try reflexivity.
    - erewrite IHt1; eauto.
    - destruct args; [|reflexivity]. rewrite Hl //; intuition auto.
  Qed.

  Lemma eta_ext k Γ napp t : wellformed Σ k t -> eta Σ Γ napp t = eta Σ' Γ napp t.
  Proof.
    induction t in k, Γ, napp |- * using term_forall_list_ind; intros wf.
    all: try (cbn [eta_gen]; cbn -[lookup_constructor] in wf; rtoProp; f_equal; solve_all; eauto; fail).
    - rewrite !eta_tApp. cbn zeta. rewrite (spine_missing_ext k Γ _ wf).
      cbn in wf; rtoProp. destruct Nat.ltb; [f_equal|]; f_equal; eauto.
    - cbn [eta_gen]. cbn -[lookup_constructor lookup_constructor_pars_args] in wf. rtoProp.
      have -> : map (eta Σ Γ 0) args = map (eta Σ' Γ 0) args.
      { destruct args; [reflexivity|]. destruct cstr_as_blocks; rtoProp; try discriminate; solve_all. }
      destruct args; [|reflexivity]. rewrite Hl //.
    - cbn [eta_gen]. cbn in wf. rtoProp.
      have -> : map (map_def (eta Σ (rev_map fix_arity m ++ Γ) 0)) m =
        map (map_def (eta Σ' (rev_map fix_arity m ++ Γ) 0)) m.
      { move: H0; rewrite /wf_fix_gen => /andP[_ hb]. solve_all. }
      reflexivity.
    - cbn [eta_gen]. cbn in wf. rtoProp. f_equal.
      move: H0; rewrite /wf_fix_gen => /andP[_ hb]. solve_all.
  Qed.
End EtaExt.

Lemma eta_ext_extends {efl : EEnvFlags} Σ Σ' k Γ napp t :
  wf_glob Σ' -> extends Σ Σ' -> wellformed Σ k t -> eta Σ Γ napp t = eta Σ' Γ napp t.
Proof.
  intros wf ext wft. eapply eta_ext; [|exact wft].
  intros ind c h. rewrite /lookup_constructor_pars_args.
  destruct (lookup_constructor Σ ind c) eqn:e; [|discriminate].
  now rewrite (extends_lookup_constructor wf ext _ _ _ e).
Qed.

Lemma eta_expand_env_extends {efl : EEnvFlags} Σ Σ' :
  wf_glob Σ -> wf_glob Σ' -> extends Σ Σ' -> extends (eta_expand_env Σ) (eta_expand_env Σ').
Proof.
  intros wf wf' ext kn d.
  rewrite !eta_expand_env_spec.
  rewrite !lookup_env_eta_env_gen.
  destruct (lookup_env Σ kn) as [g|] eqn:e; cbn; [|discriminate].
  intros [= <-]. rewrite (ext _ _ e) /=. f_equal.
  have wfd := lookup_env_wellformed wf e.
  destruct g as [[[b|]]|]; cbn in wfd |- *; try reflexivity.
  rewrite /eta_constant_decl_gen /=. erewrite (eta_ext_extends Σ Σ'); [reflexivity|tea..].
Qed.

Lemma isLambda_mkApps_cons f a l : isLambda (mkApps f (a :: l)) = false.
Proof. induction l in f, a |- *; [reflexivity|]. exact (IHl (tApp f a) a0). Qed.

Lemma eta_function Σ Γ t :
  isLambda t || isFixApp t || isCoFix (head t) ->
  isLambda (eta Σ Γ 0 t) || isFixApp (eta Σ Γ 0 t) || isCoFix (head (eta Σ Γ 0 t)).
Proof.
  destruct (decompose_app t) as [h args] eqn:Hd.
  have Hna := decompose_app_notApp _ _ _ Hd.
  rewrite (decompose_app_inv Hd). clear Hd.
  destruct args as [|a args'].
  - cbn [mkApps]. intros H. destruct h; cbn in H, Hna; try discriminate; cbn [eta_gen].
    + reflexivity.
    + cbv zeta. lazymatch goal with |- context [nth_error ?m ?n] => destruct (nth_error m n) end; [|reflexivity].
      destruct (isLambda _ && _); [|reflexivity]. now rewrite /eta_wrap.
    + reflexivity.
  - rewrite isLambda_mkApps_cons isFixApp_mkApps head_mkApps. intros H.
    destruct (Nat.leb_spec (spine_missing Σ Γ h) #|a :: args'|).
    + rewrite (eta_mkApps Σ Γ 0 h (a :: args')); [lia|]. cbn [map].
      rewrite isLambda_mkApps_cons isFixApp_mkApps head_mkApps /=.
      destruct h; cbn in H, Hna; try discriminate; cbn [eta_gen].
      * cbn [spine_missing_gen] in *. cbv zeta.
        lazymatch goal with |- context [nth_error ?m ?n] => destruct (nth_error m n) as [d|] end; [|reflexivity].
        unfold fix_arity in *. destruct (isLambda (dbody d)); cbn; [|reflexivity].
        rewrite (proj2 (Nat.leb_gt _ _)); [cbn in *; lia|]. reflexivity.
      * reflexivity.
    + destruct (spine_missing Σ Γ h - #|a :: args'|) as [|k] eqn:E; [lia|].
      rewrite (eta_mkApps_wrap Σ Γ 0 h (a :: args') (S k)); [congruence|lia|lia|].
      now rewrite /eta_wrap.
Qed.

From MetaRocq.Erasure.Typed Require ExAst.
From MetaRocq.Erasure Require EReorderCstrs.

Definition eta_ex_decl (Σ0 : global_declarations) (d : ExAst.global_decl) : ExAst.global_decl :=
  match d with
  | ExAst.ConstantDecl cst =>
    ExAst.ConstantDecl {| ExAst.cst_type := ExAst.cst_type cst;
                          ExAst.cst_body := option_map (eta Σ0 [] 0) (ExAst.cst_body cst) |}
  | _ => d
  end.

Definition eta_expand_ex_env (Σ : ExAst.global_env) : ExAst.global_env :=
  map (on_snd (eta_ex_decl (ExAst.trans_env Σ))) Σ.

Definition eta_expand_typed_program (p : ExAst.global_env * term) : ExAst.global_env * term :=
  (eta_expand_ex_env p.1, eta (ExAst.trans_env p.1) [] 0 p.2).

Lemma trans_env_eta_ex_gen Σ0 Σ :
  ExAst.trans_env (map (on_snd (eta_ex_decl Σ0)) Σ) = eta_env_gen Σ0 (ExAst.trans_env Σ).
Proof.
  induction Σ as [|[[kn b] d] Σ IH]; cbn; auto.
  f_equal; auto. unfold on_snd; cbn. f_equal.
  destruct d as [cst|mib|[o|]]; cbn; auto.
Qed.

Lemma trans_env_eta_expand_ex_env Σ :
  ExAst.trans_env (eta_expand_ex_env Σ) = eta_expand_env (ExAst.trans_env Σ).
Proof. rewrite eta_expand_env_spec. apply trans_env_eta_ex_gen. Qed.

Lemma wf_inductives_mapping_eta_expand_env Σ m :
  EReorderCstrs.wf_inductives_mapping Σ m ->
  EReorderCstrs.wf_inductives_mapping (eta_expand_env Σ) m.
Proof.
  unfold EReorderCstrs.wf_inductives_mapping, EReorderCstrs.wf_inductive_mapping.
  intros H. eapply forallb_impl; [|exact H]. intros [ind [na tags]] _.
  now rewrite eta_expand_env_spec (lookup_inductive_eta_env_gen Σ Σ).
Qed.
