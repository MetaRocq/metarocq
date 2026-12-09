(** Forward-simulation relation [R] for [ELboxOpts]. *)

From Stdlib Require Import List Arith Lia ssreflect ssrbool Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EInduction ELiftSubst ECSubst
  EGlobalEnv EWcbvEval EProgram EWellformed.
From MetaRocq.Erasure.Optimizations Require Import ELboxOpts ELboxOptsSimDB.
From Equations Require Import Equations.

Import ListNotations.
Local Open Scope bool_scope.

Definition all_rebuild (ind : inductive) (brs : list (list name × term)) : bool :=
  forallb (fun '(i, br) => rebuilds ind i br) (combine (seq 0 #|brs|) brs).

Lemma forallb_combine_seq {A} (f : nat -> A -> bool) (l : list A) s c x :
  forallb (fun '(i, x) => f i x) (combine (seq s #|l|) l) ->
  nth_error l c = Some x -> f (s + c) x.
Proof.
  induction l in s, c |- *; cbn; [destruct c; discriminate|].
  move/andP => [Hx Hl]. destruct c; cbn.
  - intros [= <-]. now rewrite Nat.add_0_r.
  - intros H. rewrite -Nat.add_succ_comm. now apply IHl.
Qed.

Lemma all_rebuild_nth ind brs c br :
  all_rebuild ind brs -> nth_error brs c = Some br -> rebuilds ind c br.
Proof. intros H E. exact (forallb_combine_seq (rebuilds ind) brs 0 c br H E). Qed.

Lemma rels_spec (n : nat) (l : list term) s :
  forallb (fun '(p, a) => match a with tRel r => Nat.eqb r (n - 1 - p) | _ => false end)
    (combine (seq s #|l|) l) ->
  l = map (fun p => tRel (n - 1 - p)) (seq s #|l|).
Proof.
  induction l in s |- *; cbn; auto.
  move/andP => [Hx Hl]. destruct a; try discriminate.
  apply Nat.eqb_eq in Hx. subst. f_equal. now apply IHl.
Qed.

Lemma rebuilds_spec ind i br :
  rebuilds ind i br ->
  exists args0 args1, br.2 = mkApps (tConstruct ind i args0) args1 /\
    args0 ++ args1 = map (fun p => tRel (#|br.1| - 1 - p)) (seq 0 #|br.1|).
Proof.
  unfold rebuilds. destruct decompose_app as [hd args1] eqn:E.
  apply decompose_app_inv in E.
  destruct hd; try discriminate.
  move/andP => [/andP [/andP [Hi Hc] Hn] Hr].
  apply Nat.eqb_eq in Hc, Hn.
  match type of Hi with is_true (_ == ?x) => destruct (eqb_spec ind x); [|discriminate] end.
  subst. exists args, args1. split; [exact E|].
  rewrite -Hn in Hr |- *. now apply rels_spec.
Qed.

Lemma rebuilds_closed ind i br : rebuilds ind i br -> closedn #|br.1| br.2.
Proof.
  intros (args0 & args1 & -> & E)%rebuilds_spec.
  rewrite closedn_mkApps /=.
  rewrite -forallb_app E forallb_map.
  apply forallb_forall. intros p Hp%in_seq. cbn. apply Nat.ltb_lt. lia.
Qed.

Lemma all_rebuild_csubst ind brs a k :
  all_rebuild ind brs ->
  map (fun br => (br.1, csubst a (#|br.1| + k) br.2)) brs = brs.
Proof.
  intros H. rewrite -{2}(map_id brs). apply map_ext_in. intros br Hbr.
  apply In_nth_error in Hbr as [c Hc].
  have Hcl := rebuilds_closed _ _ _ (all_rebuild_nth _ _ _ _ H Hc).
  destruct br; cbn in *. f_equal. apply csubst_closed.
  eapply closed_upwards; tea. lia.
Qed.

Fixpoint deadlam (n : nat) (t : term) : Prop :=
  match n with
  | 0 => exists na d, t = tLambda na (lift0 1 d)
  | S n => exists na b, t = tLambda na b /\ deadlam n b
  end.

Definition param_dead (mf : mfixpoint term) (idx i : nat) : Prop :=
  exists d, nth_error mf idx = Some d /\ deadlam i (dbody d).

Inductive eta_args (dead : nat -> Prop) : nat -> list name -> list term -> Prop :=
| eta_nil j : eta_args dead j [] []
| eta_var j x xs args :
    eta_args dead (S j) xs args -> eta_args dead j (x :: xs) (tRel #|xs| :: args)
| eta_box j x xs args :
    dead j -> eta_args dead (S j) xs args -> eta_args dead j (x :: xs) (tBox :: args).

Definition dead_head (f : term) : Prop :=
  deadlam 0 f \/
  exists mf idx cs, f = mkApps (tFix mf idx) cs /\ param_dead mf idx #|cs|.

Inductive crw : term -> term -> Prop :=
| crw_iota ci ind c args brs br :
    nth_error brs c = Some br -> #|args| = ci.2 + #|br.1| ->
    crw (tCase ci (tConstruct ind c args) brs) (bind_lets 0 (List.rev br.1) (skipn ci.2 args) br.2)
| crw_iota_app ci ind c args brs br :
    nth_error brs c = Some br -> #|args| = ci.2 + #|br.1| ->
    crw (tCase ci (mkApps (tConstruct ind c []) args) brs)
        (bind_lets 0 (List.rev br.1) (skipn ci.2 args) br.2)
| crw_let ci z v b brs :
    crw (tCase ci (tLetIn z v b) brs) (tLetIn z v (tCase ci b (lift_brs 1 brs)))
| crw_case ci ci1 d brs1 brs :
    crw (tCase ci (tCase ci1 d brs1) brs)
        (tCase ci1 d (map (fun br => (br.1, tCase ci br.2 (lift_brs #|br.1| brs))) brs1)).

Lemma closedn_bind_lets args : forall n nas b k,
  forallb (closedn k) args -> closedn (#|args| + n + k) b ->
  closedn (n + k) (bind_lets n nas args b).
Proof.
  induction args as [|a args IH]; intros n nas b k; cbn; [auto|].
  move/andP => [ca cargs] cb. apply/andP; split.
  - rewrite Nat.add_comm. now apply closedn_lift.
  - apply (IH (S n)); auto. replace (#|args| + S n + k) with (S (#|args| + n + k)) by lia. exact cb.
Qed.

Lemma closedn_lift_brs n k brs :
  forallb (fun br => closedn (#|br.1| + k) br.2) brs ->
  forallb (fun br => closedn (#|br.1| + (n + k)) br.2) (lift_brs n brs).
Proof.
  intros H. unfold lift_brs. rewrite forallb_map. cbn. solve_all.
  replace (#|x.1| + (n + k)) with (#|x.1| + k + n) by lia. now apply closedn_lift.
Qed.

Lemma crw_closed k t u : crw t u -> closedn k t -> closedn k u.
Proof.
  destruct 1; cbn.
  1-2: move/andP => [cargs cbrs];
    try (rewrite closedn_mkApps in cargs; move/andP: cargs => [_ cargs]);
    apply (closedn_bind_lets (skipn ci.2 args) 0 _ _ k); [now apply forallb_skipn|];
    rewrite Nat.add_0_r length_skipn H0;
    replace (ci.2 + #|br.1| - ci.2) with #|br.1| by lia;
    apply forallb_All in cbrs;
    eapply All_nth_error in cbrs; tea.
  - move/andP => [/andP [cv cb] cbrs]. rewrite cv cb. cbn.
    now apply (closedn_lift_brs 1 k).
  - move/andP => [/andP [cd cbrs1] cbrs]. rewrite cd. cbn.
    rewrite forallb_map. cbn. have cl := closedn_lift_brs _ _ _ cbrs.
    solve_all. rtoProp; split; auto.
Qed.

Lemma csubst_lift_gen a n j k x :
  closed a -> csubst a (j + n + k) (lift n j x) = lift n j (csubst a (j + k) x).
Proof.
  intros cl. rewrite !closed_subst //.
  rewrite (commut_lift_subst_rec x [a] n (j + k) j); [lia|]. f_equal. lia.
Qed.

Lemma csubst_lift_brs a n k brs :
  closed a ->
  map (fun br : list name × term => (br.1, csubst a (#|br.1| + (n + k)) br.2)) (lift_brs n brs) =
  lift_brs n (map (fun br : list name × term => (br.1, csubst a (#|br.1| + k) br.2)) brs).
Proof.
  intros cl. unfold lift_brs. rewrite !map_map. apply map_ext. intros [nas b]. cbn. f_equal.
  rewrite -(csubst_lift_gen a n #|nas| k) //. f_equal. lia.
Qed.

Lemma csubst_bind_lets a k args : forall n nas b,
  closed a ->
  csubst a (n + k) (bind_lets n nas args b) =
  bind_lets n nas (map (csubst a k) args) (csubst a (#|args| + n + k) b).
Proof.
  induction args as [|a0 args IH]; intros n nas b cl; cbn; [reflexivity|].
  f_equal; [exact (csubst_lift_gen a n 0 k a0 cl)|].
  rewrite (IH (S n)) //. do 2 f_equal. lia.
Qed.

Lemma crw_csubst a k t u : closed a -> crw t u -> crw (csubst a k t) (csubst a k u).
Proof.
  intros cl H. destruct H.
  1-2: change (csubst a k (bind_lets 0 (List.rev br.1) (skipn ci.2 args) br.2))
      with (csubst a (0 + k) (bind_lets 0 (List.rev br.1) (skipn ci.2 args) br.2));
    rewrite csubst_bind_lets //; cbn; rewrite ?csubst_mkApps; cbn;
    rewrite Nat.add_0_r length_skipn H0 map_skipn;
    replace (ci.2 + #|br.1| - ci.2) with #|br.1| by lia.
  - apply (crw_iota ci ind c (map (csubst a k) args) _ (br.1, csubst a (#|br.1| + k) br.2)).
    + rewrite nth_error_map H //.
    + now rewrite length_map.
  - apply (crw_iota_app ci ind c (map (csubst a k) args) _ (br.1, csubst a (#|br.1| + k) br.2)).
    + rewrite nth_error_map H //.
    + now rewrite length_map.
  - cbn. rewrite (csubst_lift_brs a 1 k) //. apply crw_let.
  - cbn. rewrite map_map. cbn.
    match goal with |- crw _ (tCase _ _ ?B) =>
      replace B with
        (map (fun br : list name × term =>
           (br.1, tCase ci br.2
              (lift_brs #|br.1| (map (fun br : list name × term => (br.1, csubst a (#|br.1| + k) br.2)) brs))))
           (map (fun br : list name × term => (br.1, csubst a (#|br.1| + k) br.2)) brs1))
    end.
    + apply crw_case.
    + rewrite map_map. apply map_ext. intros [nas b]. cbn. do 2 f_equal.
      now rewrite csubst_lift_brs.
Qed.

(** Fixpoint bodies are lambdas or [tLazy]s, so the target keeps the [tLazy] [eval_force_fix] needs. *)

Definition fbody_shape (b : term) : bool := isLambda b || isLazy b.

Fixpoint fixshape (t : term) : bool :=
  match t with
  | tEvar _ l => forallb fixshape l
  | tLambda _ b => fixshape b
  | tLetIn _ v b => fixshape v && fixshape b
  | tApp f a => fixshape f && fixshape a
  | tConstruct _ _ l => forallb fixshape l
  | tCase _ d brs => fixshape d && forallb (fun br => fixshape br.2) brs
  | tProj _ u => fixshape u
  | tFix mfix _ => forallb (fun d => fbody_shape d.(dbody) && fixshape d.(dbody)) mfix
  | tCoFix mfix _ => forallb (fun d => fixshape d.(dbody)) mfix
  | tPrim p => test_prim fixshape p
  | tLazy u => fixshape u
  | tForce u => fixshape u
  | _ => true
  end.

Definition fix_shape (d d' : def term) : bool :=
  isLambda d.(dbody) || (isLazy d.(dbody) && isLazy d'.(dbody)).

Definition fix_shapes (mf mf' : mfixpoint term) : Prop := Forall2 (fun d d' => fix_shape d d') mf mf'.

Lemma fbody_shape_lift n k b : fbody_shape (lift n k b) = fbody_shape b.
Proof. destruct b; cbn; auto. destruct (Nat.leb k n0); reflexivity. Qed.

Lemma fbody_shape_subst s k b : fbody_shape b -> fbody_shape (subst s k b).
Proof. destruct b; cbn; auto; discriminate. Qed.

Lemma fbody_shape_csubst a k b : fbody_shape b -> fbody_shape (csubst a k b).
Proof. destruct b; cbn; auto; discriminate. Qed.

Lemma isLazy_csubst a k b : isLazy b -> isLazy (csubst a k b).
Proof. destruct b; cbn; auto; discriminate. Qed.

Lemma isLazy_substl s b : isLazy b -> isLazy (substl s b).
Proof.
  unfold substl. induction s in b |- *; cbn; auto. intros H. apply IHs. now apply isLazy_csubst.
Qed.

Lemma isLambda_substl s b : isLambda b -> isLambda (substl s b).
Proof.
  unfold substl. induction s in b |- *; cbn; auto. intros H. apply IHs. now apply isLambda_csubst.
Qed.

Lemma fix_shape_csubst a a' k d d' :
  fix_shape d d' -> fix_shape (map_def (csubst a k) d) (map_def (csubst a' k) d').
Proof.
  unfold fix_shape; cbn. move/orP => [H|/andP [H1 H2]].
  - now rewrite isLambda_csubst.
  - rewrite !isLazy_csubst //. now rewrite orb_true_r.
Qed.

Lemma fix_shapes_csubst a a' k mf mf' :
  fix_shapes mf mf' ->
  fix_shapes (map (map_def (csubst a k)) mf) (map (map_def (csubst a' k)) mf').
Proof.
  unfold fix_shapes. induction 1; cbn; constructor; auto. now apply fix_shape_csubst.
Qed.

Lemma fix_shapes_length mf mf' : fix_shapes mf mf' -> #|mf| = #|mf'|.
Proof. apply Forall2_length. Qed.

Lemma fix_shapes_nth mf mf' n d d' :
  fix_shapes mf mf' -> nth_error mf n = Some d -> nth_error mf' n = Some d' -> fix_shape d d'.
Proof.
  intros H. induction H in n |- *; destruct n; cbn; try discriminate; eauto.
  now intros [= <-] [= <-].
Qed.

Lemma fixshape_mkApps f args :
  fixshape (mkApps f args) = fixshape f && forallb fixshape args.
Proof.
  induction args in f |- *; cbn; [now rewrite andb_true_r|].
  rewrite IHargs. cbn. now rewrite andb_assoc.
Qed.

Lemma fixshape_lift n k t : fixshape (lift n k t) = fixshape t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn; auto.
  all: try (rewrite ?forallb_map; solve_all; fail).
  all: try (rewrite IHt1 IHt2 //; fail).
  - destruct (Nat.leb k n0); reflexivity.
  - rewrite forallb_map. cbn. eapply All_forallb_eq_forallb; tea. cbn. intros x IH.
    now rewrite fbody_shape_lift IH.
  - rewrite forallb_map. cbn. eapply All_forallb_eq_forallb; tea. cbn. intros x IH.
    now rewrite IH.
Qed.

Lemma fixshape_subst s k t :
  forallb fixshape s -> fixshape t -> fixshape (subst s k t).
Proof.
  intros Hs. induction t in k |- * using term_forall_list_ind; cbn; intros H; rtoProp; auto.
  1:{ destruct (Nat.leb k n); auto. destruct nth_error eqn:E; cbn; auto.
    rewrite fixshape_lift. exact (nth_error_forallb E Hs). }
  all: rewrite ?forallb_map; cbn; rtoProp; intuition auto; solve_all.
  - move/andP: b => [b1 b2]. apply/andP; split; [now apply fbody_shape_subst|now apply a].
  - eapply primProp_map. eapply primProp_impl; tea. cbn. intuition auto.
Qed.

Lemma fixshape_csubst a k t : fixshape a -> fixshape t -> fixshape (csubst a k t).
Proof.
  intros Ha. induction t in k |- * using term_forall_list_ind; cbn; intros H; rtoProp; auto.
  1:{ destruct (Nat.compare k n); auto. }
  all: rewrite ?forallb_map; cbn; rtoProp; intuition auto; solve_all.
  - move/andP: b => [b1 b2]. apply/andP; split; [now apply fbody_shape_csubst|now apply a0].
  - eapply primProp_map. eapply primProp_impl; tea. cbn. intuition auto.
Qed.

(** The heads of functions *)
Definition fun_head (w : term) : bool := isLambda w || isFixApp w.

Section Rel.
  Context {wfl : WcbvFlags} (Σ' : global_declarations).

  Definition cval (ind : inductive) (c : nat) (args : list term) : term :=
    if with_constructor_as_block then tConstruct ind c args
    else mkApps (tConstruct ind c []) args.

  Definition cfull (ind : inductive) (c n : nat) : Prop :=
    exists mdecl idecl cdecl,
      lookup_constructor Σ' ind c = Some (mdecl, idecl, cdecl) /\ n = cstr_arity mdecl cdecl.

  (** [tarity m w]: [w] is a function, a λ-abstraction or a fixpoint, and so are the values of
      its applications to up to [m] values. The values of the eta-reduced fixpoints
      ([R_fix_part]) are thus functions, as the λ-abstractions that they stand for. *)
  Fixpoint tarity (m : nat) (w : term) : Prop :=
    fun_head w /\
    match m with
    | 0 => True
    | S m => forall a', closed a' -> ∥ value Σ' a' ∥ ->
        exists w3, ∥ eval Σ' (tApp w a') w3 ∥ /\ tarity m w3
    end.

  Inductive tred : term -> term -> Prop :=
  | tred_iota ind pars cdecl d c args brs br :
      ∥ eval Σ' d (cval ind c args) ∥ -> closed d -> forallb (closedn 0) args ->
      constructor_isprop_pars_decl Σ' ind c = Some (false, pars, cdecl) ->
      nth_error brs c = Some br ->
      #|args| = pars + cstr_nargs cdecl -> #|skipn pars args| = #|br.1| ->
      tred (tCase (ind, pars) d brs) (iota_red pars args br)
  | tred_cofix ip d mfix idx args narg fn brs :
      ∥ eval Σ' d (mkApps (tCoFix mfix idx) args) ∥ -> closed d ->
      cunfold_cofix mfix idx = Some (narg, fn) -> closed (mkApps fn args) ->
      is_coind Σ' (inductive_mind ip.1) ->
      tred (tCase ip d brs) (tCase ip (mkApps fn args) brs)
  | tred_scrut ip d v brs :
      ∥ eval Σ' d v ∥ -> closed d -> closed v -> tred (tCase ip d brs) (tCase ip v brs).

  Inductive R : term -> term -> Prop :=
  | R_head t t' : Rh t t' -> R t t'
  | R_cofix ind c args v0 mfix idx args' narg fn :
      R (cval ind c args) v0 -> cfull ind c #|args| ->
      ∥ eval Σ' (mkApps fn args') v0 ∥ ->
      cunfold_cofix mfix idx = Some (narg, fn) ->
      ∥ value Σ' (mkApps (tCoFix mfix idx) args') ∥ ->
      closed (mkApps (tCoFix mfix idx) args') -> closed v0 ->
      is_coind Σ' (inductive_mind ind) ->
      R (cval ind c args) (mkApps (tCoFix mfix idx) args')
  | R_eval t v0 t' :
      R t v0 -> ∥ eval Σ' t' v0 ∥ -> closed t' -> closed v0 -> R t t'
  | R_exp ys s u t' :
      R s (mk_lambdas ys u) -> tred t' u ->
      closed (mk_lambdas ys u) -> closed (mk_lambdas ys t') ->
      R s (mk_lambdas ys t')
  | R_fix_part x xs mf idx cs args t0 w :
      R (mkApps (tFix mf idx) cs) t0 -> ∥ eval Σ' t0 w ∥ -> tarity #|xs| w ->
      eta_args (param_dead mf idx) #|cs| (x :: xs) args ->
      closed (mkApps (tFix mf idx) cs) -> closed t0 -> closed w ->
      R (tLambda x (mk_lambdas xs (mkApps (tFix mf idx) (cs ++ args)))) w
  with Rh : term -> term -> Prop :=
  | Rh_box : Rh tBox tBox
  | Rh_rel n : Rh (tRel n) (tRel n)
  | Rh_var na : Rh (tVar na) (tVar na)
  | Rh_const kn : Rh (tConst kn) (tConst kn)
  | Rh_evar n ts ts' : Rs ts ts' -> Rh (tEvar n ts) (tEvar n ts')
  | Rh_lambda na na' b b' : R b b' -> Rh (tLambda na b) (tLambda na' b')
  | Rh_letin na v v' b b' : R v v' -> R b b' -> Rh (tLetIn na v b) (tLetIn na v' b')
  | Rh_app f f' a a' : R f f' -> R a a' -> Rh (tApp f a) (tApp f' a')
  | Rh_case ci d d' brs brs' : R d d' -> Rbrs brs brs' -> Rh (tCase ci d brs) (tCase ci d' brs')
  | Rh_proj p u u' : R u u' -> Rh (tProj p u) (tProj p u')
  | Rh_fix mf mf' idx : Rdefs mf mf' -> fix_shapes mf mf' -> Rh (tFix mf idx) (tFix mf' idx)
  | Rh_cofix mf mf' idx : Rdefs mf mf' -> Rh (tCoFix mf idx) (tCoFix mf' idx)
  | Rh_construct ind c args args' : Rs args args' -> Rh (tConstruct ind c args) (tConstruct ind c args')
  | Rh_prim_int i : Rh (tPrim (prim_int i)) (tPrim (prim_int i))
  | Rh_prim_float f : Rh (tPrim (prim_float f)) (tPrim (prim_float f))
  | Rh_prim_string s : Rh (tPrim (prim_string s)) (tPrim (prim_string s))
  | Rh_prim_array d d' v v' :
      R d d' -> Rs v v' ->
      Rh (tPrim (prim_array {| array_default := d; array_value := v |}))
         (tPrim (prim_array {| array_default := d'; array_value := v' |}))
  | Rh_lazy u u' : R u u' -> Rh (tLazy u) (tLazy u')
  | Rh_force u u' : R u u' -> Rh (tForce u) (tForce u')
  | Rh_case_id ind d d' brs :
      R d d' -> all_rebuild ind brs -> Rh (tCase (ind, 0) d brs) d'
  | Rh_beta na b b' a a' :
      R b b' -> R a a' -> Rh (tApp (tLambda na b) a) (subst1 a' 0 b')
  | Rh_app_let z v v' b b' a a' :
      R v v' -> R b b' -> R a a' ->
      Rh (tApp (tLetIn z v b) a) (tLetIn z v' (tApp b' (lift0 1 a')))
  | Rh_app_case ci d d' brs brs' a a' :
      R d d' -> Rbrs brs brs' -> R a a' ->
      Rh (tApp (tCase ci d brs) a)
         (tCase ci d' (map (fun br => (br.1, tApp br.2 (lift0 #|br.1| a'))) brs'))
  | Rh_let_inline z v v' b b' :
      R v v' -> R b b' -> Rh (tLetIn z v b) (subst1 v' 0 b')
  | Rh_case_fun ci d d' brs brs1 ys :
      R d d' -> forallb (fun br => has_lambdas #|ys| br.2) brs ->
      Rbrs (map (fun br => (br.1, strip_lambdas #|ys| br.2)) brs) brs1 ->
      Rh (tCase ci d brs)
         (mk_lambdas ys (tCase ci (lift0 #|ys| d')
            (map (fun br => (br.1, exchange #|ys| #|br.1| 0 br.2)) brs1)))
  | Rh_fix_eta x xs F mf mf' idx args :
      F = tFix mf idx -> Rdefs mf mf' -> fix_arity_ok mf' idx (S #|xs|) ->
      eta_args (param_dead mf idx) 0 (x :: xs) args -> fix_shapes mf mf' ->
      Rh (tLambda x (mk_lambdas xs (mkApps (lift0 (S #|xs|) F) args))) (tFix mf' idx)
  (** any related closed value, not just a box: [R] is not reflexive *)
  | Rh_app_dead f t0 a' :
      R f t0 -> dead_head f -> closed f -> closed t0 -> closed a' -> ∥ value Σ' a' ∥ ->
      (exists a0, closed a0 /\ R a0 a') ->
      Rh (tApp f tBox) (tApp t0 a')
  | Rh_case_tgt ci d d' brs brs' u :
      R d d' -> Rbrs brs brs' -> crw (tCase ci d' brs') u -> Rh (tCase ci d brs) u
  with Rs : list term -> list term -> Prop :=
  | Rs_nil : Rs [] []
  | Rs_cons t t' l l' : R t t' -> Rs l l' -> Rs (t :: l) (t' :: l')
  with Rbrs : list (list name × term) -> list (list name × term) -> Prop :=
  | Rbrs_nil : Rbrs [] []
  | Rbrs_cons n b b' l l' : R b b' -> Rbrs l l' -> Rbrs ((n, b) :: l) ((n, b') :: l')
  with Rdefs : mfixpoint term -> mfixpoint term -> Prop :=
  | Rdefs_nil : Rdefs [] []
  | Rdefs_cons na b b' r l l' :
      R b b' -> Rdefs l l' ->
      Rdefs ({| dname := na; dbody := b; rarg := r |} :: l)
            ({| dname := na; dbody := b'; rarg := r |} :: l').

  Scheme R_mind := Minimality for R Sort Prop
  with Rh_mind := Minimality for Rh Sort Prop
  with Rs_mind := Minimality for Rs Sort Prop
  with Rbrs_mind := Minimality for Rbrs Sort Prop
  with Rdefs_mind := Minimality for Rdefs Sort Prop.
  Combined Scheme R_mutind from R_mind, Rh_mind, Rs_mind, Rbrs_mind, Rdefs_mind.

  Lemma head_cval ind c args :
    head (cval ind c args) = tConstruct ind c (if with_constructor_as_block then args else []).
  Proof. unfold cval. destruct with_constructor_as_block; [reflexivity|]. now rewrite head_mkApps. Qed.

  Lemma cval_block ind c args :
    with_constructor_as_block = true -> cval ind c args = tConstruct ind c args.
  Proof. unfold cval. now intros ->. Qed.

  Lemma cval_app ind c args :
    with_constructor_as_block = false -> cval ind c args = mkApps (tConstruct ind c []) args.
  Proof. unfold cval. now intros ->. Qed.

  Lemma cfull_isprop ind c b pars cdecl n :
    constructor_isprop_pars_decl Σ' ind c = Some (b, pars, cdecl) ->
    n = pars + cstr_nargs cdecl -> cfull ind c n.
  Proof.
    unfold constructor_isprop_pars_decl, cfull.
    destruct lookup_constructor as [[[mdecl idecl] cdecl']|]; [|discriminate].
    cbn. intros [= <- <- <-] ->. now eexists _, _, _.
  Qed.

  Lemma closedn_cval k ind c args : closedn k (cval ind c args) = forallb (closedn k) args.
  Proof. unfold cval. destruct with_constructor_as_block; [reflexivity|]. now rewrite closedn_mkApps. Qed.

  Lemma csubst_cval a k ind c args :
    csubst a k (cval ind c args) = cval ind c (map (csubst a k) args).
  Proof. unfold cval. destruct with_constructor_as_block; [reflexivity|]. now rewrite csubst_mkApps. Qed.

  Definition br_rel (br br' : list name × term) := br.1 = br'.1 /\ R br.2 br'.2.
  Definition def_rel (d d' : def term) :=
    dname d = dname d' /\ rarg d = rarg d' /\ R (dbody d) (dbody d').

  Lemma Rs_Forall2 l l' : Rs l l' <-> Forall2 R l l'.
  Proof. split; induction 1; constructor; auto. Qed.

  Lemma Rbrs_Forall2 l l' : Rbrs l l' <-> Forall2 br_rel l l'.
  Proof.
    split; induction 1; try constructor; auto.
    - split; auto.
    - destruct x, y, H; cbn in *; subst. now constructor.
  Qed.

  Lemma Rdefs_Forall2 l l' : Rdefs l l' <-> Forall2 def_rel l l'.
  Proof.
    split; induction 1; try constructor; auto.
    - repeat split; auto.
    - destruct x, y, H as (? & ? & ?); cbn in *; subst. now constructor.
  Qed.

  Lemma Rs_length l l' : Rs l l' -> #|l| = #|l'|.
  Proof. intros H%Rs_Forall2. exact (Forall2_length H). Qed.
  Lemma Rbrs_length l l' : Rbrs l l' -> #|l| = #|l'|.
  Proof. intros H%Rbrs_Forall2. exact (Forall2_length H). Qed.
  Lemma Rdefs_length l l' : Rdefs l l' -> #|l| = #|l'|.
  Proof. intros H%Rdefs_Forall2. exact (Forall2_length H). Qed.

  Lemma R_refl t : fixshape t -> R t t.
  Proof.
    induction t using term_forall_list_ind; cbn; intros Hs; rtoProp; apply R_head;
      try (constructor; auto; fail).
    all: try (constructor; auto;
              first [apply Rs_Forall2 | apply Rbrs_Forall2 | apply Rdefs_Forall2];
              induction X; cbn in *; rtoProp; constructor; auto; repeat split; auto; fail).
    - constructor.
      + apply Rdefs_Forall2. induction X; cbn in *; rtoProp; constructor; auto.
        repeat split; auto.
      + induction m; constructor; cbn in *; rtoProp; auto.
        * unfold fix_shape, fbody_shape in *. now destruct isLambda, isLazy.
        * apply IHm; auto. now depelim X.
    - destruct p as [? []]; try constructor. depelim X. destruct p as [Hd Hv].
      destruct a; cbn in *. unfold test_array_model in Hs; cbn in Hs. rtoProp. constructor; auto.
      apply Rs_Forall2. induction Hv; cbn in *; rtoProp; constructor; auto.
  Qed.

  Lemma Rs_refl l : forallb fixshape l -> Rs l l.
  Proof. induction l; cbn; intros; rtoProp; constructor; auto using R_refl. Qed.

  Lemma R_mkApps f f' args args' :
    R f f' -> Rs args args' -> R (mkApps f args) (mkApps f' args').
  Proof.
    intros Hf H. induction H in f, f', Hf |- *; cbn; auto.
    apply IHRs. now apply R_head, Rh_app.
  Qed.

  Lemma csubst_subst1 a k x b :
    closed a -> csubst a k (subst1 x 0 b) = subst1 (csubst a k x) 0 (csubst a (S k) b).
  Proof.
    intros cl. rewrite !closed_subst //. unfold subst1. now rewrite distr_subst.
  Qed.

  Lemma csubst_lift0 a n k x :
    closed a -> csubst a (n + k) (lift0 n x) = lift0 n (csubst a k x).
  Proof.
    intros cl. rewrite !closed_subst //.
    rewrite (commut_lift_subst_rec x [a] n k 0); [lia|]. now rewrite Nat.add_comm.
  Qed.

  Lemma closedn_lift0_inv n k t : closedn (k + n) (lift0 n t) -> closedn k t.
  Proof.
    intros H. rewrite -(simpl_subst_k (repeat tBox n) t 0 n); [now rewrite repeat_length|].
    apply closedn_subst; rewrite ?repeat_length; [|now rewrite Nat.add_comm].
    clear. induction n; cbn; auto.

  Qed.

  Lemma deadlam_csubst a k n t : closed a -> deadlam n t -> deadlam n (csubst a k t).
  Proof.
    intros cl. induction n in k, t |- *; cbn.
    - intros (na & d & ->). cbn. exists na, (csubst a k d). f_equal.
      exact (csubst_lift0 a 1 k d cl).
    - intros (na & b & -> & H). cbn. eexists _, _; split; [reflexivity|]. now apply IHn.
  Qed.

  Lemma deadlam_substl s n t : forallb (closedn 0) s -> deadlam n t -> deadlam n (substl s t).
  Proof.
    unfold substl. induction s in t |- *; cbn; auto.
    move/andP => [cl cls] H. apply IHs; auto. now apply deadlam_csubst.
  Qed.

  Lemma param_dead_csubst a k mf idx i :
    closed a -> param_dead mf idx i -> param_dead (map (map_def (csubst a k)) mf) idx i.
  Proof.
    intros cl (d & E & H). exists (map_def (csubst a k) d). split.
    - now rewrite nth_error_map E.
    - cbn. now apply deadlam_csubst.
  Qed.

  Lemma eta_args_impl (dead dead' : nat -> Prop) j xs args :
    (forall i, dead i -> dead' i) -> eta_args dead j xs args -> eta_args dead' j xs args.
  Proof. intros Hd. induction 1; constructor; auto. Qed.

  Lemma eta_args_length dead j xs args : eta_args dead j xs args -> #|args| = #|xs|.
  Proof. induction 1; cbn; congruence. Qed.

  Lemma eta_args_closed
 dead j xs args :
    eta_args dead j xs args -> forallb (closedn #|xs|) args.
  Proof.
    induction 1; cbn; auto.
    - apply/andP; split; [apply Nat.ltb_lt; lia|].
      solve_all. eapply closed_upwards; tea. lia.
    - solve_all. eapply closed_upwards; tea. lia.
  Qed.

  Lemma eta_args_csubst dead j xs args a k :
    eta_args dead j xs args -> map (csubst a (#|xs| + k)) args = args.
  Proof.
    intros H%eta_args_closed. rewrite -{2}(map_id args). apply map_ext_in.
    intros x Hx. apply csubst_closed.
    eapply closed_upwards; [exact (proj1 (forallb_forall _ _) H x Hx)|lia].
  Qed.

  Lemma closedn_eta dead j x xs F cs args k :
    eta_args dead j (x :: xs) args -> closedn k (mkApps F cs) ->
    closedn k (tLambda x (mk_lambdas xs (mkApps F (cs ++ args)))).
  Proof.
    intros H%eta_args_closed. rewrite closedn_mkApps. move/andP => [cF ccs].
    cbn. rewrite closedn_mk_lambdas closedn_mkApps forallb_app. cbn in H.
    apply/andP; split; [eapply closed_upwards; tea; lia|].
    apply/andP; split; solve_all; eapply closed_upwards; tea; lia.
  Qed.

  Lemma csubst_eta_closed dead j x xs F cs args a k :
    eta_args dead j (x :: xs) args -> closed (mkApps F cs) ->
    csubst a k (tLambda x (mk_lambdas xs (mkApps F (cs ++ args)))) =
    tLambda x (mk_lambdas xs (mkApps F (cs ++ args))).
  Proof.
    intros H cl. apply csubst_closed. eapply closedn_eta; tea.
    eapply closed_upwards; tea. lia.
  Qed.

  Lemma csubst_fix_eta dead x xs mf idx args a k :
    closed a -> eta_args dead 0 (x :: xs) args ->
    csubst a k (tLambda x (mk_lambdas xs (mkApps (lift0 (S #|xs|) (tFix mf idx)) args))) =
    tLambda x (mk_lambdas xs
      (mkApps (lift0 (S #|xs|) (tFix (map (map_def (csubst a (#|mf| + k))) mf) idx)) args)).
  Proof.
    intros cl H. cbn [csubst]. rewrite csubst_mk_lambdas csubst_mkApps.
    have E := eta_args_csubst _ _ _ _ a k H. cbn [length] in E.
    replace (#|xs| + S k) with (S #|xs| + k) by lia.
    rewrite E csubst_lift0 //.
  Qed.

  Lemma R_closed_mut :
    (forall t t', R t t' -> forall k, closedn k t -> closedn k t') /\
    (forall t t', Rh t t' -> forall k, closedn k t -> closedn k t') /\
    (forall l l', Rs l l' -> forall k, forallb (closedn k) l -> forallb (closedn k) l') /\
    (forall l l', Rbrs l l' -> forall k,
      forallb (fun br => closedn (#|br.1| + k) br.2) l ->
      forallb (fun br => closedn (#|br.1| + k) br.2) l') /\
    (forall l l', Rdefs l l' -> forall k,
      forallb (test_def (closedn k)) l -> forallb (test_def (closedn k)) l').
  Proof.
    apply R_mutind; intros; cbn in *; auto.
    all: try (rtoProp; intuition eauto; fail).
    - eapply closed_upwards; tea. lia.
    - eapply closed_upwards; tea. lia.
    - eapply closed_upwards; tea. lia.
    - eapply closed_upwards; tea. lia.
    - rewrite -(Rdefs_length _ _ H). auto.
    - rewrite -(Rdefs_length _ _ H). auto.
    - unfold test_array_model in *; cbn in *. rtoProp; intuition eauto.
    - (* beta *)
      move/andP: H3 => [cb ca]. apply closedn_subst; cbn; rewrite ?H2 //. apply H0. exact cb.
    - (* app let *)
      rtoProp. intuition eauto. rewrite -Nat.add_1_r. apply closedn_lift. eauto.
    - (* app case *)
      rtoProp. intuition eauto. rewrite forallb_map. cbn.
      specialize (H2 k ltac:(assumption)). specialize (H4 k ltac:(assumption)).
      solve_all. rtoProp. split; auto. rewrite Nat.add_comm. now apply closedn_lift.
    - (* let_inline *)
      move/andP: H3 => [cv cb]. apply closedn_subst; cbn; rewrite ?H0 //. apply H2. exact cb.
    - (* case_fun *)
      move/andP: H4 => [cd cb]. rewrite closedn_mk_lambdas. cbn. apply/andP; split.
      + rewrite Nat.add_comm. apply closedn_lift. auto.
      + specialize (H3 (#|ys| + k)). rewrite forallb_map in H3. cbn in H3.
        rewrite forallb_map. cbn.
        forward H3.
        { solve_all. replace (#|x.1| + (#|ys| + k)) with (#|ys| + (#|x.1| + k)) by lia.
          now apply closedn_strip_lambdas. }
        solve_all. apply closedn_exchange; [lia|auto].
    - (* fix_eta *)
      rewrite closedn_mk_lambdas closedn_mkApps in H5. move/andP: H5 => [cF _].
      replace (#|xs| + S k) with (k + S #|xs|) in cF by lia.
      apply closedn_lift0_inv in cF. subst F. cbn in cF.

      rewrite -(Rdefs_length _ _ H0). auto.
    - (* dead argument *)
      apply/andP; split; eapply closed_upwards; tea; lia.
    - (* generalised iota *)
      eapply crw_closed; tea. cbn. rtoProp; intuition eauto.
  Qed.

  Lemma R_closed t t' k : R t t' -> closedn k t -> closedn k t'.
  Proof. intros H. exact (proj1 R_closed_mut _ _ H k). Qed.

  Lemma Rs_closed l l' k : Rs l l' -> forallb (closedn k) l -> forallb (closedn k) l'.
  Proof. intros H. exact (proj1 (proj2 (proj2 R_closed_mut)) _ _ H k). Qed.

  Lemma R_csubst_mut a a' : R a a' -> closed a -> closed a' ->
    (forall t t', R t t' -> forall k, R (csubst a k t) (csubst a' k t')) /\
    (forall t t', Rh t t' -> forall k, R (csubst a k t) (csubst a' k t')) /\
    (forall l l', Rs l l' -> forall k, Rs (map (csubst a k) l) (map (csubst a' k) l')) /\
    (forall l l', Rbrs l l' -> forall k,
      Rbrs (map (fun br => (br.1, csubst a (#|br.1| + k) br.2)) l)
           (map (fun br => (br.1, csubst a' (#|br.1| + k) br.2)) l')) /\
    (forall l l', Rdefs l l' -> forall k,
      Rdefs (map (map_def (csubst a k)) l) (map (map_def (csubst a' k)) l')).
  Proof.
    intros Ha cl cla. apply R_mutind; intros; cbn; auto.
    all: try (constructor; eauto; fail).
    all: try (apply R_head; constructor; eauto; fail).
    - (* cofix expansion *)
      rewrite (csubst_closed a' k (mkApps _ _)); [eapply closed_upwards; tea; lia|].
      specialize (H0 k). rewrite (csubst_closed a' k v0) in H0; [eapply closed_upwards; tea; lia|].
      rewrite csubst_cval in H0. rewrite csubst_cval.
      eapply R_cofix; eauto. now rewrite length_map.
    - (* evaluation *)
      rewrite (csubst_closed a' k t'); [eapply closed_upwards; tea; lia|].
      specialize (H0 k). rewrite (csubst_closed a' k v0) in H0; [eapply closed_upwards; tea; lia|].
      eapply R_eval; eauto.
    - (* head expansion *)
      rewrite (csubst_closed a' k (mk_lambdas ys t')); [eapply closed_upwards; tea; lia|].
      specialize (H0 k).
      rewrite (csubst_closed a' k (mk_lambdas ys u)) in H0; [eapply closed_upwards; tea; lia|].
      eapply R_exp; eauto.
    - (* partially applied fixpoint *)
      change (R (csubst a k (tLambda x (mk_lambdas xs (mkApps (tFix mf idx) (cs ++ args)))))
                (csubst a' k w)).
      rewrite (csubst_closed a' k w); [eapply closed_upwards; tea; lia|].
      erewrite csubst_eta_closed; tea. eapply R_fix_part; tea.
    - destruct (Nat.compare k n); auto; apply R_head; constructor.
    - apply R_head. rewrite -(Rdefs_length _ _ H). constructor; auto.
      now apply fix_shapes_csubst.
    - apply R_head. rewrite -(Rdefs_length _ _ H). constructor. auto.
    - erewrite all_rebuild_csubst; tea. apply R_head. constructor; auto.
    - rewrite csubst_subst1 //. apply R_head, Rh_beta; auto.
    - rewrite (csubst_lift0 a' 1 k) //. apply R_head, Rh_app_let; auto.
    - assert (E : forall L x,
        map (fun br : list name × term => (br.1, csubst a' (#|br.1| + k) br.2))
          (map (fun br : list name × term => (br.1, tApp br.2 (lift0 #|br.1| x))) L) =
        map (fun br : list name × term => (br.1, tApp br.2 (lift0 #|br.1| (csubst a' k x))))
          (map (fun br : list name × term => (br.1, csubst a' (#|br.1| + k) br.2)) L)).
      { intros L x. rewrite !map_map. apply map_ext. intros [n b0]. cbn. now rewrite csubst_lift0. }
      rewrite E.
      apply R_head, Rh_app_case; auto.
    - (* let_inline *)
      rewrite csubst_subst1 //. apply R_head, Rh_let_inline; auto.
    - (* case_fun *)
      rewrite csubst_mk_lambdas. cbn.
      rewrite (csubst_lift0 a' #|ys| k) //.
      match goal with |- R _ (mk_lambdas ys (tCase ci _ ?B)) =>
        replace B with
          (map (fun br : list name × term => (br.1, exchange #|ys| #|br.1| 0 br.2))
             (map (fun br : list name × term => (br.1, csubst a' (#|br.1| + (#|ys| + k)) br.2)) brs1))
      end.
      2:{ rewrite !map_map. apply map_ext. intros [n b0]. cbn. rewrite csubst_exchange //; lia. }
      apply R_head, Rh_case_fun; auto.
      + rewrite forallb_map. cbn. solve_all. now apply has_lambdas_csubst.
      + specialize (H3 (#|ys| + k)).
        match type of H3 with Rbrs ?X _ =>
          match goal with |- Rbrs ?Y _ => replace Y with X end end; [exact H3|].
        rewrite !map_map. apply map_ext_in. intros x Hin. cbn. f_equal.
        rewrite strip_lambdas_csubst; [exact (proj1 (forallb_forall _ _) H1 x Hin)|].
        f_equal. lia.
    - (* fix_eta *)
      subst F.
      change (R (csubst a k (tLambda x (mk_lambdas xs (mkApps (lift0 (S #|xs|) (tFix mf idx)) args))))
                (tFix (map (map_def (csubst a' (#|mf'| + k))) mf') idx)).
      erewrite csubst_fix_eta; tea. apply R_head. eapply Rh_fix_eta; [reflexivity| | | |].
      + rewrite -(Rdefs_length _ _ H0). apply H1.
      + unfold fix_arity_ok in *. rewrite nth_error_map.
        destruct nth_error; cbn [option_map]; auto.
        exact (has_lambdas_csubst _ _ (S #|xs|) _ H2).

      + eapply eta_args_impl; [|tea]. intros i. now apply param_dead_csubst.
      + rewrite -(Rdefs_length _ _ H0). now apply fix_shapes_csubst.
    - (* dead argument *)
      rewrite !csubst_closed; try (eapply closed_upwards; tea; lia).
      apply R_head, Rh_app_dead; auto.
    - (* generalised iota *)
      apply R_head. eapply Rh_case_tgt; [apply H0|apply H2|].
      exact (crw_csubst a' k _ _ cla H3).
  Qed.

  Lemma R_csubst a a' t t' k :
    R a a' -> closed a -> closed a' -> R t t' -> R (csubst a k t) (csubst a' k t').
  Proof. intros Ha cl cla H. exact (proj1 (R_csubst_mut a a' Ha cl cla) _ _ H k). Qed.

  Lemma R_substl s s' t t' :
    Rs s s' -> forallb (closedn 0) s -> forallb (closedn 0) s' -> R t t' ->
    R (substl s t) (substl s' t').
  Proof.
    unfold substl. intros H. induction H in t, t' |- *; cbn; auto.
    move/andP => [cl0 cls0] /andP [cl cls] Ht. apply IHRs; auto. now apply R_csubst.
  Qed.

  Lemma Rs_rev l l' : Rs l l' -> Rs (List.rev l) (List.rev l').
  Proof.
    rewrite !Rs_Forall2. induction 1; cbn; [constructor|]. apply Forall2_app; auto.
  Qed.

  Lemma Rs_skipn n l l' : Rs l l' -> Rs (skipn n l) (skipn n l').
  Proof. rewrite !Rs_Forall2. apply Forall2_skipn. Qed.

  Lemma Rs_nth_error l l' n x :
    Rs l l' -> nth_error l n = Some x -> exists x', nth_error l' n = Some x' /\ R x x'.
  Proof.
    intros H. induction H in n |- *; destruct n; cbn; try discriminate; eauto.
    intros [= <-]. eauto.
  Qed.

  Lemma Rbrs_nth_error l l' n br :
    Rbrs l l' -> nth_error l n = Some br ->
    exists br', nth_error l' n = Some br' /\ br.1 = br'.1 /\ R br.2 br'.2.
  Proof.
    intros H. induction H in n |- *; destruct n; cbn; try discriminate; eauto.
    intros [= <-]. eexists; split; [reflexivity|]. cbn. auto.
  Qed.

  Lemma Rdefs_nth_error l l' n d :
    Rdefs l l' -> nth_error l n = Some d ->
    exists d', nth_error l' n = Some d' /\ rarg d = rarg d' /\ R (dbody d) (dbody d').
  Proof.
    intros H. induction H in n |- *; destruct n; cbn; try discriminate; eauto.
    intros [= <-]. eexists; split; [reflexivity|]. cbn. auto.
  Qed.

  Lemma R_fix_subst mf mf' : Rdefs mf mf' -> fix_shapes mf mf' -> Rs (fix_subst mf) (fix_subst mf').
  Proof.
    intros H Hs. unfold fix_subst. rewrite (Rdefs_length _ _ H).
    induction #|mf'|; constructor; auto. now apply R_head, Rh_fix.
  Qed.

  Lemma R_cofix_subst mf mf' : Rdefs mf mf' -> Rs (cofix_subst mf) (cofix_subst mf').
  Proof.
    intros H. unfold cofix_subst. rewrite (Rdefs_length _ _ H).
    induction #|mf'|; constructor; auto. now apply R_head, Rh_cofix.
  Qed.

  Lemma closed_fix_subst' mf idx : closed (tFix mf idx) -> forallb (closedn 0) (fix_subst mf).
  Proof.
    intros H. unfold fix_subst. induction #|mf|; cbn; auto; try (apply/andP; split; auto).
  Qed.

  Lemma closed_cofix_subst' mf idx : closed (tCoFix mf idx) -> forallb (closedn 0) (cofix_subst mf).
  Proof.
    intros H. unfold cofix_subst. induction #|mf|; cbn; auto; try (apply/andP; split; auto).
  Qed.

  Lemma R_cunfold_fix mf mf' idx narg fn :
    Rdefs mf mf' -> fix_shapes mf mf' -> closed (tFix mf idx) -> closed (tFix mf' idx) ->
    cunfold_fix mf idx = Some (narg, fn) ->
    exists fn', cunfold_fix mf' idx = Some (narg, fn') /\ R fn fn' /\ (isLazy fn -> isLazy fn').
  Proof.
    intros H Hs cl0 cl. unfold cunfold_fix. destruct nth_error eqn:E; [|discriminate].
    intros [= <- <-].
    destruct (Rdefs_nth_error _ _ _ _ H E) as (d' & E' & Hr & Hb). rewrite E'.
    have Hsh := fix_shapes_nth _ _ _ _ _ Hs E E'.
    eexists; split; [now rewrite Hr|]. split; cycle 1.
    { unfold fix_shape in Hsh. move/orP: Hsh => [Hl|/andP [_ Hl]].
      - intros Hz. have Hl' := isLambda_substl (fix_subst mf) _ Hl.
        destruct (substl _ _); discriminate.
      - intros _. now apply isLazy_substl. }
    apply R_substl; auto.
    - now apply R_fix_subst.
    - eapply closed_fix_subst'; tea.
    - eapply closed_fix_subst'; tea.
  Qed.

  Lemma R_cunfold_cofix mf mf' idx narg fn :
    Rdefs mf mf' -> closed (tCoFix mf idx) -> closed (tCoFix mf' idx) ->
    cunfold_cofix mf idx = Some (narg, fn) ->
    exists fn', cunfold_cofix mf' idx = Some (narg, fn') /\ R fn fn'.
  Proof.
    intros H cl0 cl. unfold cunfold_cofix. destruct nth_error eqn:E; [|discriminate].
    intros [= <- <-].
    destruct (Rdefs_nth_error _ _ _ _ H E) as (d' & -> & Hr & Hb).
    eexists; split; [now rewrite Hr|]. apply R_substl; auto.
    - now apply R_cofix_subst.
    - eapply closed_cofix_subst'; tea.
    - eapply closed_cofix_subst'; tea.
  Qed.

  Lemma R_iota_red pars args args' br br' :
    Rs args args' -> forallb (closedn 0) args -> forallb (closedn 0) args' -> R br.2 br'.2 ->
    R (iota_red pars args br) (iota_red pars args' br').
  Proof.
    intros Ha cl0 cl Hb. unfold iota_red. apply R_substl; auto.
    - now apply Rs_rev, Rs_skipn.
    - rewrite forallb_rev. now apply forallb_skipn.
    - rewrite forallb_rev. now apply forallb_skipn.
  Qed.


End Rel.

Arguments cval : simpl never.

Ltac head_contra E :=
  exfalso; apply (f_equal head) in E; rewrite ?head_cval ?head_mkApps in E; cbn in E;
  discriminate E.

Lemma map_seq_nth {A} (g : nat -> A) l s :
  (forall p a, nth_error l p = Some a -> g (s + p) = a) -> map g (seq s #|l|) = l.
Proof.
  induction l in s |- *; cbn; intros H; f_equal.
  - rewrite -(H 0 a eq_refl). now rewrite Nat.add_0_r.
  - apply IHl. intros p x Hp. rewrite Nat.add_succ_comm. now apply (H (S p)).
Qed.

Lemma rebuild_iota ind c br args :
  rebuilds ind c br -> #|args| = #|br.1| -> forallb (closedn 0) args ->
  exists args0 args1,
    iota_red 0 args br = mkApps (tConstruct ind c args0) args1 /\ args0 ++ args1 = args.
Proof.
  intros (l0 & l1 & E & El)%rebuilds_spec Hn cl.
  unfold iota_red. rewrite skipn_0 E substl_subst; [now rewrite forallb_rev|].
  rewrite subst_mkApps. cbn.
  eexists _, _. split; [reflexivity|].
  rewrite -map_app El map_map -Hn. apply map_seq_nth.
  intros p a Hp. cbn. rewrite Nat.sub_0_r.
  replace (#|args| - 1 - p) with (#|args| - S p) by lia.
  rewrite -nth_error_rev; [apply nth_error_Some_length in Hp; lia|].
  rewrite Hp. apply lift0_id.
Qed.

Section Flags.
  Context {wfl : WcbvFlags}.
  Hypothesis Hguard : with_guarded_fix = false.
  Hypothesis Hprop : with_prop_case = false.
  Variable Σ : global_declarations.

  Lemma value_cofix_app mfix idx args narg :
    cofix_arity mfix idx = Some narg -> #|args| <= narg ->
    All (value Σ) args -> value Σ (mkApps (tCoFix mfix idx) args).
  Proof.
    intros Ha Hl H. destruct args.
    - cbn. now do 2 constructor.
    - eapply value_app_nonnil; auto; [econstructor; tea|discriminate].
  Qed.

  Lemma value_app_head f a : value Σ (tApp f a) -> value Σ f.
  Proof.
    intros H. remember (tApp f a) as t eqn:E.
    destruct H as [? X|? ? ? ? ? ? ? ? ? ?|f0 args vh nn al].
    - exfalso. destruct X as [? i|?]; subst; [cbn in i|]; discriminate.
    - discriminate.
    - destruct (exists_last nn) as (l & x & ->). rewrite mkApps_app in E. cbn in E.
      injection E as <- <-. apply All_app in al as [al _].
      rewrite length_app in vh. cbn in vh.
      destruct l as [|y l].
      + cbn. destruct vh.
        * constructor. constructor. unfold atom. now rewrite e e0.
        * now do 2 constructor.
        * rewrite Hguard in y. destruct y.
      + eapply value_app_nonnil; auto; [|discriminate].
        destruct vh.
        * eapply value_head_cstr; tea. lia.
        * econstructor; tea. lia.
        * rewrite Hguard in y0. destruct y0.
  Qed.

  Lemma eval_case_scrut ip d v0 brs r :
    eval Σ d v0 -> eval Σ (tCase ip v0 brs) r -> eval Σ (tCase ip d brs) r.
  Proof.
    intros ev H. depelim H.
    all: try solve [econstructor; tea; eapply eval_trans; tea].
    cbn in i. discriminate.
  Qed.

  Lemma eval_proj_scrut p d v0 r :
    eval Σ d v0 -> eval Σ (tProj p v0) r -> eval Σ (tProj p d) r.
  Proof.
    intros ev H. depelim H.
    all: try solve [econstructor; tea; eapply eval_trans; tea].
    cbn in i. discriminate.
  Qed.

  Inductive unfolds (ind : inductive) : term -> term -> Prop :=
  | unfolds_refl v : unfolds ind v v
  | unfolds_step mfix idx args narg fn v0 v :
      cunfold_cofix mfix idx = Some (narg, fn) ->
      is_coind Σ (inductive_mind ind) ->
      ∥ value Σ (mkApps (tCoFix mfix idx) args) ∥ ->
      ∥ eval Σ (mkApps fn args) v0 ∥ -> unfolds ind v0 v ->
      unfolds ind (mkApps (tCoFix mfix idx) args) v.

  Lemma unfolds_case w v ip brs r :
    unfolds ip.1 w v -> eval Σ (tCase ip v brs) r -> ∥ eval Σ (tCase ip w brs) r ∥.
  Proof.
    induction 1; intros ev; [now sq|].
    destruct (IHunfolds ev) as [ev']. destruct H1 as [vv], H2 as [e1]. sq.
    eapply eval_cofix_case; tea. now apply value_final.
  Qed.

  Lemma unfolds_proj w v p r :
    unfolds (proj_ind p) w v -> eval Σ (tProj p v) r -> ∥ eval Σ (tProj p w) r ∥.
  Proof.
    induction 1; intros ev; [now sq|].
    destruct (IHunfolds ev) as [ev']. destruct H1 as [vv], H2 as [e1]. sq.
    eapply eval_cofix_proj; tea. now apply value_final.
  Qed.

  Hypothesis HclΣ : closed_env Σ.

  Lemma eval_lambda_inv na b v : eval Σ (tLambda na b) v -> v = tLambda na b.
  Proof. intros ev. exact (eval_deterministic ev (eval_atom Σ (tLambda na b) eq_refl)). Qed.

  Lemma mkApps_cofix_head mf idx args :
    match mkApps (tCoFix mf idx) args with
    | tLambda _ _ | tLetIn _ _ _ | tCase _ _ _ => False
    | _ => True
    end.
  Proof. destruct args using rev_case; rewrite ?mkApps_app; cbn; auto. Qed.

  Ltac flag_contra :=
    solve [ exfalso; unfold is_true in *; congruence
          | match goal with H : atom _ _ |- _ => cbn in H; discriminate end
          | match goal with H : is_true (atom _ _) |- _ => cbn in H; discriminate end ].

  Lemma eval_app_inv f a r :
    eval Σ (tApp f a) r -> ∑ fv, eval Σ f fv × eval Σ (tApp fv a) r.
  Proof.
    intros ev. depelim ev; try flag_contra.
    all: eexists; split; [eassumption|].
    all: let fin := try eassumption; try (eapply value_final, eval_to_value; eassumption) in
      first [ solve [eapply eval_box; fin] | solve [eapply eval_beta; fin]
            | solve [eapply eval_fix'; fin] | solve [eapply eval_construct; fin]
            | solve [eapply eval_fix; fin] | solve [eapply eval_fix_value; fin]
            | solve [eapply eval_cofix_value; fin] ].
  Qed.

  Lemma eval_app_value x fv a r :
    eval Σ x fv -> eval Σ (tApp fv a) r -> eval Σ (tApp x a) r.
  Proof.
    intros ex ev. have vf := eval_to_value _ _ ex.
    depelim ev; try flag_contra.
    all: match goal with vf : value _ ?F, H : eval Σ ?F ?y |- _ =>
           eapply eval_value in H; [|exact vf]; subst end.
    all: first [ solve [eapply eval_box; eassumption] | solve [eapply eval_beta; eassumption]
               | solve [eapply eval_fix'; eassumption] | solve [eapply eval_construct; eassumption]
               | solve [eapply eval_fix; eassumption] | solve [eapply eval_fix_value; eassumption]
               | solve [eapply eval_cofix_value; eassumption] ].
  Qed.

  Lemma eval_mkApps_Construct_nonblock ind c args0 args1 res :
    with_constructor_as_block = false ->
    eval Σ (mkApps (tConstruct ind c args0) args1) res -> args0 = [].
  Proof.
    intros Hb. revert res. induction args1 using rev_ind; intros res ev.
    - cbn in ev. depelim ev; try flag_contra.
      destruct args0; [reflexivity|]. cbn in i. discriminate.
    - rewrite mkApps_app in ev. cbn in ev. apply eval_app_inv in ev as (fv & ef & _). eauto.
  Qed.

  Lemma case_id_iota ind c br args res :
    rebuilds ind c br -> #|args| = #|br.1| -> forallb (closedn 0) args ->
    value Σ (cval ind c args) ->
    eval Σ (iota_red 0 args br) res -> res = cval ind c args.
  Proof.
    intros Hr Hn cl V.
    destruct (rebuild_iota _ _ _ _ Hr Hn cl) as (args0 & args1 & -> & E). intros ev.
    destruct with_constructor_as_block eqn:Hb.
    - destruct (eval_mkApps_Construct_block_inv _ _ _ _ _ _ Hb ev) as (args' & -> & _ & _).
      cbn in ev. rewrite app_nil_r in E. subst.
      rewrite (cval_block _ _ _ Hb) in V. rewrite (cval_block _ _ _ Hb).
      symmetry. eapply eval_value; tea.
    - have E0 := eval_mkApps_Construct_nonblock _ _ _ _ _ Hb ev. subst args0. cbn in E. subst args1.
      rewrite (cval_app _ _ _ Hb) in V. rewrite (cval_app _ _ _ Hb). symmetry. eapply eval_value; tea.
  Qed.

  Lemma case_id_result t v :
    eval Σ t v -> forall ind d brs, t = tCase (ind, 0) d brs -> closed d ->
    all_rebuild ind brs -> exists c args, v = cval ind c args /\ cfull Σ ind c #|args|.
  Proof.
    induction 1; intros ind0 d0 brs0 E cl Hb; try discriminate.
    all: try (exfalso; unfold is_true in *; congruence).
    1-2: injection E; intros; subst;
      match goal with H : eval Σ ?d _ |- _ =>
        have clv := eval_closed Σ HclΣ _ _ cl H; have vv := eval_to_value _ _ H end;
      match goal with H : #|skipn 0 _| = _ |- _ => rewrite skipn_0 in H end;
      match goal with H : with_constructor_as_block = _ |- _ =>
        first [erewrite <- cval_block in clv by exact H; erewrite <- cval_block in vv by exact H
              |erewrite <- cval_app in clv by exact H; erewrite <- cval_app in vv by exact H] end;
      rewrite closedn_cval in clv;
      do 2 eexists; split; [eapply case_id_iota; tea; eapply all_rebuild_nth; tea|];
      eapply cfull_isprop; tea; reflexivity.
    - injection E; intros; subst.
      eapply IHeval3; [reflexivity| |tea].
      match goal with H : eval Σ d0 _ |- _ => have clv := eval_closed Σ HclΣ _ _ cl H end. rewrite closedn_mkApps in clv.
      move/andP: clv => [clf cla]. eapply (eval_closed Σ HclΣ (mkApps fn args)); [|tea].
      rewrite closedn_mkApps. apply/andP; split; auto.
      eapply closed_cunfold_cofix; tea.
    - subst. cbn in i. discriminate.
  Qed.

  Lemma substl_tApp s x y : substl s (tApp x y) = tApp (substl s x) (substl s y).
  Proof. induction s in x, y |- *; cbn; auto. Qed.

  Lemma substl_closed s x : closed x -> substl s x = x.
  Proof. intros cl. induction s; cbn; auto. now rewrite csubst_closed. Qed.

  Lemma eval_app_let z v b a r :
    closed a ->
    eval Σ (tApp (tLetIn z v b) a) r -> eval Σ (tLetIn z v (tApp b (lift0 1 a))) r.
  Proof.
    intros cl ev. apply eval_app_inv in ev as (fv & ef & ev).
    depelim ef; try flag_contra.
    eapply eval_zeta; [eassumption|]. cbn.
    rewrite (lift_closed 1 0 a) // (csubst_closed _ 0 a) //.
    eapply eval_app_value; eassumption.
  Qed.

  Definition push_arg (a : term) (brs : list (list name × term)) :=
    map (fun br => (br.1, tApp br.2 (lift0 #|br.1| a))) brs.

  Lemma eval_case_app a r t fv :
    closed a -> eval Σ t fv -> forall ci d brs, t = tCase ci d brs ->
    eval Σ (tApp fv a) r -> eval Σ (tCase ci d (push_arg a brs)) r.
  Proof.
    intros cl ev. induction ev; intros ci0 d0 brs0 E ea; try discriminate; try flag_contra;
      try (subst; flag_contra).
    1-2: injection E as <- <- <-;
      first [ eapply eval_iota_block with (br := (br.1, tApp br.2 (lift0 #|br.1| a)));
              [eassumption|..]
            | eapply eval_iota with (br := (br.1, tApp br.2 (lift0 #|br.1| a)));
              [eassumption|..] ]; tea;
      [ unfold push_arg; rewrite nth_error_map;
        match goal with H : nth_error _ _ = Some _ |- _ => now rewrite H end
      | unfold iota_red; cbn; rewrite substl_tApp;
        rewrite (lift_closed _ 0 a) // (substl_closed _ a) //;
        eapply eval_app_value; eassumption ].
    - injection E as <- <- <-.
      eapply eval_cofix_case; tea. eapply IHev3; auto.
  Qed.

  Lemma eval_app_case ci d brs a r :
    closed a ->
    eval Σ (tApp (tCase ci d brs) a) r -> eval Σ (tCase ci d (push_arg a brs)) r.
  Proof.
    intros cl ev. apply eval_app_inv in ev as (fv & ef & ev).
    exact (eval_case_app a r _ fv cl ef ci d brs eq_refl ev).
  Qed.

  Lemma eval_case_inv ci d brs r :
    eval Σ (tCase ci d brs) r -> ∑ dv, eval Σ d dv × eval Σ (tCase ci dv brs) r.
  Proof.
    intros ev. depelim ev; try flag_contra.
    all: eexists; split; [eassumption|].
    all: let fin := try eassumption; try (eapply value_final, eval_to_value; eassumption) in
      first [ solve [eapply eval_iota_block; fin] | solve [eapply eval_iota; fin]
            | solve [eapply eval_cofix_case; fin] ].
  Qed.

  Lemma lift_brs_closed n brs :
    forallb (fun br => closedn (#|br.1| + 0) br.2) brs -> lift_brs n brs = brs.
  Proof.
    induction brs as [|[nas b] brs IH]; cbn; [auto|].
    move/andP => [cb cbrs]. fold (lift_brs n brs). rewrite IH //. rewrite Nat.add_0_r in cb. now rewrite lift_closed.
  Qed.

  Lemma csubst_brs_closed a brs :
    forallb (fun br => closedn (#|br.1| + 0) br.2) brs ->
    map (fun br : list name × term => (br.1, csubst a (#|br.1| + 0) br.2)) brs = brs.
  Proof.
    induction brs as [|[nas b] brs IH]; cbn; [auto|].
    move/andP => [cb cbrs]. rewrite IH //. now rewrite csubst_closed.
  Qed.

  Lemma substl_tCase s ci x brs :
    forallb (fun br => closedn (#|br.1| + 0) br.2) brs ->
    substl s (tCase ci x brs) = tCase ci (substl s x) brs.
  Proof.
    intros cl. induction s in x |- *; cbn; [auto|]. rewrite csubst_brs_closed //.
  Qed.

  Lemma eval_case_case ci brs r t dv :
    forallb (fun br => closedn (#|br.1| + 0) br.2) brs ->
    eval Σ t dv -> forall ci1 d brs1, t = tCase ci1 d brs1 ->
    eval Σ (tCase ci dv brs) r ->
    eval Σ (tCase ci1 d (map (fun br => (br.1, tCase ci br.2 (lift_brs #|br.1| brs))) brs1)) r.
  Proof.
    intros cl ev. induction ev; intros cix dx brsx E ea; try discriminate; try flag_contra;
      try (subst; flag_contra).
    1-2: injection E as <- <- <-;
      first [ eapply eval_iota_block with (br := (br.1, tCase ci br.2 (lift_brs #|br.1| brs)));
              [eassumption|..]
            | eapply eval_iota with (br := (br.1, tCase ci br.2 (lift_brs #|br.1| brs)));
              [eassumption|..] ]; tea;
      [ rewrite nth_error_map;
        match goal with H : nth_error _ _ = Some _ |- _ => now rewrite H end
      | unfold iota_red; cbn; rewrite lift_brs_closed // substl_tCase //;
        eapply eval_case_scrut; eassumption ].
    - injection E as <- <- <-.
      eapply eval_cofix_case; tea. eapply IHev3; auto.
  Qed.

  Lemma csubst_substl_comm v l b :
    closed v -> forallb (closedn 0) l ->
    csubst v 0 (substl l b) = substl l (csubst v #|l| b).
  Proof.
    intros cv. induction l as [|a l IH] in b |- *; cbn; [auto|].
    move/andP => [ca cl]. rewrite IH //. f_equal.
    rewrite !closed_subst //.
    rewrite (distr_subst_rec b [a] [v] #|l| 0). cbn.
    rewrite -(closed_subst v #|l| a) // (csubst_closed v #|l| a) //.
    eapply closed_upwards; tea. lia.
  Qed.

  Lemma csubst_bind_lets_closed v args : forall k n nas b,
    forallb (closedn 0) args ->
    csubst v k (bind_lets n nas args b) = bind_lets n nas args (csubst v (#|args| + k) b).
  Proof.
    induction args as [|a args IH]; intros k n nas b; cbn; [auto|].
    move/andP => [ca cas].
    rewrite (lift_closed n 0 a) // (csubst_closed v k a); [eapply closed_upwards; tea; lia|].
    rewrite (IH (S k)) // Nat.add_succ_r //.
  Qed.

  Lemma eval_bind_lets args vs :
    All2 (eval Σ) args vs -> forall n nas b r,
    forallb (closedn 0) args ->
    eval Σ (substl (List.rev vs) b) r -> eval Σ (bind_lets n nas args b) r.
  Proof.
    induction 1 as [|a v args vs ea eargs IH]; intros n nas b r; cbn; [auto|].
    move/andP => [ca cas] ev.
    have cv : closed v by (eapply eval_closed; eassumption).
    have cvs : forallb (closedn 0) vs.
    { clear -eargs cas HclΣ. induction eargs; cbn in *; auto.
      move/andP: cas => [cx cl]. apply/andP; split; auto. eapply eval_closed; eassumption. }
    rewrite (lift_closed n 0 a) //.
    eapply eval_zeta; [exact ea|].
    rewrite csubst_bind_lets_closed // Nat.add_0_r. apply IH => //.
    unfold substl in ev. rewrite fold_left_app in ev. cbn in ev.
    fold (substl (List.rev vs) b) in ev.
    rewrite csubst_substl_comm ?forallb_rev // in ev.
    rewrite List.length_rev -(All2_length eargs) in ev. exact ev.
  Qed.

  Lemma eval_construct_inv ind c args v :
    eval Σ (tConstruct ind c args) v ->
    ∑ args', (v = tConstruct ind c args') × All2 (eval Σ) args args'.
  Proof.
    intros ev. depelim ev; try flag_contra.
    - eexists; split; [reflexivity|]. now apply All2_Set_All2.
    - destruct args; [|cbn in i; discriminate].
      eexists; split; [reflexivity|]. constructor.
  Qed.

  Lemma eval_cstr_scrut ind c args0 args v :
    eval Σ (mkApps (tConstruct ind c args0) args) v ->
    ∑ vs, All2 (eval Σ) (args0 ++ args) vs ×
      ((v = tConstruct ind c vs) + (v = mkApps (tConstruct ind c []) vs)).
  Proof.
    intros ev. destruct with_constructor_as_block eqn:Hb.
    - destruct (eval_mkApps_Construct_block_inv _ _ _ _ _ _ Hb ev) as (vs & -> & -> & e).
      exists vs. rewrite app_nil_r. split; [exact e|now left].
    - have E0 := eval_mkApps_Construct_nonblock _ _ _ _ _ Hb ev. subst args0.
      destruct (eval_mkApps_Construct_inv _ _ _ _ _ Hb ev) as [vs [_ -> e]].
      exists vs. split; [exact e|now right].
  Qed.

  Lemma cstr_val_inj ind c vs ind' c' a l :
    ((mkApps (tConstruct ind' c' a) l = tConstruct ind c vs) +
     (mkApps (tConstruct ind' c' a) l = mkApps (tConstruct ind c []) vs)) ->
    ind' = ind /\ c' = c /\ a ++ l = vs.
  Proof.
    intros [E|E].
    - destruct l using rev_case.
      + cbn in E. injection E; intros; subst. now rewrite app_nil_r.
      + rewrite mkApps_app in E. cbn in E. discriminate.
    - apply mkApps_eq_inj in E as [E1 ->]; [|easy|easy].
      injection E1; intros; subst. now cbn.
  Qed.

  Lemma iota_eval ci ind c a0 l args brs br r :
    args = a0 ++ l -> nth_error brs c = Some br -> #|args| = ci.2 + #|br.1| ->
    forallb (closedn 0) args ->
    eval Σ (tCase ci (mkApps (tConstruct ind c a0) l) brs) r ->
    eval Σ (bind_lets 0 (List.rev br.1) (skipn ci.2 args) br.2) r.
  Proof.
    intros -> Hbr Hn cl ev. destruct ci as [ind1 np]. cbn in Hn |- *.
    remember (mkApps (tConstruct ind c a0) l) as d eqn:Ed.
    depelim ev; try flag_contra.
    all: match goal with Ed : ?x = mkApps (tConstruct _ _ _) _, H : eval Σ ?x _ |- _ =>
           rewrite Ed in H; apply eval_cstr_scrut in H as (vs & evs & Ev) end.
    3: destruct Ev as [E|E]; head_contra E.
    2: match type of Ev with ((?w = _) + _)%type => change w with (mkApps w []) in Ev end.
    all: apply cstr_val_inj in Ev as (-> & -> & <-); rewrite ?app_nil_r in evs.
    all: match goal with H1 : nth_error ?bs ?c1 = Some ?b, H2 : nth_error ?bs ?c1 = Some ?b' |- _ =>
           tryif constr_eq b b' then fail else (rewrite H1 in H2; injection H2; intros; subst) end.
    all: eapply eval_bind_lets;
      [eapply All2_skipn; exact evs | now apply forallb_skipn | eassumption].
  Qed.

  Lemma crw_eval t u r : closed t -> crw t u -> eval Σ t r -> ∥ eval Σ u r ∥.
  Proof.
    intros cl H. destruct H; cbn in cl; intros ev; constructor.
    - move/andP: cl => [cargs cbrs].
      match goal with Hb : nth_error _ _ = Some _, Hl : length _ = _ |- _ =>
        exact (iota_eval ci ind c args [] args brs br r (eq_sym (app_nil_r args)) Hb Hl cargs ev) end.
    - move/andP: cl => [cd cbrs]. rewrite closedn_mkApps in cd. move/andP: cd => [_ cargs].
      match goal with Hb : nth_error _ _ = Some _, Hl : length _ = _ |- _ =>
        exact (iota_eval ci ind c [] args args brs br r eq_refl Hb Hl cargs ev) end.
    - move/andP: cl => [/andP [cv cb] cbrs].
      apply eval_case_inv in ev as (dv & ed & ev).
      depelim ed; try flag_contra.
      eapply eval_zeta; [eassumption|]. cbn.
      rewrite lift_brs_closed // csubst_brs_closed //.
      eapply eval_case_scrut; eassumption.
    - move/andP: cl => [/andP [cd cbrs1] cbrs].
      apply eval_case_inv in ev as (dv & ed & ev).
      exact (eval_case_case ci brs r _ dv cbrs ed ci1 d brs1 eq_refl ev).
  Qed.

  Lemma eval_app_lambda_inv f a r na b :
    eval Σ (tApp f a) r -> eval Σ f (tLambda na b) ->
    ∑ av, eval Σ a av × eval Σ (csubst av 0 b) r.
  Proof.
    intros ev ef. depelim ev; try flag_contra.
    all: match goal with H : eval Σ _ _ |- _ =>
           tryif constr_eq H ef then fail else have E := eval_deterministic H ef end.
    all: try discriminate E.
    all: try (head_contra E).
    - injection E as -> ->. eexists; split; eassumption.
    all: subst; cbn in *; discriminate.
  Qed.

  Lemma eval_app_fix_inv f a r mf idx :
    eval Σ (tApp f a) r -> eval Σ f (tFix mf idx) ->
    ∑ av narg fn, eval Σ a av × (cunfold_fix mf idx = Some (narg, fn)) × eval Σ (tApp fn av) r.
  Proof.
    intros ev ef. depelim ev; try flag_contra.
    all: match goal with H : eval Σ _ _ |- _ =>
           tryif constr_eq H ef then fail else have E := eval_deterministic H ef end.
    all: try discriminate E.
    all: try (head_contra E).
    - injection E as -> ->. eexists _, _, _; repeat split; eassumption.
    all: subst; rewrite ?Hguard in i; cbn in i; discriminate.
  Qed.

  Lemma eval_app_arg f a av r :
    eval Σ a av -> eval Σ (tApp f av) r -> eval Σ (tApp f a) r.
  Proof.
    intros ea ev. have vav := eval_to_value _ _ ea.
    depelim ev; try flag_contra.
    all: try match type of vav with value _ ?v0 =>
           match goal with H : eval Σ v0 ?x |- _ =>
             have E := eval_value _ _ vav H; subst x end end.
    all: first [ solve [eapply eval_box; tea] | solve [eapply eval_beta; tea]
               | solve [eapply eval_fix'; tea] | solve [eapply eval_construct; tea]
               | solve [eapply eval_fix; tea] | solve [eapply eval_fix_value; tea]
               | solve [eapply eval_cofix_value; tea] ].
  Qed.

  Lemma deadlam_lambda n t : deadlam n t -> exists na b, t = tLambda na b.
  Proof. destruct n; cbn; [intros (na & d & ->)|intros (na & b & -> & _)]; eauto. Qed.

  Lemma eval_dead_spine cs : forall h fv,
    closed (mkApps h cs) -> eval Σ (mkApps h cs) fv ->
    (forall hv, eval Σ h hv -> deadlam #|cs| hv) -> deadlam 0 fv.
  Proof.
    induction cs as [|c cs IH]; cbn [mkApps length]; intros h fv cl ev Hh.
    - now apply Hh.
    - eapply IH; tea. intros hv' ev'.
      rewrite closedn_mkApps in cl. move/andP: cl => [cl _].
      change (is_true (closedn 0 h && closedn 0 c)) in cl. move/andP: cl => [ch cc].
      destruct (eval_app_inv _ _ _ ev') as (hv & eh & ev2).
      destruct (Hh _ eh) as (na & b & -> & D).
      destruct (eval_app_lambda_inv _ _ _ _ _ ev' eh) as (av & ea & eb).
      have cav := eval_closed Σ HclΣ _ _ cc ea.
      have D' := deadlam_csubst av 0 _ _ cav D.
      destruct (deadlam_lambda _ _ D') as (na' & b' & E). rewrite E in eb.
      apply eval_lambda_inv in eb. subst hv'. rewrite -E. exact D'.
  Qed.

  Lemma dead_head_eval f fv :
    closed f -> dead_head f -> eval Σ f fv ->
    deadlam 0 fv \/ (exists mf idx, f = tFix mf idx /\ fv = tFix mf idx /\ param_dead mf idx 0).
  Proof.
    intros cl [D|(mf & idx & cs & -> & P)] ev.
    - left. destruct D as (na & d & ->). apply eval_lambda_inv in ev. subst. now eexists _, _.
    - destruct cs as [|c cs].
      + right. cbn in *. have E := eval_deterministic ev (eval_atom Σ (tFix mf idx) eq_refl).
        subst. eauto.
      + left. cbn [mkApps] in *. eapply (eval_dead_spine cs (tApp (tFix mf idx) c)); tea.
        intros hv ev'.
        rewrite closedn_mkApps in cl. move/andP: cl => [cl _].
        change (is_true (closedn 0 (tFix mf idx) && closedn 0 c)) in cl.
        move/andP: cl => [cf cc].
        destruct (eval_app_fix_inv _ _ _ _ _ ev' (eval_atom Σ (tFix mf idx) eq_refl))
          as (av & narg & fn & ea & Hc & ef).
        destruct P as (d & Hd & D). change (deadlam (S #|cs|) (dbody d)) in D.
        unfold cunfold_fix in Hc. rewrite Hd in Hc. injection Hc as <- <-.
        have D1 := deadlam_substl (fix_subst mf) _ _ (closed_fix_subst' mf idx cf) D.
        destruct D1 as (na & b & E & D1). rewrite E in ef.
        destruct (eval_app_lambda_inv _ _ _ _ _ ef (eval_atom Σ (tLambda na b) eq_refl))
          as (av' & ea' & eb).
        have cav := eval_closed Σ HclΣ _ _ cc ea.
        have cav' := eval_closed Σ HclΣ _ _ cav ea'.
        have D' := deadlam_csubst av' 0 _ _ cav' D1.
        destruct (deadlam_lambda _ _ D') as (na' & b' & E'). rewrite E' in eb.
        apply eval_lambda_inv in eb. subst hv. rewrite -E'. exact D'.
  Qed.

End Flags.
