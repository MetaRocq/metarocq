(** The static argument transformation of a recursive function, for instance
    specialization: when every recursive call of a fixpoint passes the same
    dictionaries as its first arguments, its specialization to these dictionaries
    takes them out of the fixpoint, so that the recursive calls are specialized
    too. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils ReflectEq.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EReflect EInduction ELiftSubst
  EWcbvEval.

Import ListNotations.
From Stdlib Require Import ssreflect ssrbool.

Fixpoint list_eqb {A} (f : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | a :: l1, b :: l2 => f a b && list_eqb f l1 l2
  | _, _ => false
  end.

Lemma list_eqb_eq (l1 l2 : list term) : list_eqb (fun a b => eqb a b) l1 l2 -> l1 = l2.
Proof.
  induction l1 in l2 |- *; destruct l2; cbn; try easy.
  move/andP => [h1 h2]. f_equal; auto. now destruct (eqb_spec a t).
Qed.

(** The body under [n] lambdas, if there are that many. *)
Fixpoint lam_body (n : nat) (t : term) : option term :=
  match n, t with
  | 0, _ => Some t
  | S n, tLambda _ b => lam_body n b
  | _, _ => None
  end.

(** [static_args dicts n spine t]: every occurrence of the variable [n] in
    [mkApps t spine] is applied to [dicts] and to at least one more argument. *)
Fixpoint static_args (dicts : list term) (n : nat) (spine : list term) (t : term)
  {struct t} : bool :=
  match t with
  | tRel i => if Nat.eqb i n then
                Nat.ltb #|dicts| #|spine| &&
                list_eqb (fun a b => eqb a b) (firstn #|dicts| spine) dicts
              else true
  | tApp hd arg => static_args dicts n [] arg && static_args dicts n (arg :: spine) hd
  | tEvar _ args => forallb (static_args dicts n []) args
  | tLambda _ b => static_args dicts (S n) [] b
  | tLetIn _ v b => static_args dicts n [] v && static_args dicts (S n) [] b
  | tCase _ disc brs =>
      static_args dicts n [] disc &&
      forallb (fun br => static_args dicts (#|fst br| + n) [] (snd br)) brs
  | tProj _ c => static_args dicts n [] c
  | tFix mfix _ | tCoFix mfix _ =>
      forallb (fun d => static_args dicts (#|mfix| + n) [] (dbody d)) mfix
  | tConstruct _ _ args => forallb (static_args dicts n []) args
  | tPrim p => test_prim (static_args dicts n []) p
  | tLazy t | tForce t => static_args dicts n [] t
  | tBox | tVar _ | tConst _ => true
  end.

(** [mkApps t spine] where the applications of the variable [n] lose their first
    [k] arguments; [spine] is already transformed. *)
Fixpoint strip_rec (k n : nat) (spine : list term) (t : term) {struct t} : term :=
  match t with
  | tRel i => if Nat.eqb i n then mkApps (tRel i) (skipn k spine) else mkApps (tRel i) spine
  | tApp hd arg => strip_rec k n (strip_rec k n [] arg :: spine) hd
  | tEvar e args => mkApps (tEvar e (map (strip_rec k n []) args)) spine
  | tLambda na b => mkApps (tLambda na (strip_rec k (S n) [] b)) spine
  | tLetIn na v b => mkApps (tLetIn na (strip_rec k n [] v) (strip_rec k (S n) [] b)) spine
  | tCase ci disc brs =>
      mkApps (tCase ci (strip_rec k n [] disc)
                (map (fun br => (fst br, strip_rec k (#|fst br| + n) [] (snd br))) brs)) spine
  | tProj p c => mkApps (tProj p (strip_rec k n [] c)) spine
  | tFix mfix idx =>
      mkApps (tFix (map (map_def (strip_rec k (#|mfix| + n) [])) mfix) idx) spine
  | tCoFix mfix idx =>
      mkApps (tCoFix (map (map_def (strip_rec k (#|mfix| + n) [])) mfix) idx) spine
  | tConstruct ind c args => mkApps (tConstruct ind c (map (strip_rec k n []) args)) spine
  | tPrim p => mkApps (tPrim (map_prim (strip_rec k n []) p)) spine
  | tLazy t => mkApps (tLazy (strip_rec k n [] t)) spine
  | tForce t => mkApps (tForce (strip_rec k n [] t)) spine
  | tBox | tVar _ | tConst _ => mkApps t spine
  end.

(** Values the dictionaries are checked to be, syntactically. *)
Fixpoint syn_value (t : term) : bool :=
  match t with
  | tBox | tLambda _ _ => true
  | tConstruct _ _ args => forallb syn_value args
  | _ => false
  end.

(** [fix f p1 .. pk x .. := b] specialized to the closed values [dicts], when every
    recursive call in [b] is [f p1 .. pk a ..]: [fix f x .. := b'], where [b'] is
    [b] with [dicts] for [p1 .. pk] and the recursive calls [f a ..]. *)
Definition static_fix (mfix : mfixpoint term) (idx : nat) (dicts : list term)
  : option term :=
  match mfix, idx with
  | [d], 0 =>
      let k := #|dicts| in
      if Nat.ltb 0 k && Nat.leb k d.(rarg) && forallb (closedn 0) dicts &&
         forallb syn_value dicts
      then
        match lam_body k d.(dbody) with
        | Some inner =>
            (* The fixpoint is the variable 0 of [inner']. *)
            let inner' := subst (List.rev dicts) 0 inner in
            if isLambda inner && static_args dicts 0 [] inner' then
              Some (tFix [{| dname := d.(dname); dbody := strip_rec k 0 [] inner';
                             rarg := d.(rarg) - k |}] 0)
            else None
        | None => None
        end
      else None
  | _, _ => None
  end.

(** [fun nas => t] *)
Definition lams (nas : list name) (t : term) : term := fold_right tLambda t nas.

Fixpoint strip_lams (t : term) : list name × term :=
  match t with
  | tLambda na b => let '(nas, b') := strip_lams b in (na :: nas, b')
  | _ => ([], t)
  end.

(** A closed fixpoint eta-expanded, as erasure leaves constants:
    [fun x1 .. xn => (fix f ...) x1 .. xn]. *)
Definition eta_fix (b : term) : option ((list name × mfixpoint term) × nat) :=
  let '(nas, body) := strip_lams b in
  match decompose_app body with
  | (tFix mfix idx, args) =>
      if list_eqb (fun a b => eqb a b) args (rels_down #|nas|) && closedn 0 (tFix mfix idx)
      then Some (nas, mfix, idx) else None
  | _ => None
  end.

(** The specialization of a constant [b] to [dicts], by [static_fix]: the
    fixpoint, eta-expanded again for the arguments after [dicts]. *)
Definition spec_static (b : term) (dicts : list term) : option term :=
  match eta_fix b with
  | Some (nas, mfix, idx) =>
      if Nat.ltb #|dicts| #|nas| then
        match static_fix mfix idx dicts with
        | Some f =>
            let nas' := skipn #|dicts| nas in
            Some (lams nas' (mkApps f (rels_down #|nas'|)))
        | None => None
        end
      else None
  | None => None
  end.

(** * Properties *)

Lemma lam_body_lams k t inner : lam_body k t = Some inner ->
  exists nas, #|nas| = k /\ t = lams nas inner.
Proof.
  induction k in t |- *; cbn.
  - intros [= <-]. now exists [].
  - destruct t => //. intros h. destruct (IHk _ h) as (nas & <- & ->). now exists (na :: nas).
Qed.

Lemma closedn_lams m nas t : closedn m (lams nas t) = closedn (#|nas| + m) t.
Proof. induction nas in m |- *; cbn => //. rewrite IHnas. f_equal. lia. Qed.

Lemma closedn_strip_rec k n m sp t :
  closedn m t -> forallb (closedn m) sp -> closedn m (strip_rec k n sp t).
Proof.
  induction t using term_forall_list_ind in n, m, sp |- *; cbn; intros hc hsp;
    rewrite ?closedn_mkApps; rtoProp; try split; auto.
  - destruct (Nat.eqb_spec n0 n); rewrite closedn_mkApps; cbn; rtoProp; split; auto.
    now apply forallb_skipn.
  - cbn. solve_all.
  - cbn. eauto.
  - cbn. rtoProp; split; eauto.
  - apply IHt1; auto. cbn. now rewrite IHt2.
  - cbn. solve_all.
  - cbn. rtoProp; split; eauto. solve_all.
  - cbn. eauto.
  - cbn. rewrite length_map. solve_all. unfold test_def in *; cbn. eauto.
  - cbn. rewrite length_map. solve_all. unfold test_def in *; cbn. eauto.
  - cbn. destruct p as [? []]; cbn in *; auto.
    inversion X as [| | | ? X0]; subst. destruct X0 as [hd hv].
    unfold test_array_model in *; cbn in *. rtoProp. split; eauto. solve_all.
  - cbn; eauto.
  - cbn; eauto.
Qed.

Lemma static_fix_inv mfix idx ds F' : static_fix mfix idx ds = Some F' ->
  exists d inner, mfix = [d] /\ idx = 0 /\ 0 < #|ds| /\ #|ds| <= rarg d /\
    forallb (closedn 0) ds /\ forallb syn_value ds /\
    lam_body #|ds| (dbody d) = Some inner /\ isLambda inner /\
    static_args ds 0 [] (subst (List.rev ds) 0 inner) /\
    F' = tFix [{| dname := dname d; dbody := strip_rec #|ds| 0 [] (subst (List.rev ds) 0 inner);
                  rarg := rarg d - #|ds| |}] 0.
Proof.
  unfold static_fix. destruct mfix as [|d [|]] => //. destruct idx => //.
  destruct (Nat.ltb_spec 0 #|ds|) => //=. destruct (Nat.leb_spec #|ds| (rarg d)) => //=.
  destruct (forallb (closedn 0) ds) eqn:hcl => //=. destruct (forallb syn_value ds) eqn:hv => //=.
  destruct lam_body as [inner|] eqn:hl => //.
  destruct (isLambda inner) eqn:hlam => //=. destruct static_args eqn:hs => //=.
  intros [= <-]. exists d, inner. repeat split; auto.
Qed.

Lemma closed_static_fix mfix idx ds F' : static_fix mfix idx ds = Some F' ->
  closedn 0 (tFix mfix idx) -> closedn 0 F'.
Proof.
  move/static_fix_inv => [d [inner [-> [-> [hk [hr [hcl [hv [hl [hlam [hs ->]]]]]]]]]]].
  cbn. rewrite !andb_true_r. unfold test_def; cbn.
  apply lam_body_lams in hl as (nas & hnas & hb). rewrite hb closedn_lams. intros hc.
  apply closedn_strip_rec => //.
  apply closedn_subst.
  - rewrite forallb_rev. solve_all. eapply closed_upwards; tea; lia.
  - rewrite List.length_rev -hnas. exact hc.
Qed.

Lemma strip_lams_spec t nas body : strip_lams t = (nas, body) -> t = lams nas body.
Proof.
  induction t in nas, body |- *; cbn; try (intros [= <- <-]; reflexivity).
  destruct strip_lams as [nas' b'] eqn:e. intros [= <- <-]. cbn. f_equal. now apply IHt.
Qed.

Lemma spec_static_inv b ds T : spec_static b ds = Some T ->
  exists nas mfix F', b = lams nas (mkApps (tFix mfix 0) (rels_down #|nas|)) /\
    closedn 0 (tFix mfix 0) /\ static_fix mfix 0 ds = Some F' /\ #|ds| < #|nas| /\
    T = lams (skipn #|ds| nas) (mkApps F' (rels_down (#|nas| - #|ds|))).
Proof.
  unfold spec_static, eta_fix.
  destruct strip_lams as [nas body] eqn:hs. apply strip_lams_spec in hs as ->.
  destruct decompose_app as [f args] eqn:hd. apply decompose_app_inv in hd as ->.
  destruct f => //. destruct (list_eqb _ args _) eqn:ha => //. apply list_eqb_eq in ha as ->.
  destruct closedn eqn:hc => //=. destruct (Nat.ltb_spec #|ds| #|nas|) => //.
  destruct static_fix as [F'|] eqn:hsf => //. intros [= <-].
  have hn0 : idx = 0 by (now move/static_fix_inv: hsf => [? [? [_ [? _]]]]). subst idx.
  exists nas, mfix, F'. repeat split => //. now rewrite length_skipn.
Qed.
