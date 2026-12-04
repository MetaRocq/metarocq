(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect
  PCUICSize PCUICTyping PCUICWellformedGlobals.
From Equations Require Import Equations.

(* The checks are evaluated in Rocq, e.g. by [Eval lazy] on the safe
   checker. *)
Set Equations Transparent.

(** * Checking the positivity of constructors

  Boolean checks for [positive_cstr] and [nestable] (see
  [EnvironmentTyping]), with their soundness.

  The checks compute the views of the constructor arguments syntactically:
  [arg_free] when the argument type does not mention the block nor the
  strictly positive uniform parameters, otherwise a recursive occurrence
  ([arg_ind]), a strictly positive parameter ([arg_sp_uparam]) or a nested
  occurrence ([arg_nested]), read from the shape of the type.

  For a nested occurrence [ind pars inst], the flags [sp'] of [ind] are
  computed from the occurrence: a uniform parameter of [ind] is flagged
  when its instance mentions the block or its strictly positive
  parameters, and [#|sp'|] is the position of the last flagged one. These
  are the least flags the occurrence can use: the more flags, the more
  [nestable] requires.

  The check of an argument type recurses on the instances of the
  parameters of nested inductive types, which are subterms
  ([check_arg] is well founded on the size of the type). The checks of
  constructor types and arities unfold their let-ins, so they are bounded
  by the size of the type (unfolding let-ins in a type does not lengthen
  it, unless a let-bound variable stands for products). The check that
  an inductive type is nestable recurses on the inductive types nested
  in its constructors, which are declared before it in a well-formed
  environment ([wf_nested_acc]): it is structurally recursive on the
  accessibility of the declaration for [nested_in]. *)

(** Decomposing [n] abstractions, and the let-ins among them. *)
Fixpoint decompose_lam_assum_n (n : nat) (Γ : context) (t : term) :
  context × term :=
  match t, n with
  | tLambda na A b, S n => decompose_lam_assum_n n (Γ ,, vass na A) b
  | tLetIn na b ty t, S _ => decompose_lam_assum_n n (Γ ,, vdef na b ty) t
  | _, _ => (Γ, t)
  end.

Lemma decompose_lam_assum_n_inv n Γ t Γ' t' :
  decompose_lam_assum_n n Γ t = (Γ', t') ->
  it_mkLambda_or_LetIn Γ' t' = it_mkLambda_or_LetIn Γ t.
Proof.
  induction t in n, Γ |- *; cbn; try destruct n;
    try solve [intros h; injection h as <- <-; reflexivity].
  - intros h. now rewrite (IHt2 _ _ h).
  - intros h. now rewrite (IHt3 _ _ h).
Qed.

Lemma decompose_lam_assum_n_size n Γ t Γ' t' :
  decompose_lam_assum_n n Γ t = (Γ', t') -> size t' <= size t.
Proof.
  induction t in n, Γ |- *; cbn; try destruct n;
    try solve [intros h; injection h as <- <-; cbn; lia].
  - intros h. specialize (IHt2 _ _ h). lia.
  - intros h. specialize (IHt3 _ _ h). lia.
Qed.

Lemma decompose_prod_assum_inv Γ t Γ' t' :
  decompose_prod_assum Γ t = (Γ', t') ->
  it_mkProd_or_LetIn Γ' t' = it_mkProd_or_LetIn Γ t.
Proof.
  induction t in Γ |- *; cbn;
    try solve [intros h; injection h as <- <-; reflexivity]; intros h.
  - now rewrite (IHt2 _ h).
  - now rewrite (IHt3 _ h).
Qed.

Lemma decompose_prod_assum_size Γ t Γ' t' :
  decompose_prod_assum Γ t = (Γ', t') -> size t' <= size t.
Proof.
  induction t in Γ |- *; cbn;
    try solve [intros h; injection h as <- <-; cbn; lia]; intros h.
  - specialize (IHt2 _ h). lia.
  - specialize (IHt3 _ h). lia.
Qed.

Lemma size_pos t : 0 < size t.
Proof. destruct t; cbn; lia. Qed.

Lemma decompose_app_args_size t hd args a :
  decompose_app t = (hd, args) -> In a args -> size a < size t.
Proof.
  intros da hin. apply decompose_app_inv in da. subst t.
  rewrite size_mkApps.
  have h : size a < list_size size args := In_size id size hin.
  have := size_pos hd. lia.
Qed.

Lemma In_firstn_In {A} n (l : list A) a : In a (firstn n l) -> In a l.
Proof. induction l in n |- *; destruct n; cbn; firstorder. Qed.

(** The instances of the parameters of a nested occurrence are smaller
    than the argument type. *)
Lemma decompose_prod_app_args_size t largs concl hd args n a :
  decompose_prod_assum [] t = (largs, concl) ->
  decompose_app concl = (hd, args) ->
  In a (firstn n args) -> size a < size t.
Proof.
  intros dp da hin. apply In_firstn_In in hin.
  have := decompose_app_args_size _ _ _ _ da hin.
  have := decompose_prod_assum_size _ _ _ _ dp. lia.
Qed.

(** The flags of the uniform parameters of a nested inductive type, from
    the instances [l]: the least ones. *)
Fixpoint trim_flags (l : list bool) : list bool :=
  match l with
  | [] => []
  | b :: l =>
    match trim_flags l with
    | [] => if b then [b] else []
    | l' => b :: l'
    end
  end.

Definition nested_flags sp k (l : list term) :=
  trim_flags (map (fun t => ~~ notin sp [] k t) l).

Section Check.
  Context (lookup : kername -> option global_decl).

  Definition lookup_ind_decl_nested (ind : inductive) :
    option (mutual_inductive_body × one_inductive_body) :=
    match lookup (inductive_mind ind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error (ind_bodies mdecl) (inductive_ind ind) with
      | Some idecl => Some (mdecl, idecl)
      | None => None
      end
    | _ => None
    end.

  (** The instances [l] of the uniform parameters [j], [j+1], ... of a
      nested inductive type [mdecl'] with flags [sp'], the bodies of the
      instances of flagged parameters being checked with [chk]. The
      instances are smaller than [bound], and so are the bodies. *)
  Section Inst.
    Context (bound : nat)
      (chk : list nat -> nat -> forall b : term, size b < bound -> bool)
      (sp : list bool) (rc : list nat) (k : nat)
      (mdecl' : mutual_inductive_body) (sp' : list bool).

    Equations check_inst_one (j : nat) (a : term) (ha : size a < bound) :
      bool :=
    check_inst_one j a ha with nth j sp' false := {
      | false := notin sp [] k a && noccurs rc a ;
      | true with uparam_arity mdecl' j := {
        | None := false ;
        | Some n with inspect (decompose_lam_assum_n n [] a) := {
          | exist (ll, b) eq :=
            (context_assumptions ll =? n) && notin_ctx sp rc k ll &&
            noccurs (map (Nat.add #|ll|) rc) b &&
            chk (map (Nat.add #|ll|) rc) (k + #|ll|) b
              (Nat.le_lt_trans _ _ _
                (decompose_lam_assum_n_size _ _ _ _ _ eq) ha) } } }.

    Equations check_inst (j : nat) (l : list term)
      (hl : forall a, In a l -> size a < bound) : bool :=
    check_inst j [] _ := true ;
    check_inst j (a :: l) hl :=
      check_inst_one j a (hl a (or_introl eq_refl)) &&
      check_inst (S j) l (fun a h => hl a (or_intror h)).
  End Inst.

  (** [nest kn sp'] checks that the inductive type [kn] is nestable with
      flags [sp']. *)
  Context (nest : kername -> list bool -> bool).

  (** The views of argument types. *)
  Equations check_arg (mdecl : mutual_inductive_body) (sp : list bool)
    (rc : list nat) (k : nat) (lax : bool) (t : term) : bool
    by wf (size t) lt :=
  check_arg mdecl sp rc k lax t
    with inspect (decompose_prod_assum [] t) := {
    | exist (largs, concl) eqp with inspect (decompose_app concl) := {
      | exist (hd, args) eqa :=
        notin sp [] k t ||
        (lax &&
        match hd with
        | tRel n =>
          let k' := k + #|largs| in
          if (k' <=? n) && (n <? k' + #|ind_bodies mdecl|) then
            match nth_error (ind_bodies mdecl)
              (#|ind_bodies mdecl| - S (n - k')) with
            | Some idecl =>
              (firstn #|sp| args == uparams_rels #|sp| k') &&
              (#|args| =? ind_realargs idecl) &&
              notin_ctx sp [] k largs &&
              forallb (notin sp [] k') (skipn #|sp| args)
            | None => false
            end
          else
            (n <? k') && nth (k' - S n) sp false &&
            (uparam_arity mdecl (k' - S n) == Some #|args|) &&
            notin_ctx sp rc k largs &&
            forallb (notin sp (map (Nat.add #|largs|) rc) k') args
        | tInd ind u =>
          match lookup_ind_decl_nested ind with
          | Some (mdecl', _) =>
            let k' := k + #|largs| in
            let sp' := nested_flags sp k' args in
            (#|sp'| <=? #|args|) && nested_variance_ok mdecl &&
            nest (inductive_mind ind) sp' && notin_ctx sp rc k largs &&
            forallb (notin sp [] k') (skipn #|sp'| args) &&
            check_inst (size t)
              (fun rc k b hb => check_arg mdecl sp rc k true b)
              sp (map (Nat.add #|largs|) rc) k' mdecl' sp' 0
              (firstn #|sp'| args)
              (fun a hin =>
                decompose_prod_app_args_size _ _ _ _ _ _ _ eqp eqa hin)
          | None => false
          end
        | _ => false
        end) } }.

  (** Constructor types. *)
  Fixpoint check_cstr (fuel : nat) (mdecl : mutual_inductive_body)
    (sp : list bool) (rcmode : bool) (i k : nat) (rc : list nat) (t : term) :
    bool :=
    match fuel with
    | 0 => false
    | S fuel =>
      match t with
      | tProd na ty t =>
        if k <? ind_npars mdecl then
          closedn k ty &&
          check_cstr fuel mdecl sp rcmode i (S k) (map S rc) t
        else
          let lax := ~~ notin sp [] k ty in
          check_arg mdecl sp rc k true ty &&
          (lax || noccurs rc ty) &&
          check_cstr fuel mdecl sp rcmode i (S k)
            (if rcmode && lax then 0 :: map S rc else map S rc) t
      | tLetIn na b ty t =>
        check_cstr fuel mdecl sp rcmode i k rc (t {0 := b})
      | _ =>
        let '(hd, l) := decompose_app t in
        (hd == tRel (#|ind_bodies mdecl| - S i + k)) &&
        (ind_npars mdecl <=? k) && forallb (closedn k) l &&
        forallb (notin sp [] k) (skipn (ind_npars mdecl) l)
      end
    end.

  Fixpoint check_sp_arity (fuel : nat) (npars : nat) (sp : list bool)
    (k : nat) (t : term) : bool :=
    match fuel with
    | 0 => false
    | S fuel =>
      match t with
      | tProd na ty t =>
        (if k <? npars then (k <? #|sp|) || notin sp [] k ty
         else notin sp [] k ty) &&
        check_sp_arity fuel npars sp (S k) t
      | tLetIn na b ty t => check_sp_arity fuel npars sp k (t {0 := b})
      | tUniv _ => npars <=? k
      | _ => false
      end
    end.

End Check.

(** ** Nesting

  The names of the inductive types occurring in the constructor types of
  a declaration, through the binders and applications that the checks
  traverse: the inductive types the checks may find nested in it. *)

Fixpoint ind_names (t : term) : list kername :=
  match t with
  | tInd ind _ => [inductive_mind ind]
  | tProd _ A B | tLambda _ A B | tApp A B => ind_names A ++ ind_names B
  | tLetIn _ b ty t => ind_names b ++ ind_names ty ++ ind_names t
  | _ => []
  end.

Definition nested_names (mdecl : mutual_inductive_body) : list kername :=
  flat_map (fun idecl =>
    flat_map (fun cdecl => ind_names (cstr_type cdecl)) (ind_ctors idecl))
    (ind_bodies mdecl).

(** [nested_in lookup m'' m']: [m''] may be nested in [m']. *)
Definition nested_in (lookup : kername -> option global_decl)
  (m'' m' : mutual_inductive_body) : Prop :=
  exists kn, In kn (nested_names m') /\
    lookup kn = Some (InductiveDecl m'').

Definition nestable_flags_ok (mdecl' : mutual_inductive_body)
  (sp' : list bool) : bool :=
  (#|sp'| <=? ind_npars mdecl') &&
  alli (fun j b => ~~ b || isSome (uparam_arity mdecl' j)) 0 sp' &&
  forallb (fun idecl => check_sp_arity (S (size (ind_type idecl)))
    (ind_npars mdecl') sp' 0 (ind_type idecl)) (ind_bodies mdecl').

Definition check_nestable_ctors lookup nest
  (mdecl' : mutual_inductive_body) (sp' : list bool) : bool :=
  alli (fun i idecl => forallb (fun cdecl =>
      check_cstr lookup nest (S (size (cstr_type cdecl))) mdecl' sp' true
        i 0 [] (cstr_type cdecl))
    (ind_ctors idecl)) 0 (ind_bodies mdecl').

Fixpoint check_nestable lookup (mdecl' : mutual_inductive_body)
  (acc : Acc (nested_in lookup) mdecl') {struct acc} :
  list bool -> bool :=
  fun sp' =>
  nestable_flags_ok mdecl' sp' &&
  check_nestable_ctors lookup (fun kn sp'' =>
    match in_dec Kername.eq_dec kn (nested_names mdecl') with
    | left hin =>
      match lookup kn as o
        return (forall m, o = Some (InductiveDecl m) ->
          nested_in lookup m mdecl') -> bool with
      | Some (InductiveDecl m'') => fun h =>
        check_nestable lookup m'' (Acc_inv acc (h m'' eq_refl)) sp''
      | _ => fun _ => false
      end (fun m e => ex_intro _ kn (conj hin e))
    | right _ => false
    end) mdecl' sp'.

(** The positivity check of the constructor type [t] of the [i]-th
    inductive type of [mdecl] ([on_ctype_positive]), given that the
    declarations of the environment are accessible ([wf_nested_acc]). *)
Definition positive_cstrb lookup
  (hacc : forall kn m, lookup kn = Some (InductiveDecl m) ->
    Acc (nested_in lookup) m) mdecl i t :=
  check_cstr lookup (fun kn sp' =>
    match lookup kn as o
      return (forall m, o = Some (InductiveDecl m) ->
        Acc (nested_in lookup) m) -> bool with
    | Some (InductiveDecl m) => fun h =>
      check_nestable lookup m (h m eq_refl) sp'
    | _ => fun _ => false
    end (hacc kn)) (S (size t)) mdecl [] false i 0 [] t.

(** The accessibility proofs given to [positive_cstrb] are typically
    opaque, e.g. [abstract_env_nested_acc], so evaluating the check in
    Rocq (by [Eval lazy]) gets stuck on them at the first nested inductive
    type. [nested_acc_gen n hacc] wraps [hacc] in [2^n - 1] layers of
    [Acc_intro], which [check_nestable] unfolds instead (as
    [Acc_intro_generator] in [PCUICSafeReduce]). These definitions must
    stay transparent. *)
Section AccGen.
  Context (lookup : kername -> option global_decl).

  Definition nested_decl (m : mutual_inductive_body) : Prop :=
    exists kn, lookup kn = Some (InductiveDecl m).

  Lemma nested_in_decl m'' m' : nested_in lookup m'' m' -> nested_decl m''.
  Proof. intros [kn [_ e]]. now exists kn. Qed.

  Fixpoint nested_acc_gen_aux (n : nat)
    (acc : forall m, nested_decl m -> Acc (nested_in lookup) m) :
    forall m, nested_decl m -> Acc (nested_in lookup) m :=
    match n with
    | 0 => acc
    | S n => fun m _ => Acc_intro m (fun y hy =>
      nested_acc_gen_aux n (nested_acc_gen_aux n acc) y
        (nested_in_decl _ _ hy))
    end.

  Definition nested_acc_gen (n : nat)
    (hacc : forall kn m, lookup kn = Some (InductiveDecl m) ->
      Acc (nested_in lookup) m) :
    forall kn m, lookup kn = Some (InductiveDecl m) ->
      Acc (nested_in lookup) m :=
    fun kn m e => nested_acc_gen_aux n
      (fun m hm => match hm with ex_intro kn e => hacc kn m e end)
      m (ex_intro _ kn e).
End AccGen.

(** ** Soundness *)

Lemma check_inst_one_sound bound
  (chk : list nat -> nat -> forall b : term, size b < bound -> bool)
  Σ mdecl sp rc k mdecl' sp' j a ha :
  (forall rc k t h, chk rc k t h ->
    ∑ a, (t = argument_to_term #|ind_bodies mdecl| #|sp| k a) *
      positive_argument Σ mdecl sp rc k true a) ->
  check_inst_one bound chk sp rc k mdecl' sp' j a ha ->
  ∑ ll a', (a = it_mkLambda_or_LetIn ll
      (argument_to_term #|ind_bodies mdecl| #|sp| (k + #|ll|) a')) *
    (if nth j sp' false
     then uparam_arity mdecl' j = Some (context_assumptions ll)
     else ll = []) *
    notin_ctx sp rc k ll *
    noccurs (map (Nat.add #|ll|) rc)
      (argument_to_term #|ind_bodies mdecl| #|sp| (k + #|ll|) a') *
    positive_argument Σ mdecl sp (map (Nat.add #|ll|) rc)
      (k + #|ll|) (nth j sp' false) a'.
Proof.
  intros hchk.
  funelim (check_inst_one bound chk sp rc k mdecl' sp' j a ha).
  - move/andP => [hn hrc]. exists [], (arg_free a).
    rewrite Heq /= map_id_f // Nat.add_0_r.
    repeat split => //. now constructor.
  - by [].
  - move/andP => [/andP [/andP [/Nat.eqb_eq hn hll] hb] hc].
    destruct (hchk _ _ _ _ hc) as [a' [eqa ha']].
    have dec := decompose_lam_assum_n_inv _ _ _ _ _ eq. cbn in dec.
    exists ll, a'. rewrite -eqa Heq0 Heq hn dec.
    repeat split => //.
Qed.

Section Soundness.
  Context (lookup : kername -> option global_decl) (Σ : global_env)
    (lookup_sound : forall kn d, lookup kn = Some d ->
      In (kn, d) (declarations Σ)).

  Lemma lookup_ind_decl_nested_sound ind mdecl idecl :
    lookup_ind_decl_nested lookup ind = Some (mdecl, idecl) ->
    declared_inductive Σ ind mdecl idecl.
  Proof using lookup_sound.
    rewrite /lookup_ind_decl_nested.
    destruct lookup as [[]|] eqn:hl => //.
    destruct nth_error eqn:hnth => // [= <- <-].
    split => //. now apply lookup_sound.
  Qed.

  Lemma lookup_ind_decl_nested_lookup ind mdecl idecl :
    lookup_ind_decl_nested lookup ind = Some (mdecl, idecl) ->
    lookup (inductive_mind ind) = Some (InductiveDecl mdecl).
  Proof.
    rewrite /lookup_ind_decl_nested.
    destruct lookup as [[]|] eqn:hl => //.
    destruct nth_error eqn:hnth => // [= <- _] //.
  Qed.

  Lemma check_inst_sound bound
    (chk : list nat -> nat -> forall b : term, size b < bound -> bool)
    mdecl sp rc k mdecl' sp' j l hl :
    (forall rc k t h, chk rc k t h ->
      ∑ a, (t = argument_to_term #|ind_bodies mdecl| #|sp| k a) *
        positive_argument Σ mdecl sp rc k true a) ->
    j + #|l| = #|sp'| ->
    check_inst bound chk sp rc k mdecl' sp' j l hl ->
    ∑ l', (map (fun p => it_mkLambda_or_LetIn p.1
        (argument_to_term #|ind_bodies mdecl| #|sp| (k + #|p.1|) p.2)) l'
        = l) *
      positive_inst Σ mdecl sp rc k mdecl' sp' j l'.
  Proof.
    intros hchk. induction l in j, hl |- *; simp check_inst.
    - intros hj _. exists []; split => //. rewrite Nat.add_0_r in hj.
      subst j. constructor.
    - intros hj. move/andP => [ha hl'].
      destruct (IHl (S j) _ ltac:(cbn in hj; lia) hl') as [l' [<- hl'']].
      eapply check_inst_one_sound in ha as
        (ll & a' & [[[[-> hj'] hll] hocc] ha']); tea.
      exists ((ll, a') :: l'); split => //.
      now constructor.
  Qed.

  Lemma nested_flags_length sp k l : #|nested_flags sp k l| <= #|l|.
  Proof.
    rewrite /nested_flags. induction l; cbn => //.
    destruct trim_flags; [destruct (~~ _)|]; cbn in *; lia.
  Qed.

  Context (nest : kername -> list bool -> bool)
    (nest_sound : forall kn m s, lookup kn = Some (InductiveDecl m) ->
      nest kn s -> nestable Σ m s).

  Notation arg_sound mdecl sp rc k lax t :=
    (∑ a, (t = argument_to_term #|ind_bodies mdecl| #|sp| k a) *
      positive_argument Σ mdecl sp rc k lax a *
      (check_lax a = ~~ notin sp [] k t))%type.

  Lemma check_arg_sound mdecl sp rc k lax t :
    check_arg lookup nest mdecl sp rc k lax t ->
    arg_sound mdecl sp rc k lax t.
  Proof using lookup_sound nest_sound.
    funelim (check_arg lookup nest mdecl sp rc k lax t).
    clear H H0 Heqcall.
    destruct (notin sp [] k t) eqn:hnotin.
    { intros _; exists (arg_free t); cbn; repeat split => //.
      now constructor. }
    destruct lax => //=.
    have ht := decompose_prod_assum_inv _ _ _ _ eqp. cbn in ht.
    have hc := decompose_app_inv eqa.
    destruct hd => //.
    - (* tRel *)
      destruct (_ && _) eqn:hb.
      + move/andP: hb => [/Nat.leb_le hle /Nat.ltb_lt hlt].
        destruct nth_error as [idecl|] eqn:hnth => //.
        move/andP => [/andP [/andP [heq /Nat.eqb_eq hlen] hl] hi].
        apply eqb_eq in heq.
        have hsp : #|sp| <= #|args|.
        { apply (f_equal (@length _)) in heq.
          rewrite length_firstn /uparams_rels length_map length_seq in heq.
          lia. }
        set (i := #|ind_bodies mdecl| - S (n - (k + #|largs|))) in *.
        exists (arg_ind largs i (skipn #|sp| args)).
        split; [split|] => //.
        * rewrite -ht hc. cbn. f_equal. rewrite -heq firstn_skipn.
          f_equal. f_equal. subst i. lia.
        * econstructor; tea. rewrite length_skipn. lia.
      + move/andP => [/andP [/andP [/andP [/Nat.ltb_lt hlt hsp] ha] hl]
          hargs].
        apply eqb_eq in ha.
        exists (arg_sp_uparam largs (k + #|largs| - S n) args).
        split; [split|] => //.
        * rewrite -ht hc. cbn. do 3 f_equal. lia.
        * now constructor.
    - (* tInd *)
      destruct lookup_ind_decl_nested as [[mdecl' idecl']|] eqn:hl => //.
      move/andP => [/andP [/andP [/andP [/andP [/Nat.leb_le hle hv] hn]
        hlargs] hinst] hci].
      eapply check_inst_sound in hci as [l' [eql' hl']].
      2:{ intros rc' k' t' h hc'.
          destruct (X ind ui (mdecl', idecl') mdecl' idecl' _ _ _ h hc')
            as [a [[] _]].
          now exists a. }
      2:{ rewrite length_firstn. lia. }
      exists (arg_nested largs ind ui l'
        (skipn #|nested_flags sp (k + #|largs|) args| args)).
      split; [split|] => //.
      * rewrite -ht hc. cbn. rewrite eql' firstn_skipn. reflexivity.
      * econstructor; tea.
        + now eapply lookup_ind_decl_nested_sound.
        + eapply nest_sound; tea.
          now eapply lookup_ind_decl_nested_lookup.
  Qed.

  Lemma check_cstr_sound fuel mdecl sp rcmode i k rc t :
    check_cstr lookup nest fuel mdecl sp rcmode i k rc t ->
    positive_cstr Σ mdecl sp rcmode i k rc t.
  Proof using lookup_sound nest_sound.
    induction fuel in k, rc, t |- *; cbn -[check_arg Nat.ltb] => //.
    destruct t; cbn -[check_arg Nat.ltb decompose_app];
      try solve [
        destruct decompose_app as [hd args] eqn:da;
        apply decompose_app_inv in da; rewrite da;
        move/andP => [/andP [/andP [heq /Nat.leb_le hle] hcl] hn];
        apply eqb_eq in heq; subst hd; now constructor].
    - destruct (Nat.ltb k (ind_npars mdecl)) eqn:hlt.
      + move/Nat.ltb_lt: hlt => hlt. move/andP => [hcl ht].
        constructor; auto.
      + move/Nat.ltb_ge: hlt => hlt. move/andP => [/andP [ha hrc] ht].
        eapply check_arg_sound in ha as [a [[eqa ha] hlax]].
        eapply pos_arg; tea.
        * now rewrite hlax.
        * rewrite hlax. now apply IHfuel.
    - intros h. constructor. now apply IHfuel.
  Qed.

  Lemma check_sp_arity_sound fuel npars sp k t :
    check_sp_arity fuel npars sp k t -> sp_arity npars sp k t.
  Proof.
    induction fuel in k, t |- *; cbn -[Nat.ltb] => //.
    destruct t => //.
    - move/Nat.leb_le. now constructor.
    - move/andP => [hty ht].
      destruct (Nat.ltb k npars) eqn:hlt.
      + move/Nat.ltb_lt: hlt => hlt.
        constructor; auto. intros hle.
        move/orP: hty => [/Nat.ltb_lt|] //. lia.
      + move/Nat.ltb_ge: hlt => hlt. now apply spa_index.
    - intros h. constructor. now apply IHfuel.
  Qed.

End Soundness.

Lemma lookup_convoy {lookup : kername -> option global_decl}
  {P : mutual_inductive_body -> Prop} (f : forall m, P m -> bool) kn m h :
  lookup kn = Some (InductiveDecl m) ->
  match lookup kn as o
    return (forall m, o = Some (InductiveDecl m) -> P m) -> bool with
  | Some (InductiveDecl m') => fun h => f m' (h m' eq_refl)
  | _ => fun _ => false
  end h ->
  { p : P m & f m p }.
Proof.
  intros hl. revert h. rewrite hl. intros h hf. now eexists.
Qed.

Lemma check_nestable_sound lookup Σ
  (lookup_sound : forall kn d, lookup kn = Some d ->
    In (kn, d) (declarations Σ)) mdecl'
  (acc : Acc (nested_in lookup) mdecl') sp' :
  check_nestable lookup mdecl' acc sp' -> nestable Σ mdecl' sp'.
Proof.
  have h := acc. induction h as [m _ IH] in acc, sp' |- *.
  destruct acc as [f]. cbn [check_nestable].
  rewrite /nestable_flags_ok /check_nestable_ctors.
  move/andP => [/andP [/andP [/Nat.leb_le hle hj] har] hc].
  constructor => //.
  - eapply forallb_All in har. eapply All_impl; tea.
    intros idecl h. now eapply check_sp_arity_sound.
  - apply alli_Alli in hc. eapply Alli_impl; tea.
    intros i idecl h. eapply forallb_All in h. eapply All_impl; tea.
    intros cdecl. cbn beta. apply (check_cstr_sound lookup Σ lookup_sound).
    intros kn m0 s hl.
    destruct in_dec as [hin|] => // hs.
    eapply (lookup_convoy (P := fun m' => nested_in lookup m' m)
      (fun m' p => check_nestable lookup m' (Acc_inv (Acc_intro m f) p) s))
      in hs as [p hs]; tea.
    exact (IH _ p _ _ hs).
Qed.

Lemma positive_cstrb_sound lookup Σ
  (lookup_sound : forall kn d, lookup kn = Some d ->
    In (kn, d) (declarations Σ)) hacc mdecl i t :
  positive_cstrb lookup hacc mdecl i t ->
  positive_cstr Σ mdecl [] false i 0 [] t.
Proof.
  apply (check_cstr_sound lookup Σ lookup_sound).
  intros kn m s hl hs.
  eapply (lookup_convoy (P := Acc (nested_in lookup))
    (fun m' p => check_nestable lookup m' p s)) in hs as [p hs]; tea.
  now eapply check_nestable_sound.
Qed.

(** ** Well-foundedness of nesting

  The inductive types nested in a declaration of a well-formed
  environment are declared before it: their constructor types are well
  typed in the environment before the declaration, hence well formed. *)

Lemma ind_names_wellformed Σ t kn :
  wellformed Σ t -> In kn (ind_names t) ->
  exists m, lookup_env Σ kn = Some (InductiveDecl m).
Proof.
  induction t; cbn => //; rewrite ?in_app_iff;
    try solve [move/andP => [h1 h2]; intuition auto
      | move/andP => [/andP [h1 h2] h3]; intuition auto].
  intros h [<-|[]]. move: h.
  rewrite /lookup_inductive /lookup_inductive_gen /lookup_minductive
    /lookup_minductive_gen.
  destruct lookup_env as [[]|] => //. now eexists.
Qed.

Lemma on_global_decl_nested_names {cf : checker_flags} {Pcmp}
  {Σ : global_env_ext} kn m kn' :
  on_global_decl Pcmp (fun Σ _ j => lift_wfb_term (wellformed Σ) j) Σ kn
    (InductiveDecl m) ->
  In kn' (nested_names m) ->
  exists m', lookup_env Σ kn' = Some (InductiveDecl m').
Proof.
  cbn. intros ond hin.
  rewrite /nested_names in hin.
  apply in_flat_map in hin as [idecl [hidecl hin]].
  apply in_flat_map in hin as [cdecl [hcdecl hin]].
  destruct (In_nth_error _ _ hidecl) as [i hi].
  have hb := onInductives ond.
  eapply Alli_nth_error in hb; tea.
  have hc := onConstructors hb.
  eapply All2_All_left in hc; [|intros ? ? h; exact (on_ctype h)].
  eapply All_In in hc as [hc]; tea.
  eapply ind_names_wellformed; tea.
  move: hc. rewrite /lift_wfb_term /=. now move/andP => [_ ->].
Qed.

Lemma on_global_decls_nested_acc {cf : checker_flags} {Pcmp} univs retro
  decls :
  on_global_decls Pcmp (fun Σ _ j => lift_wfb_term (wellformed Σ) j)
    univs retro decls ->
  forall kn m, lookup_global decls kn = Some (InductiveDecl m) ->
  forall L, (forall kn', In kn' (map fst decls) ->
    L kn' = lookup_global decls kn') ->
  Acc (nested_in L) m.
Proof.
  induction 1 as [|decls kn0 d0 ond IH o].
  { intros kn m [=]. }
  destruct o as [fresh udecl onu ondecl].
  intros kn m. simpl lookup_global. simpl map.
  have hL' : forall L, (forall kn', kn0 = kn' \/ In kn' (map fst decls) ->
      L kn' = if kn' == kn0 then Some d0 else lookup_global decls kn') ->
    forall kn', In kn' (map fst decls) -> L kn' = lookup_global decls kn'.
  { intros L hL kn' hin. rewrite hL; [now right|].
    case: eqb_spec => // heq. subst kn'.
    apply fresh_global_iff_not_In in fresh. contradiction. }
  destruct (eqb_spec kn kn0) as [->|hne].
  - intros [= ->] L hL. constructor. intros m'' [kn' [hin hl']].
    eapply on_global_decl_nested_names in ondecl as [m3 hl3]; tea.
    rewrite /lookup_env /= in hl3.
    have hin' : In kn' (map fst decls).
    { destruct (in_dec Kername.eq_dec kn' (map fst decls)) as [|nin] => //.
      apply lookup_global_None in nin. congruence. }
    rewrite hL in hl'; [now right|].
    move: hl'. destruct (eqb_spec kn' kn0) as [heq|_].
    { subst kn'. apply fresh_global_iff_not_In in fresh. contradiction. }
    rewrite hl3 => [= <-].
    eapply IH; tea. now apply hL'.
  - intros hl L hL. eapply IH; tea. now apply hL'.
Qed.

Lemma wf_nested_acc {cf : checker_flags} (Σ : global_env) : wf Σ ->
  forall kn m, lookup_env Σ kn = Some (InductiveDecl m) ->
  Acc (nested_in (lookup_env Σ)) m.
Proof.
  intros wfΣ kn m hl.
  have [_ ond] := env_prop_sigma typing_wellformed Σ wfΣ.
  eapply on_global_decls_nested_acc; tea; by [].
Qed.

Lemma nested_in_acc_ext L L' : (forall kn, L kn = L' kn) ->
  forall m, Acc (nested_in L) m -> Acc (nested_in L') m.
Proof.
  intros e m h. induction h as [m _ IH].
  constructor. intros y [kn [hin hl]]. apply IH.
  exists kn. now rewrite e.
Qed.
