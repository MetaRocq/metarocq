(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect.

(** * Positivity of nested inductive types

  Boolean checks for the positivity of constructor argument types with
  nested occurrences ([pos_arg_nested] in [EnvironmentTyping]), and for the
  polarity of the parameters of the nested inductive types ([usp]), with
  their soundness.

  The checks are sound but incomplete: they do not reduce let-ins, and the
  polarity check does not handle nested occurrences inside the constructors
  of the nested type itself. The positivity check is bounded by the depth
  of the term through products and applications ([nest_depth]), which is
  enough as it only recurses on product bodies and on application
  arguments. *)

Fixpoint nest_depth (t : term) : nat :=
  match t with
  | tProd _ _ t' => S (nest_depth t')
  | tApp f a => S (Nat.max (nest_depth f) (nest_depth a))
  | _ => 0
  end.

Section NestedPositivity.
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

  (** ** Polarity *)

  Definition uniform_argsb k (Γ : context) (l : list term) :=
    forallb (fun j => nth_error l j == Some (tRel (#|Γ| - S j)))
      (seq 0 (S k)) &&
    forallb (avoids_param k Γ) (skipn (S k) l).

  (** Argument types, other than products *)
  Definition pol_appb idecl k Γ t :=
    let '(hd, args) := decompose_app t in
    match hd with
    | tRel r =>
      if r =? #|Γ| then
        (#|args| =? ind_realargs idecl) && uniform_argsb k Γ args
      else
        (k <? #|Γ|) && (r =? #|Γ| - S k) &&
        forallb (avoids_param k Γ) args
    | _ => false
    end.

  Fixpoint pol_argb idecl k Γ t {struct t} : bool :=
    avoids_param k Γ t ||
    match t with
    | tProd na ty t' =>
      avoids_param k Γ ty && pol_argb idecl k (vass na ty :: Γ) t'
    | _ => pol_appb idecl k Γ t
    end.

  Definition pol_conclb k Γ t :=
    let '(hd, args) := decompose_app t in
    (hd == tRel #|Γ|) && uniform_argsb k Γ args.

  Fixpoint pol_cstrb mdecl idecl k Γ t {struct t} : bool :=
    match t with
    | tProd na ty t' =>
      if #|Γ| <? ind_npars mdecl then
        pol_cstrb mdecl idecl k (vass na ty :: Γ) t'
      else
        pol_argb idecl k Γ ty &&
        pol_cstrb mdecl idecl k (vass na ty :: Γ) t'
    | _ => (ind_npars mdecl <=? #|Γ|) && pol_conclb k Γ t
    end.

  Definition uspb mdecl k :=
    match ind_bodies mdecl with
    | [idecl] =>
      (k <? ind_npars mdecl) &&
      forallb (fun c => pol_cstrb mdecl idecl k [] (cstr_type c))
        (ind_ctors idecl)
    | _ => false
    end.

  (** ** Positivity of arguments with nested occurrences *)

  Definition pos_relb mdecl (Γ : context) r args :=
    (#|Γ| <=? r) && (r <? #|Γ| + #|ind_bodies mdecl|) &&
    forallb (closedn #|Γ|) args &&
    match nth_error (List.rev (ind_bodies mdecl)) (r - #|Γ|) with
    | Some i => ind_realargs i =? #|args|
    | None => false
    end.

  Fixpoint pos_nestedb (fuel : nat) mdecl Γ t {struct fuel} : bool :=
    match fuel with
    | 0 => false
    | S fuel =>
      closedn #|Γ| t ||
      match t with
      | tProd na ty t' =>
        closedn #|Γ| ty && pos_nestedb fuel mdecl (vass na ty :: Γ) t'
      | _ =>
        let '(hd, args) := decompose_app t in
        match hd with
        | tRel r => pos_relb mdecl Γ r args
        | tInd ind u =>
          match lookup_ind_decl_nested ind with
          | Some (mdecl', idecl') =>
            let np := ind_npars mdecl' in
            (np <=? #|args|) && nested_variance_ok mdecl &&
            forallb (closedn #|Γ|) (skipn np args) &&
            (fix pars n l :=
              match l with
              | [] => true
              | a :: l =>
                (closedn #|Γ| a ||
                  (uspb mdecl' n && pos_nestedb fuel mdecl Γ a)) &&
                pars (S n) l
              end) 0 (firstn np args)
          | None => false
          end
        | _ => false
        end
      end
    end.

  Definition pos_nested_check mdecl Γ t :=
    pos_nestedb (S (nest_depth t)) mdecl Γ t.

  (** ** Soundness *)

  Lemma orT {b1 b2 : bool} : b1 || b2 -> (b1 : Type) + (b2 : Type).
  Proof. destruct b1; cbn; [left|right]; auto. Qed.

  Context (Σ : global_env)
    (lookup_sound : forall kn d, lookup kn = Some d ->
      In (kn, d) (declarations Σ)).

  Lemma lookup_ind_decl_nested_sound ind mdecl idecl :
    lookup_ind_decl_nested ind = Some (mdecl, idecl) ->
    declared_inductive Σ ind mdecl idecl.
  Proof using lookup_sound.
    rewrite /lookup_ind_decl_nested.
    destruct lookup as [[]|] eqn:hl => //.
    destruct nth_error eqn:hnth => // [= <- <-].
    split => //. now apply lookup_sound.
  Qed.

  Lemma uniform_argsb_spec k Γ l :
    uniform_argsb k Γ l -> uniform_args k Γ l.
  Proof.
    move/andP => [] /forallb_forall hpre hpost; split => //.
    intros j hj. specialize (hpre j).
    forward hpre. { apply in_seq. lia. }
    now move: hpre; case: eqb_spec.
  Qed.

  Lemma pol_appb_spec mdecl idecl k Γ t :
    ind_bodies mdecl = [idecl] ->
    pol_appb idecl k Γ t -> pol_arg Σ mdecl k Γ t.
  Proof.
    intros hb. rewrite /pol_appb.
    destruct decompose_app as [hd args] eqn:da.
    apply decompose_app_inv in da as ->.
    destruct hd => //.
    case: (Nat.eqb_spec n #|Γ|) => [->|hn].
    - move/andP => [] /Nat.eqb_eq hl hu.
      eapply pola_block; tea. now apply uniform_argsb_spec.
    - move/andP => [] /andP [] /Nat.ltb_lt hk /Nat.eqb_eq -> hargs.
      now eapply pola_param.
  Qed.

  Lemma pol_argb_spec mdecl idecl k Γ t :
    ind_bodies mdecl = [idecl] ->
    pol_argb idecl k Γ t -> pol_arg Σ mdecl k Γ t.
  Proof.
    intros hb. induction t in Γ |- *; cbn -[pol_appb avoids_param];
      move/orT => [h|h]; try solve [now eapply pola_avoid];
      try solve [now eapply pol_appb_spec].
    move/andP: h => [] hty ht.
    eapply pola_ass; eauto.
  Qed.

  Lemma pol_conclb_spec mdecl k Γ t :
    ind_npars mdecl <= #|Γ| ->
    pol_conclb k Γ t -> pol_cstr Σ mdecl k Γ t.
  Proof.
    intros hn. rewrite /pol_conclb.
    destruct decompose_app as [hd args] eqn:da.
    apply decompose_app_inv in da as ->.
    move/andP => [] heq hu. apply eqb_eq in heq. subst hd.
    eapply pol_concl => //. now apply uniform_argsb_spec.
  Qed.

  Lemma pol_cstrb_spec mdecl idecl k Γ t :
    ind_bodies mdecl = [idecl] ->
    pol_cstrb mdecl idecl k Γ t -> pol_cstr Σ mdecl k Γ t.
  Proof.
    intros hb. induction t in Γ |- *; cbn -[pol_conclb pol_argb Nat.ltb];
      try solve [move/andP => [] /Nat.leb_le hn h;
        now apply pol_conclb_spec].
    destruct (Nat.ltb #|Γ| (ind_npars mdecl)) eqn:hlt.
    - apply Nat.ltb_lt in hlt. intros h. eapply pol_par; eauto.
    - apply Nat.ltb_ge in hlt. move/andP => [] hty ht.
      eapply pol_arg_ass; eauto.
      now eapply pol_argb_spec.
  Qed.

  Lemma uspb_spec mdecl k : uspb mdecl k -> usp Σ mdecl k.
  Proof.
    rewrite /uspb. destruct ind_bodies as [|idecl []] eqn:hb => //.
    move/andP => [] /Nat.ltb_lt hk /forallb_All hall.
    eapply usp_intro; tea.
    solve_all. now eapply pol_cstrb_spec.
  Qed.

  Lemma pos_relb_spec mdecl Γ r args :
    pos_relb mdecl Γ r args ->
    positive_cstr_arg Σ mdecl Γ (mkApps (tRel r) args).
  Proof.
    rewrite /pos_relb.
    move/andP => [] /andP [] /andP [] /Nat.leb_le hle /Nat.ltb_lt hlt hcl.
    destruct nth_error eqn:hnth => // /Nat.eqb_eq hargs.
    eapply (pos_arg_concl _ _ _ _ _ o).
    - now symmetry.
    - now eapply forallb_All.
    - repeat split => //.
  Qed.

  Lemma pos_nestedb_spec fuel mdecl Γ t :
    pos_nestedb fuel mdecl Γ t -> positive_cstr_arg Σ mdecl Γ t.
  Proof using lookup_sound.
    induction fuel in Γ, t |- *; cbn => //.
    move/orT => [h|h]; [now constructor|].
    destruct t; cbn -[decompose_app pos_relb uspb lookup_ind_decl_nested] in h;
      first [move/andP: h => [] hty ht; eapply pos_arg_ass; eauto; fail
            |idtac].
    all: destruct decompose_app as [hd args] eqn:da;
      apply decompose_app_inv in da; rewrite da;
      destruct hd => //; [now apply pos_relb_spec|].
    all: destruct lookup_ind_decl_nested as [[mdecl' idecl']|] eqn:hl => //.
    all: move/andP: h => [] /andP [] /andP [] /Nat.leb_le hnp hv hidx hpars.
    all: rewrite -(firstn_skipn (ind_npars mdecl') args).
    all: eapply pos_arg_nested;
      [now eapply lookup_ind_decl_nested_sound
      |rewrite length_firstn; lia
      |now eapply forallb_All
      |exact hv
      |].
    all: clear -IHfuel hpars lookup_sound; revert hpars;
      generalize (firstn (ind_npars mdecl') args) as l;
      generalize 0 as n; intros n l;
      induction l in n |- *; cbn -[uspb]; [constructor|];
      move/andP => [] /orT [hcl|/andP [hu ha]] hl;
      [eapply pos_pars_closed; eauto
      |eapply pos_pars_pos; eauto; now eapply uspb_spec].
  Qed.

  Lemma pos_nested_check_spec mdecl Γ t :
    pos_nested_check mdecl Γ t -> positive_cstr_arg Σ mdecl Γ t.
  Proof using lookup_sound. apply pos_nestedb_spec. Qed.

End NestedPositivity.
