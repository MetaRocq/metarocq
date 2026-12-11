(** Instance (dictionary) specialization for λ□. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils ReflectEq.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EReflect ELiftSubst EGlobalEnv EProgram.

Import ListNotations.

From MetaRocq.Erasure Require Import EBeta.
From MetaRocq.Erasure.Optimizations Require Import EStaticArgs.

Section specialize.

  Fixpoint spec_aux (args : list term) (t : term) : term :=
    match t with
    | tApp hd arg => spec_aux (spec_aux [] arg :: args) hd
    | tLambda na body =>
        let b := spec_aux [] body in
        beta_body (tLambda na b) args
    | tCase (ind, npar) disc brs =>
        let disc' := spec_aux [] disc in
        let brs' := map (on_snd (spec_aux [])) brs in
        let reduced :=
          match disc' with
          | tConstruct _ c cargs =>
              match nth_error brs' c with
              (* Not [iota_red]: its [substl] assumes closed arguments. *)
              | Some br =>
                  (* Arity check avoids capture (the case is stuck otherwise). *)
                  if Nat.eqb #|skipn npar cargs| #|fst br|
                  then subst (List.rev (skipn npar cargs)) 0 (snd br)
                  else tCase (ind, npar) disc' brs'
              | None => tCase (ind, npar) disc' brs'
              end
          | _ => tCase (ind, npar) disc' brs'
          end in
        mkApps reduced args
    | t => mkApps (map_subterms (spec_aux []) t) args
    end.

  Definition specialize_instances : term -> term := spec_aux [].

End specialize.

Example specialize_instances_open_iota (i : inductive) :
  specialize_instances
    (tLambda nAnon (tLambda nAnon
       (tCase (i, 0) (tConstruct i 0 [tRel 1; tRel 0])
          [([nAnon; nAnon], tApp (tRel 1) (tRel 0))])))
  = tLambda nAnon (tLambda nAnon (tApp (tRel 1) (tRel 0))).
Proof. reflexivity. Qed.

Definition dkey : Type := kername × list term.

Definition eqb_key (k1 k2 : dkey) : bool :=
  eqb (fst k1) (fst k2) && list_eqb (fun a b => eqb a b) (snd k1) (snd k2).

Lemma eqb_key_refl k : eqb_key k k = true.
Proof.
  destruct k as [n l]; unfold eqb_key; cbn. rewrite eqb_refl; cbn.
  induction l; cbn; auto. now rewrite eqb_refl, IHl.
Qed.

Definition spec_name (nm : kername) (i : nat) : kername :=
  (nm.1, (nm.2 ++ "$spec" ++ string_of_nat i)%bs).

Fixpoint fresh_from (Σ : global_declarations) (seen : list (dkey × kername))
  (nm : kername) (fuel i : nat) {struct fuel} : option kername :=
  match fuel with
  | 0 => None
  | S fuel' =>
      let c := spec_name nm i in
      match lookup_env Σ c with
      | None =>
          if existsb (fun p => eqb (snd p) c) seen
          then fresh_from Σ seen nm fuel' (S i)
          else Some c
      | Some _ => fresh_from Σ seen nm fuel' (S i)
      end
  end.

Definition fresh_name (Σ : global_declarations) (seen : list (dkey × kername))
  (nm : kername) : option kername :=
  fresh_from Σ seen nm (S (#|Σ| + #|seen|)) #|seen|.

(** The pass is generic in the lookups of constants and inductives
    ([lkc], [lki]), so that it can be run on a [GlobalContextMap.t]; the
    notations below instantiate it with the lookups of [EGlobalEnv], which the
    proofs use. *)
Section Gen.
  Context (Σ : global_declarations).
  Context (lkc : kername -> option constant_body).
  Context (lki : inductive -> option (mutual_inductive_body × one_inductive_body)).

Definition is_record_ind_gen (ind : inductive) : bool :=
  match lki ind with
  | Some (_, oib) => Nat.eqb #|oib.(ind_ctors)| 1
  | None => false
  end.

(** [b] applied to [n] arguments beta-reduces to a record constructor: a cheap test
    before substituting. *)
Definition dict_body_gen (n : nat) (b : term) : bool :=
  match lam_body n b with
  | Some (tConstruct ind _ _) => is_record_ind_gen ind
  | _ => false
  end.

(** [mkApps t args] with [n] arguments may be a dictionary: a cheap test on the head
    that avoids descending into arbitrary applications. *)
Fixpoint dict_head_gen (n : nat) (t : term) : bool :=
  match t with
  | tApp f _ => dict_head_gen (S n) f
  | tConstruct ind _ _ => Nat.eqb n 0 && is_record_ind_gen ind
  | tConst c =>
      match lkc c with
      | Some cb => match cst_body cb with Some b => dict_body_gen n b | None => false end
      | None => false
      end
  | _ => false
  end.

(** The dictionary denoted by [mkApps t args], where [args] are dictionaries or
    boxes: a closed record constructor, or an instance constant applied to
    boxes and dictionaries whose body, beta-reduced with them, is a closed
    record constructor (e.g. [MonadErrorT □ (MonadState □ □)]). *)
Fixpoint dict_app_gen (args : list term) (t : term)
  {struct t} : option term :=
  match t with
  | tApp f a =>
      match (match a with
             | tBox => Some tBox
             | _ => if dict_head_gen 0 a then dict_app_gen [] a else None
             end) with
      | Some a' => dict_app_gen (a' :: args) f
      | None => None
      end
  | tConstruct ind _ _ =>
      match args with
      | [] => if is_record_ind_gen ind && closedn 0 t then Some t else None
      | _ => None
      end
  | tConst c =>
      match lkc c with
      | Some cb =>
          match cst_body cb with
          | Some b =>
              if dict_body_gen #|args| b then
                let r := beta_body b args in
                if closedn 0 r then Some r else None
              else None
          | None => None
          end
      | None => None
      end
  | _ => None
  end.

(** The specialization key records the reduced dictionary, not the application. *)
Definition dict_value_gen (t : term) : option term :=
  if dict_head_gen 0 t then dict_app_gen [] t else None.

Definition dict_arg_gen (t : term) : option term :=
  match t with
  | tBox => Some tBox
  | _ => dict_value_gen t
  end.

Definition prefix_elt_gen (t : term) : option (bool * term) :=
  match dict_value_gen t with
  | Some d => Some (true, d)
  | None => match t with tBox => Some (false, tBox) | _ => None end
  end.

Fixpoint split_dicts_gen (spine : list term)
  : bool * list term * list term :=
  match spine with
  | [] => (false, [], [])
  | a :: rest =>
      match prefix_elt_gen a with
      | Some (isd, v) =>
          let '(d', ds, rr) := split_dicts_gen rest in (orb isd d', v :: ds, rr)
      | None => (false, [], spine)
      end
  end.

Definition callee_body_gen (nm : kername) : option term :=
  match lkc nm with
  | Some cb => cst_body cb
  | None => None
  end.

Definition spec_body_dflt (b : term) (dicts : list term) : term :=
  match b with
  | tFix mfix idx =>
      match cunfold_fix mfix idx with
      | Some (_, fn) => specialize_instances (beta_body fn dicts)
      | None => specialize_instances (mkApps b dicts)
      end
  | _ => specialize_instances (beta_body b dicts)
  end.

Definition spec_body (b : term) (dicts : list term) : term :=
  match spec_static b dicts with
  | Some t => specialize_instances t
  | None => spec_body_dflt b dicts
  end.

Definition mk_key_gen (nm : kername) (spine : list term)
  : option (dkey * list term) :=
  match callee_body_gen nm with
  | Some _ =>
      (* An instance application that is itself a dictionary is left alone: it
         is reduced where it is passed to a function that gets specialized. *)
      match dict_value_gen (mkApps (tConst nm) spine) with
      | Some _ => None
      | None =>
          let '(saw_dict, dicts, rest) := split_dicts_gen spine in
          if saw_dict then Some ((nm, dicts), rest) else None
      end
  | None => None
  end.

Fixpoint collect_keys_gen (spine : list term) (t : term)
  {struct t} : list dkey :=
  match t with
  | tApp hd arg => collect_keys_gen [] arg ++ collect_keys_gen (arg :: spine) hd
  | tConst nm => match mk_key_gen nm spine with Some (k, _) => [k] | None => [] end
  | tLambda _ b => collect_keys_gen [] b
  | tLetIn _ v b => collect_keys_gen [] v ++ collect_keys_gen [] b
  | tCase _ disc brs =>
      collect_keys_gen [] disc ++ concat (map (fun br => collect_keys_gen [] (snd br)) brs)
  | tProj _ c => collect_keys_gen [] c
  | tFix mfix _ => concat (map (fun d => collect_keys_gen [] (dbody d)) mfix)
  | tCoFix mfix _ => concat (map (fun d => collect_keys_gen [] (dbody d)) mfix)
  | tConstruct _ _ args => concat (map (fun a => collect_keys_gen [] a) args)
  | tEvar _ args => concat (map (fun a => collect_keys_gen [] a) args)
  | tLazy t => collect_keys_gen [] t
  | tForce t => collect_keys_gen [] t
  | _ => []
  end.

Definition lookup_spec (seen : list (dkey × kername)) (k : dkey) : option kername :=
  match find (fun p => eqb_key (fst p) k) seen with
  | Some p => Some (snd p)
  | None => None
  end.

Fixpoint redirect_gen (seen : list (dkey × kername))
  (spine : list term) (t : term) {struct t} : term :=
  match t with
  | tApp hd arg => redirect_gen seen (redirect_gen seen [] arg :: spine) hd
  | tConst nm =>
      match mk_key_gen nm spine with
      | Some (k, rest) =>
          match lookup_spec seen k with
          | Some fn => mkApps (tConst fn) rest
          | None => mkApps (tConst nm) spine
          end
      | None => mkApps (tConst nm) spine
      end
  | _ => mkApps (map_subterms (redirect_gen seen []) t) spine
  end.

Definition specialize_fuel : nat := 1000.

Definition spec_state : Type :=
  (list (dkey × kername) × global_declarations) × nat.

(** Depth first, so each specialization only refers to declarations below it. *)
Fixpoint spec_key_gen (fuel : nat) (stack : list dkey)
  (st : spec_state) (k : dkey) {struct fuel} : spec_state :=
  match fuel with
  | 0 => st
  | S fuel' =>
      let '(seen, env, budget) := st in
      match budget with
      | 0 => st
      | S budget' =>
          if existsb (fun p => eqb_key (fst p) k) seen || existsb (eqb_key k) stack
          then st
          else
            match callee_body_gen (fst k) with
            | None => st
            | Some b =>
                let body := spec_body b (snd k) in
                let '(seen', env', budget'') :=
                  fold_left (spec_key_gen fuel' (k :: stack))
                    (collect_keys_gen [] body) (seen, env, budget') in
                match fresh_name Σ seen' (fst k) with
                | None => (seen', env', budget'')
                | Some fn =>
                    let body' := specialize_instances (redirect_gen seen' [] body) in
                    ((k, fn) :: seen',
                     (fn, ConstantDecl {| cst_body := Some body' |}) :: env',
                     budget'')
                end
            end
      end
  end.

Definition spec_keys_gen (keys : list dkey)
  (seen : list (dkey × kername)) (env : global_declarations)
  : list (dkey × kername) × global_declarations :=
  (fold_left (spec_key_gen specialize_fuel []) keys (seen, env, specialize_fuel)).1.

Definition body_keys_gen (d : global_decl) : list dkey :=
  match d with
  | ConstantDecl cb => match cst_body cb with
                       | Some b => collect_keys_gen [] b
                       | None => [] end
  | _ => []
  end.

Definition red_decl_gen (seen : list (dkey × kername))
  (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb =>
      ConstantDecl {| cst_body :=
        option_map (fun b => specialize_instances (redirect_gen seen [] b))
                   (cst_body cb) |}
  | _ => d
  end.

Definition drive_decl_gen (kd : kername × global_decl)
  (acc : list (dkey × kername) × global_declarations)
  : list (dkey × kername) × global_declarations :=
  let '(seen', env') := spec_keys_gen (body_keys_gen (snd kd)) acc.1 acc.2 in
  (seen', (fst kd, red_decl_gen seen' (snd kd)) :: env').

Definition drive_env_gen (main : term)
  : global_declarations × term :=
  let acc := fold_right (drive_decl_gen) ([], []) Σ in
  let '(seen', env') := spec_keys_gen (collect_keys_gen [] main) acc.1 acc.2 in
  (env', specialize_instances (redirect_gen seen' [] main)).

End Gen.

(** [fun M H l => (fix f M H l := match l with [] => H | _ :: l' => f M H l' end) M H l],
    as erasure leaves it, specialized to [□] and a value [D]: the recursive call
    drops them. ([D] has no names: the decision of term equality does not reduce
    on kernames.) *)
Example spec_body_static_fix (li : inductive) (na : name) :
  let D := tLambda nAnon tBox in
  let F := tFix [{| dname := na; rarg := 2;
              dbody := tLambda nAnon (tLambda nAnon (tLambda nAnon
                (tCase (li, 0) (tRel 0)
                   [([], tRel 1);
                    ([nAnon; nAnon], mkApps (tRel 5) [tRel 4; tRel 3; tRel 0])]))) |}] 0 in
  spec_body (tLambda nAnon (tLambda nAnon (tLambda nAnon (mkApps F [tRel 2; tRel 1; tRel 0]))))
    [tBox; D] =
  tLambda nAnon
    (tApp (tFix [{| dname := na; rarg := 0;
                    dbody := tLambda nAnon
                      (tCase (li, 0) (tRel 0)
                         [([], D); ([nAnon; nAnon], tApp (tRel 3) (tRel 0))]) |}] 0)
       (tRel 0)).
Proof. intros D F. reflexivity. Qed.

Notation is_record_ind Σ := (is_record_ind_gen (lookup_inductive Σ)).
Notation dict_body Σ := (dict_body_gen (lookup_inductive Σ)).
Notation callee_body Σ := (callee_body_gen (lookup_constant Σ)).
Notation dict_head Σ := (dict_head_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation dict_app Σ := (dict_app_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation dict_value Σ := (dict_value_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation dict_arg Σ := (dict_arg_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation prefix_elt Σ := (prefix_elt_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation split_dicts Σ := (split_dicts_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation mk_key Σ := (mk_key_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation collect_keys Σ := (collect_keys_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation redirect Σ := (redirect_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation body_keys Σ := (body_keys_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation red_decl Σ := (red_decl_gen (lookup_constant Σ) (lookup_inductive Σ)).
Notation spec_key Σ := (spec_key_gen Σ (lookup_constant Σ) (lookup_inductive Σ)).
Notation spec_keys Σ := (spec_keys_gen Σ (lookup_constant Σ) (lookup_inductive Σ)).
Notation drive_decl Σ := (drive_decl_gen Σ (lookup_constant Σ) (lookup_inductive Σ)).
Notation drive_env Σ := (drive_env_gen Σ (lookup_constant Σ) (lookup_inductive Σ)).

Lemma dict_value_app Σ t d : dict_value Σ t = Some d -> dict_app Σ [] t = Some d.
Proof. unfold dict_value_gen. now destruct dict_head_gen. Qed.

Lemma dict_arg_inv Σ t d : dict_arg Σ t = Some d ->
  (t = tBox /\ d = tBox) \/ dict_app Σ [] t = Some d.
Proof.
  destruct t; cbn [dict_arg_gen]; intros h; try (right; now apply dict_value_app).
  left. now injection h as <-.
Qed.

Lemma dict_app_tApp Σ args f a :
  dict_app Σ args (tApp f a) =
  match dict_arg Σ a with Some a' => dict_app Σ (a' :: args) f | None => None end.
Proof. destruct a; reflexivity. Qed.

Definition specialize_instances_program (p : program) : program :=
  drive_env p.1 p.2.

(** A call through an applied instance constant is specialized:
    [bind □ (MonadErrorT □ (MonadState □ □)) x] is keyed on the reduced
    dictionary, [bind]'s case on it is reduced in the specialized body, which in
    turn calls [bind] through the inner [MonadState] dictionary.  (The whole
    program cannot be run by [vm_compute]: term equality, used to compare keys,
    goes through an opaque decision procedure.) *)
Module DictAppsExample.
  Definition mp : modpath := MPfile ["DictApps"%bs].
  Definition kMon : kername := (mp, "Monad"%bs).
  Definition iMon : inductive := {| inductive_mind := kMon; inductive_ind := 0 |}.
  Definition kState : kername := (mp, "MonadState"%bs).
  Definition kErrT : kername := (mp, "MonadErrorT"%bs).
  Definition kBind : kername := (mp, "bind"%bs).
  Definition cst (b : term) : global_decl := ConstantDecl {| cst_body := Some b |}.

  Definition mon_decl : global_decl :=
    InductiveDecl {| ind_finite := BiFinite; ind_npars := 0;
      ind_bodies := [{| ind_name := "Monad"; ind_propositional := false;
                        ind_kelim := Universes.IntoAny;
                        ind_ctors := [mkConstructor "Build_Monad" 1];
                        ind_projs := [] |}] |}.
  (** [bind M HM := match HM with Build_Monad b => b end] *)
  Definition bind_body : term :=
    tLambda nAnon (tLambda nAnon (tCase (iMon, 0) (tRel 0) [([nAnon], tRel 0)])).
  (** [MonadState R W := Build_Monad (fun x => x)] *)
  Definition state_body : term :=
    tLambda nAnon (tLambda nAnon (tConstruct iMon 0 [tLambda nAnon (tRel 0)])).
  (** [MonadErrorT M HM := Build_Monad (fun x => bind □ HM x)] *)
  Definition errt_body : term :=
    tLambda nAnon (tLambda nAnon
      (tConstruct iMon 0 [tLambda nAnon (mkApps (tConst kBind) [tBox; tRel 1; tRel 0])])).
  Definition ex_env : global_declarations :=
    [(kErrT, cst errt_body); (kState, cst state_body); (kBind, cst bind_body);
     (kMon, mon_decl)].
  Definition ex_main : term :=
    tLambda nAnon (mkApps (tConst kBind)
      [tBox; mkApps (tConst kErrT) [tBox; mkApps (tConst kState) [tBox; tBox]]; tRel 0]).

  Definition S_dict : term := tConstruct iMon 0 [tLambda nAnon (tRel 0)].
  Definition D_dict : term :=
    tConstruct iMon 0 [tLambda nAnon (mkApps (tConst kBind) [tBox; S_dict; tRel 0])].

  (** The applied instance is a dictionary. *)
  Example dict_value_applied_instance :
    dict_value ex_env (mkApps (tConst kErrT) [tBox; mkApps (tConst kState) [tBox; tBox]])
    = Some D_dict.
  Proof. vm_compute. reflexivity. Qed.

  (** The call through it gets a key on the reduced dictionary; the instance
      application itself does not. *)
  Example collect_keys_applied_instance :
    collect_keys ex_env [] ex_main = [(kBind, [tBox; D_dict])].
  Proof. vm_compute. reflexivity. Qed.

  (** The specialized body reduces [bind]'s case on the dictionary, leaving a call
      through the inner dictionary, which is specialized in turn. *)
  Example spec_body_applied_instance :
    spec_body bind_body [tBox; D_dict] =
      tLambda nAnon (mkApps (tConst kBind) [tBox; S_dict; tRel 0]) /\
    collect_keys ex_env [] (spec_body bind_body [tBox; D_dict]) = [(kBind, [tBox; S_dict])] /\
    spec_body bind_body [tBox; S_dict] = tLambda nAnon (tRel 0).
  Proof. vm_compute. repeat split. Qed.

  (** The call in [main] is redirected to the specialization. *)
  Example redirect_applied_instance fn :
    redirect ex_env [((kBind, [tBox; D_dict]), fn)] [] ex_main =
    tLambda nAnon (tApp (tConst fn) (tRel 0)).
  Proof.
    assert (h1 : mk_key ex_env kState [tBox; tBox] = None) by (vm_compute; reflexivity).
    assert (h2 : mk_key ex_env kErrT [tBox; tApp (tApp (tConst kState) tBox) tBox] = None)
      by (vm_compute; reflexivity).
    assert (h3 : mk_key ex_env kBind
                   [tBox; tApp (tApp (tConst kErrT) tBox) (tApp (tApp (tConst kState) tBox) tBox);
                    tRel 0] = Some ((kBind, [tBox; D_dict]), [tRel 0]))
      by (vm_compute; reflexivity).
    assert (h4 : lookup_spec [((kBind, [tBox; D_dict]), fn)] (kBind, [tBox; D_dict]) = Some fn)
      by (unfold lookup_spec; cbn -[eqb_key]; now rewrite eqb_key_refl).
    cbn -[eqb_key mk_key_gen lookup_spec].
    rewrite h1; cbn -[eqb_key mk_key_gen lookup_spec].
    rewrite h2; cbn -[eqb_key mk_key_gen lookup_spec].
    rewrite h3, h4. reflexivity.
  Qed.
End DictAppsExample.

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Erasure Require Import EWellformed EWcbvEval EInduction EExtends.
From MetaRocq.Common Require Import Transform.
From Equations Require Import Equations.

(** The pass only depends on the lookups pointwise. *)
Section Ext.
  Context (Σ : global_declarations).
  Context (lkc lkc' : kername -> option constant_body).
  Context (lki lki' : inductive -> option (mutual_inductive_body × one_inductive_body)).
  Context (hc : forall kn, lkc kn = lkc' kn) (hi : forall ind, lki ind = lki' ind).

  Lemma is_record_ind_gen_ext ind : is_record_ind_gen lki ind = is_record_ind_gen lki' ind.
  Proof. now rewrite /is_record_ind_gen hi. Qed.

  Lemma dict_body_gen_ext n b : dict_body_gen lki n b = dict_body_gen lki' n b.
  Proof. rewrite /dict_body_gen. destruct lam_body as [[]|] => //. apply is_record_ind_gen_ext. Qed.

  Lemma dict_head_gen_ext n t : dict_head_gen lkc lki n t = dict_head_gen lkc' lki' n t.
  Proof.
    induction t in n |- *; cbn [dict_head_gen] => //.
    all: rewrite ?is_record_ind_gen_ext ?hc //.
    destruct lkc' as [cb|] => //. destruct cst_body => //. apply dict_body_gen_ext.
  Qed.

  Lemma dict_app_gen_ext args t : dict_app_gen lkc lki args t = dict_app_gen lkc' lki' args t.
  Proof.
    induction t in args |- *; cbn [dict_app_gen] => //.
    all: rewrite ?is_record_ind_gen_ext ?hc //.
    - rewrite (dict_head_gen_ext 0 t2) IHt2.
      destruct t2; rewrite ?IHt1 //; destruct dict_head_gen => //; destruct dict_app_gen => //.
    - destruct lkc' as [cb|] => //. destruct cst_body => //.
      now rewrite dict_body_gen_ext.
  Qed.

  Lemma dict_value_gen_ext t : dict_value_gen lkc lki t = dict_value_gen lkc' lki' t.
  Proof. now rewrite /dict_value_gen dict_head_gen_ext dict_app_gen_ext. Qed.

  Lemma prefix_elt_gen_ext t : prefix_elt_gen lkc lki t = prefix_elt_gen lkc' lki' t.
  Proof. now rewrite /prefix_elt_gen dict_value_gen_ext. Qed.

  Lemma split_dicts_gen_ext sp : split_dicts_gen lkc lki sp = split_dicts_gen lkc' lki' sp.
  Proof.
    induction sp as [|a sp IH]; cbn [split_dicts_gen] => //.
    now rewrite prefix_elt_gen_ext IH.
  Qed.

  Lemma callee_body_gen_ext nm : callee_body_gen lkc nm = callee_body_gen lkc' nm.
  Proof. now rewrite /callee_body_gen hc. Qed.

  Lemma mk_key_gen_ext nm sp : mk_key_gen lkc lki nm sp = mk_key_gen lkc' lki' nm sp.
  Proof. now rewrite /mk_key_gen callee_body_gen_ext dict_value_gen_ext split_dicts_gen_ext. Qed.

  Lemma collect_keys_gen_ext sp t : collect_keys_gen lkc lki sp t = collect_keys_gen lkc' lki' sp t.
  Proof.
    induction t in sp |- * using term_forall_list_ind; cbn [collect_keys_gen] => //;
      rewrite ?mk_key_gen_ext; try congruence.
    all: try (f_equal; solve [solve_all]).
    rewrite IHt. f_equal. f_equal. solve_all.
  Qed.

  Lemma redirect_gen_ext seen sp t : redirect_gen lkc lki seen sp t = redirect_gen lkc' lki' seen sp t.
  Proof.
    induction t in sp |- * using term_forall_list_ind; cbn [redirect_gen map_subterms] => //;
      rewrite ?mk_key_gen_ext; try congruence.
    all: f_equal; f_equal; solve_all.
  Qed.

  Lemma spec_key_gen_ext fuel stack st k :
    spec_key_gen Σ lkc lki fuel stack st k = spec_key_gen Σ lkc' lki' fuel stack st k.
  Proof.
    induction fuel in stack, st, k |- *; cbn [spec_key_gen] => //.
    destruct st as [[seen env] [|budget]] => //.
    rewrite callee_body_gen_ext. destruct callee_body_gen as [b|] => //.
    destruct (_ || _) => //.
    rewrite collect_keys_gen_ext.
    replace (fold_left (spec_key_gen Σ lkc lki fuel (k :: stack)) _ _)
      with (fold_left (spec_key_gen Σ lkc' lki' fuel (k :: stack))
              (collect_keys_gen lkc' lki' [] (spec_body b k.2)) (seen, env, budget)).
    2:{ generalize (seen, env, budget). induction (collect_keys_gen _ _ _ _) => //= s.
        now rewrite IHl IHfuel. }
    destruct fold_left as [[seen' env'] b'].
    destruct fresh_name => //. now rewrite redirect_gen_ext.
  Qed.

  Lemma spec_keys_gen_ext keys seen env :
    spec_keys_gen Σ lkc lki keys seen env = spec_keys_gen Σ lkc' lki' keys seen env.
  Proof.
    rewrite /spec_keys_gen. f_equal. generalize (seen, env, specialize_fuel).
    induction keys => // s. cbn [fold_left]. now rewrite IHkeys spec_key_gen_ext.
  Qed.

  Lemma body_keys_gen_ext d : body_keys_gen lkc lki d = body_keys_gen lkc' lki' d.
  Proof. destruct d as [[[b|]]|] => //=. apply collect_keys_gen_ext. Qed.

  Lemma red_decl_gen_ext seen d : red_decl_gen lkc lki seen d = red_decl_gen lkc' lki' seen d.
  Proof. destruct d as [[[b|]]|] => //=. now rewrite redirect_gen_ext. Qed.

  Lemma drive_decl_gen_ext kd acc : drive_decl_gen Σ lkc lki kd acc = drive_decl_gen Σ lkc' lki' kd acc.
  Proof.
    rewrite /drive_decl_gen body_keys_gen_ext spec_keys_gen_ext.
    destruct spec_keys_gen. now rewrite red_decl_gen_ext.
  Qed.

  Lemma drive_env_gen_ext t : drive_env_gen Σ lkc lki t = drive_env_gen Σ lkc' lki' t.
  Proof.
    rewrite /drive_env_gen.
    have fr : forall l, fold_right (drive_decl_gen Σ lkc' lki') ([], []) l =
                        fold_right (drive_decl_gen Σ lkc lki) ([], []) l.
    { induction l as [|kd l IH] => //. cbn [fold_right]. now rewrite IH drive_decl_gen_ext. }
    rewrite -fr.
    rewrite collect_keys_gen_ext spec_keys_gen_ext. destruct spec_keys_gen.
    now rewrite redirect_gen_ext.
  Qed.
End Ext.


Lemma fold_left_inv {A B} (P : A -> Prop) (Q : B -> Prop) (f : A -> B -> A) l :
  (forall a b, P a -> Q b -> P (f a b)) ->
  Forall Q l -> forall a, P a -> P (fold_left f l a).
Proof.
  intros hf. induction 1; cbn; auto.
Qed.

Section WfTerm.
  Context {efl : EEnvFlags} {hasapp : has_tApp}.

  Ltac wf_congr :=
    simpl in *; rewrite -> ?andb_and in *; autorewrite with map;
    simpl wellformed in *; intuition auto;
    unfold wf_fix, test_def, test_snd in *;
    try solve [repeat (rtoProp; simpl in *; solve_all)]; try easy.

  Lemma wf_closed_down Σ t :
    forall k k', wellformed Σ k t -> closedn k' t -> wellformed Σ k' t.
  Proof.
    induction t using term_forall_list_ind; intros; wf_congr.
    - destruct cstr_as_blocks; auto. rtoProp; intuition auto. solve_all.
    - depelim X; simpl in *; rtoProp; intuition eauto; solve_all.
      depelim H; constructor; cbn in *; intuition eauto; solve_all.
  Qed.

  Lemma wf_spec_beta Σ args :
    forall body k, wellformed Σ k body -> forallb (wellformed Σ k) args ->
    wellformed Σ k (beta_body body args).
  Proof.
    induction args as [|a args IH]; intros body k hb ha; cbn; auto.
    move/andP: ha => [ha has].
    assert (hd : wellformed Σ k (mkApps body (a :: args))).
    { rewrite wellformed_mkApps //. apply/andP; split => //. now apply/andP; split. }
    destruct body; try exact hd.
    apply IH; auto. cbn in hb. move/andP: hb => [_ hb].
    apply (wellformed_subst [a]); cbn; [now rewrite ha|exact hb].
  Qed.

  Lemma wf_construct_args Σ k i c args :
    wellformed Σ k (tConstruct i c args) -> forallb (wellformed Σ k) args.
  Proof.
    simpl. move/andP => [_]. destruct cstr_as_blocks.
    - now move/andP => [_].
    - now destruct args.
  Qed.

  Lemma wf_spec_aux Σ t :
    forall k args, wellformed Σ k t -> forallb (wellformed Σ k) args ->
    wellformed Σ k (spec_aux args t).
  Proof.
    induction t using term_forall_list_ind; intros k sp hw ha.
    all: try solve [cbn [spec_aux map_subterms]; rewrite wellformed_mkApps //;
                    apply/andP; split; [|exact ha]; clear ha; wf_congr].
    - (* tLambda *)
      cbn [spec_aux]. apply wf_spec_beta; auto.
      simpl in hw |- *. move/andP: hw => [hl hw]. rewrite hl /=. now apply IHt.
    - (* tApp *)
      cbn [spec_aux]. simpl in hw. move/andP: hw => [/andP [happ h1] h2].
      apply IHt1 => //. cbn [forallb]. rewrite ha andb_true_r. now apply IHt2.
    - (* tConstruct *)
      cbn [spec_aux map_subterms]. rewrite wellformed_mkApps //.
      apply/andP; split; [|exact ha]. clear ha.
      simpl in hw |- *. move/andP: hw => [-> hw] /=.
      destruct cstr_as_blocks.
      + move/andP: hw => [h1 h2]. rewrite length_map h1 /=. solve_all.
      + destruct args => //.
    - (* tCase *)
      destruct p as [ind npar]. cbn [spec_aux].
      simpl in hw. move/andP: hw => [hcase /andP [/andP [hcs hd] hbrs]].
      assert (hd' : wellformed Σ k (spec_aux [] t)) by now apply IHt.
      assert (hbrs' : forallb (fun br => wellformed Σ (#|br.1| + k) br.2)
                        (map (on_snd (spec_aux [])) l)).
      { clear -X hbrs. solve_all. }
      assert (hc : wellformed Σ k (tCase (ind, npar) (spec_aux [] t)
                                    (map (on_snd (spec_aux [])) l))).
      { simpl. rewrite length_map hcase hcs hd' /=. exact hbrs'. }
      rewrite wellformed_mkApps //. apply/andP; split; [|exact ha].
      destruct (spec_aux [] t) eqn:hdisc; try exact hc.
      destruct (nth_error _ n) as [br|] eqn:hnth; try exact hc.
      destruct (Nat.eqb_spec #|skipn npar args| #|br.1|) as [hlen|]; try exact hc.
      apply wellformed_subst.
      + rewrite forallb_rev. apply wf_construct_args in hd'.
        now apply forallb_skipn.
      + rewrite List.length_rev hlen.
        eapply nth_error_forallb in hbrs'; tea. exact hbrs'.
    - (* tFix *)
      cbn [spec_aux map_subterms]. rewrite wellformed_mkApps //.
      apply/andP; split; [|exact ha]. clear ha.
      simpl in hw |- *. move/andP: hw => [/andP [hf hl] hw]. rewrite hf /=.
      apply/andP; split.
      + clear hw X. rewrite forallb_map. eapply forallb_impl; [|exact hl].
        intros [? b ?] _; cbn. destruct b; cbn => //; rewrite andb_false_r //.
      + unfold wf_fix_gen in *. rewrite length_map.
        move/andP: hw => [-> hw] /=. unfold test_def in *. solve_all.
    - (* tCoFix *)
      cbn [spec_aux map_subterms]. rewrite wellformed_mkApps //.
      apply/andP; split; [|exact ha]. clear ha.
      simpl in hw |- *. move/andP: hw => [/andP [hf hl] hw]. rewrite hf /=.
      apply/andP; split.
      + clear hw X. rewrite forallb_map. eapply forallb_impl; [|exact hl].
        intros [? b ra] _; cbn. clear. induction ra in b |- *; cbn; auto.
        destruct b => //. cbn. apply IHra.
      + unfold wf_fix_gen in *. rewrite length_map.
        move/andP: hw => [-> hw] /=. unfold test_def in *. solve_all.
  Qed.

  Lemma split_dicts_rest Σ0 (P : term -> bool) spine :
    forallb P spine -> forallb P (split_dicts Σ0 spine).2.
  Proof.
    induction spine as [|a spine IH]; cbn [split_dicts_gen]; auto.
    intros h. destruct (prefix_elt Σ0 a) as [[isd v]|]; auto.
    move/andP: h => [_ h]. specialize (IH h).
    now destruct (split_dicts Σ0 spine) as [[d' ds] rr].
  Qed.

  Lemma mk_key_rest Σ0 (P : term -> bool) nm spine key rest :
    mk_key Σ0 nm spine = Some (key, rest) -> forallb P spine -> forallb P rest.
  Proof.
    unfold mk_key_gen. destruct callee_body_gen => //. destruct dict_value_gen => //. intros h hs.
    apply (split_dicts_rest Σ0) in hs.
    destruct (split_dicts Σ0 spine) as [[d' ds] rr]. destruct d' => //.
    now noconf h.
  Qed.

  Lemma wf_redirect Σ0 seen Σ t :
    (forall key fn, lookup_spec seen key = Some fn ->
       exists cb, lookup_constant Σ fn = Some cb /\ isSome (cst_body cb)) ->
    forall k sp, wellformed Σ k t -> forallb (wellformed Σ k) sp ->
    wellformed Σ k (redirect Σ0 seen sp t).
  Proof.
    intros hseen.
    induction t using term_forall_list_ind; intros k sp hw ha.
    all: try solve [cbn [redirect_gen map_subterms]; rewrite wellformed_mkApps //;
                    apply/andP; split; [|exact ha]; clear ha; wf_congr].
    - (* tApp *)
      cbn [redirect_gen]. simpl in hw. move/andP: hw => [/andP [happ h1] h2].
      apply IHt1 => //. cbn [forallb]. rewrite ha andb_true_r. now apply IHt2.
    - (* tConst *)
      cbn [redirect_gen].
      destruct mk_key_gen as [[key rest]|] eqn:hk;
        [destruct lookup_spec as [fn|] eqn:hls|].
      all: rewrite wellformed_mkApps //; apply/andP; split; auto.
      + simpl in hw |- *. move/andP: hw => [-> _] /=.
        destruct (hseen _ _ hls) as [cb [-> hb]]. now rewrite hb orb_true_r.
      + eapply mk_key_rest; tea.
    - (* tConstruct *)
      cbn [redirect_gen map_subterms]. rewrite wellformed_mkApps //.
      apply/andP; split; [|exact ha]. clear ha.
      simpl in hw |- *. move/andP: hw => [-> hw] /=.
      destruct cstr_as_blocks.
      + move/andP: hw => [h1 h2]. rewrite length_map h1 /=. solve_all.
      + destruct args => //.
    - (* tFix *)
      cbn [redirect_gen map_subterms]. rewrite wellformed_mkApps //.
      apply/andP; split; [|exact ha]. clear ha.
      simpl in hw |- *. move/andP: hw => [/andP [hf hl] hw]. rewrite hf /=.
      apply/andP; split.
      + clear hw X. rewrite forallb_map. eapply forallb_impl; [|exact hl].
        intros [? b ?] _; cbn. destruct b; cbn => //; rewrite andb_false_r //.
      + unfold wf_fix_gen in *. rewrite length_map.
        move/andP: hw => [-> hw] /=. unfold test_def in *. solve_all.
    - (* tCoFix *)
      cbn [redirect_gen map_subterms]. rewrite wellformed_mkApps //.
      apply/andP; split; [|exact ha]. clear ha.
      simpl in hw |- *. move/andP: hw => [/andP [hf hl] hw]. rewrite hf /=.
      apply/andP; split.
      + clear hw X. rewrite forallb_map. eapply forallb_impl; [|exact hl].
        intros [? b ra] _; cbn. clear. induction ra in b |- *; cbn; auto.
        destruct b => //. cbn. apply IHra.
      + unfold wf_fix_gen in *. rewrite length_map.
        move/andP: hw => [-> hw] /=. unfold test_def in *. solve_all.
  Qed.

  Lemma isLambdas_strip_rec ra k n t : isLambdas ra t -> isLambdas ra (strip_rec k n [] t).
  Proof. induction ra in n, t |- *; cbn; auto. destruct t => //. cbn. apply IHra. Qed.

  Lemma wellformed_strip_rec Σ k n t :
    forall m sp, wellformed Σ m t -> forallb (wellformed Σ m) sp ->
    wellformed Σ m (strip_rec k n sp t).
  Proof.
    induction t using term_forall_list_ind in n |- *; intros j sp hw hsp; cbn [strip_rec].
    all: try solve [rewrite wellformed_mkApps //; rtoProp; split; auto].
    1: { destruct Nat.eqb; rewrite wellformed_mkApps // hw /=; [now apply forallb_skipn|exact hsp]. }
    4: { cbn in hw; rtoProp. apply IHt1 => //. cbn. rewrite hsp andb_true_r. now apply IHt2. }
    all: rewrite wellformed_mkApps // hsp andb_true_r.
    all: clear hsp; try solve [wf_congr].
    - simpl in hw |- *. move/andP: hw => [-> hw] /=.
      destruct cstr_as_blocks.
      + move/andP: hw => [h1 h2]. rewrite length_map h1 /=. solve_all.
      + destruct args => //.
    - simpl in hw |- *. move/andP: hw => [/andP [hf hl] hw]. rewrite hf /=.
      apply/andP; split.
      + clear hw X. rewrite forallb_map. eapply forallb_impl; [|exact hl].
        intros [? b ?] _; cbn. destruct b; cbn => //; rewrite andb_false_r //.
      + unfold wf_fix_gen in *. rewrite length_map.
        move/andP: hw => [-> hw] /=. unfold test_def in *. solve_all.
    - simpl in hw |- *. move/andP: hw => [/andP [hf hl] hw]. rewrite hf /=.
      apply/andP; split.
      + clear hw X. rewrite forallb_map. eapply forallb_impl; [|exact hl].
        intros [? b ra] _; cbn. apply isLambdas_strip_rec.
      + unfold wf_fix_gen in *. rewrite length_map.
        move/andP: hw => [-> hw] /=. unfold test_def in *. solve_all.
  Qed.

  Lemma wf_lams_inv Σ m nas t : wellformed Σ m (lams nas t) -> wellformed Σ (#|nas| + m) t.
  Proof.
    induction nas in m |- *; cbn; auto. move/andP => [_ h].
    replace (S (#|nas| + m)) with (#|nas| + S m) by lia. now apply IHnas.
  Qed.

  Lemma wf_lams Σ m nas t : has_tLambda -> wellformed Σ (#|nas| + m) t ->
    wellformed Σ m (lams nas t).
  Proof.
    intros hl. induction nas in m |- *; cbn; auto. intros h. rewrite hl /=. apply IHnas.
    now replace (#|nas| + S m) with (S (#|nas| + m)) by lia.
  Qed.

  Lemma wf_rels_down Σ m n : has_tRel -> n <= m -> forallb (wellformed Σ m) (rels_down n).
  Proof.
    intros hr. induction n; cbn; auto. intros h. rewrite hr /=.
    apply/andP; split; [apply/Nat.ltb_lt; lia|apply IHn; lia].
  Qed.

  Lemma wf_static_fix Σ mfix ds F' : static_fix mfix 0 ds = Some F' ->
    wellformed Σ 0 (tFix mfix 0) -> forallb (wellformed Σ 0) ds -> wellformed Σ 0 F'.
  Proof.
    move/static_fix_inv => [d [inner [-> [_ [hk [hr [hcl [hv [hl [hlam [hs ->]]]]]]]]]]].
    cbn. rewrite !andb_true_r. move/andP => [/andP [-> _]] /andP [_]. unfold test_def; cbn.
    apply lam_body_lams in hl as (nas & hnas & ->). intros hw hds.
    apply/andP; split.
    - apply/orP; left. destruct inner => //.
    - rewrite andb_true_r in hw. rewrite /wf_fix_gen /= /test_def /= andb_true_r.
      apply wellformed_strip_rec => //. apply wellformed_subst.
      + rewrite forallb_rev. solve_all. eapply wellformed_up; tea; lia.
      + rewrite List.length_rev -hnas. apply wf_lams_inv in hw. exact hw.
  Qed.

  Lemma wf_spec_static Σ b ds T : spec_static b ds = Some T ->
    wellformed Σ 0 b -> forallb (wellformed Σ 0) ds -> wellformed Σ 0 T.
  Proof.
    move/spec_static_inv => [nas [mfix [F' [-> [hc [hsf [hlt ->]]]]]]] hb hds.
    destruct nas as [|na nas]; cbn in hlt; [lia|].
    have hlam : has_tLambda by now move: hb => /= /andP [].
    apply wf_lams_inv in hb. rewrite wellformed_mkApps // in hb. move/andP: hb => [hf hr].
    have htr : has_tRel by (move: hr; cbn; now move/andP => [/andP []]).
    apply wf_lams => //. rewrite Nat.add_0_r wellformed_mkApps // length_skipn.
    apply/andP; split.
    - eapply wellformed_up; [eapply wf_static_fix; tea|lia].
      eapply wf_closed_down; tea.
    - apply wf_rels_down => //.
  Qed.

  Lemma wf_spec_body_dflt Σ b dicts :
    wellformed Σ 0 b -> forallb (wellformed Σ 0) dicts ->
    wellformed Σ 0 (spec_body_dflt b dicts).
  Proof.
    intros hb hd. unfold spec_body_dflt, specialize_instances.
    destruct b; try (apply wf_spec_aux => //; now apply wf_spec_beta).
    destruct cunfold_fix as [[n f]|] eqn:hc; apply wf_spec_aux => //.
    - apply wf_spec_beta => //. eapply wellformed_cunfold_fix; tea.
    - now rewrite wellformed_mkApps // hb hd.
  Qed.

  Lemma wf_spec_body Σ b dicts :
    wellformed Σ 0 b -> forallb (wellformed Σ 0) dicts ->
    wellformed Σ 0 (spec_body b dicts).
  Proof.
    intros hb hd. unfold spec_body. destruct spec_static as [T|] eqn:hs.
    - apply wf_spec_aux => //. eapply wf_spec_static; tea.
    - now apply wf_spec_body_dflt.
  Qed.

End WfTerm.

Definition decl_sim (d d' : global_decl) : Prop :=
  match d, d' with
  | ConstantDecl cb, ConstantDecl cb' => isSome (cst_body cb) -> isSome (cst_body cb')
  | InductiveDecl m, InductiveDecl m' => m = m'
  | _, _ => False
  end.

Definition env_sim (Σ Σ' : global_declarations) : Prop :=
  forall kn d, lookup_env Σ kn = Some d ->
  exists d', lookup_env Σ' kn = Some d' /\ decl_sim d d'.

Section Sim.
  Context {efl : EEnvFlags}.

  Lemma sim_wellformed Σ Σ' :
    env_sim Σ Σ' -> forall t n, wellformed Σ n t -> wellformed Σ' n t.
  Proof.
    intros hs t.
    induction t using term_forall_list_ind; cbn => //; intros; rtoProp; intuition auto; solve_all.
    all: try (destruct (lookup_env Σ _) as [g|] eqn:hl => //;
              destruct (hs _ _ hl) as [d' [hl' hd]]; rewrite hl';
              destruct g, d' => //; cbn in hd; subst).
    all: try assumption.
    - move/orP: H0 => [->|h] //. now rewrite (hd h) orb_true_r.
    - destruct cstr_as_blocks; eauto; rtoProp; intuition auto; solve_all.
    - move: H0. rewrite /wf_brs /lookup_inductive /lookup_minductive /=.
      destruct (lookup_env Σ _) as [g|] eqn:hl => //.
      destruct (hs _ _ hl) as [d' [-> hd]].
      destruct g, d' => //; cbn in hd; subst => //.
    - move/andP: H0 => [] hn hf. unfold wf_fix. rewrite hn /=. solve_all.
    - move/andP: H0 => [] hn hf. unfold wf_fix. rewrite hn /=. solve_all.
  Qed.

End Sim.

Lemma split_dicts_saw Σ sp : (split_dicts Σ sp).1.1 = true -> (split_dicts Σ sp).1.2 <> [].
Proof.
  destruct sp; cbn; [discriminate|].
  destruct prefix_elt_gen as [[isd v]|]; [|discriminate].
  destruct split_dicts_gen as [[? ?] ?]; cbn. discriminate.
Qed.

Section Driver.
  Context {efl : EEnvFlags} {hasapp : has_tApp}.
  Context (Σ : global_declarations).

  Lemma fresh_from_spec seen nm fuel i c :
    fresh_from Σ seen nm fuel i = Some c ->
    lookup_env Σ c = None /\ ~ In c (map snd seen).
  Proof.
    induction fuel in i |- *; simpl => //.
    destruct (lookup_env Σ (spec_name nm i)) eqn:hl; [apply IHfuel|].
    destruct (existsb _ seen) eqn:hex; [apply IHfuel|].
    intros [= <-]. split => //.
    intros hin. apply in_map_iff in hin as [p [hp hin]].
    enough (existsb (fun p => snd p == spec_name nm i) seen = true) by congruence.
    apply existsb_exists. exists p; split => //. rewrite hp. apply eqb_refl.
  Qed.

  Lemma lookup_spec_In seen k fn :
    lookup_spec seen k = Some fn -> In fn (map snd seen).
  Proof.
    unfold lookup_spec. destruct find eqn:hf => //. intros [= <-].
    apply find_some in hf as [hin _]. now apply in_map.
  Qed.

  Lemma lookup_None_fresh (E : global_declarations) kn :
    lookup_env E kn = None -> fresh_global kn E.
  Proof.
    induction E as [|[kn' d] E IH]; cbn; [constructor|].
    destruct (eqb_spec kn kn') => // h. constructor; [cbn; congruence|now apply IH].
  Qed.

  Record spec_inv (Σs : global_declarations) (seen : list (dkey × kername))
    (env : global_declarations) : Prop :=
    { inv_wf : wf_glob env;
      inv_sim : env_sim Σs env;
      inv_seen : forall fn, In fn (map snd seen) ->
          lookup_env Σ fn = None /\
          exists cb, lookup_constant env fn = Some cb /\ isSome (cst_body cb);
      inv_names : forall kn d, lookup_env env kn = Some d ->
          isSome (lookup_env Σs kn) \/ In kn (map snd seen) }.

  Lemma wf_final Σs seen env t :
    spec_inv Σs seen env -> wellformed Σs 0 t ->
    wellformed env 0 (specialize_instances (redirect Σ seen [] t)).
  Proof.
    intros hi hw. apply (wf_spec_aux (hasapp := hasapp)) => //. apply (wf_redirect (hasapp := hasapp)) => //.
    - intros key fn hl. apply lookup_spec_In in hl. now apply (inv_seen _ _ _ hi).
    - eapply sim_wellformed; tea. apply hi.
  Qed.

  Lemma spec_inv_add Σs seen env k fn body :
    extends Σs Σ ->
    spec_inv Σs seen env ->
    lookup_env Σ fn = None -> ~ In fn (map snd seen) ->
    wellformed Σs 0 body ->
    spec_inv Σs ((k, fn) :: seen)
      ((fn, ConstantDecl {| cst_body :=
           Some (specialize_instances (redirect Σ seen [] body)) |}) :: env).
  Proof.
    intros hext hi hfn hnin hb.
    assert (hfresh : lookup_env env fn = None).
    { destruct (lookup_env env fn) eqn:hl => //.
      destruct (inv_names _ _ _ hi _ _ hl) as [h|h] => //.
      destruct (lookup_env Σs fn) eqn:hl' => //. apply hext in hl'. congruence. }
    split.
    - apply wf_glob_cons; [apply hi| |now apply lookup_None_fresh].
      cbn. now eapply wf_final.
    - intros kn d hl. cbn. destruct (eqb_spec kn fn) as [->|hne].
      + apply hext in hl. congruence.
      + now apply (inv_sim _ _ _ hi).
    - intros fn' hin. cbn in hin. destruct hin as [<-|hin].
      + split => //. unfold lookup_constant. cbn. rewrite eqb_refl. cbn.
        eexists; split; reflexivity.
      + destruct (inv_seen _ _ _ hi _ hin) as [h0 [cb [hc hcb]]]. split => //.
        unfold lookup_constant in *. cbn.
        destruct (eqb_spec fn' fn); [eexists; split; reflexivity|now exists cb].
    - intros kn d. cbn. destruct (eqb_spec kn fn) as [->|hne].
      + intros _. right. now left.
      + intros hl. destruct (inv_names _ _ _ hi _ _ hl); auto.
  Qed.

  Definition good_key Σs (k : dkey) : Prop :=
    forallb (wellformed Σs 0) k.2 /\
    (forall b, callee_body Σ k.1 = Some b -> wellformed Σs 0 b) /\
    k.2 <> [] /\ isSome (lookup_env Σs k.1).

  Lemma wf_const_body Σs k c :
    wf_glob Σs -> extends Σs Σ -> wellformed Σs k (tConst c) ->
    exists cb, lookup_constant Σ c = Some cb /\
               forall b, cst_body cb = Some b -> wellformed Σs 0 b.
  Proof.
    intros hwfs hext. simpl. move/andP => [_]. unfold lookup_constant.
    destruct (lookup_env Σs c) as [d|] eqn:hl => //=. destruct d as [cb|] => //= _.
    rewrite (hext _ _ hl) /=. exists cb; split => // b hb.
    apply lookup_env_wellformed in hl => //. cbn in hl. now rewrite hb in hl.
  Qed.

  Lemma wf_dict_app Σs t :
    wf_glob Σs -> extends Σs Σ ->
    forall lvl sp0 v, wellformed Σs lvl t -> forallb (wellformed Σs lvl) sp0 ->
    dict_app Σ sp0 t = Some v -> wellformed Σs lvl v.
  Proof.
    intros hwfs hext.
    induction t; intros lvl sp0 v hw ha; rewrite ?dict_app_tApp; cbn [dict_app_gen] => //.
    - (* tApp *)
      simpl in hw. move/andP: hw => [/andP [happ hf] hx].
      destruct (dict_arg Σ t2) as [a'|] eqn:hd => //. apply IHt1 => //.
      cbn [forallb]. rewrite ha andb_true_r.
      destruct (dict_arg_inv _ _ _ hd) as [[-> ->]|h]; [exact hx|exact (IHt2 lvl [] a' hx eq_refl h)].
    - (* tConst *)
      destruct (wf_const_body _ _ _ hwfs hext hw) as [cb [-> hb]].
      destruct (cst_body cb) as [b|] eqn:hcb => //.
      destruct dict_body_gen => //. destruct closedn => //. intros [= <-].
      apply (wf_spec_beta (hasapp := hasapp)) => //.
      eapply wellformed_up; [now apply hb|lia].
    - (* tConstruct *)
      destruct sp0 => //. destruct (_ && _) => //. now intros [= <-].
  Qed.

  Lemma dict_app_closed Σ0 t : forall sp0 v,
    dict_app Σ0 sp0 t = Some v -> closedn 0 t /\ closedn 0 v.
  Proof.
    induction t; intros sp0 v; rewrite ?dict_app_tApp; cbn [dict_app_gen] => //.
    - destruct (dict_arg Σ0 t2) as [a'|] eqn:hd => //. intros h.
      apply IHt1 in h as [h1 h2]. split; [|exact h2]. cbn. rewrite h1 /=.
      destruct (dict_arg_inv _ _ _ hd) as [[-> ->]|h] => //. exact (proj1 (IHt2 _ _ h)).
    - destruct lookup_constant => //. destruct cst_body => //.
      destruct dict_body_gen => //. destruct closedn eqn:hc => //. now intros [= <-].
    - destruct sp0 => //. destruct (_ && _) eqn:h => //. intros [= <-].
      move/andP: h => [_ h] //.
  Qed.

  Lemma wf_dict_value Σs k t v :
    wf_glob Σs -> extends Σs Σ -> wellformed Σs k t ->
    dict_value Σ t = Some v -> wellformed Σs 0 v.
  Proof.
    intros hwfs hext hw hd. apply dict_value_app in hd.
    pose proof (dict_app_closed _ _ _ _ hd) as [_ hc].
    eapply wf_closed_down; [|exact hc]. eapply wf_dict_app; tea. reflexivity.
  Qed.

  Lemma wf_prefix_elt Σs k t isd v :
    wf_glob Σs -> extends Σs Σ -> wellformed Σs k t ->
    prefix_elt Σ t = Some (isd, v) -> wellformed Σs 0 v.
  Proof.
    intros hwfs hext hw. unfold prefix_elt_gen. destruct dict_value_gen eqn:hd.
    - intros [= _ <-]. eapply wf_dict_value; tea.
    - destruct t => //. intros [= _ <-]. exact hw.
  Qed.

  Lemma wf_split_dicts Σs k spine :
    wf_glob Σs -> extends Σs Σ -> forallb (wellformed Σs k) spine ->
    forallb (wellformed Σs 0) (split_dicts Σ spine).1.2.
  Proof.
    intros hwfs hext. induction spine as [|a spine IH]; cbn [split_dicts_gen] => //.
    move/andP => [ha hs]. destruct (prefix_elt Σ a) as [[isd v]|] eqn:hp => //.
    specialize (IH hs). destruct (split_dicts Σ spine) as [[d' ds] rr]. cbn in *.
    rewrite IH andb_true_r. eapply wf_prefix_elt; tea.
  Qed.

  Lemma mk_key_good Σs k nm spine key rest :
    wf_glob Σs -> extends Σs Σ -> wellformed Σs k (tConst nm) ->
    forallb (wellformed Σs k) spine ->
    mk_key Σ nm spine = Some (key, rest) -> good_key Σs key.
  Proof.
    intros hwfs hext hw hs. unfold mk_key_gen.
    destruct (callee_body Σ nm) as [b|] eqn:hcb => //.
    destruct dict_value_gen => //.
    pose proof (wf_split_dicts _ _ _ hwfs hext hs) as hd.
    pose proof (split_dicts_saw Σ spine) as hne.
    destruct (split_dicts Σ spine) as [[d' ds] rr]. destruct d' => //.
    intros [= <- _]. split; [exact hd|split; [|split; [now apply hne|]]].
    - cbn. intros b'. rewrite hcb. intros [= <-].
      destruct (wf_const_body _ _ _ hwfs hext hw) as [cb [hl hb]].
      apply hb. unfold callee_body_gen in hcb. now rewrite hl in hcb.
    - cbn. simpl in hw. unfold lookup_constant in hw.
      destruct (lookup_env Σs nm) => //. now rewrite andb_false_r in hw.
  Qed.

  Lemma collect_keys_good Σs :
    wf_glob Σs -> extends Σs Σ ->
    forall t k spine, wellformed Σs k t -> forallb (wellformed Σs k) spine ->
    Forall (good_key Σs) (collect_keys Σ spine t).
  Proof.
    intros hwfs hext.
    induction t using term_forall_list_ind; intros k spine hw hs;
      cbn [collect_keys_gen]; try solve [constructor].
    5:{ destruct mk_key_gen as [[key rest]|] eqn:hk; constructor; [|constructor].
        eapply mk_key_good; tea. }
    4:{ simpl in hw. move/andP: hw => [/andP [_ h1] h2]. apply List.Forall_app; split.
        - now eapply IHt2.
        - eapply IHt1; tea. cbn. now rewrite h2 hs. }
    8:{ simpl in hw. unfold wf_fix_gen, test_def in hw.
        move/andP: hw => [_ /andP [_ hw]].
        apply Forall_concat, Forall_map, All_Forall. solve_all. }
    7:{ simpl in hw. unfold wf_fix_gen, test_def in hw.
        move/andP: hw => [_ /andP [_ hw]].
        apply Forall_concat, Forall_map, All_Forall. solve_all. }
    4:{ apply wf_construct_args in hw.
        apply Forall_concat, Forall_map, All_Forall. solve_all. }
    all: simpl in hw; rtoProp; repeat (apply List.Forall_app; split);
      try (apply Forall_concat, Forall_map, All_Forall); intuition eauto; solve_all.
  Qed.

  Lemma spec_key_inv Σs :
    wf_glob Σs -> extends Σs Σ ->
    forall fuel stack st k, good_key Σs k -> spec_inv Σs st.1.1 st.1.2 ->
    spec_inv Σs (spec_key Σ fuel stack st k).1.1 (spec_key Σ fuel stack st k).1.2.
  Proof.
    intros hwfs hext.
    induction fuel as [|fuel IH]; intros stack [[seen env] budget] k [hd [hb _]] hi;
      cbn [spec_key_gen]; auto.
    destruct budget as [|budget]; auto.
    destruct (_ || _); auto.
    destruct (callee_body Σ k.1) as [b|] eqn:hcb; auto.
    assert (hbody : wellformed Σs 0 (spec_body b k.2))
      by (apply (wf_spec_body (hasapp := hasapp)); auto).
    pose proof (fold_left_inv (fun st => spec_inv Σs st.1.1 st.1.2) (good_key Σs)
                  (spec_key Σ fuel (k :: stack))
                  (collect_keys Σ [] (spec_body b k.2))) as hf.
    forward hf. { intros a c ha hc. now apply IH. }
    forward hf. { now apply (collect_keys_good Σs hwfs hext _ 0). }
    specialize (hf (seen, env, budget) hi).
    destruct fold_left as [[seen' env'] budget'']. cbn in hf.
    destruct fresh_name as [fn|] eqn:hfn; cbn; auto.
    apply fresh_from_spec in hfn as [h1 h2]. now apply spec_inv_add.
  Qed.

  Lemma spec_keys_inv Σs keys seen env :
    wf_glob Σs -> extends Σs Σ ->
    Forall (good_key Σs) keys -> spec_inv Σs seen env ->
    spec_inv Σs (spec_keys Σ keys seen env).1 (spec_keys Σ keys seen env).2.
  Proof.
    intros hwfs hext hk hi. unfold spec_keys_gen.
    apply (fold_left_inv (fun st => spec_inv Σs st.1.1 st.1.2) (good_key Σs)) => //.
    intros a b ha hb. now apply spec_key_inv.
  Qed.

  Lemma drive_decl_inv Σs kd acc :
    wf_glob (kd :: Σs) -> extends (kd :: Σs) Σ -> spec_inv Σs acc.1 acc.2 ->
    spec_inv (kd :: Σs) (drive_decl Σ kd acc).1 (drive_decl Σ kd acc).2.
  Proof.
    intros hwf hext hi. destruct kd as [kn d].
    assert (hwfs : wf_glob Σs) by now depelim hwf.
    assert (hfr : fresh_global kn Σs) by now depelim hwf.
    assert (hd : wf_global_decl Σs d) by now depelim hwf.
    assert (hexts : extends Σs Σ).
    { intros kn' d' hl. apply hext. cbn. destruct (eqb_spec kn' kn) as [->|] => //.
      now apply lookup_env_Some_fresh in hl. }
    assert (hkn : lookup_env Σ kn = Some d). { apply hext. cbn. now rewrite eqb_refl. }
    unfold drive_decl_gen. cbn [fst snd].
    pose proof (spec_keys_inv Σs (body_keys Σ d) acc.1 acc.2 hwfs hexts) as hk.
    forward hk.
    { destruct d as [[[b|]]|]; cbn; try constructor. now apply (collect_keys_good Σs hwfs hexts _ 0). }
    specialize (hk hi). destruct spec_keys_gen as [seen' env']. cbn in hk |- *.
    assert (hfresh : lookup_env env' kn = None).
    { destruct (lookup_env env' kn) eqn:hl => //.
      destruct (inv_names _ _ _ hk _ _ hl) as [h|h].
      - destruct (lookup_env Σs kn) eqn:hl' => //. now apply lookup_env_Some_fresh in hl'.
      - apply (inv_seen _ _ _ hk) in h as [h _]. congruence. }
    split.
    - apply wf_glob_cons; [apply hk| |now apply lookup_None_fresh].
      destruct d as [[[b|]]|]; cbn in hd |- *; auto. now eapply wf_final.
    - intros kn' d' hl. cbn in hl |- *. destruct (eqb_spec kn' kn) as [->|hne].
      + noconf hl. eexists; split; [reflexivity|]. destruct d as [[[b|]]|]; cbn; auto.
      + now apply (inv_sim _ _ _ hk).
    - intros fn hin. destruct (inv_seen _ _ _ hk _ hin) as [h0 [cb [hc hb]]]. split => //.
      unfold lookup_constant in *. cbn.
      destruct (eqb_spec fn kn) as [->|hne]; [congruence|]. now exists cb.
    - intros kn' d'. cbn. destruct (eqb_spec kn' kn) as [->|hne]; [now left|].
      intros hl. now apply (inv_names _ _ _ hk) in hl.
  Qed.

  Lemma drive_fold_inv :
    wf_glob Σ -> forall Σs Σ1, Σ = Σ1 ++ Σs ->
    spec_inv Σs (fold_right (drive_decl Σ) ([], []) Σs).1
                (fold_right (drive_decl Σ) ([], []) Σs).2.
  Proof.
    intros hwf. induction Σs as [|kd Σs IH]; intros Σ1 heq; cbn [fold_right].
    - split; cbn; try easy. constructor.
    - assert (hp : extends_prefix (kd :: Σs) Σ) by (exists Σ1; exact heq).
      apply drive_decl_inv.
      + exact (extends_wf_glob efl hp hwf).
      + exact (extends_prefix_extends efl _ _ hp hwf).
      + apply (IH (Σ1 ++ [kd])). now rewrite -app_assoc.
  Qed.

  Theorem drive_env_wf main :
    wf_glob Σ -> wellformed Σ 0 main ->
    wf_eprogram efl (drive_env Σ main).
  Proof.
    intros hwf hm. unfold wf_eprogram, drive_env_gen.
    pose proof (drive_fold_inv hwf Σ [] eq_refl) as hi.
    set (acc := fold_right _ _ _) in *.
    pose proof (spec_keys_inv Σ (collect_keys Σ [] main) acc.1 acc.2 hwf) as hk.
    forward hk. { now intros ? ? ?. }
    forward hk. { apply (collect_keys_good Σ hwf) with (k := 0) => //. }
    specialize (hk hi). destruct spec_keys_gen as [seen' env']. cbn in *.
    split; [apply hk|]. now eapply wf_final.
  Qed.

End Driver.

Theorem specialize_instances_program_wf {efl : EEnvFlags} {hasapp : has_tApp}
  (p : eprogram) :
  wf_eprogram efl p -> wf_eprogram efl (specialize_instances_program p).
Proof. intros [hwf hm]. now apply (drive_env_wf (hasapp := hasapp)). Qed.

From MetaRocq.Erasure.Optimizations Require Import EExtraFlags.

From MetaRocq.Erasure.Optimizations Require Import ESpecRel.

Lemma fix_ok_mkApps f args : fix_ok (mkApps f args) = fix_ok f && forallb fix_ok args.
Proof.
  induction args in f |- *; cbn; [now rewrite andb_true_r|]. rewrite IHargs. cbn. now rewrite andb_assoc.
Qed.

Lemma isLambda_lift n k b : isLambda (lift n k b) = isLambda b.
Proof. destruct b; cbn; auto. now destruct Nat.leb. Qed.

Lemma isLazy_lift n k b : isLazy (lift n k b) = isLazy b.
Proof. destruct b; cbn; auto. now destruct Nat.leb. Qed.

Ltac forallb_map_eq X :=
  rewrite ?forallb_map; induction X; cbn; auto; f_equal; auto.

Lemma fix_ok_lift n k t : fix_ok (lift n k t) = fix_ok t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; auto.
  all: try solve [rewrite ?IHt ?IHt1 ?IHt2; auto].
  - now destruct Nat.leb.
  - forallb_map_eq X.
  - forallb_map_eq X.
  - rewrite IHt. f_equal. forallb_map_eq X.
  - rewrite forallb_map. generalize (#|m| + k). intros K.
    induction X; cbn; auto. f_equal; auto. now rewrite isLambda_lift isLazy_lift p.
  - rewrite forallb_map. generalize (#|m| + k). intros K. induction X; cbn; auto. f_equal; auto.
  - destruct p as [? []]; cbn in *; auto.
    depelim X. destruct p as [hd hv]. unfold test_array_model, map_array_model; cbn.
    rewrite hd. f_equal. forallb_map_eq hv.
Qed.

Lemma isLambda_or_lazy_subst s k b :
  isLambda b || isLazy b -> isLambda (subst s k b) || isLazy (subst s k b).
Proof. destruct b => //. Qed.

Lemma fix_ok_subst s k t : forallb fix_ok s -> fix_ok t -> fix_ok (subst s k t).
Proof.
  intros hs. induction t using term_forall_list_ind in k |- *; cbn; intros h; rtoProp; auto.
  - destruct Nat.leb; auto. destruct nth_error eqn:e; cbn; auto.
    rewrite fix_ok_lift. eapply nth_error_forallb in hs; tea.
  - solve_all.
  - solve_all.
  - split; auto. solve_all.
  - solve_all. move/andP: b => [b1 b2]. apply/andP; split; [now apply isLambda_or_lazy_subst|auto].
  - solve_all.
  - destruct p as [? []]; cbn in *; auto. depelim X. destruct p as [hd hv].
    unfold test_array_model, map_array_model in *; cbn in *. rtoProp. split; auto. solve_all.
Qed.

Lemma fix_ok_spec_beta args : forall body, fix_ok body -> forallb fix_ok args ->
  fix_ok (beta_body body args).
Proof.
  induction args as [|a args IH]; intros body hb ha; cbn; auto.
  move/andP: ha => [ha has].
  destruct body; try solve [rewrite fix_ok_mkApps; cbn in *; rtoProp; intuition auto].
  apply IH; auto. apply fix_ok_subst; cbn; [now rewrite ha|exact hb].
Qed.

Lemma isLambda_or_lazy_spec_aux b :
  isLambda b || isLazy b -> isLambda (spec_aux [] b) || isLazy (spec_aux [] b).
Proof. destruct b => //. Qed.

Lemma fix_ok_spec_aux t : forall args, fix_ok t -> forallb fix_ok args ->
  fix_ok (spec_aux args t).
Proof.
  induction t using term_forall_list_ind; intros sp hw ha.
  all: try solve [cbn [spec_aux map_subterms]; rewrite fix_ok_mkApps;
                  apply/andP; split; [|exact ha]; clear ha; cbn in *; rtoProp; solve_all].
  - (* tLambda *)
    cbn [spec_aux]. apply fix_ok_spec_beta; auto. cbn in *. now apply IHt.
  - (* tApp *)
    cbn [spec_aux]. cbn in hw. move/andP: hw => [h1 h2].
    apply IHt1 => //. cbn. rewrite ha andb_true_r. now apply IHt2.
  - (* tCase *)
    destruct p as [ind npar]. cbn [spec_aux]. cbn in hw. move/andP: hw => [hd hbrs].
    assert (hd' : fix_ok (spec_aux [] t)) by now apply IHt.
    assert (hbrs' : forallb (fun br => fix_ok br.2) (map (on_snd (spec_aux [])) l))
      by (clear -X hbrs; solve_all).
    assert (hc : fix_ok (tCase (ind, npar) (spec_aux [] t) (map (on_snd (spec_aux [])) l)))
      by (cbn; now rewrite hd' hbrs').
    rewrite fix_ok_mkApps. apply/andP; split; [|exact ha].
    destruct (spec_aux [] t) eqn:hdisc; try exact hc.
    destruct nth_error as [br|] eqn:hnth; try exact hc.
    destruct Nat.eqb; try exact hc.
    apply fix_ok_subst.
    + rewrite forallb_rev. cbn in hd'. now apply forallb_skipn.
    + eapply nth_error_forallb in hbrs'; tea. exact hbrs'.
  - (* tFix *)
    cbn [spec_aux map_subterms]. rewrite fix_ok_mkApps.
    apply/andP; split; [|exact ha]. clear ha. cbn in *. solve_all.
    move/andP: b => [b1 b2]. apply/andP; split; [now apply isLambda_or_lazy_spec_aux|auto].
  - (* tPrim *)
    cbn [spec_aux map_subterms]. rewrite fix_ok_mkApps.
    apply/andP; split; [|exact ha]. clear ha.
    destruct p as [? []]; cbn in *; auto. depelim X. destruct p as [hd hv].
    unfold test_array_model, map_array_model in *; cbn in *. rtoProp. split; auto. solve_all.
Qed.

Lemma isLambda_or_lazy_redirect Σ0 seen b :
  isLambda b || isLazy b -> isLambda (redirect Σ0 seen [] b) || isLazy (redirect Σ0 seen [] b).
Proof. destruct b => //. Qed.

Lemma fix_ok_redirect Σ0 seen t : forall sp, fix_ok t -> forallb fix_ok sp ->
  fix_ok (redirect Σ0 seen sp t).
Proof.
  induction t using term_forall_list_ind; intros sp hw ha.
  all: try solve [cbn [redirect_gen map_subterms]; rewrite fix_ok_mkApps;
                  apply/andP; split; [|exact ha]; clear ha; cbn in *; rtoProp; solve_all].
  - (* tApp *)
    cbn [redirect_gen]. cbn in hw. move/andP: hw => [h1 h2].
    apply IHt1 => //. cbn. rewrite ha andb_true_r. now apply IHt2.
  - (* tConst *)
    cbn [redirect_gen].
    destruct mk_key_gen as [[key rest]|] eqn:hk; [destruct lookup_spec as [fn|]|].
    all: rewrite fix_ok_mkApps; cbn; auto.
    eapply mk_key_rest; tea.
  - (* tCase *)
    cbn [redirect_gen map_subterms]. rewrite fix_ok_mkApps.
    apply/andP; split; [|exact ha]. clear ha. cbn in *. move/andP: hw => [h1 h2].
    apply/andP; split; [now apply IHt|]. solve_all.
  - (* tFix *)
    cbn [redirect_gen map_subterms]. rewrite fix_ok_mkApps.
    apply/andP; split; [|exact ha]. clear ha. cbn in *. solve_all.
    move/andP: b => [b1 b2]. apply/andP; split; [now apply isLambda_or_lazy_redirect|auto].
  - (* tPrim *)
    cbn [redirect_gen map_subterms]. rewrite fix_ok_mkApps.
    apply/andP; split; [|exact ha]. clear ha.
    destruct p as [? []]; cbn in *; auto. depelim X. destruct p as [hd hv].
    unfold test_array_model, map_array_model in *; cbn in *. rtoProp. split; auto. solve_all.
Qed.

From MetaRocq.Erasure Require Import ECSubst.

Lemma isLambda_or_lazy_csubst t k b :
  isLambda b || isLazy b -> isLambda (csubst t k b) || isLazy (csubst t k b).
Proof. destruct b => //. Qed.

Lemma fix_ok_csubst t k u : fix_ok t -> fix_ok u -> fix_ok (csubst t k u).
Proof.
  intros ht. induction u using term_forall_list_ind in k |- *; cbn; intros h; rtoProp; auto.
  - destruct Nat.compare; auto.
  - solve_all.
  - solve_all.
  - split; auto. solve_all.
  - solve_all. move/andP: b => [b1 b2]. apply/andP; split; [now apply isLambda_or_lazy_csubst|auto].
  - solve_all.
  - destruct p as [? []]; cbn in *; auto. depelim X. destruct p as [hd hv].
    unfold test_array_model, map_array_model in *; cbn in *. rtoProp. split; auto. solve_all.
Qed.

Lemma fix_ok_substl s t : forallb fix_ok s -> fix_ok t -> fix_ok (substl s t).
Proof.
  unfold substl. induction s in t |- *; cbn; auto. move/andP => [h1 h2] ht.
  apply IHs; auto. now apply fix_ok_csubst.
Qed.

Lemma fix_ok_fix_subst mfix idx : fix_ok (tFix mfix idx) -> forallb fix_ok (fix_subst mfix).
Proof.
  unfold fix_subst. intros h. induction #|mfix|; cbn; auto.
Qed.

Lemma fix_ok_cunfold_fix mfix idx n f :
  fix_ok (tFix mfix idx) -> cunfold_fix mfix idx = Some (n, f) -> fix_ok f.
Proof.
  unfold cunfold_fix. destruct nth_error eqn:e => //. intros h [= _ <-].
  apply fix_ok_substl; [exact (fix_ok_fix_subst mfix idx h)|].
  cbn in h. eapply nth_error_forallb in h; tea. cbn in h. now move/andP: h.
Qed.

Lemma fix_ok_strip_rec k n t : forall sp, fix_ok t -> forallb fix_ok sp ->
  fix_ok (strip_rec k n sp t).
Proof.
  induction t using term_forall_list_ind in n |- *; intros sp hw hsp; cbn [strip_rec].
  all: rewrite ?fix_ok_mkApps.
  2: { destruct Nat.eqb; rewrite fix_ok_mkApps //=; now apply forallb_skipn. }
  6: { cbn in hw; rtoProp. apply IHt1 => //. cbn. rewrite hsp andb_true_r. now apply IHt2. }
  all: rewrite hsp andb_true_r; clear hsp; cbn in *; rtoProp; try solve [solve_all].
  - split; auto. solve_all.
  - solve_all. move/andP: b => [b1 b2]. apply/andP; split; auto. destruct (dbody x) => //.
  - destruct p as [? []]; cbn in *; auto. depelim X. destruct p as [hd hv].
    unfold test_array_model, map_array_model in *; cbn in *. rtoProp. split; auto. solve_all.
Qed.

Lemma fix_ok_spec_static b ds T : spec_static b ds = Some T -> fix_ok b -> forallb fix_ok ds ->
  fix_ok T.
Proof.
  move/spec_static_inv => [nas [mfix [F' [-> [hc [hsf [hlt ->]]]]]]].
  rewrite !fix_ok_lams !fix_ok_mkApps. move/andP => [hf _] hds.
  apply/andP; split; [|clear; generalize (#|nas| - #|ds|); induction n => //].
  move/static_fix_inv: hsf => [d [inner [hm [_ [hk [hr [hcl [hv [hl [hlam [hs ->]]]]]]]]]]].
  subst mfix. cbn in hf |- *. rewrite andb_true_r in hf. rewrite andb_true_r.
  move/andP: hf => [_ hf].
  apply lam_body_lams in hl as (nas' & hnas & hb). rewrite hb fix_ok_lams in hf.
  apply/andP; split; [destruct inner => //|].
  apply fix_ok_strip_rec => //. apply fix_ok_subst => //. now rewrite forallb_rev.
Qed.

Lemma fix_ok_spec_body_dflt b ds : fix_ok b -> forallb fix_ok ds -> fix_ok (spec_body_dflt b ds).
Proof.
  intros hb hds. unfold spec_body_dflt, specialize_instances.
  destruct b; try (apply fix_ok_spec_aux => //; now apply fix_ok_spec_beta).
  destruct cunfold_fix as [[n f]|] eqn:hc; apply fix_ok_spec_aux => //.
  - apply fix_ok_spec_beta => //. eapply fix_ok_cunfold_fix; tea.
  - now rewrite fix_ok_mkApps hb hds.
Qed.

Lemma fix_ok_spec_body b ds : fix_ok b -> forallb fix_ok ds -> fix_ok (spec_body b ds).
Proof.
  intros hb hds. unfold spec_body. destruct spec_static as [T|] eqn:hs.
  - apply fix_ok_spec_aux => //. eapply fix_ok_spec_static; tea.
  - now apply fix_ok_spec_body_dflt.
Qed.


Lemma All_F2 {A} (P : A -> Type) (R : A -> A -> Prop) g l :
  All P l -> (forall x, P x -> R x (g x)) -> Forall2 R l (map g l).
Proof. induction 1; cbn; constructor; auto. Qed.

Lemma fix_shape_map f mf : (forall t, isLazy t -> isLazy (f t)) ->
  forallb (fun d => isLambda (dbody d) || isLazy (dbody d)) mf ->
  fix_shape mf (map (map_def f) mf).
Proof.
  intros hf. induction mf as [|[na bd ra] mf IH]; cbn; intros h; constructor; rtoProp.
  - cbn. split; auto.
  - now apply IH.
Qed.

Lemma fix_shape_flag {efl : EEnvFlags} mf :
  forallb (fun d => isLambda (dbody d) || has_tLazy_Force && isLazy (dbody d)) mf ->
  forallb (fun d => isLambda (dbody d) || isLazy (dbody d)) mf.
Proof.
  apply forallb_impl. intros x _ hx. move/orP: hx => [->|/andP [_ ->]] //. apply orb_true_r.
Qed.

Lemma All_F2_cond {A} (P : A -> Type) (Q : A -> bool) (R : A -> A -> Prop) g l :
  All P l -> forallb Q l -> (forall x, P x -> Q x -> R x (g x)) -> Forall2 R l (map g l).
Proof.
  induction 1; cbn; [constructor|]. move/andP => [h1 h2] h. constructor; auto.
Qed.

Section Static.
  Context (Σa Σb : global_declarations).
  Notation G := (G Σa Σb).

  Lemma G_spec_beta args args' :
    Forall2 G args args' -> forall g g', G g g' -> G (mkApps g args) (beta_body g' args').
  Proof.
    induction 1; intros g g' Hg; cbn; auto.
    destruct g'; try (apply G_mkApps; [apply G_s; constructor; auto| auto]; fail).
    apply IHForall2. apply G_s. eapply Gs_beta; eauto.
  Qed.

  Lemma fix_shape_spec mf :
    forallb (fun d => isLambda (dbody d) || isLazy (dbody d)) mf ->
    fix_shape mf (map (map_def (spec_aux [])) mf).
  Proof. apply fix_shape_map. now intros []. Qed.

  Lemma G_spec_aux t :
    forall args args', fix_ok t -> Forall2 G args args' -> G (mkApps t args) (spec_aux args' t).
  Proof.
    induction t using term_forall_list_ind; intros sp sp' Hok Ha;
      cbn [spec_aux map_subterms]; simpl fix_ok in Hok; rtoProp.
    all: try (pose proof (fun h => IHt [] [] h (Forall2_nil _)) as IH0; cbn in IH0).
    all: try (pose proof (fun h => IHt1 [] [] h (Forall2_nil _)) as IH1; cbn in IH1).
    all: try (pose proof (fun h => IHt2 [] [] h (Forall2_nil _)) as IH2; cbn in IH2).
    all: try (apply G_mkApps; [apply G_s; constructor; eauto|exact Ha]; fail).
    - apply G_mkApps; [apply G_s; constructor|exact Ha].
      eapply All_F2_cond; tea. cbn. intros x Hx hx. apply (Hx [] []); auto.
    - apply G_spec_beta; auto. apply G_s; constructor. apply (IHt [] []); auto.
    - apply (IHt1 (t2 :: sp) (spec_aux [] t2 :: sp')); [assumption|constructor; auto].
    - apply G_mkApps; [apply G_s; constructor|exact Ha].
      eapply All_F2_cond; tea. cbn. intros x Hx hx. apply (Hx [] []); auto.
    - destruct p as [ind npar].
      assert (Hd : G t (spec_aux [] t)) by (apply (IHt [] []); auto).
      assert (Hb : brs_rel G l (map (on_snd (spec_aux [])) l)).
      { eapply All_F2_cond; tea. cbn. intros x Hx hx. split; auto. apply (Hx [] []); auto. }
      apply G_mkApps; [|exact Ha].
      destruct (spec_aux [] t); try (apply G_s; constructor; auto; fail).
      destruct nth_error eqn:hn; try (apply G_s; constructor; auto; fail).
      destruct (Nat.eqb _ _) eqn:he; [apply Nat.eqb_eq in he|]; try (apply G_s; constructor; auto; fail).
      apply G_s. eapply Gs_iota; eauto.
    - apply G_mkApps; [apply G_s; constructor|exact Ha].
      + eapply All_F2_cond; tea. cbn. intros x Hx hx. rtoProp. repeat split; auto. apply (Hx [] []); auto.
      + apply fix_shape_spec. eapply forallb_impl; [|exact Hok]. intros x _ h. now move/andP: h => [h _].
    - apply G_mkApps; [apply G_s; constructor|exact Ha].
      eapply All_F2_cond; tea. cbn. intros x Hx hx. repeat split; auto. apply (Hx [] []); auto.
    - apply G_mkApps; [|exact Ha].
      destruct p as [? []]; try (apply G_s; constructor; fail). depelim X. destruct p as [Hd Hv].
      destruct a; cbn in *. unfold test_array_model in Hok; cbn in Hok. rtoProp. apply G_s; constructor.
      + apply (Hd [] []); auto.
      + eapply All_F2_cond; tea. cbn. intros y Hy hy. apply (Hy [] []); auto.
  Qed.

  Lemma G_specialize t : fix_ok t -> G t (specialize_instances t).
  Proof. intros h. apply (G_spec_aux t [] []); auto. Qed.

End Static.


Lemma eqb_key_eq k1 k2 : eqb_key k1 k2 -> k1 = k2.
Proof.
  destruct k1 as [n1 l1], k2 as [n2 l2]; unfold eqb_key; cbn. move/andP => [h1 h2].
  f_equal; [now destruct (eqb_spec n1 n2)|now apply list_eqb_eq].
Qed.

Lemma lookup_spec_In_key seen k fn : lookup_spec seen k = Some fn -> In (k, fn) seen.
Proof.
  unfold lookup_spec. destruct find as [[k' fn']|] eqn:hf => //. intros [= <-].
  apply find_some in hf as [hin he]. cbn in he. apply eqb_key_eq in he. now subst.
Qed.

Lemma mkApps_eq_nonapp t sp u : ~~ isApp u -> mkApps t sp = u -> sp = [] /\ t = u.
Proof.
  destruct sp using rev_case; cbn; auto. rewrite mkApps_app. cbn. intros h <-. discriminate h.
Qed.

Lemma redirect_const_inv Σ seen c : ~ In c (map snd seen) ->
  forall t sp, redirect Σ seen sp t = tConst c -> sp = [] /\ t = tConst c.
Proof.
  intros hc. induction t using term_forall_list_ind; intros sp; cbn [redirect_gen map_subterms];
    try (intros h; apply mkApps_eq_nonapp in h as [-> h] => //; fail).
  - intros h. apply IHt1 in h as [h _]. discriminate.
  - destruct mk_key_gen as [[key rest]|]; [destruct lookup_spec eqn:hl|]; intros h;
      apply mkApps_eq_nonapp in h as [-> h] => //.
    noconf h. apply lookup_spec_In in hl. contradiction.
Qed.

Lemma prefix_elt_closed Σ t r : prefix_elt Σ t = Some r -> closedn 0 t.
Proof.
  unfold prefix_elt_gen. destruct dict_value_gen eqn:hd.
  - intros _. now apply dict_value_app, dict_app_closed in hd as [hd _].
  - now destruct t.
Qed.

Lemma dict_arg_prefix_elt Σ t d : dict_arg Σ t = Some d -> exists isd, prefix_elt Σ t = Some (isd, d).
Proof.
  unfold prefix_elt_gen. intros h.
  destruct t; cbn [dict_arg_gen] in h; try (rewrite h; now eexists).
  noconf h. now eexists.
Qed.

Lemma dict_app_mkApps Σ hd l : forall args d,
  dict_app Σ args (mkApps hd l) = Some d ->
  exists ds, Forall2 (fun a d => exists isd, prefix_elt Σ a = Some (isd, d)) l ds /\
    dict_app Σ (ds ++ args) hd = Some d.
Proof.
  induction l as [|x l IH] using rev_ind; intros args d.
  - intros h. now exists [].
  - rewrite mkApps_app. cbn [mkApps]. rewrite dict_app_tApp.
    destruct (dict_arg Σ x) as [x'|] eqn:hx => // h.
    destruct (IH _ _ h) as [ds [h1 h2]]. exists (ds ++ [x']). split.
    + apply Forall2_app => //. constructor; [now apply dict_arg_prefix_elt|constructor].
    + now rewrite -app_assoc.
Qed.

Lemma split_dicts_spec Σ sp :
  exists pre, sp = pre ++ (split_dicts Σ sp).2 /\
    Forall2 (fun a d => exists isd, prefix_elt Σ a = Some (isd, d)) pre (split_dicts Σ sp).1.2.
Proof.
  induction sp as [|a sp IH]; cbn.
  - exists []; split; auto.
  - destruct (prefix_elt Σ a) as [[isd v]|] eqn:hp.
    + destruct IH as [pre [h1 h2]]. destruct (split_dicts Σ sp) as [[d' ds] rr]. cbn in *.
      exists (a :: pre). split; [cbn; f_equal; exact h1|constructor; eauto].
    + exists []. split; auto.
Qed.

Lemma forallb_map_inv {A} (P : A -> Type) (q q' : A -> bool) g l :
  All P l -> (forall x, P x -> q' (g x) -> q x) -> forallb q' (map g l) -> forallb q l.
Proof.
  induction 1; cbn; auto. intros h. move/andP => [h1 h2]. apply/andP; split; auto.
Qed.

Lemma redirect_closed_inv Σ seen t :
  forall k sp sp', Forall2 (fun a a' => closedn k a' -> closedn k a) sp sp' ->
  closedn k (redirect Σ seen sp' t) -> closedn k (mkApps t sp).
Proof.
  assert (hsp : forall k sp sp', Forall2 (fun a a' => closedn k a' -> closedn k a) sp sp' ->
            forallb (closedn k) sp' -> forallb (closedn k) sp).
  { induction 1; cbn; auto. move/andP => [h1 h2]. apply/andP; split; auto. }
  induction t using term_forall_list_ind; intros k sp sp' Hsp; cbn [redirect_gen map_subterms].
  all: try (pose proof (fun k => IHt k [] [] (Forall2_nil _)) as IH0; cbn in IH0).
  all: try (pose proof (fun k => IHt1 k [] [] (Forall2_nil _)) as IH1; cbn in IH1).
  all: try (pose proof (fun k => IHt2 k [] [] (Forall2_nil _)) as IH2; cbn in IH2).
  7:{ (* tApp *) intros h. apply (IHt1 k (t2 :: sp)) in h; auto. }
  7:{ (* tConst *)
      destruct mk_key_gen as [[key rest]|] eqn:hk; [destruct lookup_spec eqn:hl|];
      rewrite !closedn_mkApps; cbn; try (now apply hsp).
      intros h. eapply hsp; tea.
      unfold mk_key_gen in hk. destruct callee_body_gen => //. destruct dict_value_gen => //.
      destruct (split_dicts_spec Σ sp') as [pre [h1 h2]].
      destruct (split_dicts Σ sp') as [[d ds] rr]. destruct d => //. noconf hk. cbn in *.
      rewrite h1 forallb_app h andb_true_r.
      clear -h2. induction h2; cbn; auto. destruct H as [isd H].
      apply prefix_elt_closed in H. rewrite IHh2 andb_true_r.
      eapply closed_upwards; tea. lia. }
  all: rewrite !closedn_mkApps; move/andP => [hh hs]; apply/andP; split; [|now eapply hsp].
  all: clear hs Hsp; cbn in hh |- *; rewrite ?length_map in hh; rtoProp; intuition eauto.
  all: try (match goal with X : All _ ?l, h : is_true (forallb _ (map _ ?l)) |- _ =>
         revert h; apply forallb_map_inv with (1 := X); cbn; intros x Hx;
         (try unfold test_def); cbn; apply (Hx _ [] [] (Forall2_nil _)) end).
  destruct p as [? []]; cbn in *; auto. depelim X. destruct p as [Hd Hv].
  destruct a; cbn in *. unfold test_array_model in *; cbn in *.
  move/andP: hh => [h1 h2]. apply/andP; split; [now apply (Hd _ [] [] (Forall2_nil _))|].
  revert h2; apply forallb_map_inv with (1 := Hv); cbn; intros y Hy.
  apply (Hy _ [] [] (Forall2_nil _)).
Qed.

Lemma Forall_F2 {A} (P : A -> Prop) (R : A -> A -> Prop) g l :
  Forall P l -> (forall x, P x -> R x (g x)) -> Forall2 R l (map g l).
Proof. induction 1; cbn; constructor; auto. Qed.


Section Redirect.
  Context {efl : EEnvFlags}.
  Context (Σ Σs : global_declarations) (seen : list (dkey × kername)).
  Context (Σa Σb : global_declarations).
  Notation G := (G Σa Σb).
  Notation rd := (redirect Σ seen []).

  Hypothesis Hseen : forall k fn, In (k, fn) seen ->
    lookup_env Σ fn = None /\
    exists decl, declared_constant Σb fn decl /\ cst_body decl = Some (mkApps (tConst k.1) k.2).
  Hypothesis Hraw : forall c d, lookup_env Σs c = Some d ->
    lookup_env Σ c = Some d /\ lookup_env Σa c = Some d.
  Hypothesis Hokenv : fix_ok_env Σa.
  Hypothesis Hclenv : closed_env Σa.

  (** The dictionary found in the redirected [a], if any, is related to [a]. *)
  Definition Dg (a : term) : Prop := forall d, dict_value Σ (rd a) = Some d -> G a d.

  Lemma G_prefix_elt k a isd d :
    wellformed Σs k a -> G a (rd a) -> Dg a -> prefix_elt Σ (rd a) = Some (isd, d) ->
    G a d /\ closedn 0 a.
  Proof.
    intros hw hG hD hp. split.
    2:{ apply prefix_elt_closed in hp.
        apply (redirect_closed_inv Σ seen a 0 [] [] (Forall2_nil _) hp). }
    unfold prefix_elt_gen in hp. destruct (dict_value Σ (rd a)) as [d0|] eqn:hd.
    - noconf hp. now apply hD.
    - destruct (rd a) eqn:ha => //. now noconf hp.
  Qed.

  Lemma G_prefix sp1 : forall k ds,
    Forall (fun a => wellformed Σs k a /\ G a (rd a) /\ Dg a) sp1 ->
    Forall2 (fun a d => exists isd, prefix_elt Σ a = Some (isd, d)) (map rd sp1) ds ->
    Forall2 G sp1 ds /\ forallb (closedn 0) sp1.
  Proof.
    induction sp1; intros k ds hf h2; cbn in h2.
    - inversion h2; subst. split; auto.
    - inversion h2 as [|? ? ? ? [isd hp] h2']; subst.
      inversion hf as [|? ? [hw [hg hD]] hf']; subst.
      destruct (G_prefix_elt _ _ _ _ hw hg hD hp) as [h1 hc].
      destruct (IHsp1 _ _ hf' h2') as [h3 h4]. split; [constructor; auto|].
      cbn. now rewrite hc h4.
  Qed.

  (** An instance constant applied to dictionaries unfolds and beta-reduces to the
      dictionary [dict_app] computes. *)
  Lemma G_dict_const k nm sp ds d :
    wellformed Σs k (tConst nm) -> Forall2 G sp ds ->
    dict_app Σ ds (tConst nm) = Some d -> G (mkApps (tConst nm) sp) d.
  Proof.
    intros hw hg. cbn [dict_app_gen].
    destruct (lookup_constant Σ nm) as [cb|] eqn:hl => //.
    destruct (cst_body cb) as [b|] eqn:hb => //.
    destruct dict_body_gen => //. destruct closedn => //. intros [= <-].
    simpl in hw. move/andP: hw => [_ hw].
    unfold lookup_constant in hw, hl.
    destruct (lookup_env Σs nm) as [dd|] eqn:hls => //.
    apply Hraw in hls as [h1 h2]. rewrite h1 in hl. destruct dd => //. noconf hl.
    assert (hcb : closedn 0 b).
    { pose proof (lookup_env_closed Hclenv h2) as hc. cbn in hc. now rewrite hb in hc. }
    apply (G_spec_beta Σa Σb) => //.
    apply G_s. eapply Gs_unfold; [exact h2|exact hb|exact hcb|].
    apply G_refl. eapply fix_ok_env_lookup; [exact Hokenv|exact h2|exact hb].
  Qed.

  Lemma dict_app_spec_const seen' fn args d :
    In fn (map snd seen') -> (forall (k : dkey) fn, In (k, fn) seen' -> lookup_env Σ fn = None) ->
    dict_app Σ args (tConst fn) = Some d -> False.
  Proof.
    intros hin hs. apply in_map_iff in hin as [[key fn'] [<- hin]].
    apply hs in hin. cbn [dict_app_gen]. unfold lookup_constant. cbn in hin. now rewrite hin.
  Qed.

  Lemma G_redirect t : forall k sp, wellformed Σs k t ->
    Forall (fun a => wellformed Σs k a /\ G a (rd a) /\ Dg a) sp ->
    G (mkApps t sp) (redirect Σ seen (map rd sp) t) /\
    (forall d, dict_value Σ (redirect Σ seen (map rd sp) t) = Some d -> G (mkApps t sp) d).
  Proof.
    assert (hsp : forall k sp, Forall (fun a => wellformed Σs k a /\ G a (rd a) /\ Dg a) sp ->
              Forall2 G sp (map rd sp)).
    { intros k sp h. eapply Forall_F2; tea. now intros x [_ [h' _]]. }
    induction t using term_forall_list_ind; intros k sp hw Hsp; cbn [redirect_gen map_subterms].
    all: try (pose proof (fun k h => proj1 (IHt k [] h (Forall_nil _))) as IH0; cbn in IH0).
    all: try (pose proof (fun k h => proj1 (IHt1 k [] h (Forall_nil _))) as IH1; cbn in IH1).
    all: try (pose proof (fun k h => proj1 (IHt2 k [] h (Forall_nil _))) as IH2; cbn in IH2).
    7:{ (* tApp *) simpl in hw. move/andP: hw => [/andP [happ h1] h2].
        apply (IHt1 k (t2 :: sp)); [exact h1|]. constructor; [|exact Hsp].
        split; [exact h2|split; [exact (IH2 k h2)|]].
        exact (proj2 (IHt2 k [] h2 (Forall_nil _))). }
    7:{ (* tConst *)
        assert (hdict : forall d, dict_value Σ (mkApps (tConst s) (map rd sp)) = Some d ->
                          G (mkApps (tConst s) sp) d).
        { intros d hd. apply dict_value_app, dict_app_mkApps in hd as (ds & h1 & h2).
          rewrite app_nil_r in h2. destruct (G_prefix _ _ _ Hsp h1) as [hg _].
          eapply G_dict_const; tea. }
        destruct mk_key_gen as [[key rest]|] eqn:hk; [destruct lookup_spec eqn:hl|];
          try (split; [apply G_mkApps; [now apply G_refl|now eapply hsp]|exact hdict]).
        split.
        2:{ intros d hd. exfalso. apply dict_value_app, dict_app_mkApps in hd as (ds & _ & hd).
            eapply dict_app_spec_const; [|exact (fun k fn h => proj1 (Hseen k fn h))|exact hd].
            now eapply lookup_spec_In. }
        unfold mk_key_gen in hk. destruct callee_body_gen => //. destruct dict_value_gen => //.
        destruct (split_dicts_spec Σ (map rd sp)) as [pre [h1 h2]].
        destruct (split_dicts Σ (map rd sp)) as [[d ds] rr]. destruct d => //. noconf hk.
        cbn in h1, h2.
        apply map_eq_app in h1 as (sp1 & sp2 & -> & <- & <-).
        apply Forall_app in Hsp as [Hsp1 Hsp2].
        destruct (G_prefix _ _ _ Hsp1 h2) as [hg hc].
        rewrite mkApps_app. apply G_mkApps; [|now eapply hsp].
        apply lookup_spec_In_key in hl. destruct (Hseen _ _ hl) as [hfr [decl [hd hb]]].
        eapply G_fold; [exact hd|exact hb| |].
        - rewrite closedn_mkApps. cbn. exact hc.
        - apply G_mkApps; [now apply G_refl|exact hg]. }
    7:{ (* tConstruct *)
        assert (HG : G (mkApps (tConstruct i n args) sp)
                       (mkApps (tConstruct i n (map rd args)) (map rd sp))).
        { apply G_mkApps; [|now eapply hsp]. clear Hsp hsp. simpl in hw; rtoProp.
          assert (ha : forallb (wellformed Σs k) args).
          { destruct cstr_as_blocks; [now move/andP: H0 => [_ h]|now destruct args]. }
          apply G_s; constructor. eapply All_F2_cond; [exact X|exact ha|].
          cbn; intros x Hx hx. exact (proj1 (Hx k [] hx (Forall_nil _))). }
        split; [exact HG|]. intros d hd.
        apply dict_value_app, dict_app_mkApps in hd as (ds & h1 & h2). rewrite app_nil_r in h2.
        destruct ds; cbn [dict_app_gen] in h2 => //.
        apply Forall2_length in h1. rewrite length_map in h1. destruct sp => //.
        cbn in HG |- *. destruct (_ && _) => //. now noconf h2. }
    all: split; [|intros d hd; exfalso; apply dict_value_app, dict_app_mkApps in hd as (? & _ & hd);
                  cbn in hd; try discriminate].
    all: try (apply G_mkApps; [|now eapply hsp]).
    all: clear Hsp hsp; simpl in hw; rtoProp.
    all: try (apply G_s; constructor; eauto; fail).
    - apply G_s; constructor. eapply All_F2_cond; [exact X|exact H0|].
      cbn; intros x Hx hx. exact (proj1 (Hx k [] hx (Forall_nil _))).
    - apply G_s; constructor; [exact (IH0 k H2)|].
      eapply All_F2_cond; [exact X|exact H1|].
      cbn; intros x Hx hx. split; auto. exact (proj1 (Hx _ [] hx (Forall_nil _))).
    - unfold wf_fix_gen in H0. move/andP: H0 => [_ h].
      apply G_s; constructor.
      + eapply All_F2_cond; [exact X|exact h|].
        cbn; intros x Hx hx. repeat split; auto. exact (proj1 (Hx _ [] hx (Forall_nil _))).
      + apply fix_shape_map; [now intros []|]. now apply fix_shape_flag.
    - unfold wf_fix_gen in H0. move/andP: H0 => [_ h].
      apply G_s; constructor. eapply All_F2_cond; [exact X|exact h|].
      cbn; intros x Hx hx. repeat split; auto. exact (proj1 (Hx _ [] hx (Forall_nil _))).
    - destruct p as [? []]; try (apply G_s; constructor; fail).
      depelim X. destruct p as [Hd Hv]. destruct a; cbn in *.
      unfold test_array_model in H0; cbn in H0. move/andP: H0 => [h1 h2].
      apply G_s; constructor; [exact (proj1 (Hd k [] h1 (Forall_nil _)))|].
      eapply All_F2_cond; [exact Hv|exact h2|].
      cbn; intros y Hy hy. exact (proj1 (Hy k [] hy (Forall_nil _))).
  Qed.

  Lemma G_redirect0 k t : wellformed Σs k t -> G t (rd t).
  Proof. intros h. exact (proj1 (G_redirect t k [] h (Forall_nil _))). Qed.

End Redirect.


Notation cdecl b := (ConstantDecl {| cst_body := Some b |}).

Definition wrapper (k : dkey) : term := mkApps (tConst k.1) k.2.

Definition spec_head (b : term) : term :=
  match b with
  | tFix mfix idx =>
      match cunfold_fix mfix idx with Some (_, f) => f | None => b end
  | _ => b
  end.

Lemma spec_body_head b ds :
  spec_body_dflt b ds = specialize_instances (beta_body (spec_head b) ds).
Proof.
  unfold spec_body_dflt. destruct b; cbn; auto. destruct cunfold_fix as [[]|]; auto.
  now destruct ds.
Qed.

Lemma fix_ok_spec_head b : fix_ok b -> fix_ok (spec_head b).
Proof.
  destruct b; cbn; auto. destruct cunfold_fix as [[n f]|] eqn:hc; auto.
  intros h. now eapply fix_ok_cunfold_fix.
Qed.

Lemma G_spec_head Σa Σb nm cb b ds :
  declared_constant Σa nm cb -> cst_body cb = Some b -> closedn 0 b ->
  fix_ok b -> forallb fix_ok ds -> ds <> [] ->
  G Σa Σb (mkApps (tConst nm) ds) (mkApps (spec_head b) ds).
Proof.
  intros hd hb hc hok hds hne.
  assert (hu : G Σa Σb (tConst nm) b).
  { apply G_s. eapply Gs_unfold; tea. now apply G_refl. }
  destruct b; try (apply G_mkApps; [exact hu|now apply Forall2_G_refl]).
  cbn. destruct cunfold_fix as [[n f]|] eqn:hcu;
    [|apply G_mkApps; [exact hu|now apply Forall2_G_refl]].
  destruct ds as [|d ds] => //. cbn in hds |- *. move/andP: hds => [hd1 hds].
  apply G_mkApps; [|now apply Forall2_G_refl].
  apply G_s. eapply Gs_fix_unfold; [exact hu|exact hc|exact hcu|now apply G_refl].
Qed.

Lemma lookup_env_app_None (pre E : global_declarations) kn :
  lookup_env pre kn = None -> lookup_env (pre ++ E) kn = lookup_env E kn.
Proof.
  induction pre as [|[c d] pre IH]; cbn; auto. destruct (eqb_spec kn c) => //.
Qed.

Lemma lookup_mid pre (E : global_declarations) kn d c :
  lookup_env pre c = None -> c <> kn ->
  lookup_env (pre ++ (kn, d) :: E) c = lookup_env E c.
Proof.
  intros h hne. rewrite lookup_env_app_None //. cbn. destruct (eqb_spec c kn) => //.
Qed.

Lemma gstages_closed p p' : gstages p p' -> closed_env p.1 -> closed_env p'.1.
Proof. induction 1; auto. intros _. apply IHgstages. now destruct H. Qed.

Lemma body_stage pre lo kn B B' t :
  closed_env (pre ++ (kn, cdecl B) :: lo) -> fix_ok_env (pre ++ (kn, cdecl B) :: lo) ->
  closedn 0 t -> fix_ok t -> fix_ok B' ->
  G (pre ++ (kn, cdecl B) :: lo) (pre ++ (kn, cdecl B') :: lo) B B' ->
  gstage (pre ++ (kn, cdecl B) :: lo, t) (pre ++ (kn, cdecl B') :: lo, t) /\
  closed_env (pre ++ (kn, cdecl B') :: lo) /\ fix_ok_env (pre ++ (kn, cdecl B') :: lo).
Proof.
  intros h1 hf h2 ht hB' h3. pose proof (gstage_one pre lo kn B B' t h1 hf h2 ht h3) as hs.
  split; auto. split; [now destruct hs|].
  rewrite !fix_ok_env_app in hf |- *. move/andP: hf => [h4 h5]. rewrite h4 /=.
  cbn in h5 |- *. move/andP: h5 => [_ h5]. apply/andP; split; [exact hB'|exact h5].
Qed.

Lemma gstage_term Σ0 t t' :
  closed_env Σ0 -> fix_ok_env Σ0 -> closedn 0 t -> G Σ0 Σ0 t t' -> gstage (Σ0, t) (Σ0, t').
Proof.
  intros h1 hf h2 h3. split; cbn; auto.
  intros c decl b hd hb. exists decl, b. repeat split; auto. apply G_refl.
  eapply fix_ok_env_lookup; tea.
Qed.

(** ** The stage of the static argument transformation *)

Lemma beta_body_lams nas X ds : #|ds| < #|nas| ->
  beta_body (lams nas X) ds = lams (skipn #|ds| nas) (subst (List.rev ds) (#|nas| - #|ds|) X).
Proof.
  induction ds as [|d ds IH] in nas, X |- *; intros hlt.
  - cbn. rewrite subst_empty skipn_0. reflexivity.
  - destruct nas as [|na nas]; cbn in hlt; [lia|]. cbn [lams fold_right beta_body].
    change (fold_right tLambda X nas) with (lams nas X).
    rewrite /subst1 subst_lams Nat.add_0_r IH; [lia|]. cbn [List.rev length skipn].
    f_equal. rewrite subst_app_simpl. cbn. f_equal. rewrite List.length_rev. f_equal. lia.
Qed.

Lemma subst_rels_down_closed ds s' m : forallb (closedn 0) ds ->
  map (subst (List.rev ds ++ s') m) (rels_down (#|ds| + m)) = ds ++ rels_down m.
Proof.
  induction ds as [|d ds IH] in s' |- *; cbn; intros hc.
  - apply subst_rels_down. lia.
  - move/andP: hc => [hd hds]. rewrite -app_assoc. cbn. rewrite IH //. f_equal.
    destruct (Nat.leb_spec m (#|ds| + m)); [|lia].
    rewrite nth_error_app2 List.length_rev; [lia|]. replace (#|ds| + m - m - #|ds|) with 0 by lia.
    cbn. now rewrite lift_closed.
Qed.

Lemma G_lams Σa Σb nas t t' : G Σa Σb t t' -> G Σa Σb (lams nas t) (lams nas t').
Proof. induction nas; cbn; auto. intros h. apply G_s. constructor. now apply IHnas. Qed.

Lemma fix_ok_rels_down n : forallb fix_ok (rels_down n).
Proof. induction n; cbn; auto. Qed.

(** The constant applied to its dictionaries, beta-reduced, against its specialization
    by [spec_static]: [Gs_sat] under the lambdas of the arguments left. *)
Lemma G_sat_stage {efl : EEnvFlags} Σs Σa Σb nas mfix F' ds :
  cstr_as_blocks -> extends Σs Σa -> forallb (wellformed Σs 0) ds ->
  static_fix mfix 0 ds = Some F' -> closedn 0 (tFix mfix 0) -> fix_ok (tFix mfix 0) ->
  #|ds| < #|nas| ->
  G Σa Σb (beta_body (lams nas (mkApps (tFix mfix 0) (rels_down #|nas|))) ds)
    (lams (skipn #|ds| nas) (mkApps F' (rels_down (#|nas| - #|ds|)))).
Proof.
  intros hbl hext hwd hsf hc hok hlt.
  move/static_fix_inv: (hsf) => [? [? [_ [_ [_ [_ [hcl [hv _]]]]]]]].
  rewrite beta_body_lams //. apply G_lams.
  set (m := #|nas| - #|ds|). replace #|nas| with (#|ds| + m) by lia.
  rewrite subst_mkApps (subst_closed _ m _ (closed_upwards m hc ltac:(lia))).
  have := subst_rels_down_closed ds [] m hcl. rewrite app_nil_r => ->.
  have hm : 0 < m by (subst m; lia). clearbody m.
  destruct m as [|m]; [lia|]. cbn [rels_down]. rewrite mkApps_app /=.
  apply G_mkApps; [|apply Forall2_G_refl, fix_ok_rels_down].
  apply G_s. eapply Gs_sat; tea.
  - solve_all. now eapply wellformed_fix_ok.
  - solve_all. eapply eval_syn_value; tea.
  - now apply G_refl.
Qed.

Section Chain.
  Context {efl : EEnvFlags} {hasapp : has_tApp} {hblocks : cstr_as_blocks}.
  Context (Σ : global_declarations).

  Record chain_inv (Σs : global_declarations) (seen : list (dkey × kername))
    (env ienv : global_declarations) : Prop :=
    { ci_inv : spec_inv Σ Σs seen env;
      ci_raw : forall c d, lookup_env Σs c = Some d -> lookup_env ienv c = Some d;
      ci_seen : forall k fn, In (k, fn) seen ->
          lookup_env ienv fn = Some (cdecl (wrapper k));
      ci_names : forall kn d, lookup_env ienv kn = Some d ->
          lookup_env Σs kn = Some d \/ In kn (map snd seen);
      ci_closed : closed_env ienv;
      ci_fixok : fix_ok_env ienv;
      ci_chain : forall pre t, closedn 0 t -> fix_ok t -> closed_env pre -> fix_ok_env pre ->
          (forall kn, isSome (lookup_env ienv kn) -> lookup_env pre kn = None) ->
          gstages (pre ++ ienv, t) (pre ++ env, t) }.

  Lemma chain_tail Σs seen env ienv kn d pre t :
    chain_inv Σs seen env ienv -> lookup_env ienv kn = None -> closedn 0 t -> fix_ok t ->
    closed_env (pre ++ (kn, d) :: ienv) -> fix_ok_env (pre ++ (kn, d) :: ienv) ->
    (forall c, c = kn \/ isSome (lookup_env ienv c) -> lookup_env pre c = None) ->
    gstages (pre ++ (kn, d) :: ienv, t) (pre ++ (kn, d) :: env, t).
  Proof.
    intros hi hfr hc hct hcl hfo hdisj.
    replace (pre ++ (kn, d) :: ienv) with ((pre ++ [(kn, d)]) ++ ienv) in *
      by now rewrite -app_assoc.
    replace (pre ++ (kn, d) :: env) with ((pre ++ [(kn, d)]) ++ env)
      by now rewrite -app_assoc.
    apply (ci_chain _ _ _ _ hi); auto.
    - rewrite closed_env_app in hcl. now move/andP: hcl => [h1 _].
    - rewrite fix_ok_env_app in hfo. now move/andP: hfo => [h1 _].
    - intros c hs. rewrite lookup_env_app_None; [apply hdisj; now right|].
      cbn. destruct (eqb_spec c kn) as [->|] => //. now rewrite hfr in hs.
  Qed.

  Lemma chain_add Σs seen env ienv k fn b :
    wf_glob Σs -> extends Σs Σ -> chain_inv Σs seen env ienv ->
    lookup_env Σ fn = None -> ~ In fn (map snd seen) -> good_key Σ Σs k ->
    callee_body Σ k.1 = Some b ->
    chain_inv Σs ((k, fn) :: seen)
      ((fn, cdecl (specialize_instances (redirect Σ seen [] (spec_body b k.2)))) :: env)
      ((fn, cdecl (wrapper k)) :: ienv).
  Proof.
    intros hwfs hext hi hfn hnin [hd [hb [hne hnm]]] hcb.
    specialize (hb _ hcb).
    pose proof hi as [hinv hraw hseenI hnames hcl hfo hch].
    pose proof hinv as [_ _ hseen _].
    assert (hfr : lookup_env ienv fn = None).
    { destruct (lookup_env ienv fn) eqn:hl => //.
      destruct (hnames _ _ hl) as [h|h] => //. apply hext in h. congruence. }
    assert (hW : closedn 0 (wrapper k)).
    { unfold wrapper. rewrite closedn_mkApps /=. solve_all. now eapply wellformed_closed. }
    assert (hX : wellformed Σs 0 (spec_body b k.2))
      by now apply (wf_spec_body (hasapp := hasapp)).
    assert (hokb : fix_ok b) by now eapply wellformed_fix_ok.
    assert (hokd : forallb fix_ok k.2) by (solve_all; now eapply wellformed_fix_ok).
    assert (hokW : fix_ok (wrapper k)) by (unfold wrapper; now rewrite fix_ok_mkApps).
    assert (hok3 : fix_ok (spec_body b k.2)) by now eapply wellformed_fix_ok.
    assert (hok4 : fix_ok (redirect Σ seen [] (spec_body b k.2)))
      by now apply fix_ok_redirect.
    split.
    - apply (spec_inv_add (hasapp := hasapp)); auto.
    - intros c d hl. cbn. destruct (eqb_spec c fn) as [->|]; [apply hext in hl; congruence|].
      now apply hraw.
    - intros k' fn' [[= <- <-]|hin]; cbn; [now rewrite eqb_refl|].
      destruct (eqb_spec fn' fn) as [->|]; [|now apply hseenI].
      exfalso. apply hnin. apply in_map_iff. now exists (k', fn).
    - intros kn d. cbn. destruct (eqb_spec kn fn) as [->|]; [intros _; right; now left|].
      intros hl. destruct (hnames _ _ hl); auto.
    - unfold closed_env in *. cbn. rewrite hcl andb_true_r. exact hW.
    - cbn. apply/andP; split; [exact hokW|exact hfo].
    - intros pre t hc hct hpre hpreok hdisj.
      assert (hdisj' : forall c, c = fn \/ isSome (lookup_env ienv c) -> lookup_env pre c = None).
      { intros c [->|h]; apply hdisj; cbn; [now rewrite eqb_refl|].
        destruct (eqb_spec c fn) => //. }
      assert (hlk : forall d' c x, lookup_env ienv c = Some x ->
                lookup_env (pre ++ (fn, d') :: ienv) c = Some x).
      { intros d' c x hl. rewrite lookup_mid //; [apply hdisj'; right; now rewrite hl|].
        intros ->. congruence. }
      destruct (lookup_env Σs k.1) as [dnm|] eqn:hlnm => //.
      pose proof (hext _ _ hlnm) as hlΣ.
      unfold callee_body_gen, lookup_constant in hcb. rewrite hlΣ in hcb.
      destruct dnm as [cb|] => //. cbn in hcb.
      assert (clE : closed_env (pre ++ (fn, cdecl (wrapper k)) :: ienv)).
      { rewrite closed_env_app hpre. unfold closed_env in *. cbn. rewrite hcl andb_true_r. exact hW. }
      assert (okE : fix_ok_env (pre ++ (fn, cdecl (wrapper k)) :: ienv)).
      { rewrite fix_ok_env_app hpreok /=. cbn. now rewrite hokW. }
      destruct (body_stage pre ienv fn (wrapper k) (mkApps (spec_head b) k.2) t clE okE hc hct)
        as [s1 [cl1 ok1]].
      { rewrite fix_ok_mkApps hokd andb_true_r. now apply fix_ok_spec_head. }
      { apply G_spec_head with cb; auto.
        - apply hlk, hraw, hlnm.
        - now eapply wellformed_closed. }
      destruct (body_stage pre ienv fn _ (beta_body (spec_head b) k.2) t cl1 ok1 hc hct)
        as [s2 [cl2 ok2]].
      { apply fix_ok_spec_beta; auto. now apply fix_ok_spec_head. }
      { apply G_spec_beta; [now apply Forall2_G_refl|now apply G_refl, fix_ok_spec_head]. }
      (* to [spec_body b k.2]: by [spec_static], or else by [spec_body_dflt] *)
      assert (h3 : gstages (pre ++ (fn, cdecl (beta_body (spec_head b) k.2)) :: ienv, t)
                     (pre ++ (fn, cdecl (spec_body b k.2)) :: ienv, t) /\
                   closed_env (pre ++ (fn, cdecl (spec_body b k.2)) :: ienv) /\
                   fix_ok_env (pre ++ (fn, cdecl (spec_body b k.2)) :: ienv)).
      { destruct (spec_static b k.2) as [T|] eqn:hss.
        - have hsb : spec_body b k.2 = specialize_instances T by rewrite /spec_body hss.
          move/spec_static_inv: (hss) => [nas [mfix [F' [hbeq [hcf [hsf [hlt hT]]]]]]].
          have hsh : spec_head b = b.
          { rewrite hbeq. destruct nas; [cbn in hlt; lia|reflexivity]. }
          have hokT : fix_ok T by (eapply fix_ok_spec_static; tea).
          destruct (body_stage pre ienv fn _ T t cl2 ok2 hc hct hokT) as [s3 [cl3 ok3]].
          { rewrite hsh hbeq hT. eapply (G_sat_stage Σs); tea.
            - intros c d hl. now apply hlk, hraw.
            - rewrite hbeq fix_ok_lams fix_ok_mkApps in hokb. now move/andP: hokb => [-> _]. }
          rewrite hsb.
          destruct (body_stage pre ienv fn _ (specialize_instances T) t cl3 ok3 hc hct)
            as [s3' [cl3' ok3']].
          { now apply fix_ok_spec_aux. }
          { now apply G_specialize. }
          split; [|split; auto].
          eapply gstages_step; [eassumption|]. now apply gstages_one.
        - have hsb : spec_body b k.2 = spec_body_dflt b k.2 by rewrite /spec_body hss.
          rewrite hsb in hok3 |- *.
          destruct (body_stage pre ienv fn _ (spec_body_dflt b k.2) t cl2 ok2 hc hct hok3)
            as [s3 [cl3 ok3]].
          { rewrite spec_body_head. apply G_specialize.
            apply fix_ok_spec_beta; auto. now apply fix_ok_spec_head. }
          split; [now apply gstages_one|auto]. }
      destruct h3 as [h3 [cl3 ok3]].
      destruct (body_stage pre ienv fn _ (redirect Σ seen [] (spec_body b k.2)) t cl3 ok3 hc hct hok4)
        as [s4 [cl4 ok4]].
      { eapply G_redirect0 with (Σs := Σs) (k := 0).
        - intros k' fn' hin. split.
          + apply hseen, in_map_iff. now exists (k', fn').
          + eexists; split; [apply hlk, hseenI, hin|reflexivity].
        - intros c d hl. split; [now apply hext|]. now apply hlk, hraw.
        - exact ok3.
        - exact cl3.
        - exact hX. }
      destruct (body_stage pre ienv fn _
                  (specialize_instances (redirect Σ seen [] (spec_body b k.2))) t cl4 ok4 hc hct)
        as [s5 [cl5 ok5]].
      { now apply fix_ok_spec_aux. }
      { now apply G_specialize. }
      do 2 (eapply gstages_step; [eassumption|]). eapply gstages_trans; [exact h3|].
      do 2 (eapply gstages_step; [eassumption|]).
      now apply (chain_tail Σs seen).
  Qed.

  Lemma spec_key_chain Σs :
    wf_glob Σs -> extends Σs Σ ->
    forall fuel stack st k, good_key Σ Σs k ->
    (exists ienv, chain_inv Σs st.1.1 st.1.2 ienv) ->
    exists ienv, chain_inv Σs (spec_key Σ fuel stack st k).1.1
                   (spec_key Σ fuel stack st k).1.2 ienv.
  Proof.
    intros hwfs hext.
    induction fuel as [|fuel IH]; intros stack [[seen env] budget] k hk hi;
      cbn [spec_key_gen]; auto.
    destruct budget as [|budget]; auto.
    destruct (_ || _); auto.
    destruct (callee_body Σ k.1) as [b|] eqn:hcb; auto.
    pose proof hk as [hd [hb _]].
    assert (hbody : wellformed Σs 0 (spec_body b k.2))
      by (apply (wf_spec_body (hasapp := hasapp)); auto).
    pose proof (fold_left_inv (fun st => exists ienv, chain_inv Σs st.1.1 st.1.2 ienv)
                  (good_key Σ Σs)
                  (spec_key Σ fuel (k :: stack))
                  (collect_keys Σ [] (spec_body b k.2))) as hf.
    forward hf. { intros a c ha hc. now apply IH. }
    forward hf. { now apply (collect_keys_good (hasapp := hasapp) Σ Σs hwfs hext _ 0). }
    specialize (hf (seen, env, budget) hi).
    destruct fold_left as [[seen' env'] budget'']. cbn in hf.
    destruct fresh_name as [fn|] eqn:hfn; cbn; auto.
    apply fresh_from_spec in hfn as [h1 h2]. destruct hf as [ienv' hf].
    eexists. now apply chain_add.
  Qed.

  Lemma spec_keys_chain Σs keys seen env :
    wf_glob Σs -> extends Σs Σ ->
    Forall (good_key Σ Σs) keys -> (exists ienv, chain_inv Σs seen env ienv) ->
    exists ienv, chain_inv Σs (spec_keys Σ keys seen env).1 (spec_keys Σ keys seen env).2 ienv.
  Proof.
    intros hwfs hext hk hi. unfold spec_keys_gen.
    apply (fold_left_inv (fun st => exists ienv, chain_inv Σs st.1.1 st.1.2 ienv)
             (good_key Σ Σs)) => //.
    intros a b ha hb. now apply spec_key_chain.
  Qed.

  Lemma drive_decl_chain Σs kd acc :
    wf_glob (kd :: Σs) -> extends (kd :: Σs) Σ ->
    (exists ienv, chain_inv Σs acc.1 acc.2 ienv) ->
    exists ienv, chain_inv (kd :: Σs) (drive_decl Σ kd acc).1 (drive_decl Σ kd acc).2 ienv.
  Proof.
    intros hwf hext [ienv0 hi0]. destruct kd as [kn d].
    pose proof (drive_decl_inv (hasapp := hasapp) Σ Σs (kn, d) acc hwf hext (ci_inv _ _ _ _ hi0)) as hinv.
    assert (hwfs : wf_glob Σs) by now depelim hwf.
    assert (hfrs : fresh_global kn Σs) by now depelim hwf.
    assert (hd : wf_global_decl Σs d) by now depelim hwf.
    assert (hexts : extends Σs Σ).
    { intros kn' d' hl. apply hext. cbn. destruct (eqb_spec kn' kn) as [->|] => //.
      now apply lookup_env_Some_fresh in hl. }
    assert (hkn : lookup_env Σ kn = Some d). { apply hext. cbn. now rewrite eqb_refl. }
    unfold drive_decl_gen in *. cbn [fst snd] in *.
    pose proof (spec_keys_chain Σs (body_keys Σ d) acc.1 acc.2 hwfs hexts) as hk.
    forward hk.
    { destruct d as [[[b|]]|]; cbn; try constructor.
      now apply (collect_keys_good (hasapp := hasapp) Σ Σs hwfs hexts _ 0). }
    forward hk. { now exists ienv0. }
    destruct spec_keys_gen as [seen env]. cbn in hk, hinv |- *. destruct hk as [ienv hi].
    pose proof hi as [hinv' hraw hseenI hnames hcl hfo hch].
    pose proof hinv' as [_ _ hseen _].
    assert (hfr : lookup_env ienv kn = None).
    { destruct (lookup_env ienv kn) eqn:hl => //.
      destruct (hnames _ _ hl) as [h|h].
      - now apply lookup_env_Some_fresh in h.
      - apply hseen in h as [h _]. congruence. }
    assert (hcd : closed_decl d).
    { destruct d as [[[b|]]|]; cbn in hd |- *; auto. now eapply wellformed_closed. }
    assert (hod : fix_ok_decl d).
    { destruct d as [[[b|]]|]; cbn in hd |- *; auto. now eapply wellformed_fix_ok. }
    exists ((kn, d) :: ienv). split.
    - exact hinv.
    - intros c d' hl. cbn in hl |- *. destruct (eqb_spec c kn) as [->|] => //. now apply hraw.
    - intros k' fn' hin. cbn. destruct (eqb_spec fn' kn) as [->|]; [|now apply hseenI].
      exfalso. assert (h : In kn (map snd seen)) by (apply in_map_iff; now exists (k', kn)).
      apply hseen in h as [h _]. congruence.
    - intros c d'. cbn. destruct (eqb_spec c kn) as [->|]; [intros [= <-]; now left|].
      intros hl. now apply hnames in hl.
    - unfold closed_env in *. cbn. rewrite hcl andb_true_r. exact hcd.
    - cbn. apply/andP; split; [exact hod|exact hfo].
    - intros pre t hc hct hpre hpreok hdisj.
      assert (hdisj' : forall c, c = kn \/ isSome (lookup_env ienv c) -> lookup_env pre c = None).
      { intros c [->|h]; apply hdisj; cbn; [now rewrite eqb_refl|].
        destruct (eqb_spec c kn) => //. }
      assert (hlk : forall d' c x, lookup_env ienv c = Some x ->
                lookup_env (pre ++ (kn, d') :: ienv) c = Some x).
      { intros d' c x hl. rewrite lookup_mid //; [apply hdisj'; right; now rewrite hl|].
        intros ->. congruence. }
      assert (clE : closed_env (pre ++ (kn, d) :: ienv)).
      { rewrite closed_env_app hpre. unfold closed_env in *. cbn. rewrite hcl andb_true_r. exact hcd. }
      assert (okE : fix_ok_env (pre ++ (kn, d) :: ienv)).
      { rewrite fix_ok_env_app hpreok /=. apply/andP; split; [exact hod|exact hfo]. }
      destruct d as [[[b|]]|]; cbn [red_decl_gen cst_body option_map];
        try (now apply (chain_tail Σs seen)).
      cbn in hd, hod.
      assert (hok1 : fix_ok (redirect Σ seen [] b)) by now apply fix_ok_redirect.
      destruct (body_stage pre ienv kn b (redirect Σ seen [] b) t clE okE hc hct hok1)
        as [s1 [cl1 ok1]].
      { eapply G_redirect0 with (Σs := Σs) (k := 0).
        - intros k' fn' hin. split.
          + apply hseen, in_map_iff. now exists (k', fn').
          + eexists; split; [apply hlk, hseenI, hin|reflexivity].
        - intros c d hl. split; [now apply hexts|]. now apply hlk, hraw.
        - exact okE.
        - exact clE.
        - exact hd. }
      destruct (body_stage pre ienv kn _ (specialize_instances (redirect Σ seen [] b)) t cl1 ok1 hc hct)
        as [s2 [cl2 ok2]].
      { now apply fix_ok_spec_aux. }
      { now apply G_specialize. }
      do 2 (eapply gstages_step; [eassumption|]).
      now apply (chain_tail Σs seen).
  Qed.

  Lemma drive_fold_chain :
    wf_glob Σ -> forall Σs Σ1, Σ = Σ1 ++ Σs ->
    exists ienv, chain_inv Σs (fold_right (drive_decl Σ) ([], []) Σs).1
                (fold_right (drive_decl Σ) ([], []) Σs).2 ienv.
  Proof.
    intros hwf. induction Σs as [|kd Σs IH]; intros Σ1 heq; cbn [fold_right].
    - exists []. split; cbn; try easy.
      + split; cbn; try easy. constructor.
      + intros pre t _ _ _ _ _. constructor.
    - assert (hp : extends_prefix (kd :: Σs) Σ) by (exists Σ1; exact heq).
      apply drive_decl_chain.
      + exact (extends_wf_glob efl hp hwf).
      + exact (extends_prefix_extends efl _ _ hp hwf).
      + apply (IH (Σ1 ++ [kd])). now rewrite -app_assoc.
  Qed.

  Theorem drive_env_gstages main :
    wf_glob Σ -> wellformed Σ 0 main -> gstages (Σ, main) (drive_env Σ main).
  Proof.
    intros hwf hm. unfold drive_env_gen.
    pose proof (drive_fold_chain hwf Σ [] eq_refl) as hi.
    set (acc := fold_right _ _ _) in *.
    pose proof (spec_keys_chain Σ (collect_keys Σ [] main) acc.1 acc.2 hwf) as hk.
    forward hk. { now intros ? ? ?. }
    forward hk. { apply (collect_keys_good (hasapp := hasapp) Σ Σ hwf) with (k := 0) => //. }
    specialize (hk hi). destruct spec_keys_gen as [seen env]. cbn in hk.
    destruct hk as [ienv hk].
    pose proof hk as [hinv hraw hseenI hnames hcl hfo hch].
    pose proof hinv as [_ _ hseen _].
    assert (clΣ : closed_env Σ) by now eapply wellformed_closed_env.
    assert (okΣ : fix_ok_env Σ) by now apply wf_glob_fix_ok_env.
    assert (hcm : closedn 0 main) by now eapply wellformed_closed.
    assert (hokm : fix_ok main) by now eapply wellformed_fix_ok.
    assert (hok1 : fix_ok (redirect Σ seen [] main)) by now apply fix_ok_redirect.
    assert (hok2 : fix_ok (specialize_instances (redirect Σ seen [] main)))
      by now apply fix_ok_spec_aux.
    assert (hG : G Σ ienv main (redirect Σ seen [] main)).
    { eapply G_redirect0 with (Σs := Σ) (k := 0).
      - intros k' fn' hin. split.
        + apply hseen, in_map_iff. now exists (k', fn').
        + eexists; split; [apply hseenI, hin|reflexivity].
      - intros c d hl. split; auto.
      - exact okΣ.
      - exact clΣ.
      - exact hm. }
    assert (hc1 : closedn 0 (redirect Σ seen [] main)) by (eapply G_closed; tea).
    assert (hG2 : G ienv ienv (redirect Σ seen [] main)
                    (specialize_instances (redirect Σ seen [] main))) by now apply G_specialize.
    assert (hc2 : closedn 0 (specialize_instances (redirect Σ seen [] main)))
      by (eapply G_closed; tea).
    apply gstages_step with (ienv, redirect Σ seen [] main);
      [|apply gstages_step with (ienv, specialize_instances (redirect Σ seen [] main));
        [apply gstage_term; tea|]].
    - split; cbn; auto.
      + intros kn. unfold lookup_minductive.
        destruct (lookup_env Σ kn) as [d|] eqn:hl; [now rewrite (hraw _ _ hl)|].
        destruct (lookup_env ienv kn) as [d|] eqn:hl' => //.
        destruct (hnames _ _ hl') as [h|h]; [congruence|].
        apply in_map_iff in h as [[k' fn'] [<- hin]]. apply hseenI in hin. cbn in hin.
        rewrite hin in hl'. now noconf hl'.
      + intros c decl b hd hb. exists decl, b. repeat split; auto.
        * now apply hraw.
        * apply G_refl. eapply fix_ok_env_lookup; tea.
    - apply (hch [] _ hc2); auto.
  Qed.

End Chain.

Theorem specialize_instances_program_gstages {efl : EEnvFlags} {hasapp : has_tApp}
  {hblocks : cstr_as_blocks} (p : eprogram) :
  wf_eprogram efl p -> gstages p (specialize_instances_program p).
Proof.
  destruct p as [Σ main]. intros [hwf hm].
  now apply (drive_env_gstages (hasapp := hasapp) (hblocks := hblocks)).
Qed.


Definition spec_rel (p p' : program) (v v' : term) : Prop := gchain p p' v v'.

Theorem specialize_instances_program_pres (p : eprogram) (v : term) :
  wf_eprogram extra_env_flags p ->
  eval_eprogram extra_wcbv_flags p v ->
  exists v' : term,
    eval_eprogram extra_wcbv_flags (specialize_instances_program p) v' /\
    spec_rel p (specialize_instances_program p) v v'.
Proof.
  intros hwf ev.
  pose proof (specialize_instances_program_gstages (efl := extra_env_flags)
                (hasapp := eq_refl) (hblocks := eq_refl) p hwf) as hs.
  exact (gstages_eval _ _ hs v ev).
Qed.

Import Transform.

Program Definition specialize_instances_transformation :
  Transform.t _ _ EAst.term EAst.term _ _
    (eval_eprogram extra_wcbv_flags) (eval_eprogram extra_wcbv_flags) :=
  {| name := "instance specialization";
     transform p _ := specialize_instances_program p;
     pre p := wf_eprogram extra_env_flags p;
     post p := wf_eprogram extra_env_flags p;
     obseq p _ p' v v' := spec_rel p p' v v' |}.
Next Obligation.
  intros. now apply (specialize_instances_program_wf (efl := extra_env_flags) (hasapp := eq_refl)).
Qed.
Next Obligation.
  cbn in *. eapply specialize_instances_program_pres; eauto.
Qed.
