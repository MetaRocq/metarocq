(** Lambda-box simplifications from Rocq's extraction ([Mlutil]). *)

From Stdlib Require Import List Bool Arith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Transform.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils ELiftSubst EProgram EWellformed EWcbvEval EGlobalEnv EBeta.
From MetaRocq.Erasure.Typed Require ExAst Optimize.

Import ListNotations.
Local Open Scope bool_scope.

Record lbox_opts := {
  lbox_fix_eta  : bool;
  lbox_case_fun : bool;
  lbox_case_id  : bool;
  lbox_let_fun  : bool;
  lbox_iota     : bool;
}.

Definition no_lbox_opts : lbox_opts :=
  {| lbox_fix_eta := false; lbox_case_fun := false; lbox_case_id := false; lbox_let_fun := false;
     lbox_iota := false |}.

Definition all_lbox_opts : lbox_opts :=
  {| lbox_fix_eta := true; lbox_case_fun := true; lbox_case_id := true; lbox_let_fun := true;
     lbox_iota := false |}.

Definition any_lbox_opts (o : lbox_opts) : bool :=
  o.(lbox_fix_eta) || o.(lbox_case_fun) || o.(lbox_case_id) || o.(lbox_let_fun).

Definition occurs_rel (n : nat) (t : term) : bool :=
  negb (Optimize.is_dead n t).

Definition nofree_range (lo n : nat) (t : term) : bool :=
  forallb (fun i => negb (occurs_rel (lo + i) t)) (seq 0 n).

Fixpoint exchange (m n k : nat) (t : term) : term :=
  match t with
  | tRel i =>
      if Nat.ltb i k then tRel i
      else let r := i - k in
      if Nat.ltb r m then tRel (k + r + n)
      else if Nat.ltb r (m + n) then tRel (k + r - m)
      else tRel i
  | tEvar e ts => tEvar e (map (exchange m n k) ts)
  | tLambda na b => tLambda na (exchange m n (S k) b)
  | tLetIn na v b => tLetIn na (exchange m n k v) (exchange m n (S k) b)
  | tApp f a => tApp (exchange m n k f) (exchange m n k a)
  | tConstruct ind i args => tConstruct ind i (map (exchange m n k) args)
  | tCase ci d brs =>
      tCase ci (exchange m n k d) (map (fun br => (br.1, exchange m n (#|br.1| + k) br.2)) brs)
  | tProj p c => tProj p (exchange m n k c)
  | tFix mfix idx => tFix (map (map_def (exchange m n (#|mfix| + k))) mfix) idx
  | tCoFix mfix idx => tCoFix (map (map_def (exchange m n (#|mfix| + k))) mfix) idx
  | tPrim p => tPrim (map_prim (exchange m n k) p)
  | tLazy c => tLazy (exchange m n k c)
  | tForce c => tForce (exchange m n k c)
  | _ => t
  end.

Fixpoint count_lambdas (t : term) : nat :=
  match t with tLambda _ b => S (count_lambdas b) | _ => 0 end.

Fixpoint has_lambdas (k : nat) (t : term) : bool :=
  match k, t with
  | 0, _ => true
  | S k, tLambda _ b => has_lambdas k b
  | _, _ => false
  end.

Fixpoint strip_lambdas (k : nat) (t : term) : term :=
  match k, t with
  | S k, tLambda _ b => strip_lambdas k b
  | _, _ => t
  end.

Fixpoint lambda_names (k : nat) (t : term) : list name :=
  match k, t with
  | S k, tLambda na b => na :: lambda_names k b
  | _, _ => []
  end.

Fixpoint mk_lambdas (nas : list name) (b : term) : term :=
  match nas with [] => b | na :: nas => tLambda na (mk_lambdas nas b) end.

Definition atomic (t : term) : bool :=
  match t with
  | tRel _ | tBox | tConst _ => true
  | tConstruct _ _ [] => true
  | _ => false
  end.

Definition fix_param_dead (mfix : mfixpoint term) (idx n i : nat) : bool :=
  match nth_error mfix idx with
  | Some d => has_lambdas n d.(dbody) && negb (occurs_rel (n - 1 - i) (strip_lambdas n d.(dbody)))
  | None => false
  end.

Fixpoint fix_eta_args_ok (mfix : mfixpoint term) (idx n i : nat) (args : list term) : bool :=
  match args with
  | [] => Nat.eqb i n
  | a :: args =>
      match a with
      | tRel r => Nat.eqb r (n - 1 - i)
      | tBox => fix_param_dead mfix idx n i
      | _ => false
      end && fix_eta_args_ok mfix idx n (S i) args
  end.

(** Partial applications only: hoisting [fun x y => (fix f x := f x) x y] would diverge. *)
Definition fix_arity_ok (mfix : mfixpoint term) (idx n : nat) : bool :=
  match nth_error mfix idx with
  | Some d => has_lambdas n d.(dbody)
  | None => false
  end.

Definition fix_eta (t : term) : term :=
  let k := count_lambdas t in
  if Nat.eqb k 0 then t else
  let '(hd, args) := decompose_app (strip_lambdas k t) in
  match hd with
  | tFix mfix idx =>
      if nofree_range 0 k hd && fix_eta_args_ok mfix idx k 0 args && fix_arity_ok mfix idx k
      then subst (repeat tBox k) 0 hd  (* lowers the free variables by k *)
      else t
  | _ => t
  end.

Definition case_fun (t : term) : term :=
  match t with
  | tCase ci (tRel x) brs =>
      match brs with
      | [] => t
      | br0 :: _ =>
          let m := fold_left (fun acc br => Nat.min acc (count_lambdas br.2)) brs (count_lambdas br0.2) in
          if Nat.eqb m 0 then t else
          let ys := lambda_names m br0.2 in
          let brs' := map (fun br => (br.1, exchange m #|br.1| 0 (strip_lambdas m br.2))) brs in
          mk_lambdas ys (tCase ci (tRel (x + m)) brs')
      end
  | _ => t
  end.

Definition rebuilds (ind : inductive) (i : nat) (br : list name * term) : bool :=
  let n := #|br.1| in
  let '(hd, args1) := decompose_app br.2 in
  match hd with
  | tConstruct ind' i' args0 =>
      let args := args0 ++ args1 in
      (ind == ind') && Nat.eqb i i' && Nat.eqb #|args| n &&
      forallb (fun '(p, a) =>
        match a with
        | tRel r => Nat.eqb r (n - 1 - p)
        | _ => false
        end) (combine (seq 0 n) args)
  | _ => false
  end.

(** Parameterless inductives only: the scrutinee may carry parameters. *)
Definition case_id (t : term) : term :=
  match t with
  | tCase (ind, p) d brs =>
      match brs with
      | [] => t
      | _ => if Nat.eqb p 0 &&
                forallb (fun '(i, br) => rebuilds ind i br) (combine (seq 0 #|brs|) brs) then d else t
      end
  | _ => t
  end.

Definition let_inline (t : term) : term :=
  match t with
  | tLetIn _ v b => if atomic v then subst1 v 0 b else t
  | _ => t
  end.

Fixpoint spine_len (t : term) : nat :=
  match t with
  | tLetIn _ _ b => S (spine_len b)
  | tLambda _ b => S (spine_len b)
  | _ => 0
  end.

Fixpoint push_args (fuel : nat) (hd : term) (args : list term) : term :=
  match fuel with
  | 0 => mkApps hd args
  | S fuel =>
      match args with
      | [] => hd
      | a :: rest =>
          match hd with
          | tLetIn z v b => tLetIn z v (push_args fuel b (map (lift0 1) args))
          | tLambda _ b => push_args fuel (subst1 a 0 b) rest
          | _ => mkApps hd args
          end
      end
  end.

Definition beta_let (t : term) : term :=
  let '(hd, args) := decompose_app t in
  match hd, args with
  | tLetIn _ _ _, _ :: _ => if forallb atomic args then push_args (S (spine_len hd)) hd args else t
  | tLambda _ _, _ :: _ => if forallb atomic args then push_args (S (spine_len hd)) hd args else t
  | tCase ci d brs, _ :: _ =>
      if forallb atomic args && forallb (fun br => has_lambdas 1 br.2) brs then
        tCase ci d (map (fun br => (br.1, push_args (S (spine_len br.2)) br.2 (map (lift0 #|br.1|) args))) brs)
      else t
  | _, _ => t
  end.

Fixpoint ml_size (t : term) : nat :=
  match t with
  | tApp f a => match a with tBox => ml_size f | _ => 1 + ml_size f + ml_size a end
  | tLambda _ b => 1 + ml_size b
  | tLetIn _ v b => 1 + ml_size v + ml_size b
  | tConstruct _ _ args => list_sum (map ml_size args)
  | tCase _ d brs => 1 + ml_size d + list_sum (map (fun br => ml_size br.2) brs)
  | tProj _ c => 1 + ml_size c
  | tFix mfix _ | tCoFix mfix _ => list_sum (map (fun d => ml_size (dbody d)) mfix)
  | tEvar _ args => list_sum (map ml_size args)
  | tLazy t | tForce t => ml_size t
  | tRel _ | tVar _ | tConst _ | tBox | tPrim _ => 0
  end.

Definition lift_brs (n : nat) (brs : list (list name * term)) : list (list name * term) :=
  map (fun br => (br.1, lift n #|br.1| br.2)) brs.

Fixpoint bind_lets (n : nat) (nas : list name) (args : list term) (b : term) : term :=
  match args with
  | [] => b
  | a :: args => tLetIn (hd nAnon nas) (lift0 n a) (bind_lets (S n) (tl nas) args b)
  end.

Fixpoint iota_lets (n : nat) (nas : list name) (args : list term) (b : term) : term :=
  match args with
  | [] => b
  | a :: args => let_inline (tLetIn (hd nAnon nas) (lift0 n a) (iota_lets (S n) (tl nas) args b))
  end.

Fixpoint ends_in_constr (t : term) : bool :=
  match t with
  | tConstruct _ _ _ => true
  | tLetIn _ _ b => ends_in_constr b
  | tCase _ _ brs => forallb (fun br => ends_in_constr br.2) brs
  | _ => false
  end.

Fixpoint constr_leaves (t : term) : list nat :=
  match t with
  | tConstruct _ c _ => [c]
  | tLetIn _ _ b => constr_leaves b
  | tCase _ _ brs => flat_map (fun br => constr_leaves br.2) brs
  | _ => []
  end.

Definition iota_dup_limit : nat := 12.

Fixpoint dup_ok (leaves : list nat) (i : nat) (brs : list (list name * term)) : bool :=
  match brs with
  | [] => true
  | br :: brs =>
      ((count_occ Nat.eq_dec leaves i <=? 1) || (ml_size br.2 <=? iota_dup_limit))
      && dup_ok leaves (S i) brs
  end.

Definition iota_constr (ci : inductive * nat) (c : nat) (args : list term)
  (brs : list (list name * term)) (t : term) : term :=
  match nth_error brs c with
  | Some br =>
      if #|args| =? ci.2 + #|br.1| then iota_lets 0 (List.rev br.1) (skipn ci.2 args) br.2
      else t
  | None => t
  end.

Fixpoint iota_case (ci : inductive * nat) (d : term) (brs : list (list name * term)) {struct d} : term :=
  match d with
  | tConstruct _ c args => iota_constr ci c args brs (tCase ci d brs)
  | tApp _ _ =>
      match decompose_app d with
      | (tConstruct _ c [], args) => iota_constr ci c args brs (tCase ci d brs)
      | _ => tCase ci d brs
      end
  | tLetIn z v b => tLetIn z v (iota_case ci b (lift_brs 1 brs))
  | tCase ci1 d1 brs1 =>
      if ends_in_constr d && dup_ok (constr_leaves d) 0 brs then
        tCase ci1 d1 (map (fun br => (br.1, iota_case ci br.2 (lift_brs #|br.1| brs))) brs1)
      else tCase ci d brs
  | _ => tCase ci d brs
  end.

Definition rewrite_node (o : lbox_opts) (t : term) : term :=
  match t with
  | tLambda _ _ => if o.(lbox_fix_eta) then fix_eta t else t
  | tCase ci d brs =>
      if o.(lbox_iota) then iota_case ci d brs else
      let t := if o.(lbox_case_id) then case_id t else t in
      if o.(lbox_case_fun) then case_fun t else t
  | tLetIn _ _ _ => if o.(lbox_let_fun) then let_inline t else t
  | tApp _ _ => if o.(lbox_let_fun) then beta_let t else t
  | _ => t
  end.

(** Keeps the leading lambda of fixpoint bodies, for [isLambda] in [wellformed]. *)
Definition optimize_fix_body (f : term -> term) (b : term) : term :=
  match b with
  | tLambda na b' => tLambda na (f b')
  | _ => f b
  end.

Definition map_subterms_fix (f : term -> term) (t : term) : term :=
  match t with
  | tFix mfix idx => tFix (map (map_def (optimize_fix_body f)) mfix) idx
  | _ => map_subterms f t
  end.

Fixpoint optimize (o : lbox_opts) (t : term) : term :=
  rewrite_node o (map_subterms_fix (optimize o) t).

Definition optimize_decl (o : lbox_opts) (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl {| cst_body := option_map (optimize o) cb.(cst_body) |}
  | _ => d
  end.

Definition optimize_env (o : lbox_opts) (Σ : global_declarations) : global_declarations :=
  map (fun '(kn, d) => (kn, optimize_decl o d)) Σ.

Definition lbox_opts_program (o : lbox_opts) (p : program) : program :=
  (optimize_env o p.1, optimize o p.2).

Definition optimize_typed_decl (o : lbox_opts) (d : ExAst.global_decl) : ExAst.global_decl :=
  match d with
  | ExAst.ConstantDecl cb =>
      ExAst.ConstantDecl {| ExAst.cst_type := cb.(ExAst.cst_type);
                            ExAst.cst_body := option_map (optimize o) cb.(ExAst.cst_body) |}
  | _ => d
  end.

Definition optimize_typed_env (o : lbox_opts) (Σ : ExAst.global_env) : ExAst.global_env :=
  map (fun '(kn, b, d) => (kn, b, optimize_typed_decl o d)) Σ.

Definition case_id_opts : lbox_opts :=
  {| lbox_fix_eta := false; lbox_case_fun := false; lbox_case_id := true; lbox_let_fun := false;
     lbox_iota := false |}.

Definition iota_opts : lbox_opts :=
  {| lbox_fix_eta := false; lbox_case_fun := false; lbox_case_id := false; lbox_let_fun := false;
     lbox_iota := true |}.

Definition without_case_id (o : lbox_opts) : lbox_opts :=
  {| lbox_fix_eta := o.(lbox_fix_eta); lbox_case_fun := o.(lbox_case_fun);
     lbox_case_id := false; lbox_let_fun := o.(lbox_let_fun);
     lbox_iota := false |}.

Definition staged {A} (o : lbox_opts) (f : lbox_opts -> A -> A) (x : A) : A :=
  let x := if o.(lbox_case_id) then f case_id_opts x else x in
  if any_lbox_opts (without_case_id o) then f (without_case_id o) x else x.

Module LboxOptsChecks.

  Local Open Scope bs_scope.

  Definition ind : inductive := {| inductive_mind := (MPfile ["T"], "I"); inductive_ind := 0 |}.
  Definition ci : inductive * nat := (ind, 0).
  Definition nm (s : bytestring.string) : BasicAst.name := nNamed s.
  Definition fix1 (body : term) : term :=
    tFix [{| dname := nm "F"; dbody := body; rarg := 0 |}] 0.
  Definition O := all_lbox_opts.

  Example fix_eta_1 :
    optimize O (tLambda (nm "l") (tApp (fix1 (tLambda (nm "l0") (tApp (tRel 3) (tRel 0)))) (tRel 0)))
    = fix1 (tLambda (nm "l0") (tApp (tRel 2) (tRel 0))).
  Proof. vm_compute. reflexivity. Qed.

  Definition fixAx := fix1 (tLambda (nm "A0") (tLambda (nm "x0") (tApp (tApp (tRel 2) tBox) (tRel 0)))).
  Example fix_eta_box :
    optimize O (tLambda (nm "A") (tLambda (nm "x") (tApp (tApp fixAx tBox) (tRel 0)))) = fixAx.
  Proof. vm_compute. reflexivity. Qed.

  Definition fixAy := fix1 (tLambda (nm "A0") (tLambda (nm "x0") (tApp (tApp (tRel 2) (tRel 1)) (tRel 0)))).
  Example fix_eta_box_used :
    optimize O (tLambda (nm "A") (tLambda (nm "x") (tApp (tApp fixAy tBox) (tRel 0))))
    = tLambda (nm "A") (tLambda (nm "x") (tApp (tApp fixAy tBox) (tRel 0))).
  Proof. vm_compute. reflexivity. Qed.

  Definition fixAcc := fix1 (tLambda (nm "n0") (tLambda (nm "H0") (tApp (tApp (tRel 2) (tRel 1)) tBox))).
  Example fix_eta_acc :
    optimize O (tLambda (nm "n") (tLetIn (nm "H") tBox (tApp (tApp fixAcc (tRel 1)) (tRel 0))))
    = tLambda (nm "n") (tApp (tApp fixAcc (tRel 0)) tBox).
  Proof. vm_compute. reflexivity. Qed.

  Definition fixM := tFix [{| dname := nm "F";
    dbody := tLambda (nm "x0") (tLambda (nm "H") (tLambda (nm "m")
               (tApp (tApp (tApp (tRel 3) (tRel 2)) tBox) (tRel 0))));
    rarg := 2 |}] 0.
  Example fix_eta_rarg :
    optimize O (tLambda (nm "x") (tApp (tApp fixM (tRel 0)) tBox))
    = tLambda (nm "x") (tApp (tApp fixM (tRel 0)) tBox).
  Proof. vm_compute. reflexivity. Qed.

  Example fix_eta_box_mid :
    optimize O (tLambda (nm "x") (tLambda (nm "h") (tLambda (nm "m")
                  (tApp (tApp (tApp fixM (tRel 2)) tBox) (tRel 0)))))
    = fixM.
  Proof. vm_compute. reflexivity. Qed.

  Example fix_eta_free :
    optimize O (tLambda (nm "l") (tApp (fix1 (tLambda (nm "l0") (tApp (tRel 2) (tRel 0)))) (tRel 0)))
    = tLambda (nm "l") (tApp (fix1 (tLambda (nm "l0") (tApp (tRel 2) (tRel 0)))) (tRel 0)).
  Proof. vm_compute. reflexivity. Qed.

  Example case_fun_1 :
    optimize O (tCase ci (tRel 0)
      [([], tLambda (nm "y") (tRel 0));
       ([nm "n"], tLambda (nm "y") (tApp (tRel 1) (tRel 0)))])
    = tLambda (nm "y") (tCase ci (tRel 1)
      [([], tRel 0);
       ([nm "n"], tApp (tRel 0) (tRel 1))]).
  Proof. vm_compute. reflexivity. Qed.

  Example case_fun_app :
    optimize O (tCase ci (tApp (tRel 0) (tRel 1)) [([], tLambda (nm "y") (tRel 0))])
    = tCase ci (tApp (tRel 0) (tRel 1)) [([], tLambda (nm "y") (tRel 0))].
  Proof. vm_compute. reflexivity. Qed.

  Definition eqdec :=
    tLambda (nm "x") (tLambda (nm "y") (tApp (tApp
      (fix1 (tLambda (nm "p") (tCase ci (tRel 0)
        [([nm "p0"], tLambda (nm "y") (tApp (tApp (tRel 3) (tRel 1)) (tRel 0)));
         ([], tLambda (nm "y") (tRel 0))])))
      (tRel 1)) (tRel 0))).
  Example eqdec_binary :
    optimize O eqdec
    = fix1 (tLambda (nm "p") (tLambda (nm "y") (tCase ci (tRel 1)
        [([nm "p0"], tApp (tApp (tRel 3) (tRel 0)) (tRel 1));
         ([], tRel 0)]))).
  Proof. vm_compute. reflexivity. Qed.

  Example case_id_1 :
    optimize O (tCase ci (tRel 7)
      [([], tConstruct ind 0 []);
       ([nm "a"; nm "b"], tConstruct ind 1 [tRel 1; tRel 0])])
    = tRel 7.
  Proof. vm_compute. reflexivity. Qed.

  Definition case_box :=
    tCase ci (tRel 7)
      [([], tConstruct ind 0 []);
       ([nm "x"], tConstruct ind 1 [tBox])].
  Example case_id_box_not : optimize O case_box = case_box.
  Proof. vm_compute. reflexivity. Qed.

  Example case_id_applied :
    optimize O (tCase ci (tRel 7)
      [([], tConstruct ind 0 []);
       ([nm "a"; nm "b"], tApp (tApp (tConstruct ind 1 []) (tRel 1)) (tRel 0))])
    = tRel 7.
  Proof. vm_compute. reflexivity. Qed.

  Example case_id_swapped :
    optimize O (tCase ci (tRel 7)
      [([], tConstruct ind 0 []);
       ([nm "a"; nm "b"], tConstruct ind 1 [tRel 0; tRel 1])])
    = tCase ci (tRel 7)
      [([], tConstruct ind 0 []);
       ([nm "a"; nm "b"], tConstruct ind 1 [tRel 0; tRel 1])].
  Proof. vm_compute. reflexivity. Qed.

  Example let_inline_1 :
    optimize O (tLetIn (nm "z") (tRel 5) (tLambda (nm "y") (tApp (tRel 1) (tRel 0))))
    = tLambda (nm "y") (tApp (tRel 6) (tRel 0)).
  Proof. vm_compute. reflexivity. Qed.

  Example let_inline_const :
    optimize O (tApp (tLetIn (nm "z") (tConst (MPfile ["T"], "c")) (tLambda (nm "y") (tApp (tRel 1) (tRel 0)))) (tRel 3))
    = tApp (tConst (MPfile ["T"], "c")) (tRel 3).
  Proof. vm_compute. reflexivity. Qed.

  Example beta_let_1 :
    optimize O (tApp (tLetIn (nm "z") (tApp (tRel 5) (tRel 6)) (tLambda (nm "y") (tApp (tRel 1) (tRel 0)))) (tRel 3))
    = tLetIn (nm "z") (tApp (tRel 5) (tRel 6)) (tApp (tRel 0) (tRel 4)).
  Proof. vm_compute. reflexivity. Qed.

  Example beta_let_nonatomic :
    optimize O (tApp (tLambda (nm "y") (tRel 0)) (tApp (tRel 1) (tRel 2)))
    = tApp (tLambda (nm "y") (tRel 0)) (tApp (tRel 1) (tRel 2)).
  Proof. vm_compute. reflexivity. Qed.

  Example beta_case :
    optimize O (tApp (tCase ci (tApp (tRel 7) (tRel 0))
                        [([], tLambda (nm "teq") (tApp (tRel 1) (tRel 0)));
                         ([], tLambda (nm "teq") (tRel 0))]) tBox)
    = tCase ci (tApp (tRel 7) (tRel 0))
        [([], tApp (tRel 0) tBox);
         ([], tBox)].
  Proof. vm_compute. reflexivity. Qed.

  Example disabled :
    optimize no_lbox_opts eqdec = eqdec.
  Proof. vm_compute. reflexivity. Qed.

End LboxOptsChecks.
