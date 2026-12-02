(** The recursors of an environment, as constants for [EInlining]; remapped ones are excluded. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.Erasure Require EAst.
From MetaRocq.Erasure.Typed Require ExAst Utils.

Import ListNotations.
Local Open Scope bs_scope.

Definition recursor_names (mp : modpath) (I : ident) : list kername :=
  [(mp, I ++ "_rect"); (mp, I ++ "_rec")].

Section Generic.
  Context {decl : Type}
    (is_constant : decl -> bool)
    (inductive_names : decl -> list ident).

  Definition recursor_inlinings_env (env : list (kername * decl)) : list kername :=
    let consts := MetaRocq.Erasure.Typed.Utils.kername_set_of_list
      (List.map fst (List.filter (fun '(_, d) => is_constant d) env)) in
    List.concat (List.map (fun '(kn, d) =>
      List.filter (fun r => KernameSet.mem r consts)
        (List.concat (List.map (recursor_names (fst kn)) (inductive_names d)))) env).
End Generic.

Definition east_is_constant (d : EAst.global_decl) : bool :=
  match d with EAst.ConstantDecl _ => true | _ => false end.

Definition east_inductive_names (d : EAst.global_decl) : list ident :=
  match d with
  | EAst.InductiveDecl mib => List.map EAst.ind_name mib.(EAst.ind_bodies)
  | _ => []
  end.

Definition exast_is_constant (d : ExAst.global_decl) : bool :=
  match d with ExAst.ConstantDecl _ => true | _ => false end.

Definition exast_inductive_names (d : ExAst.global_decl) : list ident :=
  match d with
  | ExAst.InductiveDecl mib => List.map ExAst.ind_name mib.(ExAst.ind_bodies)
  | _ => []
  end.

Definition recursor_inlinings (remapped : kername -> bool)
  (env : EAst.global_declarations) : list kername :=
  List.filter (fun kn => negb (remapped kn))
    (recursor_inlinings_env east_is_constant east_inductive_names env).

Definition typed_recursor_inlinings (remapped : kername -> bool)
  (env : ExAst.global_env) : list kername :=
  List.filter (fun kn => negb (remapped kn))
    (recursor_inlinings_env exast_is_constant exast_inductive_names
      (List.map (fun '(kn, _, d) => (kn, d)) env)).

Definition recursor_inlinings_set (remapped : kername -> bool)
  (env : EAst.global_declarations) : KernameSet.t :=
  MetaRocq.Erasure.Typed.Utils.kername_set_of_list (recursor_inlinings remapped env).

Definition typed_recursor_inlinings_set (remapped : kername -> bool)
  (env : ExAst.global_env) : KernameSet.t :=
  MetaRocq.Erasure.Typed.Utils.kername_set_of_list (typed_recursor_inlinings remapped env).

Module RecursorInliningChecks.

  Definition mp : modpath := MPfile ["Datatypes"; "Init"; "Corelib"].
  Definition mp' : modpath := MPfile ["Other"].

  (* Untyped environment. *)
  Definition body (n : ident) : EAst.one_inductive_body :=
    {| EAst.ind_name := n; EAst.ind_propositional := false;
       EAst.ind_kelim := Universes.IntoAny;
       EAst.ind_ctors := []; EAst.ind_projs := [] |}.
  Definition mib (ns : list ident) : EAst.global_decl :=
    EAst.InductiveDecl
      {| EAst.ind_finite := BasicAst.Finite; EAst.ind_npars := 0;
         EAst.ind_bodies := List.map body ns |}.
  Definition cst : EAst.global_decl := EAst.ConstantDecl {| EAst.cst_body := Some EAst.tBox |}.

  Definition env : EAst.global_declarations :=
    [ ((mp, "nat"), mib ["nat"]);
      ((mp, "nat_rect"), cst);
      ((mp, "nat_rec"), cst);
      ((mp, "nat_ind"), cst);                (* not a recursor name *)
      ((mp', "nat_rect"), cst);              (* other module path: no [nat] there *)
      ((mp, "list_rect"), cst);              (* inductive [list] not declared *)
      ((mp, "Even"), mib ["Even"; "Odd"]);   (* mutual block: every body counts *)
      ((mp, "Odd_rec"), cst);
      ((mp, "Even_rect"), cst);
      ((mp', "Odd"), mib ["Odd"]) ].         (* [Odd] elsewhere does not make [mp.Odd_rec] twice *)

  Example recursor_inlinings_untyped :
    recursor_inlinings (fun _ => false) env
    = [(mp, "nat_rect"); (mp, "nat_rec"); (mp, "Even_rect"); (mp, "Odd_rec")].
  Proof. vm_compute. reflexivity. Qed.

  (* A remapped recursor is left alone. *)
  Example recursor_inlinings_remapped :
    recursor_inlinings (fun kn => Kernames.eq_kername kn (mp, "nat_rec")) env
    = [(mp, "nat_rect"); (mp, "Even_rect"); (mp, "Odd_rec")].
  Proof. vm_compute. reflexivity. Qed.

  Example recursor_inlinings_empty :
    recursor_inlinings (fun _ => false) [((mp, "nat"), mib ["nat"])] = [].
  Proof. vm_compute. reflexivity. Qed.

  (* Typed environment. *)
  Definition tbody (n : ident) : ExAst.one_inductive_body :=
    {| ExAst.ind_name := n; ExAst.ind_propositional := false;
       ExAst.ind_kelim := Universes.IntoAny; ExAst.ind_type_vars := [];
       ExAst.ind_ctors := []; ExAst.ind_projs := [] |}.
  Definition tmib (ns : list ident) : ExAst.global_decl :=
    ExAst.InductiveDecl
      {| ExAst.ind_finite := BasicAst.Finite; ExAst.ind_npars := 0;
         ExAst.ind_bodies := List.map tbody ns |}.
  Definition tcst : ExAst.global_decl :=
    ExAst.ConstantDecl {| ExAst.cst_type := ([], ExAst.TBox); ExAst.cst_body := Some EAst.tBox |}.

  Definition tenv : ExAst.global_env :=
    [ ((mp, "nat"), true, tmib ["nat"]);
      ((mp, "nat_rec"), true, tcst);
      ((mp, "nat_ind"), true, tcst);
      ((mp, "bool"), true, ExAst.TypeAliasDecl None);  (* a type alias is not an inductive *)
      ((mp, "bool_rect"), true, tcst);
      ((mp', "nat_rect"), false, tcst) ].

  Example recursor_inlinings_typed :
    typed_recursor_inlinings (fun _ => false) tenv = [(mp, "nat_rec")].
  Proof. vm_compute. reflexivity. Qed.

End RecursorInliningChecks.
