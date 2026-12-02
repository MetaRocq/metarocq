(* Distributed under the terms of the MIT license. *)
(* Levels as integers, for loop checking on interned levels. A level is
   numbered by a code whose parity is its kind: even for global levels, odd
   for level variables; the zero level has code [1]. Codes below [2^61] are
   primitive integers, larger ones binary integers, so that allocating an
   id never fails. *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import Orders OrderedTypeAlt OrderedTypeEx MSetList
  MSetInterface MSetAVL MSetFacts FMapInterface FMapAVL MSetProperties
  MSetDecide.
From Stdlib Require Uint63.
From MetaRocq.Utils Require Import utils NonEmptyLevelExprSet SemiLattice.
From MetaRocq.Common Require Import UnivConstraintType Universes.
From MetaRocq.Common.LoopChecking Require Import Common Interfaces Deciders.
From Equations Require Import Equations.

(** The ids of levels: a primitive integer, or a binary integer for the
    codes that do not fit. *)
Inductive int_level := Small (i : Uint63.int) | Large (z : Z).
Derive NoConfusion for int_level.

Module IntLevel <: OrderedTypeWithLeibnizWithReflect.
  Definition t := int_level.
  Definition eq : t -> t -> Prop := eq.
  Definition eq_equiv : Equivalence eq := _.

  (** The code of an id. *)
  Definition code (x : t) : Z :=
    match x with Small i => Uint63.to_Z i | Large z => z end.

  (** Small ids come first. The comparison of two small ids, the common
      case, is kept apart from the other cases. *)
  Definition compare_large (x y : t) : comparison :=
    match x, y with
    | Small _, Small _ | Large _, Small _ => Gt
    | Small _, Large _ => Lt
    | Large n, Large m => Z.compare n m
    end.

  Definition compare (x y : t) : comparison :=
    match x, y with
    | Small i, Small j => UGlobal.compare_uid i j
    | _, _ => compare_large x y
    end.
  Definition lt (x y : t) : Prop := compare x y = Lt.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    split.
    - intros [i|n] h; unfold lt, compare, compare_large in h;
        rewrite ?UGlobal.compare_uid_refl ?Z.compare_refl in h; discriminate.
    - intros [i|n] [j|m] [k|p]; unfold lt, compare, compare_large; cbn;
        intros h1 h2; try discriminate; try reflexivity.
      + exact (UGlobal.compare_uid_trans _ _ _ h1 h2).
      + exact (proj2 (Z.compare_lt_iff _ _)
          (Z.lt_trans _ _ _ (proj1 (Z.compare_lt_iff _ _) h1)
            (proj1 (Z.compare_lt_iff _ _) h2))).
  Qed.

  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x y e z w e'; unfold eq in *; subst; reflexivity. Qed.

  Lemma compare_spec x y :
    CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof.
    destruct x as [i|n], y as [j|m]; unfold lt, compare, compare_large;
      cbn; try (now constructor).
    - destruct (UGlobal.compare_uid i j) eqn:h; constructor; auto;
        [now rewrite (UGlobal.compare_uid_eq _ _ h)
        |now rewrite UGlobal.compare_uid_sym h].
    - destruct (Z.compare n m) eqn:h; constructor; auto;
        [now rewrite (proj1 (Z.compare_eq_iff _ _) h)
        |now rewrite Z.compare_antisym h].
  Qed.

  Definition eqb (x y : t) : bool :=
    match compare x y with Eq => true | _ => false end.

  Lemma eqb_iff x y : eqb x y = true <-> x = y.
  Proof.
    rewrite /eqb. destruct (compare_spec x y); split => // e; subst;
      now apply irreflexivity in H.
  Qed.

  #[global, program] Instance reflect_eq : ReflectEq t := { eqb := eqb }.
  Next Obligation.
    destruct (eqb x y) eqn:h; constructor.
    - now apply eqb_iff.
    - intros e. apply eqb_iff in e. congruence.
  Qed.

  Definition eq_dec (x y : t) : {x = y} + {x <> y}.
  Proof.
    destruct (eqb x y) eqn:h; [left; now apply eqb_iff|right].
    intros e. apply eqb_iff in e. congruence.
  Defined.
  Definition eq_leibniz (x y : t) : eq x y -> x = y := fun e => e.

  Definition zero : t := Small 1%uint63.
  Definition is_global (x : t) : bool :=
    match x with Small i => Uint63.is_even i | Large z => Z.even z end.
  Lemma is_global_zero : ~~ is_global zero.
  Proof. reflexivity. Qed.

  Definition to_string (x : t) : string :=
    let c := code x in
    (if Z.even c then "g" else "v") ^ string_of_Z (Z.div c 2).
End IntLevel.

(** The ids of the [k]-th global level and of the [k]-th level variable. *)
Module IntIds.
  Import IntLevel.
  Local Open Scope Z_scope.

  (** Codes below this bound are primitive integers. It is [2^61], below
      [max_int], so that it stays an OCaml [int] when [Z] is extracted to
      [int] (see [ExtrOcamlZInt]). *)
  Definition id_bound : Z := 2305843009213693952.

  Definition of_code (c : Z) : IntLevel.t :=
    if c <? id_bound then Small (Uint63.of_Z c) else Large c.

  Definition global_id (k : N) : IntLevel.t := of_code (2 * Z.of_N k).
  Definition var_id (k : N) : IntLevel.t := of_code (2 * Z.of_N k + 3).

  (** An id that is never allocated. *)
  Definition unused : IntLevel.t := Large (-1).

  Lemma to_Z_of_Z_small z :
    0 <= z < id_bound -> Uint63.to_Z (Uint63.of_Z z) = z.
  Proof.
    move=> hz. rewrite Uint63.of_Z_spec. apply Z.mod_small.
    change Uint63.wB with 9223372036854775808. move: hz.
    rewrite /id_bound. lia.
  Qed.

  Lemma code_of_code c : 0 <= c -> code (of_code c) = c.
  Proof.
    rewrite /of_code => hc. case: (Z.ltb_spec c id_bound) => h //=.
    by apply to_Z_of_Z_small.
  Qed.

  Lemma of_code_inj c c' : 0 <= c -> 0 <= c' -> of_code c = of_code c' ->
    c = c'.
  Proof.
    move=> hc hc' /(f_equal code). by rewrite !code_of_code.
  Qed.

  Lemma is_global_of_code c : 0 <= c -> is_global (of_code c) = Z.even c.
  Proof.
    rewrite /of_code => hc. case: (Z.ltb_spec c id_bound) => h //=.
    have := Uint63.is_even_spec (Uint63.of_Z c).
    rewrite to_Z_of_Z_small; first lia.
    case: Uint63.is_even => e.
    - symmetry. apply/Z.even_spec. exists (c / 2). lia.
    - case he: (Z.even c) => //. exfalso.
      move/Z.even_spec: he => -[k ek]. subst c. lia.
  Qed.

  Lemma global_id_inj k k' : global_id k = global_id k' -> k = k'.
  Proof. move/of_code_inj. lia. Qed.

  Lemma var_id_inj k k' : var_id k = var_id k' -> k = k'.
  Proof. move/of_code_inj. lia. Qed.

  Lemma is_global_global_id k : is_global (global_id k).
  Proof.
    rewrite /global_id is_global_of_code; first lia.
    by rewrite Z.even_mul.
  Qed.

  Lemma is_global_var_id k : ~~ is_global (var_id k).
  Proof.
    rewrite /var_id is_global_of_code; first lia.
    by rewrite Z.even_add Z.even_mul.
  Qed.

  Lemma global_id_not_var k k' : global_id k <> var_id k'.
  Proof.
    move=> e. have := is_global_global_id k. rewrite e.
    move: (is_global_var_id k'). by case: is_global.
  Qed.

  Lemma global_id_not_zero k : global_id k <> zero.
  Proof.
    move=> e. have := is_global_global_id k. by rewrite e.
  Qed.

  Lemma var_id_not_zero k : var_id k <> zero.
  Proof.
    move=> /(f_equal code). change (code zero) with (Uint63.to_Z 1).
    rewrite /var_id code_of_code ?Uint63.to_Z_1; lia.
  Qed.

  Lemma global_id_not_unused k : global_id k <> unused.
  Proof.
    move=> /(f_equal code). change (code unused) with (-1).
    rewrite /global_id code_of_code; lia.
  Qed.

  Lemma var_id_not_unused k : var_id k <> unused.
  Proof.
    move=> /(f_equal code). change (code unused) with (-1).
    rewrite /var_id code_of_code; lia.
  Qed.
End IntIds.

Module IntLevelExpr.
  Definition t := (IntLevel.t * Z)%type.
  Local Open Scope Z_scope.

  Definition eq : t -> t -> Prop := eq.
  Definition eq_equiv : Equivalence eq := _.

  Inductive lt_ : t -> t -> Prop :=
  | ltLevelExpr1 l n n' : (n < n') -> lt_ (l, n) (l, n')
  | ltLevelExpr2 l l' b b' : IntLevel.lt l l' -> lt_ (l, b) (l', b').
  Derive Signature for lt_.
  Definition lt := lt_.

  Global Instance lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - intros x X; inversion X. subst. lia. subst.
      eapply (irreflexivity (R := IntLevel.lt)); eassumption.
    - intros x y z X1 X2; invs X1; invs X2; constructor; tea.
      etransitivity; tea.
      etransitivity; tea.
  Qed.

  Definition lt_compat : Proper (Logic.eq ==> Logic.eq ==> iff) lt.
    intros x x' H1 y y' H2; now rewrite H1 H2.
  Qed.

  Definition compare (x y : t) : comparison :=
    match x, y with
    | (l1, b1), (l2, b2) =>
      match IntLevel.compare l1 l2 with
      | Eq => Z.compare b1 b2
      | x => x
      end
    end.

  Definition compare_spec :
    forall x y : t, CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros [l1 b1] [l2 b2]; unfold compare.
    destruct (IntLevel.compare_spec l1 l2).
    - subst. destruct (Z.compare_spec b1 b2); constructor;
        [now subst | now constructor | now constructor].
    - constructor; now constructor.
    - constructor; now constructor.
  Qed.

  Global Instance reflect_t : ReflectEq t :=
    @reflect_prod _ _ IntLevel.reflect_eq _.

  Definition eq_dec : forall (l1 l2 : t), {l1 = l2} + {l1 <> l2} :=
    Classes.eq_dec.

  Definition eq_leibniz (x y : t) : eq x y -> x = y := id.
End IntLevelExpr.

Module IntLevelExprSet.
  Include MSetList.MakeWithLeibniz IntLevelExpr.

  Lemma reflect_eq : ReflectEq t.
  Proof.
    refine {| eqb := equal |}.
    intros x y. have := (equal_spec x y).
    destruct equal => //; constructor.
    now apply eq_leibniz, H.
    intros ->. destruct H. now forward H0 by reflexivity.
  Qed.
End IntLevelExprSet.

Module IntLevelSet := MSetAVL.Make IntLevel.

Module IntLevelMap.
  Module OT := FMapOrderedType_from_UsualOrderedType IntLevel.
  Include FMapAVL.Make OT.
End IntLevelMap.

Module IntLS.
  Module Level := IntLevel.
  Module LevelSet := IntLevelSet.
  Module LevelExpr := IntLevelExpr.
  Module LevelExprSet := IntLevelExprSet.
  Module LevelMap := IntLevelMap.
  Module NES := NonEmptyLevelExprSet IntLevel Q IntLevelSet IntLevelExpr
    IntLevelExprSet.
End IntLS.

(** Loop checking on integer levels. *)
Module IntLoopCheck := LoopChecking IntLS.
