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
From MetaRocq.Utils Require PatriciaMap.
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

(** Maps on ids: a Patricia tree for the small ids, the common case, and
    an AVL tree for the large ones. *)
Module IntLevelMap <: FMapOTInterface IntLevel.
  Local Set Implicit Arguments.
  Local Unset Strict Implicit.

  (** Lemmas on association lists. *)
  Lemma InA_eqke_iff {K V : Type} (l : list (K * V)) p :
    InA (fun p p' => fst p = fst p' /\ snd p = snd p') p l <-> In p l.
  Proof.
    induction l as [|a l ih]; cbn.
    - split => h; [inversion h|contradiction].
    - rewrite InA_cons ih. destruct p, a; cbn.
      split; intros [h|h]; auto.
      + left. destruct h; congruence.
      + left. now inversion h.
  Qed.

  Lemma Sorted_app {A} (R : A -> A -> Prop) l1 l2 :
    Sorted R l1 -> Sorted R l2 ->
    (forall x y, In x l1 -> In y l2 -> R x y) -> Sorted R (l1 ++ l2).
  Proof.
    induction l1 as [|a l1 ih]; cbn => // s1 s2 h.
    apply Sorted_inv in s1 as [s1 hd].
    constructor.
    - apply ih => // x y hx hy. apply h => //. now right.
    - destruct l1 as [|b l1]; cbn.
      + destruct l2 as [|c l2]; constructor. apply h; cbn; auto.
      + constructor. now inversion hd.
  Qed.

  Lemma Sorted_map {A B} (R : A -> A -> Prop) (R' : B -> B -> Prop)
    (f : A -> B) l :
    (forall x y, R x y -> R' (f x) (f y)) ->
    Sorted R l -> Sorted R' (List.map f l).
  Proof.
    intros hf s. induction s as [|a l s ih hd]; cbn; constructor => //.
    destruct hd; cbn; constructor. now apply hf.
  Qed.

  Lemma fold_left_map' {A B C} (f : A -> B -> A) (g : C -> B) l a :
    fold_left f (List.map g l) a = fold_left (fun a x => f a (g x)) l a.
  Proof. by elim: l a => //= x l ih a. Qed.

  Module OT := FMapOrderedType_from_UsualOrderedType IntLevel.
  Module E := OT.
  Module P := PatriciaMap.Make.
  Module ZM := FMapAVL.Make Z_as_OT.
  Module KO := OrderedType.KeyOrderedType OT.

  Definition key := IntLevel.t.

  #[universes(template)]
  Record t_ (elt : Type) := Mk { small : P.t elt; large : ZM.t elt }.
  Definition t := t_.

  Section Elt.
  Variable elt elt' elt'' : Type.
  Implicit Types m : t elt.
  Implicit Types x y : key.
  Implicit Types e : elt.

  Definition empty : t elt := Mk (P.empty elt) (ZM.empty elt).
  Definition is_empty m : bool :=
    P.is_empty (small m) && ZM.is_empty (large m).
  Definition add x e m : t elt :=
    match x with
    | Small i => Mk (P.add i e (small m)) (large m)
    | Large z => Mk (small m) (ZM.add z e (large m))
    end.
  Definition remove x m : t elt :=
    match x with
    | Small i => Mk (P.remove i (small m)) (large m)
    | Large z => Mk (small m) (ZM.remove z (large m))
    end.
  Definition mem x m : bool :=
    match x with
    | Small i => P.mem i (small m)
    | Large z => ZM.mem z (large m)
    end.
  Definition find x m : option elt :=
    match x with
    | Small i => P.find i (small m)
    | Large z => ZM.find z (large m)
    end.
  Definition map (f : elt -> elt') m : t elt' :=
    Mk (P.map f (small m)) (ZM.map f (large m)).
  Definition mapi (f : key -> elt -> elt') m : t elt' :=
    Mk (P.mapi (fun i => f (Small i)) (small m))
      (ZM.mapi (fun z => f (Large z)) (large m)).
  Definition map2 (f : option elt -> option elt' -> option elt'') m
    (m' : t elt') : t elt'' :=
    Mk (P.map2 f (small m) (small m')) (ZM.map2 f (large m) (large m')).
  Definition elements m : list (key * elt) :=
    List.map (fun p => (Small (fst p), snd p)) (P.elements (small m)) ++
    List.map (fun p => (Large (fst p), snd p)) (ZM.elements (large m)).
  Definition cardinal m : nat :=
    P.cardinal (small m) + ZM.cardinal (large m).
  Definition fold (A : Type) (f : key -> elt -> A -> A) m (i : A) : A :=
    ZM.fold (fun z => f (Large z)) (large m)
      (P.fold (fun i => f (Small i)) (small m) i).
  Definition equal (cmp : elt -> elt -> bool) m m' : bool :=
    P.equal cmp (small m) (small m') && ZM.equal cmp (large m) (large m').

  Definition MapsTo x e m : Prop :=
    match x with
    | Small i => P.MapsTo i e (small m)
    | Large z => ZM.MapsTo z e (large m)
    end.
  Definition In x m : Prop := exists e, MapsTo x e m.
  Definition Empty m : Prop := forall a e, ~ MapsTo a e m.
  Definition eq_key (p p' : key * elt) := E.eq (fst p) (fst p').
  Definition eq_key_elt (p p' : key * elt) :=
    E.eq (fst p) (fst p') /\ snd p = snd p'.
  Definition lt_key (p p' : key * elt) := E.lt (fst p) (fst p').

  Lemma MapsTo_1 m x y e : E.eq x y -> MapsTo x e m -> MapsTo y e m.
  Proof. now intros ->. Qed.

  Lemma mem_1 m x : In x m -> mem x m = true.
  Proof.
    destruct x => -[e h]; [apply P.mem_1|apply ZM.mem_1]; now exists e.
  Qed.

  Lemma mem_2 m x : mem x m = true -> In x m.
  Proof.
    destruct x => h; [apply P.mem_2 in h|apply ZM.mem_2 in h]; exact h.
  Qed.

  Lemma empty_1 : Empty empty.
  Proof. intros [i|z] e; [apply P.empty_1|apply ZM.empty_1]. Qed.

  Lemma is_empty_1 m : Empty m -> is_empty m = true.
  Proof.
    intros h. apply andb_true_intro; split;
      [apply P.is_empty_1 => i e; exact (h (Small i) e)
      |apply ZM.is_empty_1 => z e; exact (h (Large z) e)].
  Qed.

  Lemma is_empty_2 m : is_empty m = true -> Empty m.
  Proof.
    move/andb_prop => [hs hl] [i|z] e;
      [exact (P.is_empty_2 hs (a:=i) (e:=e))
      |exact (ZM.is_empty_2 hl (a:=z) (e:=e))].
  Qed.

  Lemma add_1 m x y e : E.eq x y -> MapsTo y e (add x e m).
  Proof.
    intros <-; destruct x; [apply P.add_1|apply ZM.add_1]; reflexivity.
  Qed.

  Lemma add_2 m x y e e' : ~ E.eq x y -> MapsTo y e m ->
    MapsTo y e (add x e' m).
  Proof.
    destruct x as [i|z], y as [j|w] => ne;
      rewrite /MapsTo /add; cbn [small large] => h; try exact h;
      [eapply P.add_2; last exact h
      |eapply ZM.add_2; last exact h] => eq; apply: ne;
      congruence.
  Qed.

  Lemma add_3 m x y e e' : ~ E.eq x y -> MapsTo y e (add x e' m) ->
    MapsTo y e m.
  Proof.
    destruct x as [i|z], y as [j|w] => ne;
      rewrite /MapsTo /add; cbn [small large] => h; try exact h;
      [eapply P.add_3; last exact h
      |eapply ZM.add_3; last exact h] => eq; apply: ne;
      congruence.
  Qed.

  Lemma remove_1 m x y : E.eq x y -> ~ In y (remove x m).
  Proof.
    intros <-; destruct x; [apply P.remove_1|apply ZM.remove_1]; reflexivity.
  Qed.

  Lemma remove_2 m x y e : ~ E.eq x y -> MapsTo y e m ->
    MapsTo y e (remove x m).
  Proof.
    destruct x as [i|z], y as [j|w] => ne;
      rewrite /MapsTo /remove; cbn [small large] => h; try exact h;
      [eapply P.remove_2; last exact h
      |eapply ZM.remove_2; last exact h] => eq; apply: ne;
      congruence.
  Qed.

  Lemma remove_3 m x y e : MapsTo y e (remove x m) -> MapsTo y e m.
  Proof.
    destruct x as [i|z], y as [j|w];
      rewrite /MapsTo /remove; cbn [small large] => h; try exact h;
      [eapply P.remove_3|eapply ZM.remove_3]; exact h.
  Qed.

  Lemma find_1 m x e : MapsTo x e m -> find x m = Some e.
  Proof. destruct x; [apply P.find_1|apply ZM.find_1]. Qed.

  Lemma find_2 m x e : find x m = Some e -> MapsTo x e m.
  Proof. destruct x; [apply P.find_2|apply ZM.find_2]. Qed.

  Lemma In_elements m x e :
    List.In (x, e) (elements m) <-> MapsTo x e m.
  Proof.
    rewrite /elements in_app_iff !in_map_iff.
    destruct x as [i|z]; cbn.
    - rewrite /P.MapsTo. split.
      + intros [[[j e'] [[= <- <-] hin]]|[[w e'] [[=] _]]].
        apply P.elements_2. apply (InA_eqke_iff (P.elements (small m))).
        exact hin.
      + intros h. left. exists (i, e). split => //.
        apply (InA_eqke_iff (P.elements (small m))). now apply P.elements_1.
    - split.
      + intros [[[j e'] [[=] _]]|[[w e'] [[= <- <-] hin]]].
        apply ZM.elements_2. apply (InA_eqke_iff (ZM.elements (large m))).
        exact hin.
      + intros h. right. exists (z, e). split => //.
        apply (InA_eqke_iff (ZM.elements (large m))). now apply ZM.elements_1.
  Qed.

  Lemma elements_1 m x e :
    MapsTo x e m -> InA eq_key_elt (x, e) (elements m).
  Proof.
    intros h. apply (InA_eqke_iff (elements m) (x, e)).
    now apply In_elements.
  Qed.

  Lemma elements_2 m x e :
    InA eq_key_elt (x, e) (elements m) -> MapsTo x e m.
  Proof.
    intros h. apply In_elements. exact (proj1 (InA_eqke_iff _ _) h).
  Qed.

  Lemma lt_Small i j : (Uint63.to_Z i < Uint63.to_Z j)%Z ->
    IntLevel.lt (Small i) (Small j).
  Proof.
    intros h. rewrite /IntLevel.lt /IntLevel.compare UGlobal.compare_uid_spec
      Uint63.compare_spec. now apply Z.compare_lt_iff.
  Qed.

  Lemma elements_3 m : sort lt_key (elements m).
  Proof.
    apply Sorted_app.
    - eapply Sorted_map; last exact (P.elements_3 (small m)).
      intros [i ?] [j ?]; apply lt_Small.
    - eapply Sorted_map; last exact (ZM.elements_3 (large m)).
      intros [i ?] [j ?] h; cbn in h |- *.
      now apply Z.compare_lt_iff.
    - intros [x ?] [y ?]; rewrite !in_map_iff.
      intros [[i ?] [[= <- _] _]] [[z ?] [[= <- _] _]]. reflexivity.
  Qed.

  Lemma elements_3w m : NoDupA eq_key (elements m).
  Proof. exact (KO.Sort_NoDupA (elements_3 m)). Qed.

  Lemma cardinal_1 m : cardinal m = length (elements m).
  Proof.
    rewrite /cardinal /elements length_app !length_map.
    now rewrite P.cardinal_1 ZM.cardinal_1.
  Qed.

  Lemma fold_1 m (A : Type) (i : A) (f : key -> elt -> A -> A) :
    fold f m i =
    fold_left (fun a p => f (fst p) (snd p) a) (elements m) i.
  Proof.
    rewrite /fold /elements fold_left_app !fold_left_map'.
    now rewrite ZM.fold_1 P.fold_1.
  Qed.

  Definition Equal m m' := forall y, find y m = find y m'.
  Definition Equiv (eq_elt : elt -> elt -> Prop) m m' :=
    (forall k, In k m <-> In k m') /\
    (forall k e e', MapsTo k e m -> MapsTo k e' m' -> eq_elt e e').
  Definition Equivb (cmp : elt -> elt -> bool) := Equiv (Cmp cmp).

  Lemma Equivb_split cmp m m' :
    Equivb cmp m m' <->
    P.Equivb cmp (small m) (small m') /\
    ZM.Equivb cmp (large m) (large m').
  Proof.
    split.
    - intros [hin hmt]. split; split.
      + intros i. exact (hin (Small i)).
      + intros i. exact (hmt (Small i)).
      + intros z. exact (hin (Large z)).
      + intros z. exact (hmt (Large z)).
    - intros [[hin hmt] [hin' hmt']]. split.
      + intros [i|z]; [exact (hin i)|exact (hin' z)].
      + intros [i|z]; [exact (hmt i)|exact (hmt' z)].
  Qed.

  Lemma equal_1 m m' cmp : Equivb cmp m m' -> equal cmp m m' = true.
  Proof.
    move/Equivb_split => [hs hl]. apply andb_true_intro.
    split; [now apply P.equal_1|now apply ZM.equal_1].
  Qed.

  Lemma equal_2 m m' cmp : equal cmp m m' = true -> Equivb cmp m m'.
  Proof.
    move/andb_prop => [hs hl]. apply Equivb_split.
    split; [now apply P.equal_2|now apply ZM.equal_2].
  Qed.

  End Elt.

  Lemma map_1 (elt elt' : Type) (m : t elt) x e (f : elt -> elt') :
    MapsTo x e m -> MapsTo x (f e) (map f m).
  Proof. destruct x; [apply P.map_1|apply ZM.map_1]. Qed.

  Lemma map_2 (elt elt' : Type) (m : t elt) x (f : elt -> elt') :
    In x (map f m) -> In x m.
  Proof. destruct x; [apply P.map_2|apply ZM.map_2]. Qed.

  Lemma mapi_1 (elt elt' : Type) (m : t elt) x e (f : key -> elt -> elt') :
    MapsTo x e m ->
    exists y, E.eq y x /\ MapsTo x (f y e) (mapi f m).
  Proof.
    destruct x as [i|z] => h.
    - destruct (P.mapi_1 (fun i => f (Small i)) h) as [j [hj h']].
      hnf in hj; subst j. now exists (Small i).
    - destruct (ZM.mapi_1 (fun z => f (Large z)) h) as [w [hw h']].
      hnf in hw; subst w. now exists (Large z).
  Qed.

  Lemma mapi_2 (elt elt' : Type) (m : t elt) x (f : key -> elt -> elt') :
    In x (mapi f m) -> In x m.
  Proof. destruct x; [apply P.mapi_2|apply ZM.mapi_2]. Qed.

  Lemma map2_1 (elt elt' elt'' : Type) (m : t elt) (m' : t elt') x
    (f : option elt -> option elt' -> option elt'') :
    In x m \/ In x m' ->
    find x (map2 f m m') = f (find x m) (find x m').
  Proof. destruct x; [apply P.map2_1|apply ZM.map2_1]. Qed.

  Lemma map2_2 (elt elt' elt'' : Type) (m : t elt) (m' : t elt') x
    (f : option elt -> option elt' -> option elt'') :
    In x (map2 f m m') -> In x m \/ In x m'.
  Proof. destruct x; [apply P.map2_2|apply ZM.map2_2]. Qed.

  (** These test the kind of the key: keep [cbn] from unfolding them on
      concrete keys. *)
  #[global] Arguments MapsTo : simpl never.
  #[global] Arguments find : simpl never.
  #[global] Arguments mem : simpl never.
  #[global] Arguments add : simpl never.
  #[global] Arguments remove : simpl never.
End IntLevelMap.

(** Sets of ids, as maps to [unit]: [mem] and [add] are those of the
    Patricia trees. The order on sets is the lexicographic order of their
    sorted lists of elements. *)
Module IntLevelSet <: LevelSet_fun IntLevel.
  Module E := IntLevel.
  Module M := IntLevelMap.
  Module ML := MSetList.MakeRaw IntLevel.

  Definition elt := IntLevel.t.
  Definition t := M.t unit.

  Definition empty : t := M.empty unit.
  Definition is_empty : t -> bool := @M.is_empty unit.
  Definition mem : elt -> t -> bool := @M.mem unit.
  Definition add x (s : t) : t := M.add x tt s.
  Definition singleton x : t := M.add x tt (M.empty unit).
  Definition remove : elt -> t -> t := @M.remove unit.
  Definition fold {A : Type} (f : elt -> A -> A) (s : t) (i : A) : A :=
    M.fold (fun k _ => f k) s i.
  (** The small ids are merged structurally; the large ones, never
      allocated in practice, are added one by one. *)
  Definition union (s s' : t) : t :=
    M.ZM.fold (fun z _ acc => add (Large z) acc) (M.large s)
      (M.Mk (M.P.union (M.small s) (M.small s')) (M.large s')).
  Definition inter (s s' : t) : t :=
    fold (fun x acc => if mem x s' then add x acc else acc) s empty.
  Definition diff (s s' : t) : t := fold remove s' s.
  Definition for_all (f : elt -> bool) (s : t) : bool :=
    fold (fun x b => b && f x) s true.
  Definition exists_ (f : elt -> bool) (s : t) : bool :=
    fold (fun x b => b || f x) s false.
  (** Inclusion and equality walk the trees of small ids along their
      common prefixes, and stop at the first difference. *)
  Definition subset (s s' : t) : bool :=
    if M.P.subset (M.small s) (M.small s') then
      M.ZM.fold (fun z _ b => b && M.ZM.mem z (M.large s')) (M.large s) true
    else false.
  Definition equal (s s' : t) : bool := M.equal (fun _ _ => true) s s'.
  Definition filter (f : elt -> bool) (s : t) : t :=
    fold (fun x acc => if f x then add x acc else acc) s empty.
  Definition partition (f : elt -> bool) (s : t) : t * t :=
    (filter f s, filter (fun x => negb (f x)) s).
  Definition cardinal : t -> nat := @M.cardinal unit.
  Definition elements (s : t) : list elt := List.map fst (M.elements s).
  Definition min_elt (s : t) : option elt := ML.min_elt (elements s).
  Definition max_elt (s : t) : option elt := ML.max_elt (elements s).
  Definition choose := min_elt.
  Definition compare (s s' : t) : comparison :=
    ML.compare (elements s) (elements s').

  Definition In x (s : t) : Prop := M.In x s.

  #[global] Instance In_compat : Proper (E.eq ==> Logic.eq ==> iff) In.
  Proof. by move=> x y -> s s' ->. Qed.

  Definition Equal s s' := forall a : elt, In a s <-> In a s'.
  Definition Subset s s' := forall a : elt, In a s -> In a s'.
  Definition Empty s := forall a : elt, ~ In a s.
  Definition For_all (P : elt -> Prop) s := forall x, In x s -> P x.
  Definition Exists (P : elt -> Prop) s := exists x, In x s /\ P x.
  Definition eq : t -> t -> Prop := Equal.

  #[global] Instance eq_equiv : Equivalence eq.
  Proof.
    split.
    - by move=> s a.
    - move=> s s' h a. by rewrite h.
    - move=> s s' s'' h h' a. by rewrite h h'.
  Qed.

  (** The elements, as a list. *)
  Lemma In_Small i s : In (Small i) s <-> M.P.In i (M.small s).
  Proof. reflexivity. Qed.

  Lemma In_Large z s : In (Large z) s <-> M.ZM.In z (M.large s).
  Proof. reflexivity. Qed.

  Lemma In_elements x s : In x s <-> List.In x (elements s).
  Proof.
    rewrite /In /elements in_map_iff. split.
    - intros [e h]. destruct e. apply M.elements_1 in h.
      exists (x, tt). split; first reflexivity.
      exact (proj1 (M.InA_eqke_iff (M.elements s) _) h).
    - intros [[k []] [hk h]]. cbn in hk. subst k. exists tt.
      apply M.elements_2.
      exact (proj2 (M.InA_eqke_iff (M.elements s) _) h).
  Qed.

  Lemma InA_eq_iff {A} (l : list A) x : InA Logic.eq x l <-> List.In x l.
  Proof.
    rewrite InA_alt. split; [by move=> [y [-> h]]|by exists x].
  Qed.

  Lemma elements_spec1 s x : InA E.eq x (elements s) <-> In x s.
  Proof. by rewrite In_elements InA_eq_iff. Qed.

  Lemma elements_spec2 s : sort E.lt (elements s).
  Proof.
    apply: M.Sorted_map; last exact (M.elements_3 s).
    by move=> [? ?] [? ?].
  Qed.

  #[global] Instance elements_Ok s : ML.Ok (elements s).
  Proof. exact (proj1 (ML.isok_iff _) (elements_spec2 s)). Qed.

  Lemma elements_spec2w s : NoDupA E.eq (elements s).
  Proof.
    eapply SortA_NoDupA; last exact (elements_spec2 s);
      typeclasses eauto.
  Qed.

  Lemma eq_elements s s' : eq s s' <-> ML.eq (elements s) (elements s').
  Proof.
    split => h a.
    - rewrite !elements_spec1. exact (h a).
    - rewrite -!elements_spec1. exact (h a).
  Qed.

  Lemma fold_elements {A : Type} (i : A) (f : elt -> A -> A) s :
    fold f s i = fold_left (flip f) (elements s) i.
  Proof. by rewrite /fold M.fold_1 /elements M.fold_left_map'. Qed.

  (** Folds of a list of elements. *)
  Lemma In_fold_add l (acc : t) x :
    In x (fold_left (flip add) l acc) <-> List.In x l \/ In x acc.
  Proof.
    elim: l acc => [|y l ih] acc /=; first by intuition auto.
    rewrite ih /flip /add /In. split.
    - move=> [h|[[] h]]; first by auto.
      destruct (IntLevel.eq_dec y x) as [<-|ne]; first by auto.
      right. exists tt. exact (M.add_3 ne h).
    - move=> [[<-|h]|[[] h]].
      + right. exists tt. by apply M.add_1.
      + by left.
      + destruct (IntLevel.eq_dec y x) as [<-|ne].
        * right. exists tt. by apply M.add_1.
        * right. exists tt. by apply M.add_2.
  Qed.

  Lemma In_fold_filter (f : elt -> bool) l (acc : t) x :
    In x (fold_left (flip (fun x acc => if f x then add x acc else acc))
      l acc) <-> (List.In x l /\ f x) \/ In x acc.
  Proof.
    elim: l acc => [|y l ih] acc /=; first by intuition auto.
    rewrite ih /flip. case hy: (f y).
    - rewrite /add /In. split.
      + move=> [h|[[] h]]; first by intuition auto.
        destruct (IntLevel.eq_dec y x) as [<-|ne]; first by intuition auto.
        right. exists tt. exact (M.add_3 ne h).
      + move=> [[[<-|h] fx]|[[] h]].
        * right. exists tt. by apply M.add_1.
        * by left.
        * destruct (IntLevel.eq_dec y x) as [<-|ne].
          -- right. exists tt. by apply M.add_1.
          -- right. exists tt. by apply M.add_2.
    - split.
      + move=> [[h fx]|h]; by intuition auto.
      + move=> [[[<-|h] fx]|h]; [by rewrite hy in fx|by intuition auto|].
        by right.
  Qed.

  Lemma In_fold_remove l (acc : t) x :
    In x (fold_left (flip remove) l acc) <-> ~ List.In x l /\ In x acc.
  Proof.
    elim: l acc => [|y l ih] acc /=; first by intuition auto.
    rewrite ih /flip /remove /In. split.
    - move=> [nin [[] h]]. split.
      + move=> [e|hin]; last exact: nin hin. subst y.
        exact (M.remove_1 (m:=acc) (@eq_refl _ x) (ex_intro _ tt h)).
      + exists tt. exact (M.remove_3 h).
    - move=> [nin [[] h]]. split; first by intuition auto.
      exists tt. apply M.remove_2 => // e. by apply: nin; left.
  Qed.

  Lemma fold_and (f : elt -> bool) l b :
    fold_left (flip (fun x b => b && f x)) l b =
    b && forallb f l.
  Proof.
    elim: l b => [|y l ih] b /=; first by rewrite andbT.
    by rewrite ih /flip andbA.
  Qed.

  Lemma fold_or (f : elt -> bool) l b :
    fold_left (flip (fun x b => b || f x)) l b =
    b || existsb f l.
  Proof.
    elim: l b => [|y l ih] b /=; first by rewrite orbF.
    by rewrite ih /flip orbA.
  Qed.

  Section Spec.
  Variable s s' : t.
  Variable x y : elt.
  Variable f : elt -> bool.

  Lemma mem_spec : mem x s = true <-> In x s.
  Proof. split; [apply M.mem_2|apply M.mem_1]. Qed.

  Lemma empty_spec : Empty empty.
  Proof. move=> a [e h]. exact (M.empty_1 h). Qed.

  Lemma is_empty_spec : is_empty s = true <-> Empty s.
  Proof.
    split.
    - move=> /M.is_empty_2 h a [e h']. exact: h h'.
    - move=> h. apply M.is_empty_1 => a e h'. apply: (h a). by exists e.
  Qed.

  Lemma add_spec : In y (add x s) <-> E.eq y x \/ In y s.
  Proof.
    rewrite /In /add /E.eq /IntLevel.eq. split.
    - move=> [[] h]. destruct (IntLevel.eq_dec x y) as [->|ne]; first by left.
      right. exists tt. exact (M.add_3 ne h).
    - move=> [->|[[] h]]; exists tt; first by apply M.add_1.
      destruct (IntLevel.eq_dec x y) as [->|ne]; first by apply M.add_1.
      by apply M.add_2.
  Qed.

  Lemma remove_spec : In y (remove x s) <-> In y s /\ ~ E.eq y x.
  Proof.
    rewrite /In /remove /E.eq /IntLevel.eq. split.
    - move=> [[] h]. split; first by exists tt; exact (M.remove_3 h).
      move=> e; subst y.
      exact (M.remove_1 (m:=s) (@eq_refl _ x) (ex_intro _ tt h)).
    - move=> [[[] h] ne]. exists tt. apply M.remove_2 => // e. by apply ne.
  Qed.

  Lemma singleton_spec : In y (singleton x) <-> E.eq y x.
  Proof.
    rewrite /In /singleton /E.eq /IntLevel.eq. split.
    - move=> [[] h]. destruct (IntLevel.eq_dec x y) as [->|ne] => //.
      case: (M.empty_1 (M.add_3 ne h)).
    - move=> ->. exists tt. by apply M.add_1.
  Qed.
  End Spec.

  Section Spec2.
  Variable s s' : t.
  Variable x : elt.
  Variable f : elt -> bool.
  Notation compatb := (Proper (E.eq ==> Logic.eq)) (only parsing).

  Lemma union_spec : In x (union s s') <-> In x s \/ In x s'.
  Proof using Type.
    rewrite /union.
    have -> : forall acc, M.ZM.fold (fun z _ acc => add (Large z) acc)
        (M.large s) acc =
      fold_left (flip add)
        (List.map (fun p => Large (fst p)) (M.ZM.elements (M.large s))) acc.
    { move=> acc. by rewrite M.ZM.fold_1 M.fold_left_map'. }
    rewrite In_fold_add in_map_iff.
    destruct x as [i|z].
    - rewrite !In_Small /= M.P.union_In. split.
      + move=> [[p [e _]]|h]; [discriminate|exact h].
      + move=> h. by right.
    - rewrite !In_Large /=.
      have hz : (exists p, Large (fst p) = Large z /\
          List.In p (M.ZM.elements (M.large s))) <->
        M.ZM.In z (M.large s).
      { split.
        - move=> [[z' e] [/= [= ->] h]]. exists e. apply M.ZM.elements_2.
          exact (proj2 (M.InA_eqke_iff _ _) h).
        - move=> [e h]. exists (z, e). split => //.
          exact (proj1 (M.InA_eqke_iff _ _) (M.ZM.elements_1 h)). }
      by rewrite hz.
  Qed.

  Lemma inter_spec : In x (inter s s') <-> In x s /\ In x s'.
  Proof using Type.
    rewrite /inter fold_elements In_fold_filter -In_elements /is_true
      mem_spec.
    split.
    - move=> [h|h] //. case: (empty_spec x h).
    - move=> h. by left.
  Qed.

  Lemma diff_spec : In x (diff s s') <-> In x s /\ ~ In x s'.
  Proof using Type.
    rewrite /diff fold_elements In_fold_remove -In_elements.
    by split => -[h h'].
  Qed.

  Lemma cardinal_spec : cardinal s = length (elements s).
  Proof using Type.
    by rewrite /cardinal M.cardinal_1 /elements length_map.
  Qed.

  Lemma filter_spec : compatb f ->
    (In x (filter f s) <-> In x s /\ f x = true).
  Proof.
    move=> _. rewrite /filter fold_elements In_fold_filter -In_elements.
    have he := empty_spec x. intuition auto.
  Qed.

  Lemma for_all_spec : compatb f ->
    (for_all f s = true <-> For_all (fun x => f x = true) s).
  Proof.
    move=> _. rewrite /for_all fold_elements fold_and /= forallb_forall.
    split => h a; [rewrite In_elements|rewrite -In_elements]; exact: h.
  Qed.

  Lemma exists_spec : compatb f ->
    (exists_ f s = true <-> Exists (fun x => f x = true) s).
  Proof.
    move=> _. rewrite /exists_ fold_elements fold_or /= existsb_exists.
    split => -[a [h fa]]; exists a; split => //;
      [rewrite In_elements|rewrite -In_elements]; exact h.
  Qed.

  End Spec2.

  Section Spec2b.
  Variable s s' : t.
  Variable f : elt -> bool.
  Notation compatb := (Proper (E.eq ==> Logic.eq)) (only parsing).

  Lemma subset_large (L L' : M.ZM.t unit) :
    M.ZM.fold (fun z _ b => b && M.ZM.mem z L') L true = true <->
    forall z, M.ZM.In z L -> M.ZM.In z L'.
  Proof.
    rewrite M.ZM.fold_1.
    have -> : forall l b, fold_left (fun a (p : Z * unit) =>
        a && M.ZM.mem (fst p) L') l b =
      b && forallb (fun p => M.ZM.mem (fst p) L') l.
    { elim=> [|y l ih] b /=; first by rewrite andbT.
      by rewrite ih andbA. }
    rewrite /= forallb_forall. split.
    - move=> h z [e he]. apply M.ZM.mem_2, (h (z, e)).
      exact (proj1 (M.InA_eqke_iff _ _) (M.ZM.elements_1 he)).
    - move=> h [z e] hin /=. apply M.ZM.mem_1, h. exists e.
      apply M.ZM.elements_2. exact (proj2 (M.InA_eqke_iff _ _) hin).
  Qed.

  Lemma subset_spec : subset s s' = true <-> Subset s s'.
  Proof.
    rewrite /subset.
    have -> : forall b b', (if b then b' else false) = b && b'
      by case.
    rewrite andb_true_iff M.P.subset_spec subset_large. split.
    - move=> [hs hl] [i|z]; rewrite ?In_Small ?In_Large;
        [exact: hs|exact: hl].
    - move=> h. split => [i hi|z hz].
      + exact (proj1 (In_Small i s') (h _ (proj2 (In_Small i s) hi))).
      + exact (proj1 (In_Large z s') (h _ (proj2 (In_Large z s) hz))).
  Qed.

  End Spec2b.

  Section Spec2c.
  Variable s s' : t.
  Variable f : elt -> bool.
  Notation compatb := (Proper (E.eq ==> Logic.eq)) (only parsing).

  Lemma equal_spec : equal s s' = true <-> Equal s s'.
  Proof.
    split.
    - move/M.equal_2 => [h _] a. exact: h.
    - move=> h. apply M.equal_1. split; first exact: h.
      by move=> a e e' _ _.
  Qed.

  Lemma partition_spec1 : compatb f ->
    Equal (fst (partition f s)) (filter f s).
  Proof. by move=> _ a. Qed.

  Lemma partition_spec2 : compatb f ->
    Equal (snd (partition f s)) (filter (fun x => negb (f x)) s).
  Proof. by move=> _ a. Qed.
  End Spec2c.

  Lemma fold_spec (s : t) (A : Type) (i : A) (f : elt -> A -> A) :
    fold f s i = fold_left (flip f) (elements s) i.
  Proof. exact: fold_elements. Qed.

  Definition eq_dec (s s' : t) : {eq s s'} + {~ eq s s'}.
  Proof.
    case h: (equal s s').
    - left. exact (proj1 (equal_spec s s') h).
    - right => e. move: (proj2 (equal_spec s s') e). by rewrite h.
  Defined.

  (** The order on sets. *)
  Definition lt (s s' : t) : Prop := ML.lt (elements s) (elements s').

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    split.
    - move=> s h.
      exact (@StrictOrder_Irreflexive _ _ ML.lt_strorder (elements s) h).
    - move=> s s' s'' h h'.
      exact (@StrictOrder_Transitive _ _ ML.lt_strorder _ _ _ h h').
  Qed.

  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof.
    move=> s1 s2 /eq_elements e s3 s4 /eq_elements e'.
    exact (@ML.lt_compat _ _ e _ _ e').
  Qed.

  Lemma compare_spec s s' : CompSpec eq lt s s' (compare s s').
  Proof.
    rewrite /compare.
    destruct (@ML.compare_spec (elements s) (elements s') _ _);
      constructor => //. by apply/eq_elements.
  Qed.

  Section Spec3.
  Variable s s' : t.
  Variable x y : elt.

  Lemma min_elt_spec1 : min_elt s = Some x -> In x s.
  Proof. move=> /ML.min_elt_spec1. by rewrite /ML.In elements_spec1. Qed.

  Lemma min_elt_spec2 : min_elt s = Some x -> In y s -> ~ E.lt y x.
  Proof.
    move=> h. rewrite -elements_spec1. exact: ML.min_elt_spec2 h.
  Qed.

  Lemma min_elt_spec3 : min_elt s = None -> Empty s.
  Proof.
    move=> /ML.min_elt_spec3 h a. rewrite -elements_spec1. exact: h.
  Qed.

  Lemma max_elt_spec1 : max_elt s = Some x -> In x s.
  Proof. move=> /ML.max_elt_spec1. by rewrite /ML.In elements_spec1. Qed.

  Lemma max_elt_spec2 : max_elt s = Some x -> In y s -> ~ E.lt x y.
  Proof.
    move=> h. rewrite -elements_spec1. exact: ML.max_elt_spec2 h.
  Qed.

  Lemma max_elt_spec3 : max_elt s = None -> Empty s.
  Proof.
    move=> /ML.max_elt_spec3 h a. rewrite -elements_spec1. exact: h.
  Qed.

  Lemma choose_spec1 : choose s = Some x -> In x s.
  Proof. exact: min_elt_spec1. Qed.

  Lemma choose_spec2 : choose s = None -> Empty s.
  Proof. exact: min_elt_spec3. Qed.

  Lemma choose_spec3 : choose s = Some x -> choose s' = Some y ->
    Equal s s' -> E.eq x y.
  Proof.
    move=> h h' /eq_elements e.
    exact (@ML.choose_spec3 (elements s) (elements s') x y _ _ h h' e).
  Qed.
  End Spec3.
End IntLevelSet.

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
