From Stdlib Require Import OrdersAlt Structures.OrdersEx MSetList MSetAVL MSetFacts MSetProperties MSetDecide FMapAVL.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils MRMSets MRFSets NonEmptyLevelExprSet MRClasses.
From MetaRocq.Common Require Import BasicAst config UnivConstraintType.
From Stdlib Require Import ssreflect.
From Stdlib Require Uint63 PString.
From MetaRocq.Utils Require Show.
(** Only the numeral notation: Uint63 also defines a [φ] notation. *)
Export (notations) PrimInt63.
Export PrimString.PStringNotations.

Local Open Scope nat_scope.
Local Open Scope string_scope2.

Implicit Types (cf : checker_flags).

Ltac absurd :=
  match goal with
  | [H: ~ True |- _] => elim (H I)
  | [H : False |- _] => elim H
  | H: is_true false |- _ => discriminate H
  | |- False -> _ => let H := fresh in intro H; elim H
  | |- _ -> False -> _ => let H := fresh in intros ? H; elim H
  | |- is_true false -> _ => let H := fresh in intro H; discriminate H
  | |- _ -> is_true false -> _ => let H := fresh in intros ? H; discriminate H
  end.
#[global]
Hint Extern 10 => absurd : core.

(** * Primitive strings, compared natively *)

Module PStringOT <: UsualOrderedType.
  Definition t := PrimString.string.
  Definition eq : t -> t -> Prop := eq.
  Definition eq_equiv : Equivalence eq := _.
  Definition compare : t -> t -> comparison := PrimString.compare.
  Definition lt (x y : t) : Prop := compare x y = Lt.

  Lemma compare_refl x : compare x x = Eq.
  Proof. apply PString.compare_refl. Qed.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    split.
    - intros x h. unfold lt in h. now rewrite compare_refl in h.
    - intros x y z. apply PString.compare_trans.
  Qed.

  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x y e z w e'. unfold eq in *; subst. reflexivity. Qed.

  Lemma compare_spec x y : CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof.
    unfold lt, compare.
    destruct (PrimString.compare x y) eqn:h; constructor; auto.
    - now apply PString.compare_eq.
    - now rewrite PString.compare_antisym h.
  Qed.

  Definition eq_dec (x y : t) : {x = y} + {x <> y}.
  Proof.
    destruct (PrimString.compare x y) eqn:h;
      [left; now apply PString.compare_eq | right | right];
      intros e; subst; now rewrite PString.compare_refl in h.
  Defined.

  Definition eqb (x y : t) : bool :=
    match compare x y with Eq => true | _ => false end.

  #[global, program] Instance reflect_pstring : ReflectEq t := { eqb := eqb }.
  Next Obligation.
    rewrite /eqb. destruct (compare_spec x y); constructor; auto;
      intros e; subst; now apply irreflexivity in H.
  Qed.

  (** Conversions from and to bytestrings, for parsing and printing. *)
  Definition char63_of_byte (b : Byte.byte) : PrimString.char63 :=
    Uint63.of_Z (Z.of_nat (Byte.to_nat b)).

  Fixpoint of_string (s : string) : t :=
    match s with
    | String.EmptyString => ""%pstring
    | String.String b s =>
      PrimString.cat (PrimString.make 1%uint63 (char63_of_byte b))
        (of_string s)
    end.

  (* Not [Show.string_of_pstring], which prints the list of characters. *)
  Definition to_string (s : t) : string :=
    String.concat ""
      (List.map Show.char63_to_string (PrimStringAxioms.to_list s)).
End PStringOT.

(** Library names: lists of primitive strings, in reverse order. *)
Module PDirPathOT := ListOrderedType PStringOT.

(** * Global universes

  As in Rocq ([Univ.UGlobal]): the library (a dirpath of primitive
  strings, stored in reverse for faster discrimination), a process
  identifier and a unique number.
  The comparison starts with the unique number, which discriminates
  universes of the same library without looking at its name. *)
Module UGlobal.
  Record t :=
    make { library : list PrimString.string; process : string;
           uid : Uint63.int }.
  Derive NoConfusion for t.
  Arguments make library%_list process%_bs uid%_uint63.

  (** Uids are primitive 63-bit integers, as Rocq's, compared in
      constant time. [eqb] and [ltb] extract to [Uint63.equal] and
      [Uint63.lt], which OCaml inlines, unlike [Uint63.compare]. *)
  Definition compare_uid (n m : Uint63.int) : comparison :=
    if PrimInt63.eqb n m then Eq else if PrimInt63.ltb n m then Lt else Gt.

  Lemma compare_uid_spec n m : compare_uid n m = Uint63.compare n m.
  Proof.
    rewrite /compare_uid Uint63.compare_spec.
    destruct (PrimInt63.eqb n m) eqn:e.
    - apply Uint63.eqb_spec in e; subst. now rewrite Z.compare_refl.
    - destruct (PrimInt63.ltb n m) eqn:l.
      + apply Uint63.ltb_spec in l. symmetry; now apply Z.compare_lt_iff.
      + apply Uint63.eqb_false_spec in e.
        have nlt : ~ (Uint63.to_Z n < Uint63.to_Z m)%Z.
        { rewrite -Uint63.ltb_spec; congruence. }
        have neq : Uint63.to_Z n <> Uint63.to_Z m.
        { intros h; apply e, Uint63.to_Z_inj, h. }
        symmetry; apply Z.compare_gt_iff; lia.
  Qed.

  Lemma compare_uid_eq n m : compare_uid n m = Eq -> n = m.
  Proof.
    rewrite compare_uid_spec Uint63.compare_spec.
    intros h%Z.compare_eq_iff. now apply Uint63.to_Z_inj.
  Qed.

  Lemma compare_uid_refl n : compare_uid n n = Eq.
  Proof.
    rewrite compare_uid_spec Uint63.compare_spec. apply Z.compare_refl.
  Qed.

  Lemma compare_uid_sym n m : compare_uid m n = CompOpp (compare_uid n m).
  Proof.
    rewrite !compare_uid_spec !Uint63.compare_spec.
    apply Z.compare_antisym.
  Qed.

  Lemma compare_uid_trans n m k :
    compare_uid n m = Lt -> compare_uid m k = Lt -> compare_uid n k = Lt.
  Proof.
    rewrite !compare_uid_spec !Uint63.compare_spec !Z.compare_lt_iff.
    apply Z.lt_trans.
  Qed.

  Definition compare (u1 u2 : t) : comparison :=
    match compare_uid u1.(uid) u2.(uid) with
    | Eq =>
      match PDirPathOT.compare u1.(library) u2.(library) with
      | Eq => string_compare u1.(process) u2.(process)
      | c => c
      end
    | c => c
    end.

  Definition eq : t -> t -> Prop := eq.
  Definition eq_equiv : Equivalence eq := _.

  Inductive lt_ : t -> t -> Prop :=
  | lt_uid l p n l' p' n' :
    compare_uid n n' = Lt -> lt_ (make l p n) (make l' p' n')
  | lt_library l p n l' p' :
    PDirPathOT.lt l l' -> lt_ (make l p n) (make l' p' n)
  | lt_process l p n p' : StringOT.lt p p' -> lt_ (make l p n) (make l p' n).
  Derive Signature for lt_.

  Definition lt := lt_.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - intros [l p n] X; depelim X.
      * now rewrite compare_uid_refl in H.
      * now eapply irreflexivity in H.
      * now eapply irreflexivity in H.
    - intros x y z X1 X2; depelim X1; depelim X2.
      all: first [ now (apply lt_uid; eapply compare_uid_trans; eauto)
                 | now apply lt_uid
                 | now (apply lt_library; etransitivity; eauto)
                 | now apply lt_library
                 | now (apply lt_process; etransitivity; eauto) ].
  Qed.

  Definition lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof.
    intros x y e z t e'. unfold eq in *; subst. reflexivity.
  Qed.

  Definition compare_spec :
    forall x y : t, CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros [l p n] [l' p' n']; rewrite /compare /=.
    destruct (compare_uid n n') eqn:hn.
    2: now constructor; constructor.
    2: constructor; constructor; now rewrite compare_uid_sym hn.
    apply compare_uid_eq in hn; subst.
    destruct (PDirPathOT.compare_spec l l'); subst.
    2,3: constructor; now constructor.
    destruct (CompareSpec_string p p'); subst; constructor; auto;
      now constructor.
  Qed.

  Lemma compare_lt_lt x y : compare x y = Lt <-> lt x y.
  Proof.
    destruct (compare_spec x y); split; intros h; subst;
      try congruence; try assumption.
    - now apply irreflexivity in h.
    - exfalso. eapply (asymmetry (R := lt)); eassumption.
  Qed.

  Definition eqb (u1 u2 : t) : bool :=
    Uint63.eqb u1.(uid) u2.(uid) && ReflectEq.eqb u1.(library) u2.(library) &&
    ReflectEq.eqb u1.(process) u2.(process).

  #[global, program] Instance reflect_uglobal : ReflectEq t := { eqb := eqb }.
  Next Obligation.
    destruct x as [l p n], y as [l' p' n']; rewrite /eqb /=.
    destruct (Uint63.eqb n n') eqn:hn; cbn;
      [apply Uint63.eqb_spec in hn; subst|
       constructor; apply Uint63.eqb_false_spec in hn; congruence].
    destruct (ReflectEq.eqb_spec l l'); subst; cbn;
      [|constructor; congruence].
    destruct (ReflectEq.eqb_spec p p'); subst; constructor; congruence.
  Qed.

  Definition eq_dec : forall (u1 u2 : t), {u1 = u2} + {u1 <> u2} :=
    Classes.eq_dec.

  Definition eq_leibniz (x y : t) : eq x y -> x = y := id.

  Definition string_of_uid (n : Uint63.int) : string :=
    string_of_Z (Uint63.to_Z n).

  (** As [UGlobal.to_string] in Rocq 9.1. *)
  Definition to_string (u : t) : string :=
    string_of_dirpath (List.map PStringOT.to_string u.(library)) ^
    (if u.(process) == "" then "" else "." ^ u.(process)) ^
    "." ^ string_of_uid u.(uid).

  Fixpoint split_on_dots (s : string) : list string :=
    match s with
    | String.EmptyString => [String.EmptyString]
    | String.String b s =>
      let r := split_on_dots s in
      if Byte.eqb b Byte.x2e then String.EmptyString :: r
      else match r with
        | [] => [String.String b String.EmptyString]
        | x :: xs => String.String b x :: xs
        end
    end.

  Fixpoint N_of_digits (s : string) (acc : N) : option N :=
    match s with
    | String.EmptyString => Some acc
    | String.String b s =>
      let n := Byte.to_nat b in
      if (48 <=? n) && (n <=? 57) then
        N_of_digits s (acc * 10 + N.of_nat (n - 48))%N
      else None
    end.

  Definition N_of_string (s : string) : option N :=
    match s with
    | String.EmptyString => None
    | _ => N_of_digits s 0%N
    end.

  (** Parses ["Dp.uid"], as printed by [to_string] with an empty process:
      the last component is the unique number, the others the library. When
      the last component is not a number, the whole path is the library and
      the number is 0. *)
  Definition of_string (s : string) : t :=
    let comps := split_on_dots s in
    match List.rev comps with
    | last :: rdp =>
      match N_of_string last with
      | Some n =>
        make (List.map PStringOT.of_string rdp) "" (Uint63.of_Z (Z.of_N n))
      | None => make (List.map PStringOT.of_string (List.rev comps)) "" 0
      end
    | [] => make [] "" 0
    end.

  Example of_string_ex :
    of_string "Stdlib.Init.Datatypes.44" =
    make ["Datatypes"%pstring; "Init"%pstring; "Stdlib"%pstring] "" 44.
  Proof. reflexivity. Qed.

  Example to_string_of_string_ex :
    to_string (of_string "Stdlib.Init.Datatypes.44") =
    "Stdlib.Init.Datatypes.44".
  Proof. reflexivity. Qed.
End UGlobal.

(** * Valuations *)

(** A valuation gives a constant universe level (in nat) or +∞ for each
    universe variable (Level.t).
    It is >= 0 for polymorphic levels and > 0 for monomorphic / global levels.
    It is = 0 for the bottom universe ("Set").
    If a universe level [l] is mapped to +∞, then [max (l, ...) >= k] is trivial
    while [max (u_1, ... u_n)... >= l] is absurd (unless one of u_1 ... u_n is
    mapped to +∞ as well). *)
Record valuation :=
  { valuation_mono : UGlobal.t -> positive ;
    valuation_poly : nat -> nat }.

Class Evaluable (A : Type) := val : valuation -> A -> nat.

Record valuation_inf :=
  { valuation_inf_mono : UGlobal.t -> option positive ;
    valuation_inf_poly : nat -> option nat }.

Class EvaluableInf (A : Type) := val_inf : valuation_inf -> A -> option nat.

(** Levels are Set or Level or lvar *)
Module Level.
  Inductive t_ : Set :=
  | lzero
  | level (_ : UGlobal.t)
  | lvar (_ : nat) (* these are debruijn indices *).
  Derive NoConfusion for t_.

  Definition t := t_.

  Definition is_set (x : t) :=
    match x with
    | lzero => true
    | _ => false
    end.

  Definition is_var (l : t) :=
    match l with
    | lvar _ => true
    | _ => false
    end.

  Global Instance Evaluable : Evaluable t
    := fun v l => match l with
               | lzero =>  (0%nat)
               | level s => (Pos.to_nat (v.(valuation_mono) s))
               | lvar x => (v.(valuation_poly) x)
               end.

  Global Instance EvaluableInf : EvaluableInf t
    := fun v l => match l with
               | lzero => Some 0%nat
               | level s => (option_map Pos.to_nat (v.(valuation_inf_mono) s))
               | lvar x => (v.(valuation_inf_poly) x)
               end.

  Definition compare (l1 l2 : t) : comparison :=
    match l1, l2 with
    | lzero, lzero => Eq
    | lzero, _ => Lt
    | _, lzero => Gt
    | level s1, level s2 => UGlobal.compare s1 s2
    | level _, _ => Lt
    | _, level _ => Gt
    | lvar n, lvar m => Nat.compare n m
    end.

  Definition eq : t -> t -> Prop := eq.
  Definition eq_equiv : Equivalence eq := _.

  Inductive lt_ : t -> t -> Prop :=
  | ltSetLevel s : lt_ lzero (level s)
  | ltSetlvar n : lt_ lzero (lvar n)
  | ltLevelLevel s s' : UGlobal.lt s s' -> lt_ (level s) (level s')
  | ltLevellvar s n : lt_ (level s) (lvar n)
  | ltlvarlvar n n' : Nat.lt n n' -> lt_ (lvar n) (lvar n').
  Derive Signature for lt_.

  Definition lt := lt_.

  Definition lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - intros [| |] X; inversion X.
      now eapply irreflexivity in H1.
      eapply Nat.lt_irrefl; tea.
    - intros [| |] [| |] [| |] X1 X2;
        inversion X1; inversion X2; constructor.
      now transitivity s0.
      etransitivity; tea.
  Qed.

  Definition lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof.
    intros x y e z t e'. unfold eq in *; subst. reflexivity.
  Qed.

  Definition compare_spec :
    forall x y : t, CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros [] []; repeat constructor.
    - eapply CompareSpec_Proper.
      5: eapply UGlobal.compare_spec. 4: reflexivity.
      all: split; [now inversion 1|]. now intros ->.
      all: intro; now constructor.
    - eapply CompareSpec_Proper.
      5: eapply Nat.compare_spec. 4: reflexivity.
      all: split; [now inversion 1|]. now intros ->.
      all: intro; now constructor.
  Qed.

  Definition eq_level l1 l2 :=
    match l1, l2 with
    | Level.lzero, Level.lzero => true
    | Level.level     s1, Level.level     s2 => ReflectEq.eqb s1 s2
    | Level.lvar n1, Level.lvar n2 => ReflectEq.eqb n1 n2
    | _, _ => false
    end.

  #[global, program] Instance reflect_level : ReflectEq Level.t := {
    eqb := eq_level
  }.
  Next Obligation.
    destruct x, y.
    all: unfold eq_level.
    all: try solve [ constructor ; reflexivity ].
    all: try solve [ constructor ; discriminate ].
    - destruct (ReflectEq.eqb_spec t0 t1) ; nodec.
      constructor. f_equal. assumption.
    - destruct (ReflectEq.eqb_spec n n0) ; nodec.
      constructor. subst. reflexivity.
  Defined.

  Global Instance eqb_refl : @Reflexive Level.t eqb.
  Proof.
    intros x. apply ReflectEq.eqb_refl.
  Qed.

  Definition eqb := eq_level.

  Lemma eqb_spec l l' : reflect (eq l l') (eqb l l').
  Proof.
    apply reflectProp_reflect.
    now generalize (eqb_spec l l').
  Qed.

  Definition eq_leibniz (x y : t) : eq x y -> x = y := id.

  Definition eq_dec : forall (l1 l2 : t), {l1 = l2}+{l1 <> l2} := Classes.eq_dec.

  #[refine] Instance reflect_eq : ReflectEq t :=
    { ReflectEq.eqb := eqb }.
  Proof.
    intros x y. apply reflect_reflectProp, eqb_spec.
  Defined.

End Level.

Module LevelSet := MSetAVL.Make Level.
Module LevelSetFact := WFactsOn Level LevelSet.
Module LevelSetOrdProp := MSetProperties.OrdProperties LevelSet.
Module LevelSetProp := LevelSetOrdProp.P.
Module LevelSetDecide := LevelSetProp.Dec.
Module LevelSetExtraOrdProp := MSets.ExtraOrdProperties LevelSet LevelSetOrdProp.
Module LevelSetExtraDecide := MSetAVL.Decide Level LevelSet.
Module LS := LevelSet.

Ltac lsets := LevelSetDecide.fsetdec.
Notation "(=_lset)" := LevelSet.Equal (at level 0).
Infix "=_lset" := LevelSet.Equal (at level 70).
Notation "(==_lset)" := LevelSet.equal (at level 0).
Infix "==_lset" := LevelSet.equal (at level 30).

Section LevelSetMoreFacts.

  Definition LevelSet_pair x y
    := LevelSet.add y (LevelSet.singleton x).

  Lemma LevelSet_pair_In x y z :
    LevelSet.In x (LevelSet_pair y z) -> x = y \/ x = z.
  Proof.
    intro H. apply LevelSetFact.add_iff in H.
    destruct H; [intuition|].
    apply LevelSetFact.singleton_1 in H; intuition.
  Qed.

  Definition LevelSet_mem_union (s s' : LevelSet.t) x :
    LevelSet.mem x (LevelSet.union s s') <-> LevelSet.mem x s \/ LevelSet.mem x s'.
  Proof.
    rewrite LevelSetFact.union_b.
    apply orb_true_iff.
  Qed.

  Lemma LevelSet_In_fold_right_add x l :
    In x l <-> LevelSet.In x (fold_right LevelSet.add LevelSet.empty l).
  Proof.
    split.
    - induction l; simpl => //.
      intros [<-|H].
      * eapply LevelSet.add_spec; left; auto.
      * eapply LevelSet.add_spec; right; auto.
    - induction l; simpl => //.
      * now rewrite LevelSetFact.empty_iff.
      * rewrite LevelSet.add_spec. intuition auto.
  Qed.

  Lemma LevelSet_union_empty s : LevelSet.Equal (LevelSet.union LevelSet.empty s) s.
  Proof.
    intros x; rewrite LevelSet.union_spec. lsets.
  Qed.

  Lemma levelset_add_remove {l s} : LevelSet.add l (LevelSet.remove l s) =_lset LevelSet.add l s.
  Proof.
    intros l'. split. lsets.
    destruct (Classes.eq_dec l l'). subst.
    - move/LevelSet.add_spec => -[heq|hin] //; lsets.
    - move/LevelSet.add_spec => -[heq|hin] //; lsets.
  Qed.

  Lemma levelset_subset_add {ls ls' l} : LevelSet.Subset ls ls' -> LevelSet.Subset ls (LevelSet.add l ls').
  Proof.
    intros l' hin. lsets.
  Qed.

End LevelSetMoreFacts.

(* prop level is Prop or SProp *)
Module PropLevel.

  Inductive t := lSProp | lProp.
  Derive NoConfusion EqDec for t.
  (* Global Instance PropLevel_Evaluable : Evaluable t :=
    fun v l => match l with
              lSProp => -1
            | lProp => -1
            end. *)

  Definition compare (l1 l2 : t) : comparison :=
    match l1, l2 with
    | lSProp, lSProp  => Eq
    | lProp, lProp  => Eq
    | lProp, lSProp => Gt
    | lSProp, lProp => Lt
    end.

  Inductive lt_ : t -> t -> Prop :=
    ltSPropProp : lt_ lSProp lProp.

  Definition lt := lt_.

  Global Instance lt_strorder : StrictOrder lt.
  split.
  - intros n X. destruct n;inversion X.
  - intros n1 n2 n3 X1 X2. destruct n1,n2,n3;auto; try inversion X1;try inversion X2.
  Defined.

End PropLevel.

Module LevelExpr.
  Definition t := (Level.t * nat)%type.

  Global Instance Evaluable : Evaluable t
    := fun v l => (snd l + val v (fst l)).

  Global Instance EvaluableInf : EvaluableInf t
    := fun v l => option_map (Nat.add (snd l)) (val_inf v (fst l)).

  Definition succ (l : t) := (fst l, S (snd l)).

  Definition add (k : nat) (l : t) : t := (fst l, k + snd l).

  Definition level : t -> Level.t := fst.

  Definition get_level (e : t) : Level.t := fst e.

  Definition get_noprop (e : LevelExpr.t) := Some (fst e).

  Definition is_level (e : t) : bool :=
    match e with
    | (_, 0%nat) => true
    | _  => false
    end.

  Definition make (l : Level.t) : t := (l, 0%nat).

  Definition set : t := (Level.lzero, 0%nat).
  Definition type1 : t := (Level.lzero, 1%nat).

  Definition eq : t -> t -> Prop := eq.

  Definition eq_equiv : Equivalence eq := _.

  Inductive lt_ : t -> t -> Prop :=
  | ltLevelExpr1 l n n' : (n < n')%nat -> lt_ (l, n) (l, n')
  | ltLevelExpr2 l l' b b' : Level.lt l l' -> lt_ (l, b) (l', b').
  Derive Signature for lt_.
  Definition lt := lt_.

  Global Instance lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - intros x X; inversion X. subst. lia. subst.
      eapply Level.lt_strorder; eassumption.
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
      match Level.compare l1 l2 with
      | Eq => Nat.compare b1 b2
      | x => x
      end
    end.

  Definition compare_spec :
    forall x y : t, CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros [? ?] [? ?]; cbn; repeat constructor.
    destruct (Level.compare_spec t0 t1); repeat constructor; tas.
    subst.
    destruct (Nat.compare_spec n n0); repeat constructor; tas. congruence.
  Qed.

  Global Instance reflect_t : ReflectEq t := reflect_prod _ _ .

  Definition eq_dec : forall (l1 l2 : t), {l1 = l2} + {l1 <> l2} := Classes.eq_dec.

  Definition eq_leibniz (x y : t) : eq x y -> x = y := id.

  Lemma val_make v l
    : val v (LevelExpr.make l) = val v l.
  Proof.
    destruct l eqn:H; cbnr.
  Qed.

  Lemma val_make_npl v (l : Level.t)
    : val v (LevelExpr.make l) = val v l.
  Proof.
    destruct l; cbnr.
  Qed.

End LevelExpr.

Module LevelExprSet.
  Include MSetList.MakeWithLeibniz LevelExpr.

  #[program] Instance reflect_eq : ReflectEq t :=
    {| eqb := equal |}.
  Next Obligation.
    have := (equal_spec x y).
    destruct equal => //; constructor.
    now apply eq_leibniz, H.
    intros ->. destruct H. now forward H0 by reflexivity.
  Qed.

End LevelExprSet.

Module LevelExprSetFact := WFactsOn LevelExpr LevelExprSet.
Module LevelExprSetOrdProp := MSetProperties.OrdProperties LevelExprSet.
Module LevelExprSetProp := LevelExprSetOrdProp.P.
Module LevelExprSetDecide := LevelExprSetProp.Dec.
Module LevelExprSetExtraOrdProp := MSets.ExtraOrdProperties LevelExprSet LevelExprSetOrdProp.

(* We have decidable equality w.r.t leibniz equality for sets of levels.
  This means concrete_sort also has a decidable equality. *)
#[global, program] Instance levelexprset_reflect : ReflectEq LevelExprSet.t :=
  { eqb := LevelExprSet.equal }.
Next Obligation.
  destruct (LevelExprSet.equal x y) eqn:e; constructor.
  eapply LevelExprSet.equal_spec in e.
  now eapply LevelExprSet.eq_leibniz.
  intros e'.
  subst y.
  pose proof (@LevelExprSetFact.equal_1 x x).
  forward H. reflexivity. congruence.
Qed.

#[global] Instance levelexprset_eq_dec : Classes.EqDec LevelExprSet.t := Classes.eq_dec.

Module UnivLvl.
  (** A universe level / an algebraic expression is a list of level expressions which is:
        - sorted
        - without duplicate
        - non empty *)
  Module Q <: Quantity.
    Include OrdersEx.Nat_as_OT.
    Import CommutativeMonoid.

    Instance comm_monoid : IsCommMonoid nat :=
      {| zero := 0%nat;
         one := 1%nat;
         add := Nat.add |}.

    Instance add_inj_eq n : Injective (add n) eq eq.
    Proof.
      red. intros x y; rewrite /eq /add //=. lia.
    Qed.

    Instance add_inj_lt n : Injective (add n) lt lt.
    Proof.
      red. intros x y; rewrite /eq /add //=. lia.
    Qed.

    Definition reflect_eq : ReflectEq t := _.
    Definition eq_leibniz x y : eq x y -> x = y := fun e => e.
  End Q.

  Module NES := NonEmptyLevelExprSet Level Q LevelSet LevelExpr LevelExprSet.
  Include NES.

  #[global] Instance eq_dec_ulvl0 : EqDec t := eq_dec.

  Definition eqb : t -> t -> bool := eqb.

  Definition make (e: LevelExpr.t) : t := singleton e.

  Definition of_level (l: Level.t) : t := singleton (LevelExpr.make l).

  #[deprecated(since = "1.4", note="use of_level instead")]
  Notation make' := of_level (only parsing).

  Lemma make'_inj l l' : of_level l = of_level l' -> l = l'.
  Proof.
    destruct l, l' => //=; now inversion 1.
  Qed.

  Definition exprs : t -> LevelExpr.t * list LevelExpr.t := to_nonempty_list.

  Global Instance Evaluable : Evaluable t
    := fun v u =>
      let '(e, u) := exprs u in
      List.fold_left (fun n e => Nat.max (val v e) n) u (val v e).

  Global Instance EvaluableInf : EvaluableInf t
    := fun v u =>
      let '(e, u) := exprs u in
      List.fold_left (fun n e => option_map2 Nat.max (val_inf v e) n) u (val_inf v e).

  (** Test if the universe is a lub of levels or contains +n's. *)
  Definition is_levels (u : t) : bool :=
    LevelExprSet.for_all LevelExpr.is_level u.

  (** Test if the universe is a level or an algebraic universe. *)
  Definition is_level (u : t) : bool :=
    (LevelExprSet.cardinal u =? 1)%nat && is_levels u.

  Definition zero := of_level Level.lzero.

  Definition succ : t -> t := map LevelExpr.succ.

  Definition plus (n : nat) : t -> t := map (LevelExpr.add n).

  Definition from_kernel_repr (e : Level.t * nat) (es : list (Level.t * nat)) : t
    := add_list es (UnivLvl.make e).

  (** The l.u.b. of 2 non-prop universe sets *)
  Definition sup : t -> t -> t := union.

  Definition get_is_level (u : t) : option Level.t :=
    match LevelExprSet.elements u with
    | [(l, 0%nat)] => Some l
    | _ => None
    end.

  Lemma val_make v e : val v (make e) = val v e.
  Proof. reflexivity. Qed.

  Lemma val_make' v l
    : val v (of_level l) = val v l.
  Proof. reflexivity. Qed.

  Definition lt : t -> t -> Prop := LevelExprSet.lt.
  Definition lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. unfold eq, lt. repeat intro; subst; try reflexivity. now rewrite H H0. Qed.
  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    cbv [lt]; constructor.
    { intros ? H. apply irreflexivity in H; assumption. }
    { intros ??? H1 H2; etransitivity; tea. }
  Qed.

  Definition fold_union (f : LevelExpr.t -> t) (u : t) :=
    let '(hd, tl) := to_nonempty_list u in
    List.fold_right (fun r u => sup (f r) u) (f hd) tl.

  Instance proper_fold_union f : Proper (NES.eq ==> NES.eq) (fold_union f).
  Proof.
    intros x y ?. apply NES.equal_exprsets. apply NES.equal_exprsets in H. subst x.
    reflexivity.
  Qed.

  Definition fold_union_singleton {f le} :
    fold_union f (singleton le) = f le.
  Proof.
    now cbn.
  Qed.

  Lemma in_fold_sup acc l :
    forall le, LevelExprSet.In le (fold_right sup acc l) <->
      LevelExprSet.In le acc \/ (exists le', In le' l /\ LevelExprSet.In le le').
  Proof.
    induction l; cbn.
    - intros le. firstorder.
    - intros le. rewrite LevelExprSet.union_spec.
      rewrite IHl. split.
      * intros [H|[H|H]].
        right. exists a. split => //. now left.
        now left.
        right. destruct H as [le' []]. exists le'; split => //. now right.
      * intros [H|[le' H]].
        right. now left.
        destruct H. destruct H. subst.
        now left.
        right. right. exists le'. split => //.
  Qed.

  Lemma in_map {le} {f} {u : NES.t} : In le (ListDef.map f (LevelExprSet.elements u)) <-> LevelExprSet.In le (map f u).
  Proof.
    rewrite map_spec.
    split.
    - intros hin. rewrite in_map_iff in hin. destruct hin as [x [<- hin]].
      exists x; split => //. now rewrite -LevelExprSet.elements_spec1 InA_In_eq.
    - intros [x [hin ->]]. rewrite in_map_iff. exists x. split => //.
      now rewrite -LevelExprSet.elements_spec1 InA_In_eq in hin.
  Qed.

  Definition fold_union_add {f le u} :
    fold_union f (add le u) = sup (f le) (fold_union f u).
  Proof.
    rewrite /fold_union.
    have hs := to_nonempty_list_spec (add le u).
    have hs' := to_nonempty_list_spec u.
    destruct to_nonempty_list.
    destruct to_nonempty_list.
    rewrite fold_right_map (fold_right_map _ _ (f p0)).
    apply equal_exprsets. intros le'.
    rewrite LevelExprSet.union_spec.
    rewrite !in_fold_sup.
    eapply (f_equal (List.map f)) in hs.
    eapply (f_equal (List.map f)) in hs'.
    cbn [List.map ListDef.map] in hs, hs'.
    have equ :
       LevelExprSet.In le' (f p) \/ (exists le'0 : t, In le'0 (ListDef.map f l) /\ LevelExprSet.In le' le'0) <->
       exists le, In le (f p :: ListDef.map f l) /\ LevelExprSet.In le' le.
    { firstorder. subst x. now left. }
    rewrite equ.
    have equ' :
       LevelExprSet.In le' (f p0) \/ (exists le'0 : t, In le'0 (ListDef.map f l0) /\ LevelExprSet.In le' le'0) <->
       exists le, In le (f p0 :: ListDef.map f l0) /\ LevelExprSet.In le' le.
    { firstorder. subst x. now left. }
    rewrite equ'. rewrite hs. rewrite hs'.
    split.
    - move=> [] lk. rewrite !in_map_iff.
      move=> [] [x] [] hfx /In_elements; rewrite add_spec => inadd inlk.
      subst lk.
      destruct inadd. subst x. now left. right.
      exists (f x). split => //. rewrite in_map_iff. exists x. split => //.
      now apply In_elements.
    - move=> [] fle.
      * exists (f le). split => //.
        rewrite in_map_iff. exists le. split => //.
        apply In_elements. apply LevelExprSet.add_spec; now left.
      * destruct fle as [le2 [hin hin']].
        exists le2. split => //.
        rewrite in_map_iff in hin. destruct hin as [x [hfx hin]]. subst le2.
        apply In_elements in hin. rewrite in_map_iff. exists x. split => //.
        rewrite -In_elements. apply LevelExprSet.add_spec; now right.
  Qed.

   Lemma fold_union_spec {f u} :
    forall le, LevelExprSet.In le (fold_union f u) <->
    exists le', LevelExprSet.In le' u /\ LevelExprSet.In le (f le').
  Proof.
    intros le.
    move: u le. clear; apply: elim.
    - intros le' u. cbn. split.
      * exists le'. split => //. now apply singleton_spec.
      * now move=> [] le [] /LevelExprSet.singleton_spec ->.
    - move=> le' x hin hnin inm.
      rewrite fold_union_add /sup union_spec hin.
      setoid_rewrite add_spec. firstorder.
      subst. now left.
  Qed.

  Definition concat_map := fold_union.

  Definition concat_map_singleton {f le} :
    concat_map f (singleton le) = f le.
  Proof.
    now cbn.
  Qed.

  Definition type0 : t := make LevelExpr.set.
  Definition type1 : t := make LevelExpr.type1.
End UnivLvl.

#[export] Existing Instance UnivLvl.reflect_eq.

Coercion UnivLvl.t_set : UnivLvl.t >-> LevelExprSet.t.

Ltac u :=
  change LevelSet.elt with Level.t in *;
  change (prod Level.t nat) with LevelExpr.t in *;
  change LevelExprSet.elt with LevelExpr.t in *.
  (* change UnivConstraintSet.elt with UnivConstraint.t in *. *)

Section UnivLvlValuation.
Import UnivLvl.

Lemma val_fold_right (u : UnivLvl.t) v :
  val v u = fold_right (fun e x => Nat.max (val v e) x) (val v (exprs u).1)
                       (List.rev (exprs u).2).
Proof.
  unfold val at 1, UnivLvl.Evaluable.
  destruct (exprs u).
  now rewrite fold_left_rev_right.
Qed.

Lemma val_In_le (u : UnivLvl.t) v e :
  LevelExprSet.In e u -> val v e <= val v u.
Proof.
  intro H. rewrite val_fold_right.
  apply UnivLvl.In_to_nonempty_list_rev in H. u.
  fold exprs in H; destruct (exprs u); cbn in *.
  destruct H as [H|H].
  - subst. induction (List.rev l); cbnr. lia.
  - induction (List.rev l); cbn; invs H.
    + u; lia.
    + specialize (IHl0 H0). lia.
Qed.

Lemma val_In_max (u : UnivLvl.t) v :
  exists e, LevelExprSet.In e u /\ val v e = val v u.
Proof.
  eapply iff_ex. {
    intro. eapply and_iff_compat_r. apply UnivLvl.In_to_nonempty_list_rev. }
  rewrite val_fold_right. fold exprs; destruct (exprs u) as [e l]; cbn in *.
  clear. u; induction (List.rev l); cbn.
  - exists e. split; cbnr. left; reflexivity.
  - destruct IHl0 as [e' [H1 H2]].
    destruct (Nat.max_dec (val v a) (fold_right (fun e0 x0 => Nat.max (val v e0) x0)
                                               (val v e) l0)) as [H|H];
      rewrite H; clear H.
    + exists a. split; cbnr. right. now constructor.
    + rewrite <- H2. exists e'. split; cbnr.
      destruct H1 as [H1|H1]; [now left|right]. now constructor 2.
Qed.

Lemma val_ge_caract (u : UnivLvl.t) v k :
  (forall e, LevelExprSet.In e u -> val v e <= k) <-> val v u <= k.
Proof.
  split.
  - eapply imp_iff_compat_r. {
      eapply iff_forall; intro. eapply imp_iff_compat_r.
      apply UnivLvl.In_to_nonempty_list_rev. }
    rewrite val_fold_right.
    fold exprs; destruct (exprs u) as [e l]; cbn; clear.
    u; induction (List.rev l); cbn.
    + intros H. apply H. left; reflexivity.
    + intros H.
      destruct (Nat.max_dec (val v a) (fold_right (fun e0 x => Nat.max (val v e0) x)
                                                 (val v e) l0)) as [H'|H'];
        rewrite H'; clear H'.
      * apply H. right. now constructor.
      * apply IHl0. intros x [H0|H0]; apply H. now left.
        right; now constructor 2.
  - intros H e He. eapply val_In_le in He. etransitivity; eassumption.
Qed.

Lemma val_le_caract (u : UnivLvl.t) v k :
  (exists e, LevelExprSet.In e u /\ k <= val v e) <-> k <= val v u.
Proof.
  split.
  - eapply imp_iff_compat_r. {
      eapply iff_ex; intro. eapply and_iff_compat_r. apply UnivLvl.In_to_nonempty_list_rev. }
    rewrite val_fold_right.
    fold exprs; destruct (exprs u) as [e l]; cbn; clear.
    u; induction (List.rev l); cbn.
    + intros H. destruct H as [e' [[H1|H1] H2]].
      * now subst.
      * invs H1.
    + intros [e' [[H1|H1] H2]].
      * forward IHl0; [|lia]. exists e'. split; tas. left; assumption.
      * invs H1.
        -- u; lia.
        -- forward IHl0; [|lia]. exists e'. split; tas. right; assumption.
  - intros H. destruct (val_In_max u v) as [e [H1 H2]].
    exists e. rewrite H2; split; assumption.
Qed.



Lemma val_caract (u : UnivLvl.t) v k :
  val v u = k
  <-> (forall e, LevelExprSet.In e u -> val v e <= k)
    /\ exists e, LevelExprSet.In e u /\ val v e = k.
Proof.
  split.
  - intros <-; split.
    + apply val_In_le.
    + apply val_In_max.
  - intros [H1 H2].
    apply val_ge_caract in H1.
    assert (k <= val v u); [clear H1|lia].
    apply val_le_caract. destruct H2 as [e [H2 H2']].
    exists e. split; tas. lia.
Qed.

Lemma val_add v e (s: UnivLvl.t)
  : val v (UnivLvl.add e s) = Nat.max (val v e) (val v s).
Proof.
  apply val_caract. split.
  - intros e' H. apply LevelExprSet.add_spec in H. destruct H as [H|H].
    + subst. u; lia.
    + eapply val_In_le with (v:=v) in H. lia.
  - destruct (Nat.max_dec (val v e) (val v s)) as [H|H]; rewrite H; clear H.
    + exists e. split; cbnr. apply LevelExprSetFact.add_1. reflexivity.
    + destruct (val_In_max s v) as [e' [H1 H2]].
      exists e'. split; tas. now apply LevelExprSetFact.add_2.
Qed.

Lemma val_sup v s1 s2 :
  val v (UnivLvl.sup s1 s2) = Nat.max (val v s1) (val v s2).
Proof.
  eapply val_caract. cbn. split.
  - intros e' H. eapply LevelExprSet.union_spec in H. destruct H as [H|H].
    + eapply val_In_le with (v:=v) in H. lia.
    + eapply val_In_le with (v:=v) in H. lia.
  - destruct (Nat.max_dec (val v s1) (val v s2)) as [H|H]; rewrite H; clear H.
    + destruct (val_In_max s1 v) as [e' [H1 H2]].
      exists e'. split; tas. apply LevelExprSet.union_spec. now left.
    + destruct (val_In_max s2 v) as [e' [H1 H2]].
      exists e'. split; tas. apply LevelExprSet.union_spec. now right.
Qed.

End UnivLvlValuation.

Ltac proper := let H := fresh in try (intros ? ? H; destruct H; reflexivity).

Lemma for_all_elements (P : LevelExpr.t -> bool) u :
  LevelExprSet.for_all P u = forallb P (LevelExprSet.elements u).
Proof.
  apply LevelExprSetFact.for_all_b; proper.
Qed.


Lemma ulvl_get_is_level_correct u l :
  UnivLvl.get_is_level u = Some l -> u = UnivLvl.of_level l.
Proof.
  intro H.
  unfold UnivLvl.get_is_level in *.
  destruct (LevelExprSet.elements u) as [|l0 L] eqn:Hu1; [discriminate |].
  destruct l0, L; try discriminate.
  * destruct n; inversion H; subst.
    apply UnivLvl.equal_elements; apply Hu1.
  * destruct n; discriminate.
Qed.

Lemma sup0_comm x1 x2 :
  UnivLvl.sup x1 x2 = UnivLvl.sup x2 x1.
Proof.
  apply UnivLvl.equal_exprsets; simpl. unfold LevelExprSet.Equal.
  intros H. rewrite !LevelExprSet.union_spec. firstorder.
Qed.

Lemma ulvl_sup_idem l : UnivLvl.sup l l = l.
Proof.
  apply UnivLvl.equal_exprsets; intro le.
  rewrite LevelExprSet.union_spec; intuition.
Qed.

Lemma ulvl_sup_assoc l1 l2 l3 :
  UnivLvl.sup l1 (UnivLvl.sup l2 l3) =
    UnivLvl.sup (UnivLvl.sup l1 l2) l3.
Proof.
  apply UnivLvl.equal_exprsets; intros le.
  rewrite !LevelExprSet.union_spec; firstorder.
Qed.

Lemma val_singleton v le : val v (UnivLvl.singleton le) = val v le.
Proof. reflexivity. Qed.

Lemma val_zero_exprs v (l : UnivLvl.t) : 0 <= val v l.
Proof.
  revert l. apply: UnivLvl.elim.
  - intros le. rewrite val_singleton. lia.
  - intros le x. rewrite val_add. lia.
Qed.

Module UnivConstraint.
  Definition t : Type := UnivLvl.t * ConstraintType.t * UnivLvl.t.

  Definition eq : t -> t -> Prop := eq.
  Definition eq_equiv : Equivalence eq := _.

  Definition make l1 ct l2 : t := (l1, ct, l2).

  Inductive lt_ : t -> t -> Prop :=
  | lt_Level2 l1 t (l2 l2' : UnivLvl.t) : LevelExprSet.lt l2 l2' -> lt_ (l1, t, l2) (l1, t, l2')
  | lt_Cstr l1 t t' l2 l2' : ConstraintType.lt t t' -> lt_ (l1, t, l2) (l1, t', l2')
  | lt_Level1 (l1 l1' : UnivLvl.t) t t' l2 l2' : LevelExprSet.lt l1 l1' -> lt_ (l1, t, l2) (l1', t', l2').
  Derive Signature for lt_.
  Definition lt := lt_.

  Lemma lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - intros []; intro X; inversion X; subst;
        try (eapply LevelExprSet.lt_strorder; eassumption).
      eapply ConstraintType.lt_strorder; eassumption.
    - intros ? ? ? X Y; invs X; invs Y; constructor; tea.
      etransitivity; eassumption.
      2: etransitivity; eassumption.
      eapply ConstraintType.lt_strorder; eassumption.
  Qed.

  Lemma lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof.
    intros ? ? X ? ? Y; invs X; invs Y. reflexivity.
  Qed.

  Definition compare : t -> t -> comparison :=
    fun '(l1, t, l2) '(l1', t', l2') =>
      compare_cont (LevelExprSet.compare l1 l1')
        (compare_cont (ConstraintType.compare t t')
                    (LevelExprSet.compare l2 l2')).

  Lemma ulvl_eq (x y : UnivLvl.t) : UnivLvl.t_set x = UnivLvl.t_set y -> x = y.
  Proof.
    apply UnivLvl.eq_univ.
  Qed.

  Lemma compare_spec x y
    : CompareSpec (eq x y) (lt x y) (lt y x) (compare x y).
  Proof.
    destruct x as [[l1 t] l2], y as [[l1' t'] l2']; cbn.
    destruct (LevelExprSet.compare_spec l1 l1'); cbn; repeat constructor; tas.
    eapply LevelExprSet.eq_leibniz, ulvl_eq in H. subst l1'.
    destruct (ConstraintType.compare_spec t t'); cbn; repeat constructor; tas.
    invs H.
    destruct (LevelExprSet.compare_spec l2 l2'); cbn; repeat constructor; tas.
    eapply LevelExprSet.eq_leibniz, ulvl_eq in H. now subst l2'.
  Qed.

  Lemma eq_dec x y : {eq x y} + {~ eq x y}.
  Proof.
    unfold eq. decide equality; apply eq_dec.
  Defined.

  Definition eq_leibniz (x y : t) : eq x y -> x = y := id.
End UnivConstraint.

Module UnivConstraintSet := MSetAVL.Make UnivConstraint.
Module UnivConstraintSetFact := WFactsOn UnivConstraint UnivConstraintSet.
Module UnivConstraintSetOrdProp := MSetProperties.OrdProperties UnivConstraintSet.
Module UnivConstraintSetProp := UnivConstraintSetOrdProp.P.
Module UCS := UnivConstraintSet.
Module UnivConstraintSetDecide := UnivConstraintSetProp.Dec.
Module UnivConstraintSetExtraOrdProp := MSets.ExtraOrdProperties UnivConstraintSet UnivConstraintSetOrdProp.
Module UnivConstraintSetExtraDecide := MSetAVL.Decide UnivConstraint UnivConstraintSet.
(* Ltac csets := UnivConstraintSetDecide.fsetdec. *)
Ltac ucsets := UnivConstraintSetDecide.fsetdec.

Notation "(=_ucset)" := UnivConstraintSet.Equal (at level 0).
Infix "=_ucset" := UnivConstraintSet.Equal (at level 30).
Notation "(⊂_ucset)" := UnivConstraintSet.Subset (at level 0).
Infix "⊂_ucset" := UnivConstraintSet.Subset (at level 30).
Notation "(==_ucset)" := UnivConstraintSet.equal (at level 0).
Infix "==_ucset" := UnivConstraintSet.equal (at level 30).

Definition declared_ulvl_cstr_levels levels (cstr : UnivConstraint.t) :=
  let '(l1,_,l2) := cstr in
  LevelSet.Subset (UnivLvl.levels l1) levels /\ LevelSet.Subset (UnivLvl.levels l2) levels.

Definition declared_ulvl_cstrs_levels levels cstrs := UnivConstraintSet.For_all (declared_ulvl_cstr_levels levels) cstrs.

Definition is_declared_ulvl_cstr_levels levels (cstr : UnivConstraint.t) : bool :=
  let '(l1,_,l2) := cstr in
  LevelSet.subset (UnivLvl.levels l1) levels && LevelSet.subset (UnivLvl.levels l2) levels.

Lemma CS_union_empty s : UnivConstraintSet.union UnivConstraintSet.empty s =_ucset s.
Proof.
  intros x; rewrite UnivConstraintSet.union_spec. lsets.
Qed.

Lemma CS_For_all_union f cst cst' : UnivConstraintSet.For_all f (UnivConstraintSet.union cst cst') ->
  UnivConstraintSet.For_all f cst.
Proof.
  unfold UCS.For_all.
  intros IH x inx. apply (IH x).
  now eapply UCS.union_spec; left.
Qed.

Lemma CS_For_all_add P x s : UCS.For_all P (UCS.add x s) -> P x /\ UCS.For_all P s.
Proof.
  intros.
  split.
  * apply (H x), UCS.add_spec; left => //.
  * intros y iny. apply (H y), UCS.add_spec; right => //.
Qed.

#[global] Instance CS_For_all_proper P : Morphisms.Proper ((=_ucset) ==> iff)%signature (UnivConstraintSet.For_all P).
Proof.
  intros s s' eqs.
  unfold UCS.For_all. split; intros IH x inxs; apply (IH x);
  now apply eqs.
Qed.

(** {6 Sort instances} *)

Module LevelInstance.

  (** A universe instance represents a vector of argument concrete_sort
      to a polymorphic definition (constant, inductive or constructor). *)
  Definition t := list Level.t.

  Definition empty : t := [].
  Definition is_empty (i : t) : bool :=
    match i with
    | [] => true
    | _ => false
    end.

  Definition eqb (i j : t) :=
    forallb2 Level.eqb i j.

End LevelInstance.

Module Instance.

  (** A universe instance represents a vector of arguments
      to a polymorphic definition (constant, inductive or constructor). *)
  Definition t := list UnivLvl.t.

  Definition empty : t := [].
  Definition is_empty (i : t) : bool :=
    match i with
    | [] => true
    | _ => false
    end.

  Definition eqb (i j : t) :=
    forallb2 UnivLvl.eqb i j.


  Definition of_level_instance : LevelInstance.t -> t := map UnivLvl.of_level.

End Instance.

Coercion Instance.of_level_instance : LevelInstance.t >-> Instance.t.

Module UContext.
  Definition t := list name × (LevelInstance.t × UnivConstraintSet.t).

  Definition make' : LevelInstance.t -> UnivConstraintSet.t -> LevelInstance.t × UnivConstraintSet.t := pair.
  Definition make (ids : list name) (inst_ctrs : LevelInstance.t × UnivConstraintSet.t) : t := (ids, inst_ctrs).

  Definition empty : t := ([], (LevelInstance.empty, UnivConstraintSet.empty)).

  Definition instance : t -> LevelInstance.t := fun x => fst (snd x).
  Definition constraints : t -> UnivConstraintSet.t := fun x => snd (snd x).

  Definition dest : t -> list name * (LevelInstance.t * UnivConstraintSet.t) := fun x => x.
End UContext.

Module AUContext.
  Definition t := list name × UnivConstraintSet.t.

  Definition make (ids : list name) (ctrs : UnivConstraintSet.t) : t := (ids, ctrs).
  Definition repr (x : t) : UContext.t :=
    let (u, cst) := x in
    (u, (mapi (fun i _ => Level.lvar i) u, cst)).

  Definition levels (uctx : t) : LevelSet.t :=
    LevelSetProp.of_list (fst (snd (repr uctx))).

  #[local]
  Existing Instance EqDec_ReflectEq.
  Definition inter (au av : AUContext.t) : AUContext.t :=
    let prefix := (split_prefix au.1 av.1).1.1 in
    let lvls := fold_left_i (fun s i _ => LevelSet.add (Level.lvar i) s) prefix LevelSet.empty in
    let filter := UnivConstraintSet.filter (is_declared_ulvl_cstr_levels lvls) in
    make prefix (UnivConstraintSet.union (filter au.2) (filter av.2)).
End AUContext.

Module ContextSet.
  Definition t := LevelSet.t × UnivConstraintSet.t.

  Definition levels : t -> LevelSet.t := fst.
  Definition constraints : t -> UnivConstraintSet.t := snd.

  Definition empty : t := (LevelSet.empty, UnivConstraintSet.empty).

  Definition is_empty (uctx : t)
    := LevelSet.is_empty (fst uctx) && UnivConstraintSet.is_empty (snd uctx).

  Definition Equal (x y : t) : Prop :=
    x.1 =_lset y.1 /\ x.2 =_ucset y.2.

  Definition equal (x y : t) : bool :=
    x.1 ==_lset y.1 && x.2 ==_ucset y.2.

  Definition Subset (x y : t) : Prop :=
    LevelSet.Subset (levels x) (levels y) /\
    UnivConstraintSet.Subset (constraints x) (constraints y).

  Definition subset (x y : t) : bool :=
    LevelSet.subset (levels x) (levels y) &&
    UnivConstraintSet.subset (constraints x) (constraints y).

  Definition inter (x y : t) : t :=
    (LevelSet.inter (levels x) (levels y),
      UnivConstraintSet.inter (constraints x) (constraints y)).

  Definition inter_spec (x y : t) :
    Subset (inter x y) x /\
      Subset (inter x y) y /\
      forall z, Subset z x -> Subset z y -> Subset z (inter x y).
  Proof.
    split; last split.
    1,2: split=> ?; [move=> /LevelSet.inter_spec [//]|move=> /UnivConstraintSet.inter_spec [//]].
    move=> ? [??] [??]; split=> ??;
    [apply/LevelSet.inter_spec|apply/UnivConstraintSet.inter_spec]; split; auto.
  Qed.

  Definition union (x y : t) : t :=
    (LevelSet.union (levels x) (levels y), UnivConstraintSet.union (constraints x) (constraints y)).

  Definition union_spec (x y : t) :
    Subset x (union x y) /\
      Subset y (union x y) /\
      forall z, Subset x z -> Subset y z -> Subset (union x y) z.
  Proof.
    split; last split.
    1,2: split=> ??; [apply/LevelSet.union_spec|apply/UnivConstraintSet.union_spec ]; by constructor.
    move=> ? [??] [??]; split=> ?;
    [move=>/LevelSet.union_spec|move=>/UnivConstraintSet.union_spec]=>-[]; auto.
  Qed.

  Lemma equal_spec s s' : equal s s' <-> Equal s s'.
  Proof.
    rewrite /equal/Equal/is_true Bool.andb_true_iff LevelSet.equal_spec UnivConstraintSet.equal_spec.
    reflexivity.
  Qed.

  Lemma subset_spec s s' : subset s s' <-> Subset s s'.
  Proof.
    rewrite /subset/Subset/is_true Bool.andb_true_iff LevelSet.subset_spec UnivConstraintSet.subset_spec.
    reflexivity.
  Qed.

  Lemma subsetP s s' : reflect (Subset s s') (subset s s').
  Proof.
    generalize (subset_spec s s').
    destruct subset; case; constructor; intuition.
  Qed.
End ContextSet.

Export (hints) ContextSet.

Notation "(=_cs)" := ContextSet.Equal (at level 0).
Notation "(⊂_cs)" := ContextSet.Subset (at level 0).
Infix "=_cs" := ContextSet.Equal (at level 30).
Infix "⊂_cs" := ContextSet.Subset (at level 30).
Notation "(==_cs)" := ContextSet.equal (at level 0).
Notation "(⊂?_cs)" := ContextSet.subset (at level 0).
Infix "==_cs" := ContextSet.equal (at level 30).
Infix "⊂?_cs" := ContextSet.subset (at level 30).

Lemma incl_cs_refl cs : cs ⊂_cs cs.
Proof.
  split; [lsets|ucsets].
Qed.

Lemma incl_cs_trans cs1 cs2 cs3 : cs1 ⊂_cs cs2 -> cs2 ⊂_cs cs3 -> cs1 ⊂_cs cs3.
Proof.
  intros [? ?] [? ?]; split; [lsets|ucsets].
Qed.

Lemma empty_contextset_subset u : ContextSet.empty ⊂_cs u.
Proof.
  red. split; cbn; [lsets|ucsets].
Qed.

(* Variance info is needed to do full universe polymorphism *)
Module Variance.
  (** A universe position in the instance given to a cumulative
     inductive can be the following. Note there is no Contralvariant
     case because [forall x : A, B <= forall x : A', B'] requires [A =
     A'] as opposed to [A' <= A]. *)
  Inductive t :=
  | Irrelevant : t
  | Covariant : t
  | Invariant : t.
  Derive NoConfusion EqDec for t.

  (* val check_subtype : t -> t -> bool *)
  (* val sup : t -> t -> t *)
End Variance.

(** What to check of two instances *)
Variant opt_variance :=
  AllEqual | AllIrrelevant | Variance of list Variance.t.

Inductive ulvls_decl : Type :=
| Monomorphic_ctx
| Polymorphic_ctx (cst : AUContext.t).

Derive NoConfusion for ulvls_decl.

Definition levels_of_udecl u :=
  match u with
  | Monomorphic_ctx => LevelSet.empty
  | Polymorphic_ctx ctx => AUContext.levels ctx
  end.

Definition constraints_of_udecl u :=
  match u with
  | Monomorphic_ctx => UnivConstraintSet.empty
  | Polymorphic_ctx ctx => snd (snd (AUContext.repr ctx))
  end.

Declare Scope univ_scope.
Delimit Scope univ_scope with u.

Section Univ.
  Context {cf: checker_flags}.

  Inductive satisfies0 (v : valuation) : UnivConstraint.t -> Prop :=
  | satisfies0_Lt (l l' : UnivLvl.t) : (val v l <= val v l')%nat
                         -> satisfies0 v (l, ConstraintType.Le, l')
  | satisfies0_Eq (l l' : UnivLvl.t) : val v l = val v l'
                         -> satisfies0 v (l, ConstraintType.Eq, l').
  Derive Signature for satisfies0.

  Definition satisfies v : UnivConstraintSet.t -> Prop :=
    UnivConstraintSet.For_all (satisfies0 v).

  Lemma satisfies_union v φ1 φ2 :
    satisfies v (UCS.union φ1 φ2)
    <-> (satisfies v φ1 /\ satisfies v φ2).
  Proof.
    unfold satisfies. split.
    - intros H; split; intros c Hc; apply H; now apply UCS.union_spec.
    - intros [H1 H2] c Hc; apply UCS.union_spec in Hc; destruct Hc; auto.
  Qed.

  Lemma satisfies_subset φ φ' val :
    UnivConstraintSet.Subset φ φ' ->
    satisfies val φ' ->
    satisfies val φ.
  Proof using Type.
    intros sub sat ? isin.
    apply sat, sub; auto.
  Qed.

  Definition consistent ctrs := exists v, satisfies v ctrs.

  Lemma fold_right_ext {A B} (f g : B -> A -> A) acc acc' l l' :
    (forall x y, f x y = g x y) -> acc = acc' -> l = l' ->
    fold_right f acc l = fold_right g acc' l'.
  Proof.
    intros hfg -> ->; induction l'; cbn; auto; congruence.
  Qed.

  Lemma subset_levels_exprs {le levels} :
    LevelSet.Subset (UnivLvl.levels le) levels ->
    forall e, LevelExprSet.In e le -> LevelSet.In e.1 levels.
  Proof.
    intros hs e hin.
    destruct e as [l k].
    apply (hs l). clear hs.
    unfold UnivLvl.levels, UnivLvl.leset_levels.
    revert hin.
    eapply LevelExprSetProp.fold_rec.
    - intros s' emp hin. now specialize (emp _ hin).
    - intros x a s' s'' hin hnin hadd hk. intros hin'.
      rewrite LevelSet.add_spec.
      apply hadd in hin'. destruct hin'. subst. now left.
      firstorder.
  Qed.

  Definition max_ne_list x l :=
    fold_right Nat.max x l.

  Lemma fold_right_assoc {A} (f : A -> A -> A) acc acc' l :
    (forall x y z, f x (f y z) = f y (f x z)) ->
    fold_right f (f acc acc') l = f acc (fold_right f acc' l).
  Proof.
    intros hf. induction l in acc |- *; cbn; auto.
    now rewrite IHl hf.
  Qed.

  Lemma fold_right_assoc_comm {A} (f : A -> A -> A) acc l :
    (forall x y, f x y = f y x) ->
    (forall x y z, f x (f y z) = f y (f x z)) ->
    fold_right f acc l = fold_right f acc (List.rev l).
  Proof.
    intros hf hf'. induction l in acc |- *; cbn; auto.
    rewrite fold_right_app /= -IHl fold_right_assoc //.
  Qed.

  Lemma max_ne_list_rev {x l} : max_ne_list x l = max_ne_list x (List.rev l).
  Proof.
    unfold max_ne_list.
    rewrite fold_right_assoc_comm //; lia.
  Qed.

  Lemma val_max (l : UnivLvl.t) (v : valuation) :
    val v l = let nel := UnivLvl.to_nonempty_list l in
      max_ne_list (val v nel.1) (List.map (val v) nel.2).
  Proof.
    cbn.
    rewrite val_fold_right. unfold UnivLvl.exprs.
    rewrite fold_right_map max_ne_list_rev /max_ne_list map_rev //.
  Qed.

  Lemma val_eq_level_expr v v' levels :
    LevelSet.For_all (fun l : LevelSet.elt => val v l = val v' l) levels ->
    forall le : LevelExpr.t, LevelSet.In le.1 levels -> val v le = val v' le.
  Proof.
    intros hl [l k] hin; cbn.
    rewrite hl //.
  Qed.

  Lemma val_eq_levels_alg v v' levels :
    LevelSet.For_all (fun l : LevelSet.elt => val v l = val v' l) levels ->
    forall le : UnivLvl.t,
    LevelSet.Subset (UnivLvl.levels le) levels ->
    val v le = val v' le.
  Proof.
    move=> hl le /subset_levels_exprs sub.
    rewrite !val_max.
    move: (UnivLvl.to_nonempty_list_spec le). destruct UnivLvl.to_nonempty_list as [hd tl]. cbn.
    intros heq. f_equal.
    - cbn. eapply val_eq_level_expr; tea.
      eapply sub.
      apply LevelExprSetFact.elements_2. rewrite -heq. now left.
    - eapply map_ext_in => x inx.
      eapply val_eq_level_expr; tea.
      apply sub, LevelExprSetFact.elements_2. rewrite -heq. now right.
  Qed.

  Lemma succ_inj x y : LevelExpr.succ x = LevelExpr.succ y -> x = y.
  Proof using Type.
    unfold LevelExpr.succ.
    destruct x as [l n], y as [l' n']. simpl. congruence.
  Qed.

  Lemma spec_map_succ l x :
    LevelExprSet.In x (UnivLvl.succ l) <->
    exists x', LevelExprSet.In x' l /\ x = LevelExpr.succ x'.
  Proof using Type.
    rewrite UnivLvl.map_spec. reflexivity.
  Qed.

  Lemma spec_plus l n x :
    LevelExprSet.In x (UnivLvl.plus n l) <->
    exists x', LevelExprSet.In x' l /\ x = LevelExpr.add n x'.
  Proof using Type.
    rewrite UnivLvl.map_spec. reflexivity.
  Qed.

  Lemma val_levelexpr_succ v l : val v (LevelExpr.succ l) = val v l + 1.
  Proof using Type.
    destruct l as []; simpl. cbn. lia.
  Qed.

  Lemma val_levelexpr_plus v n l : val v (LevelExpr.add n l) = val v l + n.
  Proof using Type.
    destruct l as []; simpl. cbn. lia.
  Qed.

  Lemma val_plus v n l : val v (UnivLvl.plus n l) = val v l + n.
  Proof using Type.
    pose proof (spec_plus l n).
    set (un := UnivLvl.plus n l) in *.
    destruct (val_In_max l v) as [max [inmax eqv]]. rewrite <-eqv.
    rewrite val_caract. split.
    intros.
    specialize (proj1 (H _) H0) as [x' [inx' eq]]. subst e.
    rewrite val_levelexpr_plus. eapply (val_In_le _ v) in inx'. rewrite <- eqv in inx'.
    simpl in *. unfold LevelExprSet.elt, LevelExpr.t in *. lia.
    exists (LevelExpr.add n max). split. apply H.
    exists max; split; auto.
    now rewrite val_levelexpr_plus.
  Qed.

  Lemma val_succ v l : val v (UnivLvl.succ l) = val v l + 1.
  Proof. by rewrite (val_plus v 1). Qed.

  Definition leq0_ulvl φ (u u' : UnivLvl.t) :=
    forall v, satisfies v φ -> val v u <= val v u'%Z.

  Definition leq_ulvl φ (u u' : UnivLvl.t) :=
    if check_univs then leq0_ulvl φ u u' else True.

  Definition lt_ulvl ϕ l r := leq0_ulvl ϕ (UnivLvl.succ l) r.

  Definition eq0_ulvl φ (u u' : UnivLvl.t) :=
    forall v, satisfies v φ -> val v u = val v u'.

  Definition eq_ulvl {cf} φ (u u' : UnivLvl.t) :=
    if check_univs then eq0_ulvl φ u u' else True.

  (* ctrs are "enforced" by φ *)

  Definition valid_constraints0 φ ctrs
    := forall v, satisfies v φ -> satisfies v ctrs.

  Definition valid_constraints φ ctrs
    := if check_univs then valid_constraints0 φ ctrs else True.

  Definition compare_ulvl φ (pb : conv_pb) :=
    match pb with
    | Conv => eq_ulvl φ
    | Cumul => leq_ulvl φ
    end.

  Ltac unfold_ulvl_rel0 :=
    unfold eq0_ulvl, leq0_ulvl, valid_constraints0 in *;
    try (
      match goal with |- forall v : valuation, _ -> _ => idtac end;
      intros v Hv;
      repeat match goal with H : forall v : valuation, _ -> _ |- _ => specialize (H v Hv) end;
      cbnr
    ).

  Ltac unfold_ulvl_rel :=
    unfold eq_ulvl, leq_ulvl, lt_ulvl, valid_constraints in *;
    destruct check_univs; [unfold_ulvl_rel0 | trivial].

  Lemma valid_subset φ φ' ctrs
    : UnivConstraintSet.Subset φ φ' -> valid_constraints φ ctrs
      ->  valid_constraints φ' ctrs.
  Proof using Type.
    unfold_ulvl_rel.
    intros Hφ H v Hv. apply H.
    intros ctr Hc. apply Hv. now apply Hφ.
  Qed.

  Lemma switch_minus (x y z : Z) : (x <= y - z <-> x + z <= y)%Z.
  Proof using Type. split; lia. Qed.

  (** **** Lemmas about eq and leq **** *)

  Global Instance eq0_ulvl_refl φ : Reflexive (eq0_ulvl φ).
  Proof using Type.
    intros u v. reflexivity.
  Qed.

  Global Instance eq_ulvl_refl φ : Reflexive (eq_ulvl φ).
  Proof using Type.
    intros u; unfold_ulvl_rel.
  Qed.

  Global Instance leq0_ulvl_refl φ : Reflexive (leq0_ulvl φ).
  Proof using Type.
    intros u v; reflexivity.
  Qed.

  Global Instance leq_ulvl_refl φ : Reflexive (leq_ulvl φ).
  Proof using Type.
    intros u; unfold_ulvl_rel.
  Qed.

  Global Instance eq0_ulvl_sym φ : Symmetric (eq0_ulvl φ).
  Proof using Type.
    intros u u' H; unfold_ulvl_rel0.
    lia.
  Qed.

  Global Instance eq_ulvl_sym φ : Symmetric (eq_ulvl φ).
  Proof using Type.
    intros u u' H; unfold_ulvl_rel.
    lia.
  Qed.

  Global Instance eq0_ulvl_trans φ : Transitive (eq0_ulvl φ).
  Proof using Type.
    intros u u' u'' H1 H2; unfold_ulvl_rel0.
    lia.
  Qed.

  Global Instance eq_ulvl_trans φ : Transitive (eq_ulvl φ).
  Proof using Type.
    intros u u' u'' H1 H2; unfold_ulvl_rel.
    lia.
  Qed.

  Global Instance leq0_ulvl_trans φ : Transitive (leq0_ulvl φ).
  Proof using Type.
    intros u u' u'' H1 H2; unfold_ulvl_rel0.
    lia.
  Qed.

  Global Instance leq_ulvl_trans φ : Transitive (leq_ulvl φ).
  Proof using Type.
    intros u u' u'' H1 H2; unfold_ulvl_rel.
    lia.
  Qed.

  Global Instance leq0_ulvl_preorder ϕ : PreOrder (leq0_ulvl ϕ) := {}.

  Global Instance eq0_ulvl_equivalence ϕ : Equivalence (eq0_ulvl ϕ) := {}.

  Lemma eq0_ulvl_leq0_ulvl φ u u' :
    eq0_ulvl φ u u' <-> leq0_ulvl φ u u' /\ leq0_ulvl φ u' u.
  Proof using Type.
    split.
    - intros H. split; unfold_ulvl_rel0; lia.
    - intros [H1 H2]; unfold_ulvl_rel0; lia.
  Qed.

  Global Instance leq0_ulvl_partial_order ϕ : PartialOrder (eq0_ulvl ϕ) (leq0_ulvl ϕ).
  Proof.
    intros x; cbn. apply eq0_ulvl_leq0_ulvl.
  Qed.

  Global Instance leq_ulvl_preorder ϕ : PreOrder (leq_ulvl ϕ) := {}.

  Global Instance eq_ulvl_equivalence ϕ : Equivalence (eq_ulvl ϕ) := {}.

  Lemma eq_ulvl_leq_ulvl φ u u' :
    eq_ulvl φ u u' <-> leq_ulvl φ u u' /\ leq_ulvl φ u' u.
  Proof using Type.
    unfold eq_ulvl, leq_ulvl.
    destruct check_univs => //.
    apply eq0_ulvl_leq0_ulvl.
  Qed.

  Global Instance leq_ulvl_partial_order ϕ : PartialOrder (eq_ulvl ϕ) (leq_ulvl ϕ).
  Proof.
    intros x; cbn. apply eq_ulvl_leq_ulvl.
  Qed.

  Lemma leq_ulvl_sup_l φ u1 u2 : leq_ulvl φ u1 (UnivLvl.sup u1 u2).
  Proof using Type. unfold_ulvl_rel. rewrite val_sup; lia. Qed.

  Lemma leq_ulvl_sup_r φ u1 u2 : leq_ulvl φ u2 (UnivLvl.sup u1 u2).
  Proof using Type. unfold_ulvl_rel. rewrite val_sup; lia. Qed.

  Lemma leq_ulvl_sup_mon φ u1 u1' u2 u2' : leq_ulvl φ u1 u1' -> leq_ulvl φ u2 u2' ->
    leq_ulvl φ (UnivLvl.sup u1 u2) (UnivLvl.sup u1' u2').
  Proof using Type.
    intros H1 H2; unfold_ulvl_rel.
    rewrite !val_sup. lia.
  Qed.

  Global Instance eq_leq_ulvl φ : subrelation (eq_ulvl φ) (leq_ulvl φ).
  Proof using Type.
    intros u u'. apply eq_ulvl_leq_ulvl.
  Qed.

  Global Instance lt_ulvl_irrefl {c: check_univs} φ (H: consistent φ) : Irreflexive (lt_ulvl φ).
  Proof using Type.
    intro u. unfold complement.
    unfold_ulvl_rel => //.
    destruct H as [v Hv]; intros nH. specialize (nH v Hv).
    rewrite val_succ in nH. lia.
  Qed.

  Global Instance lt_ulvl_trans {c: check_univs} φ : Transitive (lt_ulvl φ).
  Proof using Type.
    intros x y z.
    unfold_ulvl_rel => //.
    move => v1 v2 v Hv.
    specialize (v1 v Hv).
    specialize (v2 v Hv).
    rewrite !val_succ in v1, v2 |- *. lia.
  Qed.

  Global Instance lt_ulvl_str_order {c: check_univs} φ (H: consistent φ) : StrictOrder (lt_ulvl φ).
  Proof.
    refine (Build_StrictOrder _ _ _).
    now unshelve eapply lt_ulvl_irrefl.
    now unshelve eapply lt_ulvl_trans.
  Qed.

  Global Instance leq_ulvl_antisym φ : Antisymmetric _ (eq_ulvl φ) (leq_ulvl φ).
  Proof using Type. intros t u tu ut. now apply eq_ulvl_leq_ulvl. Qed.

  Global Instance compare_ulvl_subrel φ pb : subrelation (eq_ulvl φ) (compare_ulvl φ pb).
  Proof using Type.
    destruct pb; tc.
  Qed.

  Global Instance compare_ulvl_refl φ pb : Reflexive (compare_ulvl φ pb).
  Proof using Type.
    destruct pb; tc.
  Qed.

  Global Instance compare_ulvl_trans φ pb : Transitive (compare_ulvl φ pb).
  Proof using Type.
    destruct pb; tc.
  Qed.

  Global Instance compare_ulvl_preorder φ pb : PreOrder (compare_ulvl φ pb).
  Proof using Type.
    destruct pb; tc.
  Qed.

  Definition eq_leq_ulvl' φ u u'
    := @eq_leq_ulvl φ u u'.
  Definition leq_ulvl_refl' φ u
    := @leq_ulvl_refl φ u.

  Hint Resolve eq_leq_ulvl' leq_ulvl_refl' : core.


  Lemma cmp_ulvl_subset φ φ' pb t u :
    UnivConstraintSet.Subset φ φ' -> compare_ulvl φ pb t u -> compare_ulvl φ' pb t u.
  Proof using Type.
    intros Hctrs.
    destruct pb, t, u; cbnr; trivial.
    all: intros H; unfold_ulvl_rel;
    apply H.
    all: eapply satisfies_subset; eauto.
  Qed.

  Lemma eq_ulvl_subset φ φ' t u
    : UnivConstraintSet.Subset φ φ'
      -> eq_ulvl φ t u -> eq_ulvl φ' t u.
  Proof using Type. apply cmp_ulvl_subset with (pb := Conv). Qed.

  Lemma leq_ulvl_subset φ φ' t u
    : UnivConstraintSet.Subset φ φ'
      -> leq_ulvl φ t u -> leq_ulvl φ' t u.
  Proof using Type. apply cmp_ulvl_subset with (pb := Cumul). Qed.


End Univ.

Ltac unfold_ulvl_rel0 :=
    unfold eq0_ulvl, leq0_ulvl, valid_constraints0 in *;
    try (
      match goal with |- forall v : valuation, _ -> _ => idtac end;
      intros v Hv;
      repeat match goal with H : forall v : valuation, _ -> _ |- _ => specialize (H v Hv) end;
      cbnr
    ).

Ltac unfold_ulvl_rel :=
  unfold eq_ulvl, leq_ulvl, lt_ulvl, valid_constraints in *;
  destruct check_univs; [unfold_ulvl_rel0 | trivial].
