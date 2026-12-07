From Stdlib Require Import Strings.Byte NArith Eqdep_dec.
From Stdlib Require List.
From MetaRocq.Utils Require Import ReflectEq ByteCompare.
From Equations Require Import Equations.

Derive NoConfusion for comparison.

Section ByteNoConf.
  Local Ltac solve_noconf ::= idtac.
  (** The NoConfusion definition is quite large, so we define a much more compact version of it that is nevertheless convertible *)
  Definition eta_byte {A} (f : forall b : byte, A b) (b : byte) : A b
    := Eval cbv in
      ltac:(pose (f b) as v; destruct b; let val := (eval cbv in v) in exact val).
  Definition uneta_byte {A f b} : @eta_byte A f b = f b
    := match b with x00 | _ => eq_refl end.
  Definition NoConfusion_byte_alt : byte -> byte -> Prop
    := eta_byte (fun b1 b2 => eta_byte (fun b2 => if Byte.eqb b1 b2 then True else False) b2).
  Derive NoConfusion for byte.
  Next Obligation.
    change (NoConfusion_byte a b) with (NoConfusion_byte_alt a b) in *.
    cbv [NoConfusion_byte_alt] in *; apply byte_dec_bl.
    rewrite !uneta_byte in *.
    destruct Byte.eqb; [ reflexivity | exfalso; assumption ].
  Qed.
  Next Obligation.
    destruct b; cbn; exact I.
  Defined.
  Next Obligation.
    lazymatch goal with |- ?f _ _ ?g = ?e => generalize g; revert e end; intros e g; subst; revert e.
    destruct b; vm_compute; intros []; reflexivity.
  Qed.
  Next Obligation.
    apply UIP_dec, byte_eq_dec.
  Qed.
End ByteNoConf.

Lemma reflect_equiv P Q b : P <-> Q -> Bool.reflect P b -> Bool.reflect Q b.
Proof.
  intros eq r. destruct r.
  - now constructor; apply eq.
  - constructor. now rewrite <- eq.
Qed.

From MetaRocq Require Import MRCompare.

Definition lt x y := compare x y = Lt.

(* [compare] (a table, ByteCompare.v) agrees with the comparison of the numbers of the
   bytes on the 65536 pairs of bytes, which the VM checks in one computation, where a proof
   by cases on [x] and [y] would have 65536 cases. *)
Definition all_bytes : list byte :=
  List.map (fun n => match Byte.of_N (N.of_nat n) with Some b => b | None => x00 end)
    (List.seq 0 256).

Lemma all_bytes_complete b : List.In b all_bytes.
Proof.
  assert (H : List.existsb (Byte.eqb b) all_bytes = true)
    by (destruct b; vm_compute; reflexivity).
  apply List.existsb_exists in H as [b' [Hin Heq]].
  apply byte_dec_bl in Heq. now subst.
Qed.

Local Definition comparison_eqb (c c' : comparison) :=
  match c, c' with Eq, Eq | Lt, Lt | Gt, Gt => true | _, _ => false end.

Local Lemma comparison_eqb_eq c c' : comparison_eqb c c' = true -> c = c'.
Proof. destruct c, c'; easy. Qed.

Local Lemma compare_table :
  List.forallb (fun x => List.forallb (fun y =>
    comparison_eqb (compare x y) (N.compare (Byte.to_N x) (Byte.to_N y))) all_bytes)
    all_bytes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma compare_equiv x y : compare x y = N.compare (Byte.to_N x) (Byte.to_N y).
Proof.
  pose proof compare_table as H.
  rewrite List.forallb_forall in H. specialize (H x (all_bytes_complete x)).
  rewrite List.forallb_forall in H. specialize (H y (all_bytes_complete y)).
  now apply comparison_eqb_eq.
Qed.

Lemma compare_opp x y : compare x y = CompOpp (compare y x).
Proof.
  rewrite !compare_equiv.
  apply N.compare_antisym.
Qed.

Lemma compare_eq x y : compare x y = Eq -> x = y.
Proof.
  rewrite compare_equiv.
  intros Hcomp.
  eapply N.compare_eq in Hcomp.
  eapply (f_equal of_N) in Hcomp.
  rewrite !of_to_N in Hcomp. now noconf Hcomp.
Qed.

Lemma compare_spec x y : CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
Proof.
  destruct (compare x y) eqn:comp.
  - constructor. now apply compare_eq in comp.
  - constructor. exact comp.
  - constructor. red. now rewrite compare_opp, comp.
Qed.

From Stdlib Require Import Lia.

Lemma lt_trans x y z : lt x y -> lt y z -> lt x z.
Proof.
  unfold lt.
  rewrite !compare_equiv.
  rewrite !N.compare_lt_iff. lia.
Qed.

Lemma lt_not_eq x y : lt x y -> x <> y.
Proof.
  unfold lt.
  rewrite !compare_equiv.
  rewrite !N.compare_lt_iff. intros Hlt Heq. subst. lia.
Qed.

Lemma compare_eq_refl x : compare x x = Eq.
Proof.
  rewrite compare_equiv.
  eapply N.compare_refl.
Qed.

Definition eqb_compare x y : eqb x y = match compare x y with Eq => true | _ => false end.
Proof. reflexivity. Qed.

Global Program Instance byte_reflect_eq : ReflectEq byte :=
  {| ReflectEq.eqb := eqb |}.
Next Obligation.
  rewrite eqb_compare.
  destruct (compare_spec x y); constructor; auto.
  all:apply lt_not_eq in H.
  - assumption.
  - now apply not_eq_sym.
Qed.
