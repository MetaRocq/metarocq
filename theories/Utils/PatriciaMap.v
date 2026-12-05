(* Distributed under the terms of the MIT license. *)
(** * Big-endian Patricia trees on primitive integers

    Finite maps keyed by primitive integers ([Uint63.int]), as big-endian
    Patricia trees (Okasaki and Gill, "Fast Mergeable Integer Maps", 1998).
    A branch [Branch p m l r] tests the single bit [m] of the key: the keys
    of [l] have it cleared, those of [r] set, and all of them share the bits
    of [p] above [m]. Lookup is one [land] per branch and one [eqb] at the
    leaf; insertion copies a path and never rebalances. An in-order
    traversal lists the keys in increasing unsigned order, so these maps
    implement [FMapInterface.Sfun] for that order. *)
From Stdlib Require Import ssreflect ZArith Lia Bool List SetoidList Uint63.
From Stdlib Require Import OrderedType FMapInterface FMapList.
Import ListNotations.

(** ** Bit operations *)

(** [zero_bit k m]: the bit [m] (a power of two) of [k] is cleared. *)
Definition zero_bit (k m : int) : bool :=
  PrimInt63.eqb (PrimInt63.land k m) 0%uint63.

(** [mask k m]: the bits of [k] strictly above the bit [m]. *)
Definition mask (k m : int) : int :=
  PrimInt63.land k (PrimInt63.sub 0%uint63 (PrimInt63.add m m)).

(** [highest_bit d]: the highest bit set in [d], for [d <> 0]. *)
Definition highest_bit (d : int) : int :=
  PrimInt63.lsl 1%uint63 (PrimInt63.sub 62%uint63 (PrimInt63.head0 d)).

Arguments zero_bit : simpl never.
Arguments mask : simpl never.
Arguments highest_bit : simpl never.

Local Open Scope Z_scope.

Lemma wB_eq : wB = 2 ^ 63.
Proof. reflexivity. Qed.

Lemma to_Z_testbit_high (x : int) i :
  63 <= i -> Z.testbit (to_Z x) i = false.
Proof.
  intros hi. destruct (to_Z_bounded x) as [h0 h1]. rewrite wB_eq in h1.
  destruct (Z.eq_dec (to_Z x) 0) as [->|nz]; [now rewrite Z.testbit_0_l|].
  apply Z.bits_above_log2; [lia|].
  apply Z.log2_lt_pow2 in h1; lia.
Qed.

Lemma zero_bit_spec k m n : 0 <= n -> to_Z m = 2 ^ n ->
  zero_bit k m = negb (Z.testbit (to_Z k) n).
Proof.
  intros hn hm. rewrite /zero_bit.
  destruct (Z.testbit (to_Z k) n) eqn:hb; simpl.
  - apply not_true_is_false => h. apply Uint63.eqb_spec in h.
    apply (f_equal to_Z) in h. rewrite Uint63.land_spec' hm in h.
    have ht : Z.testbit (Z.land (to_Z k) (2 ^ n)) n = true.
    { by rewrite Z.land_spec Z.pow2_bits_true // hb. }
    rewrite h in ht. change (to_Z 0) with 0 in ht.
    by rewrite Z.testbit_0_l in ht.
  - apply Uint63.eqb_spec, to_Z_inj. rewrite Uint63.land_spec' hm.
    apply Z.bits_inj' => i hi.
    rewrite Z.land_spec Z.pow2_bits_eqb //.
    change (to_Z 0) with 0. rewrite Z.testbit_0_l.
    destruct (Z.eqb_spec n i); subst; [by rewrite hb|]; apply andb_false_r.
Qed.

Lemma to_Z_upper_mask m n : 0 <= n < 63 -> to_Z m = 2 ^ n ->
  to_Z (PrimInt63.sub 0%uint63 (PrimInt63.add m m)) =
  Z.shiftl (Z.ones (62 - n)) (n + 1).
Proof.
  intros hn hm.
  rewrite Z.shiftl_mul_pow2; [lia|]. rewrite Z.ones_equiv.
  rewrite Uint63.sub_spec Uint63.add_spec hm wB_eq.
  change (to_Z 0) with 0.
  have e2 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) by rewrite Z.pow_add_r; lia.
  have e63 : 2 ^ (62 - n) * 2 ^ (n + 1) = 2 ^ 63.
  { rewrite -Z.pow_add_r; [lia|lia|]. f_equal; lia. }
  rewrite e2.
  destruct (Z.eq_dec n 62) as [->|ne].
  - rewrite Z.mod_same; [lia|]. reflexivity.
  - have lt : 2 ^ (n + 1) < 2 ^ 63 by apply Z.pow_lt_mono_r; lia.
    have pos : 0 < 2 ^ (n + 1) by apply Z.pow_pos_nonneg; lia.
    rewrite (Z.mod_small (2 ^ (n + 1))); [lia|].
    rewrite Z.sub_0_l Z.mod_opp_l_nz; [lia| |].
    { rewrite Z.mod_small; lia. }
    rewrite Z.mod_small; [lia|].
    rewrite Z.mul_pred_l e63. lia.
Qed.

Lemma mask_spec k m n : 0 <= n < 63 -> to_Z m = 2 ^ n ->
  forall i, Z.testbit (to_Z (mask k m)) i = (n <? i) && Z.testbit (to_Z k) i.
Proof.
  intros hn hm i.
  rewrite /mask Uint63.land_spec' (to_Z_upper_mask m n) // Z.land_spec.
  destruct (Z.ltb_spec i 0) as [neg|nneg].
  { rewrite Z.testbit_neg_r //. by rewrite andb_false_r. }
  destruct (Z.ltb_spec i 63) as [lt63|ge63].
  2:{ rewrite to_Z_testbit_high //. now rewrite andb_false_r. }
  rewrite Z.shiftl_spec // Z.testbit_ones; [lia|].
  rewrite andb_comm. f_equal.
  destruct (Z.ltb_spec n i), (Z.leb_spec 0 (i - (n + 1))),
    (Z.ltb_spec (i - (n + 1)) (62 - n)); simpl; lia.
Qed.

Lemma highest_bit_spec d : to_Z d <> 0 ->
  to_Z (highest_bit d) = 2 ^ Z.log2 (to_Z d) /\ 0 <= Z.log2 (to_Z d) < 63.
Proof.
  intros nz. destruct (to_Z_bounded d) as [d0 d1].
  have hd : 0 < to_Z d by lia.
  have hs := head0_spec d hd. rewrite wB_eq in hs.
  destruct (to_Z_bounded (head0 d)) as [h0 h1].
  have hl : Z.log2 (2 ^ to_Z (head0 d) * to_Z d) = 62.
  { apply Z.log2_unique; [lia|]. change (2 ^ 63 / 2) with (2 ^ 62) in hs.
    change (2 ^ Z.succ 62) with (2 ^ 63). lia. }
  rewrite Z.mul_comm Z.log2_mul_pow2 // in hl.
  have l0 := Z.log2_nonneg (to_Z d).
  split; [|lia].
  rewrite /highest_bit Uint63.lsl_spec Uint63.sub_spec wB_eq.
  change (to_Z 62) with 62. change (to_Z 1) with 1.
  rewrite (Z.mod_small (62 - _)); [lia|].
  have -> : 62 - to_Z (head0 d) = Z.log2 (to_Z d) by lia.
  rewrite Z.mul_1_l Z.mod_small //.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

(** ** Prefixes *)

(** [agree n x y]: [x] and [y] have the same bits above [n]. *)
Definition agree (n : Z) (x y : int) : Prop :=
  forall i, n < i -> Z.testbit (to_Z x) i = Z.testbit (to_Z y) i.

(** [low n p]: the bits of [p] up to [n] are cleared. *)
Definition low (n : Z) (p : int) : Prop :=
  forall i, i <= n -> Z.testbit (to_Z p) i = false.

Lemma agree_refl n x : agree n x x.
Proof. by []. Qed.

Lemma agree_sym n x y : agree n x y -> agree n y x.
Proof. move=> h i hi. by rewrite h. Qed.

Lemma agree_trans n x y z : agree n x y -> agree n y z -> agree n x z.
Proof. move=> h h' i hi. by rewrite h // h'. Qed.

Lemma agree_le n n' x y : n <= n' -> agree n x y -> agree n' x y.
Proof. move=> le h i hi. apply h. lia. Qed.

Lemma agree_eq x y : agree (-1) x y -> x = y.
Proof.
  move=> h. apply to_Z_inj, Z.bits_inj' => i hi. apply h. lia.
Qed.

Lemma mask_eqb_spec k p m n : 0 <= n < 63 -> to_Z m = 2 ^ n -> low n p ->
  PrimInt63.eqb (mask k m) p = true <-> agree n k p.
Proof.
  move=> hn hm hp. rewrite Uint63.eqb_spec. split.
  - move=> <- i hi. rewrite (mask_spec k m n) //.
    by rewrite (proj2 (Z.ltb_lt _ _) hi).
  - move=> ha. apply to_Z_inj, Z.bits_inj' => i hi.
    rewrite (mask_spec k m n) //.
    destruct (Z.ltb_spec n i) as [lt|ge]; simpl.
    + by apply ha.
    + by rewrite hp.
Qed.

Lemma low_mask k m n : 0 <= n < 63 -> to_Z m = 2 ^ n -> low n (mask k m).
Proof.
  move=> hn hm i hi. rewrite (mask_spec k m n) //.
  by rewrite (proj2 (Z.ltb_ge _ _) hi).
Qed.

Lemma agree_mask k m n : 0 <= n < 63 -> to_Z m = 2 ^ n ->
  agree n k (mask k m).
Proof.
  move=> hn hm i hi. rewrite (mask_spec k m n) //.
  by rewrite (proj2 (Z.ltb_lt _ _) hi).
Qed.

Lemma mod_pow2_bit_false a n : 0 <= n ->
  Z.testbit a n = false -> a mod 2 ^ (n + 1) < 2 ^ n.
Proof.
  move=> hn hb.
  have -> : a mod 2 ^ (n + 1) = (a mod 2 ^ (n + 1)) mod 2 ^ n.
  { apply Z.bits_inj' => i hi.
    destruct (Z.ltb_spec i n) as [lt|ge].
    - rewrite (Z.mod_pow2_bits_low _ n) //.
    - rewrite (Z.mod_pow2_bits_high _ n); [lia|].
      destruct (Z.eq_dec i n) as [->|ne].
      + rewrite Z.mod_pow2_bits_low //. lia.
      + rewrite Z.mod_pow2_bits_high //. lia. }
  apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia.
Qed.

Lemma mod_pow2_bit_true a n : 0 <= n ->
  Z.testbit a n = true -> 2 ^ n <= a mod 2 ^ (n + 1).
Proof.
  move=> hn hb.
  have hp : 0 < 2 ^ (n + 1) by apply Z.pow_pos_nonneg; lia.
  have [r0 _] := Z.mod_pos_bound a _ hp.
  destruct (Z.lt_ge_cases (a mod 2 ^ (n + 1)) (2 ^ n)) as [lt|ge]; [|done].
  have e : (a mod 2 ^ (n + 1)) mod 2 ^ n = a mod 2 ^ (n + 1).
  { apply Z.mod_small; lia. }
  have := Z.mod_pow2_bits_high (a mod 2 ^ (n + 1)) n n.
  rewrite e Z.mod_pow2_bits_low; [lia|]. rewrite hb. move=> h.
  by have := h ltac:(lia).
Qed.

(** Keys that agree above [n] are ordered by their bit [n]. *)
Lemma agree_lt x y n : 0 <= n -> agree n x y ->
  Z.testbit (to_Z x) n = false -> Z.testbit (to_Z y) n = true ->
  to_Z x < to_Z y.
Proof.
  move=> hn ha hx hy.
  have hp : 2 ^ (n + 1) <> 0 by apply Z.pow_nonzero; lia.
  have dx := Z.div_mod (to_Z x) _ hp.
  have dy := Z.div_mod (to_Z y) _ hp.
  have eq : to_Z x / 2 ^ (n + 1) = to_Z y / 2 ^ (n + 1).
  { rewrite -!Z.shiftr_div_pow2; [lia|lia|].
    apply Z.bits_inj' => i hi. rewrite !Z.shiftr_spec //. apply ha. lia. }
  have rx := mod_pow2_bit_false _ _ hn hx.
  have ry := mod_pow2_bit_true _ _ hn hy.
  rewrite eq in dx. lia.
Qed.

(** The highest bit where two distinct keys differ. *)
Lemma lxor_highest x y : x <> y ->
  let nb := Z.log2 (to_Z (PrimInt63.lxor x y)) in
  to_Z (PrimInt63.lxor x y) <> 0 /\ agree nb x y /\
  Z.testbit (to_Z y) nb = negb (Z.testbit (to_Z x) nb) /\
  (forall n, ~ agree n x y -> n < nb).
Proof.
  move=> ne nb.
  have hx : to_Z (PrimInt63.lxor x y) = Z.lxor (to_Z x) (to_Z y).
  { apply Uint63.lxor_spec'. }
  have nz : to_Z (PrimInt63.lxor x y) <> 0.
  { rewrite hx => /Z.lxor_eq_0_iff /to_Z_inj. exact ne. }
  have pos : 0 < to_Z (PrimInt63.lxor x y).
  { have [] := to_Z_bounded (PrimInt63.lxor x y). lia. }
  have ag : agree nb x y.
  { move=> i hi.
    have := Z.bits_above_log2 (to_Z (PrimInt63.lxor x y)) i ltac:(lia) hi.
    rewrite hx Z.lxor_spec.
    by destruct (Z.testbit (to_Z x) i), (Z.testbit (to_Z y) i). }
  split; [done|split; [done|split]].
  - have := Z.bit_log2 _ pos. rewrite -/nb hx Z.lxor_spec.
    by destruct (Z.testbit (to_Z x) nb), (Z.testbit (to_Z y) nb).
  - move=> n hn. destruct (Z.lt_ge_cases n nb) as [lt|ge]; [done|].
    elim hn. exact: agree_le ge ag.
Qed.

(** ** Trees *)

Module Raw.

Inductive tree (A : Type) : Type :=
| Empty
| Leaf (k : int) (v : A)
| Branch (p m : int) (l r : tree A).
Arguments Empty {A}.
Arguments Leaf {A} k v.
Arguments Branch {A} p m l r.

Section Ops.
  Context {A : Type}.

  Fixpoint find (k : int) (t : tree A) : option A :=
    match t with
    | Empty => None
    | Leaf j v => if PrimInt63.eqb k j then Some v else None
    | Branch _ m l r => if zero_bit k m then find k l else find k r
    end.

  Fixpoint mem (k : int) (t : tree A) : bool :=
    match t with
    | Empty => false
    | Leaf j _ => PrimInt63.eqb k j
    | Branch _ m l r => if zero_bit k m then mem k l else mem k r
    end.

  (** [join p0 t0 p1 t1]: the union of [t0] and [t1], whose keys agree
      with [p0] and [p1] above a bit where [p0] and [p1] differ. *)
  Definition join (p0 : int) (t0 : tree A) (p1 : int) (t1 : tree A) :
    tree A :=
    let m := highest_bit (PrimInt63.lxor p0 p1) in
    if zero_bit p0 m then Branch (mask p0 m) m t0 t1
    else Branch (mask p0 m) m t1 t0.

  Fixpoint add (k : int) (v : A) (t : tree A) : tree A :=
    match t with
    | Empty => Leaf k v
    | Leaf j _ =>
      if PrimInt63.eqb k j then Leaf k v else join k (Leaf k v) j t
    | Branch p m l r =>
      if PrimInt63.eqb (mask k m) p then
        if zero_bit k m then Branch p m (add k v l) r
        else Branch p m l (add k v r)
      else join k (Leaf k v) p t
    end.

  (** A branch, without empty subtrees. *)
  Definition branch (p m : int) (l r : tree A) : tree A :=
    match l, r with
    | Empty, _ => r
    | _, Empty => l
    | _, _ => Branch p m l r
    end.

  Fixpoint remove (k : int) (t : tree A) : tree A :=
    match t with
    | Empty => Empty
    | Leaf j _ => if PrimInt63.eqb k j then Empty else t
    | Branch p m l r =>
      if zero_bit k m then branch p m (remove k l) r
      else branch p m l (remove k r)
    end.

  Definition is_empty (t : tree A) : bool :=
    match t with Empty => true | _ => false end.

  Fixpoint fold {B} (f : int -> A -> B -> B) (t : tree A) (acc : B) : B :=
    match t with
    | Empty => acc
    | Leaf k v => f k v acc
    | Branch _ _ l r => fold f r (fold f l acc)
    end.

  Fixpoint elements_aux (acc : list (int * A)) (t : tree A) :
    list (int * A) :=
    match t with
    | Empty => acc
    | Leaf k v => (k, v) :: acc
    | Branch _ _ l r => elements_aux (elements_aux acc r) l
    end.

  Definition elements (t : tree A) : list (int * A) := elements_aux [] t.

  Fixpoint cardinal (t : tree A) : nat :=
    match t with
    | Empty => 0
    | Leaf _ _ => 1
    | Branch _ _ l r => cardinal l + cardinal r
    end.

  (** ** Specification *)

  Fixpoint mapsto (k : int) (v : A) (t : tree A) : Prop :=
    match t with
    | Empty => False
    | Leaf j w => k = j /\ v = w
    | Branch _ _ l r => mapsto k v l \/ mapsto k v r
    end.

  Definition keys_ok (P : int -> Prop) (t : tree A) : Prop :=
    forall k v, mapsto k v t -> P k.

  (** Well-formedness: the keys of a branch on the bit [n] agree with its
      prefix above [n], and they are split by their bit [n]. Subtrees are
      not empty. *)
  Inductive wf : tree A -> Prop :=
  | wf_Empty : wf Empty
  | wf_Leaf k v : wf (Leaf k v)
  | wf_Branch p m n l r :
    0 <= n < 63 -> to_Z m = 2 ^ n -> low n p -> wf l -> wf r ->
    l <> Empty -> r <> Empty ->
    keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = false) l ->
    keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = true) r ->
    wf (Branch p m l r).

  Lemma find_spec t k v : wf t -> find k t = Some v <-> mapsto k v t.
  Proof.
    move=> w;
    induction w as [|j w|p m n l r hn hm hp wl ihl wr ihr nl nr kl kr];
      cbn.
    - split; [discriminate|done].
    - destruct (PrimInt63.eqb k j) eqn:e.
      + apply Uint63.eqb_spec in e as ->. split.
        * by move=> [] ->.
        * by move=> [_ ->].
      + split; [discriminate|]. move=> [ekj _]. subst j.
        by rewrite Uint63.eqb_refl in e.
    - rewrite (zero_bit_spec k m n) //; [lia|].
      destruct (Z.testbit (to_Z k) n) eqn:hb; cbn.
      + rewrite ihr. split; [by right|]. move=> [h|h] //.
        have [_ h'] := kl _ _ h. congruence.
      + rewrite ihl. split; [by left|]. move=> [h|h] //.
        have [_ h'] := kr _ _ h. congruence.
  Qed.

  Lemma wf_not_empty t : wf t -> t <> Empty -> exists k v, mapsto k v t.
  Proof.
    move=> w.
    induction w as [|j w|p m n l r hn hm hp wl ihl wr ihr nl nr kl kr]
      => // _.
    - by exists j, w.
    - have [k [v h]] := ihl nl. exists k, v. by left.
  Qed.

  Lemma mem_find k t :
    mem k t = match find k t with Some _ => true | None => false end.
  Proof.
    induction t as [|j w|p m l ihl r ihr]; cbn => //.
    - by destruct PrimInt63.eqb.
    - by destruct zero_bit.
  Qed.

  Lemma mem_spec t k : wf t -> mem k t = true <-> exists v, mapsto k v t.
  Proof.
    move=> w. rewrite mem_find. split.
    - destruct (find k t) as [v|] eqn:e => // _. exists v.
      by apply find_spec.
    - move=> [v /(find_spec _ _ _ w) ->]. done.
  Qed.

  Lemma join_mapsto p0 t0 p1 t1 k v :
    mapsto k v (join p0 t0 p1 t1) <-> mapsto k v t0 \/ mapsto k v t1.
  Proof. rewrite /join. destruct zero_bit; cbn; tauto. Qed.

  Lemma join_wf p0 t0 n0 p1 t1 n1 : wf t0 -> wf t1 ->
    t0 <> Empty -> t1 <> Empty -> -1 <= n0 -> -1 <= n1 ->
    keys_ok (fun k => agree n0 k p0) t0 ->
    keys_ok (fun k => agree n1 k p1) t1 ->
    ~ agree (Z.max n0 n1) p0 p1 -> wf (join p0 t0 p1 t1).
  Proof.
    move=> w0 w1 e0 e1 hn0 hn1 k0 k1 nag.
    have ne : p0 <> p1 by move=> e; subst; apply nag, agree_refl.
    have [nz [ag [hb hlt]]] := lxor_highest p0 p1 ne.
    set nb := Z.log2 _ in ag hb hlt.
    have [hm hnb] := highest_bit_spec _ nz.
    have lt := hlt _ nag.
    rewrite /join. set m := highest_bit _.
    rewrite (zero_bit_spec p0 m nb) //; [lia|].
    have hmask := agree_mask p0 m nb hnb hm.
    have k0' : forall k v, mapsto k v t0 ->
      agree nb k (mask p0 m) /\
      Z.testbit (to_Z k) nb = Z.testbit (to_Z p0) nb.
    { move=> k v /k0 hk. split.
      - apply: agree_trans hmask. apply: agree_le hk. lia.
      - apply hk. lia. }
    have k1' : forall k v, mapsto k v t1 ->
      agree nb k (mask p0 m) /\
      Z.testbit (to_Z k) nb = negb (Z.testbit (to_Z p0) nb).
    { move=> k v /k1 hk. split.
      - apply: agree_trans hmask. apply: agree_trans (agree_sym _ _ _ ag).
        apply: agree_le hk. lia.
      - rewrite -hb. apply hk. lia. }
    destruct (Z.testbit (to_Z p0) nb) eqn:h0; cbn.
    - apply (wf_Branch _ _ nb);
        [lia|done|exact: low_mask|done|done|done|done| |].
      + move=> k v /k1' []. by cbn.
      + by move=> k v /k0' [].
    - apply (wf_Branch _ _ nb);
        [lia|done|exact: low_mask|done|done|done|done| |].
      + by move=> k v /k0' [].
      + move=> k v /k1' []. by cbn.
  Qed.

  Lemma join_not_empty p0 t0 p1 t1 : join p0 t0 p1 t1 <> Empty.
  Proof. rewrite /join. by destruct zero_bit. Qed.

  Lemma add_not_empty k v t : add k v t <> Empty.
  Proof.
    destruct t as [|j w|p m l r]; cbn => //.
    - destruct PrimInt63.eqb => //. exact: join_not_empty.
    - destruct PrimInt63.eqb; [by destruct zero_bit|exact: join_not_empty].
  Qed.

  Lemma add_spec t k v : wf t ->
    wf (add k v t) /\
    forall k' v', mapsto k' v' (add k v t) <->
      (k' = k /\ v' = v) \/ (k' <> k /\ mapsto k' v' t).
  Proof.
    move=> w;
    induction w as [|j w|p m n l r hn hm hp wl ihl wr ihr nl nr kl kr];
      cbn.
    - split; [constructor|]. move=> k' v'. cbn. tauto.
    - destruct (PrimInt63.eqb k j) eqn:e.
      + apply Uint63.eqb_spec in e as <-.
        split; [constructor|]. move=> k' v'. cbn.
        split; [tauto|]. move=> [h|[ne [e _]]]; [done|congruence].
      + have ne : k <> j.
        { move=> ekj. subst j. by rewrite Uint63.eqb_refl in e. }
        split.
        * apply (join_wf _ _ (-1) _ _ (-1)); try constructor; try lia;
            try discriminate.
          -- move=> k' v' [-> _]. apply agree_refl.
          -- move=> k' v' [-> _]. apply agree_refl.
          -- by move/agree_eq.
        * move=> k' v'. rewrite join_mapsto. cbn.
          split; [|tauto]. move=> [h|[-> ->]]; [by left|right].
          split; [congruence|done].
    - have wB : wf (Branch p m l r) by econstructor; eauto.
      destruct (PrimInt63.eqb (mask k m) p) eqn:e.
      + move/(mask_eqb_spec k p m n hn hm hp): e => ag.
        rewrite (zero_bit_spec k m n) //; [lia|].
        destruct (Z.testbit (to_Z k) n) eqn:hb; cbn.
        * have [wr' hr'] := ihr.
          split.
          -- apply (wf_Branch _ _ n) => //; [exact: add_not_empty|].
             move=> k' v' /hr' [[-> _]|[_ h]]; [done|]. exact: kr h.
          -- move=> k' v'. rewrite hr'. split.
             ++ move=> [h|[h|[ne h]]].
                ** right. split; [|by left].
                   move=> e'. subst k'. have [_ h'] := kl _ _ h. congruence.
                ** by left.
                ** right. split; [done|by right].
             ++ move=> [h|[ne [h|h]]]; [by right; left|by left|].
                right. by right.
        * have [wl' hl'] := ihl.
          split.
          -- apply (wf_Branch _ _ n) => //; [exact: add_not_empty|].
             move=> k' v' /hl' [[-> _]|[_ h]]; [done|]. exact: kl h.
          -- move=> k' v'. cbn. rewrite hl'. split.
             ++ move=> [[h|[ne h]]|h].
                ** by left.
                ** right. split; [done|by left].
                ** right. split; [|by right].
                   move=> e'. subst k'. have [_ h'] := kr _ _ h. congruence.
             ++ move=> [h|[ne [h|h]]]; [by left; left|by left; right|].
                by right.
      + have nag : ~ agree n k p.
        { move/(mask_eqb_spec k p m n hn hm hp). congruence. }
        split.
        * apply (join_wf _ _ (-1) _ _ n); try constructor; try lia;
            try discriminate; try done.
          -- move=> k' v' [-> _]. apply agree_refl.
          -- move=> k' v' [h|h]; [exact: proj1 (kl _ _ h)|
               exact: proj1 (kr _ _ h)].
          -- by have -> : Z.max (-1) n = n by lia.
        * move=> k' v'. rewrite join_mapsto. cbn.
          have nk : mapsto k' v' l \/ mapsto k' v' r -> k' <> k.
          { move=> [h|h] e'; subst k'; apply nag;
              [exact: proj1 (kl _ _ h)|exact: proj1 (kr _ _ h)]. }
          split.
          -- move=> [[-> ->]|h]; [by left|right]. split; [exact: nk|done].
          -- move=> [[-> ->]|[_ h]]; [by left; split|by right].
  Qed.

  Lemma branch_mapsto p m l r k v :
    mapsto k v (branch p m l r) <-> mapsto k v l \/ mapsto k v r.
  Proof. destruct l, r; cbn; tauto. Qed.

  Lemma branch_wf p m n l r :
    0 <= n < 63 -> to_Z m = 2 ^ n -> low n p -> wf l -> wf r ->
    keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = false) l ->
    keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = true) r ->
    wf (branch p m l r).
  Proof.
    move=> hn hm hp wl wr kl kr.
    destruct l, r => //; apply (wf_Branch _ _ n) => //.
  Qed.

  Lemma remove_spec t k : wf t ->
    wf (remove k t) /\
    forall k' v', mapsto k' v' (remove k t) <-> k' <> k /\ mapsto k' v' t.
  Proof.
    move=> w;
    induction w as [|j w|p m n l r hn hm hp wl ihl wr ihr nl nr kl kr];
      cbn.
    - split; [constructor|tauto].
    - destruct (PrimInt63.eqb k j) eqn:e.
      + apply Uint63.eqb_spec in e as <-.
        split; [constructor|]. move=> k' v'. cbn. intuition congruence.
      + have ne : k <> j.
        { move=> ekj. subst j. by rewrite Uint63.eqb_refl in e. }
        split; [constructor|]. move=> k' v'. cbn.
        split; [|tauto]. move=> [-> ->]. split; [congruence|done].
    - rewrite (zero_bit_spec k m n) //; [lia|].
      destruct (Z.testbit (to_Z k) n) eqn:hb; cbn.
      + have [wr' hr'] := ihr.
        split.
        * apply (branch_wf _ _ n) => //.
          move=> k' v' /hr' [_ h]. exact: kr h.
        * move=> k' v'. rewrite branch_mapsto hr'. split.
          -- move=> [h|[ne h]]; [|by split; [|right]].
             split; [|by left]. move=> e'. subst k'.
             have [_ h'] := kl _ _ h. congruence.
          -- move=> [ne [h|h]]; [by left|by right].
      + have [wl' hl'] := ihl.
        split.
        * apply (branch_wf _ _ n) => //.
          move=> k' v' /hl' [_ h]. exact: kl h.
        * move=> k' v'. rewrite branch_mapsto hl'. split.
          -- move=> [[ne h]|h]; [by split; [|left]|].
             split; [|by right]. move=> e'. subst k'.
             have [_ h'] := kr _ _ h. congruence.
          -- move=> [ne [h|h]]; [by left|by right].
  Qed.

  Lemma elements_aux_app acc t :
    elements_aux acc t = elements t ++ acc.
  Proof.
    rewrite /elements.
    induction t as [|j w|p m l ihl r ihr] in acc |- *; cbn => //.
    by rewrite ihl (ihl (elements_aux [] r)) ihr app_assoc.
  Qed.

  Lemma elements_Branch p m l r :
    elements (Branch p m l r) = elements l ++ elements r.
  Proof. by rewrite {1}/elements /= elements_aux_app. Qed.

  Lemma elements_spec t k v : In (k, v) (elements t) <-> mapsto k v t.
  Proof.
    induction t as [|j w|p m l ihl r ihr]; rewrite ?elements_Branch /=.
    - done.
    - split; [move=> [[-> ->]|[]]|move=> [-> ->]]; by [|left].
    - by rewrite in_app_iff ihl ihr.
  Qed.

  Definition lt_key (x y : int * A) : Prop := to_Z (fst x) < to_Z (fst y).

  Lemma elements_sorted t : wf t -> Sorted lt_key (elements t).
  Proof.
    move=> w.
    induction w as [|j w|p m n l r hn hm hp wl ihl wr ihr nl nr kl kr].
    - constructor.
    - repeat constructor.
    - rewrite elements_Branch.
      apply (SortA_app (eqA := eq)); [exact: eq_equivalence|done|done|].
      move=> [x xv] [y yv] /InA_alt [[x' xv'] [<- /elements_spec hx]]
        /InA_alt [[y' yv'] [<- /elements_spec hy]].
      have [ax bx] := kl _ _ hx. have [ay byy] := kr _ _ hy.
      rewrite /lt_key /=. apply (agree_lt _ _ n); [lia| |done|done].
      exact: agree_trans ax (agree_sym _ _ _ ay).
  Qed.

  Lemma fold_spec {B} (f : int -> A -> B -> B) t acc :
    fold f t acc =
    fold_left (fun a p => f (fst p) (snd p) a) (elements t) acc.
  Proof.
    induction t as [|j w|p m l ihl r ihr] in acc |- *;
      rewrite ?elements_Branch /= //.
    by rewrite fold_left_app -ihl -ihr.
  Qed.

  Lemma cardinal_spec t : cardinal t = length (elements t).
  Proof.
    induction t as [|j w|p m l ihl r ihr]; rewrite ?elements_Branch /= //.
    by rewrite length_app ihl ihr.
  Qed.

  Definition of_list (l : list (int * A)) : tree A :=
    fold_left (fun t p => add (fst p) (snd p) t) l Empty.

  Lemma fold_add_spec l acc :
    NoDupA (fun p p' => fst p = fst p') l -> wf acc ->
    let t := fold_left (fun t p => add (fst p) (snd p) t) l acc in
    wf t /\ forall k v, mapsto k v t <->
      In (k, v) l \/ (mapsto k v acc /\ forall v', ~ In (k, v') l).
  Proof.
    induction l as [|[k0 v0] l ih] in acc |- *; move=> nd w /=.
    - split; [done|]. move=> k v. tauto.
    - inversion nd as [|? ? nin nd']; subst.
      have nin' : forall v', ~ In (k0, v') l.
      { move=> v' h. apply nin. apply InA_alt. by exists (k0, v'). }
      have [wa ha] := add_spec acc k0 v0 w.
      have [wt ht] := ih _ nd' wa.
      split; [done|]. move=> k v. rewrite ht ha. split.
      + move=> [h|[[[-> ->]|[ne h]] hn]].
        * by left; right.
        * by left; left.
        * right. split; [done|]. move=> v' [e|h']; [congruence|].
          exact: hn h'.
      + move=> [[e|h]|[h hn]].
        * case: e => <- <-. right. split; [by left|done].
        * by left.
        * right. split.
          -- right. split; [|done]. move=> e. subst k.
             by apply (hn v0); left.
          -- move=> v' h'. apply (hn v'). by right.
  Qed.

  Lemma of_list_spec l : NoDupA (fun p p' => fst p = fst p') l ->
    wf (of_list l) /\ forall k v, mapsto k v (of_list l) <-> In (k, v) l.
  Proof.
    move=> nd. have [w h] := fold_add_spec l Empty nd wf_Empty.
    split; [done|]. move=> k v. rewrite h. by split; [move=> [|[]]|left].
  Qed.

  (** ** Union *)

  (** [union s t]: the bindings of [s], and those of [t] whose key is not
      bound in [s]. The two trees are merged along their common prefixes:
      a subtree of one of them that the other does not reach is kept as
      it is. *)
  Fixpoint union (s t : tree A) {struct s} : tree A :=
    match s with
    | Empty => t
    | Leaf k v => add k v t
    | Branch p m s0 s1 =>
      let fix union_s (t : tree A) : tree A :=
        match t with
        | Empty => s
        | Leaf k v => if mem k s then s else add k v s
        | Branch q n t0 t1 =>
          if PrimInt63.eqb m n then
            if PrimInt63.eqb p q then Branch p m (union s0 t0) (union s1 t1)
            else join p s q t
          else if PrimInt63.ltb n m then
            (* [s] branches on a higher bit *)
            if PrimInt63.eqb (mask q m) p then
              if zero_bit q m then Branch p m (union s0 t) s1
              else Branch p m s0 (union s1 t)
            else join p s q t
          else
            (* [t] branches on a higher bit *)
            if PrimInt63.eqb (mask p n) q then
              if zero_bit p n then Branch q n (union_s t0) t1
              else Branch q n t0 (union_s t1)
            else join p s q t
        end in
      union_s t
    end.

  Definition orelse (o o' : option A) : option A :=
    match o with Some _ => o | None => o' end.

  Lemma union_Branch_Branch p m s0 s1 q n t0 t1 :
    let s := Branch p m s0 s1 in
    let t := Branch q n t0 t1 in
    union s t =
    if PrimInt63.eqb m n then
      if PrimInt63.eqb p q then Branch p m (union s0 t0) (union s1 t1)
      else join p s q t
    else if PrimInt63.ltb n m then
      if PrimInt63.eqb (mask q m) p then
        if zero_bit q m then Branch p m (union s0 t) s1
        else Branch p m s0 (union s1 t)
      else join p s q t
    else
      if PrimInt63.eqb (mask p n) q then
        if zero_bit p n then Branch q n (union s t0) t1
        else Branch q n t0 (union s t1)
      else join p s q t.
  Proof. reflexivity. Qed.

  Lemma find_mapsto_orelse u s t : wf u -> wf s -> wf t ->
    (forall k v, mapsto k v u <-> mapsto k v s \/ mapsto k v t) ->
    forall k, find k u = orelse (find k s) (find k t).
  Proof.
    move=> wu ws wt h k. rewrite /orelse.
    destruct (find k s) as [v|] eqn:es.
    - apply/find_spec => //. apply h. left. exact/find_spec.
    - destruct (find k t) as [v|] eqn:et.
      + apply/find_spec => //. apply h. right. exact/find_spec.
      + destruct (find k u) as [v|] eqn:eu => //.
        move/(find_spec _ _ _ wu): eu => /h [/(find_spec _ _ _ ws)|
          /(find_spec _ _ _ wt)]; congruence.
  Qed.

  Lemma keys_orelse (P : int -> Prop) u s t : wf u -> wf s -> wf t ->
    (forall k, find k u = orelse (find k s) (find k t)) ->
    keys_ok P s -> keys_ok P t -> keys_ok P u.
  Proof.
    move=> wu ws wt h ks kt k v /(find_spec _ _ _ wu). rewrite h /orelse.
    destruct (find k s) as [w|] eqn:es.
    - move=> _. exact: (ks k w (proj1 (find_spec _ _ _ ws) es)).
    - move/(find_spec _ _ _ wt). exact: kt.
  Qed.

  Lemma not_empty_orelse u s t : wf s ->
    (forall k, find k u = orelse (find k s) (find k t)) ->
    s <> Empty -> u <> Empty.
  Proof.
    move=> ws h ne eu. have [k [v hk]] := wf_not_empty _ ws ne.
    have := h k. rewrite (proj2 (find_spec _ _ _ ws) hk) eu. discriminate.
  Qed.

  Lemma find_add t k v k' : wf t ->
    find k' (add k v t) =
    if PrimInt63.eqb k' k then Some v else find k' t.
  Proof.
    move=> w. have [wa ha] := add_spec t k v w.
    destruct (PrimInt63.eqb k' k) eqn:e.
    - apply Uint63.eqb_spec in e. subst k'.
      apply/find_spec => //. apply ha. by left.
    - have ne : k' <> k.
      { move=> e'. subst k'. by rewrite Uint63.eqb_refl in e. }
      destruct (find k' t) as [w'|] eqn:et.
      + apply/find_spec => //. apply ha. right. split => //.
        exact/find_spec.
      + destruct (find k' (add k v t)) as [w'|] eqn:ea => //.
        move/(find_spec _ _ _ wa): ea => /ha [[e1 _]|[_ h]];
          [congruence|].
        move/(find_spec _ _ _ w): h. congruence.
  Qed.

  Lemma find_keys_none (P : int -> Prop) t k : wf t -> keys_ok P t ->
    ~ P k -> find k t = None.
  Proof.
    move=> w kt nk. destruct (find k t) as [v|] eqn:e => //.
    move/(find_spec _ _ _ w): e => /kt. done.
  Qed.

  (** The bit [m] of keys that agree with [p] above a lower bit. *)
  Lemma zero_bit_agree k p m n n' : 0 <= n -> to_Z m = 2 ^ n -> n' < n ->
    agree n' k p -> zero_bit k m = zero_bit p m.
  Proof.
    move=> hn hm lt ag. rewrite !(zero_bit_spec _ m n) //. by rewrite ag.
  Qed.

  Lemma pow2_eq_inj n n' : 0 <= n -> 0 <= n' -> 2 ^ n = 2 ^ n' -> n = n'.
  Proof. move=> h h' e. exact: (Z.pow_inj_r 2 n n') => //; lia. Qed.

  Lemma pow2_lt_inj n n' : 0 <= n -> 0 <= n' -> 2 ^ n < 2 ^ n' -> n < n'.
  Proof. move=> h h'. apply Z.pow_lt_mono_r_iff; lia. Qed.

  Lemma union_spec s t : wf s -> wf t ->
    wf (union s t) /\
    forall k, find k (union s t) = orelse (find k s) (find k t).
  Proof.
    move=> ws. revert t.
    induction ws as [|j w|p m nm s0 s1 hnm hm hp ws0 ih0 ws1 ih1 ns0 ns1
      ks0 ks1] => t wt.
    - by split.
    - have [wa _] := add_spec t j w wt. split => // k.
      rewrite /union find_add //. cbn. by destruct PrimInt63.eqb.
    - set s := Branch p m s0 s1.
      have ws : wf s by apply (wf_Branch _ _ nm).
      have zbm : forall k, zero_bit k m = negb (Z.testbit (to_Z k) nm).
      { move=> k. apply zero_bit_spec => //. lia. }
      have ks : keys_ok (fun k => agree nm k p) s.
      { by move=> k v [/ks0 []|/ks1 []]. }
      have zs0 : keys_ok (fun k => zero_bit k m = true) s0.
      { move=> k v /ks0 [_ hb]. by rewrite zbm hb. }
      have zs1 : keys_ok (fun k => zero_bit k m = false) s1.
      { move=> k v /ks1 [_ hb]. by rewrite zbm hb. }
      have fs : forall k, find k s =
        if zero_bit k m then find k s0 else find k s1 by [].
      induction wt as [|j w|q n nn t0 t1 hnn hn hq wt0 iht0 wt1 iht1 nt0
        nt1 kt0 kt1].
      + split => // k. rewrite /orelse. cbn [find]. by destruct find.
      + change (union s (Leaf j w)) with
          (if mem j s then s else add j w s).
        destruct (mem j s) eqn:em.
        * split => // k. rewrite /orelse. cbn [find].
          destruct (find k s) eqn:e => //.
          destruct (PrimInt63.eqb k j) eqn:ekj => //.
          apply Uint63.eqb_spec in ekj. subst k.
          move: em. rewrite mem_find e. discriminate.
        * have [wa _] := add_spec s j w ws.
          split => // k. rewrite find_add // /orelse. cbn [find].
          destruct (PrimInt63.eqb k j) eqn:ekj.
          -- apply Uint63.eqb_spec in ekj. subst k.
             move: em. rewrite mem_find. by destruct find.
          -- by destruct find.
      + set t := Branch q n t0 t1.
        have wt : wf t by apply (wf_Branch _ _ nn).
        have zbn : forall k, zero_bit k n = negb (Z.testbit (to_Z k) nn).
        { move=> k. apply zero_bit_spec => //. lia. }
        have kt : keys_ok (fun k => agree nn k q) t.
        { by move=> k v [/kt0 []|/kt1 []]. }
        have zt0 : keys_ok (fun k => zero_bit k n = true) t0.
        { move=> k v /kt0 [_ hb]. by rewrite zbn hb. }
        have zt1 : keys_ok (fun k => zero_bit k n = false) t1.
        { move=> k v /kt1 [_ hb]. by rewrite zbn hb. }
        have ft : forall k, find k t =
          if zero_bit k n then find k t0 else find k t1 by [].
        (* The disjoint case, for [join]. *)
        have hjoin : ~ agree (Z.max nm nn) p q ->
          wf (join p s q t) /\
          forall k, find k (join p s q t) = orelse (find k s) (find k t).
        { move=> nag.
          have wj : wf (join p s q t).
          { apply (join_wf _ _ nm _ _ nn) => //; lia. }
          split => //. apply find_mapsto_orelse => //. exact: join_mapsto. }
        rewrite union_Branch_Branch -/s -/t.
        destruct (PrimInt63.eqb m n) eqn:emn.
        * apply Uint63.eqb_spec in emn. subst n.
          have enn : nm = nn by apply pow2_eq_inj; lia.
          subst nn.
          destruct (PrimInt63.eqb p q) eqn:epq.
          -- apply Uint63.eqb_spec in epq. subst q.
             have [wu0 hu0] := ih0 t0 wt0.
             have [wu1 hu1] := ih1 t1 wt1.
             split.
             ++ apply (wf_Branch _ _ nm) => //.
                ** exact: not_empty_orelse hu0 ns0.
                ** exact: not_empty_orelse hu1 ns1.
                ** exact: keys_orelse hu0 ks0 kt0.
                ** exact: keys_orelse hu1 ks1 kt1.
             ++ move=> k. cbn [find]. rewrite hu0 hu1 fs ft.
                by destruct zero_bit.
          -- apply hjoin. rewrite Z.max_id => ag.
             enough (PrimInt63.eqb p q = true) by congruence.
             apply/Uint63.eqb_spec. apply to_Z_inj, Z.bits_inj' => i hi.
             destruct (Z.le_gt_cases i nm) as [le|gt].
             ++ by rewrite hp // hq.
             ++ exact: ag.
        * have nmn : to_Z m <> to_Z n.
          { move=> e. enough (PrimInt63.eqb m n = true) by congruence.
            apply/Uint63.eqb_spec.
            exact: to_Z_inj. }
          destruct (PrimInt63.ltb n m) eqn:lnm.
          -- (* [s] branches on a higher bit *)
             move/Uint63.ltb_spec: lnm. rewrite hm hn => lnm.
             have lt : nn < nm by apply pow2_lt_inj; lia.
             destruct (PrimInt63.eqb (mask q m) p) eqn:eqm.
             ++ move/(mask_eqb_spec q p m nm hnm hm hp): eqm => ag.
                have kt' : keys_ok (fun k => agree nm k p) t.
                { move=> k v /kt hk. apply: agree_trans ag.
                  apply: agree_le hk. lia. }
                have zt : keys_ok (fun k => zero_bit k m = zero_bit q m) t.
                { move=> k v /kt hk.
                  exact: (zero_bit_agree k q m nm nn ltac:(lia) hm lt hk). }
                destruct (zero_bit q m) eqn:zq.
                ** have [wu hu] := ih0 t wt.
                   split.
                   --- apply (wf_Branch _ _ nm) => //.
                       +++ exact: not_empty_orelse hu ns0.
                       +++ apply: (keys_orelse _ _ _ _ wu ws0 wt hu ks0).
                           move=> k v h. split; [exact: kt' h|].
                           move: (zt k v h).
                           by rewrite !zbm; destruct Z.testbit.
                   --- move=> k. cbn [find]. rewrite hu fs /orelse.
                       destruct (zero_bit k m) eqn:zk => //.
                       destruct (find k s1) => //.
                       symmetry. apply: (find_keys_none _ _ _ wt zt).
                       congruence.
                ** have [wu hu] := ih1 t wt.
                   split.
                   --- apply (wf_Branch _ _ nm) => //.
                       +++ exact: not_empty_orelse hu ns1.
                       +++ apply: (keys_orelse _ _ _ _ wu ws1 wt hu ks1).
                           move=> k v h. split; [exact: kt' h|].
                           move: (zt k v h).
                           by rewrite !zbm; destruct Z.testbit.
                   --- move=> k. cbn [find]. rewrite hu fs /orelse.
                       destruct (zero_bit k m) eqn:zk => //.
                       destruct (find k s0) => //.
                       symmetry. apply: (find_keys_none _ _ _ wt zt).
                       congruence.
             ++ apply hjoin. have -> : Z.max nm nn = nm by lia.
                move=> ag.
                enough (PrimInt63.eqb (mask q m) p = true) by congruence.
                apply/(mask_eqb_spec q p m nm hnm hm hp). exact: agree_sym.
          -- (* [t] branches on a higher bit *)
             have lmn : to_Z m < to_Z n.
             { destruct (Z.lt_total (to_Z m) (to_Z n)) as [l|[e|g]] => //.
               have := proj2 (Uint63.ltb_spec n m) g. congruence. }
             rewrite hm hn in lmn.
             have lt : nm < nn by apply pow2_lt_inj; lia.
             destruct (PrimInt63.eqb (mask p n) q) eqn:epm.
             ++ move/(mask_eqb_spec p q n nn hnn hn hq): epm => ag.
                have ks' : keys_ok (fun k => agree nn k q) s.
                { move=> k v /ks hk. apply: agree_trans ag.
                  apply: agree_le hk. lia. }
                have zs : keys_ok (fun k => zero_bit k n = zero_bit p n) s.
                { move=> k v /ks hk.
                  exact: (zero_bit_agree k p n nn nm ltac:(lia) hn lt hk). }
                destruct (zero_bit p n) eqn:zp.
                ** have [wu hu] := iht0.
                   split.
                   --- apply (wf_Branch _ _ nn) => //.
                       +++ exact: not_empty_orelse hu ltac:(discriminate).
                       +++ apply: (keys_orelse _ _ _ _ wu ws wt0 hu _ kt0).
                           move=> k v h. split; [exact: ks' h|].
                           move: (zs k v h).
                           by rewrite !zbn; destruct Z.testbit.
                   --- move=> k. cbn [find]. rewrite hu ft /orelse.
                       destruct (zero_bit k n) eqn:zk => //.
                       rewrite (find_keys_none _ _ _ ws zs) //. congruence.
                ** have [wu hu] := iht1.
                   split.
                   --- apply (wf_Branch _ _ nn) => //.
                       +++ exact: not_empty_orelse hu ltac:(discriminate).
                       +++ apply: (keys_orelse _ _ _ _ wu ws wt1 hu _ kt1).
                           move=> k v h. split; [exact: ks' h|].
                           move: (zs k v h).
                           by rewrite !zbn; destruct Z.testbit.
                   --- move=> k. cbn [find]. rewrite hu ft /orelse.
                       destruct (zero_bit k n) eqn:zk => //.
                       rewrite (find_keys_none _ _ _ ws zs) //. congruence.
             ++ apply hjoin. have -> : Z.max nm nn = nn by lia.
                move=> ag.
                enough (PrimInt63.eqb (mask p n) q = true) by congruence.
                by apply/(mask_eqb_spec p q n nn hnn hn hq).
  Qed.
End Ops.

Section Map.
  Context {A B : Type}.

  Fixpoint mapi (f : int -> A -> B) (t : tree A) : tree B :=
    match t with
    | Empty => Empty
    | Leaf k v => Leaf k (f k v)
    | Branch p m l r => Branch p m (mapi f l) (mapi f r)
    end.

  Fixpoint map (f : A -> B) (t : tree A) : tree B :=
    match t with
    | Empty => Empty
    | Leaf k v => Leaf k (f v)
    | Branch p m l r => Branch p m (map f l) (map f r)
    end.

  Lemma mapi_spec f t k v :
    mapsto k v (mapi f t) <-> exists w, v = f k w /\ mapsto k w t.
  Proof.
    induction t as [|j w|p m l ihl r ihr]; cbn.
    - by split; [|move=> [? []]].
    - split; [move=> [-> ->]; by exists w|]. by move=> [w' [-> [-> ->]]].
    - rewrite ihl ihr. split.
      + by move=> [[w' [-> h]]|[w' [-> h]]]; exists w'; [split; [|left]|
          split; [|right]].
      + by move=> [w' [-> [h|h]]]; [left|right]; exists w'.
  Qed.

  Lemma map_mapi f t : map f t = mapi (fun _ => f) t.
  Proof. induction t; cbn; congruence. Qed.

  Lemma mapi_not_empty f t : t <> Empty -> mapi f t <> Empty.
  Proof. by destruct t. Qed.

  Lemma mapi_wf f t : wf t -> wf (mapi f t).
  Proof.
    move=> w;
    induction w as [|j w|p m n l r hn hm hp wl ihl wr ihr nl nr kl kr];
      cbn; [constructor|constructor|].
    apply (wf_Branch _ _ n) => //; try exact: mapi_not_empty.
    - move=> k v /mapi_spec [w' [_ h]]. exact: kl h.
    - move=> k v /mapi_spec [w' [_ h]]. exact: kr h.
  Qed.
End Map.


(** ** Inclusion and equality

    Both walk the two trees along their common prefixes, and stop at the
    first difference. *)

(** The facts that a branch gives on the keys of its subtrees. *)
Lemma mem_keys {C} (P : int -> Prop) (t : tree C) k : wf t -> keys_ok P t ->
  mem k t = true -> P k.
Proof. move=> w h /(mem_spec _ _ w) [v hv]. exact: h hv. Qed.

Lemma mem_some {C} (t : tree C) : wf t -> t <> Empty ->
  exists k, mem k t = true.
Proof.
  move=> w ne. have [k [v h]] := wf_not_empty _ w ne. exists k.
  apply/mem_spec => //. by exists v.
Qed.

Lemma branch_keys {C} p m n (l r : tree C) : 0 <= n < 63 ->
  to_Z m = 2 ^ n -> wf l -> wf r ->
  keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = false) l ->
  keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = true) r ->
  (forall k, mem k l = true ->
    agree n k p /\ Z.testbit (to_Z k) n = false /\ zero_bit k m = true) /\
  (forall k, mem k r = true ->
    agree n k p /\ Z.testbit (to_Z k) n = true /\ zero_bit k m = false).
Proof.
  move=> hn hm wl wr kl kr. split => k /mem_keys h.
  - have [ag b] := h _ wl kl. rewrite (zero_bit_spec k m n) // ?b //. lia.
  - have [ag b] := h _ wr kr. rewrite (zero_bit_spec k m n) // ?b //. lia.
Qed.

(** Keys that agree with [p] above [n] and differ at [n'] force
    [n' <= n]. *)
Lemma agree_split n n' p k0 k1 : agree n k0 p -> agree n k1 p ->
  Z.testbit (to_Z k0) n' = false -> Z.testbit (to_Z k1) n' = true ->
  n' <= n.
Proof.
  move=> a0 a1 b0 b1. destruct (Z.le_gt_cases n' n) as [le|gt] => //.
  have := a0 n' gt. have := a1 n' gt. congruence.
Qed.

Lemma low_agree_eq n p q k : low n p -> low n q ->
  agree n k p -> agree n k q -> p = q.
Proof.
  move=> lp lq ap aq. apply to_Z_inj, Z.bits_inj' => i hi.
  destruct (Z.le_gt_cases i n) as [le|gt].
  - by rewrite lp // lq.
  - by rewrite -ap // aq.
Qed.

Section Compare.
  Context {A B : Type}.

  (** [subset s t]: the keys of [s] are keys of [t]. *)
  Fixpoint subset (s : tree A) (t : tree B) {struct s} : bool :=
    match s with
    | Empty => true
    | Leaf k _ => mem k t
    | Branch p m s0 s1 =>
      let fix subset_s (t : tree B) : bool :=
        match t with
        | Empty | Leaf _ _ => false
        | Branch q n t0 t1 =>
          if PrimInt63.ltb m n then
            (* [t] branches on a higher bit: the keys of [s] can only be
               on one side. A prefix that differs is found below. *)
            if zero_bit p n then subset_s t0 else subset_s t1
          else if PrimInt63.eqb m n then
            if PrimInt63.eqb p q then
              if subset s0 t0 then subset s1 t1 else false
            else false
          else false
        end in
      subset_s t
    end.

  Lemma subset_Branch_Branch p m s0 s1 q n t0 t1 :
    let s := Branch p m s0 s1 in
    let t := Branch q n t0 t1 in
    subset s t =
    if PrimInt63.ltb m n then
      if zero_bit p n then subset s t0 else subset s t1
    else if PrimInt63.eqb m n then
      if PrimInt63.eqb p q then
        if subset s0 t0 then subset s1 t1 else false
      else false
    else false.
  Proof. reflexivity. Qed.

  Definition incl (s : tree A) (t : tree B) : Prop :=
    forall k, mem k s = true -> mem k t = true.

  Lemma subset_spec s t : wf s -> wf t -> subset s t = true <-> incl s t.
  Proof.
    move=> ws. revert t.
    induction ws as [|j w|p m nm s0 s1 hnm hm hp ws0 ih0 ws1 ih1 ns0 ns1
      ks0 ks1] => t wt.
    - by split.
    - cbn [subset]. split.
      + move=> h k /=. by move/Uint63.eqb_spec => ->.
      + move=> h. apply h => /=. exact: Uint63.eqb_refl.
    - set s := Branch p m s0 s1.
      have [ks0' ks1'] := branch_keys _ _ _ _ _ hnm hm ws0 ws1 ks0 ks1.
      have ms : forall k, mem k s =
        if zero_bit k m then mem k s0 else mem k s1 by [].
      have ks : forall k, mem k s = true -> agree nm k p.
      { move=> k. rewrite ms. case: zero_bit => [/ks0'|/ks1'] []//. }
      have [k0 h0] := mem_some _ ws0 ns0.
      have [k1 h1] := mem_some _ ws1 ns1.
      have [a0 [b0 z0]] := ks0' _ h0.
      have [a1 [b1 z1]] := ks1' _ h1.
      have m0 : mem k0 s = true by rewrite ms z0.
      have m1 : mem k1 s = true by rewrite ms z1.
      induction wt as [|j w|q n nn t0 t1 hnn hn hq wt0 iht0 wt1 iht1 nt0
        nt1 kt0 kt1].
      + split => // h. by have := h _ m0.
      + split => // h. move: (h _ m0) (h _ m1) => /=.
        move=> /Uint63.eqb_spec e0 /Uint63.eqb_spec e1. subst. congruence.
      + set t := Branch q n t0 t1.
        have [kt0' kt1'] := branch_keys _ _ _ _ _ hnn hn wt0 wt1 kt0 kt1.
        have mt : forall k, mem k t =
          if zero_bit k n then mem k t0 else mem k t1 by [].
        have kt : forall k, mem k t = true -> agree nn k q.
        { move=> k. rewrite mt. case: zero_bit => [/kt0'|/kt1'] []//. }
        rewrite subset_Branch_Branch -/s -/t.
        destruct (PrimInt63.ltb m n) eqn:lmn.
        * (* [t] branches on a higher bit *)
          move/Uint63.ltb_spec: lmn. rewrite hm hn => lmn.
          have lt : nm < nn by apply pow2_lt_inj; lia.
          have zs : forall k, mem k s = true ->
            zero_bit k n = zero_bit p n.
          { move=> k /ks hk.
            exact: (zero_bit_agree k p n nn nm ltac:(lia) hn lt hk). }
          destruct (zero_bit p n) eqn:zp.
          -- rewrite iht0. split => h k hk.
             ++ rewrite mt zs //. exact: h.
             ++ have := h k hk. by rewrite mt zs.
          -- rewrite iht1. split => h k hk.
             ++ rewrite mt zs //. exact: h.
             ++ have := h k hk. by rewrite mt zs.
        * have nlt : ~ nm < nn.
          { move=> l. enough (PrimInt63.ltb m n = true) by congruence.
            apply/Uint63.ltb_spec. rewrite hm hn.
            apply Z.pow_lt_mono_r; lia. }
          destruct (PrimInt63.eqb m n) eqn:emn.
          -- apply Uint63.eqb_spec in emn. subst n.
             have enn : nm = nn by apply pow2_eq_inj; lia.
             subst nn.
             destruct (PrimInt63.eqb p q) eqn:epq.
             ++ apply Uint63.eqb_spec in epq. subst q.
                have -> : (if subset s0 t0 then subset s1 t1 else false) =
                  subset s0 t0 && subset s1 t1 by case: subset.
                rewrite andb_true_iff (ih0 _ wt0) (ih1 _ wt1). split.
                ** move=> [i0 i1] k. rewrite ms mt.
                   case: zero_bit; [exact: i0|exact: i1].
                ** move=> h. split => k hk.
                   --- have [_ [_ zk]] := ks0' _ hk.
                       have := h k. by rewrite ms mt zk; apply.
                   --- have [_ [_ zk]] := ks1' _ hk.
                       have := h k. by rewrite ms mt zk; apply.
             ++ split => // h.
                have e := low_agree_eq nm p q k0 hp hq a0 (kt _ (h _ m0)).
                by rewrite e Uint63.eqb_refl in epq.
          -- (* [s] branches on a higher bit: two of its keys differ there,
                but not the keys of [t] *)
             have nmn : nm <> nn.
             { move=> e. subst nn. enough (PrimInt63.eqb m n = true)
                 by congruence.
               apply/Uint63.eqb_spec. apply to_Z_inj. by rewrite hm hn. }
             split => // h.
             have := agree_split _ _ _ _ _ (kt _ (h _ m0))
               (kt _ (h _ m1)) b0 b1.
             lia.
  Qed.

  (** [equal cmp s t]: the same keys, with values related by [cmp]. The
      shape of a tree only depends on its keys. *)
  Fixpoint equal (cmp : A -> B -> bool) (s : tree A) (t : tree B) : bool :=
    match s, t with
    | Empty, Empty => true
    | Leaf k v, Leaf k' v' => if PrimInt63.eqb k k' then cmp v v' else false
    | Branch p m s0 s1, Branch q n t0 t1 =>
      if PrimInt63.eqb m n then
        if PrimInt63.eqb p q then
          if equal cmp s0 t0 then equal cmp s1 t1 else false
        else false
      else false
    | _, _ => false
    end.

  Definition equiv (cmp : A -> B -> bool) (s : tree A) (t : tree B) :=
    (forall k, mem k s = mem k t) /\
    (forall k v v', mapsto k v s -> mapsto k v' t -> cmp v v' = true).

  (** Two distinct keys of a branch. *)
  Lemma branch_two_keys {C} p m n (l r : tree C) : 0 <= n < 63 ->
    to_Z m = 2 ^ n -> wf l -> wf r -> l <> Empty -> r <> Empty ->
    keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = false) l ->
    keys_ok (fun k => agree n k p /\ Z.testbit (to_Z k) n = true) r ->
    exists k0 k1, mem k0 (Branch p m l r) = true /\
      mem k1 (Branch p m l r) = true /\
      agree n k0 p /\ agree n k1 p /\
      Z.testbit (to_Z k0) n = false /\ Z.testbit (to_Z k1) n = true.
  Proof.
    move=> hn hm wl wr nl nr kl kr.
    have [kl' kr'] := branch_keys _ _ _ _ _ hn hm wl wr kl kr.
    have [k0 h0] := mem_some _ wl nl. have [k1 h1] := mem_some _ wr nr.
    have [a0 [b0 z0]] := kl' _ h0. have [a1 [b1 z1]] := kr' _ h1.
    exists k0, k1. cbn [mem]. by rewrite z0 z1.
  Qed.

  Lemma equal_spec cmp s t : wf s -> wf t ->
    equal cmp s t = true <-> equiv cmp s t.
  Proof.
    move=> ws. revert t.
    induction ws as [|j w|p m nm s0 s1 hnm hm hp ws0 ih0 ws1 ih1 ns0 ns1
      ks0 ks1] => t wt;
    destruct wt as [|j' w'|q n nn t0 t1 hnn hn hq wt0 wt1 nt0 nt1 kt0 kt1].
    (* Empty *)
    - split => // _.
    - split => // -[h _]. have := h j'. by rewrite /= Uint63.eqb_refl.
    - split => // -[h _].
      have [k0 [_ [h0 _]]] :=
        branch_two_keys _ _ _ _ _ hnn hn wt0 wt1 nt0 nt1 kt0 kt1.
      by rewrite -h in h0.
    (* Leaf *)
    - split => // -[h _]. have := h j. by rewrite /= Uint63.eqb_refl.
    - cbn [equal]. destruct (PrimInt63.eqb j j') eqn:e.
      + apply Uint63.eqb_spec in e. subst j'. split.
        * move=> hc. split => // k v v' [-> ->] [_ ->]. done.
        * move=> [_ h]. exact: h.
      + split => // -[h _]. have := h j. rewrite /= Uint63.eqb_refl e.
        discriminate.
    - split => // -[h _].
      have [k0 [k1 [h0 [h1 [_ [_ [b0 b1]]]]]]] :=
        branch_two_keys _ _ _ _ _ hnn hn wt0 wt1 nt0 nt1 kt0 kt1.
      rewrite -h /= in h0. rewrite -h /= in h1.
      move/Uint63.eqb_spec: h0 => e0. move/Uint63.eqb_spec: h1 => e1.
      subst. congruence.
    (* Branch *)
    - split => // -[h _].
      have [k0 [_ [h0 _]]] :=
        branch_two_keys _ _ _ _ _ hnm hm ws0 ws1 ns0 ns1 ks0 ks1.
      by rewrite h in h0.
    - split => // -[h _].
      have [k0 [k1 [h0 [h1 [_ [_ [b0 b1]]]]]]] :=
        branch_two_keys _ _ _ _ _ hnm hm ws0 ws1 ns0 ns1 ks0 ks1.
      rewrite h /= in h0. rewrite h /= in h1.
      move/Uint63.eqb_spec: h0 => e0. move/Uint63.eqb_spec: h1 => e1.
      subst. congruence.
    - set s := Branch p m s0 s1. set t := Branch q n t0 t1.
      have [ks0' ks1'] := branch_keys _ _ _ _ _ hnm hm ws0 ws1 ks0 ks1.
      have [kt0' kt1'] := branch_keys _ _ _ _ _ hnn hn wt0 wt1 kt0 kt1.
      have ms : forall k, mem k s =
        if zero_bit k m then mem k s0 else mem k s1 by [].
      have mt : forall k, mem k t =
        if zero_bit k n then mem k t0 else mem k t1 by [].
      have ks : forall k, mem k s = true -> agree nm k p.
      { move=> k. rewrite ms. case: zero_bit => [/ks0'|/ks1'] []//. }
      have kt : forall k, mem k t = true -> agree nn k q.
      { move=> k. rewrite mt. case: zero_bit => [/kt0'|/kt1'] []//. }
      have [k0 [k1 [h0 [h1 [_ [_ [b0 b1]]]]]]] :=
        branch_two_keys _ _ _ _ _ hnm hm ws0 ws1 ns0 ns1 ks0 ks1.
      have [k0' [k1' [h0' [h1' [_ [_ [b0' b1']]]]]]] :=
        branch_two_keys _ _ _ _ _ hnn hn wt0 wt1 nt0 nt1 kt0 kt1.
      (* Equivalent trees branch on the same bit, with the same prefix. *)
      have same : forall (h : forall k, mem k s = mem k t), m = n /\ p = q.
      { move=> h.
        have l1 := agree_split _ _ _ _ _ (ks _ (eq_trans (h k0') h0'))
          (ks _ (eq_trans (h k1') h1')) b0' b1'.
        have l2 := agree_split _ _ _ _ _ (kt _ (eq_trans (eq_sym (h k0)) h0))
          (kt _ (eq_trans (eq_sym (h k1)) h1)) b0 b1.
        have e : nm = nn by lia. subst nn.
        split; [apply to_Z_inj; by rewrite hm hn|].
        exact: (low_agree_eq nm p q k0 hp hq (ks _ h0)
          (kt _ (eq_trans (eq_sym (h k0)) h0))). }
      change (equal cmp s t) with
        (if PrimInt63.eqb m n then
          if PrimInt63.eqb p q then
            if equal cmp s0 t0 then equal cmp s1 t1 else false
          else false
        else false).
      destruct (PrimInt63.eqb m n) eqn:emn; last first.
      { split => // -[h _]. have [e _] := same h. subst n.
        by rewrite Uint63.eqb_refl in emn. }
      destruct (PrimInt63.eqb p q) eqn:epq; last first.
      { split => // -[h _]. have [_ e] := same h. subst q.
        by rewrite Uint63.eqb_refl in epq. }
      apply Uint63.eqb_spec in emn. apply Uint63.eqb_spec in epq.
      subst n q.
      have -> : (if equal cmp s0 t0 then equal cmp s1 t1 else false) =
        equal cmp s0 t0 && equal cmp s1 t1 by case: equal.
      rewrite andb_true_iff (ih0 _ wt0) (ih1 _ wt1).
      (* Keys on the wrong side of the bit [m] are in neither subtree. *)
      have n0 : forall (C : Type) (u : tree C), wf u ->
        (forall k, mem k u = true -> zero_bit k m = true) ->
        forall k, zero_bit k m = false -> mem k u = false.
      { move=> C u _ hu k zk. case e: (mem k u) => //.
        by rewrite (hu _ e) in zk. }
      have n1 : forall (C : Type) (u : tree C), wf u ->
        (forall k, mem k u = true -> zero_bit k m = false) ->
        forall k, zero_bit k m = true -> mem k u = false.
      { move=> C u _ hu k zk. case e: (mem k u) => //.
        by rewrite (hu _ e) in zk. }
      have zs0 : forall k, mem k s0 = true -> zero_bit k m = true.
      { by move=> k /ks0' [_ []]. }
      have zs1 : forall k, mem k s1 = true -> zero_bit k m = false.
      { by move=> k /ks1' [_ []]. }
      have zt0 : forall k, mem k t0 = true -> zero_bit k m = true.
      { by move=> k /kt0' [_ []]. }
      have zt1 : forall k, mem k t1 = true -> zero_bit k m = false.
      { by move=> k /kt1' [_ []]. }
      have mapsto_mem : forall (C : Type) (u : tree C) k v, wf u ->
        mapsto k v u -> mem k u = true.
      { move=> C u k v wu hu. apply/mem_spec => //. by exists v. }
      split.
      + move=> [[h0m h0c] [h1m h1c]]. split.
        * move=> k. rewrite ms mt. by case: zero_bit.
        * move=> k v v' [hs|hs] [ht|ht].
          -- exact: h0c hs ht.
          -- have := zs0 _ (mapsto_mem _ _ _ _ ws0 hs).
             by rewrite (zt1 _ (mapsto_mem _ _ _ _ wt1 ht)).
          -- have := zs1 _ (mapsto_mem _ _ _ _ ws1 hs).
             by rewrite (zt0 _ (mapsto_mem _ _ _ _ wt0 ht)).
          -- exact: h1c hs ht.
      + move=> [hm' hc]. split; split.
        * move=> k. case zk: (zero_bit k m).
          -- have := hm' k. by rewrite ms mt zk.
          -- by rewrite (n0 _ _ ws0 zs0 _ zk) (n0 _ _ wt0 zt0 _ zk).
        * move=> k v v' hs ht. apply: (hc k); by left.
        * move=> k. case zk: (zero_bit k m).
          -- by rewrite (n1 _ _ ws1 zs1 _ zk) (n1 _ _ wt1 zt1 _ zk).
          -- have := hm' k. by rewrite ms mt zk.
        * move=> k v v' hs ht. apply: (hc k); by right.
  Qed.
End Compare.

End Raw.

(** ** Keys: primitive integers in unsigned order *)

Module IntOT <: OrderedType.OrderedType.
  Definition t := int.
  Definition eq : t -> t -> Prop := @Logic.eq t.
  Definition lt (x y : t) : Prop := to_Z x < to_Z y.

  Lemma eq_refl x : eq x x.
  Proof. reflexivity. Qed.
  Lemma eq_sym x y : eq x y -> eq y x.
  Proof. by move=> ->. Qed.
  Lemma eq_trans x y z : eq x y -> eq y z -> eq x z.
  Proof. by move=> -> ->. Qed.
  Lemma lt_trans x y z : lt x y -> lt y z -> lt x z.
  Proof. rewrite /lt. lia. Qed.
  Lemma lt_not_eq x y : lt x y -> ~ eq x y.
  Proof. rewrite /lt /eq => h e. subst. lia. Qed.

  Lemma gt_of_not x y : PrimInt63.ltb x y = false ->
    PrimInt63.eqb x y = false -> lt y x.
  Proof.
    move=> h e. rewrite /lt.
    have nlt : ~ to_Z x < to_Z y by rewrite -Uint63.ltb_spec h.
    have ne : to_Z x <> to_Z y.
    { move=> /to_Z_inj /Uint63.eqb_spec. by rewrite e. }
    lia.
  Qed.

  Definition compare (x y : t) : Compare lt eq x y :=
    match PrimInt63.ltb x y as b
      return PrimInt63.ltb x y = b -> Compare lt eq x y with
    | true => fun h => @LT _ lt eq x y (proj1 (Uint63.ltb_spec x y) h)
    | false => fun h =>
      match PrimInt63.eqb x y as b
        return PrimInt63.eqb x y = b -> Compare lt eq x y with
      | true => fun e => @EQ _ lt eq x y (proj1 (Uint63.eqb_spec x y) e)
      | false => fun e => @GT _ lt eq x y (gt_of_not x y h e)
      end Logic.eq_refl
    end Logic.eq_refl.

  Lemma neq_of x y : PrimInt63.eqb x y = false -> ~ eq x y.
  Proof. move=> e h. by rewrite (proj2 (Uint63.eqb_spec x y) h) in e. Qed.

  Definition eq_dec (x y : t) : {eq x y} + {~ eq x y} :=
    match PrimInt63.eqb x y as b
      return PrimInt63.eqb x y = b -> {eq x y} + {~ eq x y} with
    | true => fun e => left (proj1 (Uint63.eqb_spec x y) e)
    | false => fun e => right (neq_of x y e)
    end Logic.eq_refl.
End IntOT.

(** Sorted association lists, to reuse [FMapList]'s [equal] and [map2]. *)
Module L := FMapList.Raw IntOT.

Section Lists.
  Context {A : Type}.

  Lemma InA_eqke k v (l : list (int * A)) :
    InA (@L.PX.eqke A) (k, v) l <-> In (k, v) l.
  Proof.
    rewrite InA_alt. split.
    - move=> [[k' v'] [[/= e e'] h]]. by subst.
    - move=> h. by exists (k, v).
  Qed.

  Lemma elements_MapsTo (t : Raw.tree A) k v :
    L.PX.MapsTo k v (Raw.elements t) <-> Raw.mapsto k v t.
  Proof. by rewrite /L.PX.MapsTo InA_eqke Raw.elements_spec. Qed.

  Lemma elements_In (t : Raw.tree A) k :
    L.PX.In k (Raw.elements t) <-> exists v : A, Raw.mapsto k v t.
  Proof.
    split; move=> [v h]; exists v; by apply elements_MapsTo.
  Qed.

  Lemma elements_Sorted (t : Raw.tree A) : Raw.wf t ->
    Sorted (@L.PX.ltk A) (Raw.elements t).
  Proof. exact: Raw.elements_sorted. Qed.

  Lemma find_L (t : Raw.tree A) l x : Raw.wf t -> Sorted (@L.PX.ltk A) l ->
    (forall k v, Raw.mapsto k v t <-> In (k, v) l) ->
    Raw.find x t = L.find x l.
  Proof.
    move=> w s h.
    destruct (Raw.find x t) as [v|] eqn:e.
    - symmetry. apply L.find_1 => //. rewrite /L.PX.MapsTo InA_eqke -h.
      by apply Raw.find_spec.
    - destruct (L.find x l) as [v|] eqn:e' => //.
      apply L.find_2 in e'. rewrite /L.PX.MapsTo InA_eqke -h in e'.
      by rewrite (proj2 (Raw.find_spec _ _ _ w) e') in e.
  Qed.
End Lists.

(** ** Finite maps *)

Module Make <: FMapInterface.Sfun IntOT.
  Local Set Implicit Arguments.
  Local Unset Strict Implicit.

  Module E := IntOT.
  Definition key := int.

  #[universes(template)]
  Record t_ (elt : Type) := Mk { this : Raw.tree elt; is_wf : Raw.wf this }.
  Definition t := t_.

  Section Elt.
  Variable elt elt' elt'' : Type.
  Implicit Types m : t elt.
  Implicit Types x y : key.
  Implicit Types e : elt.

  Definition empty : t elt := Mk Raw.wf_Empty.
  Definition is_empty m : bool := Raw.is_empty (this m).
  Definition add x e m : t elt :=
    Mk (proj1 (Raw.add_spec _ x e (is_wf m))).
  Definition remove x m : t elt :=
    Mk (proj1 (Raw.remove_spec _ x (is_wf m))).
  Definition mem x m : bool := Raw.mem x (this m).
  Definition find x m : option elt := Raw.find x (this m).
  Definition map (f : elt -> elt') m : t elt' :=
    @Mk _ (Raw.map f (this m))
      (eq_ind_r Raw.wf (Raw.mapi_wf _ _ (is_wf m)) (Raw.map_mapi f _)).
  Definition mapi (f : key -> elt -> elt') m : t elt' :=
    Mk (Raw.mapi_wf f _ (is_wf m)).
  Definition elements m : list (key * elt) := Raw.elements (this m).
  Definition cardinal m : nat := Raw.cardinal (this m).
  Definition fold (A : Type) (f : key -> elt -> A -> A) m (i : A) : A :=
    Raw.fold f (this m) i.
  Definition equal (cmp : elt -> elt -> bool) m m' : bool :=
    Raw.equal cmp (this m) (this m').

  Lemma map2_wf f m (m' : t elt') :
    let l := L.map2 f (Raw.elements (this m)) (Raw.elements (this m')) in
    Raw.wf (Raw.of_list l) /\
    forall k (v : elt''), Raw.mapsto k v (Raw.of_list l) <-> List.In (k, v) l.
  Proof.
    apply Raw.of_list_spec, L.PX.Sort_NoDupA, L.map2_sorted;
      apply elements_Sorted, is_wf.
  Qed.

  Definition map2 (f : option elt -> option elt' -> option elt'') m
    (m' : t elt') : t elt'' := Mk (proj1 (map2_wf f m m')).

  Definition MapsTo x e m : Prop := Raw.mapsto x e (this m).
  Definition In x m : Prop := exists e, MapsTo x e m.
  Definition Empty m : Prop := forall a e, ~ MapsTo a e m.
  Definition eq_key (p p' : key * elt) := E.eq (fst p) (fst p').
  Definition eq_key_elt (p p' : key * elt) :=
    E.eq (fst p) (fst p') /\ snd p = snd p'.
  Definition lt_key (p p' : key * elt) := E.lt (fst p) (fst p').

  Lemma MapsTo_1 m x y e : E.eq x y -> MapsTo x e m -> MapsTo y e m.
  Proof. by move=> ->. Qed.

  Lemma mem_1 m x : In x m -> mem x m = true.
  Proof. by move/(Raw.mem_spec _ x (is_wf m)). Qed.
  Lemma mem_2 m x : mem x m = true -> In x m.
  Proof. by move/(Raw.mem_spec _ x (is_wf m)). Qed.

  Lemma empty_1 : Empty empty.
  Proof. by move=> a e. Qed.

  Lemma is_empty_1 m : Empty m -> is_empty m = true.
  Proof.
    rewrite /Empty /MapsTo /is_empty.
    destruct m as [t w] => /= h.
    destruct t as [|k v|p b l r]; [done| |];
      have [k' [v' hk]] := Raw.wf_not_empty _ w ltac:(discriminate);
      by elim (h k' v').
  Qed.

  Lemma is_empty_2 m : is_empty m = true -> Empty m.
  Proof.
    destruct m as [[|k v|p b l r] w]; rewrite /is_empty /=; try discriminate.
    by move=> _ a e.
  Qed.

  Lemma add_1 m x y e : E.eq x y -> MapsTo y e (add x e m).
  Proof.
    move=> <-. apply (proj2 (Raw.add_spec _ x e (is_wf m))). by left.
  Qed.
  Lemma add_2 m x y e e' : ~ E.eq x y -> MapsTo y e m ->
    MapsTo y e (add x e' m).
  Proof.
    move=> ne h. apply (proj2 (Raw.add_spec _ x e' (is_wf m))).
    right. split; [move=> e''; by apply ne|done].
  Qed.
  Lemma add_3 m x y e e' : ~ E.eq x y -> MapsTo y e (add x e' m) ->
    MapsTo y e m.
  Proof.
    move=> ne /(proj2 (Raw.add_spec _ x e' (is_wf m))) [[e1 _]|[_ h]] //.
    by elim ne.
  Qed.

  Lemma remove_1 m x y : E.eq x y -> ~ In y (remove x m).
  Proof.
    move=> <- [e /(proj2 (Raw.remove_spec _ x (is_wf m)))] [ne _].
    by elim ne.
  Qed.
  Lemma remove_2 m x y e : ~ E.eq x y -> MapsTo y e m ->
    MapsTo y e (remove x m).
  Proof.
    move=> ne h. apply (proj2 (Raw.remove_spec _ x (is_wf m))).
    split; [move=> e'; by apply ne|done].
  Qed.
  Lemma remove_3 m x y e : MapsTo y e (remove x m) -> MapsTo y e m.
  Proof. by move/(proj2 (Raw.remove_spec _ x (is_wf m))) => [_ h]. Qed.

  Lemma find_1 m x e : MapsTo x e m -> find x m = Some e.
  Proof. exact: (proj2 (Raw.find_spec _ _ _ (is_wf m))). Qed.
  Lemma find_2 m x e : find x m = Some e -> MapsTo x e m.
  Proof. exact: (proj1 (Raw.find_spec _ _ _ (is_wf m))). Qed.

  Lemma elements_1 m x e :
    MapsTo x e m -> InA eq_key_elt (x, e) (elements m).
  Proof. by move/elements_MapsTo. Qed.
  Lemma elements_2 m x e :
    InA eq_key_elt (x, e) (elements m) -> MapsTo x e m.
  Proof. by move/elements_MapsTo. Qed.
  Lemma elements_3 m : sort lt_key (elements m).
  Proof. exact: elements_Sorted (is_wf m). Qed.
  Lemma elements_3w m : NoDupA eq_key (elements m).
  Proof. exact: L.PX.Sort_NoDupA (elements_3 m). Qed.

  Lemma cardinal_1 m : cardinal m = length (elements m).
  Proof. exact: Raw.cardinal_spec. Qed.

  Lemma fold_1 m (A : Type) (i : A) (f : key -> elt -> A -> A) :
    fold f m i = fold_left (fun a p => f (fst p) (snd p) a) (elements m) i.
  Proof. exact: Raw.fold_spec. Qed.

  Definition Equal m m' := forall y, find y m = find y m'.
  Definition Equiv (eq_elt : elt -> elt -> Prop) m m' :=
    (forall k, In k m <-> In k m') /\
    (forall k e e', MapsTo k e m -> MapsTo k e' m' -> eq_elt e e').
  Definition Equivb (cmp : elt -> elt -> bool) := Equiv (Cmp cmp).

  Lemma Equivb_raw cmp m m' :
    Equivb cmp m m' <-> Raw.equiv cmp (this m) (this m').
  Proof.
    rewrite /Equivb /Equiv /Raw.equiv /Cmp /In /MapsTo.
    have hm := Raw.mem_spec _ _ (is_wf m).
    have hm' := Raw.mem_spec _ _ (is_wf m').
    split; move=> [h1 h2]; split => //.
    - move=> k. apply eq_true_iff_eq. by rewrite hm hm'.
    - move=> k. by rewrite -hm -hm' h1.
  Qed.

  Lemma equal_1 m m' cmp : Equivb cmp m m' -> equal cmp m m' = true.
  Proof. move/Equivb_raw. apply Raw.equal_spec; apply is_wf. Qed.
  Lemma equal_2 m m' cmp : equal cmp m m' = true -> Equivb cmp m m'.
  Proof.
    move=> h. apply/Equivb_raw. move: h. apply Raw.equal_spec; apply is_wf.
  Qed.
  End Elt.

  Lemma map_1 (elt elt' : Type) (m : t elt) x e (f : elt -> elt') :
    MapsTo x e m -> MapsTo x (f e) (map f m).
  Proof.
    rewrite /MapsTo /map /= Raw.map_mapi Raw.mapi_spec => h. by exists e.
  Qed.
  Lemma map_2 (elt elt' : Type) (m : t elt) x (f : elt -> elt') :
    In x (map f m) -> In x m.
  Proof.
    rewrite /In /MapsTo /map /= Raw.map_mapi.
    move=> [e /Raw.mapi_spec [w [_ h]]]. by exists w.
  Qed.

  Lemma mapi_1 (elt elt' : Type) (m : t elt) x e (f : key -> elt -> elt') :
    MapsTo x e m -> exists y, E.eq y x /\ MapsTo x (f y e) (mapi f m).
  Proof.
    move=> h. exists x. split; [done|]. apply Raw.mapi_spec. by exists e.
  Qed.
  Lemma mapi_2 (elt elt' : Type) (m : t elt) x (f : key -> elt -> elt') :
    In x (mapi f m) -> In x m.
  Proof. move=> [e /Raw.mapi_spec [w [_ h]]]. by exists w. Qed.

  Lemma find_elements (elt : Type) (m : t elt) x :
    find x m = L.find x (elements m).
  Proof.
    apply find_L; [exact: is_wf|exact: elements_3|].
    move=> k v. by rewrite Raw.elements_spec.
  Qed.

  Lemma map2_1 (elt elt' elt'' : Type) (m : t elt) (m' : t elt') x
    (f : option elt -> option elt' -> option elt'') :
    In x m \/ In x m' -> find x (map2 f m m') = f (find x m) (find x m').
  Proof.
    move=> h. rewrite (find_elements m) (find_elements m').
    have [w hm] := map2_wf f m m'.
    rewrite /find /map2 /=.
    rewrite (find_L _ _ x w _ hm); [apply L.map2_sorted; apply elements_3|].
    apply L.map2_1; [exact: elements_3|exact: elements_3|].
    move: h. rewrite /In. setoid_rewrite <- elements_In. done.
  Qed.

  Lemma map2_2 (elt elt' elt'' : Type) (m : t elt) (m' : t elt') x
    (f : option elt -> option elt' -> option elt'') :
    In x (map2 f m m') -> In x m \/ In x m'.
  Proof.
    move=> [e h]. rewrite /In -!elements_In.
    apply (@L.map2_2 _ _ _ f); [exact: elements_3|exact: elements_3|].
    exists e. rewrite /L.PX.MapsTo InA_eqke.
    by apply (proj2 (map2_wf f m m')).
  Qed.
  (** Union, besides [Sfun]: the bindings of [m], and those of [m'] whose
      key is not bound in [m]. *)
  Definition union (elt : Type) (m m' : t elt) : t elt :=
    Mk (proj1 (Raw.union_spec _ _ (is_wf m) (is_wf m'))).

  Lemma union_find (elt : Type) (m m' : t elt) x :
    find x (union m m') =
    match find x m with Some e => Some e | None => find x m' end.
  Proof.
    rewrite /find /union /=.
    rewrite (proj2 (Raw.union_spec _ _ (is_wf m) (is_wf m')) x) /Raw.orelse.
    by destruct Raw.find.
  Qed.

  (** Inclusion of the keys, besides [Sfun]. *)
  Definition subset (elt elt' : Type) (m : t elt) (m' : t elt') : bool :=
    Raw.subset (this m) (this m').

  Lemma subset_spec (elt elt' : Type) (m : t elt) (m' : t elt') :
    subset m m' = true <-> forall x, In x m -> In x m'.
  Proof.
    rewrite /subset (Raw.subset_spec _ _ (is_wf m) (is_wf m')) /Raw.incl.
    have hm := Raw.mem_spec _ _ (is_wf m).
    have hm' := Raw.mem_spec _ _ (is_wf m').
    split => h x; [rewrite /In /MapsTo -hm -hm'|rewrite hm hm']; exact: h.
  Qed.

  Lemma union_In (elt : Type) (m m' : t elt) x :
    In x (union m m') <-> In x m \/ In x m'.
  Proof.
    split.
    - move=> [e he]. have := find_1 he. rewrite union_find.
      destruct (find x m) as [e'|] eqn:h => he'.
      + left. exists e'. exact: find_2.
      + right. exists e. exact: find_2.
    - move=> [[e he]|[e he]]; have h := find_1 he.
      + exists e. apply find_2. by rewrite union_find h.
      + destruct (find x m) as [e'|] eqn:h'.
        * exists e'. apply find_2. by rewrite union_find h'.
        * exists e. apply find_2. by rewrite union_find h' h.
  Qed.
End Make.
