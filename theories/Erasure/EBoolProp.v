(* Turning boolean hypotheses into propositions, for the [simple] tactics of
   the erasure transformations (EInlining, EConstantsToValues, EUnboxing).

   They used [autorewrite] with [andb_and], [forallb_Forall] and
   [Forall_forall] on all hypotheses, which is slow: each rewrite under a
   conjunction or an implication goes through setoid rewriting. Here the
   lemmas are applied as views to the hypotheses, recursively under
   conjunctions; the goal and the conclusions of implications still need
   setoid rewriting (with [rewrite_strat], faster than [autorewrite]). *)
From MetaRocq.Utils Require Import utils.

(* Whether [T] has, at the top or under conjunctions, a boolean conjunction,
   a [forallb] or a [Forall] to turn into a proposition. *)
Ltac needs_b2p T :=
  lazymatch T with
  | ?A /\ ?B => first [needs_b2p A | needs_b2p B]
  | is_true (_ && _) => idtac
  | is_true (forallb _ _) => idtac
  | Forall _ _ => idtac
  | _ => fail
  end.

(* The same, in the conclusion of an implication. *)
Ltac needs_b2p_concl T :=
  lazymatch T with
  | _ -> ?U => needs_b2p_concl U
  | _ => needs_b2p T
  end.

(* The same, in the premises or the conclusion of a goal, or in either side
   of an equivalence. *)
Ltac needs_b2p_goal T :=
  lazymatch T with
  | ?A -> ?B => first [needs_b2p A | needs_b2p_goal B]
  | ?A <-> ?B => first [needs_b2p_goal A | needs_b2p_goal B]
  | _ => needs_b2p T
  end.

(* Turn the hypothesis [H] into a proposition, as [needs_b2p] detects. *)
Ltac b2p H :=
  lazymatch type of H with
  | _ /\ _ =>
      let H1 := fresh "H" in let H2 := fresh "H" in
      destruct H as [H1 H2]; b2p H1; b2p H2;
      pose proof (conj H1 H2) as H; clear H1 H2
  | is_true (_ && _) => apply andb_and in H; b2p H
  | is_true (forallb _ _) => apply forallb_Forall in H; b2p H
  | Forall _ _ =>
      let H' := fresh H in
      pose proof (proj1 (Forall_forall _ _) H) as H'; clear H; rename H' into H
  | _ => idtac
  end.
