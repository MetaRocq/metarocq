(* Distributed under the terms of the MIT license. *)
(* Renaming the levels of clauses along a function between two level sets,
   and the transport of their semantics and of entailment. *)
From Stdlib Require Import ssreflect ssrbool ssrfun ZArith.
From Stdlib Require Import Program RelationClasses Morphisms.
From Stdlib Require Import Orders OrderedTypeAlt OrderedTypeEx MSetList
  MSetInterface MSetAVL MSetFacts FMapInterface MSetProperties MSetDecide.
From MetaRocq.Utils Require Import utils NonEmptyLevelExprSet SemiLattice.
From MetaRocq.Common.LoopChecking Require Import Common Interfaces
  HornClauses InitialSemilattice HornSemilatticeEquiv.
From Equations Require Import Equations.

Module Rename (LS1 LS2 : LevelSets) (T1 : HornSemilatticeSig LS1)
  (T2 : HornSemilatticeSig LS2).

  (** The semantics of clauses only depend on the values of their levels. *)
  Section Ext.
  Import Semilattice.

  Lemma interp_nes_ext {S} {SL : Semilattice S Q.t}
    (V V' : LS1.Level.t -> S) u :
    (forall l, LS1.LevelSet.In l (LS1.NES.levels u) -> V l = V' l) ->
    LS1.NES.interp_nes V u ≡ LS1.NES.interp_nes V' u.
  Proof.
    move: u; apply: LS1.NES.elim.
    - move=> [l k] h. rewrite !LS1.NES.interp_nes_singleton /=.
      rewrite (h l); [|reflexivity].
      apply LS1.NES.levels_spec. exists k. now apply LS1.NES.singleton_spec.
    - move=> [l k] u ih _ h. rewrite !LS1.NES.interp_nes_add /=.
      rewrite ih.
      { move=> l' /LS1.NES.levels_spec [k' hin]. apply h.
        apply LS1.NES.levels_spec. exists k'. apply LS1.NES.add_spec.
        now right. }
      rewrite (h l); [|reflexivity].
      apply LS1.NES.levels_spec. exists k. apply LS1.NES.add_spec. now left.
  Qed.

  Lemma clause_sem_ext {S} {SL : Semilattice S Q.t}
    (V V' : LS1.Level.t -> S) cl :
    (forall l, LS1.LevelSet.In l (T1.Clauses.clause_levels cl) -> V l = V' l) ->
    T1.clause_sem V cl <-> T1.clause_sem V' cl.
  Proof.
    destruct cl as [prems [l k]] => h; cbn.
    rewrite (interp_nes_ext V V' prems).
    { move=> l' hl'. apply h, T1.Clauses.clause_levels_spec. now left. }
    rewrite (h l) //. apply T1.Clauses.clause_levels_spec. now right.
  Qed.

  Lemma clauses_sem_ext {S} {SL : Semilattice S Q.t} (V V' : LS1.Level.t -> S)
    cls :
    (forall l, LS1.LevelSet.In l (T1.Clauses.clauses_levels cls) ->
      V l = V' l) ->
    T1.clauses_sem V cls <-> T1.clauses_sem V' cls.
  Proof.
    move=> h. split => hs cl hin.
    - rewrite -(clause_sem_ext V V'); [|now apply hs].
      move=> l hl. apply h, T1.Clauses.clauses_levels_spec. now exists cl.
    - rewrite (clause_sem_ext V V'); [|now apply hs].
      move=> l hl. apply h, T1.Clauses.clauses_levels_spec. now exists cl.
  Qed.
  End Ext.

  Section Ren.
  Context (f : LS1.Level.t -> LS2.Level.t).

  Definition ren_expr (e : LS1.LevelExpr.t) : LS2.LevelExpr.t := (f e.1, e.2).

  Definition ren_nes (u : LS1.NES.t) : LS2.NES.t :=
    let '(e, es) := LS1.NES.to_nonempty_list u in
    LS2.NES.add_list (List.map ren_expr es) (LS2.NES.singleton (ren_expr e)).

  Lemma ren_nes_spec u e' :
    LS2.LevelExprSet.In e' (LS2.NES.t_set (ren_nes u)) <->
    exists e, LS1.LevelExprSet.In e (LS1.NES.t_set u) /\ e' = ren_expr e.
  Proof.
    rewrite /ren_nes.
    have he := LS1.NES.to_nonempty_list_spec' u.
    destruct LS1.NES.to_nonempty_list as [e es]; cbn in he.
    rewrite LS2.NES.add_list_spec LS2.NES.singleton_spec in_map_iff.
    setoid_rewrite LS1.NES.In_elements. rewrite -he /=.
    split.
    - move=> [[e0 [<- hin]]|->].
      + exists e0; split => //. now right.
      + exists e; split => //. now left.
    - move=> [e0 [[<-|hin] ->]].
      + now right.
      + left. now exists e0.
  Qed.

  Lemma ren_nes_singleton e :
    ren_nes (LS1.NES.singleton e) = LS2.NES.singleton (ren_expr e).
  Proof.
    apply LS2.NES.equal_exprsets => e'.
    rewrite ren_nes_spec LS2.NES.singleton_spec.
    setoid_rewrite LS1.NES.singleton_spec.
    split.
    - by move=> [e0 [-> ->]].
    - move=> ->. now exists e.
  Qed.

  Lemma ren_nes_add e u :
    ren_nes (LS1.NES.add e u) = LS2.NES.add (ren_expr e) (ren_nes u).
  Proof.
    apply LS2.NES.equal_exprsets => e'.
    rewrite ren_nes_spec LS2.NES.add_spec ren_nes_spec.
    setoid_rewrite LS1.NES.add_spec.
    split.
    - move=> [e0 [[->|hin] ->]]; [now left|right; now exists e0].
    - move=> [->|[e0 [hin ->]]].
      + exists e; split => //. now left.
      + exists e0; split => //. now right.
  Qed.

  Import Semilattice.

  Lemma interp_ren_nes {S} {SL : Semilattice S Q.t} (V : LS2.Level.t -> S) u :
    LS2.NES.interp_nes V (ren_nes u) ≡
    LS1.NES.interp_nes (fun l => V (f l)) u.
  Proof.
    move: u; apply: LS1.NES.elim.
    - move=> [l k].
      rewrite ren_nes_singleton LS2.NES.interp_nes_singleton
        LS1.NES.interp_nes_singleton.
      reflexivity.
    - move=> [l k] u ih _.
      rewrite ren_nes_add LS2.NES.interp_nes_add LS1.NES.interp_nes_add ih.
      reflexivity.
  Qed.

  Definition ren_clause (cl : T1.Clauses.clause) : T2.Clauses.clause :=
    (ren_nes cl.1, ren_expr cl.2).

  Lemma clause_sem_ren {S} {SL : Semilattice S Q.t} (V : LS2.Level.t -> S) cl :
    T2.clause_sem V (ren_clause cl) <-> T1.clause_sem (fun l => V (f l)) cl.
  Proof.
    destruct cl as [prems [l k]]; cbn.
    now rewrite interp_ren_nes.
  Qed.

  Definition ren_clauses (cls : T1.Clauses.Clauses.t) : T2.Clauses.Clauses.t :=
    T1.Clauses.Clauses.fold
      (fun cl acc => T2.Clauses.Clauses.add (ren_clause cl) acc)
      cls T2.Clauses.Clauses.empty.

  Lemma ren_clauses_spec cls cl' :
    T2.Clauses.Clauses.In cl' (ren_clauses cls) <->
    exists cl, T1.Clauses.Clauses.In cl cls /\ cl' = ren_clause cl.
  Proof.
    rewrite /ren_clauses. move: cl'.
    apply T1.Clauses.ClausesProp.fold_rec.
    - move=> s he cl'. split.
      + by move/T2.Clauses.Clauses.empty_spec.
      + move=> [cl [hin _]]. now apply he in hin.
    - move=> x a s' s'' hin nin hadd ih cl'.
      rewrite T2.Clauses.Clauses.add_spec ih.
      split.
      + move=> [->|[cl [hin' ->]]].
        * exists x. split => //. apply hadd. now left.
        * exists cl. split => //. apply hadd. now right.
      + move=> [cl [hin' ->]].
        move/hadd: hin' => [<-|hin']; [now left|right; now exists cl].
  Qed.

  Lemma clauses_sem_ren {S} {SL : Semilattice S Q.t}
    (V : LS2.Level.t -> S) cls :
    T2.clauses_sem V (ren_clauses cls) <->
    T1.clauses_sem (fun l => V (f l)) cls.
  Proof.
    split.
    - move=> h cl hin. apply clause_sem_ren, h, ren_clauses_spec.
      now exists cl.
    - move=> h cl' /ren_clauses_spec [cl [hin ->]].
      apply clause_sem_ren. now apply h.
  Qed.

  (** Entailment *)

  Lemma ren_nes_add_prems n u :
    ren_nes (LS1.NES.add_prems n u) = LS2.NES.add_prems n (ren_nes u).
  Proof.
    apply LS2.NES.equal_exprsets => e'.
    rewrite /LS1.NES.add_prems /LS2.NES.add_prems.
    rewrite ren_nes_spec LS2.NES.map_spec.
    setoid_rewrite LS1.NES.map_spec. setoid_rewrite ren_nes_spec.
    split.
    - move=> [e0 [[e1 [hin ->]] ->]]. exists (ren_expr e1).
      split; [now exists e1|]. by destruct e1.
    - move=> [e0 [[e1 [hin ->]] ->]]. exists (LS1.NES.add_expr n e1).
      split; [now exists e1|]. by destruct e1.
  Qed.

  Lemma ren_clause_add_clause n cl :
    ren_clause (T1.Clauses.add_clause n cl) =
    T2.Clauses.add_clause n (ren_clause cl).
  Proof.
    destruct cl as [prems [l k]].
    cbn -[ren_nes LS1.NES.add_prems LS2.NES.add_prems].
    now rewrite /ren_clause /= ren_nes_add_prems.
  Qed.

  Lemma in_pred_closure_ren cls cl :
    T1.Clauses.in_pred_closure cls cl ->
    T2.Clauses.in_pred_closure (ren_clauses cls) (ren_clause cl).
  Proof.
    case.
    - move=> cl0 n hin. rewrite ren_clause_add_clause. constructor.
      apply ren_clauses_spec. now exists cl0.
    - move=> x k. rewrite /ren_clause /= ren_nes_singleton /=.
      exact (T2.Clauses.predcl _ (f x) k).
  Qed.

  Lemma entails_ren cls cl :
    T1.Clauses.entails cls cl ->
    T2.Clauses.entails (ren_clauses cls) (ren_clause cl).
  Proof.
    induction 1 as [prems concl hin|prems' concl' prems concl hp he ih hs].
    - apply T2.Clauses.clause_in. apply ren_nes_spec. now exists concl.
    - move: ih. rewrite /ren_clause /= ren_nes_add => ih.
      eapply T2.Clauses.clause_cut; tea.
      + exact (in_pred_closure_ren _ _ hp).
      + move=> e /ren_nes_spec [e0 [hin ->]]. apply ren_nes_spec.
        exists e0. split => //. now apply hs.
  Qed.

  Lemma entails_clauses_ren cls cls' :
    T1.Clauses.entails_clauses cls cls' ->
    T2.Clauses.entails_clauses (ren_clauses cls) (ren_clauses cls').
  Proof.
    move=> h cl' /ren_clauses_spec [cl [hin ->]]. apply entails_ren, h, hin.
  Qed.

  (** Levels *)

  Definition ren_levels (s : LS1.LevelSet.t) : LS2.LevelSet.t :=
    LS1.LevelSet.fold (fun l acc => LS2.LevelSet.add (f l) acc) s
      LS2.LevelSet.empty.

  Lemma ren_levels_spec s l' :
    LS2.LevelSet.In l' (ren_levels s) <->
    exists l, LS1.LevelSet.In l s /\ l' = f l.
  Proof.
    rewrite /ren_levels. move: l'.
    apply T1.Clauses.FLS.LevelSetProp.fold_rec.
    - move=> s' he l'. split.
      + by move/LS2.LevelSet.empty_spec.
      + move=> [l [hin _]]. now apply he in hin.
    - move=> x a s' s'' hin nin hadd ih l'.
      rewrite LS2.LevelSet.add_spec ih.
      split.
      + move=> [->|[l [hin' ->]]].
        * exists x. split => //. apply hadd. now left.
        * exists l. split => //. apply hadd. now right.
      + move=> [l [hin' ->]].
        move/hadd: hin' => [<-|hin']; [now left|right; now exists l].
  Qed.

  Lemma levels_ren_nes u l' :
    LS2.LevelSet.In l' (LS2.NES.levels (ren_nes u)) <->
    LS2.LevelSet.In l' (ren_levels (LS1.NES.levels u)).
  Proof.
    rewrite LS2.NES.levels_spec ren_levels_spec.
    setoid_rewrite LS1.NES.levels_spec. setoid_rewrite ren_nes_spec.
    split.
    - move=> [k [[l k'] [hin [= hl hk]]]]. subst. exists l. split => //.
      now exists k'.
    - move=> [l [[k hin] ->]]. exists k. now exists (l, k).
  Qed.

  Lemma clauses_levels_ren cls l' :
    LS2.LevelSet.In l' (T2.Clauses.clauses_levels (ren_clauses cls)) <->
    LS2.LevelSet.In l' (ren_levels (T1.Clauses.clauses_levels cls)).
  Proof.
    rewrite T2.Clauses.clauses_levels_spec ren_levels_spec.
    setoid_rewrite T1.Clauses.clauses_levels_spec.
    setoid_rewrite ren_clauses_spec.
    setoid_rewrite T2.Clauses.clause_levels_spec.
    setoid_rewrite T1.Clauses.clause_levels_spec.
    split.
    - move=> [cl' [[cl [hin ->]] h]].
      destruct cl as [prems [l k]]; cbn in h.
      move: h => [/levels_ren_nes/ren_levels_spec [l0 [hl0 ->]]|->].
      + exists l0. split => //. exists (prems, (l, k)). split => //.
        now left.
      + exists l. split => //. exists (prems, (l, k)). split => //.
        now right.
    - move=> [l [[[prems [l1 k]] [hin h]] ->]].
      exists (ren_clause (prems, (l1, k))).
      split; [now exists (prems, (l1, k))|].
      cbn in h |- *. move: h => [hl|->]; [left|now right].
      apply levels_ren_nes, ren_levels_spec. now exists l.
  Qed.

  (** Clause sets *)

  Lemma ren_clauses_add cl cls :
    T2.Clauses.Clauses.Equal (ren_clauses (T1.Clauses.Clauses.add cl cls))
      (T2.Clauses.Clauses.add (ren_clause cl) (ren_clauses cls)).
  Proof.
    move=> cl'. rewrite T2.Clauses.Clauses.add_spec !ren_clauses_spec.
    setoid_rewrite T1.Clauses.Clauses.add_spec.
    split.
    - move=> [cl0 [[->|hin] ->]]; [now left|right; now exists cl0].
    - move=> [->|[cl0 [hin ->]]]; [exists cl|exists cl0]; split => //;
        [now left|now right].
  Qed.

  Lemma ren_clauses_union cls cls' :
    T2.Clauses.Clauses.Equal (ren_clauses (T1.Clauses.Clauses.union cls cls'))
      (T2.Clauses.Clauses.union (ren_clauses cls) (ren_clauses cls')).
  Proof.
    move=> cl'. rewrite T2.Clauses.Clauses.union_spec !ren_clauses_spec.
    setoid_rewrite T1.Clauses.Clauses.union_spec.
    split.
    - move=> [cl0 [[hin|hin] ->]]; [left|right]; now exists cl0.
    - move=> [[cl0 [hin ->]]|[cl0 [hin ->]]]; exists cl0; split => //;
        [now left|now right].
  Qed.

  #[global] Instance ren_clauses_proper :
    Proper (T1.Clauses.Clauses.Equal ==> T2.Clauses.Clauses.Equal) ren_clauses.
  Proof.
    move=> cls cls' e cl'. rewrite !ren_clauses_spec.
    setoid_rewrite e. reflexivity.
  Qed.

  Lemma ren_clauses_of_le l r :
    T2.Clauses.Clauses.Equal (ren_clauses (T1.Clauses.clauses_of_le l r))
      (T2.Clauses.clauses_of_le (ren_nes l) (ren_nes r)).
  Proof.
    move=> cl'. rewrite T2.Clauses.clauses_of_le_spec ren_clauses_spec.
    setoid_rewrite T1.Clauses.clauses_of_le_spec.
    split.
    - move=> [cl [[lk [hin ->]] ->]]. exists (ren_expr lk). split => //.
      apply ren_nes_spec. now exists lk.
    - move=> [lk' [/ren_nes_spec [lk [hin ->]] ->]].
      exists (r, lk). split => //. now exists lk.
  Qed.

  Lemma ren_clauses_of_eq l r :
    T2.Clauses.Clauses.Equal (ren_clauses (T1.Clauses.clauses_of_eq l r))
      (T2.Clauses.clauses_of_eq (ren_nes l) (ren_nes r)).
  Proof.
    move=> cl'. rewrite /T1.Clauses.clauses_of_eq /T2.Clauses.clauses_of_eq.
    rewrite (ren_clauses_union _ _ cl') !T2.Clauses.Clauses.union_spec.
    by rewrite (ren_clauses_of_le _ _ cl') (ren_clauses_of_le _ _ cl').
  Qed.
  End Ren.

  (** Renamings that agree on the levels of what they rename. *)

  Lemma ren_nes_ext f g u :
    (forall l, LS1.LevelSet.In l (LS1.NES.levels u) -> f l = g l) ->
    ren_nes f u = ren_nes g u.
  Proof.
    move=> h. apply LS2.NES.equal_exprsets => e'.
    rewrite !ren_nes_spec.
    split; move=> [[l k] [hin ->]]; exists (l, k); split => //;
      rewrite /ren_expr /= h //; apply LS1.NES.levels_spec; now exists k.
  Qed.

  Lemma ren_clause_ext f g cl :
    (forall l, LS1.LevelSet.In l (T1.Clauses.clause_levels cl) -> f l = g l) ->
    ren_clause f cl = ren_clause g cl.
  Proof.
    destruct cl as [prems [l k]] => h. rewrite /ren_clause /ren_expr /=.
    rewrite (ren_nes_ext f g).
    { move=> l' hl'. apply h, T1.Clauses.clause_levels_spec. now left. }
    rewrite h //. apply T1.Clauses.clause_levels_spec. now right.
  Qed.

  Lemma ren_clauses_ext f g cls :
    (forall l, LS1.LevelSet.In l (T1.Clauses.clauses_levels cls) ->
      f l = g l) ->
    T2.Clauses.Clauses.Equal (ren_clauses f cls) (ren_clauses g cls).
  Proof.
    move=> h cl'. rewrite !ren_clauses_spec.
    split; move=> [cl [hin ->]]; exists cl; split => //;
      [|symmetry]; apply ren_clause_ext => l hl; apply h;
      apply T1.Clauses.clauses_levels_spec; now exists cl.
  Qed.
End Rename.
