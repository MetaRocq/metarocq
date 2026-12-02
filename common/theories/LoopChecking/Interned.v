(* Distributed under the terms of the MIT license. *)
(* Loop checking on interned levels: universe levels are numbered when they
   are declared, and the loop checker runs on integer levels, which are
   compared in constant time. The specifications of [LoopCheckingSig] are
   transported along the numbering. *)
From Stdlib Require Import ssreflect ssrfun ssrbool ZArith.
From Stdlib Require Import Program RelationClasses Morphisms.
From Stdlib Require Import Orders OrderedTypeAlt OrderedTypeEx MSetList
  MSetInterface MSetAVL MSetFacts FMapInterface FMapAVL MSetProperties
  MSetDecide.
From MetaRocq.Utils Require Import utils NonEmptyLevelExprSet SemiLattice.
From MetaRocq.Common Require Import UnivConstraintType Universes.
From MetaRocq.Common.LoopChecking Require Import Common Interfaces
  HornClauses InitialSemilattice HornSemilatticeEquiv Deciders Rename
  UnivLevelSets IntLevels.
From Equations Require Import Equations.

Set Equations Transparent.

Module Interned <: LoopCheckingSig UnivLS.
  Module Th := HornSemilattice UnivLS.
  Module I := IntLoopCheck.
  (* From universe levels to integers, and back. *)
  Module RU := Rename UnivLS IntLS Th I.Th.
  Module RI := Rename IntLS UnivLS I.Th Th.
  Module UF := Th.Clauses.FLS.
  Module IF := I.Th.Clauses.FLS.

  (** The numbering of the declared levels, and the number of global
      levels and level variables numbered so far. *)
  Record itables := {
    to_int : UnivLS.LevelMap.t IntLevel.t;
    of_int : IntLevelMap.t UnivLS.Level.t;
    nglobals : N;
    nvars : N }.

  (** An id that is never allocated: [ren] maps the levels that are not
      numbered to it, so that they stay undeclared on integer levels. *)
  Definition undeclared : IntLevel.t := IntIds.unused.

  Definition ren (tb : itables) (l : UnivLS.Level.t) : IntLevel.t :=
    match UnivLS.LevelMap.find l tb.(to_int) with
    | Some i => i
    | None => undeclared
    end.

  Definition unren (tb : itables) (i : IntLevel.t) : UnivLS.Level.t :=
    match IntLevelMap.find i tb.(of_int) with
    | Some l => l
    | None => UnivLS.Level.zero
    end.

  Record tables_wf (tb : itables) (ls : UnivLS.LevelSet.t)
    (ils : IntLevelSet.t) : Prop := {
    wf_levels : forall l,
      UnivLS.LevelSet.In l ls <-> UnivLS.LevelMap.In l tb.(to_int);
    wf_ilevels : forall i,
      IntLevelSet.In i ils <-> IntLevelMap.In i tb.(of_int);
    wf_inverse : forall l i,
      UnivLS.LevelMap.MapsTo l i tb.(to_int) <->
      IntLevelMap.MapsTo i l tb.(of_int);
    wf_zero :
      UnivLS.LevelMap.MapsTo UnivLS.Level.zero IntLevel.zero tb.(to_int);
    wf_global : forall l i, UnivLS.LevelMap.MapsTo l i tb.(to_int) ->
      IntLevel.is_global i = UnivLS.Level.is_global l;
    wf_fresh : forall l i, UnivLS.LevelMap.MapsTo l i tb.(to_int) ->
      i = IntLevel.zero \/
      (exists k, (k < tb.(nglobals))%N /\ i = IntIds.global_id k) \/
      (exists k, (k < tb.(nvars))%N /\ i = IntIds.var_id k) }.
  Arguments wf_levels {tb ls ils}.
  Arguments wf_ilevels {tb ls ils}.
  Arguments wf_inverse {tb ls ils}.
  Arguments wf_zero {tb ls ils}.
  Arguments wf_global {tb ls ils}.
  Arguments wf_fresh {tb ls ils}.

  Lemma global_id_not_undeclared k : IntIds.global_id k <> undeclared.
  Proof. apply IntIds.global_id_not_unused. Qed.

  Lemma var_id_not_undeclared k : IntIds.var_id k <> undeclared.
  Proof. apply IntIds.var_id_not_unused. Qed.

  Lemma undeclared_not_in {tb ls ils} (w : tables_wf tb ls ils) :
    ~ IntLevelSet.In undeclared ils.
  Proof.
    move/(wf_ilevels w) => [l hm]. apply (wf_inverse w) in hm.
    move: (wf_fresh w _ _ hm) => [e|[[k [_ e]]|[k [_ e]]]].
    - discriminate e.
    - exact (global_id_not_undeclared k (eq_sym e)).
    - exact (var_id_not_undeclared k (eq_sym e)).
  Qed.

  Section Tables.
  Context {tb ls ils} (w : tables_wf tb ls ils).

  Lemma ren_spec l :
    UnivLS.LevelSet.In l ls -> UnivLS.LevelMap.MapsTo l (ren tb l) tb.(to_int).
  Proof.
    move/(wf_levels w) => [i hm]. by rewrite /ren (UnivLS.LevelMap.find_1 hm).
  Qed.

  Lemma unren_spec i :
    IntLevelSet.In i ils -> IntLevelMap.MapsTo i (unren tb i) tb.(of_int).
  Proof.
    move/(wf_ilevels w) => [l hm]. by rewrite /unren (IntLevelMap.find_1 hm).
  Qed.

  Lemma unren_ren l : UnivLS.LevelSet.In l ls -> unren tb (ren tb l) = l.
  Proof.
    move/ren_spec/(wf_inverse w) => hm.
    by rewrite /unren (IntLevelMap.find_1 hm).
  Qed.

  Lemma ren_unren i : IntLevelSet.In i ils -> ren tb (unren tb i) = i.
  Proof.
    move/unren_spec/(wf_inverse w) => hm.
    by rewrite /ren (UnivLS.LevelMap.find_1 hm).
  Qed.

  Lemma ren_in l : UnivLS.LevelSet.In l ls -> IntLevelSet.In (ren tb l) ils.
  Proof.
    move/ren_spec/(wf_inverse w) => hm. apply (wf_ilevels w). now exists l.
  Qed.

  Lemma unren_in i : IntLevelSet.In i ils -> UnivLS.LevelSet.In (unren tb i) ls.
  Proof.
    move/unren_spec/(wf_inverse w) => hm. apply (wf_levels w). now exists i.
  Qed.

  Lemma zero_in : UnivLS.LevelSet.In UnivLS.Level.zero ls.
  Proof. apply (wf_levels w). exists IntLevel.zero. exact (wf_zero w). Qed.

  Lemma ren_zero : ren tb UnivLS.Level.zero = IntLevel.zero.
  Proof. by rewrite /ren (UnivLS.LevelMap.find_1 (wf_zero w)). Qed.

  Lemma unren_zero : unren tb IntLevel.zero = UnivLS.Level.zero.
  Proof. rewrite -ren_zero. apply unren_ren, zero_in. Qed.

  Lemma ren_global l : UnivLS.LevelSet.In l ls ->
    IntLevel.is_global (ren tb l) = UnivLS.Level.is_global l.
  Proof. move/ren_spec. apply (wf_global w). Qed.

  Lemma unren_global i : IntLevelSet.In i ils ->
    UnivLS.Level.is_global (unren tb i) = IntLevel.is_global i.
  Proof.
    move=> hi. rewrite -(wf_global w (unren tb i) i) //.
    apply (wf_inverse w), unren_spec, hi.
  Qed.

  Lemma ren_undeclared l : ~ UnivLS.LevelSet.In l ls -> ren tb l = undeclared.
  Proof.
    move=> hl. rewrite /ren.
    case hf: (UnivLS.LevelMap.find _ _) => [i|] //.
    exfalso. apply hl, (wf_levels w). exists i.
    now apply UnivLS.LevelMap.find_2.
  Qed.

  Lemma ren_in_iff l :
    IntLevelSet.In (ren tb l) ils <-> UnivLS.LevelSet.In l ls.
  Proof.
    split; [|apply ren_in]. move=> h.
    destruct (UnivLS.LevelSet.mem l ls) eqn:hm.
    { by apply UnivLS.LevelSet.mem_spec. }
    exfalso. rewrite ren_undeclared in h.
    { move/UnivLS.LevelSet.mem_spec. by rewrite hm. }
    exact (undeclared_not_in w h).
  Qed.
  End Tables.

  (** The initial tables number the zero level. *)
  Definition init_tables : itables :=
    {| to_int := UnivLS.LevelMap.add UnivLS.Level.zero IntLevel.zero
         (UnivLS.LevelMap.empty _);
       of_int := IntLevelMap.add IntLevel.zero UnivLS.Level.zero
         (IntLevelMap.empty _);
       nglobals := 0;
       nvars := 0 |}.

  Lemma init_tables_wf :
    tables_wf init_tables (UnivLS.LevelSet.singleton UnivLS.Level.zero)
      (IntLevelSet.singleton IntLevel.zero).
  Proof.
    split; cbn.
    - move=> l. rewrite UnivLS.LevelSet.singleton_spec
        UF.LevelMapFact.F.add_in_iff UF.LevelMapFact.F.empty_in_iff.
      split => [e|[e|[]]]; [left|]; exact (eq_sym e).
    - move=> i. rewrite IntLevelSet.singleton_spec
        IF.LevelMapFact.F.add_in_iff IF.LevelMapFact.F.empty_in_iff.
      split => [e|[e|[]]]; [left|]; exact (eq_sym e).
    - move=> l i. rewrite UF.LevelMapFact.F.add_mapsto_iff
        IF.LevelMapFact.F.add_mapsto_iff UF.LevelMapFact.F.empty_mapsto_iff
        IF.LevelMapFact.F.empty_mapsto_iff.
      split => -[[e1 e2]|[_ []]]; left; split; first [exact e1|exact e2].
    - now apply UnivLS.LevelMap.add_1.
    - move=> l i. rewrite UF.LevelMapFact.F.add_mapsto_iff
        UF.LevelMapFact.F.empty_mapsto_iff => -[[<- <-]|[]] //.
    - move=> l i. rewrite UF.LevelMapFact.F.add_mapsto_iff
        UF.LevelMapFact.F.empty_mapsto_iff => -[[_ <-]|[]] //.
      now left.
  Qed.

  (** Renaming in and back out is the identity on the numbered levels. *)
  Section RoundTrip.
  Context {tb ls ils} (w : tables_wf tb ls ils).

  Lemma ren_nes_inv u :
    (forall l, UnivLS.LevelSet.In l (UnivLS.NES.levels u) ->
      UnivLS.LevelSet.In l ls) ->
    RI.ren_nes (unren tb) (RU.ren_nes (ren tb) u) = u.
  Proof.
    move=> h. apply UnivLS.NES.equal_exprsets => e.
    rewrite RI.ren_nes_spec. setoid_rewrite RU.ren_nes_spec.
    split.
    - move=> [e1 [[[l k] [hin ->]] ->]].
      rewrite /RI.ren_expr /RU.ren_expr /= (unren_ren w) //.
      apply h, UnivLS.NES.levels_spec. now exists k.
    - destruct e as [l k] => hin. exists (RU.ren_expr (ren tb) (l, k)).
      split; [now exists (l, k)|].
      rewrite /RI.ren_expr /RU.ren_expr /= (unren_ren w) //.
      apply h, UnivLS.NES.levels_spec. now exists k.
  Qed.

  Lemma ren_nes_inv' u :
    (forall i, IntLevelSet.In i (IntLS.NES.levels u) -> IntLevelSet.In i ils) ->
    RU.ren_nes (ren tb) (RI.ren_nes (unren tb) u) = u.
  Proof.
    move=> h. apply IntLS.NES.equal_exprsets => e.
    rewrite RU.ren_nes_spec. setoid_rewrite RI.ren_nes_spec.
    split.
    - move=> [e1 [[[i k] [hin ->]] ->]].
      rewrite /RI.ren_expr /RU.ren_expr /= (ren_unren w) //.
      apply h, IntLS.NES.levels_spec. now exists k.
    - destruct e as [i k] => hin. exists (RI.ren_expr (unren tb) (i, k)).
      split; [now exists (i, k)|].
      rewrite /RI.ren_expr /RU.ren_expr /= (ren_unren w) //.
      apply h, IntLS.NES.levels_spec. now exists k.
  Qed.

  Lemma ren_clause_inv cl :
    (forall l, UnivLS.LevelSet.In l (Th.Clauses.clause_levels cl) ->
      UnivLS.LevelSet.In l ls) ->
    RI.ren_clause (unren tb) (RU.ren_clause (ren tb) cl) = cl.
  Proof.
    destruct cl as [prems [l k]] => h.
    rewrite /RI.ren_clause /RU.ren_clause /RI.ren_expr /RU.ren_expr /=.
    rewrite ren_nes_inv.
    { move=> l' hl'. apply h, Th.Clauses.clause_levels_spec. now left. }
    rewrite (unren_ren w) //. apply h, Th.Clauses.clause_levels_spec.
    now right.
  Qed.

  Lemma ren_clause_inv' cl :
    (forall i, IntLevelSet.In i (I.Th.Clauses.clause_levels cl) ->
      IntLevelSet.In i ils) ->
    RU.ren_clause (ren tb) (RI.ren_clause (unren tb) cl) = cl.
  Proof.
    destruct cl as [prems [i k]] => h.
    rewrite /RI.ren_clause /RU.ren_clause /RI.ren_expr /RU.ren_expr /=.
    rewrite ren_nes_inv'.
    { move=> i' hi'. apply h, I.Th.Clauses.clause_levels_spec. now left. }
    rewrite (ren_unren w) //. apply h, I.Th.Clauses.clause_levels_spec.
    now right.
  Qed.

  Lemma ren_clauses_inv cls :
    (forall l, UnivLS.LevelSet.In l (Th.Clauses.clauses_levels cls) ->
      UnivLS.LevelSet.In l ls) ->
    Th.Clauses.Clauses.Equal
      (RI.ren_clauses (unren tb) (RU.ren_clauses (ren tb) cls)) cls.
  Proof.
    move=> h cl. rewrite RI.ren_clauses_spec.
    setoid_rewrite RU.ren_clauses_spec.
    have hcl : forall cl, Th.Clauses.Clauses.In cl cls ->
      RI.ren_clause (unren tb) (RU.ren_clause (ren tb) cl) = cl.
    { move=> cl0 hin. apply ren_clause_inv => l hl. apply h.
      apply Th.Clauses.clauses_levels_spec. now exists cl0. }
    split.
    - move=> [cl1 [[cl0 [hin ->]] ->]]. now rewrite hcl.
    - move=> hin. exists (RU.ren_clause (ren tb) cl).
      split; [now exists cl|]. now rewrite hcl.
  Qed.

  Lemma ren_clauses_inv' cls :
    (forall i, IntLevelSet.In i (I.Th.Clauses.clauses_levels cls) ->
      IntLevelSet.In i ils) ->
    I.Th.Clauses.Clauses.Equal
      (RU.ren_clauses (ren tb) (RI.ren_clauses (unren tb) cls)) cls.
  Proof.
    move=> h cl. rewrite RU.ren_clauses_spec.
    setoid_rewrite RI.ren_clauses_spec.
    have hcl : forall cl, I.Th.Clauses.Clauses.In cl cls ->
      RU.ren_clause (ren tb) (RI.ren_clause (unren tb) cl) = cl.
    { move=> cl0 hin. apply ren_clause_inv' => i hi. apply h.
      apply I.Th.Clauses.clauses_levels_spec. now exists cl0. }
    split.
    - move=> [cl1 [[cl0 [hin ->]] ->]]. now rewrite hcl.
    - move=> hin. exists (RI.ren_clause (unren tb) cl).
      split; [now exists cl|]. now rewrite hcl.
  Qed.
  End RoundTrip.

  (** Numbering a new level. *)
  Definition fresh_id (tb : itables) (l : UnivLS.Level.t) : IntLevel.t :=
    if UnivLS.Level.is_global l then IntIds.global_id tb.(nglobals)
    else IntIds.var_id tb.(nvars).

  Definition extend (tb : itables) (l : UnivLS.Level.t) : itables :=
    let i := fresh_id tb l in
    {| to_int := UnivLS.LevelMap.add l i tb.(to_int);
       of_int := IntLevelMap.add i l tb.(of_int);
       nglobals :=
         if UnivLS.Level.is_global l then N.succ tb.(nglobals)
         else tb.(nglobals);
       nvars :=
         if UnivLS.Level.is_global l then tb.(nvars) else N.succ tb.(nvars) |}.

  Lemma fresh_id_global tb l :
    IntLevel.is_global (fresh_id tb l) = UnivLS.Level.is_global l.
  Proof.
    rewrite /fresh_id. case: (UnivLS.Level.is_global l).
    - apply IntIds.is_global_global_id.
    - apply negbTE, IntIds.is_global_var_id.
  Qed.

  Lemma fresh_id_fresh {tb ls ils} (w : tables_wf tb ls ils) l :
    ~ IntLevelSet.In (fresh_id tb l) ils.
  Proof.
    move/(wf_ilevels w) => [l' hm]. apply (wf_inverse w) in hm.
    move: (wf_fresh w _ _ hm). rewrite /fresh_id.
    case: (UnivLS.Level.is_global l).
    - move=> [e|[[k [hk e]]|[k [hk e]]]].
      + exact (IntIds.global_id_not_zero _ e).
      + apply IntIds.global_id_inj in e. lia.
      + exact (IntIds.global_id_not_var _ _ e).
    - move=> [e|[[k [hk e]]|[k [hk e]]]].
      + exact (IntIds.var_id_not_zero _ e).
      + exact (IntIds.global_id_not_var _ _ (eq_sym e)).
      + apply IntIds.var_id_inj in e. lia.
  Qed.
  Lemma extend_wf {tb ls ils} (w : tables_wf tb ls ils) l ls' ils' :
    ~ UnivLS.LevelSet.In l ls ->
    (forall x, UnivLS.LevelSet.In x ls' <-> x = l \/ UnivLS.LevelSet.In x ls) ->
    (forall i, IntLevelSet.In i ils' <->
      i = fresh_id tb l \/ IntLevelSet.In i ils) ->
    tables_wf (extend tb l) ls' ils'.
  Proof.
    move=> hl hls hils.
    have hfr := fresh_id_fresh w l.
    have h1 : forall j x, IntLevelMap.MapsTo j x tb.(of_int) ->
      fresh_id tb l <> j.
    { move=> j x hm e. apply hfr. rewrite e. apply (wf_ilevels w).
      now exists x. }
    have h2 : forall j x, IntLevelMap.MapsTo j x tb.(of_int) -> l <> x.
    { move=> j x hm e. apply hl. rewrite e. apply (wf_levels w).
      exists j. now apply (wf_inverse w). }
    split; cbn.
    - move=> x. rewrite hls UF.LevelMapFact.F.add_in_iff (wf_levels w).
      split => -[e|h];
        [left; exact (eq_sym e)|now right|left; exact (eq_sym e)|now right].
    - move=> i. rewrite hils IF.LevelMapFact.F.add_in_iff (wf_ilevels w).
      split => -[e|h];
        [left; exact (eq_sym e)|now right|left; exact (eq_sym e)|now right].
    - move=> x j. rewrite UF.LevelMapFact.F.add_mapsto_iff
        IF.LevelMapFact.F.add_mapsto_iff (wf_inverse w).
      split => -[[e1 e2]|[ne hm]].
      + left. now split.
      + right. split => //. exact (h1 _ _ hm).
      + left. now split.
      + right. split => //. exact (h2 _ _ hm).
    - apply UnivLS.LevelMap.add_2; last exact (wf_zero w).
      move=> e. apply hl. rewrite e. exact (zero_in w).
    - move=> x j. rewrite UF.LevelMapFact.F.add_mapsto_iff.
      move=> -[[<- <-]|[_ hm]].
      + apply fresh_id_global.
      + exact (wf_global w _ _ hm).
    - move=> x j. rewrite UF.LevelMapFact.F.add_mapsto_iff.
      move=> -[[_ <-]|[_ hm]].
      + rewrite /fresh_id. case: (UnivLS.Level.is_global l).
        * right; left. exists tb.(nglobals). split => //. lia.
        * right; right. exists tb.(nvars). split => //. lia.
      + move: (wf_fresh w _ _ hm) => [e|[[k [hk e]]|[k [hk e]]]];
          [now left|right; left|right; right]; exists k; split => //;
          case: (UnivLS.Level.is_global l); lia.
  Qed.

  Lemma unren_extend tb l i :
    i <> fresh_id tb l -> unren (extend tb l) i = unren tb i.
  Proof.
    move=> ne. rewrite /unren /extend /=.
    rewrite IF.LevelMapFact.F.add_neq_o //. move=> e. now apply ne.
  Qed.

  Lemma unren_extend_fresh tb l : unren (extend tb l) (fresh_id tb l) = l.
  Proof.
    rewrite /unren /extend /=. now rewrite IF.LevelMapFact.F.add_eq_o.
  Qed.

  (** The levels of the clauses are mapped to the levels of the renamed
      clauses. *)
  Section Transport.
  Context {tb ls ils} (w : tables_wf tb ls ils).
  Import Semilattice.

  Lemma subset_ren cls :
    IntLevelSet.Subset
      (I.Th.Clauses.clauses_levels (RU.ren_clauses (ren tb) cls)) ils <->
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels cls) ls.
  Proof.
    split.
    - move=> h l hl. apply (ren_in_iff w), h, RU.clauses_levels_ren.
      apply RU.ren_levels_spec. now exists l.
    - move=> h i /RU.clauses_levels_ren /RU.ren_levels_spec [l [hl ->]].
      now apply (ren_in w), h.
  Qed.

  Lemma sem_in_back {S} {SL : Semilattice S Q.t} (V : UnivLS.Level.t -> S) cls :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels cls) ls ->
    I.Th.clauses_sem (fun i => V (unren tb i)) (RU.ren_clauses (ren tb) cls)
    <-> Th.clauses_sem V cls.
  Proof.
    move=> h. rewrite RU.clauses_sem_ren. apply RU.clauses_sem_ext.
    move=> l hl. cbv beta. rewrite (unren_ren w) //. now apply h.
  Qed.

  Lemma sem_out_back {S} {SL : Semilattice S Q.t} (W : IntLevel.t -> S) cls :
    IntLevelSet.Subset (I.Th.Clauses.clauses_levels cls) ils ->
    Th.clauses_sem (fun l => W (ren tb l)) (RI.ren_clauses (unren tb) cls)
    <-> I.Th.clauses_sem W cls.
  Proof.
    move=> h. rewrite RI.clauses_sem_ren. apply RI.clauses_sem_ext.
    move=> i hi. cbv beta. rewrite (ren_unren w) //. now apply h.
  Qed.

  (** Validity in a class of valuations, closed under renaming. *)
  Lemma valid_transport {S} {SL : Semilattice S Q.t}
    (P : (UnivLS.Level.t -> S) -> Prop) (Pi : (IntLevel.t -> S) -> Prop) :
    (forall W, Pi W -> P (fun l => W (ren tb l))) ->
    (forall V, P V -> Pi (fun i => V (unren tb i))) ->
    forall clsi cls,
    IntLevelSet.Subset (I.Th.Clauses.clauses_levels clsi) ils ->
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels cls) ls ->
    (forall V, P V -> Th.clauses_sem V (RI.ren_clauses (unren tb) clsi) ->
      Th.clauses_sem V cls) <->
    (forall W, Pi W -> I.Th.clauses_sem W clsi ->
      I.Th.clauses_sem W (RU.ren_clauses (ren tb) cls)).
  Proof.
    move=> hP hPi clsi cls hi hl. split.
    - move=> h W hW hsem. rewrite RU.clauses_sem_ren. apply h.
      + now apply hP.
      + now apply (sem_out_back W clsi hi).
    - move=> h V hV hsem. apply (sem_in_back V cls hl). apply h.
      + now apply hPi.
      + now apply (RI.clauses_sem_ren (unren tb) V clsi).
  Qed.

  Lemma valid_transport_all {S} {SL : Semilattice S Q.t} clsi cls :
    IntLevelSet.Subset (I.Th.Clauses.clauses_levels clsi) ils ->
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels cls) ls ->
    (forall V : UnivLS.Level.t -> S,
      Th.clauses_sem V (RI.ren_clauses (unren tb) clsi) ->
      Th.clauses_sem V cls) <->
    (forall W : IntLevel.t -> S, I.Th.clauses_sem W clsi ->
      I.Th.clauses_sem W (RU.ren_clauses (ren tb) cls)).
  Proof.
    move=> hi hl.
    have [h1 h2] := @valid_transport S SL (fun _ => True) (fun _ => True)
      (fun _ _ => I) (fun _ _ => I) clsi cls hi hl.
    split => h.
    - move=> W. apply (h1 (fun V _ => h V) W I).
    - move=> V. apply (h2 (fun W _ => h W) V I).
  Qed.

  Lemma entails_transport clsi cls :
    IntLevelSet.Subset (I.Th.Clauses.clauses_levels clsi) ils ->
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels cls) ls ->
    Th.Clauses.entails_clauses (RI.ren_clauses (unren tb) clsi) cls <->
    I.Th.Clauses.entails_clauses clsi (RU.ren_clauses (ren tb) cls).
  Proof.
    move=> hi hl. split.
    - move/(RU.entails_clauses_ren (ren tb)) => h.
      exact (proj1 (I.Th.Clauses.entails_clauses_proper _ _
        (ren_clauses_inv' w clsi hi) _ _ (fun _ => iff_refl _)) h).
    - move/(RI.entails_clauses_ren (unren tb)) => h.
      exact (proj1 (Th.Clauses.entails_clauses_proper _ _
        (fun _ => iff_refl _) _ _ (ren_clauses_inv w cls hl)) h).
  Qed.
  End Transport.

  Lemma ren_init_clause f i :
    f IntLevel.zero = UnivLS.Level.zero ->
    UnivLS.Level.is_global (f i) = IntLevel.is_global i ->
    RI.ren_clause f (I.Th.init_clause_of_level i) =
    Th.init_clause_of_level (f i).
  Proof.
    move=> hz hg.
    rewrite /I.Th.init_clause_of_level /Th.init_clause_of_level
      /RI.ren_clause /=.
    rewrite RI.ren_nes_singleton /RI.ren_expr /= hz hg. reflexivity.
  Qed.

  (** Models: a model on integer levels, the numbering of its levels and
      the declared universe levels. *)
  Record imodel := {
    model : I.t;
    tables : itables;
    levels : UnivLS.LevelSet.t;
    tables_ok : tables_wf tables levels (I.levels model) }.
  Definition t := imodel.

  Definition clauses (m : t) : Th.Clauses.Clauses.t :=
    RI.ren_clauses (unren m.(tables)) (I.clauses m.(model)).

  Lemma clauses_levels_declared m :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (clauses m)) (levels m).
  Proof.
    have w := tables_ok m.
    move=> l /RI.clauses_levels_ren /RI.ren_levels_spec [i [hi ->]].
    apply (unren_in w). now apply I.clauses_levels_declared.
  Qed.

  Lemma zero_declared_in_levels m :
    UnivLS.LevelSet.In UnivLS.Level.zero (levels m).
  Proof. exact (zero_in (tables_ok m)). Qed.

  Lemma declared_init_clauses {m} l :
    UnivLS.LevelSet.In l (levels m) <->
    l = UnivLS.Level.zero \/
    Th.Clauses.Clauses.In (Th.init_clause_of_level l) (clauses m).
  Proof.
    have w := tables_ok m.
    split.
    - move=> hl.
      move: (proj1 (I.declared_init_clauses (ren (tables m) l))
        (ren_in w _ hl)) => [e|hin].
      + left. by rewrite -(unren_ren w _ hl) e (unren_zero w).
      + right. apply RI.ren_clauses_spec.
        exists (I.Th.init_clause_of_level (ren (tables m) l)).
        split => //.
        rewrite ren_init_clause; try exact (unren_zero w).
        all: rewrite (unren_ren w _ hl) //; by rewrite (ren_global w _ hl).
    - move=> [->|hin]; first exact (zero_in w).
      apply (clauses_levels_declared m).
      apply Th.Clauses.clauses_levels_spec. eexists; split; tea.
      apply Th.Clauses.clause_levels_spec. left.
      apply UnivLS.NES.levels_spec. exists 0%Z.
      now apply UnivLS.LevelExprSet.singleton_spec.
  Qed.

  (** Constraints *)
  Import UnivConstraintType.ConstraintType (Le, Eq).

  Definition constraint :=
    (UnivLS.NES.t * UnivConstraintType.ConstraintType.t * UnivLS.NES.t).

  Definition to_clauses (cstr : constraint) : Th.Clauses.Clauses.t :=
    let '(l, d, r) := cstr in
    match d with
    | Le => Th.Clauses.clauses_of_le l r
    | Eq => Th.Clauses.clauses_of_eq l r
    end.

  Lemma to_clauses_spec l d r :
    forall cl, Th.Clauses.Clauses.In cl (to_clauses (l, d, r)) <->
    match d with
    | Le =>
      UnivLS.LevelExprSet.Exists (fun lk => cl = (r, lk)) (UnivLS.NES.t_set l)
    | Eq =>
      UnivLS.LevelExprSet.Exists (fun lk => cl = (r, lk))
        (UnivLS.NES.t_set l) \/
      UnivLS.LevelExprSet.Exists (fun rk => cl = (l, rk)) (UnivLS.NES.t_set r)
    end.
  Proof.
    intros cl. destruct d => //=.
    - apply Th.Clauses.clauses_of_le_spec.
    - rewrite /Th.Clauses.clauses_of_eq Th.Clauses.Clauses.union_spec.
      have := Th.Clauses.clauses_of_le_spec l r cl.
      have := Th.Clauses.clauses_of_le_spec r l cl.
      firstorder.
  Qed.

  Definition ren_constraint (tb : itables) (c : constraint) : I.constraint :=
    let '(l, d, r) := c in
    (RU.ren_nes (ren tb) l, d, RU.ren_nes (ren tb) r).

  Lemma to_clauses_ren tb c :
    I.Th.Clauses.Clauses.Equal (I.to_clauses (ren_constraint tb c))
      (RU.ren_clauses (ren tb) (to_clauses c)).
  Proof.
    destruct c as [[l d] r].
    cbv beta iota delta [I.to_clauses to_clauses ren_constraint].
    move=> cl. destruct d; symmetry.
    - apply RU.ren_clauses_of_le.
    - apply RU.ren_clauses_of_eq.
  Qed.

  Lemma sem_to_clauses_ren {S} {SL : Semilattice.Semilattice S Q.t} tb c
    (W : IntLevel.t -> S) :
    I.Th.clauses_sem W (I.to_clauses (ren_constraint tb c)) <->
    I.Th.clauses_sem W (RU.ren_clauses (ren tb) (to_clauses c)).
  Proof.
    exact (I.Th.clauses_sem_proper W W eq_refl _ _ (to_clauses_ren tb c)).
  Qed.

  Lemma to_clauses_ren_declared m c :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (to_clauses c))
      (levels m) ->
    IntLevelSet.Subset
      (I.Th.Clauses.clauses_levels
        (I.to_clauses (ren_constraint (tables m) c)))
      (I.levels (model m)).
  Proof.
    move=> hsub i.
    move/(I.Th.Clauses.clauses_levels_proper _ _
      (to_clauses_ren (tables m) c) i) => hi.
    exact (proj2 (subset_ren (tables_ok m) _) hsub i hi).
  Qed.

  (** The initial model *)
  Lemma init_wf :
    tables_wf init_tables (UnivLS.LevelSet.singleton UnivLS.Level.zero)
    (I.levels I.init_model).
  Proof. rewrite I.init_model_levels. exact init_tables_wf. Qed.

  Definition init_model : t :=
    {| model := I.init_model;
       tables := init_tables;
       levels := UnivLS.LevelSet.singleton UnivLS.Level.zero;
       tables_ok := init_wf |}.

  Lemma init_model_levels :
    levels init_model = UnivLS.LevelSet.singleton UnivLS.Level.zero.
  Proof. reflexivity. Qed.

  Lemma init_model_clauses :
    Th.Clauses.Clauses.Equal (clauses init_model) Th.Clauses.Clauses.empty.
  Proof.
    move=> cl. rewrite /clauses
      (RI.ren_clauses_proper _ _ _ I.init_model_clauses cl)
      RI.ren_clauses_spec.
    split => h; exfalso.
    all: first [by apply (Th.Clauses.Clauses.empty_spec h)|
      by case: h => [cl' [hin _]]; apply (I.Th.Clauses.Clauses.empty_spec hin)].
  Qed.

  (** Declaring a level *)
  Lemma declare_wf {m l m'}
    (hf : UnivLS.LevelMap.find l m.(tables).(to_int) = None)
    (hd : I.declare_level m.(model) (fresh_id m.(tables) l) = Some m') :
    tables_wf (extend m.(tables) l) (UnivLS.LevelSet.add l m.(levels))
      (I.levels m').
  Proof.
    have w := tables_ok m.
    have hl : ~ UnivLS.LevelSet.In l m.(levels).
    { move/(wf_levels w) => [i hm].
      by rewrite (UnivLS.LevelMap.find_1 hm) in hf. }
    apply (extend_wf w) => //.
    - move=> x. apply UnivLS.LevelSet.add_spec.
    - move=> i. move/I.declare_level_levels: hd => [_ e].
      rewrite (e i). apply IntLevelSet.add_spec.
  Qed.

  Equations declare_level (m : t) (l : UnivLS.Level.t) : option t :=
  declare_level m l
    with inspect (UnivLS.LevelMap.find l m.(tables).(to_int)) := {
    | exist (Some i) hs => None
    | exist None hf
      with inspect (I.declare_level m.(model) (fresh_id m.(tables) l)) := {
      | exist (Some m') hd =>
        Some {| model := m';
                tables := extend m.(tables) l;
                levels := UnivLS.LevelSet.add l m.(levels);
                tables_ok := declare_wf hf hd |}
      | exist None hn => None } }.

  Lemma declare_level_spec m l :
    match declare_level m l with
    | None => UnivLS.LevelSet.In l m.(levels)
    | Some m' =>
      ~ UnivLS.LevelSet.In l m.(levels) /\
      m'.(levels) = UnivLS.LevelSet.add l m.(levels) /\
      m'.(tables) = extend m.(tables) l /\
      I.declare_level m.(model) (fresh_id m.(tables) l) = Some m'.(model)
    end.
  Proof.
    funelim (declare_level m l); have w := tables_ok m.
    - apply (wf_levels w). exists i. now apply UnivLS.LevelMap.find_2.
    - cbn [model tables levels]. split; last by [].
      move/(wf_levels w) => [i hm].
      have := UnivLS.LevelMap.find_1 hm. congruence.
    - exfalso. apply (fresh_id_fresh w l).
      exact (proj1 I.declare_level_None hn).
  Qed.

  Lemma declare_level_levels {m l m'} :
    declare_level m l = Some m' ->
    ~ UnivLS.LevelSet.In l (levels m) /\
    UnivLS.LevelSet.Equal (levels m') (UnivLS.LevelSet.add l (levels m)).
  Proof.
    move=> h. have := declare_level_spec m l. rewrite h => -[hl [-> _]].
    by split.
  Qed.

  Lemma declare_level_None {m l} :
    declare_level m l = None <-> UnivLS.LevelSet.In l (levels m).
  Proof.
    have := declare_level_spec m l.
    case: (declare_level m l) => [m'|] //.
    move=> [hl _]. split => //.
  Qed.

  Lemma declare_level_clauses l m m' :
    declare_level m l = Some m' ->
    Th.Clauses.Clauses.Equal (clauses m')
      (Th.Clauses.Clauses.add (Th.init_clause_of_level l) (clauses m)).
  Proof.
    move=> h. have := declare_level_spec m l.
    rewrite h => -[hl [_ [etb hd]]].
    have w := tables_ok m.
    move: (I.declare_level_clauses _ _ _ hd) => hcl.
    have hzin : IntLevelSet.In IntLevel.zero (I.levels (model m)).
    { rewrite -(ren_zero w). apply (ren_in w), (zero_in w). }
    have hne : forall i, IntLevelSet.In i (I.levels (model m)) ->
      i <> fresh_id (tables m) l.
    { move=> i hi e. apply (fresh_id_fresh w l). by rewrite -e. }
    move=> cl. rewrite /clauses etb.
    rewrite (RI.ren_clauses_proper _ _ _ hcl cl).
    rewrite (RI.ren_clauses_add _ _ _ cl) !Th.Clauses.Clauses.add_spec.
    rewrite (RI.ren_clauses_ext (unren (extend (tables m) l))
      (unren (tables m)) (I.clauses (model m)) _ cl).
    { move=> i hi. apply unren_extend, hne.
      now apply I.clauses_levels_declared. }
    rewrite ren_init_clause;
      try (rewrite unren_extend;
        first [exact (unren_zero w)|exact (hne _ hzin)]);
      try (by rewrite unren_extend_fresh fresh_id_global).
    rewrite unren_extend_fresh. reflexivity.
  Qed.

  (** Enforcing constraints *)
  Definition cstrs_clauses (cs : list constraint) : Th.Clauses.Clauses.t :=
    List.fold_right (fun c cls => Th.Clauses.Clauses.union (to_clauses c) cls)
      Th.Clauses.Clauses.empty cs.

  Lemma cstrs_clauses_spec cs cl :
    Th.Clauses.Clauses.In cl (cstrs_clauses cs) <->
    exists c, List.In c cs /\ Th.Clauses.Clauses.In cl (to_clauses c).
  Proof.
    elim: cs => [|c cs ih] /=.
    - split; [by move/Th.Clauses.Clauses.empty_spec|by move=> [? []]].
    - rewrite Th.Clauses.Clauses.union_spec ih. split.
      + move=> [h|[c' [hin h]]]; [exists c|exists c']; by intuition auto.
      + move=> [c' [[<-|hin] h]]; [left|right; exists c'] => //.
  Qed.

  (** The constraints are renamed one by one, and their clauses added to a
      single set of clauses on integer levels. *)
  Definition add_cstr_clauses (tb : itables) (acc : I.Th.Clauses.Clauses.t)
    (c : constraint) : I.Th.Clauses.Clauses.t :=
    let '(l, d, r) := c in
    let l' := RU.ren_nes (ren tb) l in
    let r' := RU.ren_nes (ren tb) r in
    match d with
    | Le => I.Th.Clauses.add_clauses_of_le l' r' acc
    | Eq => I.Th.Clauses.add_clauses_of_le r' l'
      (I.Th.Clauses.add_clauses_of_le l' r' acc)
    end.

  Definition ren_cstrs (tb : itables) (cs : list constraint) :
    I.Th.Clauses.Clauses.t :=
    List.fold_left (add_cstr_clauses tb) cs I.Th.Clauses.Clauses.empty.

  Lemma add_cstr_clauses_spec tb acc c cl :
    I.Th.Clauses.Clauses.In cl (add_cstr_clauses tb acc c) <->
    I.Th.Clauses.Clauses.In cl (I.to_clauses (ren_constraint tb c)) \/
    I.Th.Clauses.Clauses.In cl acc.
  Proof.
    destruct c as [[l d] r].
    have := I.to_clauses_spec (RU.ren_nes (ren tb) l) d
      (RU.ren_nes (ren tb) r) cl.
    rewrite /add_cstr_clauses /ren_constraint.
    case: d => ->; rewrite !I.Th.Clauses.add_clauses_of_le_spec; tauto.
  Qed.

  Lemma ren_cstrs_acc tb cs acc cl :
    I.Th.Clauses.Clauses.In cl
      (List.fold_left (add_cstr_clauses tb) cs acc) <->
    I.Th.Clauses.Clauses.In cl acc \/
    exists c, List.In c cs /\
      I.Th.Clauses.Clauses.In cl (I.to_clauses (ren_constraint tb c)).
  Proof.
    elim: cs acc => [|c cs ih] acc /=.
    - split; [by left|by move=> [|[? [[]]]]].
    - rewrite ih add_cstr_clauses_spec. split.
      + move=> [[h|h]|[c' [hin h]]].
        * right. exists c. split => //. now left.
        * now left.
        * right. exists c'. split => //. now right.
      + move=> [h|[c' [[<-|hin] h]]].
        * left. now right.
        * left. now left.
        * right. now exists c'.
  Qed.

  Lemma ren_cstrs_equal tb cs :
    I.Th.Clauses.Clauses.Equal (ren_cstrs tb cs)
      (RU.ren_clauses (ren tb) (cstrs_clauses cs)).
  Proof.
    move=> cl. rewrite /ren_cstrs ren_cstrs_acc RU.ren_clauses_spec.
    setoid_rewrite cstrs_clauses_spec.
    setoid_rewrite (to_clauses_ren tb _ cl).
    setoid_rewrite RU.ren_clauses_spec.
    split.
    - move=> [/I.Th.Clauses.Clauses.empty_spec []|[c [hc [cl' [h ->]]]]].
      exists cl'. split => //. now exists c.
    - move=> [cl' [[c [hc h]] ->]]. right. exists c.
      split => //. now exists cl'.
  Qed.

  Lemma ren_cstrs_declared m cs :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (cstrs_clauses cs))
      (levels m) <->
    IntLevelSet.Subset
      (I.Th.Clauses.clauses_levels (ren_cstrs (tables m) cs))
      (I.levels (model m)).
  Proof.
    rewrite -(subset_ren (tables_ok m)).
    have e := I.Th.Clauses.clauses_levels_proper _ _
      (ren_cstrs_equal (tables m) cs).
    split => h i hi; apply h; [exact (proj1 (e i) hi)|exact (proj2 (e i) hi)].
  Qed.

  (** A loop is reported by its universe on integer levels. *)
  Definition loop (m : t) (cls : Th.Clauses.Clauses.t) : Type := IntLS.NES.t.

  Definition loop_univ {m cls} (u : loop m cls) : UnivLS.NES.t :=
    RI.ren_nes (unren m.(tables)) u.

  Lemma enforce_wf {m cls m'}
    (he : I.enforce_clauses m.(model) cls = Some (inl m')) :
    tables_wf m.(tables) m.(levels) (I.levels m').
  Proof.
    rewrite (I.enforce_clauses_levels _ _ _ he). exact (tables_ok m).
  Qed.

  Equations enforce_list (m : t) (cs : list constraint) :
    option (t + loop m (cstrs_clauses cs)) :=
  enforce_list m cs
    with inspect (I.enforce_clauses m.(model) (ren_cstrs m.(tables) cs)) := {
    | exist None _ => None
    | exist (Some (inl m')) he =>
      Some (inl {| model := m'; tables := m.(tables); levels := m.(levels);
                   tables_ok := enforce_wf he |})
    | exist (Some (inr u)) _ => Some (inr (I.loop_univ u)) }.

  Lemma enforce_list_spec m cs :
    match enforce_list m cs with
    | None => I.enforce_clauses m.(model) (ren_cstrs m.(tables) cs) = None
    | Some (inl m') =>
      I.enforce_clauses m.(model) (ren_cstrs m.(tables) cs) =
        Some (inl m'.(model)) /\
      m'.(tables) = m.(tables) /\ m'.(levels) = m.(levels)
    | Some (inr u) =>
      exists u', I.enforce_clauses m.(model) (ren_cstrs m.(tables) cs) =
        Some (inr u') /\ u = I.loop_univ u'
    end.
  Proof. funelim (enforce_list m cs) => //. by exists u. Qed.

  Lemma enforce_list_None_I m cs :
    enforce_list m cs = None <->
    I.enforce_clauses m.(model) (ren_cstrs m.(tables) cs) = None.
  Proof.
    have := enforce_list_spec m cs.
    case: (enforce_list m cs) => [[m'|u]|] h; last by [].
    - rewrite h.1. by split.
    - move: h => [u' [-> _]]. by split.
  Qed.

  Lemma enforce_list_None m cs :
    enforce_list m cs = None <->
    ~ UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (cstrs_clauses cs))
      (levels m).
  Proof.
    by rewrite enforce_list_None_I I.enforce_clauses_None ren_cstrs_declared.
  Qed.

  Lemma enforce_list_not_None m cs :
    enforce_list m cs <> None <->
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (cstrs_clauses cs))
      (levels m).
  Proof.
    rewrite ren_cstrs_declared -I.enforce_clauses_not_None.
    split => h e; apply h; by apply (enforce_list_None_I m cs).
  Qed.

  Lemma enforce_list_levels m cs m' :
    enforce_list m cs = Some (inl m') -> levels m' = levels m.
  Proof.
    move=> h. have := enforce_list_spec m cs.
    by rewrite h => -[_ [_ ->]].
  Qed.

  Lemma enforce_list_declared {m cs x} :
    enforce_list m cs = Some x ->
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (cstrs_clauses cs))
      (levels m).
  Proof.
    move=> h. apply enforce_list_not_None. by rewrite h.
  Qed.

  Lemma enforce_list_clauses m cs m' :
    enforce_list m cs = Some (inl m') ->
    Th.Clauses.Clauses.Equal (clauses m')
      (Th.Clauses.Clauses.union (clauses m) (cstrs_clauses cs)).
  Proof.
    move=> h. have hsub := enforce_list_declared h.
    have := enforce_list_spec m cs.
    rewrite h => -[he [etb _]].
    have w := tables_ok m.
    move: (I.enforce_clauses_clauses _ _ _ he) => hcl cl.
    rewrite /clauses etb.
    rewrite (RI.ren_clauses_proper (unren (tables m)) _ _ hcl cl).
    rewrite (RI.ren_clauses_union _ _ _ cl) !Th.Clauses.Clauses.union_spec.
    rewrite (RI.ren_clauses_proper _ _ _ (ren_cstrs_equal (tables m) cs) cl).
    by rewrite (ren_clauses_inv w _ hsub cl).
  Qed.

  Lemma sem_union_back {S} {SL : Semilattice.Semilattice S Q.t} m cs
    (V : UnivLS.Level.t -> S) :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (cstrs_clauses cs))
      (levels m) ->
    Th.clauses_sem V
      (Th.Clauses.Clauses.union (clauses m) (cstrs_clauses cs)) ->
    I.Th.clauses_sem (fun i => V (unren m.(tables) i))
      (I.Th.Clauses.Clauses.union (I.clauses m.(model))
        (ren_cstrs m.(tables) cs)).
  Proof.
    move=> hsub /Th.clauses_sem_union [hm hc].
    apply I.Th.clauses_sem_union. split.
    - by apply (RI.clauses_sem_ren (unren (tables m)) V).
    - apply (I.Th.clauses_sem_proper _ _ eq_refl _ _
        (ren_cstrs_equal (tables m) cs)).
      by apply (sem_in_back (tables_ok m) V _ hsub).
  Qed.

  Lemma enforce_list_inconsistent_semilattice {m cs u} :
    enforce_list m cs = Some (inr u) ->
    forall S (SL : Semilattice.Semilattice S Q.t) (V : UnivLS.Level.t -> S),
    Th.clauses_sem V
      (Th.Clauses.Clauses.union (clauses m) (cstrs_clauses cs)) ->
    Th.clauses_sem V (Th.Clauses.clauses_of_eq (loop_univ u)
      (UnivLS.NES.add_prems 1%Z (loop_univ u))).
  Proof.
    move=> h S SL V hsem. have hsub := enforce_list_declared h.
    have := enforce_list_spec m cs. rewrite h => -[u' [he ->]].
    move: (I.enforce_clauses_inconsistent_semilattice he S SL _
      (sem_union_back m cs V hsub hsem)) => hl.
    rewrite /loop_univ -RI.ren_nes_add_prems.
    apply (proj1 (Th.clauses_sem_proper V V eq_refl _ _
      (RI.ren_clauses_of_eq (unren (tables m)) _ _))).
    by apply (RI.clauses_sem_ren (unren (tables m)) V).
  Qed.

  Lemma enforce_list_inconsistent {m cs u} :
    enforce_list m cs = Some (inr u) ->
    Th.inconsistent
      (Th.Clauses.Clauses.union (clauses m) (cstrs_clauses cs)).
  Proof.
    move=> h [v [vpos hsem]]. have hsub := enforce_list_declared h.
    have := enforce_list_spec m cs. rewrite h => -[u' [he _]].
    apply (I.enforce_clauses_inconsistent he).
    exists (fun i => v (unren (tables m) i)). split.
    - move=> i. apply vpos.
    - exact (sem_union_back m cs v hsub hsem).
  Qed.

  (** Checking *)
  Definition check (m : t) cls : bool :=
    I.check m.(model) (RU.ren_clauses (ren m.(tables)) cls).

  Lemma check_spec m cls :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels cls) (levels m) ->
    check m cls <-> Th.valid_clauses_Z (clauses m) cls.
  Proof.
    move=> hsub. have w := tables_ok m.
    rewrite /check I.check_spec; first by apply (subset_ren w).
    symmetry.
    apply (valid_transport w Th.positive_valuation
      I.Th.positive_valuation).
    - move=> W hW l. apply hW.
    - move=> V hV i. apply hV.
    - apply I.clauses_levels_declared.
    - exact hsub.
  Qed.

  Definition check_entails (m : t) (c : constraint) : bool :=
    I.check_entails m.(model) (ren_constraint m.(tables) c).

  Lemma check_entails_spec {m c} :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (to_clauses c))
      (levels m) ->
    check_entails m c <->
    Th.Clauses.entails_clauses (clauses m) (to_clauses c).
  Proof.
    move=> hsub. have w := tables_ok m.
    rewrite /check_entails (I.check_entails_spec
      (to_clauses_ren_declared m c hsub)).
    rewrite (I.Th.Clauses.entails_clauses_proper _ _ (fun _ => iff_refl _)
      _ _ (to_clauses_ren (tables m) c)).
    symmetry. apply (entails_transport w) => //.
    apply I.clauses_levels_declared.
  Qed.

  Lemma check_entails_complete m c :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (to_clauses c))
      (levels m) ->
    check_entails m c <->
    Th.valid_entailments (clauses m) (to_clauses c).
  Proof.
    move=> hsub. have w := tables_ok m.
    have hcl := I.clauses_levels_declared (model m).
    rewrite /check_entails (I.check_entails_complete _ _
      (to_clauses_ren_declared m c hsub)).
    split => h S SL.
    - apply (proj2 (valid_transport_all w _ _ hcl hsub)) => W hW.
      apply (proj1 (sem_to_clauses_ren _ c W)), h, hW.
    - move=> W hW. apply (proj2 (sem_to_clauses_ren _ c W)).
      by apply (proj1 (valid_transport_all w _ _ hcl hsub)) => // V; apply h.
  Qed.

  Lemma check_entails_Z_complete m c :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (to_clauses c))
      (levels m) ->
    check_entails m c <->
    Th.valid_semilattice_entailments Th.Zopt_semi (clauses m) (to_clauses c).
  Proof.
    move=> hsub. have w := tables_ok m.
    have hcl := I.clauses_levels_declared (model m).
    rewrite /check_entails (I.check_entails_Z_complete _ _
      (to_clauses_ren_declared m c hsub)).
    split => h.
    - red. apply (proj2 (valid_transport_all w _ _ hcl hsub)) => W hW.
      apply (proj1 (sem_to_clauses_ren _ c W)), h, hW.
    - move=> W hW. apply (proj2 (sem_to_clauses_ren _ c W)).
      by apply (proj1 (valid_transport_all w _ _ hcl hsub)).
  Qed.

  Lemma check_Z_complete_positive m c :
    UnivLS.LevelSet.Subset (Th.Clauses.clauses_levels (to_clauses c))
      (levels m) ->
    check_entails m c <->
    Th.valid_clauses_inf (clauses m) (to_clauses c).
  Proof.
    move=> hsub. have w := tables_ok m.
    have hcl := I.clauses_levels_declared (model m).
    have ht := valid_transport w (SL := Th.Zopt_semi)
      Th.positive_opt_valuation
      I.Th.positive_opt_valuation
      (fun W hW l => hW _) (fun V hV i => hV _) _ _ hcl hsub.
    rewrite /check_entails (I.check_Z_complete_positive _ _
      (to_clauses_ren_declared m c hsub)).
    split => h.
    - red. apply (proj2 ht) => W hW hs.
      apply (proj1 (sem_to_clauses_ren _ c W)), h, hs; exact hW.
    - move=> W hW hs. apply (proj2 (sem_to_clauses_ren _ c W)).
      by apply (proj1 ht).
  Qed.

  (** Valuations *)
  (** The valuation of the integer model is computed once, then looked up for
      each level. *)
  Definition valuation (m : t) : UnivLS.Level.t -> nat :=
    let v := I.valuation m.(model) in
    fun l => v (ren m.(tables) l).

  Lemma model_valuation m :
    Th.clauses_sem (Th.to_Z_val (valuation m)) (clauses m).
  Proof.
    have w := tables_ok m.
    have he : forall i,
      IntLevelSet.In i (I.Th.Clauses.clauses_levels (I.clauses (model m))) ->
      Th.to_Z_val (valuation m) (unren (tables m) i) =
      I.Th.to_Z_val (I.valuation (model m)) i.
    { move=> i hi.
      change (Z.of_nat (I.valuation (model m)
        (ren (tables m) (unren (tables m) i))) =
        Z.of_nat (I.valuation (model m) i)).
      rewrite (ren_unren w) //. now apply I.clauses_levels_declared. }
    apply (RI.clauses_sem_ren (unren (tables m))).
    apply (proj2 (RI.clauses_sem_ext _ _ _ he)).
    apply I.model_valuation.
  Qed.

  Lemma model_valuation_zero m : valuation m UnivLS.Level.zero = 0%nat.
  Proof.
    change (I.valuation (model m) (ren (tables m) UnivLS.Level.zero) = 0%nat).
    rewrite (ren_zero (tables_ok m)).
    apply I.model_valuation_zero.
  Qed.

  Lemma model_valuation_global {m l} :
    UnivLS.LevelSet.In l (levels m) -> UnivLS.Level.is_global l ->
    (valuation m l > 0)%nat.
  Proof.
    move=> hl hg. have w := tables_ok m.
    change (I.valuation (model m) (ren (tables m) l) > 0)%nat.
    apply I.model_valuation_global.
    - exact (ren_in w _ hl).
    - by rewrite (ren_global w _ hl).
  Qed.

  Lemma model_valuation_not_global {m l} :
    UnivLS.LevelSet.In l (levels m) -> ~~ UnivLS.Level.is_global l ->
    (valuation m l >= 0)%nat.
  Proof. move=> _ _. lia. Qed.

  Definition opt_valuation (m : t) (l : UnivLS.Level.t) : option Z :=
    I.opt_valuation m.(model) (ren m.(tables) l).

  Lemma opt_valuation_pos m : Th.positive_opt_valuation (opt_valuation m).
  Proof. move=> l k. apply (I.opt_valuation_pos (model m)). Qed.

  Lemma model_opt_Z_valuation m :
    Th.clauses_sem (SL := Th.Zopt_semi) (opt_valuation m) (clauses m).
  Proof.
    have w := tables_ok m.
    have he : forall i,
      IntLevelSet.In i (I.Th.Clauses.clauses_levels (I.clauses (model m))) ->
      opt_valuation m (unren (tables m) i) = I.opt_valuation (model m) i.
    { move=> i hi. rewrite /opt_valuation (ren_unren w) //.
      now apply I.clauses_levels_declared. }
    apply (RI.clauses_sem_ren (unren (tables m))).
    apply (proj2 (RI.clauses_sem_ext _ _ _ he)).
    apply I.model_opt_Z_valuation.
  Qed.
End Interned.
