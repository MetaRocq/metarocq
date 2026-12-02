From Stdlib Require Import PArith NArith ZArith Lia ssreflect ssrbool ssrfun Morphisms.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import MRList MROption MRUtils.
From MetaRocq.Common Require Import uGraph.
From MetaRocq.Common Require Import Universes.

Import UnivLoopChecking.UnivLoopChecking.
Import UnivConstraintType.ConstraintType.
Import Clauses.FLS.

Definition levels_of_cs (cs : UnivConstraintSet.t) : LevelSet.t :=
  LevelSet.remove Level.lzero (univ_constraints_levels cs).

Lemma levels_of_cs_spec cstr (lvls := levels_of_cs cstr)
  : uGraph.global_uctx_invariants (lvls, cstr).
Proof.
  subst lvls; cbv [levels_of_cs].
  red. cbn. split.
  - move=> /LevelSet.remove_spec => -[] //.
  - move=> cl; cbn => hin.
    apply declared_univ_cstr_levels_spec.
    rewrite levelset_add_remove; apply levelset_subset_add.
    move=> ls hin'. apply univ_constraints_levels_spec. exists cl. split => //.
Qed.

Definition consistent_dec ctrs : {@consistent ctrs} + {~@consistent ctrs}.
Proof.
  pose proof (@uGraph.is_consistent_spec config.default_checker_flags (levels_of_cs ctrs, ctrs) (levels_of_cs_spec ctrs)) as H.
  destruct uGraph.is_consistent; [ left; apply H | right; intro H'; apply H in H' ]; auto.
Defined.



(* Lemma global_uctx_invariants_subset {ls ls' cs} :
  LevelSet.Subset ls ls' ->
  global_uctx_invariants (ls', cs) ->
  global_uctx_invariants (ls, cs).
Proof.
  intros hs [hnz hu]; red in hu; cbn in hu;
  red; cbn. split => //. now rewrite hs.
  red; cbn. rewrite hs.
Qed. *)


Definition levels_of_cs2 (cs1 cs2 : UnivConstraintSet.t) : LevelSet.t
  := LevelSet.union (levels_of_cs cs1) (levels_of_cs cs2).
Lemma levels_of_cs2_spec cs1 cs2 (lvls := levels_of_cs2 cs1 cs2)
  : uGraph.global_uctx_invariants (lvls, cs1)
    /\ uGraph.global_uctx_invariants (lvls, cs2).
Proof.
  have [hnz hs] := levels_of_cs_spec cs1.
  have [hnz' hs'] := levels_of_cs_spec cs2.
  split.
  - split. move=> /LevelSet.union_spec -[] hz; contradiction.
    red; cbn. rewrite /lvls /levels_of_cs2 levelset_add_union.
    eapply declared_univ_cstrs_levels_subset. 3:{ apply hs. } lsets. ucsets.
  - split. move=> /LevelSet.union_spec -[] hz; contradiction.
    red; cbn. rewrite /lvls /levels_of_cs2 levelset_add_union.
    eapply declared_univ_cstrs_levels_subset. 3:{ apply hs'. } lsets. ucsets.
Qed.

Definition levels_of_cscs (cs : ContextSet.t) (cstr : UnivConstraintSet.t) : LevelSet.t
  := LevelSet.union (ContextSet.levels cs) (levels_of_cs2 cstr (ContextSet.constraints cs)).
Lemma levels_of_cscs_spec cs cstr (lvls := levels_of_cscs cs cstr)
  : ~ LevelSet.In Level.lzero (ContextSet.levels cs) ->
    uGraph.global_uctx_invariants (lvls, ContextSet.constraints cs)
    /\ uGraph.global_uctx_invariants (lvls, cstr).
Proof.
  intros csnz.
  destruct (levels_of_cs2_spec cstr (ContextSet.constraints cs)) as [[hnz h] [hnz' h']].
  split.
  - split. subst lvls. rewrite /levels_of_cscs. cbn.
    move/LevelSet.union_spec. intuition.
    red. rewrite levelset_add_union. apply global_uctx_invariants_union_or.
    right. apply levels_of_cs2_spec.
  - split. subst lvls. rewrite /levels_of_cscs. cbn.
    move/LevelSet.union_spec. intuition.
    red. rewrite levelset_add_union. apply global_uctx_invariants_union_or.
    right. apply levels_of_cs2_spec.
Qed.

Definition levels_of_ulvl (u : UnivLvl.t) : LevelSet.t := UnivLvl.levels u.

Lemma levels_of_ulvl_spec u cstr (lvls := levels_of_ulvl u)
  : levels_declared (lvls, cstr) u.
Proof.
  subst lvls; cbv [levels_of_ulvl]; cbn [fst snd].
  red. intros le hin. red. cbn. apply LevelSet.add_spec. right.
  apply UnivLvl.levels_spec. now exists le.2; destruct le.
Qed.

Lemma declared_ulvl_cstrs_levels_spec cstrs : declared_ulvl_cstrs_levels (univ_constraints_levels cstrs) cstrs.
Proof.
  intros cl hin. apply declared_univ_cstr_levels_spec.
  intros l; rewrite univ_constraints_levels_spec. exists cl; split => //.
Qed.

Definition leq0_ulvl_dec (cf := config.default_checker_flags) ϕ u u' : {@leq0_ulvl ϕ u u'} + {~@leq0_ulvl ϕ u u'}.
Proof.
  set (levels := UnivLvl.levels u ∪ UnivLvl.levels u' ∪ (univ_constraints_levels ϕ)).
  set (uctx := (LevelSet.remove Level.lzero levels, ϕ)).
  have hc : global_uctx_invariants uctx.
  { red. split.
    * intros hin.
      now apply LevelSet.remove_spec in hin.
    * red. cbn. subst levels.
      eapply (declared_univ_cstrs_levels_subset (univ_constraints_levels ϕ)).
      lsets. reflexivity. apply declared_ulvl_cstrs_levels_spec. }
  destruct (push_uctx init_model uctx) eqn:eqp.
  have := check_leqb_ulvl_spec u0 uctx hc => /fwd.
  { now apply push_uctx_init_model_sat. }
  move/(_ cf u u') => /fwd.
  { cbn. rewrite levelset_add_remove /levels. split; lsets. }
  move=> -[]. destruct (check_leqb_ulvl_gen).
  * left. red. specialize (a eq_refl). red in a. cbn in a. red in a.
    move=> v vsat; move: (a v vsat). intros sat. now depelim sat.
  * move=> _ hv; right => leq. forward hv => //.
    cbn. red. red in leq.
    move=> v /leq. now constructor.
  * apply push_uctx_init_model_unsat in eqp => //.
    left. intros v hv. elim eqp. now exists v.
Qed.

Definition leq_ulvl_dec cf ϕ u u' : {@leq_ulvl cf ϕ u u'} + {~@leq_ulvl cf ϕ u u'}.
Proof.
  cbv [leq_ulvl]; destruct (@leq0_ulvl_dec ϕ u u'); destruct ?; auto.
Defined.

Definition eq0_ulvl_dec ϕ u u' : {@eq0_ulvl ϕ u u'} + {~@eq0_ulvl ϕ u u'}.
Proof.
  pose proof (eq0_ulvl_leq0_ulvl ϕ u u') as H.
  destruct (@leq0_ulvl_dec ϕ u u'), (@leq0_ulvl_dec ϕ u' u); constructor; destruct H; split_and; now auto.
Defined.

Definition eq_ulvl_dec {cf ϕ} u u' : {@eq_ulvl cf ϕ u u'} + {~@eq_ulvl cf ϕ u u'}.
Proof.
  cbv [eq_ulvl]; destruct ?; auto using eq0_ulvl_dec.
Defined.

Definition eq_univ__dec {univ eq_ulvl}
           (eq_ulvl_dec : forall u u', {@eq_ulvl u u'} + {~@eq_ulvl u u'})
           s s'
  : {@eq_univ_ univ eq_ulvl s s'} + {~@eq_univ_ univ eq_ulvl s s'}.
Proof.
  cbv [eq_univ_]; repeat destruct ?; auto. all: destruct pst; auto.
Defined.

Definition eq_univ_dec {cf ϕ} s s' : {@eq_univ cf ϕ s s'} + {~@eq_univ cf ϕ s s'} := eq_univ__dec eq_ulvl_dec _ _.

Definition valid_constraints_dec cf ϕ cstrs : {@valid_constraints cf ϕ cstrs} + {~@valid_constraints cf ϕ cstrs}.
Proof.
  set (levels := (univ_constraints_levels ϕ) ∪ (univ_constraints_levels cstrs)).
  set (uctx := (LevelSet.remove Level.lzero levels, ϕ)).
  have hc : global_uctx_invariants uctx.
  { red. split.
    * intros hin.
      now apply LevelSet.remove_spec in hin.
    * red. cbn. subst levels.
      eapply (declared_univ_cstrs_levels_subset (univ_constraints_levels ϕ)).
      lsets. reflexivity.
      intros cl hin. apply declared_univ_cstr_levels_spec.
      intros l; rewrite univ_constraints_levels_spec. exists cl; split => //. }
  destruct (push_uctx init_model uctx) eqn:eqp.
  - have := check_constraints_spec u uctx hc => /fwd.
    { now apply push_uctx_init_model_sat. }
    move/(_ cf cstrs) => /fwd.
    { cbn. red. cbn. split. lsets. red. cbn. rewrite levelset_add_remove /levels.
      rewrite levelset_add_union. eapply (declared_univ_cstrs_levels_subset (univ_constraints_levels cstrs)). lsets.
      reflexivity. apply declared_ulvl_cstrs_levels_spec. }
    move=> -[]. destruct (check_constraints_gen).
    * left. red. specialize (a eq_refl). red in a. cbn in a.
      destruct config.check_univs => //.
    * move=> _ hv; right => leq. forward hv => //.
  - apply push_uctx_init_model_unsat in eqp => //.
    left. red. destruct config.check_univs => //.
    intros v sat. elim eqp. now exists v.
Qed.

Definition valid_constraints0_dec ϕ ctrs : {@valid_constraints0 ϕ ctrs} + {~@valid_constraints0 ϕ ctrs}
  := @valid_constraints_dec config.default_checker_flags ϕ ctrs.

Definition is_lSet_dec cf ϕ s : {@is_lSet cf ϕ s} + {~@is_lSet cf ϕ s}.
Proof.
  apply eq_univ_dec.
Defined.

Definition is_allowed_elimination_dec cf ϕ allowed u : {@is_allowed_elimination cf ϕ allowed u} + {~@is_allowed_elimination cf ϕ allowed u}.
Proof.
  cbv [is_allowed_elimination is_true]; destruct ?; auto;
    try solve [ repeat decide equality ].
  destruct (@is_lSet_dec cf ϕ u), Universe.is_propositional; intuition auto.
Defined.
