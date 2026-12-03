From MetaRocq.Quotation.ToPCUIC Require Import Init.
From MetaRocq.Quotation.ToPCUIC.Stdlib Require Import (hints) Init MSets Numbers.
From MetaRocq.Quotation.ToPCUIC.Utils Require Import (hints) MROption bytestring.
From MetaRocq.Quotation.ToPCUIC.Stdlib Require Import (hints) Lists Strings.
From MetaRocq.Quotation.ToPCUIC.Common Require Import (hints) BasicAst config Kernames.
From MetaRocq.Quotation.ToPCUIC.QuotationOf.Common Require Import Universes.Instances.
From MetaRocq.Common Require Import Kernames Universes UniversesDec.

(* Grrr, [valuation]s cause so much trouble, because they're not quotable *)
(*
Record valuation :=
  { valuation_mono : string -> positive ;
    valuation_poly : nat -> nat }.
Class Evaluable (A : Type) := val : valuation -> A -> nat.
 *)

Module QuoteLevelSet := MSets.QuoteMSetAVL Level LevelSet LevelSetOrdProp LevelSetExtraOrdProp LevelSetExtraDecide qLevel qLevelSet qLevelSetOrdProp qLevelSetExtraOrdProp qLevelSetExtraDecide.
Export (hints) QuoteLevelSet.
Module QuoteLevelExprSet := MSets.QuoteMSetListWithLeibniz LevelExpr LevelExprSet LevelExprSetOrdProp LevelExprSetExtraOrdProp qLevelExpr qLevelExprSet qLevelExprSetOrdProp qLevelExprSetExtraOrdProp.
Export (hints) QuoteLevelExprSet.
Module QuoteUnivConstraintSet := MSets.QuoteMSetAVL UnivConstraint UnivConstraintSet UnivConstraintSetOrdProp UnivConstraintSetExtraOrdProp UnivConstraintSetExtraDecide qUnivConstraint qUnivConstraintSet qUnivConstraintSetOrdProp qUnivConstraintSetExtraOrdProp qUnivConstraintSetExtraDecide.
Export (hints) QuoteUnivConstraintSet.

Module QuoteUniverses1.
  Module Import UGlobal.
    #[export] Instance quote_t : ground_quotable UGlobal.t :=
      ltac:(destruct 1; exact _).
    #[export] Instance quote_lt_ {x y} : ground_quotable (UGlobal.lt_ x y) :=
      ground_quotable_of_iff (UGlobal.compare_lt_lt x y).
    #[export] Hint Unfold UGlobal.lt : quotation.
  End UGlobal.
  Export (hints) UGlobal.

  Module Import Level.
    #[export] Instance quote_t_ : ground_quotable Level.t_ := ltac:(destruct 1; exact _).
    #[export] Hint Unfold Level.t : quotation.
    #[export] Typeclasses Transparent Level.t.
    #[export] Instance quote_lt_ {x y} : ground_quotable (Level.lt_ x y).
    Proof.
      destruct x, y;
        solve [ intro pf; exfalso; inversion pf
              | adjust_ground_quotable_by_econstructor_inversion () ].
    Defined.
    #[export] Hint Unfold Level.lt : quotation.
  End Level.
  Export (hints) Level.

  Module Import PropLevel.
    #[export] Instance quote_t : ground_quotable PropLevel.t := ltac:(destruct 1; exact _).
    #[export] Instance quote_lt_ {x y} : ground_quotable (PropLevel.lt_ x y).
    Proof.
      destruct x, y;
        solve [ intro pf; exfalso; inversion pf
              | adjust_ground_quotable_by_econstructor_inversion () ].
    Defined.
    #[export] Hint Unfold PropLevel.lt : quotation.
  End PropLevel.
  Export (hints) PropLevel.

  Module Import LevelExpr.
    #[export] Instance quote_t : ground_quotable LevelExpr.t := ltac:(cbv [LevelExpr.t]; exact _).
    #[export] Instance quote_lt_ {x y} : ground_quotable (LevelExpr.lt_ x y)
      := ground_quotable_of_dec (@LevelExprSet.Raw.MX.lt_dec x y).
    #[export] Hint Unfold LevelExpr.lt : quotation.
  End LevelExpr.
  Export (hints) LevelExpr.
End QuoteUniverses1.
Export (hints) QuoteUniverses1.

#[export] Hint Unfold
  LevelInstance.t
  Instance.t
  UContext.t
  AUContext.t
  ContextSet.t
  ContextSet.Equal
  ContextSet.Subset
  : quotation.

#[export] Typeclasses Transparent
  LevelInstance.t
  Instance.t
  UContext.t
  AUContext.t
  ContextSet.t
.

#[export] Instance quote_nonEmptyLevelExprSet : ground_quotable UnivLvl.NES.t := ltac:(destruct 1; exact _).
#[export] Instance quote_UnivLvl : ground_quotable UnivLvl.t := ltac:(destruct 1; exact _).

Module QuoteUniverses2.
  Module Import Sort.
    #[export] Instance quote_t : ground_quotable Sort.t := ltac:(destruct 1; exact _).
  End Sort.
  Export (hints) Sort.

  Module Import Universe.
    #[export] Instance quote_t_ {sort ulvl} {qsort : quotation_of sort} {quote_sort : ground_quotable sort} {qulvl : quotation_of ulvl} {quote_ulvl : ground_quotable ulvl} : ground_quotable (Universe.t_ sort ulvl) := ltac:(destruct 1; exact _).
    #[export] Hint Unfold Universe.t : quotation.
    #[export] Typeclasses Transparent Universe.t.
    #[local] Hint Constructors or eq : typeclass_instances.
    #[export] Instance quote_on_sort {ulvl P def u} {qulvl : quotation_of ulvl} {quote_ulvl : ground_quotable ulvl} {quoteP : Universe.s u = sType -> ground_quotable (P (Universe.l u) : Prop)} {quote_def : Universe.s u = sProp \/ Universe.s u = sSProp -> ground_quotable (def : Prop)} : ground_quotable (@Universe.on_sort ulvl Prop P def u).
    Proof. destruct u as [s l]; cbv [Universe.on_sort] in *; cbn in *; destruct s; exact _. Defined.
  End Universe.
  Export (hints) Universe.

  Module Import UnivConstraintType.
    #[export] Instance quote_t_ : ground_quotable UnivConstraintType.ConstraintType.t_ := ltac:(destruct 1; exact _).
    #[export] Hint Unfold UnivConstraintType.ConstraintType.t : quotation.
    #[export] Typeclasses Transparent UnivConstraintType.ConstraintType.t.
  End UnivConstraintType.
  Export (hints) UnivConstraintType.

  Module Import UnivConstraint.
    #[export] Hint Unfold UnivConstraint.t : quotation.
    #[export] Typeclasses Transparent UnivConstraint.t.
    #[export] Instance quote_lt_ {x y} : ground_quotable (UnivConstraint.lt_ x y)
    := ground_quotable_of_dec (@UnivConstraintSet.Raw.MX.lt_dec x y).
    #[export] Hint Unfold UnivConstraint.lt : quotation.
  End UnivConstraint.
  Export (hints) UnivConstraint.

  Module Import Variance.
    #[export] Instance quote_t : ground_quotable Variance.t := ltac:(destruct 1; exact _).
  End Variance.
  Export (hints) Variance.
End QuoteUniverses2.
Export (hints) QuoteUniverses2.

#[export] Instance quote_Universe : ground_quotable Universe.t := ltac:(destruct 1; exact _).

#[export] Instance quote_concrete_univ : ground_quotable concrete_univ := ltac:(destruct 1; exact _).
Import StrongerInstances.

#[export] Instance quote_allowed_eliminations : ground_quotable allowed_eliminations := ltac:(destruct 1; exact _).

#[export] Instance quote_declared_cstr_levels {levels cstr} : ground_quotable (declared_ulvl_cstr_levels levels cstr) := ltac:(cbv [declared_ulvl_cstr_levels]; exact _).
#[export] Instance quote_ulvls_decl : ground_quotable ulvls_decl := ltac:(destruct 1; exact _).
#[export] Instance quote_satisfies {v s} {qv : quotation_of v} : ground_quotable (@satisfies v s)
  := ground_quotable_of_dec (@uGraph.satisfies_dec config.default_checker_flags s v).
#[export] Instance quote_consistent {ctrs} : ground_quotable (@consistent ctrs)
  := ground_quotable_of_dec (@consistent_dec ctrs).
(* #[export] Instance quote_consistent_extension_on {cs cstr} : ground_quotable (@consistent_extension_on cs cstr)
  := ground_quotable_of_dec (@consistent_extension_on_dec cs cstr). *)
#[export] Instance quote_leq_ulvl {cf ϕ u u'} : ground_quotable (@leq_ulvl cf ϕ u u')
  := ground_quotable_of_dec (@leq_ulvl_dec cf ϕ u u').
#[export] Instance quote_leq_univ_ {cf ulvl leq_ulvl u u'} {quote_leq_ulvl : forall l l', ground_quotable (leq_ulvl l l':Prop)} : ground_quotable (@leq_univ_ cf ulvl leq_ulvl u u') := ltac:(cbv [leq_univ_]; exact _).
#[export] Instance quote_leq_cuniv {cf u u'} : ground_quotable (@leq_cuniv cf u u') := @quote_leq_univ_ cf nat _ u u' _.
#[export] Instance quote_leq_univ {cf ϕ u u'} : ground_quotable (@leq_univ cf ϕ u u') := ltac:(cbv [leq_univ]; exact _).
#[export] Instance quote_eq_ulvl {cf ϕ u u'} : ground_quotable (@eq_ulvl cf ϕ u u')
  := ground_quotable_of_dec (@eq_ulvl_dec cf ϕ u u').
#[export] Instance quote_eq_univ_ {ulvl eq_ulvl u u'} {quote_eq_ulvl : forall l l', ground_quotable (eq_ulvl l l':Prop)} : ground_quotable (@eq_univ_ ulvl eq_ulvl u u') := ltac:(cbv [eq_univ_]; exact _).
#[export] Instance quote_eq_univ {cf ϕ u u'} : ground_quotable (@eq_univ cf ϕ u u') := ltac:(cbv [eq_univ]; exact _).
#[export] Instance quote_compare_ulvl {cf ϕ pb u u'} : ground_quotable (@compare_ulvl cf ϕ pb u u') := ltac:(destruct pb; cbv [compare_ulvl]; exact _).
#[export] Instance quote_compare_univ {cf ϕ pb u u'} : ground_quotable (@compare_univ cf ϕ pb u u') := ltac:(destruct pb; cbv [compare_univ]; exact _).
#[export] Instance quote_valid_constraints0 {ϕ ctrs} : ground_quotable (@valid_constraints0 ϕ ctrs)
  := ground_quotable_of_dec (@valid_constraints0_dec ϕ ctrs).
#[export] Instance quote_valid_constraints {cf ϕ ctrs} : ground_quotable (@valid_constraints cf ϕ ctrs)
  := ground_quotable_of_dec (@valid_constraints_dec cf ϕ ctrs).
#[export] Instance quote_is_lSet {cf φ s} : ground_quotable (@is_lSet cf φ s) := ltac:(cbv [is_lSet]; exact _).
#[export] Instance quote_is_allowed_elimination {cf ϕ allowed u} : ground_quotable (@is_allowed_elimination cf ϕ allowed u)
  := ground_quotable_of_dec (@is_allowed_elimination_dec cf ϕ allowed u).

#[export] Instance quote_ulvls_entry : ground_quotable ulvls_entry := ltac:(destruct 1; exact _).
