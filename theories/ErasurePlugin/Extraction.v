(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Ascii FSets ExtrOcamlBasic ExtrOCamlFloats ExtrOCamlInt63
  ExtrOCamlPString.
From MetaRocq.Utils Require Import utils.

(** * Extraction setup for the erasure phase of template-rocq.

    Any extracted code planning to link with the plugin
    should use these same directives for consistency.
*)

Extraction Blacklist Classes config uGraph Universes Ast String List Nat Int
           UnivSubst Typing Checker Retyping OrderedType Logic Common Common0 ws_cumul_pb Classes Numeral
           Uint63 Induction Monad Sorts.
Set Warnings "-extraction-opaque-accessed".
Set Warnings "-extraction-reserved-identifier".

From MetaRocq.Erasure Require Import EAst EAstUtils EInduction ELiftSubst EGlobalEnv Extract ErasureFunction.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.Common Require Universes LoopChecking.IntLevels.

Extraction Inline Equations.Prop.Classes.noConfusion.
Extraction Inline Equations.Prop.Logic.eq_elim.
Extraction Inline Equations.Prop.Logic.eq_elim_r.
Extraction Inline Equations.Prop.Logic.transport.
Extraction Inline Equations.Prop.Logic.transport_r.
Extraction Inline Equations.Prop.Logic.False_rect_dep.
Extraction Inline Equations.Prop.Logic.True_rect_dep.
Extraction Inline Equations.Init.pr1.
Extraction Inline Equations.Init.pr2.
Extraction Inline Equations.Init.hidebody.
Extraction Inline Equations.Prop.DepElim.solution_left.

Extract Inductive Equations.Init.sigma => "( * )" ["(,)"].
Extract Constant Equations.Init.pr1 => "fst".
Extract Constant Equations.Init.pr2 => "snd".
Extraction Inline Equations.Init.pr1 Equations.Init.pr2.

(* Extract Constant PCUICWfEnvImpl.guard_impl => "(fun _ _ _ _ -> true)".
Extract Constant PCUICTyping.guard_checking => "(fun _ _ _ _ -> true)". *)

(** Comparing interned universe levels: inline the comparison chain used by
    the loop checker's maps, down to OCaml's [Uint63] primitives. *)
Extract Inlined Constant PrimInt63.eqb => "Uint63.equal".
Extract Inlined Constant PrimInt63.ltb => "Uint63.lt".
Extraction Inline Levels.UGlobal.compare_uid
  LoopChecking.IntLevels.IntLevel.compare
  LoopChecking.IntLevels.IntLevelMap.OT.compare.
(** The bit operations of the Patricia trees on small ids. *)
Extract Inlined Constant PrimInt63.land => "Uint63.l_and".
Extract Inlined Constant PrimInt63.lxor => "Uint63.l_xor".
Extract Inlined Constant PrimInt63.lsl => "Uint63.l_sl".
Extract Inlined Constant PrimInt63.add => "Uint63.add".
Extract Inlined Constant PrimInt63.sub => "Uint63.sub".
Extract Inlined Constant PrimInt63.head0 => "Uint63.head0".
Extraction Inline PatriciaMap.zero_bit PatriciaMap.mask
  PatriciaMap.highest_bit.
