(** Extraction directives shared by the two variants of the plugin's
    extraction: ../src/ExtractLoopChecking.v (binary integers, as in the
    template plugin) and ../src-int/gen-src-int/ExtractLoopCheckingInt.v
    (OCaml integers, see [MR_ExtrOCamlZPosInt]). *)
From MetaRocq.Template Require Import Extraction.
From MetaRocq.LoopChecking Require Import LoopCheckingPlugin ColorWorkload.
From MetaRocq.Common Require Universes LoopChecking.IntLevels.

(** Same setup as the erasure and safechecker plugins: the extracted modules already
    provided by the template plugin are not part of this plugin (see ../src/dune). *)
Extraction Blacklist Classes config uGraph Universes Ast String List Nat Int Init
           UnivSubst Typing Checker Retyping OrderedType Logic Common Common0 Equality Classes
           Uint63 Induction Monad.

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

