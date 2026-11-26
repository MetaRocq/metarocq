(** Environment flags after the λ□ pipeline: blocks, no projections, no params, no cofix. *)

From MetaRocq.Erasure Require Import EWellformed EWcbvEval.
From MetaRocq.Erasure Require EConstructorsAsBlocks EInlineProjections ERemoveParams
  EImplementBox ECoInductiveToInductive.

Definition extra_env_flags : EEnvFlags :=
  ECoInductiveToInductive.switch_off_cofix
    (EConstructorsAsBlocks.switch_cstr_as_blocks
      (EInlineProjections.disable_projections_env_flag
        (ERemoveParams.switch_no_params all_env_flags))).

Definition extra_wcbv_flags : WcbvFlags := EImplementBox.block_wcbv_flags.
