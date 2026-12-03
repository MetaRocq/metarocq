(** The plugin with binary integers, sharing the template plugin's
    extracted modules (see dune). *)
From MetaRocq.LoopChecking Require Import ExtractionSetup.
From MetaRocq.LoopChecking Require Import LoopCheckingPlugin ColorWorkload.
From MetaRocq.Common Require Universes LoopChecking.IntLevels.
Set Warnings "-extraction-opaque-accessed".
Set Warnings "-extraction-reserved-identifier".
(* dune expects the extracted files in the current directory *)
Set Warnings "-extraction-default-directory".

Separate Extraction LoopCheckingPlugin.check_universes
         ColorWorkload.replay_color
         (* The following directives ensure separate extraction does not produce name clashes *)
         Stdlib.Strings.String utils.
