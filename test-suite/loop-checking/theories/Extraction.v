(** The plugin with binary integers, sharing the template plugin's
    extracted modules. *)
From MetaRocq.LoopChecking Require Import ExtractionSetup.
From MetaRocq.LoopChecking Require Import LoopCheckingPlugin ColorWorkload.
From MetaRocq.Common Require Universes LoopChecking.IntLevels.
Set Warnings "-extraction-opaque-accessed".
Set Warnings "-extraction-reserved-identifier".

Set Extraction Output Directory "gen-src".

Separate Extraction LoopCheckingPlugin.check_universes
         ColorWorkload.replay_color
         (* The following directives ensure separate extraction does not produce name clashes *)
         Stdlib.Strings.String utils.
