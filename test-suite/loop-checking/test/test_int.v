Require Import Stdlib.Strings.String.
Require Import MetaRocq.Template.All.
Require Import MetaRocq.LoopChecking.LoaderInt.
Require Import MetaRocq.LoopChecking.all_stdlib.

Set MetaRocq Timing.
(* The model of the Stdlib's universes is long: it goes to stdlib_model_int.out,
   in the directory where rocq runs (_build/default with dune), not to
   the log. *)
Set Warnings "-default-output-directory".
Time Redirect "stdlib_model_int" MetaRocq Check Universes.
