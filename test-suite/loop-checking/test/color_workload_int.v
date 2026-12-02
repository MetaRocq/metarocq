(* With OCaml integers (LoaderInt): replays the universe workload of [MetaRocq UnsafeCheck color.main]
   (test-suite/color.v): the universe contexts pushed in the model and the
   constraints checked during type checking, recorded in
   theories/ColorWorkload.v. The "enforcing" and "checking" timings are the
   ones to look at. *)
Require Import MetaRocq.LoopChecking.LoaderInt.

Set MetaRocq Timing.

MetaRocq Replay Color Workload.
