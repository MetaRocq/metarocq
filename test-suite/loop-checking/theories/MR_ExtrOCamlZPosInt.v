(** * Extraction of [positive], [N] and [Z] to OCaml's [int]

    [ExtrOcamlZInt], with its comparisons and [min]/[max] on [int]: the
    Stdlib's versions are polymorphic in OCaml ([fun x y -> if x=y ...],
    [Stdlib.max]), so they compile to calls to the runtime's polymorphic
    comparison, which dominated the loop checker's profiles.

    As with [ExtrOcamlZInt], arithmetic is unchecked: the extracted code is
    only correct while the values stay within OCaml's [int] range. *)

From Stdlib Require Import ZArith NArith.
From Stdlib Require Export ExtrOcamlZInt.

Extract Constant Pos.compare =>
  "fun (x : int) y -> if x=y then Eq else if x<y then Lt else Gt".
Extract Constant Pos.compare_cont =>
  "fun c (x : int) y -> if x=y then c else if x<y then Lt else Gt".
Extract Constant N.compare =>
  "fun (x : int) y -> if x=y then Eq else if x<y then Lt else Gt".
Extract Constant Z.compare =>
  "fun (x : int) y -> if x=y then Eq else if x<y then Lt else Gt".
Extract Constant Pos.pred => "fun n -> Stdlib.Int.max 1 (n-1)".
Extract Constant Pos.sub => "fun n m -> Stdlib.Int.max 1 (n-m)".
Extract Constant Pos.min => "Stdlib.Int.min".
Extract Constant Pos.max => "Stdlib.Int.max".
Extract Constant N.min => "Stdlib.Int.min".
Extract Constant N.max => "Stdlib.Int.max".
Extract Constant Z.min => "Stdlib.Int.min".
Extract Constant Z.max => "Stdlib.Int.max".
