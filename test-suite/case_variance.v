(* Conversion of stuck pattern-matchings whose universe instances differ at
   irrelevant positions. See CASESVARIANCE.md. *)
From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Set Universe Polymorphism.

(* The universe [i] is irrelevant: it does not occur in the type. *)
Cumulative Inductive I@{*i} : Set := C.

(* The two matches only differ by their case instance, at the irrelevant
   position, and their stored contexts do not mention [i]: they are
   convertible. *)
Definition accepted@{u v} (b : I@{u}) :
  (match b return Set with C => nat end) ->
  (match (b : I@{v}) return Set with C => nat end) :=
  fun x => x.

MetaRocq SafeCheck @accepted.

(* Known gap with Rocq: the let-binding of the constructor context mentions
   the irrelevant universe, in a part that reduces away. Rocq converts the
   two matches, while MetaRocq requires the contexts instantiated at the two
   case instances to be related, which fails here. *)
Cumulative Inductive I2@{*i} : Set :=
  C2 : let x := (fun _ : Type@{i} => nat) Set in I2.

Definition gap@{u v} (b : I2@{u}) :
  (match b return Set with C2 => nat end) ->
  (match (b : I2@{v}) return Set with C2 => nat end) :=
  fun x => x.

Fail MetaRocq SafeCheck @gap.
