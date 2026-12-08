From Stdlib Require Import Strings.Byte.
From Ltac2 Require Ltac2.

(* The comparison of bytes as a two-level table: [compare x y] is a [match] on [x] whose
   branch for [x] is a [match] on [y] giving the result. Code compiled from it (by
   CertiRocq; the extraction to OCaml uses OCaml's comparison instead, Extraction.v) jumps
   twice, where [N.compare (to_N x) (to_N y)] compares the bits of two binary numbers.
   The table has 65536 entries: the Ltac2 function [ByteTable.table] writes it.
   ByteCompareSpec proves it equal to that comparison (compare_equiv). *)
Module ByteTable.
Import Ltac2.Ltac2.

Ltac2 comparison_of (i : int) (j : int) : constr :=
  if Int.lt i j then 'Lt else if Int.equal i j then 'Eq else 'Gt.

(* Elaborating the [match]es of [template] gives them their 256 branches; [table] keeps
   these [match]es and replaces their branches: branch [i] of the outer one is the inner one
   with branch [j] replaced by the comparison of [i] and [j]. *)
Ltac2 table () : constr :=
  let template := constr:(fun x y : byte =>
    match x with x00 => match y with x00 => Eq | _ => Eq end | _ => Eq end) in
  let fail () := Control.throw (Tactic_failure (Some (Message.of_string
    "ByteTable.table: unexpected shape of the template"))) in
  match Constr.Unsafe.kind template with
  | Constr.Unsafe.Lambda binx f =>
    match Constr.Unsafe.kind f with
    | Constr.Unsafe.Lambda biny m =>
      match Constr.Unsafe.kind m with
      | Constr.Unsafe.Case ci ret iv x rows =>
        match Constr.Unsafe.kind (Array.get rows 0) with
        | Constr.Unsafe.Case ci' ret' iv' y _ =>
          let row i := Constr.Unsafe.make
            (Constr.Unsafe.Case ci' ret' iv' y (Array.init 256 (comparison_of i))) in
          let m := Constr.Unsafe.make (Constr.Unsafe.Case ci ret iv x (Array.init 256 row)) in
          Constr.Unsafe.make (Constr.Unsafe.Lambda binx
            (Constr.Unsafe.make (Constr.Unsafe.Lambda biny m)))
        | _ => fail () end
      | _ => fail () end
    | _ => fail () end
  | _ => fail () end.

(* [exact] type-checks the table. *)
Ltac2 build () := let t := table () in exact $t.
End ByteTable.

Definition compare : byte -> byte -> comparison := ltac2:(ByteTable.build ()).

Definition eqb (x y : byte) : bool :=
  match compare x y with Eq => true | _ => false end.
