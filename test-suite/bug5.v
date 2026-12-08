From MetaRocq Require Import Template.Loader.
(* Quoting the environments turns some primitive operations into axioms. *)
Set Warnings "-primitive-turned-into-axiom".

MetaRocq Quote Recursively Definition aterm := Ast.term.
(*Time MetaRocq Quote Recursively Definition aterm' := aterm.*)
