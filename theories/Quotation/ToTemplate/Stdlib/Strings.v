From Stdlib Require Import Strings.String Strings.Ascii.
From Stdlib Require PrimString.
From MetaRocq.Quotation.ToTemplate Require Import Init.
From MetaRocq.Quotation.ToTemplate Require Import Stdlib.Init.

#[export] Instance quote_ascii : ground_quotable Ascii.ascii := (ltac:(induction 1; exact _)).
#[export] Instance quote_string : ground_quotable string := (ltac:(induction 1; exact _)).
#[export] Instance quote_pstring : ground_quotable PrimString.string :=
  fun s => Ast.tString s.
