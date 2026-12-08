(** * Untyped erasure without Template eta-expansion *)

From Stdlib Require Import List Streams Bool Nat.
From MetaRocq.Template Require Import TemplateMonad Loader.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config.
From MetaRocq.Erasure Require Import EProgram EPretty.
From MetaRocq.ErasurePlugin Require Import Erasure.
Import MonadNotation ListNotations.

Local Open Scope bs_scope.

#[local] Existing Instance config.extraction_checker_flags.

Program Definition erase_program (p : Ast.Env.program) : eprogram :=
  run_erase_program_untyped safe_erasure_config ([], p) _.
Next Obligation.
  cbn. split; [reflexivity|].
  split.
  now eapply assume_that_we_only_erase_on_welltyped_programs.
  cbv [PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn untyped_normalization_pre].
  pose proof @PCUICSN.normalization.
  split; typeclasses eauto.
Qed.

Definition test {A} (a : A) : TemplateMonad unit :=
  aq <- tmQuoteRec a ;;
  p <- tmEval lazy (erase_program aq) ;;
  s <- tmEval lazy (EPretty.print_program p) ;;
  tmMsg s.

(** Cofixpoints whose body is not syntactically a function *)

CoFixpoint from (n : nat) : Stream nat := Cons n (from (S n)).
Definition from_alias := from.
#[warnings="-non-recursive"]
CoFixpoint from_cofix : nat -> Stream nat := from_alias.
MetaRocq Run (test from_cofix).
MetaRocq Run (test (Streams.hd (Streams.tl (from_cofix 3)))).

(** The body is a let-binding of a function *)
CoFixpoint consts : nat -> Stream nat :=
  let f := fun n => Cons n (consts n) in f.
MetaRocq Run (test (Str_nth 2 (consts 1))).

(** Partial applications of constructors, with parameters *)
Definition cons_nat : nat -> list nat -> list nat := @cons nat.
MetaRocq Run (test cons_nat).
Definition pair_one : bool -> nat * bool := pair 1.
MetaRocq Run (test pair_one).
MetaRocq Run (test (map (pair 1) [true; false])).
MetaRocq Run (test (map (@Some nat) [0; 1])).
Definition cons_one : Stream nat -> Stream nat := @Cons nat 1.
MetaRocq Run (test cons_one).
(** Arguments of an under-applied constructor stay under the wrapper *)
Definition xpair (x : nat) : bool -> nat * bool := pair x.
MetaRocq Run (test xpair).
Definition xpair_nv (f : nat -> nat) (x : nat) : bool -> nat * bool := pair (f x).
MetaRocq Run (test xpair_nv).
Definition xfix (x : nat) : nat -> nat :=
  (fix g (n m : nat) := match n with 0 => m | S k => S (g k m) end) (S x).
MetaRocq Run (test xfix).

(** Partial applications of fixpoints *)
Definition add2 : nat -> nat := Nat.add 2.
MetaRocq Run (test add2).
Definition fix_partial : nat -> nat :=
  (fix f (n m : nat) := match n with 0 => m | S k => S (f k m) end) 2.
MetaRocq Run (test fix_partial).
MetaRocq Run (test (map (Nat.add 2) [0; 1])).
MetaRocq Run (test (fold_right (@app nat) [] [[0]; [1]])).

(** Nested partial applications *)
MetaRocq Run (test (map (map (Nat.add 1)) [[0]; [1; 2]])).
MetaRocq Run (test (fun f : nat -> nat -> nat => map (f 0) [1])).
