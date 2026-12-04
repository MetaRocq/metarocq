(** MetaRocq UnsafeCheck on whole developments: with eta for functions and
    primitive records, and with the types of the recursive arguments of
    fixpoints reduced, the checker should accept them.

    - [color]: graph coloring by Andrew W. Appel, from CertiRocq's
      test-suite (tests/lib/Color.v).
    - [polynomials]: polynomials and a reflexive tactic for boolean goals,
      by Rafael Bocquet and Matthieu Sozeau, from Equations' examples
      (examples/polynomials.v, v1.3.1-9.1), relicensed under the MIT
      license for MetaRocq.
    - [vs]: the VeriStar entailment checker, as already in this test-suite
      (from CertiRocq's tests/lib/vs.v). *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
From MetaRocq.TestSuite Require color polynomials vs.

Set MetaRocq Quote Reduce Fix Types.

(** [BenchCheck -unsafe c] runs [UnsafeCheck] and [RocqCheck] on [c] and its
    dependencies, and prints their statistics, timings and memory use. *)
MetaRocq BenchCheck -unsafe color.palette.

(** These depend on Stdlib.micromega.ZMicromega.ZArithProof, a nested
    inductive type, through lia. They also need pattern-matchings at
    different universe instances to be convertible up to the variance of
    their inductive type (in [Stdlib.micromega.Refl.make_conj_cons]). *)
Fail MetaRocq BenchCheck -unsafe color.main.
Fail MetaRocq BenchCheck -unsafe vs.main.
Fail MetaRocq BenchCheck -unsafe polynomials.correctness_classical.
Fail MetaRocq BenchCheck -unsafe polynomials.neg_involutive.
