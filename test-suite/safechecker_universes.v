(* Universe checking and conversion in the safe checker.

   Universe constraints are decided in three ways, tried in order:
   syntactically valid constraints, constraints of the universe model
   itself, and the loop checker over the model. The definitions below
   each need constraints of one kind. *)
From MetaRocq.Template Require Import All.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Polymorphic Definition set_in@{u} (A : Set) : Type@{u} := A.
Polymorphic Definition type_of_type@{u} : Type@{u+1} := Type@{u}.
Polymorphic Definition lower@{u v | u < v} : Type@{v} := Type@{u}.

Universes a b c.
Constraint a < b.
Constraint b < c.

(** Syntactically valid: [Set <= u] and [u + 1 <= u + 1]. *)
MetaRocq SafeCheck @set_in.
MetaRocq SafeCheck @type_of_type.

(** Instances whose constraints are those of the global environment:
    [a < b] is a constraint of the universe model. *)
Definition lower_ab : Type@{b} := lower@{a b}.
MetaRocq SafeCheck lower_ab.

(** [a < c] follows from [a < b] and [b < c]: the loop checker decides it. *)
Definition lower_ac : Type@{c} := lower@{a c}.
MetaRocq SafeCheck lower_ac.

(** Fresh instances in the checked term itself: their constraints
    ([u < v] for [@lower@{u v}]) are those of the elaborated term. *)
MetaRocq SafeCheck @lower.

Polymorphic Definition lower2@{u v w | u < v, v < w} : Type@{w} :=
  Type@{u}.
MetaRocq SafeCheck @lower2.

(** Checked as a polymorphic term: it is abstracted over its universes. *)
#[universes(polymorphic)] MetaRocq SafeCheck @lower.
#[universes(polymorphic)] MetaRocq SafeCheck @lower2.

(** Quoting the whole universe graph instead of its restriction to the
    universes of the quoted terms. *)
MetaRocq Quote Recursively Definition lower_ac_restricted := lower_ac.
Unset MetaRocq Quote Restrict Universes.
MetaRocq Quote Recursively Definition lower_ac_whole := lower_ac.

Definition nb_levels (p : Ast.Env.program) :=
  LevelSet.cardinal (Env.ulvls p.1).1.

Example whole_graph_is_larger :
  Nat.ltb (nb_levels lower_ac_restricted) (nb_levels lower_ac_whole) = true.
Proof. vm_compute. reflexivity. Qed.

MetaRocq SafeCheck lower_ac.
Set MetaRocq Quote Restrict Universes.

(** Conversion of syntactically equal terms is decided without reducing or
    descending into them: [eq_refl t] has type [t = t] for a deeply nested
    matching [t]. *)
Fixpoint chain (n : nat) : nat -> nat :=
  match n with
  | 0 => fun x => x
  | S n => fun x => match x with 0 => 0 | S y => chain n y end
  end.

Definition deep_refl :=
  ltac:(let t := eval cbv in (chain 500) in exact (@eq_refl (nat -> nat) t)).

Time MetaRocq SafeCheck deep_refl.
