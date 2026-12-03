# Positivity of nested inductive types and variance

The positivity condition on constructor types is specified by the
`positive_cstr`, `positive_argument`, `positive_inst` and `nestable`
judgments of
[EnvironmentTyping.v](../theories/Common/EnvironmentTyping.v), and decided
by the checker of
[PCUICNestedPositivity.v](../theories/SafeChecker/PCUICNestedPositivity.v).
This note describes how the checker terminates, and the interaction of
positivity with universe variance.

## Termination of the checker

The checker has no arbitrary bound on the depth of nesting:

- `check_arg`, the check of an argument type, is defined with Equations by
  well-founded recursion on the size of the type. It recurses on the bodies
  of the instances of the flagged parameters of a nested occurrence
  (`check_inst`). These bodies are subterms of the argument type: they sit
  under its products and let-ins, under the application, and under the
  lambdas of the instance.
- `check_cstr` and `check_sp_arity`, the checks of constructor types and
  arities, unfold let-ins by substitution, so the type they recurse on is not
  a subterm. They keep fuel, the size of the type: unfolding a let-in does
  not lengthen the rest of the type, unless the let-bound variable stands for
  products.
- `check_nestable` checks that an inductive type is nestable. It recurses
  on the inductive types nested in the constructors of that type. These
  types are named by `nested_names`: the `tInd`s under the products,
  let-ins, lambdas and applications of the constructor types, the only
  nodes the checks traverse. Substituting a let-in does not add any. The
  function is structurally recursive on a proof of `Acc (nested_in lookup)`
  for the declaration. `nested_in lookup m'' m'` means that `m''` is
  declared under one of the `nested_names` of `m'`.
- `positive_cstrb` therefore takes the accessibility of every inductive
  declaration of the environment. `wf_nested_acc` proves it from `wf Σ`. In
  a well-formed environment the constructor types of a declaration are
  typed in the environment before it, so they are `wellformed`
  (`typing_wellformed`, in
  [PCUICWellformedGlobals.v](../theories/PCUIC/PCUICWellformedGlobals.v)).
  Hence the inductive types they mention are declared earlier, and the
  proof is an induction on the declarations. The safe checker obtains the
  hypothesis from the well-formedness of its abstract environment
  (`abstract_env_nested_acc`).

The accessibility proofs are in `Prop`, so extraction drops them, and
`check_nestable` becomes plain recursion. To evaluate the check in Rocq
(e.g. by `Eval lazy`), where the opaque `abstract_env_nested_acc` would
block `check_nestable`, the safe checker wraps it with `nested_acc_gen 64`,
which adds `2^64 - 1` layers of `Acc_intro` lazily, as
`Acc_intro_generator` does in `PCUICSafeReduce`. The well-founded
definitions of Equations are transparent (`Set Equations Transparent`) for
the same reason.

## Future work: variance of parameters

Nested occurrences currently force the universes of the outer block to be
invariant: `nested_variance_ok` rejects covariant universes, as Rocq does
since [rocq#22949](https://github.com/rocq-prover/rocq/pull/22949) (fixing
[rocq#22947](https://github.com/rocq-prover/rocq/issues/22947)). In

```coq
Inductive J@{u} : Type@{u+1} := bar : Type@{u} -> list J -> J.
```

`J` is an argument of `list`, and arguments of inductives are compared by
conversion, so `list J@{u} <= list J@{v}` needs `u = v`. Nothing else forces
the invariance.

If `list` had a covariant parameter, `list A <= list B` whenever `A <= B`,
the nested occurrence would be in a cumulative position.
`list J@{u} <= list J@{v}` would then reduce to `J@{u} <= J@{v}`, the
assumption already used for direct recursive occurrences, and `J` could stay
`+u`. The reduct of the #22947 example, `l0 : list J@{u}` at
`list J@{v}`, would then be well-typed.

In Rocq this would take:

1. a variance for each parameter, stored with `mind_variance` and inferred at
   declaration time. Its condition is the same as for universe covariance:
   - each constructor argument type at `A` is `<=` the same type at `B`;
   - the parameter occurs neither in the indices nor in the types of later
     parameters;
   - it does not occur in conversion positions (e.g. `eq A x y`, or an
     invariant parameter of another inductive).

   Only parameters used as types benefit: cumulativity does not go under
   lambdas, so a parameter `F : Type -> Type` used as `F x` is in effect
   invariant;
2. conversion of applied inductives that compares the arguments at covariant
   parameters at the ambient problem (`<=` or conversion), when the inductive
   is fully applied, as for universe variance, and the other arguments by
   conversion;
3. variance inference of the outer block that infers the arguments at
   covariant parameters as cumulative. In `list J` the occurrence of `J` is
   then cumulative, and only occurrences in genuine conversion positions make
   the universes invariant;
4. no change to positivity. Rocq checks nesting by instantiating the
   constructors of the nested inductive with the argument, not through a
   declared polarity.

The proof obligation is subject reduction for a match whose discriminee was
coerced along `list A <= list B`. A branch expecting `x : B` receives
`x : A`, which the condition of item 1 makes sound, by the same argument as
for universe covariance.

MetaRocq should reflect this in the same way:
- the parameter variance in `mutual_inductive_body`;
- the comparison of arguments of applied inductives at covariant parameters
  in `eq_term_upto_univ`, by a variance lookup as in `cmp_global_instance`;
- the same check on declarations.

`nested_variance_ok` would then reject covariance only for nestings through
invariant parameters. The strictly positive uniform parameters used for
nesting (the flags of `nestable`) are close to this condition, but strict
positivity is a property of positivity, not of variance. The variance should
be a separate property, inferred as in Rocq.

Both sides fail to see the bug for the same reason: in the variance check,
recursive occurrences are `Rel`s, which carry no universe instance. Under
covariant parameters, nested `Rel`s would be treated like direct ones,
related at `u <= v`.
