# Case instances compared by variance

Since commit `fb03db4fe`, PCUIC compares the universe instances of pattern
matchings (`puinst`) with the variance of the matched inductive type, as
Rocq's kernel does: `eq_Case`, `cumul_Case` and `ws_cumul_pb_predicate` use

```coq
cmp_global_instance Σ cmp Conv (IndRef ci.(ci_ind)) (case_napp ci p)
```

with `case_napp ci p := ci_npar + #|pcontext|`.

This breaks several *untyped* lemmas: they are false as stated. This note
records the counterexample, explains how Rocq avoids the problem, and lists
the possible designs.

## The counterexample

Take a cumulative inductive type with an irrelevant universe, and two
matches that differ only in their case instance. Their stored branch context
has a let-binding whose body mentions that universe:

```coq
Cumulative Inductive I@{*i} : Set := C : I.    (* i irrelevant *)

t  := match C with@{u}  | C (x := Type@{i}) => x end
t' := match C with@{u'} | C (x := Type@{i}) => x end
```

![Counterexample to red1_eq_term_upto_univ_l](casesvariance.svg)

- `t` and `t'` are related by `eq_term`. Position `i` is irrelevant, so the
  instances `u` and `u'` are unconstrained.
- Iota reduction expands the let-bindings of the stored branch context,
  instantiated at the case instance (`inst_case_branch_context p br`). So
  `t` reduces to `Type@{u}` and `t'` to `Type@{u'}`.
- `Type@{u}` and `Type@{u'}` are related by `eq_term` only if `u = u'`:
  sorts are compared directly, not through the variance.

`red1_eq_term_upto_univ_l` states that if `t ≡ t'` and `t → v`, then
`t' → v'` for some `v' ≡ v`. The only reduct of `t'` that could match is
`Type@{u'}`, so the square cannot be closed when `u ≠ u'`.

### ExpandLets fails without any reduction

`trans_branch` (`PCUICExpandLets.v`) replaces each branch body by
`expand_lets (bcontext@[puinst]) bbody`. The translations of `t` and `t'`
already differ:

```coq
trans t  = match C with@{u}  | C => Type@{u}  end
trans t' = match C with@{u'} | C => Type@{u'} end    (* not eq_term *)
```

so `trans_eq_term_upto_univ` (`t ≡ t'` implies `trans t ≡ trans t'`) is false.

### This declaration was a real Rocq bug

As a *declaration*, `C : let x := Type@{i} in I` with `i` irrelevant is
exactly Rocq's critical bug
[#22383](https://github.com/rocq-prover/rocq/issues/22383). Up to V9.2.0,
`inferCumulativity` zeta-reduced the let-ins of constructor types away
(`whd_decompose_prod`) and never inferred their bodies. A match can bind
such a let, so this proves `False`: see `test-suite/bugs/bug_22383.v`,
whose `token@{*u v | u < v} := make_token (ghost : Type@{v} := Type@{u})`
is the counterexample above.

| Version | `I1@{*i j \| i < j} : Set := C1 : let x : Type@{j} := Type@{i} in I1` |
| --- | --- |
| Rocq 9.1.1 | accepted, `i` irrelevant (the bug) |
| Rocq 9.3.0 | rejected: `expected * but cannot be less restrictive than =` |

MetaRocq's specification rejects this declaration:
`cstr_respects_variance` compares the argument contexts with
`cumul_ctx_rel`, which requires let-bodies to be convertible and let types
to be cumulative (`all_decls_alpha_vdef` in `EnvironmentTyping.v`), and
`Type@{u}` and `Type@{u'}` are not convertible. This is the rule Rocq
reached only with #22681. The counterexample is therefore not
well-typed in PCUIC; it breaks only the untyped lemmas.

## Well-typed terms: convertible, not syntactically equal

Typing (`conv_pctx`, `case_branch_typing`) forces the stored contexts to be
the declaration's, up to names. The declaration must respect its variance.
Even with the fixes, an irrelevant universe can still occur *syntactically*
in a let-body: `inferCumulativity.ml` infers a let-body at `CONV`, but
`infer_fterm` puts the term in weak head normal form first (`whd_stack`), so
an occurrence in a part that reduces away is not recorded. Rocq 9.3.0
accepts:

```coq
Polymorphic Cumulative Inductive I2@{*i} : Set :=
  C2 : let x := (fun _ : Type@{i} => nat) Set in I2.
```

The iota reducts at `u` and `u'` are then

```coq
(fun _ : Type@{u}  => nat) Set
(fun _ : Type@{u'} => nat) Set
```

They are not `eq_term` (the binder types differ), but both reduce to `nat`.
The typed statements hold up to conversion; only the syntactic ones fail.

## How Rocq's kernel does it

These references are to the kernel before the "Algebraic Universes and
Variances" branch, which includes all the fixes below.

1. **Branches store only binder names.** A branch is
   `pcase_branch = binder_annot array * constr` (`constr.mli`), so a term
   cannot carry its own let-bodies.
2. **Conversion compares case instances by variance.** In `conversion.ml`,
   the `Zlcase` case calls `convert_instances_cumul CONV variances u1 u2`.
3. **Each side's let-bodies are instantiated at its own instance.**
   `convert_branches` takes the let-bodies from the declaration
   (`mind_nf_lc`). `inductive_subst mib u1 pms1` and
   `inductive_subst mib u2 pms2` (`cClosure.ml`) turn them into closures
   under `u1` and `u2`. The bodies are then compared by conversion, so the
   lets are unfolded lazily. Until V9.2.0 these closures used the instance
   before substitution by the environment (critical bug
   [#22391](https://github.com/rocq-prover/rocq/issues/22391), fixed by
   [#22393](https://github.com/rocq-prover/rocq/pull/22393) with
   `CClosure.usubst_instance`).
4. **Syntactic equality is strict.** `eq_constr_univs` and
   `leq_constr_univs` (`constr.ml`) compare case instances with
   `UGraph.check_eq_instances`. Variance enters only through conversion.

Rocq 9.3.0 shows the difference between the two variances. Take
`y : I2@{u}` and compare `match y with C2 x => x end`, which uses the let,
with the same match on `(y : I2@{v})`:

- with `I2@{*i}` (irrelevant), `reflexivity` proves them equal with no
  constraint between `u` and `v`;
- with `I2@{=i}` (invariant), it adds `u = v`.

Rocq's rule is sound because of a *typed* invariant: the let-bodies come
from a checked declaration and are convertible at any two related instances.
Their reducts are convertible, not syntactically equal. PCUIC's conversion
metatheory relies on untyped confluence, which cannot use that invariant.

### Related critical bugs (all fixed in V9.2.1)

| Issue | Fix | Bug |
| --- | --- | --- |
| [#22383](https://github.com/rocq-prover/rocq/issues/22383) | [#22385](https://github.com/rocq-prover/rocq/pull/22385) (also V9.3) | let-bodies of constructor types not inferred at all (since V8.6) |
| [#22391](https://github.com/rocq-prover/rocq/issues/22391) | [#22393](https://github.com/rocq-prover/rocq/pull/22393) (also V9.3) | stuck-case conversion rebuilt the lets with an unsubstituted instance (since V8.17) |
| [#22675](https://github.com/rocq-prover/rocq/issues/22675) | [#22681](https://github.com/rocq-prover/rocq/pull/22681) (also V9.3.1, V9.4) | let-in *types* not inferred, so a body using an instance of a fully applied constructor could be irrelevant (introduced by #22385) |

After #22681 the let-in type is inferred at `CUMUL` and the body at `CONV`.
None of these fixes changes the inference on reduced forms, so `I2` above
is still accepted.

## Which instance instantiates the let-bodies?

The let-bodies of a branch context mention the inductive's bound universe
variables (`lvar`), so iota reduction must instantiate them at *some*
instance. Avoiding the case instance does not help.

### The constructor's instance, as Rocq's iota does

Rocq's iota (`get_branch`, `cClosure.ml`) takes `((ind, c), u)` from the
scrutinee: it instantiates the declaration's let-bodies at the
*constructor's* instance. The case instance plays no role in iota; it only
matters when converting stuck matches (`convert_branches`).

If PCUIC's `iota_red` did the same, comparing case instances by variance
would be harmless for iota. But PCUIC, like Rocq, compares the instances of
fully applied constructors as `AllIrrelevant`
([PCUICEquality.v](pcuic/theories/PCUICEquality.v#L62): "always compared at
the same supertype"). The counterexample comes back with the instance moved
onto the constructor, and equal case instances:

```coq
t  := match C@{u}  with@{w} | C (x := Type@{i}) => x end   (* ⇝ Type@{u}  *)
t' := match C@{u'} with@{w} | C (x := Type@{i}) => x end   (* ⇝ Type@{u'} *)
```

`C@{u} ≡ C@{u'}` because fully applied constructors are compared as
`AllIrrelevant`, so `t ≡ t'`, but the reducts differ. This breaks
`red1_eq_term_upto_univ_l` even with strict case instances. PCUIC is safe
today only because `iota_red`
([PCUICCases.v](pcuic/theories/Syntax/PCUICCases.v#L83)) ignores the
constructor's instance and uses `p.(puinst)`.

It is also worse than the current situation. Every universe of a fully
applied constructor is free, so the let-bodies could mention no universe of
the inductive at all, not just the irrelevant ones. In Rocq this is the
mechanism of [#22675](https://github.com/rocq-prover/rocq/issues/22675). Its
soundness rests on typing: both constructors are typed at the same `I@{v}`,
which forces the invariant positions to be equal. Since #22681 the let-bodies
are inferred at `CONV` and their types at `CUMUL`.

### Contexts stored already instantiated

The term could instead store its branch contexts already instantiated, so
that iota substitutes nothing. Stored contexts are compared by
`eq_context_upto_names`, i.e. syntactically
([PCUICEquality.v](pcuic/theories/PCUICEquality.v#L395)). The instance would
then appear in the term's own contexts, `t` and `t'` would no longer be
`eq_term`, and relaxing `puinst` would buy nothing.

### What suffices: a condition on the let-bodies

Substituting two related instances gives `eq_term`-related results exactly
when the let-bodies do not mention the positions where the instances may
differ. At `Conv` those are the irrelevant positions of the case instance.
That is the second design below, and it works with the case instance, as
PCUIC does now. With the constructor's instance it would have to exclude
every universe of the inductive.

## Possible designs

| Design | Relation to Rocq | Cost |
| --- | --- | --- |
| **Strict instances** (revert `fb03db4fe`) | Sound but incomplete: rejects Rocq conversions between stuck matches whose instances differ at irrelevant positions | None; this is the old status quo |
| **Variance only for universes absent from the let-bodies** of the stored predicate and branch contexts | Matches Rocq, except for declarations whose let-bodies mention an irrelevant universe only in a part that reduces away | Decidable and syntactic; confluence should go through |
| **Typed transitivity of `ws_cumul_pb`** (see `typed-equality.md`) | Matches Rocq's full rule | Deep refactor of the conversion metatheory |

Keeping the variance in conversion while making the syntactic `eq_Case`
strict is not possible as such. `ws_cumul_pb` is `compare_term` plus `red1`
steps, so it inherits the comparison of `eq_term`. A variance-only
`cumul_Case` in the specification would then break the equivalence between
`cumulSpec` and `ws_cumul_pb`.

Making iota use the declaration's contexts instead of the stored ones is not
enough by itself: the reducts would still differ syntactically.

## Implemented design

The second design is implemented in a form that is easier to state and to
check than an occurrence condition. `eq_Case` keeps the variance on
`puinst`, and gains one premise, `eq_case_ctxs`: the stored contexts,
instantiated at the two case instances, are related by `eq_context_upto`.

```coq
eq_context_gen cmp_term Conv (pcontext p)@[puinst p] (pcontext p')@[puinst p']
× All2 (fun br br' => eq_context_gen cmp_term Conv
          (bcontext br)@[puinst p] (bcontext br')@[puinst p']) brs brs'
```

- It is exactly what the proofs need: every failing subgoal was a relation
  between these instantiated contexts.
- It accepts the binder for the matched value, whose type `I@{u} pars
  indices` mentions every universe of `I`: that is a fully applied
  inductive, compared by the variance.
- When the instances are related at every position, it follows from
  `eq_context_upto_names_subst_instance`.
- The remaining gap with Rocq is the one shown by `I2`: stuck matches
  whose contexts mention an irrelevant universe only in a part that reduces
  away. Rocq converts them; MetaRocq requires equal universes there.
  `test-suite/case_variance.v` records both behaviours.

The premise is threaded through the specification (`cumul_Case`),
`ws_cumul_pb`, the ExpandLets translation and both translations between
Template and PCUIC.

### Template

Template matches store only binder names, as in Rocq, so the premise is
stated on the declaration's contexts, which Rocq's kernel uses too. In
[TermEquality.v](template-rocq/theories/TermEquality.v), `eq_Case` relates
the case instances by `eq_case_univs`, which has two constructors:

- `eq_case_strict`: the instances are related at every position, as
  before;
- `eq_case_variance`: the instances are related by the variance of the
  inductive, and the declaration's predicate and branch contexts
  (`ind_predicate_context`, `cstr_branch_context`), instantiated at the
  two instances, are related by `eq_ctx_gen`.

The declaration's contexts are not subterms of the match, so proofs about
`eq_term_upto_univ_napp` that need induction hypotheses for them go by
induction on derivations, with the nested principle
`eq_term_upto_univ_napp_ind_gen`. The strict constructor keeps
reflexivity provable by induction on terms, without assuming that the
environment is well formed: in an ill-formed environment, the contexts of
a declaration may contain matches on the same inductive.

The translations:

- TemplateToPCUIC builds the PCUIC stored contexts from the declaration,
  so both constructors give `eq_case_ctxs` directly. The proof uses
  well-formedness of the declaration's contexts, from `Typing.wf`.
- PCUICToTemplate always produces `eq_case_variance`. It needs the stored
  contexts of each match to be the declaration's, up to names. That holds
  for well-typed terms: `stored_ctxs_ok`
  ([PCUICStoredContexts.v](template-pcuic/theories/PCUICStoredContexts.v))
  checks it for every match, including the ones in stored contexts, and
  `typing_stored_ctxs_ok` proves it from typing. The cumulativity used in
  the translation of typing derivations (`wt_cumul`) now records it for
  the compared types.

In the safe checker:

- the boolean equality compares the instantiated contexts with
  `eqb_term_upto_univ_napp_inst`, which compares `t@[u1]` with `t'@[u2]`
  by recursion on the uninstantiated terms;
- its reflection lemma assumes `case_ctxs_valid`: the universes of the
  instantiated stored contexts are valid. Well-typed terms satisfy it
  (`typing_case_ctxs_valid`);
- conversion of stuck matches checks the contexts after the inductive, and
  reports `CaseContextsNotRelated` when they are not related.

## Status of the affected lemmas

- `red1_eq_term_upto_univ_l`
  ([PCUICConfluence.v](pcuic/theories/PCUICConfluence.v)): proved.
- `trans_eq_term_upto_univ`
  ([PCUICExpandLetsCorrectness.v](pcuic/theories/PCUICExpandLetsCorrectness.v)):
  proved.
- `inst_case_ws_cumul_ctx_pb_global`
  ([PCUICConvCumInversion.v](pcuic/theories/PCUICConvCumInversion.v)):
  proved, from the instantiated-context relation; no antisymmetry needed.
- `trans_eq_term_upto_univ`
  ([TemplateToPCUICCorrectness.v](template-pcuic/theories/TemplateToPCUICCorrectness.v)):
  proved, by induction on Template derivations.
- `trans_eq_term_upto_univ`
  ([PCUICToTemplateCorrectness.v](template-pcuic/theories/PCUICToTemplateCorrectness.v)):
  proved, for terms satisfying `stored_ctxs_ok`.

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
invariant parameters. The `usp` polarity used for nesting
(`pol_arg`/`pol_pars`) is close to this condition but is a positivity
property. The variance should be a separate property, inferred as in Rocq.

Both sides fail to see the bug for the same reason: in the variance check,
recursive occurrences are `Rel`s, which carry no universe instance. Under
covariant parameters, nested `Rel`s would be treated like direct ones,
related at `u <= v`.
