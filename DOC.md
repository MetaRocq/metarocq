# Documentation for MetaRocq users and developers

## Branches and compatibility

**tl;dr** You should do your PRs against [9.1](https://github.com/MetaRocq/metarocq/tree/9.1).

Rocq's kernel API is not stable yet, and changes there are reflected in MetaRocq's reified structures,
so we do not ensure any compatibility from version to version. There is one branch for each Rocq version.

The *main branch* or *current branch* is the one which appers when you go on
[https://github.com/MetaRocq/metarocq](https://github.com/MetaRocq/metarocq).
Currently (unless you are reading the README of an outdated branch),
it is the [9.1](https://github.com/MetaRocq/metarocq/tree/9.1).
You should use it both for usage of MetaRocq and development of MetaRocq.

The [main](https://github.com/MetaRocq/metarocq/tree/main) branch is following Rocq's master
branch and gets regular updates from the the main development branch which follows the latest
stable release of Rocq.

<!-- The branch ... -->
<!-- gets backports from `coq-8.11` when possible. Both `coq-8.11` and `coq-8.10` have associated -->
<!-- "alpha"-quality `opam` packages. -->

## Program and Equations

MetaRocq relies on `Program` and `Equations` plugins, however try to avoid `Program` as it
inserts some JMeq and UIP axioms silently, whereas we try to keep the development axiom-free.
You can use `Equations` to do some dependent induction (`dependent induction`,
`dependent destruction`, `depelim`). You may need to add:
```
From Equations.Prop Require Import DepElim.
```

## ident vs. qualid. vs kername

MetaRocq uses three types convertible to `string` which have a different intended meaning:

- `ident` is the type of identifiers, they should not contains any dot.
  E.g. `nat`

- `qualid` is the type of partially qualified names.
  E.g. `Datatypes.nat`

- `kername` is a structured type of fully qualified names.
  E.g. `Stdlib.Init.Datatypes.nat`

Quoting always produce fully qualified names. On the converse, unquoting allow to
have only partially qualified names and rely on Rocq to resolve them. The commands
of the TemplateMonad also allow partially qualified names.

## Hint databases

The development uses three main hint databases:

- The "len" databases which gathers all relevant length lemmas (mainly list length lemmas
  relevant to the operations). This database is large (> 100 lemmas) for a given theory
  (PCUIC or Template-Rocq) and it is advisable to not mix together both databases,
  as autorewrite would become very slow.
  BEWARE: If working in the PCUIC theory, do not require anything besides the BasicAst and utils modules from the Template-Rocq module.
- The "pcuic" rewrite and auto database gathers lemmas helping solving side-conditions
  of typing judgements.

## Options


`Set / Unset MetaRocq Strict Unquote Universe Mode`. When this mode is on,
the unquoting of a universe level fails if this level does not exists.
Otherwise the level is added to the current context. It is on by default.

There is also an "opaque" universe `fresh_universe` which is unquoted to
a fresh level when `MetaRocq Strict Unquote Universe Mode` is off.

`Set / Unset MetaRocq Quotation Sharing`. When this option is on, quoting
caches the quoted value of each kernel subterm by physical equality, so a
shared kernel subterm is usually quoted once and gives one shared quoted value.
A term quoted under an evar map that is not empty does not use the cache.
A recursive quotation quotes the body and the type of each constant it reaches
under an empty evar map, so these quotations use the cache.
Large proof objects share many subterms, and without the cache their quoted
terms can be exponentially larger than the kernel terms, so the cache saves
much time and memory on them. On small terms, the cache costs some time.
When this option is off, quoting builds a new quoted node for each kernel node
it visits.
It is off by default.

`Set / Unset MetaRocq Quotation Sharing Strings`. When this option is on,
names are quoted once and shared: strings and identifiers, names and binder
annotations, directory and module paths, kernel names and universe levels are
quoted through tables that keep all their entries, so equal names give one
shared quoted value, in all quotations, whatever the option
`MetaRocq Quotation Sharing`. When it is off, each occurrence of a name is
quoted again.
It is on by default.



## Contribution guidelines

- Please use as many bullets as possible.
  You even can be forced to do so with `Set Default Goal Selector "!".`

- Please use as few as possible generated names and name hypothesis in `intros`
  and `destruct`. It is more difficult for `induction` and above all for
  `inversion`.



## Dependency graph between files

Generated on 2022/07/01, sources [there](https://github.com/MetaRocq/metarocq/tree/9.1/dependency-graph).

<center>
<img src="https://raw.githubusercontent.com/MetaRocq/metarocq.github.io/master/assets/depgraph-2022-07-01.png"
	 alt="Dependency graph" width="700px" display="inline"/>
</center>



## MetaDocumentation (documentation about documentation)

The file `README.md` in https://github.com/MetaRocq/metarocq.github.io is supposed to be synchronized with
`README.md` in [https://github.com/MetaRocq/metarocq/](https://github.com/MetaRocq/metarocq/).

That's why we can't use relative links and have to use absolute ones.
E.g. [INSTALL.md](https://github.com/MetaRocq/metarocq/tree/9.1/INSTALL.md) and not [INSTALL.md](INSTALL.md).

Thus, when switching to a new default branch, we have to search and replace the old branch with the new one.
