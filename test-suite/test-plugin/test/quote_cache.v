From MetaRocq.TestPlugin Require Import Loader.

(* With the option [MetaRocq Quotation Sharing] on, the quoter caches the
   quoted value of each kernel subterm by physical equality. The commands
   build their kernel terms in OCaml and fail with an error if the cache
   contract does not hold. *)

(* The commands below check the cache, so this file turns the option on,
   whatever its default is. *)
Set MetaRocq Quotation Sharing.

(* A term with 2^60 tree nodes and 61 distinct nodes. Without sharing, its
   repeated leaf is quoted twice, and the command fails at once. *)
MetaRocq Test Quotation Sharing.

(* More distinct subterms than the cache keeps, so the table resizes and
   evicts. Quotations through one cache and through a fresh one are equal. *)
MetaRocq Test Quotation Cache.

(* Deep telescopes whose levels differ only in their binder names must not
   share one cache slot. *)
MetaRocq Test Quotation Telescopes.

(* The universe instance of a template polymorphic inductive type depends on
   the local context, so it is not shared between contexts. *)
MetaRocq Test Quotation Template.

(* With the option off, the quoter keeps no cache, so
   [MetaRocq Test Quotation Sharing] quotes its repeated leaf twice. The
   command fails at the second quotation of the leaf, before the unshared
   quotation can allocate much. *)
Unset MetaRocq Quotation Sharing.
Fail MetaRocq Test Quotation Sharing.

(* With the option [MetaRocq Quotation Sharing Strings] on, which is its
   default, equal names are quoted once and shared, by the constr quoter and
   by the extractable one, also when the kernel terms around them are not
   shared, and whatever the option [MetaRocq Quotation Sharing]. *)
MetaRocq Test Quotation Names.
Set MetaRocq Quotation Sharing.
MetaRocq Test Quotation Names.

(* With the option off, names are quoted again at each occurrence. *)
Unset MetaRocq Quotation Sharing Strings.
MetaRocq Test Quotation Names.
Set MetaRocq Quotation Sharing Strings.
Unset MetaRocq Quotation Sharing.
