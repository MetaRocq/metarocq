From MetaRocq.Common Require Import Universes.
From MetaRocq.Quotation.ToTemplate Require Import Init.
From MetaRocq.Quotation.ToTemplate.QuotationOf.Stdlib.Structures Require Import Orders.Sig OrdersAlt.Sig.
Import List.ListNotations.
Local Open Scope list_scope.

(* UGlobal.t is a record, not a definition, so qUGlobal is not ascribed
   QuotationOfOrderedType UGlobal (nothing uses it as a functor argument). *)
Module qUGlobal.
  MetaRocq Run (tmMakeQuotationOfModuleWorkAroundRocqBug17303 everything (*None*) "UGlobal").
End qUGlobal.
