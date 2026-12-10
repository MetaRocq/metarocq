open Names
open Entries
open Declarations
open Pp

open Tm_util
open Reification

let inductive_sort mip = mip.mind_sort

let cast_prop = ref (false)

(* whether Set Template Cast Propositions is on, as needed for erasure in Certicoq *)
let is_cast_prop () = !cast_prop

(* The boolean option [key], with default [value]. The template plugin and
   the extractable plugin each compile a copy of this file. The copy that
   loads first declares the option and the other copy reads the same option,
   so one Set or Unset applies to both copies. *)
let bool_option key value =
  let open Goptions in
  match get_option_value key with
  | Some get -> fun () ->
      begin match get () with
      | BoolValue b -> b
      | _ -> assert false
      end
  | None ->
    match declare_bool_option_and_ref ~key ~value () with { get } -> get

(* Whether [quote_term_remember] caches the quoted values of subterms. *)
let quote_sharing = bool_option ["MetaRocq"; "Quotation"; "Sharing"] false

(* Whether the quoters share the quoted values of names ([NameTable]). *)
let quote_sharing_strings =
  bool_option ["MetaRocq"; "Quotation"; "Sharing"; "Strings"] true

(* Tables of quoted names, for the quoters: with the option
   [MetaRocq Quotation Sharing Strings] on (the default),
   [share table quote x] quotes each name [x] once and returns the same
   quoted value for all the names equal to [x], so equal names are quoted to
   physically equal values. Unlike the cache of subterms ([QuoteCache]
   below), a table keeps all its entries: while the option is on, a name is
   never quoted twice. The tables are global, so they also share the names
   of different quotations. With the option off, they are neither read nor
   filled. *)
module NameTable (H : Hashtbl.HashedType) : sig
  type 'v t
  val create : unit -> 'v t
  val share : 'v t -> (H.t -> 'v) -> H.t -> 'v
end = struct
  module T = Hashtbl.Make (H)
  type 'v t = 'v T.t
  let create () = T.create 1024
  let share table quote x =
    if not (quote_sharing_strings ()) then quote x
    else match T.find_opt table x with
      | Some v -> v
      | None -> let v = quote x in T.add table x v; v
end

module StringTable = NameTable (struct
    type t = string
    let equal = String.equal
    let hash = Hashtbl.hash
  end)
module NameTbl = NameTable (Names.Name)
module AnameTable = NameTable (struct
    type t = Names.Name.t Constr.binder_annot
    let equal = Context.eq_annot Names.Name.equal Sorts.relevance_equal
    let hash = Context.hash_annot Names.Name.hash
  end)
module DirPathTable = NameTable (Names.DirPath)
module ModPathTable = NameTable (Names.ModPath)
module KerNameTable = NameTable (Names.KerName)
module LevelTable = NameTable (Univ.Level)

let metarocq_cat = match CWarnings.get_category "metarocq" with
  | There c -> c
  | OtherType -> assert false
  | NotThere -> CWarnings.create_category ~name:"metarocq" ()

let make_warning_if_not_exist w =
  match CWarnings.get_warning w with
  | There w -> w
  | OtherType -> assert false (* used as category *)
  | NotThere -> CWarnings.create_warning ~name:w ~from:[metarocq_cat] ()

let warn_primitive_turned_into_axiom =
  CWarnings.create_in (make_warning_if_not_exist "primitive-turned-into-axiom")
          Pp.(fun prim -> str "Quoting primitive " ++ str prim ++ str " into an axiom.")

let warn_symbol_turned_into_axiom =
  CWarnings.create_in (make_warning_if_not_exist "symbol-turned-into-axiom")
          Pp.(fun prim -> str "Quoting symbol " ++ str prim ++ str " into an axiom.")
let warn_ignoring_private_polymorphic_universes =
  CWarnings.create_in (make_warning_if_not_exist "private-polymorphic-universes-ignored")
          Pp.(fun () -> str "Ignoring private polymorphic universes.")

let toDecl (old: Name.t Constr.binder_annot * ((Constr.constr) option) * Constr.constr) : Constr.rel_declaration =
  let (name,value,typ) = old in
  match value with
  | Some value -> Context.Rel.Declaration.LocalDef (name,value,typ)
  | None -> Context.Rel.Declaration.LocalAssum (name,typ)

let getType env (t:Constr.t) : Constr.t =
    EConstr.to_constr Evd.empty (Retyping.get_type_of env Evd.empty (EConstr.of_constr t))

let hnf_type env ty =
  let rec hnf_type continue ty =
    match Constr.kind ty with
      Constr.Prod (n,t,b) -> Constr.mkProd (n,t,hnf_type true b)
    | Constr.LetIn _
      | Constr.Cast _
      | Constr.App _ when continue ->
       hnf_type false (Reduction.whd_all env ty)
    | _ -> ty
  in
  hnf_type true ty



module type BaseQuoter =
sig
  include Reification

  val mkRel : quoted_int -> t
  val mkVar : quoted_ident -> t
  val mkEvar : quoted_int -> t array -> t
  val mkUniv : quoted_univ -> t
  val mkCast : t -> quoted_cast_kind -> t -> t
  val mkProd : quoted_aname -> t -> t -> t
  val mkLambda : quoted_aname -> t -> t -> t
  val mkLetIn : quoted_aname -> t -> t -> t -> t
  val mkApp : t -> t array -> t
  val mkConst : quoted_kernel_name -> quoted_univ_instance -> t
  val mkInd : quoted_inductive -> quoted_univ_instance -> t
  val mkConstruct : quoted_inductive * quoted_int -> quoted_univ_instance -> t
  val mkCase : (quoted_inductive * quoted_int * quoted_relevance) ->
    (quoted_univ_instance * t array * quoted_aname array * t) -> (* predicate: instance, params, binder names, return type *)
     t -> (quoted_aname array * t) list (* branches *) -> t
  val mkProj : quoted_proj -> t -> t
  val mkFix : (quoted_int array * quoted_int) * (quoted_aname array * t array * t array) -> t
  val mkCoFix : (quoted_int array * quoted_int) * (quoted_aname array * t array * t array) -> t
  val mkInt : quoted_int63 -> t
  val mkFloat : quoted_float64 -> t
  val mkString : quoted_pstring -> t
  val mkArray : quoted_ulvl -> t array -> default:t -> ty:t -> t

  val mkBindAnn : quoted_name -> quoted_relevance -> quoted_aname
  val mkName : quoted_ident -> quoted_name
  val mkAnon : unit -> quoted_name

  val quote_ident : Id.t -> quoted_ident
  val quote_name : Name.t -> quoted_name
  val quote_aname : Name.t Constr.binder_annot -> quoted_aname
  val quote_relevance : Sorts.relevance -> quoted_relevance
  val quote_int : int -> quoted_int
  val quote_bool : bool -> quoted_bool
  val quote_univ : Sorts.t -> quoted_univ
  val quote_sort_quality_or_set : UnivGen.QualityOrSet.t -> quoted_sort_quality_or_set
  val quote_cast_kind : Constr.cast_kind -> quoted_cast_kind
  val quote_kn : KerName.t -> quoted_kernel_name
  val quote_inductive : quoted_kernel_name * quoted_int -> quoted_inductive
  val quote_proj : quoted_inductive -> quoted_int -> quoted_int -> quoted_proj

  (* Primitive objects *)
  val quote_int63 : Uint63.t -> quoted_int63
  val quote_float64 : Float64.t -> quoted_float64
  val quote_pstring : Pstring.t -> quoted_pstring

  val quote_univ_constraint : Univ.univ_constraint -> quoted_univ_constraint
  val quote_univ_level : Univ.Level.t -> quoted_univ_level
  val quote_univ_instance : UVars.Instance.t -> quoted_univ_instance
  (* An instance of algebraic universes, e.g. inferred for a template
     polymorphic inductive type. *)
  val quote_universe_instance : Univ.Universe.t list -> quoted_univ_instance
  val quote_univ_constraints : Univ.Constraints.t -> quoted_univ_constraints
  val quote_univ_context : UVars.UContext.t -> quoted_univ_context
  val quote_univ_contextset : Univ.ContextSet.t -> quoted_univ_contextset
  val quote_variance : UVars.Variance.t -> quoted_variance
  val quote_abstract_univ_context : UVars.AbstractContext.t -> quoted_abstract_univ_context

  val mkMonomorphic_entry : quoted_univ_contextset -> quoted_ulvls_entry
  val mkPolymorphic_entry : quoted_univ_context -> quoted_ulvls_entry

  val mkMonomorphic_ctx : unit -> quoted_ulvls_decl
  val mkPolymorphic_ctx : quoted_abstract_univ_context -> quoted_ulvls_decl

  val quote_mind_finiteness : Declarations.recursivity_kind -> quoted_mind_finiteness
  val quote_mutual_inductive_entry :
    quoted_mind_finiteness * quoted_context (* params *) * quoted_ind_entry list *
    quoted_ulvls_entry * quoted_variance option list option ->
    quoted_mind_entry

  val quote_definition_entry : t option -> t -> quoted_ulvls_entry -> quoted_definition_entry
  val quote_parameter_entry : t -> quoted_ulvls_entry -> quoted_parameter_entry
  val quote_constant_entry : (quoted_definition_entry, quoted_parameter_entry) sum -> quoted_constant_entry

  (* val quote_entry : (quoted_constant_entry, quoted_mind_entry) sum option > quoted_entry *)

  val quote_context_decl : quoted_aname -> t option -> t -> quoted_context_decl
  val quote_context : quoted_context_decl list -> quoted_context

  val mk_one_inductive_body :
    quoted_ident *
    quoted_context (* ind indices context *) *
    quoted_univ (* ind sort *) *
    t (* ind type *) *
    quoted_sort_quality_or_set *
    (quoted_ident * quoted_context (* arguments context *) *
      t list (* indices in the conclusion *) *
      t (* constr type *) *
      quoted_int (* arity (w/o lets) *)) list *
    (quoted_ident * quoted_relevance *  t (* projection type *)) list *
    quoted_relevance ->
    quoted_one_inductive_body

  val mk_mutual_inductive_body :
    quoted_mind_finiteness
    -> quoted_int (* number of params (no lets) *)
    -> quoted_context (* parameters context with lets *)
    -> quoted_one_inductive_body list
    -> quoted_ulvls_decl
    -> quoted_variance list option
    -> quoted_mutual_inductive_body

  val mk_constant_body : t (* type *) -> t option (* body *) -> quoted_ulvls_decl -> quoted_relevance -> quoted_constant_body

  val mk_inductive_decl : quoted_mutual_inductive_body -> quoted_global_decl

  val mk_constant_decl : quoted_constant_body -> quoted_global_decl

  val empty_global_declarations : unit -> quoted_global_declarations
  val add_global_decl : quoted_kernel_name -> quoted_global_decl -> quoted_global_declarations -> quoted_global_declarations

  type pre_quoted_retroknowledge =
    { retro_int63 : quoted_kernel_name option;
      retro_float64 : quoted_kernel_name option;
      retro_string : quoted_kernel_name option;
      retro_array : quoted_kernel_name option }

  val quote_retroknowledge : pre_quoted_retroknowledge -> quoted_retroknowledge

  val mk_global_env : quoted_univ_contextset -> quoted_global_declarations -> quoted_retroknowledge -> quoted_global_env
  val mk_program : quoted_global_env -> t -> quoted_program

  val ulvl_of_level : quoted_univ_level -> quoted_ulvl
end



module Quoter (Q : BaseQuoter) =
struct

  let push_rel decl (in_prop, env) = (in_prop, Environ.push_rel decl env)
  let push_rel_context ctx (in_prop, env) = (in_prop, Environ.push_rel_context ctx env)

  let get_abstract_inductive_universes iu =
    match iu with
    | Declarations.Monomorphic -> UVars.UContext.empty
    | Polymorphic ctx -> UVars.AbstractContext.repr ctx

  let quote_ulvls_entry = function
    | Monomorphic_entry -> Q.mkMonomorphic_entry (Q.quote_univ_contextset Univ.ContextSet.empty)
    | Polymorphic_entry ctx -> Q.mkPolymorphic_entry (Q.quote_univ_context ctx)

  let get_template_instance mind = match mind.Declarations.mind_template with
  | None -> None
  | Some templ -> Some templ.template_defaults

  (* Template polymorphic inductive types are quoted as universe polymorphic
     inductive types over their template universes. Rocq stores their
     declaration abstracted over these universes already. MetaRocq has no sort
     qualities: the qualities of the template universes are left out (template
     parameters in [Prop] are then seen as in [Set]). *)
  let template_univ_context templ =
    let names = UVars.AbstractContext.names templ.template_context in
    let cstrs = UVars.UContext.constraints
        (UVars.AbstractContext.repr templ.template_context) in
    UVars.AbstractContext.make { names with UVars.quals = [||] } cstrs

  let template_nunivs templ =
    snd (UVars.AbstractContext.size templ.template_context)

  let template_default_instance templ =
    List.map Univ.Universe.make
      (Array.to_list (snd (UVars.Instance.to_array templ.template_defaults)))

  (* The parameters of a template polymorphic inductive type, abstracted over
     its template universes: Rocq stores them at the default universes, and
     the sorts of the template parameters, abstracted, separately (see
     [Inductive.instantiate_template_universes]). *)
  let template_params_ctxt templ mib =
    let open Context.Rel.Declaration in
    let rec aux accu ctx params =
      match ctx, params with
      | [], _ -> accu
      | (LocalDef _ as d) :: ctx, params -> aux (d :: accu) ctx params
      | LocalAssum (na, t) :: ctx, Some s :: params ->
        let decls, _ = Term.destArity t in
        aux (LocalAssum (na, Term.mkArity (decls, s)) :: accu) ctx params
      | d :: ctx, _ :: params -> aux (d :: accu) ctx params
      | d :: ctx, [] -> aux (d :: accu) ctx []
    in
    aux [] (List.rev mib.Declarations.mind_params_ctxt)
      templ.template_param_arguments

  (* The universe instance of an occurrence of the template polymorphic
     inductive type [mib] (or one of its constructors) applied to [args]: as
     Rocq does, the universes of the sorts of the arguments for its template
     parameters, inferred here by retyping, and its default universes for
     the missing ones. We fall back to the default universes if retyping
     fails. *)
  let template_instance env sigma templ mib args =
    let univ_of_sort = function
      | Sorts.Prop | Sorts.SProp | Sorts.Set ->
        Inductive.TemplateUniv Univ.Universe.type0
      | Sorts.Type u | Sorts.QSort (_, u) -> Inductive.TemplateUniv u
    in
    let param_univ arg ~default:_ =
      let argt = Retyping.get_type_of ~lax:true env sigma (EConstr.of_constr arg) in
      let _, s = Reductionops.dest_arity env sigma argt in
      univ_of_sort (EConstr.ESorts.kind sigma s)
    in
    try
      let _, _, (_, usubst) =
        Inductive.instantiate_template_universes mib (List.map param_univ args) in
      List.init (template_nunivs templ) (fun i -> Int.Map.find i usubst)
    with e when CErrors.noncritical e -> template_default_instance templ

  let quote_ulvls_decl decl templ =
    match decl, templ with
    | _, Some templ ->
      Q.mkPolymorphic_ctx (Q.quote_abstract_univ_context (template_univ_context templ))
    | Monomorphic, None -> Q.mkMonomorphic_ctx ()
    | Polymorphic ctx, None -> Q.mkPolymorphic_ctx (Q.quote_abstract_univ_context ctx)

  let quote_ugraph ?kept (g : UGraph.t) =
    let uctx = ugraph_contextset ?kept g in
    time (Pp.str"Quoting universe context")
    (fun uctx -> Q.quote_univ_contextset uctx) uctx

  (* MetaRocq's guard conditions expect, syntactically, an inductive type
     applied as the type of the recursive argument of a fixpoint, and a
     coinductive type applied as the return type of a cofixpoint. With
     [MetaRocq Quote Reduce Fix Types], these types are weak-head
     reduced (with the products before them), so that fixpoints on
     definitions of inductive types, e.g., are accepted. *)
  let whd_constr env sigma t =
    EConstr.to_constr sigma (Reductionops.whd_all env sigma t)

  let reduce_fix_type env sigma rarg ty =
    try
      let ctx, concl =
        Reductionops.whd_decompose_prod_n_assum env sigma (rarg + 1)
          (EConstr.of_constr ty) in
      match ctx with
      | Context.Rel.Declaration.LocalAssum (na, t) :: ctx' ->
        let env' = EConstr.push_rel_context ctx' env in
        let t = Reductionops.whd_all env' sigma t in
        let ctx = Context.Rel.Declaration.LocalAssum (na, t) :: ctx' in
        Term.it_mkProd_or_LetIn (EConstr.to_constr sigma concl)
          (EConstr.to_rel_context sigma ctx)
      | _ -> ty
    with Invalid_argument _ -> ty

  let reduce_cofix_type env sigma ty =
    let ctx, concl =
      Reductionops.whd_decompose_prod_decls env sigma (EConstr.of_constr ty) in
    let concl = whd_constr (EConstr.push_rel_context ctx env) sigma concl in
    Term.it_mkProd_or_LetIn concl (EConstr.to_rel_context sigma ctx)

  let quote_inductive' (ind, i) : Q.quoted_inductive =
    Q.quote_inductive (Q.quote_kn (Names.MutInd.canonical ind), Q.quote_int i)

  let quote_rel_decl quote_term acc env sigma = function
      | Context.Rel.Declaration.LocalAssum (na, t) ->
        let t', acc = quote_term acc env sigma t in
        (Q.quote_context_decl (Q.quote_aname na) None t', acc)
      | Context.Rel.Declaration.LocalDef (na, b, t) ->
        let b', acc = quote_term acc env sigma b in
        let t', acc = quote_term acc env sigma t in
        (Q.quote_context_decl (Q.quote_aname na) (Some b') t', acc)

  let quote_rel_context quote_term acc env sigma ctx =
      let decls, env, acc =
        List.fold_right (fun decl (ds, env, acc) ->
            let x, acc = quote_rel_decl quote_term acc env sigma decl in
            (x :: ds, push_rel decl env, acc))
          ctx ([],env,acc) in
      Q.quote_context decls, acc

  let quote_binder b =
    Q.quote_aname b

  let quote_name_annots nas =
    Array.map quote_binder nas

  let quote_terms quote_term acc env sigma ts =
    let acc, ts =
      CArray.fold_left_map (fun acc t -> let (x, acc) = quote_term acc env sigma t in acc, x) acc ts
    in ts, acc

  let cofixpoint_arities ts =
    let cofix_arity t =
      let ctx, _concl = Term.decompose_prod_decls t in
      Context.Rel.nhyps ctx
    in Array.map cofix_arity ts

  (* A hash of the top of a kernel term: at most [depth] levels deep, and at
     most the first two and last two elements of each array of children
     (application arguments, case parameters, fixpoint types and bodies, array
     elements). The binder names of products, abstractions and lets, universe
     instances and sorts are hashed in full. So the cost
     does not depend on the size of the term below [depth]. [Constr.hash]
     traverses the whole term, which is exponential in the depth of sharing on
     large proofs. *)
  let rec bounded_constr_hash depth trm =
    let open Hashset.Combine in
    let sub trm = if depth <= 1 then 0 else bounded_constr_hash (depth - 1) trm in
    let sub_array terms =
      let n = Array.length terms in
      let hash_at acc i = combine acc (sub (Array.unsafe_get terms i)) in
      if n <= 4 then CArray.fold_left_i (fun i acc _ -> hash_at acc i) n terms
      else hash_at (hash_at (hash_at (hash_at n 0) 1) (n - 2)) (n - 1)
    in
    match Constr.kind trm with
    | Constr.Rel i -> combinesmall 1 i
    | Constr.Var id -> combinesmall 2 (Id.hash id)
    | Constr.Sort s -> combinesmall 3 (Sorts.hash s)
    | Constr.Cast (c, _, t) -> combinesmall 4 (combine (sub c) (sub t))
    | Constr.Prod (n, t, b) -> combinesmall 5 (combine3 (Names.Name.hash (Context.binder_name n)) (sub t) (sub b))
    | Constr.Lambda (n, t, b) -> combinesmall 6 (combine3 (Names.Name.hash (Context.binder_name n)) (sub t) (sub b))
    | Constr.LetIn (n, v, t, b) -> combinesmall 7 (combine4 (Names.Name.hash (Context.binder_name n)) (sub v) (sub t) (sub b))
    | Constr.App (f, args) -> combinesmall 8 (combine (sub f) (sub_array args))
    | Constr.Const (c, u) -> combinesmall 9 (combine (Constant.CanOrd.hash c) (UVars.Instance.hash u))
    | Constr.Ind (ind, u) -> combinesmall 10 (combine (Ind.CanOrd.hash ind) (UVars.Instance.hash u))
    | Constr.Construct (c, u) -> combinesmall 11 (combine (Construct.CanOrd.hash c) (UVars.Instance.hash u))
    | Constr.Case (ci, _, pars, _, _, c, brs) ->
      combinesmall 12 (combine4 (Ind.CanOrd.hash ci.Constr.ci_ind) (sub_array pars) (Array.length brs) (sub c))
    | Constr.Fix ((_, i), (_, tys, bodies)) -> combinesmall 13 (combine3 i (sub_array tys) (sub_array bodies))
    | Constr.CoFix (i, (_, tys, bodies)) -> combinesmall 14 (combine3 i (sub_array tys) (sub_array bodies))
    | Constr.Proj (p, _, c) -> combinesmall 15 (combine (Projection.CanOrd.hash p) (sub c))
    | Constr.Evar (e, _) -> combinesmall 16 (Evar.hash e)
    | Constr.Meta n -> combinesmall 17 n
    | Constr.Int i -> combinesmall 18 (Uint63.hash i)
    | Constr.Float f -> combinesmall 19 (Float64.hash f)
    | Constr.String s -> combinesmall 20 (Pstring.hash s)
    | Constr.Array (_, elems, def, ty) -> combinesmall 21 (combine3 (sub_array elems) (sub def) (sub ty))

  (* A cache of the quoted values ['v] of kernel terms, by physical
     equality of the terms; see [quote_term_remember] for its use.

     The cache is direct-mapped: a slot holds one term and a collision
     evicts it, so a lookup is one probe whatever the hash quality. (In one
     short profile of an earlier version with a chained table, most samples
     were in bucket scans.) A miss computes the hash once, before it quotes
     the term, and the slot is taken from the hash when the entry is
     stored, because quoting the term can resize the table. The arrays
     start filled with the first entry, which is a valid entry in every
     slot, and double up to [max_size] as entries are added. *)
  module QuoteCache = struct
    type 'v t = {
      mutable keys : Constr.t array;
      mutable values : 'v array;
      mutable adds : int; (* Entries added since the last resize. *)
    }

    let initial_size = 1 lsl 10
    let max_size = 1 lsl 22

    let create () = { keys = [||]; values = [||]; adds = 0 }

    let hash trm = bounded_constr_hash 4 trm

    let slot keys hash = hash land (Array.length keys - 1)

    let find cache hash trm =
      let keys = cache.keys in
      if Array.length keys = 0 then None
      else
        let slot = slot keys hash in
        if Array.unsafe_get keys slot == trm
        then Some (Array.unsafe_get cache.values slot)
        else None

    let store keys values hash trm quoted =
      let slot = slot keys hash in
      Array.unsafe_set keys slot trm;
      Array.unsafe_set values slot quoted

    let resize cache trm quoted =
      let size = Array.length cache.keys in
      let keys = Array.make (2 * size) trm
      and values = Array.make (2 * size) quoted in
      Array.iteri (fun slot key ->
          store keys values (hash key) key (Array.unsafe_get cache.values slot))
        cache.keys;
      cache.keys <- keys;
      cache.values <- values;
      cache.adds <- 0

    let add cache hash trm quoted =
      let size = Array.length cache.keys in
      if size = 0 then begin
        cache.keys <- Array.make initial_size trm;
        cache.values <- Array.make initial_size quoted
      end else begin
        if cache.adds >= 2 * size && size < max_size then
          resize cache trm quoted;
        cache.adds <- cache.adds + 1;
        store cache.keys cache.values hash trm quoted
      end
  end

  let quote_term_remember
      (add_constant : KerName.t -> 'a -> 'a)
      (add_inductive : Names.inductive -> Declarations.mutual_inductive_body -> 'a -> 'a) =
    (* Incremented each time the quoted value of a subterm may depend on
       [env] (see the cache below): when the types of open arguments of
       a template polymorphic inductive type or constructor are inferred, and
       when the types of fixpoints are reduced. *)
    let env_dependent = ref 0 in
    let mark_env_dependent_if_open args =
      if not (List.for_all Vars.closed0 args) then incr env_dependent
    in
    (* The universe instance of an inductive type or constructor of [mib]
       applied to [args]. *)
    let quote_ind_instance env sigma mib pu args =
      match mib.Declarations.mind_template with
      | None -> Q.quote_univ_instance pu
      | Some templ ->
        mark_env_dependent_if_open args;
        Q.quote_universe_instance (template_instance (snd env) sigma templ mib args)
    in
    let quote_ind acc env sigma mind pu args =
      let mib = Environ.lookup_mind (fst mind) (snd env) in
      (Q.mkInd (quote_inductive' mind) (quote_ind_instance env sigma mib pu args),
       add_inductive mind mib acc)
    in
    let quote_construct acc env sigma (mind, c) pu args =
      let mib = Environ.lookup_mind (fst mind) (snd env) in
      (Q.mkConstruct (quote_inductive' mind, Q.quote_int (c - 1))
         (quote_ind_instance env sigma mib pu args),
       add_inductive mind mib acc)
    in
    (* An inductive type or constructor [f] of a template polymorphic
       inductive type applied to [args], which determine its universe instance
       (they include all its template parameters), but not to all its
       parameters and indices or constructor arguments, is eta-expanded to a
       full application: conversion only uses the (irrelevant) variances of
       the template universes for full applications. The types of the missing
       arguments are those of the type of the application, as inferred by
       Rocq. *)
    let template_eta_expand env sigma f args =
      let ind_nargs = match Constr.kind f with
        | Constr.Ind ((mind, i), _) ->
          let mib = Environ.lookup_mind mind (snd env) in
          Some (mib, mib.Declarations.mind_packets.(i).Declarations.mind_nrealargs)
        | Constr.Construct (((mind, i), c), _) ->
          let mib = Environ.lookup_mind mind (snd env) in
          Some (mib, mib.Declarations.mind_packets.(i).Declarations.mind_consnrealargs.(c - 1))
        | _ -> None
      in
      match ind_nargs with
      | None -> None
      | Some (mib, nargs) ->
        let npars = mib.Declarations.mind_nparams in
        let missing = npars + nargs - Array.length args in
        (* The number of parameters up to the last template one. *)
        let ntempl = match mib.Declarations.mind_template with
          | None -> None
          | Some templ ->
            let args = templ.Declarations.template_param_arguments in
            Some (fst (List.fold_left (fun (n, i) a ->
                ((if Option.has_some a then i + 1 else n), i + 1))
                (0, 0) args))
        in
        match ntempl with
        | None -> None
        | Some ntempl ->
        if Array.length args < ntempl || missing <= 0
        then None
        else
        let () = mark_env_dependent_if_open (Array.to_list args) in
        try
          let app = Constr.mkApp (f, args) in
          let ty = Retyping.get_type_of ~lax:true (snd env) sigma (EConstr.of_constr app) in
          let ctx, _ =
            Reductionops.whd_decompose_prod_n_assum (snd env) sigma missing ty in
          let ctx = EConstr.to_rel_context sigma ctx in
          let n = Context.Rel.length ctx in
          let body =
            Constr.mkApp (Vars.lift n app, Context.Rel.instance Constr.mkRel 0 ctx) in
          Some (Term.it_mkLambda_or_LetIn body ctx)
        with e when CErrors.noncritical e -> None
    in
    (* With the option [MetaRocq Quotation Sharing] on, [quote_term] caches
       the quoted value of each kernel subterm by physical equality (see
       [QuoteCache]). Kernel terms are hash-consed DAGs, and quoting them as
       trees duplicates every shared subterm: with the cache, a shared
       subterm that is still in the cache when it is met again is not quoted
       again, and its quoted value is shared. OCaml values are immutable, so
       sharing changes no value.

       A subterm is cached only if its quoted value depends only on the
       subterm and on [sigma]. [env] mostly only gives de Bruijn indices their
       meaning (the quoted syntax keeps the indices), and the global lookups
       do not depend on the local context. The exceptions increment
       [env_dependent]: the universe instance and eta-expansion of a template
       polymorphic inductive type or constructor applied to open arguments,
       which depend on the types of their free variables, and fixpoint types
       reduced with [MetaRocq Quote Reduce Fix Types], which can unfold
       let-bound variables. A subterm during whose quotation [env_dependent]
       changes is not cached, nor are the subterms around it. A hit does not
       change it, since only subterms that did not change it are cached.

       [sigma] only matters for [Evar] nodes. Quoting an [Evar] under an
       empty evar map raises, so every value computed under an empty evar map
       is evar-free and holds under any empty evar map; under a non-empty one
       the cache is bypassed.

       A hit skips the [add_constant]/[add_inductive] calls of the subterm,
       which its miss made on this same closure; so a caller whose callbacks
       count occurrences sees fewer calls than without the cache.

       [quote_term_remember] reads the option [MetaRocq Quotation Sharing]
       once, when it makes its closures, so the option has one value for all
       the quotations through these closures. *)
    let cache = QuoteCache.create () in
    let use_cache = quote_sharing () in
    let rec quote_term (acc : 'a) env sigma trm =
      if not use_cache || not (Evd.is_empty sigma) then
        quote_term_uncached acc env sigma trm
      else
        let hash = QuoteCache.hash trm in
        match QuoteCache.find cache hash trm with
        | Some quoted -> quoted, acc
        | None ->
          let before = !env_dependent in
          let quoted, acc = quote_term_uncached acc env sigma trm in
          if !env_dependent = before then QuoteCache.add cache hash trm quoted;
          quoted, acc
    and quote_term_uncached (acc : 'a) env sigma trm =
      let aux acc env trm =
      match Constr.kind trm with
      | Constr.Rel i -> (Q.mkRel (Q.quote_int (i - 1)), acc)
      | Constr.Var v -> (Q.mkVar (Q.quote_ident v), acc)
      | Constr.Evar (n,args) ->
        let args = Evd.expand_existential0 sigma (n, args) in
	      let (args',acc) = quote_terms quote_term acc env sigma (Array.of_list args) in
         (Q.mkEvar (Q.quote_int (Evar.repr n)) args', acc)
      | Constr.Sort s -> (Q.mkUniv (Q.quote_univ s), acc)
      | Constr.Cast (c,k,t) ->
              let (c',acc) = quote_term acc env sigma c in
              let (t',acc) = quote_term acc env sigma t in
        let k' = Q.quote_cast_kind k in
        (Q.mkCast c' k' t', acc)

      | Constr.Prod (n,t,b) ->
              let (t',acc) = quote_term acc env sigma t in
        let env = push_rel (toDecl (n, None, t)) env in
        let (b',acc) = quote_term acc env sigma b in
        (Q.mkProd (Q.quote_aname n) t' b', acc)

      | Constr.Lambda (n,t,b) ->
	      let (t',acc) = quote_term acc env sigma t in
              let (b',acc) = quote_term acc (push_rel (toDecl (n, None, t)) env) sigma b in
        (Q.mkLambda (Q.quote_aname n) t' b', acc)

      | Constr.LetIn (n,e,t,b) ->
	      let (e',acc) = quote_term acc env sigma e in
	      let (t',acc) = quote_term acc env sigma t in
	      let (b',acc) = quote_term acc (push_rel (toDecl (n, Some e, t)) env) sigma b in
      	(Q.mkLetIn (Q.quote_aname n) e' t' b', acc)

      | Constr.App (f,xs) ->
        begin match template_eta_expand env sigma f xs with
        | Some t -> quote_term acc env sigma t
        | None ->
          let (f',acc) =
            match Constr.kind f with
            | Constr.Ind (mind, pu) -> quote_ind acc env sigma mind pu (Array.to_list xs)
            | Constr.Construct (c, pu) ->
              quote_construct acc env sigma c pu (Array.to_list xs)
            | _ -> quote_term acc env sigma f
          in
          let (xs',acc) = quote_terms quote_term acc env sigma xs in
          (Q.mkApp f' xs', acc)
        end

      | Constr.Const (c,pu) ->
        let kn = Constant.canonical c in
        (Q.mkConst (Q.quote_kn kn) (Q.quote_univ_instance pu), add_constant kn acc)

      | Constr.Construct (c,pu) -> quote_construct acc env sigma c pu []

      | Constr.Ind (mind,pu) -> quote_ind acc env sigma mind pu []

      | Constr.Case (ci,u,pars, ((predctx, pred), relevance), iv, discr, brs) ->
        let ind = Q.quote_inductive (Q.quote_kn (Names.MutInd.canonical (fst ci.Constr.ci_ind)),
                                      Q.quote_int (snd ci.Constr.ci_ind)) in
        let npar = Q.quote_int ci.Constr.ci_npar in
        let q_relevance = Q.quote_relevance relevance in
        let acc, q_pars = CArray.fold_left_map (fun acc par -> let (qt, acc) = quote_term acc env sigma par in acc, qt) acc pars in
        let qu =
          let mib = Environ.lookup_mind (fst ci.Constr.ci_ind) (snd env) in
          quote_ind_instance env sigma mib u (Array.to_list pars) in
        let pctx = CaseCompat.case_predicate_context (snd env) ci u pars predctx in
        let qpctx = quote_name_annots predctx in
        let (qpred,acc) = quote_term acc (push_rel_context pctx env) sigma pred in
        let (qdiscr,acc) = quote_term acc env sigma discr in
        let cbrs = CaseCompat.case_branches_contexts (snd env) ci u pars brs in
        let (branches,acc) =
          CArray.fold_left2 (fun (bodies,acc) (brnas, brctx, bbody) narg ->
            let (qbody,acc) = quote_term acc (push_rel_context brctx env) sigma bbody in
            let qctx = quote_name_annots brnas in
              ((qctx, qbody) :: bodies, acc))
          ([],acc) cbrs ci.Constr.ci_cstr_nargs in
        (Q.mkCase (ind, npar, q_relevance) (qu, q_pars, qpctx, qpred) qdiscr (List.rev branches), acc)

      | Constr.Fix fp -> quote_fixpoint acc env sigma fp
      | Constr.CoFix fp -> quote_cofixpoint acc env sigma fp
      | Constr.Proj (p,_,c) ->
         let ind = quote_inductive' (Projection.inductive p) in
         let pars = Q.quote_int (Projection.npars p) in
         let arg  = Q.quote_int (Projection.arg p)   in
         let p' = Q.quote_proj ind pars arg in
         let t', acc = quote_term acc env sigma c in
         let mib = Environ.lookup_mind (fst (Projection.inductive p)) (snd env) in
         (Q.mkProj p' t', add_inductive (Projection.inductive p) mib acc)
      | Constr.Int i -> (Q.mkInt (Q.quote_int63 i), acc)
      | Constr.Float f -> (Q.mkFloat (Q.quote_float64 f), acc)
      | Constr.String s -> (Q.mkString (Q.quote_pstring s), acc)
      | Constr.Meta _ -> failwith "Meta not supported by TemplateRocq"
      | Constr.Array (u, ar, def, ty) ->
        let u = match UVars.Instance.to_array u with (_, [| u |]) -> u | _ -> assert false in
        let def', acc = quote_term acc env sigma def in
        let ty', acc = quote_term acc env sigma ty in
        let acc, arr' = CArray.fold_left_map (fun acc t -> let t', acc = quote_term acc env sigma t in acc, t') acc ar in
        Q.mkArray (Q.ulvl_of_level (Q.quote_univ_level u)) arr' ~default:def' ~ty:ty', acc
      in
      aux acc env trm
    and quote_recdecl (acc : 'a) env sigma b (ns,ts,ds) =
      let ctxt =
        CArray.map2_i (fun i na t -> (Context.Rel.Declaration.LocalAssum (na, Vars.lift i t))) ns ts in
      let envfix = push_rel_context (CArray.rev_to_list ctxt) env in
      let ns' = Array.map quote_binder ns in
      let b' = Q.quote_int b in
      let ts', acc = quote_terms quote_term acc env sigma ts in
      let ds', acc = quote_terms quote_term acc envfix sigma ds in
      ((b',(ns',ts',ds')), acc)
    and quote_fixpoint acc env sigma ((a,b),(ns,ts,ds)) =
      let ts =
        if reduce_fix_types_opt () then begin
          incr env_dependent;
          Array.map2 (reduce_fix_type (snd env) sigma) a ts
        end else ts in
      let a' = Array.map Q.quote_int a in
      let (b',decl'),acc = quote_recdecl acc env sigma b (ns,ts,ds) in
      (Q.mkFix ((a',b'),decl'), acc)
    and quote_cofixpoint acc env sigma (a,(ns, ts, ds)) =
      let ts =
        if reduce_fix_types_opt () then begin
          incr env_dependent;
          Array.map (reduce_cofix_type (snd env) sigma) ts
        end else ts in
      let arities = cofixpoint_arities ts in
      let qarities = Array.map Q.quote_int arities in
      let (a',decl'),acc = quote_recdecl acc env sigma a (ns,ts,ds) in
      (Q.mkCoFix ((qarities,a'),decl'), acc)
    and quote_minductive_type (acc : 'a) env sigma (t : MutInd.t) mib =
      let uctx = get_abstract_inductive_universes mib.Declarations.mind_universes in
      let inst = UVars.UContext.instance uctx in
      (* The parameters, the type of an inductive of the block, abstracted over
         the template universes if template polymorphic, and its sort. *)
      let params_ctxt = match mib.Declarations.mind_template with
        | None -> mib.Declarations.mind_params_ctxt
        | Some templ -> template_params_ctxt templ mib
      in
      let nparams_ctxt = List.length params_ctxt in
      (* Replace the parameters of a context ending with them. *)
      let with_params ctx = CList.firstn (List.length ctx - nparams_ctxt) ctx @ params_ctxt in
      let sort_of_inductive oib =
        match mib.Declarations.mind_template with
        | None -> inductive_sort oib
        | Some templ -> templ.template_concl
      in
      (* The kernel's arity in normal form, not [mind_user_arity]: MetaRocq
         requires a syntactic arity, while the user arity may be, e.g., a
         definition unfolding to one (issue #1324). *)
      let type_of_inductive oib =
        Term.mkArity (with_params oib.mind_arity_ctxt, sort_of_inductive oib)
      in
      let indtys =
        (CArray.map_to_list (fun oib ->
           let ty = type_of_inductive oib in
           (Context.Rel.Declaration.LocalAssum (Context.annotR (Names.Name oib.mind_typename), ty))) mib.mind_packets)
      in
      let envind = push_rel_context (List.rev indtys) env in
      let ref_name = Q.quote_kn (MutInd.canonical t) in
      let ntyps = Array.length mib.mind_packets in
      let (ls,acc) =
        List.fold_left (fun (ls,acc) oib ->
          let named_ctors =
            CList.combine3
              (Array.to_list oib.mind_consnames)
              (Array.to_list oib.mind_nf_lc)
              (Array.to_list oib.mind_consnrealargs)
          in
          let indty = type_of_inductive oib in
          let indices, pars =
            let ctx = with_params oib.mind_arity_ctxt in
            CList.chop (List.length ctx - nparams_ctxt) ctx
          in
          let indices, acc = quote_rel_context quote_term acc (push_rel_context pars env) sigma indices in
          let indty, acc = quote_term acc env sigma indty in
          let indsort = Q.quote_univ (sort_of_inductive oib) in
          let (reified_ctors,acc) =
            List.fold_left (fun (ls,acc) (nm,(ctx, ty),ar) ->
              let ty = Term.it_mkProd_or_LetIn ty (with_params ctx) in
              let ty = Inductive.abstract_constructor_type_relatively_to_inductive_types_context ntyps t ty in
              let ctx, concl = Term.decompose_prod_decls ty in
              let argctx, parsctx =
                CList.chop (List.length ctx - nparams_ctxt) ctx
              in
              let envcstr = push_rel_context parsctx envind in
              let qargctx, acc = quote_rel_context quote_term acc envcstr sigma argctx in
              let qindices, acc =
                let hd, args = Constr.decompose_app concl in
                let pars, args = CArray.chop mib.mind_nparams args in
                let envconcl = push_rel_context argctx envcstr in
                quote_terms quote_term acc envconcl sigma args
              in
              let (ty,acc) = quote_term acc envind sigma ty in
              ((Q.quote_ident nm, qargctx, Array.to_list qindices, ty, Q.quote_int ar) :: ls, acc))
              ([],acc) named_ctors
          in
          let projs, acc =
            match mib.Declarations.mind_record with
            | PrimRecord [|id, csts, relevance, ps|] ->  (* TODO handle mutual records *)
                let ctxwolet = Vars.smash_rel_context params_ctxt in
                let indty = Constr.mkApp (Constr.mkIndU ((t,0),inst),
                                        Context.Rel.instance Constr.mkRel 0 ctxwolet) in
                let indbinder = Context.Rel.Declaration.LocalAssum (Context.annotR (Names.Name id),indty) in
                let envpars = push_rel_context (indbinder :: ctxwolet) env in
                let ps, acc = CArray.fold_right3 (fun cst pb rel (ls,acc) ->
                  let (ty, acc) = quote_term acc envpars sigma pb in
                  let na = Q.quote_ident (Names.Label.to_id cst) in
                  let rel = Q.quote_relevance rel in
                  ((na, rel, ty) :: ls, acc)) csts ps relevance ([],acc)
                in ps, acc
            | _ -> [], acc
          in
          (* TODO quote the real squash data instead of approximating with a quality or set *)
          let kelim = match oib.Declarations.mind_squashed with
            | None -> UnivGen.QualityOrSet.qtype
            | Some _ -> UnivGen.QualityOrSet.of_sort oib.mind_sort
          in
          let sf = Q.quote_sort_quality_or_set kelim in
            (Q.quote_ident oib.mind_typename, indices, indsort, indty, sf,
             (List.rev reified_ctors), projs, Q.quote_relevance oib.mind_relevance) :: ls, acc)
        ([],acc) (Array.to_list mib.mind_packets)
      in
      let nparams = Q.quote_int mib.Declarations.mind_nparams in
      let paramsctx, acc = quote_rel_context quote_term acc env sigma params_ctxt in
      let uctx = quote_ulvls_decl mib.Declarations.mind_universes mib.Declarations.mind_template in
      (* Template universes are irrelevant for conversion. *)
      let var = match mib.Declarations.mind_template with
        | Some templ ->
          Some (List.init (template_nunivs templ)
                  (fun _ -> Q.quote_variance UVars.Variance.Irrelevant))
        | None -> Option.map (CArray.map_to_list Q.quote_variance) mib.Declarations.mind_variance in
      let bodies = List.map Q.mk_one_inductive_body (List.rev ls) in
      let finite = Q.quote_mind_finiteness mib.Declarations.mind_finite in
      (* let templatePoly = Q.quote_bool mi.mind_template in *)
      let mind = Q.mk_mutual_inductive_body finite nparams paramsctx bodies uctx var in
      ref_name, Q.mk_inductive_decl mind, acc
    in ((fun acc env -> quote_term acc (false, env)),
        (fun acc env t mib ->
        quote_minductive_type acc (false, env) t mib))

  let quote_term env sigma trm =
    let (fn,_) = quote_term_remember (fun _ () -> ()) (fun _ _ () -> ()) in
    fst (fn () env sigma trm)

  let quote_mind_decl env sigma trm mib =
    let (_,fn) = quote_term_remember (fun _ () -> ()) (fun _ _ () -> ()) in
    let (_, indd, _) = fn () env sigma trm mib in indd

  type defType =
    Ind of Names.inductive * mutual_inductive_body
  | Const of KerName.t

  let universes_of_ctx ctx =
    Context.Rel.fold_inside (fun univs d -> Univ.Level.Set.union univs
      (Context.Rel.Declaration.fold_constr (fun c univs -> Univ.Level.Set.union univs (Vars.universes_of_constr c)) d univs))
      ~init:Univ.Level.Set.empty ctx

  let universes_of_mib mib =
    let pars = mib.mind_params_ctxt in
    let univs = universes_of_ctx pars in
    (* Occurrences of template polymorphic inductive types may be quoted with
       their default levels, which appear only as bound variables in [mib]:
       keep them too. *)
    let univs = match get_template_instance mib with
      | None -> univs
      | Some inst -> Univ.Level.Set.union univs (snd (UVars.Instance.levels inst))
    in
    Array.fold_left (fun univs oib ->
      (* The arity context does not contain the sort of the inductive, whose levels
         may occur nowhere else *)
      let univs = Univ.Level.Set.union univs (universes_of_ctx oib.mind_arity_ctxt) in
      let univs = Univ.Level.Set.union univs (Vars.universes_of_constr oib.mind_user_arity) in
      let univs = Univ.Level.Set.union univs
        (Vars.universes_of_constr (Constr.mkSort oib.mind_sort)) in
      Array.fold_left (fun univs cty ->
        Univ.Level.Set.union univs (Vars.universes_of_constr cty))
        univs oib.mind_user_lc)
      univs mib.mind_packets

  let quote_term_rec ~bypass ~opaque_access ?(with_universes=true) ?(with_restriction=restrict_universes_opt ()) env sigma trm =
    let visited_terms = ref Names.KNset.empty in
    let visited_types = ref Mindset.empty in
    let universes = ref Univ.Level.Set.empty in
    let constants = ref [] in
    let add quote_term quote_type trm acc =
      match trm with
      | Ind ((mi,idx), mib) ->
        let t = mi in
        if Mindset.mem t !visited_types then ()
        else
          begin
            visited_types := Mindset.add t !visited_types;
            let univs = universes_of_mib mib in
            let () = universes := Univ.Level.Set.union univs !universes in
            let (kn,d,acc) =
              try quote_type acc env sigma mi mib
              with e ->
                Feedback.msg_debug (str"Exception raised while checking " ++ MutInd.print mi);
                raise e
            in
            constants := (kn,d) :: !constants
          end
      | Const kn ->
        if Names.KNset.mem kn !visited_terms then ()
        else
          begin
            visited_terms := Names.KNset.add kn !visited_terms ;
            let c = Names.Constant.make kn kn in
            let cd = Environ.lookup_constant c env in
            let body = match cd.const_body with
              | Undef _ -> None
              | Primitive t ->
                  warn_primitive_turned_into_axiom (CPrimitives.to_string t);
                  None
              | Symbol _ ->
                  warn_symbol_turned_into_axiom (Constant.debug_to_string c);
                  None
              | Def cs -> Some cs
              | OpaqueDef lc ->
                if bypass then
                  let c, univs = Global.force_proof opaque_access lc in
                  match univs with
                  | Opaqueproof.PrivateMonomorphic () -> Some c
                  | Opaqueproof.PrivatePolymorphic csts ->
                    let () =
                      if not (Univ.ContextSet.is_empty csts) then
                        warn_ignoring_private_polymorphic_universes ()
                    in Some c
                else None
            in
            let tm, acc =
              match body with
              | None -> None, acc
              | Some tm ->
                let univs = Vars.universes_of_constr tm in
                let () = universes := Univ.Level.Set.union univs !universes in
                try let (tm, acc) = quote_term acc (Global.env ()) (Evd.from_env @@ Global.env ()) tm in
                  (Some tm, acc)
                with e ->
                  Feedback.msg_debug (str"Exception raised while checking body of " ++ KerName.print kn);
                  raise e
            in
            let uctx = quote_ulvls_decl cd.const_universes None in
            let ty, acc =
              let ty = cd.const_type in
              let univs = Vars.universes_of_constr ty in
              let () = universes := Univ.Level.Set.union univs !universes in
              (try quote_term acc (Global.env ()) (Evd.from_env @@ Global.env ()) ty
                with e ->
                  Feedback.msg_debug (str"Exception raised while checking type of " ++ KerName.print kn);
                  raise e)
            in
            let rel = Q.quote_relevance cd.const_relevance in
            let cst_bdy = Q.mk_constant_body ty tm uctx rel in
            let decl = Q.mk_constant_decl cst_bdy in
            constants := (Q.quote_kn kn, decl) :: !constants
          end
    in
    let (quote_rem,quote_typ) =
      let a = ref (fun _ _ _ -> assert false) in
      let b = ref (fun _ _ _ -> assert false) in
      let (x,y) =
	      quote_term_remember (fun x () -> add !a !b (Const x) ())
          (fun y mib () -> add !a !b (Ind (y, mib)) ())
      in
      a := x ;
      b := y ;
      (x,y)
    in
    let (tm, _) = quote_rem () env sigma trm in
    let decls = List.fold_right (fun (kn, d) acc -> Q.add_global_decl kn d acc) !constants (Q.empty_global_declarations ()) in
    let univs =
      if with_universes then
        if with_restriction then
          let univs = Univ.Level.Set.union (Vars.universes_of_constr trm) !universes in
          let univs = Univ.Level.Set.filter (fun l -> Option.is_empty (Univ.Level.var_index l)) univs in
          quote_ugraph ~kept:univs (Environ.universes env)
        else quote_ugraph (Environ.universes env)
      else
        (debug Pp.(fun () -> str"Skipping universes: ");
         time (Pp.str"Quoting empty universe context")
           (fun uctx -> Q.quote_univ_contextset uctx) Univ.ContextSet.empty)
    in
    let retro =
      let retro = Environ.retroknowledge env in
      let quote_retro = Option.map (fun c -> Q.quote_kn (Names.Constant.canonical c)) in
      let pre =
        { Q.retro_int63 = quote_retro retro.Retroknowledge.retro_int63 ;
          Q.retro_float64 = quote_retro retro.Retroknowledge.retro_float64 ;
          Q.retro_string = quote_retro retro.Retroknowledge.retro_string ;
          Q.retro_array = quote_retro retro.Retroknowledge.retro_array }
      in Q.quote_retroknowledge pre
    in
    let env = Q.mk_global_env univs decls retro in
    Q.mk_program env tm

  let quote_rel_context env sigma ctx =
    fst (quote_rel_context (fun acc env sigma t -> (quote_term (snd env) sigma t, acc)) () ((), env) sigma ctx)

  let quote_one_ind envA envC (mi:Entries.one_inductive_entry) =
    let iname = Q.quote_ident mi.mind_entry_typename  in
    let arity = quote_term envA (Evd.from_env envA) mi.mind_entry_arity in
    let consnames = List.map Q.quote_ident (mi.mind_entry_consnames) in
    let constypes = List.map (quote_term envC (Evd.from_env envC)) (mi.mind_entry_lc) in
    (iname, arity, consnames, constypes)

  let quote_mind_params env (params: Constr.rel_context) =
    let qparams = quote_rel_context env (Evd.from_env env) params in
    (Environ.push_rel_context params env, qparams)

  let mind_params_as_types ((env,t):Environ.env*Constr.t) (params:Constr.rel_context) :
        Environ.env*Constr.t =
    (env, Term.it_mkProd_or_LetIn t params)

(*
  let empty_segment = Cooking.empty_cooking_info
  let quote_mut_ind env (mi:Declarations.mutual_inductive_body) =
   let t= Discharge.process_inductive empty_segment (Names.Cmap.empty,Names.Mindmap.empty) mi in
    let mf = Q.quote_mind_finiteness t.mind_entry_finite in
    let mp = (snd (quote_mind_params env (t.mind_entry_params))) in
    (* before quoting the types of constructors, we need to enrich the environment with the inductives *)
    let one_arities =
      List.map
        (fun x -> (x.mind_entry_typename,
                   snd (mind_params_as_types (env,x.mind_entry_arity) (t.mind_entry_params))))
        t.mind_entry_inds in
    (* env for quoting constructors of inductives. First push inductices, then params *)
    let envC = List.fold_left (fun env p -> Environ.push_rel (toDecl (Context.annotR (Names.Name (fst p)), None, snd p)) env) env (one_arities) in
    let envC = Environ.push_rel_context t.mind_entry_params envC in
    (* env for quoting arities of inductives -- just push the params *)
    let envA = Environ.push_rel_context t.mind_entry_params env in
    let is = List.map (quote_one_ind envA envC) t.mind_entry_inds in
    let uctx = quote_ulvls_entry t.mind_entry_universes in
    let variance = Option.map (CArray.map_to_list Q.quote_variance) t.mind_entry_variance in
    Q.quote_mutual_inductive_entry (mf, mp, is, uctx, variance) *)

  let quote_constant_body_aux bypass opaque_access env evm (cd : constant_body) =
    let ty = quote_term env evm cd.const_type in
    let body =
      match cd.const_body with
      | Undef _ -> None
      | Def cs -> Some (quote_term env evm cs)
      | OpaqueDef cs ->
        if bypass
        then Some (quote_term env evm (fst (Global.force_proof opaque_access cs)))
        else None
      | Primitive _ -> failwith "Primitive types not supported by TemplateRocq"
      | Symbol _ -> failwith "Symbols are not supported by TemplateRocq"
    in
    (ty, body)

  let quote_constant_body bypass opaque_access env evm cd =
    let ty, body = quote_constant_body_aux bypass opaque_access env evm cd in
    Q.mk_constant_body ty body (quote_ulvls_decl cd.const_universes None)
      (Q.quote_relevance cd.const_relevance)

  let quote_constant_entry bypass opaque_access env evm cd =
    let (ty, body) = quote_constant_body_aux bypass opaque_access env evm cd in
    let uctx = match cd.const_universes with
      | Polymorphic auctx -> Polymorphic_entry (UVars.AbstractContext.repr auctx)
      | Monomorphic -> Monomorphic_entry
    in
    let univs = quote_ulvls_entry uctx in
    match body with
    | None -> Q.quote_constant_entry (Right (Q.quote_parameter_entry ty univs))
    | Some body -> Q.quote_constant_entry (Left (Q.quote_definition_entry (Some ty) body univs))

  (* let quote_entry_aux bypass env evm (name:string) =
    let (dp, nm) = split_name name in
    match Nametab.locate (Libnames.make_qualid dp nm) with
    | Globnames.ConstRef c ->
      let cd = Environ.lookup_constant c env in
      (*CHANGE :  template polymorphism for definitions was removed.
                  See: https://github.com/coq/coq/commit/d9530632321c0b470ece6337cda2cf54d02d61eb *)
      Q.quote_entry (Left (quote_constant_entry bypass env evm cd))
    | Globnames.IndRef ni ->
      let c = Environ.lookup_mind (fst ni) env in (* FIX: For efficienctly, we should also export (snd ni)*)
      let miq = quote_mut_ind env c in
      Q.quote_entry (Right miq)
    | Globnames.ConstructRef _ -> raise Not_found (* FIX?: return the enclusing mutual inductive *)
    | Globnames.VarRef _ -> raise Not_found


  let quote_entry_of bypass env evm t =
    try Some (quote_entry_aux bypass env evm t)
    with Not_found -> None *)
end
