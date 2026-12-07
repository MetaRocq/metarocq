open Names
open Datatypes
open Kernames
open BasicAst
open Ast0
open Ast0.Env
open Tm_util
open Caml_bytestring

module ExtractedASTBaseQuoter =
struct
  type t = Ast0.term
  type quoted_ident = Bytestring.String.t
  type quoted_int = Datatypes.nat
  type quoted_int63 = Uint63.t
  type quoted_float64 = Float64.t
  type quoted_pstring = Pstring.t
  type quoted_bool = bool
  type quoted_name = BasicAst.name
  type quoted_aname = BasicAst.aname
  type quoted_relevance = BasicAst.relevance
  type quoted_ulvl = Levels.UnivLvl.t
  type quoted_univ = Universes0.Universe.t
  type quoted_cast_kind = cast_kind
  type quoted_kernel_name = Kernames.kername
  type quoted_inductive = inductive
  type quoted_proj = projection
  type quoted_global_reference = global_reference

  type quoted_sort_quality_or_set = Universes0.allowed_eliminations
  type quoted_constraint_type = UnivConstraintType.ConstraintType.t
  type quoted_univ_constraint = Levels.UnivConstraint.t
  type quoted_univ_constraints = Levels.UnivConstraintSet.t
  type quoted_univ_level = Levels.Level.t
  type quoted_univ_level_instance = Levels.LevelInstance.t
  type quoted_univ_instance = Levels.Instance.t
  type quoted_univ_context = Levels.UContext.t
  type quoted_univ_contextset = Levels.ContextSet.t
  type quoted_abstract_univ_context = Levels.AUContext.t
  type quoted_variance = Levels.Variance.t
  type quoted_ulvls_decl = Levels.ulvls_decl
  type quoted_ulvls_entry = Universes0.ulvls_entry

  type quoted_ind_entry = quoted_ident * t * quoted_ident list * t list
  type quoted_definition_entry = Ast0.definition_entry
  type quoted_parameter_entry = Ast0.parameter_entry
  type quoted_constant_entry = Ast0.constant_entry
  type quoted_mind_entry = mutual_inductive_entry
  type quoted_mind_finiteness = recursivity_kind
  type quoted_entry = (constant_entry, quoted_mind_entry) sum option

  type quoted_context_decl = Ast0.term context_decl
  type quoted_context = context
  type quoted_one_inductive_body = one_inductive_body
  type quoted_mutual_inductive_body = mutual_inductive_body
  type quoted_constant_body = constant_body
  type quoted_global_decl = global_decl
  type quoted_global_declarations = global_declarations
  type quoted_retroknowledge = Environment.Retroknowledge.t
  type quoted_global_env = global_env
  type quoted_program = program

  (* With the option [MetaRocq Quotation Sharing Strings] on (the default),
     names are quoted once and shared (see [Quoter.NameTable]): strings and
     identifiers, names and binder annotations, directory and module paths,
     kernel names and universe levels. *)
  let string_table = Quoter.StringTable.create ()
  let quote_string s =
    Quoter.StringTable.share string_table bytestring_of_caml_string s
  let quote_ident id = quote_string (Id.to_string id)

  let quote_relevance = function
    | Sorts.Relevant -> BasicAst.Relevant
    | Sorts.Irrelevant -> BasicAst.Irrelevant
    | Sorts.RelevanceVar x -> BasicAst.Irrelevant

  let name_table = Quoter.NameTbl.create ()
  let quote_name : Names.Name.t -> BasicAst.name =
    Quoter.NameTbl.share name_table (function
      | Anonymous -> Coq_nAnon
      | Name i -> Coq_nNamed (quote_ident i))

  let aname_table = Quoter.AnameTable.create ()
  let quote_aname ann_n =
    Quoter.AnameTable.share aname_table (fun ann_n ->
      let {Context.binder_name = n; Context.binder_relevance = relevance} = ann_n in
      { BasicAst.binder_name = quote_name n;
        BasicAst.binder_relevance = quote_relevance relevance })
      ann_n

  let quote_int = Caml_nat.nat_of_caml_int
  let quote_bool x = x

  let quote_int63 x = x

  let quote_float64 x = x

  let quote_pstring x = x

  (* Global levels are quoted as Rocq's [Univ.UGlobal.t]. *)
  let quote_uglobal (g : Univ.UGlobal.t) : Levels.UGlobal.t =
    let (dp, process, uid) = Univ.UGlobal.repr g in
    let quote_library_name id =
      match Pstring.of_string (Id.to_string id) with
      | Some s -> s
      | None -> CErrors.anomaly (Pp.str "Library name too long.") in
    { Levels.UGlobal.library =
        List.map quote_library_name (DirPath.repr dp);
      Levels.UGlobal.process = quote_string process;
      Levels.UGlobal.uid = Uint63.of_int uid }

  let level_table = Quoter.LevelTable.create ()
  let quote_level (l : Univ.Level.t) : Levels.Level.t =
    Quoter.LevelTable.share level_table (fun l ->
      if Univ.Level.is_set l then Levels.Level.Coq_lzero
      else match Univ.Level.var_index l with
        | Some x -> Levels.Level.Coq_lvar (quote_int x)
        | None ->
          match Univ.Level.name l with
          | Some g -> Levels.Level.Coq_level (quote_uglobal g)
          | None -> CErrors.anomaly (Pp.str "Unexpected universe level."))
      l

  let quote_level_expr (lvl, shft) : Levels.LevelExpr.t = quote_level lvl, quote_int shft

  let quote_ulvl u : Levels.UnivLvl.t =
    match Univ.Universe.level u with
      Some l -> Levels.UnivLvl.of_level (quote_level l)
    | _ ->
      let levels = Univ.Universe.repr u |> List.map quote_level_expr in
      Levels.UnivLvl.from_kernel_repr (List.hd levels) (List.tl levels)

  let quote_univ s = match s with
  | Sorts.Set -> Universes0.Universe.type0
  | Sorts.SProp -> Universes0.uSProp
  | Sorts.Prop -> Universes0.uProp
  | Sorts.Type u -> Universes0.uType (quote_ulvl u)
  | Sorts.QSort (_, u) -> Universes0.uType (quote_ulvl u) (* FIXME *)

  let quote_sort_quality_or_set s =
    let open UnivGen.QualityOrSet in
    match s with
    | Qual (QConstant QSProp) -> Universes0.IntoSProp
    | Qual (QConstant QProp) -> Universes0.IntoPropSProp
    | Set -> Universes0.IntoSetPropSProp
    | Qual (QConstant QType) -> Universes0.IntoAny
    | _ -> Universes0.IntoAny

  let quote_cast_kind = function
    | Constr.NATIVEcast -> NativeCast
    | Constr.VMcast -> VmCast
    | _ -> Cast

  let dirpath_table = Quoter.DirPathTable.create ()
  let quote_dirpath (dp : DirPath.t) : Kernames.dirpath =
    Quoter.DirPathTable.share dirpath_table
      (fun dp -> List.map quote_ident (DirPath.repr dp)) dp

  let modpath_table = Quoter.ModPathTable.create ()
  let rec quote_modpath (mp : ModPath.t) : Kernames.modpath =
    Quoter.ModPathTable.share modpath_table quote_modpath_unshared mp
  and quote_modpath_unshared (mp : ModPath.t) : Kernames.modpath =
    match mp with
    | MPfile dp -> MPfile (quote_dirpath dp)
    | MPbound mbid -> let (i, id, dp) = MBId.repr mbid in
      MPbound (quote_dirpath dp, quote_ident id, quote_int i)
    | MPdot (mp, id) -> MPdot (quote_modpath mp, quote_ident (Label.to_id id))

  let kername_table = Quoter.KerNameTable.create ()
  let quote_kn (kn : KerName.t) : Kernames.kername =
    Quoter.KerNameTable.share kername_table (fun kn ->
      (quote_modpath (KerName.modpath kn),
       quote_ident (Label.to_id (KerName.label kn))))
      kn

  let quote_inductive (kn, i) = { inductive_mind = kn ; inductive_ind = i }
  let quote_proj ind p a = { proj_ind = ind; proj_npars = p; proj_arg = a }

  let is_Lt = function
    | Univ.Lt -> true
    | _ -> false

  let is_Le = function
    | Univ.Le -> true
    | _ -> false

  let is_Eq = function
    | Univ.Eq -> true
    | _ -> false

  let ulvl_of_level = Levels.UnivLvl.of_level

  let quote_univ_constraint ((l, ct, r) : Univ.univ_constraint) : quoted_univ_constraint =
    let ql = quote_level l in
    let qr = quote_level r in
    let ul = ulvl_of_level ql in
    let ur = ulvl_of_level qr in
    let open UnivConstraintType.ConstraintType in
    match ct with
    | Univ.Lt -> ((Levels.UnivLvl.succ ul, Le), ur)
    | Univ.Le -> ((ul, Le), ur)
    | Univ.Eq -> ((ul, Eq), ur)

  let quote_univ_level = quote_level

  let quote_univ_level_instance (i : UVars.Instance.t) : quoted_univ_level_instance =
    let qarr, uarr = UVars.Instance.to_array i in
    let () = if not (CArray.is_empty qarr) then
        CErrors.user_err Pp.(str "Quoting sort polymorphic instances not yet supported.")
    in
    (* we assume that valid instances do not contain [Prop] or [SProp] *)
    try CArray.map_to_list quote_level uarr
    with e -> assert false


  let quote_universe_instance us : quoted_univ_instance =
    List.map quote_ulvl us

  let quote_univ_instance (i : UVars.Instance.t) : quoted_univ_instance =
    let qarr, uarr = UVars.Instance.to_array i in
    let () = if not (CArray.is_empty qarr) then
        CErrors.user_err Pp.(str "Quoting sort polymorphic instances not yet supported.")
    in
    (* we assume that valid instances do not contain [Prop] or [SProp] *)
    try CArray.map_to_list (ulvl_of_level $ quote_level) uarr
    with e -> assert false

   (* (Prop, Le | Lt, l),  (Prop, Eq, Prop) -- trivial, (l, c, Prop)  -- unsatisfiable  *)
  let rec constraints_ (cs : Univ.univ_constraint list) : quoted_univ_constraint list =
    match cs with
    | [] -> []
    | (l, ct, l') :: cs' ->
      quote_univ_constraint (l,ct,l') :: constraints_ cs'

  let quote_univ_constraints (c : Univ.Constraints.t) : quoted_univ_constraints =
    let l = constraints_ (Univ.Constraints.elements c) in
    Levels.UnivConstraintSet.(List.fold_right add l empty)

  let quote_variance (v : UVars.Variance.t) =
    match v with
    | Irrelevant -> Levels.Variance.Irrelevant
    | Covariant -> Levels.Variance.Covariant
    | Invariant -> Levels.Variance.Invariant

  let quote_univ_context (uctx : UVars.UContext.t) : quoted_univ_context =
    let { UVars.quals = qarr; UVars.univs = uarr} = (UVars.UContext.names uctx) in
    let () = if not (CArray.is_empty qarr) then
        CErrors.user_err Pp.(str "Quoting sort polymorphic ucontext not yet supported.")
    in
    let names = CArray.map_to_list quote_name uarr  in
    let levels = UVars.UContext.instance uctx  in
    let constraints = UVars.UContext.constraints uctx in
    (names, (quote_univ_level_instance levels, quote_univ_constraints constraints))

  let quote_univ_contextset (uctx : Univ.ContextSet.t) : quoted_univ_contextset =
    let levels = List.map quote_level (Univ.Level.Set.elements (Univ.ContextSet.levels uctx)) in
    let constraints = Univ.ContextSet.constraints uctx in
    (Levels.LevelSetProp.of_list levels, quote_univ_constraints constraints)

  let quote_abstract_univ_context uctx : quoted_abstract_univ_context =
    let {UVars.quals = qnames; UVars.univs = unames} = UVars.AbstractContext.names uctx in
    let () = if not (CArray.is_empty qnames) then
        CErrors.user_err Pp.(str "Quoting sort polymorphic abstract universe context not yet supported.")
    in
    let levels = CArray.map_to_list quote_name unames in
    let constraints = UVars.UContext.constraints (UVars.AbstractContext.repr uctx) in
    (levels, quote_univ_constraints constraints)

  let quote_context_decl na b t =
    { decl_name = na;
      decl_body = b;
      decl_type = t }

  let quote_context l = l

  let mkAnon () = Coq_nAnon
  let mkName i = Coq_nNamed i

  let mkBindAnn nm r = { BasicAst.binder_name = nm; BasicAst.binder_relevance = r}

  let mkAAnon r = mkBindAnn mkAnon r
  let mkAName i r = mkBindAnn (mkName i) r

  (* let mkAAnon r = {BasicAst.binder_name = mkAnon; BasicAst.binder_relevance = r}
   * let mkAName i r = {BasicAst.binder_name = mkName i; BasicAst.binder_relevance = r} *)


  let mkRel n = Coq_tRel n
  let mkVar id = Coq_tVar id
  let mkEvar n args = Coq_tEvar (n,Array.to_list args)
  let mkUniv s = Coq_tUniv s
  let mkCast c k t = Coq_tCast (c,k,t)

  let mkConst c u = Coq_tConst (c, u)
  let mkProd na t b = Coq_tProd (na, t, b)
  let mkLambda na t b = Coq_tLambda (na, t, b)
  let mkApp f xs = Coq_tApp (f, Array.to_list xs)
  let mkInd i u = Coq_tInd (i, u)
  let mkConstruct (ind, i) u = Coq_tConstruct (ind, i, u)
  let mkLetIn na b t t' = Coq_tLetIn (na,b,t,t')
  let mkInt i = Coq_tInt i
  let mkFloat f = Coq_tFloat f
  let mkString s = Coq_tString s
  let mkArray u arr ~default ~ty = Coq_tArray (u, Array.to_list arr, default, ty)

  let rec seq f t =
    if f < t then
      f :: seq (f + 1) t
    else []

  let mkFix ((a,b),(ns,ts,ds)) =
    let mk_fun xs i =
      { dname = Array.get ns i ;
        dtype = Array.get ts i ;
        dbody = Array.get ds i ;
        rarg = Array.get a i } :: xs
    in
    let defs = List.fold_left mk_fun [] (seq 0 (Array.length a)) in
    let block = List.rev defs in
    Coq_tFix (block, b)

  let mkCoFix ((a,b),(ns,ts,ds)) =
    let mk_fun xs i =
      { dname = Array.get ns i ;
        dtype = Array.get ts i ;
        dbody = Array.get ds i ;
        rarg = Array.get a i } :: xs
    in
    let defs = List.fold_left mk_fun [] (seq 0 (Array.length ns)) in
    let block = List.rev defs in
    Coq_tCoFix (block, b)

  let mkCase (ind, npar, r) (univs, pars, pctx, pret) c brs =
    let info = { ci_ind = ind; ci_npar = npar; ci_relevance = r } in
    let pred = { pparams = Array.to_list pars;
                 puinst = univs;
                 pcontext = List.rev (Array.to_list pctx);
                 preturn = pret } in
    let branches = List.map (fun (bctx, br) -> { bcontext = List.rev (Array.to_list bctx); bbody = br }) brs in
    Coq_tCase (info,pred,c,branches)

  let mkProj p c = Coq_tProj (p,c)


  let mkMonomorphic_ctx () = Levels.Monomorphic_ctx
  let mkPolymorphic_ctx tm = Levels.Polymorphic_ctx tm

  let mk_one_inductive_body (id, indices, sort, ty, kel, ctrs, projs, relevance) =
    let ctrs = List.map (fun (name, args, indices, ty, arity) ->
      { cstr_name = name;
        cstr_args = args;
        cstr_indices = indices;
        cstr_type = ty;
        cstr_arity = arity }) ctrs in
    let projs = List.map (fun (proj_name, proj_relevance, proj_type) ->
        { proj_name; proj_relevance; proj_type }) projs in
    { ind_name = id; ind_type = ty;
      ind_indices = indices;
      ind_univ = sort;
      ind_kelim = kel;
      ind_ctors = ctrs;
      ind_projs = projs;
      ind_relevance = relevance }

  let mk_mutual_inductive_body finite npars params inds uctx variance =
    {ind_finite = finite;
     ind_npars = npars; ind_params = params; ind_bodies = inds;
     ind_ulvls = uctx; ind_variance = variance}

  let mk_constant_body ty tm uctx rel =
    {cst_type = ty; cst_body = tm; cst_ulvls = uctx; cst_relevance = rel}

  let mk_inductive_decl bdy = InductiveDecl bdy

  let mk_constant_decl bdy = ConstantDecl bdy

  let empty_global_declarations () = []

  let add_global_decl kn a b = (kn, a) :: b

  type pre_quoted_retroknowledge =
    { retro_int63 : quoted_kernel_name option;
      retro_float64 : quoted_kernel_name option;
      retro_string : quoted_kernel_name option;
      retro_array : quoted_kernel_name option }

  let quote_retroknowledge r =
    { Environment.Retroknowledge.retro_int63 = r.retro_int63;
      Environment.Retroknowledge.retro_float64 = r.retro_float64;
      Environment.Retroknowledge.retro_string = r.retro_string;
      Environment.Retroknowledge.retro_array = r.retro_array }

  let mk_global_env universes declarations retroknowledge = { ulvls = universes; declarations; retroknowledge }
  let mk_program decls tm = (decls, tm)

  let quote_mind_finiteness = function
    | Declarations.Finite -> Finite
    | Declarations.CoFinite -> CoFinite
    | Declarations.BiFinite -> BiFinite

  let quote_one_inductive_entry (id, ar, consnames, constypes) =
    { mind_entry_typename = id;
      mind_entry_arity = ar;
      mind_entry_consnames = consnames;
      mind_entry_lc = constypes }

  let quote_mutual_inductive_entry (mf, mp, is, univs, variance) =
    { mind_entry_record = None;
      mind_entry_finite = mf;
      mind_entry_params = mp;
      mind_entry_inds = List.map quote_one_inductive_entry is;
      mind_entry_template = false;
      mind_entry_ulvls = univs;
      mind_entry_variance = variance;
      mind_entry_private = None }

  let quote_definition_entry ty body ctx =
    { definition_entry_type = ty;
      definition_entry_body = body;
      definition_entry_ulvls = ctx;
      definition_entry_opaque = false }

  let quote_parameter_entry ty ctx =
    { parameter_entry_type = ty;
      parameter_entry_ulvls = ctx }

  let quote_constant_entry = function
    | Left ce -> DefinitionEntry ce
    | Right pe -> ParameterEntry pe
(*
  let quote_entry e =
    match e with
    | Some (Left (ty, body, ctx)) ->
      Some (Left (quote_constant_entry (ty, body, ctx)))
    | Some (Right mind_entry) ->
       Some (Right mind_entry)
    | None -> None *)

  let inspectTerm (t : term) :  (term, quoted_int, quoted_ident, quoted_name, quoted_univ, quoted_cast_kind,
    quoted_kernel_name, quoted_inductive, quoted_relevance, quoted_univ_level,
    quoted_univ_instance, quoted_proj,
    quoted_int63, quoted_float64, quoted_pstring) structure_of_term =
   match t with
  | Coq_tRel n -> ACoq_tRel n
  (* todo ! *)
    (* so on *)
  | _ ->  failwith "not yet implemented"





  let quote_global_reference : GlobRef.t -> quoted_global_reference = function
    | GlobRef.VarRef id -> VarRef (quote_ident id)
    | GlobRef.ConstRef c ->
      let kn = quote_kn (Constant.canonical c) in
      ConstRef kn
    | GlobRef.IndRef (i, n) ->
      let kn = quote_kn (MutInd.canonical i) in
      let n = quote_int n in
      IndRef (quote_inductive (kn,n))
    | GlobRef.ConstructRef ((i, n), k) ->
       let kn = quote_kn (MutInd.canonical i) in
       let n = quote_int n in
       let k = (quote_int (k - 1)) in
       ConstructRef (quote_inductive (kn,n), k)

  let mkPolymorphic_entry c = Universes0.Polymorphic_entry c
  let mkMonomorphic_entry c = Universes0.Monomorphic_entry c

end

module ExtractedASTQuoter = Quoter.Quoter(ExtractedASTBaseQuoter)

include ExtractedASTBaseQuoter
include ExtractedASTQuoter
