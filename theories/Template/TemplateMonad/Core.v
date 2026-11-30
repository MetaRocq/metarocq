(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils Common.

Local Set Universe Polymorphism.
Local Unset Universe Minimization ToSet.
Local Unset Asymmetric Patterns.
Import MonadNotation.

(** * The Template Monad

  A monad for programming with Template Rocq structures. Use [Run
  TemplateProgram] on a monad action to produce its side-effects.

  Uses a reduction strategy specifier [reductionStrategy]. *)


(** *** The TemplateMonad type *)
Cumulative Inductive TemplateMonad@{t} : Type@{t} -> Prop :=
(* Monadic operations *)
| tmReturn : forall {A:Type@{t}}, A -> TemplateMonad A
| tmBind : forall {A B : Type@{t}}, TemplateMonad A -> (A -> TemplateMonad B)
                               -> TemplateMonad B

(* General commands *)
| tmPrint : forall {A:Type@{t}}, A -> TemplateMonad unit
| tmMsg   : string -> TemplateMonad unit
| tmFail : forall {A:Type@{t}}, string -> TemplateMonad A
| tmEval : reductionStrategy -> forall {A:Type@{t}}, A -> TemplateMonad A

(* Return the defined constant *)
| tmLemma : ident -> forall A : Type@{t}, TemplateMonad A
| tmDefinitionRed_ : forall (opaque : bool), ident -> option reductionStrategy -> forall {A:Type@{t}}, A -> TemplateMonad A
| tmAxiomRed : ident -> option reductionStrategy -> forall A : Type@{t}, TemplateMonad A
| tmVariable : ident -> Type@{t} -> TemplateMonad unit

(* Guaranteed to not cause "... already declared" error *)
| tmFreshName : ident -> TemplateMonad ident

(* Returns the list of globrefs corresponding to a qualid,
   the head is the default one if any. *)
| tmLocate : qualid -> TemplateMonad (list global_reference)
| tmLocateModule : qualid -> TemplateMonad (list modpath)
| tmLocateModType : qualid -> TemplateMonad (list modpath)
| tmCurrentModPath : unit -> TemplateMonad modpath

(* Quoting and unquoting commands *)
(* [tmQuote] and [tmUnquote] are axioms, declared below. *)
(* Similar to MetaRocq Quote Recursively Definition but takes a boolean "bypass opacity" flag.
  ([true] - quote bodies of all dependencies (transparent and opaque);
   [false] -quote bodies of transparent definitions only) *)
| tmQuoteRecTransp : forall {A:Type@{t}}, A -> bool(* bypass opacity? *) -> TemplateMonad program
(* Quote the body of a definition or inductive. Its name need not be fully qualified *)
| tmQuoteInductive : kername -> TemplateMonad mutual_inductive_body
| tmQuoteUniverses : TemplateMonad ContextSet.t
| tmQuoteConstant : kername -> bool (* bypass opacity? *) -> TemplateMonad constant_body
| tmQuoteModule : qualid -> TemplateMonad (list global_reference)
| tmQuoteModFunctor : qualid -> TemplateMonad (list global_reference)
| tmQuoteModType : qualid -> TemplateMonad (list global_reference)
(* unquote before making the definition *)
(* FIXME take an optional universe context as well *)
| tmMkInductive : bool -> mutual_inductive_entry -> TemplateMonad unit
| tmUnquoteTyped : forall A : Type@{t}, Ast.term -> TemplateMonad A

(* Typeclass registration and querying for an instance *)
| tmExistingInstance : hint_locality -> global_reference -> TemplateMonad unit
| tmInferInstance : option reductionStrategy -> forall A : Type@{t}, TemplateMonad (option_instance A)
.

(** [tmQuote] and [tmUnquote] are axioms rather than constructors, so that
    the universes of the quoted value and of the [typed_term] returned by
    unquoting are independent of the universe of the [TemplateMonad]
    inductive. They are recognized by the interpreter of [MetaRocq Run]. *)

(* Similar to MetaRocq Quote Definition ... := ... *)
Axiom tmQuote@{t a} : forall {A:Type@{a}}, A -> TemplateMonad@{t} Ast.term.
Axiom tmUnquote@{t u | u < t +} : Ast.term -> TemplateMonad@{t} typed_term@{u}.

(** This version of [tmBind] flattens nesting structure; using it in deeply recursive template programs can speed things up drastically *)
(** We use [tmBind] in the recursive position to avoid quadratic blowup in the number of [tmOptimizedBind]s *)
Fixpoint tmOptimizedBind@{t} {A B : Type@{t}} (v : TemplateMonad@{t} A)
  : (A -> TemplateMonad@{t} B) -> TemplateMonad@{t} B
  := match v with
     | tmReturn x => fun f => f x
     | tmBind v k => fun f => tmOptimizedBind v (fun v => tmBind (k v) f)
     | tmFail msg => fun _ => tmFail msg
     | v => tmBind v
     end.

(** Flatten nested [tmBind] *)
Fixpoint tmOptimize'@{t} {A B : Type@{t}} (v : TemplateMonad@{t} A)
  : (A -> TemplateMonad@{t} B) -> TemplateMonad@{t} B
  := match v with
     | tmReturn x => fun f => f x
     | tmBind v k => fun f => tmOptimize' v (fun v => tmOptimize' (k v) f)
     | tmFail msg => fun _ => tmFail msg
     | v => tmBind v
     end.
Definition tmOptimize@{t} {A : Type@{t}} (v : TemplateMonad@{t} A)
  : TemplateMonad@{t} A
  := tmOptimize' v tmReturn.

(** This allow to use notations of MonadNotation.
    The codomain universe of [Monad] is irrelevant. We take [t], so that the
    codomain universes of [ret] and [bind] can be unified with it, rather
    than left as extra universes of the definitions using them. *)
Definition TemplateMonad_UnoptimizedMonad@{t} : Monad@{t t} TemplateMonad@{t} :=
  Build_Monad@{t t} _ (@tmReturn@{t}) (@tmBind@{t}).

Definition TemplateMonad_OptimizedMonad@{t} : Monad@{t t} TemplateMonad@{t} :=
  Build_Monad@{t t} _ (@tmReturn@{t}) (@tmOptimizedBind@{t}).

(* We don't want to make the optimized monad an instance, because it blows up performance in some cases *)
Definition TemplateMonad_Monad@{t} : Monad@{t t} TemplateMonad@{t} :=
  Eval hnf in TemplateMonad_UnoptimizedMonad.
Global Existing Instance TemplateMonad_Monad.

Polymorphic Definition tmDefinitionRed
: ident -> option reductionStrategy -> forall {A:Type}, A -> TemplateMonad A :=
  @tmDefinitionRed_ false.
Polymorphic Definition tmOpaqueDefinitionRed
: ident -> option reductionStrategy -> forall {A:Type}, A -> TemplateMonad A :=
  @tmDefinitionRed_ true.

(** In definitions declaring their universes, the (irrelevant) codomain
    universes of [ret] and [bind] are not always unified with [t]: let them
    be minimized to [Set] there. *)
Local Set Universe Minimization ToSet.

Definition print_nf@{a t} {A : Type@{a}} (msg : A) : TemplateMonad@{t} unit
  := tmEval all msg >>= tmPrint.

Definition fail_nf@{t} {A : Type@{t}} (msg : string) : TemplateMonad@{t} A
  := tmEval all msg >>= tmFail.

Local Unset Universe Minimization ToSet.

Definition tmMkInductive' (mind : mutual_inductive_body) : TemplateMonad unit
  := tmMkInductive false (mind_body_to_entry mind).

Definition tmAxiom id := tmAxiomRed id None.
Definition tmDefinition id {A} t := @tmDefinitionRed_ false id None A t.

(** We keep the original behaviour of [tmQuoteRec]: it quotes all the dependencies regardless of the opaqueness settings *)
Definition tmQuoteRec {A} (a : A) := tmQuoteRecTransp a true.

Definition Common_kn (s : ident) :=
  (MPfile ["Common"; "TemplateMonad"; "Template"; "MetaRocq"], s).

Local Set Universe Minimization ToSet.

Definition tmLocate1@{t} (q : qualid) : TemplateMonad@{t} global_reference :=
  l <- tmLocate q ;;
  match l with
  | [] => tmFail ("Constant [" ^ q ^ "] not found")
  | x :: _ => tmReturn x
  end.

Definition tmLocateModule1@{t} (q : qualid) : TemplateMonad@{t} modpath :=
  l <- tmLocateModule q ;;
  match l with
  | [] => tmFail ("Module [" ^ q ^ "] not found")
  | x :: _ => tmReturn x
  end.

Definition tmLocateModType1@{t} (q : qualid) : TemplateMonad@{t} modpath :=
  l <- tmLocateModType q ;;
  match l with
  | [] => tmFail ("ModType [" ^ q ^ "] not found")
  | x :: _ => tmReturn x
  end.

(** Don't remove. Constants used in the implem of the plugin *)
Definition tmTestQuote@{a t} {A : Type@{a}} (t : A) : TemplateMonad@{t} unit
  := tmQuote t >>= tmPrint.

Definition tmTestUnquote@{t u} (t : term) : TemplateMonad@{t} unit :=
     t' <- tmUnquote@{t u} t ;;
     t'' <- tmEval (unfold (Common_kn "my_projT2")) (my_projT2 t') ;;
     tmPrint t''.

Definition tmQuoteDefinition@{a t} id {A : Type@{a}} (t : A)
  : TemplateMonad@{t} Ast.term
  := tmQuote t >>= tmDefinition id.
Definition tmQuoteDefinitionRed@{t} id rd {A : Type@{t}} (t : A)
  : TemplateMonad@{t} Ast.term
  := tmEval rd t >>= tmQuoteDefinition@{t t} id.
Definition tmQuoteRecDefinition@{t} id {A : Type@{t}} (t : A)
  : TemplateMonad@{t} program
  := tmQuoteRec t >>= tmDefinition id.

Definition tmMkDefinition@{t u} (id : ident) (tm : term)
  : TemplateMonad@{t} unit
  := t' <- tmUnquote@{t u} tm ;;
     t'' <- tmEval (unfold (Common_kn "my_projT2")) (my_projT2 t') ;;
     tmDefinitionRed id (Some (unfold (Common_kn "my_projT1"))) t'' ;;
     tmReturn tt.

Local Unset Universe Minimization ToSet.

Definition TypeInstanceUnoptimized : Common.TMInstance :=
  {| Common.TemplateMonad := TemplateMonad
   ; Common.tmReturn:=@tmReturn
   ; Common.tmBind:=@tmBind
   ; Common.tmFail:=@tmFail
   ; Common.tmFreshName:=@tmFreshName
   ; Common.tmLocate:=@tmLocate
   ; Common.tmLocateModule:=@tmLocateModule
   ; Common.tmLocateModType:=@tmLocateModType
   ; Common.tmCurrentModPath:=@tmCurrentModPath
   ; Common.tmQuoteInductive:=@tmQuoteInductive
   ; Common.tmQuoteUniverses:=@tmQuoteUniverses
   ; Common.tmQuoteConstant:=@tmQuoteConstant
   ; Common.tmMkInductive:=@tmMkInductive
   ; Common.tmExistingInstance:=@tmExistingInstance
   |}.

Definition TypeInstanceOptimized : Common.TMInstance :=
  {| Common.TemplateMonad := TemplateMonad
   ; Common.tmReturn:=@tmReturn
   ; Common.tmBind:=@tmOptimizedBind
   ; Common.tmFail:=@tmFail
   ; Common.tmFreshName:=@tmFreshName
   ; Common.tmLocate:=@tmLocate
   ; Common.tmLocateModule:=@tmLocateModule
   ; Common.tmLocateModType:=@tmLocateModType
   ; Common.tmCurrentModPath:=@tmCurrentModPath
   ; Common.tmQuoteInductive:=@tmQuoteInductive
   ; Common.tmQuoteUniverses:=@tmQuoteUniverses
   ; Common.tmQuoteConstant:=@tmQuoteConstant
   ; Common.tmMkInductive:=@tmMkInductive
   ; Common.tmExistingInstance:=@tmExistingInstance
   |}.

Definition TypeInstance : Common.TMInstance :=
  Eval hnf in TypeInstanceUnoptimized.

Local Set Universe Minimization ToSet.

Definition tmQuoteSort@{U t} : TemplateMonad@{t} sort
  := p <- @tmQuote@{t t} Prop (Type@{U} -> True);;
     match p with
     | tProd _ (tSort s) _ => ret s
     | _ => tmFail "Anomaly: tmQuote (Type -> True) should be (tProd _ (tSort _) _)!"%bs
     end.
Definition tmQuoteUniverse@{U t} : TemplateMonad@{t} Universe.t
  := s <- @tmQuoteSort@{U t};;
     match s with
     | sType u => ret u
     | _ => tmFail "Sort does not carry a universe (is not Type)"%bs
     end.
Definition tmQuoteLevel@{U t} : TemplateMonad@{t} Level.t
  := u <- tmQuoteUniverse@{U t};;
     match Universe.get_is_level u with
     | Some l => ret l
     | None => tmFail "Universe is not a level"%bs
     end.

Definition tmFix'@{a b t} {A : Type@{a}} {B : Type@{b}} (qtmFix' : Ast.term)
  (f : (A -> TemplateMonad@{t} B) -> (A -> TemplateMonad@{t} B))
  : A -> TemplateMonad@{t} B
  := f (fun a
        => tmFix <- tmUnquoteTyped
                     (Ast.term ->
                      ((A -> TemplateMonad@{t} B) -> (A -> TemplateMonad@{t} B))
                      -> A -> TemplateMonad@{t} B) qtmFix';;
           tmFix qtmFix' f a).
Definition tmFix@{a b t} {A : Type@{a}} {B : Type@{b}}
  (f : (A -> TemplateMonad@{t} B) -> (A -> TemplateMonad@{t} B))
  : A -> TemplateMonad@{t} B
  := f (fun a
        => (qA <- tmQuote@{t t} A;;
            qB <- tmQuote@{t t} B;;
            qa <- tmQuoteUniverse@{a _};;
            qb <- tmQuoteUniverse@{b _};;
            qt <- tmQuoteUniverse@{t _};;
            let self :=
              tConst (MPfile ["Core"; "TemplateMonad"; "Template"; "MetaRocq"],
                      "tmFix'")%bs [qa;qb;qt] in
            @tmFix'@{a b t} A B (mkApps self [qA; qB]) f a)).
