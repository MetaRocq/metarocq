Require Import Stdlib.Lists.List.
From MetaRocq.Utils Require Import bytestring utils.
From MetaRocq.Common Require Import UnivConstraintType Universes uGraph.
From MetaRocq.Common.LoopChecking Require Import UnivLoopChecking.
From MetaRocq.Template Require Import
     Ast
     Loader
     TemplateMonad.Extractable.
Import TemplateMonad.Extractable.

Definition time : forall {A} {B : A -> Type}, string -> (forall x : A, B x) -> forall x : A, B x :=
  fun A B s f x => f x.

Extract Constant time =>
  "(fun c f x -> let s = Caml_bytestring.caml_string_of_bytestring c in Tm_util.time (Pp.str s) f x)".

Open Scope bs_scope.

(** The valuation of the model is computed once. *)
Definition print_model (levels : LevelSet.t) (m : universe_model) : string :=
  let v := UnivLoopChecking.model_val m in
  print_list (fun l => string_of_level l ++ " -> " ++ string_of_nat (v l))
    nl (LevelSet.elements levels).

(** Check the universe constraints of the current environment with the loop-checking
    algorithm, building a model of them, or fail if they are inconsistent. *)
Definition check_universes : TM unit :=
  tmBind tmQuoteUniverses (fun ctx =>
  let levels := LevelSet.remove Level.lzero (fst ctx) in
  let cstrs := snd ctx in
  tmBind (tmMsg (string_of_nat (LevelSet.cardinal levels) ++ " universes and " ++
    string_of_nat (UnivConstraintSet.cardinal cstrs) ++ " constraints")) (fun _ =>
  match time "loop-checking" (push_uctx init_model) (levels, cstrs) with
  | Some m => tmMsg ("Model:" ++ nl ++ print_model levels m)
  | None => tmFail "The universe constraints are inconsistent"
  end)).

(** * Replaying a recorded universe workload

    A workload is recorded from a run of the safe checker (see
    [record_workload.py]): the universe contexts pushed in the universe model
    and the constraints checked, with the answers. Levels are recorded by their
    names. *)

Inductive rlevel := RZero | RVar (n : nat) | RGlobal (s : string).

Definition level_of_rlevel (l : rlevel) : Level.t :=
  match l with
  | RZero => Level.lzero
  | RVar n => Level.lvar n
  | RGlobal s => Level.level (UGlobal.of_string s)
  end.

(** Universes: a non-empty list of levels with offsets. *)
Definition runiv := ((rlevel * nat) * list (rlevel * nat))%type.

Definition universe_of_runiv (u : runiv) : UnivLvl.t :=
  let '((l, k), es) := u in
  List.fold_left (fun acc '(l, k) => UnivLvl.add (level_of_rlevel l, k) acc)
    es (UnivLvl.make (level_of_rlevel l, k)).

(** Constraints: [u <= v], or [u = v] when the flag is set. *)
Definition rcstr := (runiv * bool * runiv)%type.

Definition cstr_of_rcstr (c : rcstr) : UnivConstraint.t :=
  let '(u, eq, v) := c in
  (universe_of_runiv u,
   if eq then UnivConstraintType.ConstraintType.Eq
   else UnivConstraintType.ConstraintType.Le,
   universe_of_runiv v).

(** The global universe context, the local contexts pushed on top of it (e.g.
    of polymorphic definitions), and the distinct checks with their recorded
    answers and the number of times they were made. *)
Record workload := {
  w_levels : list rlevel;
  w_cstrs : list rcstr;
  w_locals : list (list rlevel * list rcstr);
  w_checks : list (rcstr * bool * nat) }.

Definition levelset_of (ls : list rlevel) : LevelSet.t :=
  LevelSet.remove Level.lzero
    (List.fold_left (fun s l => LevelSet.add (level_of_rlevel l) s)
      ls LevelSet.empty).

Definition cstrset_of (cs : list rcstr) : UnivConstraintSet.t :=
  List.fold_left (fun s c => UnivConstraintSet.add (cstr_of_rcstr c) s)
    cs UnivConstraintSet.empty.

(** Pushes each local context on the global model: the number of consistent
    ones. *)
Definition push_locals (m : universe_model)
  (locals : list (LevelSet.t * UnivConstraintSet.t)) : nat :=
  List.fold_left (fun n uctx =>
    match push_uctx m uctx with Some _ => S n | None => n end) locals 0.

(** Runs each check as many times as recorded: the number of valid checks,
    and of the answers that differ from the recorded ones. *)
Fixpoint repeat_check (m : universe_model) (c : UnivConstraint.t) (b : bool)
  (n : nat) (acc : nat * nat) : nat * nat :=
  match n with
  | 0 => acc
  | S n =>
    let r := UnivLoopChecking.check m c in
    let '(nvalid, ndiff) := acc in
    repeat_check m c b n
      (if r then S nvalid else nvalid,
       if (if r then b else negb b) then ndiff else S ndiff)
  end.

Definition run_checks (m : universe_model)
  (cs : list (UnivConstraint.t * bool * nat)) : nat * nat :=
  List.fold_left (fun acc '(c, b, n) => repeat_check m c b n acc) cs (0, 0).

Definition replay_workload (name : string) (w : workload) : TM unit :=
  let levels := levelset_of w.(w_levels) in
  let cstrs := cstrset_of w.(w_cstrs) in
  let locals := List.map (fun '(ls, cs) => (levelset_of ls, cstrset_of cs))
    w.(w_locals) in
  let checks :=
    List.map (fun '(c, b, n) => (cstr_of_rcstr c, b, n)) w.(w_checks) in
  tmBind (tmMsg (name ++ ": " ++ string_of_nat (LevelSet.cardinal levels) ++
    " universes, " ++ string_of_nat (UnivConstraintSet.cardinal cstrs) ++
    " constraints, " ++ string_of_nat (List.length locals) ++
    " local contexts and " ++
    string_of_nat (List.fold_left (fun k '(_, _, n) => k + n) checks 0) ++
    " checks (" ++ string_of_nat (List.length checks) ++ " distinct)"))
  (fun _ =>
  match time "enforcing" (push_uctx init_model) (levels, cstrs) with
  | None => tmFail "The universe constraints are inconsistent"
  | Some m =>
    let nlocals := time "local contexts" (push_locals m) locals in
    let '(nvalid, ndiff) := time "checking" (run_checks m) checks in
    tmMsg (string_of_nat nlocals ++ " consistent local contexts, " ++
      string_of_nat nvalid ++ " valid checks, " ++ string_of_nat ndiff ++
      " answers differing from the recorded ones")
  end).
