/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Hints
public import Inox.Certify.OpReadings
public import Inox.Certify.TermLets
public import Inox.Certify.MissingDefs
public import Inox.Certify.Trust
public import Inox.Certify.Used
public import Inox.Joined
public import Inox.Joined.MadeLams
public import Inox.Joined.NamedLams
public import Inox.Joined.NegInput
public import Inox.Joined.NamedFails
public import Inox.Joined.PerLinkCheck
public import Inox.Joined.ExtInput
public import Inox.BagInput.Check
public import Inox.Certify.LetVars
public import Inox.Certify.OwnVars
public import Inox.Certify.Reads
public import Inox.Certify.Cover
public import Inox.Rules.Arrange
public import Inox.Joined.ExtraCalls
public import Inox.Joined.Dispatchers
public import Inox.Certify.QuotCheck
public import Inox.Certify.QuotReads
public import Inox.QuotientRead
public import Inox.Certify.SelfsLaws
public import Inox.Certify.EncodedQuots
public import Inox.BagInput.EncodedDeclared
public import Inox.Joined.BuiltsTrivial
public import Inox.Joined.GenericCheck
public import Inox.BagInput.ContractsCheck
public import Inox.BagInput.MergeTyped
public import Inox.BagInput.Linked
public import Inox.BagInput.FnResults
public import Inox.BagInput.GuardedChecks
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The verdict on a certificate

`certify certificate` says whether a theorem that trusts nothing applies to the certificate, so
that the input that it reads has no solution (`Inox.Certify.certify_sound`). It makes every
choice that the verdict needs:

- how the script is read (`termSteps`): with or without the hints of the certificate's tables for
  tuples and function values (`hintsOf`), with the conclusions of negated instances as source
  expressions or without (`FnHints.negs`), and with the typings of the counterexamples closed
  through their unrolling or without (`FnHints.fold`);
- how the input is read: with the kinds of each of its readings (`readInputKinds`, `SigsAt`),
  and through the encoding of its bags (`encodedInput`);
- how the constructions of quotients are read, as the classes of the representations that they are
  given (`quotientRead`);
- the link of the input with the query: the certificate's lowering witness (`Link.choose`);
- which theorem: one arm for each theorem, whose checks are the hypotheses of the theorem that
  are computed.

Each choice is a hint. The theorems hold of any reading of the script and of any link, and the
readings of the input differ in their kinds only (`readInput_sigs`), so that the conclusion is of
one input, as `readInput` reads it.

`certifyWhy` is `certify` with what to say of the theorem that applies: `inox-solution` prints it.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox Inox.Bridge Inox.Semantics Inox.Joined
open Inox.Input (sectionOf)

/-! ## The readings -/

/-- The symbols of the script that stand for the variables of the input, by the lowering witness of
the certificate (the section `lowering`): a hint that nothing relies on (`FnHints.named`). -/
def loweredVars (certificate : Logos.Sexp) (checked : Checked) : List String :=
  let names := (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "names" :: ps) => ps.filterMap fun
      | .expr [.atom _, .atom b] => some b
      | _ => none
    | _ => []
  let isVar : Std.HashSet String := Std.HashSet.ofList <|
    (sectionOf certificate "solver-symbols").filterMap fun
      | .expr (.atom x :: .atom "variable" :: _) => some x
      | _ => none
  let declared : Std.HashSet String := Std.HashSet.ofList <|
    (allDeclarations checked).flatMap fun c => (declaredNames c).getD []
  (names.filter fun x => isVar.contains x && declared.contains x).eraseDups

/-- The constants of the script that give the codes of the uninterpreted functions of the program
that the input is read as, by the lowering witness: a hint too (`FnHints.codes`). Those that the
witness also names as the values of variables of the input, as where an uninterpreted function is read
as a variable at the type parameters of the input and the program calls it at others, are left out:
the script is then read with them as variables, which the link matches with those of the input. -/
def loweredCodes (certificate : Logos.Sexp) (checked : Checked) : List String :=
  match Inox.Joined.readLowering certificate checked with
  | some N => ((N.unints.map (·.2)).filter fun c => N.vars.all (·.2 != c)).eraseDups
  | none => []

/-- The functions that say where the applications of the function values of a type fail, each with the
one that the hints `fns` name as the function that applies these: the one that the hints name, or, where
the script has none, one of a name of its own, which the query doesn't call but the clauses of the
failures of the bodies of lambdas do. -/
def failPairs (fns : FnHints) : List (SmtEval.native_String × SmtEval.native_String) :=
  let fails := fns.fails.filterMap fun f => (fns.apps.find? fun a => beqFnTy a.2 f.2).map fun a => (f.1, a.1)
  fails ++ (fns.apps.filter fun a => fails.all (·.2 != a.1)).map fun a =>
    (a.1 ++ "$fails".toList.map Char.toNat, a.1)

/-- The class functions of the quotients that the table of the solver's symbols names, as Logos reads
them. The steps of a certificate may apply one that its query doesn't: there it is the identity
(`Inox.Joined.dfltBody`). -/
def classFunNames (certificate : Logos.Sexp) (checked : Checked) : List String :=
  let gs := (Input.sectionOf certificate "solver-symbols").filterMap fun
    | .expr (.atom g :: .atom "quotient-class" :: _) => some g
    | _ => none
  if gs.isEmpty then [] else (logosNames checked gs).map (·.2)

/-- The functions of the sources `srcs` that call themselves, by others too. -/
def recFuns (srcs : List Logos.Sexp) : List String :=
  let ds := srcs.filterMap fun c => match sourceHead c, c with
    | some f, .expr [_, _, b] => some (f, b)
    | _, _ => none
  let fs := ds.map (·.1)
  let calls := ds.map fun (f, b) => (f, fs.filter (mentionsAtomS · b))
  let next (gs : List String) := (gs ++ gs.flatMap fun g => (calls.lookup g).getD []).eraseDups
  fs.filter fun f => (fs.foldl (fun gs _ => next gs) ((calls.lookup f).getD [])).contains f

/-- Functions of names that the script doesn't have that say where the calls of the functions of its sources that call
themselves have no value, each with the one of these, where the script applies codes (`FnHints.noVals`): the lambdas
may call these, whose applications fail where the calls have no value. -/
def noValHints (checked : Checked) (codes : Bool) : List (Id × Id) :=
  if !codes then [] else
  let gs := recFuns checked.sources
  if gs.isEmpty then [] else
  (logosNames checked gs).zipIdx.map fun (p, i) =>
    (Inox.Bridge.idOf (native_uconst_id (1000000 + i)), p.2)

/-- The hints of the certificate's tables, with the names that Logos reads the symbols of the
function values with, and with the symbols of the variables of the input (`loweredVars`), of the
codes of its uninterpreted functions (`loweredCodes`) and of the lambdas that only the bodies of its lambdas
mention (`Inox.Joined.innerTemplateLams`, `Inox.Joined.unstatedCodes`), and with the functions of the constant maps and of the classes of quotients. -/
def namedHints (certificate : Logos.Sexp) (checked : Checked) : FnHints :=
  let fns := fnHints certificate
  let syms := fns.vars ++ fns.apps ++ fns.fails ++ fns.ords
  let names := if syms.isEmpty then {} else
    logosNames checked (syms.map fun p => String.ofList (p.1.map Char.ofNat))
  let named (l : List (SmtEval.native_String × FnTy)) := l.filterMap fun p =>
    (names.lookup (String.ofList (p.1.map Char.ofNat))).map fun y => (y.toList.map Char.toNat, p.2)
  { vars := named fns.vars, apps := named fns.apps, fails := named fns.fails,
    ords := named fns.ords, fields := fns.fields, named := loweredVars certificate checked,
    codes := loweredCodes certificate checked,
    inner := ((Inox.Joined.innerTemplateLams certificate).map (·.1) ++ Inox.Joined.unstatedCodes certificate).eraseDups,
    noVals := noValHints checked !fns.apps.isEmpty,
    consts := constFunNames checked ++ classFunNames certificate checked }

/-- The hints `fns` without the tables of the function values, whose codes are then integers: the
symbols of the variables of the input, of the codes of its uninterpreted functions, of the constant maps and
of the lambdas in the bodies of its lambdas, and which functions say where the applications of codes fail (`failPairs`). -/
def codeHints (fns : FnHints) : FnHints :=
  { named := fns.named, codeFails := failPairs fns, codes := fns.codes, inner := fns.inner,
    consts := fns.consts, noVals := fns.noVals }

/-- The hints of the readings of the script: the plain ones (`codeHints`), and, where the
certificate's tables name datatypes of tuples or function values, these (`namedHints`), and, where
they name both, the tuples alone, whose components of types of function values are then the integers
of their codes. -/
def hintsOf (certificate : Logos.Sexp) (checked : Checked) :
    List (List SmtEval.native_String × FnHints) :=
  let tups := tupleNames certificate
  let fns := fnHints certificate
  let noFns := fns.vars.isEmpty && fns.apps.isEmpty && fns.ords.isEmpty && fns.fields.isEmpty
  let fns' := namedHints certificate checked
  let plain := codeHints fns'
  ([], plain) :: if tups.isEmpty && noFns then [] else
    let tups' := tups.map fun s => s.toList.map Char.toNat
    (tups', fns') :: (if tups.isEmpty || noFns then [] else [(tups', plain)])

/-- The kinds of the readings of the input other than the default one (`readInput`): those of
Booleans, sets and maps for the parameters and the results of its functions, and also those of the datatypes
of the instances of datatypes with type parameters. -/
def kindReadings : List (Bool × Bool) := [(true, false), (true, true)]

/-- The input `R0` with the kinds of the other readings, where they are read. -/
def kindInputsAll (R0 : InputRead) (sigsAt : SigsAt) : List InputRead :=
  kindReadings.filterMap fun (sk, gd) => match sigsAt sk gd with
    | .ok sigs => some { R0 with sigs, reading := (sk, gd) }
    | .error _ => none

/-- The kinds of functions that `a` and `b` list are the same. -/
def sigsEqB (a b : List (Id × List Inox.Lowered.LK × Inox.Lowered.LK)) : Bool :=
  a.length == b.length && (a.zip b).all fun ((f, ks, k), (g, ks', k')) => f == g && Inox.Lowered.LK.eqBs ks ks' && k.eqB k'

/-- `kindInputsAll`, without the second of two inputs whose functions have the same kinds: no check tells the two
apart, and each costs as much time. -/
def kindInputs (R0 : InputRead) (sigsAt : SigsAt) : List InputRead :=
  match kindInputsAll R0 sigsAt with
  | [R, R'] => if sigsEqB R.sigs R'.sigs then [R] else [R, R']
  | Rs => Rs

theorem kindInputs_all {R0 R : InputRead} {sigsAt : SigsAt} (h : R ∈ kindInputs R0 sigsAt) :
    R ∈ kindInputsAll R0 sigsAt := by
  unfold kindInputs at h
  split at h
  · next hk =>
    rw [hk]
    split at h
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
    · exact h
  · exact h

/-- The readings of the input: the default one, `R0`, it with the steps of its simplifications
as they are written, `plain`, and it with the kinds of the others where they are read. -/
def inputReadingsAll (R0 : InputRead) (sigsAt : SigsAt) (plain : List (Expr × List Simplified.Step)) :
    List InputRead :=
  R0 :: { R0 with simps := plain } :: kindInputs R0 sigsAt

/-- The simplifications `a` and `b` are the same steps of the same expressions. -/
def simpsEqB (a b : List (Expr × List Simplified.Step)) : Bool :=
  a.length == b.length && (a.zip b).all fun ((e, ss), (e', ss')) => exprBeq e e' && ss.length == ss'.length &&
    (ss.zip ss').all fun (s, s') => s.rule == s'.rule && s.pos == s'.pos && exprBeq s.result s'.result

/-- No check tells the reading `R` of the input apart from `R0`: the two have the same kinds of functions and the same
simplifications, and where only one reads the kinds of sets and maps, no function has type parameters, sets or maps. -/
def sameReading (R0 R : InputRead) : Bool :=
  sigsEqB R0.sigs R.sigs && simpsEqB R0.simps R.simps && (R0.reading.1 == R.reading.1 ||
    R.funs.all fun | .FunDef _ tps _ pts u _ => tps.isEmpty && (u :: pts).all fun T => !(Inox.Input.partsTy T).any fun
      | .SetType _ | .MapType _ _ => true
      | _ => false)

/-- `inputReadingsAll`, without those that no check tells apart from the default one: each costs as much time. -/
def inputReadings (R0 : InputRead) (sigsAt : SigsAt) (plain : List (Expr × List Simplified.Step)) :
    List InputRead :=
  match inputReadingsAll R0 sigsAt plain with
  | R :: Rs => R :: Rs.filter (!sameReading R ·)
  | [] => []

theorem inputReadings_all {R0 R : InputRead} {sigsAt : SigsAt} {plain : List (Expr × List Simplified.Step)}
    (h : R ∈ inputReadings R0 sigsAt plain) : R ∈ inputReadingsAll R0 sigsAt plain := by
  unfold inputReadings at h
  split at h
  · next hk =>
    rw [hk]
    rcases List.mem_cons.mp h with h | h
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons.mpr (.inr (List.mem_filter.mp h).1)
  · cases h

/-! ## The arms -/

/-- `some why` where `b`. -/
def arm (b : Bool) (why : String) : Option String := if b then some why else none

/-- The choices of what the targets of the steps mean in the intended model: that the calls that
they start give values, where these are known, or, for none of them, that one of their blockers
holds. -/
def startChoices (r : TermSteps) : List (List (Term × Term)) :=
  if r.starts.isEmpty then [[]] else [r.starts, []]

/-- Whether the query of `r` reads as expressions of its program, and `L` links these with the input
`R`: what the rules theorem has of the input. Where the classes of function values go by results, the
link reads types of function values that these speak of (`perLinkOk`). -/
def linkedCheck [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  sourceCheck r && predsCheckP (linkQuants R r L) r && linkCheck R r L && typedCheck R r L && fnTCheck R r L &&
    perLinkOk R L

/-- The marks of the functions of `r` that pass the checks that their calls never get stuck
(`safeCheck`, `safeFree`), given that the calls of those marked don't: the equations with theirs, and
the names of the others that have one. -/
def keptMarks [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List Equation × List Id :=
  let D := dataOf r
  let S := sigsR r
  (r.equations.map fun e => { e with safe := e.safe && safeCheck D S e },
    (((freeSigs r).zip (freeBodies R r L)).filter fun (s, b) =>
      s.safe && safeFree r L s b (fun g => L.quots.isSome && L.neverStuck R g)).map (·.1.name))

read_once keptMarks

/-- `r` with the marks that its functions never get stuck of those that don't, given that the calls
of those marked don't (`safeCheck`, `safeFree`): those that don't pass lose their marks until none
does, in at most `n` rounds. The checks of `sourceCheck` and of the link read the marks, so that
nothing is to be shown of them here. -/
def markRound [TypedLams] (R : InputRead) (L : Link) : Nat → TermSteps → TermSteps
  | 0, r => { r with equations := r.equations.map fun e => { e with safe := false }, safe := [] }
  | n + 1, r =>
    let (equations, safe) := keptMarks R r L
    if equations.map (·.safe) == r.equations.map (·.safe) && safe.length == r.safe.length then r
    else markRound R L n { r with equations, safe }

/-- The marks change nothing that the assumptions of the proof depend on. -/
theorem markRound_fields [TypedLams] (R : InputRead) (L : Link) : ∀ (n : Nat) (r : TermSteps),
    (markRound R L n r).assums = r.assums ∧ (markRound R L n r).trusted = r.trusted
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, r => by
    simp only [markRound]
    split
    · exact ⟨rfl, rfl⟩
    · exact markRound_fields R L n _

/-- The functions of the query whose equations may have their bodies without the checks of their
results (`Equation.bare`): where functions are total and the link has no quotients, those that the
link lowers a function of the input with a contract to, whose results the contract then gives. -/
def bareNames (R : InputRead) (L : Link) : List Id :=
  if R.total && L.quots.isNone then R.contracts.flatMap fun d => (L.callInsts d.f).filterMap fun o =>
    match (L.sig R).funs d.f o with
    | some (g, _, _) => if Inox.Joined.contractFun R d (o.getD []) then some g else none
    | none => none
  else []

/-- `r` with its functions that never get stuck marked: those that its equations define, and those
that the link lowers from the input, and its class functions and dispatchers of total functions where it has quotients. Those of
the equations that are `answered` aren't marked where it has none. The bodies of the functions read the calls of its predicates as
propositions. Where `bare` holds, the equations of `bareNames` have bodies without the checks of their
results (`Equation.bare`). -/
def markSafe [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) (bare : Bool := true) : TermSteps :=
  let props := ((sigsOf r.equations).filter (·.prop)).map (·.name)
  let bs := if bare then bareNames R L else []
  let equations := r.equations.map fun e =>
    { e with safe := L.quots.isSome || !e.answered, props, bare := !e.refs.isEmpty && bs.contains (sigOf e).name }
  let fs := (freeSigs r).map (·.name)
  let safe := if L.quots.isSome then fs.filter fun g => L.neverStuck R g || !L.answers g && !L.absFn g else fs
  markRound R L (equations.length + safe.length + 1) { r with equations, safe }

/-- The Boolean constants of the conjunctions and disjunctions of `t`. -/
def boolConsts : Eo.Term → List Eo.Term
  | .Apply (.Apply (.UOp .and) a) b | .Apply (.Apply (.UOp .or) a) b => boolConsts a ++ boolConsts b
  | t@(.UConst _ .Bool) => [t]
  | _ => []

/-- Definitions of the failures of the calls that no step unfolds, which the bodies of lambdas have:
the clause `(=> b (= f g))` of the dispatch of an application to a lambda says that the application
fails, `f`, where the body of the lambda does, `g`. Where `g` is defined by a failure that nothing
defines, this is `f`. -/
def failDefs (r : TermSteps) : List Step :=
  let consts := r.fresh.map Step.const
  let defs := r.fresh.filterMap fun st => match st with
    | .define c rhs | .defineGuarded c _ rhs => some (c, rhs)
    | _ => none
  let query : Std.HashSet Nat := r.base.foldl uconsts {}
  (r.facts.zip r.kinds).foldl (fun acc (t, k, _) => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) f) g) =>
      if k != "DispatchFailure" || !consts.contains f then acc else
      match ((defs.lookup g).map boolConsts).getD [] |>.filter fun u =>
          !consts.contains u && !((constNumber u).any query.contains) && acc.all (·.const != u) with
      | [u] => acc ++ [.define u f]
      | _ => acc
    | _ => acc) []

/-- The Boolean constants of the connectives of `t`, in their order. -/
def boolAtoms : Eo.Term → List Eo.Term
  | .Apply (.Apply (.UOp _) a) b => boolAtoms a ++ boolAtoms b
  | .Apply (.UOp .not) a => boolAtoms a
  | t@(.UConst _ .Bool) => [t]
  | _ => []

/-- The type of functions `T`, of Booleans. -/
def boolFunTy : Eo.Term → Eo.Term
  | .Apply (.Apply .FunType A) B => .Apply (.Apply .FunType A) (boolFunTy B)
  | _ => .Bool

/-- The call `t` of a function that the pairs `ns` have one for that says where its calls have no value, as the call of
this one. -/
def noValCall (ns : List (Id × Id)) (t : Eo.Term) : Option Eo.Term :=
  let h := head t
  match h, headOf (__eo_to_smt h) with
  | .UConst _ T, some g => (ns.zipIdx.find? (·.1.2 == Inox.Bridge.idOf g)).bind fun (p, i) =>
      let F : Eo.Term := .UConst (1000000 + i) (boolFunTy T)
      if (headOf (__eo_to_smt F)).any (Inox.Bridge.idOf · == p.1) then some (args t |>.foldl .Apply F) else none
  | _, _ => none
where
  /-- The function of an application. -/
  head : Eo.Term → Eo.Term
    | .Apply f _ => head f
    | t => t
  /-- The arguments of an application. -/
  args : Eo.Term → List Eo.Term
    | .Apply f a => args f ++ [a]
    | _ => []

/-- The calls in `t` of functions that `noValCall` gives the failures of, in their order. -/
def noValCalls (ns : List (Id × Id)) : Eo.Term → List (Eo.Term × Eo.Term)
  | t@(.Apply f a) => noValCalls ns f ++ noValCalls ns a ++ ((noValCall ns t).map (t, ·)).toList
  | _ => []

/-- Definitions of the failures of the calls that no step unfolds, by the functions that say where the calls have no value
(`FnHints.noVals`). Where a call doesn't fail, `(not f)`, it is the instance of its body, and a step defines `f` by the
failures of the calls of the body: those that neither a step defines nor a clause unfolds are those of the
calls of the body that no clause unfolds, in the order of both. -/
def noValDefs (r : TermSteps) : List Step :=
  if r.fns.noVals.isEmpty then [] else
  let consts := r.fresh.map Step.const
  let defs := r.fresh.filterMap fun st => match st with
    | .define c rhs | .defineGuarded c _ rhs => some (c, rhs)
    | _ => none
  let query : Std.HashSet Nat := r.base.foldl uconsts {}
  let unfolded := r.facts.filterMap instOf
  (unfolded.foldl (fun acc (f, _, b) => match defs.lookup f with
    | none => acc
    | some d =>
      let fs := ((boolAtoms d).filter fun u => !consts.contains u && (acc.lookup u).isNone &&
        unfolded.all (·.1 != u) && !((constNumber u).any query.contains)).eraseDups
      let cs := (noValCalls r.fns.noVals (expand defs 4 b)).eraseDups.filter fun c => unfolded.all (·.2.1 != c.1)
      if fs.length == cs.length then acc ++ fs.zip (cs.map (·.2)) else acc) []).map fun (u, c) => .define u c
where
  /-- The failure, the call and the body of a clause that unfolds a call. -/
  instOf : Eo.Term → Option (Eo.Term × Eo.Term × Eo.Term)
    | .Apply (.Apply (.UOp .imp) (.Apply (.UOp .not) f@(.UConst _ .Bool))) (.Apply (.Apply (.UOp .eq) c) b) => some (f, c, b)
    | .Apply (.Apply (.UOp .imp) _) t => instOf t
    | _ => none
  /-- The term with the constants of steps replaced by what these define them as. -/
  expand (defs : List (Eo.Term × Eo.Term)) : Nat → Eo.Term → Eo.Term
    | _, t@(.UConst _ .Bool) => t
    | n + 1, .Apply f a => .Apply (expand defs (n + 1) f) (expand defs (n + 1) a)
    | n + 1, t@(.UConst _ _) => ((defs.lookup t).map (expand defs n)).getD t
    | _, t => t

/-- The function of the failures of the applications that `h` dispatches, whose parameters are those of `h`,
with the type of its results: the constant that a term of `r` applies. -/
def failHead? (r : TermSteps) (h : Eo.Term) : Option Eo.Term :=
  let D := dataOf r
  let S := sigsR r
  -- that of the applications of codes, or of function values
  let named := r.fns.codeFails.filterMap fun (f, g) =>
    if headOf (__eo_to_smt h) == some g then some f else none
  let typed := (S.filter fun s => __eo_to_smt h == .UConst (nm s.name) (s.toDef D).ty).flatMap fun s =>
    (S.filter fun sF => sF.fail && tysBeq (sF.params.map Prod.snd) (s.params.map Prod.snd)).map (nm ·.name)
  match named ++ typed with
  | [] => none
  | f :: _ => (r.facts ++ r.fresh.flatMap Step.parts).findSome? (findHead f)
where
  /-- The constant of `t` of the name `u`. -/
  findHead (u : native_String) : Eo.Term → Option Eo.Term
    | .Apply f a => findHead u f <|> findHead u a
    | t@(.UConst _ _) => if headOf (__eo_to_smt t) == some u then some t else none
    | _ => none

/-- The function of an application, with its arguments. -/
def appSpine : Eo.Term → Eo.Term × List Eo.Term
  | .Apply f a => let (h, as) := appSpine f; (h, as ++ [a])
  | t => (t, [])

/-- The failures of the applications of the copies of lambdas, the constants `c` that a step `(= c u)` defines
as the lambda `u` (`lambdaCopies`): the constant `f` of each clause `(=> b (=> (not f) (= (h c ws) t)))` that
unfolds one, with the application `(F c ws)` of the function of the failures (`failHead?`). -/
def copyFails (r : TermSteps) : List (Eo.Term × Eo.Term) :=
  let copies := r.fresh.filterMap fun st => match st with
    | .define c (.UConst _ _) => if r.lambdas.any (·.args.head? == some c) then some c else none
    | _ => none
  if copies.isEmpty then [] else
  let query : Std.HashSet Nat := r.base.foldl uconsts {}
  (r.facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .imp) (.Apply (.UOp .not) f@(.UConst _ _)))
        (.Apply (.Apply (.UOp .eq) app) _)) =>
      match appSpine app with
      | (h, c :: ws) => if copies.contains c && !((constNumber f).any query.contains) then
          (failHead? r h).map fun F => (f, (c :: ws).foldl .Apply F) else none
      | _ => none
    | _ => none).eraseDups

/-- `r` where the failures of the applications of the copies of lambdas (`copyFails`) are defined as those of
the applications of lambdas are, by the function of the failures. The solver compares two lambdas by
their bodies at arguments of its own, as those of copies, since the query may make the lambdas themselves
equal, and it defines the failure of a copy by that of the body: this clause is then a fact. -/
def copyDefs (r : TermSteps) : TermSteps :=
  let fails := copyFails r
  let consts := r.fresh.map Step.const
  let more := r.fresh.flatMap fun st => match st with
    | .defineGuarded c _ _ => if (fails.lookup c).isSome then st.clauses else []
    | _ => []
  { r with
    fresh := (r.fresh.map fun st => match st with
        | .defineGuarded c _ _ => match fails.lookup c with
          | some a => .define c a
          | none => st
        | _ => st) ++ (fails.filter fun f => !consts.contains f.1).map fun f => .define f.1 f.2
    facts := more ++ r.facts
    kinds := more.map (fun _ => ("Unfold", Logos.Sexp.atom "failure")) ++ r.kinds
    tags := more.map (fun _ => none) ++ r.tags }

/-- Whether the constant `c` is the conclusion of an implication in `t`. -/
def impOf (c : Eo.Term) : Eo.Term → Bool
  | .Apply (.Apply (.UOp .imp) _) b => b == c || impOf c b
  | .Apply f a => impOf c f || impOf c a
  | _ => false

/-- The constants that the steps of `r` define as `true`, under any guards, and have implications of in other definitions. -/
def trueConsts (r : TermSteps) : List Eo.Term := r.fresh.filterMap fun st => match st with
  | .define c (.Boolean true) | .defineGuarded c _ (.Boolean true) =>
    if r.fresh.any fun | .define _ u | .defineGuarded _ _ u => impOf c u | _ => false then some c else none
  | _ => none

/-- The term `t` where the implications of the constants `cs`, which are true, are `true`. -/
def impTrue (cs : List Eo.Term) : Eo.Term → Eo.Term
  | .Apply (.Apply (.UOp .imp) a) b => if cs.contains b then .Boolean true else
      .Apply (.Apply (.UOp .imp) a) (impTrue cs b)
  | .Apply f a => .Apply (impTrue cs f) (impTrue cs a)
  | t => t

/-- `r` where the constants that steps define as `true` under guards are `true` anywhere, and the definitions that have
implications of these lack them, if some do. The result of a check of a function value is such a constant, and the one of a check that
the instance of a quantifier makes may enable this instance: without the implication its definition isn't
circular. The clauses of the steps are then facts. -/
def trueDefs (r : TermSteps) : Option TermSteps :=
  let cs := trueConsts r
  let new (st : Step) : Step := match st with
    | .define c u => .define c (impTrue cs u)
    | .defineGuarded c g u => if cs.contains c then .define c u else .defineGuarded c g (impTrue cs u)
    | st => st
  let old := r.fresh.filter fun st => match st with
    | .define _ u => impTrue cs u != u
    | .defineGuarded c _ u => cs.contains c || impTrue cs u != u
    | _ => false
  let more := old.flatMap Step.clauses
  if old.all fun st => cs.contains st.const then none else
    some { r with
      fresh := r.fresh.map new
      facts := more ++ r.facts
      kinds := more.map (fun _ => ("Define", Logos.Sexp.atom "true")) ++ r.kinds
      tags := more.map (fun _ => none) ++ r.tags }

theorem trueDefs_same {r r' : TermSteps} (h : trueDefs r = some r') :
    r'.assums = r.assums ∧ r'.trusted = r.trusted := by
  unfold trueDefs at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- Whether the term `t` is an implication of the constant `c`, or of implications of it. -/
def premOf (c : Eo.Term) : Eo.Term → Bool
  | .Apply (.Apply (.UOp .imp) a) b => a == c || premOf c b
  | _ => false

/-- `r` with the facts that the premises of the instances that steps define are true where these are, if some steps define
these premises: such as that the counterexample of a quantifier is of the type that this ranges over. The facts of where
the query has an instance follow from these. -/
def premFacts (r : TermSteps) : Option TermSteps :=
  let more := (r.fresh.filterMap fun st => match st with
    | .defineGuarded c g _ =>
      if r.fresh.any fun | .define _ u | .defineGuarded _ _ u => premOf c u | _ => false then some (Extend.mkImp g c) else none
    | _ => none).filter (!r.facts.contains ·)
  if more.isEmpty then none else
    some { r with
      facts := more ++ r.facts
      kinds := more.map (fun _ => ("Define", Logos.Sexp.atom "true")) ++ r.kinds
      tags := more.map (fun _ => none) ++ r.tags }

theorem premFacts_same {r r' : TermSteps} (h : premFacts r = some r') :
    r'.assums = r.assums ∧ r'.trusted = r.trusted := by
  unfold premFacts at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- Whether `t` reads a field of a call `f e`. -/
def readsCall : Eo.Term → Bool
  | .Apply f a =>
    (match __eo_to_smt f, a with
      | .DtSel _ _ _ _, .Apply _ _ => match (appSpine a).1 with
        | .UConst _ _ => true
        | _ => false
      | _, _ => false) || readsCall f || readsCall a
  | _ => false

/-- `r` where a constant that a step defines, and that one fact `(=> g (= c e))` defines too, is that of the
fact. The source of a call on a call `f (g x)` reads the class that `g x` is, and the solver the construction
that the body of `g` makes, of which `g x` is the class: these have the same results, but are not the same
representation. None where no definition reads such a call (`readsCall`), or where the new definitions have no order. -/
def factDefs (r : TermSteps) : Option TermSteps :=
  let given : Std.HashMap Nat (List Eo.Term) := r.facts.foldl (fun m t => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c) e) => match constNumber c with
      | some i => m.insert i (e :: m.getD i [])
      | none => m
    | _ => m) {}
  let new (st : Step) : Option Step := match st with
    | .define c e => match ((constNumber c).map (given.getD · [])).getD [] |>.eraseDups with
      | [e'] => if e' == e || (e' matches .UConst _ _) then none else some (.define c e')
      | _ => none
    | _ => none
  if r.fresh.all fun st => match st, new st with
    | .define _ e, some _ => !readsCall e
    | _, _ => true
  then none else
    let (fresh, n) := orderStepsPlaced (r.fresh.map fun st => (new st).getD st)
    if n == fresh.length then some { r with fresh } else none

theorem factDefs_same {r r' : TermSteps} (h : factDefs r = some r') :
    r'.assums = r.assums ∧ r'.trusted = r.trusted := by
  unfold factDefs at h
  dsimp only at h
  split at h
  · cases h
  · split at h <;> cases h
    exact ⟨rfl, rfl⟩

/-- `r` with a definition for each constant that no step defines and that two facts `(=> g (= c e))` or more define, all
as the same `e`: the source expressions of two instances, or two places of one, may share the construction of a value of a
quotient. None where there are none, or where the new definitions have no order. -/
def sharedDefs (r : TermSteps) : Option TermSteps :=
  let defs := r.facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c) e) => if (constNumber c).isSome then some (c, e) else none
    | _ => none
  let names := addClauseNames {} r.base
  let new := (defs.map (·.1)).eraseDups.filterMap fun c => match (defs.filter (·.1 == c)).map (·.2) with
    | e :: e' :: es =>
      if (e' :: es).all (· == e) && !(e matches .UConst _ _) && !r.fresh.any (·.const == c) &&
          (match asConst (__eo_to_smt c) with
            | some (s, T) => !names.contains s && keepsB r.equations s T
            | none => false) then some (Step.define c e) else none
    | _ => none
  if new.isEmpty then none else
    let (fresh, n) := orderStepsPlaced (r.fresh ++ new)
    if n == fresh.length then some { r with fresh } else none

theorem sharedDefs_same (r : TermSteps) :
    ((sharedDefs r).getD r).assums = r.assums ∧ ((sharedDefs r).getD r).trusted = r.trusted := by
  unfold sharedDefs
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- The steps `r`, before them those with the definitions of the facts (`factDefs`) if `facts`. -/
def defChoices (facts : Bool) (r : TermSteps) : List TermSteps :=
  (if facts then (factDefs r).toList else []) ++ [r]

theorem defChoices_same {facts : Bool} {r r' : TermSteps} (h : r' ∈ defChoices facts r) :
    r'.assums = r.assums ∧ r'.trusted = r.trusted := by
  rcases List.mem_append.mp h with h | h
  · split at h
    · exact factDefs_same (Option.mem_toList.mp h)
    · cases h
  · cases List.mem_singleton.mp h
    exact ⟨rfl, rfl⟩

/-- `r` with only the counterexamples of the query that are shown to be ones (`okSkolems`): the others are read as
any constants. -/
def keepOk (r : TermSteps) : TermSteps := { r with skolems := okSkolems r }

theorem keepOk_same (r : TermSteps) : (keepOk r).assums = r.assums ∧ (keepOk r).trusted = r.trusted := ⟨rfl, rfl⟩

/-- `r` with only the guards of instances of quantifiers that are typing symbols of the link `L` in its steps too: the steps
in their last form may read other functions. -/
def keepGuards (R : InputRead) (L : Link) (r : TermSteps) : TermSteps :=
  { r with guards := r.guards.filter (L.guardSyms R r).contains }

theorem keepGuards_same (R : InputRead) (L : Link) (r : TermSteps) :
    (keepGuards R L r).assums = r.assums ∧ (keepGuards R L r).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The steps of `r` as the rules read them, with the input `R` that `L` links with its query, for
each choice of the meanings of their targets (`startChoices`): with the functions that never get
stuck marked (`markSafe`), the typing symbols of the link as guards of the instances of quantifiers,
and in an order where each target comes with what it means (`arranged`), and then with the values of
instances read as false where the solver doesn't reach their quantifiers (`strictInsts`). The counterexamples of the query that aren't shown to be ones are read as any
constants (`keepOk`), and so are the guards that the link doesn't have of them (`keepGuards`). The failures that nothing defines have the definitions of `failDefs`, and those of
the copies of lambdas those of `copyDefs`. The equations of `bareNames` keep the checks of their results
first, and then lose them, so that they may be marked as never getting stuck. -/
def choicesOn [TypedLams] [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List TermSteps :=
  let r := copyDefs { r with fresh := r.fresh ++ failDefs r }
  let r := { r with fresh := r.fresh ++ noValDefs r }
  ([false] ++ if (bareNames R L).isEmpty then [] else [true]).flatMap fun b =>
  let rm := markSafe R r L b
  let rg : TermSteps := { rm with guards := L.guardSyms R rm }
  let rs := (startChoices r).map fun starts => { rg with starts }
  (rs ++ rs.filterMap Inox.Rules.strictInsts).map fun r => keepOk (keepGuards R L (Inox.Rules.arranged r))

/-- Whether the input `R` has quantifiers to name the constants of (`InputRead.opened`) and lambdas: another arm names these
(`existsWhy`), so that the last choices needn't be tried before. -/
def opensLams [ByResults] (R : InputRead) : Bool :=
  R.opened.vars.length != R.vars.length && R.opened.query.any fun q => !(Inox.Joined.lamsIn 1000 q).isEmpty

/-- Whether a constraint of the input `R` has a quantifier, in its connectives. -/
def hasQuants (R : InputRead) : Bool :=
  R.query.any fun q => (Inox.Joined.propQs 1000 q).any fun | .Forall _ _ => true | _ => false

/-- `choicesOn` of the steps `r`, and where the intended model of these isn't shown to exist, also of those of
`trueDefs`, and then of those of `premFacts`, if the input has quantifiers (`hasQuants`) and none to open (`opensLams`). -/
def choicesOf [TypedLams] [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List TermSteps :=
  let rs := choicesOn R r L
  (match trueDefs r with
  | none => rs
  | some r' => if rs.any Inox.Rules.intendedCheckAny then rs else rs ++ choicesOn R r' L) ++
    match premFacts r with
    | none => []
    | some r' => if hasQuants R && !opensLams R then choicesOn R r' L else []

theorem copyDefs_same (r : TermSteps) :
    (copyDefs r).assums = r.assums ∧ (copyDefs r).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The choices only change the steps, the facts and what the rules read. -/
theorem choicesOn_same [TypedLams] [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOn R r L) :
    r'.assums = (markSafe R r L).assums ∧ r'.trusted = (markSafe R r L).trusted := by
  have key : ∀ (b : Bool) (r0 : TermSteps), (markSafe R r0 L b).assums = r0.assums ∧
      (markSafe R r0 L b).trusted = r0.trusted := fun b r0 => by
    simp only [markSafe, markRound_fields, and_self]
  obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
  have hr := key b
    (let r := copyDefs { r with fresh := r.fresh ++ failDefs r }; { r with fresh := r.fresh ++ noValDefs r })
  have hb := copyDefs_same { r with fresh := r.fresh ++ failDefs r }
  obtain ⟨r1, h1, rfl⟩ := List.mem_map.mp h
  rw [(keepOk_same _).1, (keepOk_same _).2, (keepGuards_same R L _).1, (keepGuards_same R L _).2, Inox.Rules.arranged_assums, Inox.Rules.arranged_trusted, (key true r).1, (key true r).2]
  replace hr := And.intro (hr.1.trans hb.1) (hr.2.trans hb.2)
  rcases List.mem_append.mp h1 with h1 | h1
  · obtain ⟨starts, -, rfl⟩ := List.mem_map.mp h1
    exact hr
  · obtain ⟨r2, h2, h1⟩ := List.mem_filterMap.mp h1
    obtain ⟨starts, -, rfl⟩ := List.mem_map.mp h2
    obtain ⟨ha, ht, -⟩ := Inox.Rules.strictInsts_same h1
    exact ⟨ha.trans hr.1, ht.trans hr.2⟩

@[inherit_doc choicesOn_same]
theorem choicesOf_same [TypedLams] [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOf R r L) :
    r'.assums = (markSafe R r L).assums ∧ r'.trusted = (markSafe R r L).trusted := by
  have key : ∀ {r1 : TermSteps}, r1.assums = r.assums ∧ r1.trusted = r.trusted → r' ∈ choicesOn R r1 L →
      r'.assums = (markSafe R r L).assums ∧ r'.trusted = (markSafe R r L).trusted := fun h1 h => by
    have h2 := choicesOn_same h
    simp only [markSafe, markRound_fields] at h2 ⊢
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  unfold choicesOf at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · exact choicesOn_same h
    · next r1 h1 =>
      split at h
      · exact choicesOn_same h
      · exact (List.mem_append.mp h).elim choicesOn_same (key (trueDefs_same h1))
  · split at h
    · cases h
    · next r1 h1 =>
      split at h
      · exact key (premFacts_same h1) h
      · cases h

/-- The arm `f` of the steps `r` and the link `L`, or else of these with the functions that apply codes
that the bodies of the free functions call and that the certificate doesn't have (`Link.withDispatchers`). -/
def withDispatchers (R : InputRead) (r : TermSteps) (L : Link) (f : TermSteps → Link → Option String) :
    Option String :=
  f r L <|> (L.withDispatchers R r).bind fun r => f r L

/-- The arm `f` of the steps `r` and the link `L`, or else of these with the functions of the input that
the certificate doesn't have (`Link.withCalls`), where its functions call some: the recursive ones, or all, as
calls at arguments other than variables aren't inlined; each with the functions that apply codes that
the certificate doesn't have (`withDispatchers`). If `eqvs` and the certificate doesn't have the equivalences of
some quotients (`missingEqvs`), with these first, as no fact about such a quotient holds without them. -/
def withCalls (R : InputRead) (r : TermSteps) (L : Link) (f : TermSteps → Link → Option String)
    (eqvs : Bool := false) : Option String :=
  let calls := fun (all, eqvs) => (L.withCalls R r all eqvs).bind fun p => withDispatchers R p.1 p.2 f
  (if eqvs && !(missingEqvs R L).isEmpty then [(false, true), (true, true)] else []).findSome? calls <|>
    withDispatchers R r L f <|> [(false, false), (true, false)].findSome? calls

/-- The number of the variables of `R` whose function values are of `InputRead.CallsTyped`: all of them
where `own` says so, and none otherwise. -/
def ownVars (own : Bool) (R : InputRead) : Nat := if own then R.vars.length else 0

/-- The arm of the input `R` linked with the query of `r` (`no_input_solution_rules`), extended by
the parts of its sets and maps that the query names (`chooseParts`) and by the arguments where
function values differ if they do (`witDiffs`): each fact
holds in the intended model of the steps, for one of the choices of the meanings of their targets
(`choicesOf`). A fact holds because a rule covers it, or because it follows from the facts before
it, with the counterexamples of the query and the refinements of the members of the sets of the
input (`coverAll`). The function values of the first `n` variables of `R` are of `InputRead.CallsTyped`. The guards are typing symbols of the link also for the steps in their order, which
add functions to the query. `tys` gives the types of the solver's variables, and `late`
the lambdas that the solver makes that mention some of these. The variables of `lets` have the values of their
expressions. -/
def linkedAt [TypedLams] [ByResults] (n : Nat) (r : TermSteps) (R : InputRead) (L0 : Link)
    (tys : InputRead → List (Id × Ty)) (late : List Expr) (lets : List (Id × Expr) := []) : Option String :=
  -- the input extended by the parts of its sets and maps that the query names
  let ps := chooseParts R r L0
  let R := R.addParts ps
  let L0 := { L0.addParts ps with outer := n, lets := lets }
  -- the input extended by the arguments where function values differ if they do, which the
  -- witnesses read
  let ws := witDiffs R r L0 (tys R) (comparedLams R r (tys R) late)
  -- and then by the lambdas of the solver that mention these
  let R := (R.addVarsL ws).addMade late
  withCalls R r (L0.addWits ws) fun r L =>
    -- the link of the steps with their functions that never get stuck marked, first, to give up early
    if !(R.funTysOk && linkedCheck R (markSafe R r L) L) then none else
    arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
      r'.guards.all (L.guardSyms R r').contains)
      "the input has no solution"

/-- `r` with one defining equation for each function, the first. The certificate has one for each instance of
a function with type parameters, and instances at types that the solver lowers to the same sort, such as those
of a type and of a refinement of it, are the same function of the script. -/
def oneEach (r : TermSteps) : TermSteps :=
  { r with equations := (r.equations.foldl (fun (es, names) e =>
      let g := (sigOf e).name
      if names.contains g then (es, names) else (e :: es, names.insert g)) (([] : List Equation), ({} : Std.HashSet Id))).1.reverse }

/-- The lambda `e` of the solver with the variables of `ren` in the places of the constants of the query that `ren` pairs them
with: the constraint of a lambda that the solver makes says nothing of it (`inputSolution_addMade`), so that its lambda may read
a variable of the input where the solver reads a constant of the same value, such as those that the link names (`own0` of
`linkedWhy`). -/
def renLams (ren : List (Id × Id)) (e : Expr) : Expr :=
  if ren.isEmpty then e else renVars 1000 (fun x => (ren.lookup x).getD x) e

/-- The constants that the lambdas of the link `L` capture and that the query of `r` lacks, such as the counterexample of
a quantifier that only lambdas mention. -/
def capturedOut (r : TermSteps) (L : Link) : List Id :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  ((L.la.flatMap (·.2)).map (·.2)).eraseDups.filter fun y => !Γ.any (·.1 == y)

/-- `linkedAt` of the link that the certificate gives (`Link.choose`), or else with constants of the query for
the variables of the input that only lambdas mention (`ownConsts`), if it has some, or also for what only lambdas
capture (`capturedOut`), the last only if `caps` is `some true` and the others only if it is `some false`, and not where
`existsWhy` names the constants of quantifiers (`opensLams`): of the input extended by
the lambdas that the solver makes. `own0` names constants of the query for variables of the input that the
certificate names none for, and the variables of `lets` have the values of their expressions. The input is
extended by the lambdas of `made` too, each with its constant, before those that the solver makes. `first` is
the link of the input itself, where another arm needs it too: that of the extended one where nothing extends it. -/
def linkedWhy [TypedLams] [ByResults] (n : Nat) (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead)
    (own0 : List (Id × Id) := []) (lets : List (Id × Expr) := []) (made : List (Term × Expr) := [])
    (first : Option (Thunk Link) := none) (caps : Option Bool := none) (ren : List (Id × Id) := []) : Option String :=
  -- the lambdas of the bodies of its functions are those that the semantics admits (`GenericBodies`)
  if !genericB R then none else
  let r := oneEach r
  -- the input extended by the lambdas that the solver makes, which the query names: after the variables of the solver,
  -- if some of them mention these
  let tys := solverVarTys certificate checked
  let named := ((readLowering certificate checked).map (·.vars)).getD []
  let lams := (madeLams certificate checked { r with query := r.query.filter (!(letLamClauses made).contains ·) }).map
    (renLams (ren ++ own0.map Prod.swap))
  let late := (splitMade (tys R) lams).2
  let us := solverVars (tys R) late
  let opens := Thunk.mk fun _ => opensLams R
  let R := R.addMade (letLamConstraints made ++ lateMade certificate checked r R own0 [] (splitMade (tys R) lams).1)
  let late := lateMade certificate checked r R own0 us late
  -- the query has these variables, also those that only lambdas capture, but for those that the steps define, which are among
  -- `capturedOut` if lambdas capture them
  let r := withNamed r (undefinedOf r (us.map (·.1)))
  let choose (r : TermSteps) (own : List (Id × Id)) : Link :=
    Link.choose certificate checked ((R.addVars (us.map (·.1)) (us.map (·.2))).addMade late) r
      (own0 ++ own ++ us.map fun (w, _) => (w, w))
  let L0 := match first with
    | some L => if us.isEmpty && lams.isEmpty then L.get else choose r []
    | none => choose r []
  let own := ownConsts R r L0 named
  (if caps == some true then none else linkedAt n r R L0 tys late lets <|> match own with
    | [] => none
    | own =>
      let r := withOwn r own
      linkedAt n r R (choose r (ownNames own)) tys late lets) <|>
    -- those of the variables of the input are in the attempts before
    match if caps == some false || opens.get then [] else
      (capturedOut r L0).filter fun y => !(ownNames own).any (·.2 == y) with
    | [] => none
    | ys =>
      let r := withOwn (withNamed r ys) own
      linkedAt n r R (choose r (ownNames own)) tys late lets

/-- `linkedWhy` of the steps whose query names the function values that the solver makes up (`openFns`), which the input
then has variables for (`freeArgs`), or else of the steps `r` themselves. -/
def linkedOpen [TypedLams] [ByResults] (n : Nat) (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  (match openFns r (solverVarTys certificate checked R) with
    | [] => [r]
    | cs => [withVars r cs, r]).findSome? fun r => linkedWhy n certificate checked r R

/-- The arm of the input `R` where variables name the lambdas of its constraints that capture
variables which the query leaves out (`chooseNamed`, by the link `L`), if it has some: the certificate says nothing
of these lambdas (`no_solution_nameLams`). -/
def namedWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) (L : Link)
    (caps : Option Bool := none) : Option String :=
  match chooseNamed R L with
  | [] => none
  | ds => if namedsCheck R ds then linkedWhy R.vars.length certificate checked r (R.nameLams ds) (caps := caps) else none

/-- The constants of the script that stand for the variables of the input (`loweredVars`). -/
def varConsts (certificate : Logos.Sexp) (checked : Checked) : List Term :=
  (namedTerms checked (loweredVars certificate checked)).filterMap fun
    | (_, .Apply (.Apply (.UOp .eq) k) _) => some k
    | _ => none

/-- The arm of the input `R` where variables stand for the lets that lambdas of its constraints capture, if it
has some, and of the query with the definitions of their constants (`chooseLets`, `no_solution_nameLets`). `n` is the number of variables of `linkedWhy`. -/
def letsWhy [ByResults] (n : Nat) (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead)
    (caps : Option Bool := none) : Option String :=
  match letsOf R with
  | [] => none
  | lets =>
    let r := withVars r (varConsts certificate checked)
    let ds := chooseLets (fun R r own => Link.choose certificate checked R r own) R r lets
    let ls := ds.lets.map (·.d)
    if ls.isEmpty then none else
    if nameLetsCheck R ls then
      linkedWhy n certificate checked (withLets r ds) (R.nameLets ls) ds.own (fnLets ls) ds.lams (caps := caps)
    else none

/-- The variables of `R` of datatypes, each as the let of a variable `rep$x` that has its value: the solver reads a value
of a datatype that a lambda captures through a constant of its own, which a step defines as that of the variable. -/
def repLets (R : InputRead) : List (Id × Expr) :=
  (R.vars.filter fun p => p.2 matches .ADTType _ _).map fun p => ("rep$" ++ p.1, .Variable p.1)

/-- The constants of the query that the lets of `ds` whose expressions are variables are named by, each with that
variable. -/
def LetNames.varRen (ds : LetNames) : List (Id × Id) :=
  ds.lets.filterMap fun d => match d.d.e with
    | .Variable y => some (constId d.c, y)
    | _ => none

/-- Whether `t` is a constructor applied to terms, such as the empty bag, a field of a term, or a conditional. -/
def isData (t : Term) : Bool :=
  Inox.Rules.headTerm t matches .DtCons _ _ _ | .DtSel _ _ _ _ | .UOp .ite

/-- The constants that a step of `r` defines as other constants, or as data (`isData`), each with that term, where these
constants are replaced in turn. -/
def constDefs (r : TermSteps) : List (Term × Term) :=
  let ds := r.fresh.filterMap fun
    | .define c t@(.UConst _ _) => some (c, t)
    | .define c t | .defineGuarded c _ t => if isData t then some (c, t) else none
    | _ => none
  let data := ds.filter fun (_, t) => isData t
  let rec go : Nat → List (Term × Term) → List (Term × Term)
    | 0, ds => ds
    | n + 1, ds => if data.any fun (c, _) => ds.any fun (_, t) => (constsOf t).contains c then
        go n (ds.map fun (c, t) => (c, Inox.Bridge.replaceConsts data t)) else ds
  go 10 ds

/-- Whether the term `a` of a body that applies the solver's lambdas for its operations may be the term `b` of the same body
with the operations themselves: an application of a lambda of `lams` may be any operation. -/
def sameOps (lams : List Term) : Term → Term → Bool
  | a@(.Apply f x), b =>
    a == b || (b matches .Apply _ _) && (match callArgs a with | some (c :: _ :: _) => lams.contains c | _ => false) ||
      match b with
      | .Apply g y => sameOps lams f g && sameOps lams x y
      | _ => false
  | a, b => a == b

/-- The operands `os` of an operation with the parameters `zs` of the solver's lambda for it in the places of those that it is
applied to, `as`: each in the place of the first operand after those before it that it may be (`sameOps`). An operand that
is one of these again is the same parameter. -/
def opParams (lams : List Term) : List (Term × Term) → List (Term × Term) → List Term → Option (List Term)
  | [], _, [] => some []
  | _ :: _, _, [] => none
  | az, seen, o :: os => match az with
    | (a, z) :: az' => if sameOps lams a o then (opParams lams az' ((o, z) :: seen) os).map (z :: ·)
      else (opParams lams az seen os).map ((seen.lookup o).getD o :: ·)
    | [] => (opParams lams [] seen os).map ((seen.lookup o).getD o :: ·)

/-- The terms `as` that a lambda for an operation is applied to, each with the operand of the operation that `opParams` takes
it for. -/
def opPairs (lams : List Term) : List Term → List Term → List (Term × Term)
  | a :: as, o :: os => if sameOps lams a o then (a, o) :: opPairs lams as os else opPairs lams (a :: as) os
  | _, _ => []

/-- The function of an application and its arguments. -/
def appliedTo : Term → Term × List Term
  | .Apply f a => ((appliedTo f).1, (appliedTo f).2 ++ [a])
  | t => (t, [])

/-- The equations of the solver's lambdas for operations (`lams`) that the body `a` applies where `b` has the operations
themselves, to the depth `d`: of the function that applies the lambda, at the lambda and at constants of its own, numbered
from `n`. -/
def opEquationsIn (lams : List Term) (n : Nat) : Nat → Term → Term → List Equation
  | 0, _, _ => []
  | d + 1, a, b =>
    match appliedTo a, appliedTo b with
    | (g, as), (o, os) =>
      match as with
      | c :: as => if !lams.contains c || as.isEmpty then
            if g == o && (c :: as).length == os.length then ((c :: as).zip os).flatMap fun (a, b) => opEquationsIn lams n d a b
            else []
          else
            let zs := as.zipIdx.map fun (a, i) => Term.UConst (n + i) (__eo_typeof a)
            (match opParams lams (as.zip zs) [] os with
              | some os => (equationOf (.Apply (.Apply (.UOp .eq) ((c :: zs).foldl .Apply g)) (os.foldl .Apply o))).toList
              | none => []) ++ (opPairs lams as os).flatMap fun (a, o) => opEquationsIn lams n d a o
      | [] => []

/-- The equations of the solver's lambdas for the operations of the lambdas in the bodies of functions that `r` has none
of: those that the equation of such a lambda applies where that for any values of what it captures (`liftedEq`), at the
values that it captures, has the operations. -/
def opEquations (r : TermSteps) : List Equation :=
  if r.lifts.isEmpty then [] else
  let stated := r.lambdas.filterMap (·.args.head?)
  let found := r.lambdas.flatMap fun e => Option.getD (dflt := []) do
    let c ← e.args.head?
    let rhs ← r.fresh.findSome? fun
      | .define k rhs => if k == c then some rhs else none
      | _ => none
    let us ← callArgs rhs
    let (xs, g) ← liftedEq r c
    let b := replaceAll (xs.zip us ++ g.args.zip e.args) g.term
    match e.term, b with
    | .Apply _ a, .Apply _ b =>
      some ((opEquationsIn ((constsOf a).eraseDups.filter fun k => !stated.contains k && !e.args.contains k) 2000000000 1000 a b).map fun e' =>
        { e' with tuples := e.tuples, fns := e.fns })
    | _, _ => none
  found.foldl (init := []) fun acc e => if acc.any (·.args.head? == e.args.head?) then acc else acc ++ [e]

/-- The applications of functions in `a` where `b`, the same term otherwise, has constants, with these constants. -/
def namedCalls : Term → Term → List (Term × Term)
  | a, b@(.UConst _ _) => if a == b || (callArgs a).all (·.isEmpty) then [] else [(a, b)]
  | .Apply f x, .Apply g y => namedCalls f g ++ namedCalls x y
  | _, _ => []

/-- The term that the steps of `r` define the constant `t` as, among `us`, through at most `n` other constants. -/
def definedAmong (r : TermSteps) (us : List Term) : Nat → Term → Option Term
  | 0, _ => none
  | n + 1, t => if us.contains t then some t else
    (r.fresh.findSome? fun | .define k rhs => if k == t then some rhs else none | _ => none).bind (definedAmong r us n)

/-- The solver's lambdas that functions lift in `r`, for any values of what they capture, where the steps have no such
equations of them (`TermSteps.lifts`): one equation of a lambda has the call of the function, another the constant of the
lambda in its place, and the equation of this one reads the arguments of the call. -/
def liftedOps (r : TermSteps) : List Equation :=
  let known := r.lifts.filterMap fun d => match d.term with
    | .Apply (.Apply (.UOp .eq) u) _ => headOf (__eo_to_smt u)
    | _ => none
  let calls := (r.lambdas.flatMap fun e => r.lambdas.flatMap fun e' =>
    if e.args == e'.args then namedCalls e.term e'.term else []).eraseDups
  let found := calls.foldl (init := []) fun acc (t, c) => match headOf (__eo_to_smt t) with
    | some f => if (known ++ acc.map (·.1)).contains f then acc else acc ++ [(f, t, c)]
    | none => acc
  found.zipIdx.flatMap fun ((_, t, c), i) => Option.getD (dflt := []) do
    let us ← callArgs t
    let e ← r.lambdas.find? (·.args.head? == some c)
    let zs := us.zipIdx.map fun (u, j) => Term.UConst (2100000000 + 1000 * i + j) (__eo_typeof u)
    let v := Term.UConst (2100000999 + 1000 * i) (__eo_typeof c)
    let ρ := (constsOf e.term).eraseDups.filterMap fun k =>
      ((definedAmong r us 10 k).bind ((us.zip zs).lookup ·)).map fun z => (k, z)
    let d ← equationOf (.Apply (.Apply (.UOp .eq) (replaceAll (us.zip zs) t)) v)
    let e' ← equationOf (replaceAll (us.zip zs) (Inox.Bridge.replaceConsts ((c, v) :: ρ) e.term))
    some ([d, e'].map fun q => { q with tuples := e.tuples, fns := e.fns })

/-- The steps `r` whose lambdas read each constant that a step defines as another one, or as data, as that
term (`constDefs`), such as the constant through which the solver reads a value of a datatype that a lambda captures: the lambdas of the steps are what the
link relates to those of the input, and the steps keep their assumptions (`withConstDefs_same`). Those of operations that
the certificate has no equations of are added (`opEquations`), and those of the functions that lift such ones
(`liftedOps`). -/
def withConstDefs (r : TermSteps) : TermSteps :=
  let r := match opEquations r with
    | [] => r
    | es => { r with lambdas := r.lambdas ++ es }
  let r := { r with lifts := if r.lifts.isEmpty then [] else r.lifts ++ liftedOps r }
  match constDefs r with
  | [] => r
  | ρ => { r with lambdas := r.lambdas.map fun e =>
      { e with term := Inox.Bridge.replaceConsts ρ e.term, source := e.source.map (Inox.Bridge.replaceConsts ρ) } }

theorem withConstDefs_same (r : TermSteps) :
    (withConstDefs r).assums = r.assums ∧ (withConstDefs r).trusted = r.trusted := by
  unfold withConstDefs
  dsimp only
  split <;> split <;> exact ⟨rfl, rfl⟩

/-- The constants of the query that the steps define as those of variables of `R` of datatypes (`repLets`, `chooseLets`),
each with its variable: the lambdas that the solver makes may read the variables in their places (`renLams`). -/
def repRen [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) : List (Id × Id) :=
  match repLets R with
  | [] => []
  | lets => (chooseLets (fun R r own => Link.choose certificate checked R r own) R
      (withVars r (varConsts certificate checked)) lets).varRen

/-- The names of the variables of the input `R` that lambdas of its constraints capture, with the constants that the lambdas of the
query capture there: what the bodies of the two name at the same positions. `lams` are lambdas of the input that a link relates to
constants of the query, in addition to those whose names the constraints give. -/
def capturedNames (r : TermSteps) (R : InputRead) (lams : List (Id × List Param × Expr) := []) : List (Id × Id) :=
  let r := withVars r ((r.lambdas.map (·.term)).foldl constTerms [])
  let eqs := lamEqs r
  (((Link.found R r).lams ++ lams).flatMap fun (y, _, b) => match eqs.find? fun e => (sigOf e).params.head?.any (·.1 == y) with
    | some e => (pairs 1000 b (bodyOf e)).vars
    | none => []).eraseDups

/-- The constants of the query for those of the variables `new` of the input `R` that `found` doesn't name: what a lambda of the
constraints of `R` that captures them has at their positions in a lambda of the query with the same body, which agrees with `found`, and
with the names `others` of the other variables. As the solver has the lambda at each instance of its quantifiers, the lambda of
the query is one that no other lambda of the input is (`used`), first one that the query says something of other than in its clauses for instances, and then one of
a counterexample of the steps `r` (`TermSteps.skolems`), and the lambdas that capture most of the variables are named first. -/
def witnessNames (r : TermSteps) (R : InputRead) (new : List Id) (others found : List (Id × Id)) : List (Id × Id) :=
  let gone := new.filter fun x => (found.lookup x).isNone
  if gone.isEmpty then [] else
  let said := ((r.query ++ r.base).filter fun t => match t with
    | .Apply (.Apply (.UOp .or) (.Boolean true)) _ => false
    | .Apply (.Apply (.UOp .eq) a) b => a != b
    | _ => true).foldl constTerms [] |>.filterMap fun c => (asConst (__eo_to_smt c)).map (idOf ·.1)
  let r := withVars r ((r.lambdas.map (·.term)).foldl constTerms [])
  let ks : List Term := (r.skolems.map fun (_, k, _, _) => k) ++ r.fresh.filterMap fun | .skolem c _ _ => some c | _ => none
  let chosen := ks.filterMap fun c => (asConst (__eo_to_smt c)).map (idOf ·.1)
  let eqs := lamEqs r
  let params (e : Equation) := (sigOf e).params.map (·.1)
  -- the variables that `b` captures, with what the lambda of the query has for them
  let captured (b : Expr) (e : Equation) := (pairs 1000 b (bodyOf e)).vars.filter fun p => !(params e).contains p.2
  let caught (ps : List Param) (b : Expr) := gone.filter (occurs_free · (.Lambda ps b))
  let (out, lams) := (R.query.flatMap (lamsIn 1000)).partition fun (ps, b) => (caught ps b).isEmpty
  let used := (out.filter fun (ps, b) => new.any (occurs_free · (.Lambda ps b))).flatMap fun (_, b) =>
    (eqs.filter fun e => (captured b e).all fun p => (found ++ others).lookup p.1 == some p.2).filterMap fun e => (params e).head?
  let lams := lams.mergeSort fun l l' => (caught l'.1 l'.2).length ≤ (caught l.1 l.2).length
  (lams.foldl (fun (acc, used) (ps, b) =>
    let xs := (caught ps b).filter fun x => (acc.lookup x).isNone
    if xs.isEmpty then (acc, used) else
    let named := eqs.filterMap fun e =>
      let M := captured b e
      let N := (M.filter fun p => new.contains p.1).eraseDups
      if (params e).length == ps.length + 1 && xs.all (fun x => (N.lookup x).isSome) &&
          M.all (fun p => new.contains p.1 || (others.lookup p.1).all (· == p.2)) &&
          N.all (fun p => N.lookup p.1 == some p.2 && ((found ++ acc).lookup p.1).all (· == p.2)) then some ((params e).head?, N) else none
    let free := named.filter fun N => N.1.all (!used.contains ·)
    match (free.find? (·.1.any said.contains)) <|> (free.find? (·.2.any fun p => xs.contains p.1 && chosen.contains p.2)) <|>
        free.head? <|> named.head? with
    | some N => (acc ++ N.2.filter fun p => xs.contains p.1, N.1.toList ++ used)
    | none => (acc, used)) ([], used)).1

/-- The term `t` with the constants `σ` for the variables of its quantifiers, whose bodies are in their places, if each has one. -/
def atConsts (σ : Id → Option Term) : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, t => match t with
    | .Apply (.Apply (.UOp .forall) xs) b =>
      let rec vars : Term → Option (List (Term × Term))
        | .Apply (.Apply _ x@(.Var (.String s) _)) xs => do
          let k ← σ (idOf s)
          let l ← vars xs
          some ((x, k) :: l)
        | .Apply _ _ => none
        | _ => some []
      (vars xs).bind fun θ => atConsts σ n (replaceAll θ b)
    | .Apply f a => do some (.Apply (← atConsts σ n f) (← atConsts σ n a))
    | t => some t

/-- What the term `t` of the query assumes (`markAssumes`) and what it says under these assumptions, and the conjuncts of these. -/
def saidTerms : Nat → Term → List Term
  | n + 1, .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) c) (.Boolean false))) a) _ => saidTerms n c ++ saidTerms n a
  | n + 1, .Apply (.Apply (.UOp .and) a) b => saidTerms n a ++ saidTerms n b
  | _, t => [t]

/-- The term `t` with the constants of `cs` for the applications of the functions `fs` of the query that code lambdas of the input
by what these capture: the constant, with the body of its lambda, whose body has the arguments where the lambda of the input has the
variables that it captures. -/
def namedClosures (fs : List (Id × List Id × Expr)) (cs : List (Term × Expr)) : Nat → Term → Term
  | 0, t => t
  | n + 1, t =>
    let rec spine : Term → List Term → Term × List Term
      | .Apply f a, as => spine f (a :: as)
      | f, as => (f, as)
    let here : Option Term := do
      let (f, as) := spine t []
      let (s, _) ← asConst (__eo_to_smt f)
      let (xs, b) ← fs.lookup (idOf s)
      let ys ← as.mapM fun a => (asConst (__eo_to_smt a)).map (idOf ·.1)
      if ys.isEmpty || ys.length != xs.length then none else
      let c ← cs.find? fun c => let N := (pairs 1000 b c.2).vars
        (xs.zip ys).all fun p => N.lookup p.1 == some p.2
      some c.1
    match here with
    | some c => c
    | none => match t with
      | .Apply f a => .Apply (namedClosures fs cs n f) (namedClosures fs cs n a)
      | t => t

/-- The steps `r` whose query also says what its terms do where its quantifiers have for their variables the constants that `own` gives
the variables for where they fail (`failName`), as a counterexample of a quantifier inside of another one that the query assumes: where
only lambdas capture the counterexample, no step states it. The lambdas there are the constants that the link `L` has for them.
Nothing relies on this: the input is checked to give the terms, as all those of the query. -/
def withInsts (r : TermSteps) (L : Link) (own : List (Id × Id)) : TermSteps :=
  let ks := (constsNamed r (own.map (·.2))).filterMap fun k => (asConst (__eo_to_smt k)).map fun p => (idOf p.1, k)
  let σ (x : Id) : Option Term := (own.lookup (failName x)).bind fun k => ks.lookup k
  let fs := L.lf.map fun q => (q.1, ((L.la.lookup q.1).getD []).map Prod.fst, q.2.2.1)
  let cs := (lamEqs r).filterMap fun e => do
    let y ← (sigOf e).params.head?
    some (← (constsNamed r [y.1]).head?, bodyOf e)
  let ts := ((r.query.flatMap (saidTerms 100)).filterMap fun t => do
    let u ← atConsts σ 1000 t
    let u := namedClosures fs cs 1000 u
    if atConsts (fun _ => none) 1000 t == some t || __smtx_typeof (__eo_to_smt u) ≠ .Bool then none else some u).eraseDups
  { r with base := r.base ++ ts, query := r.query ++ ts }

/-- Whether the variable is one for a second instance of a quantifier (`copyName`), which only lambdas name. -/
def isCopy (x : Id) : Bool := x.contains '$'

/-- The number of the Booleans of the query for the truth of quantifiers, where it says what follows from each. -/
def truths (r : TermSteps) : Nat :=
  ((r.query.filterMap fun
    | .Apply (.Apply (.UOp .imp) c@(.UConst _ .Bool)) _ => some c
    | _ => none).eraseDups).length

/-- The arm of the input `R'`, which is `R` with variables for those of its quantifiers, where its constraints have lambdas, and of its
lets too (`letsWhy`): each variable is named as the one of the query that witnesses it in the link `L` of `R`, or in that of the
extended input. With `insts`, the query says what its quantifiers do at these too (`withInsts`). -/
def existsAt [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) (L : Link)
    (R' : InputRead) (caps : Option Bool := none) (insts : Bool := false) : Option String :=
  let new := R'.vars.drop R.vars.length
  if (!ByResults.on || R.total != ByResults.anyLoose) && !new.isEmpty &&
      R'.query.any fun q => !(Inox.Joined.lamsIn 1000 q).isEmpty then
    -- the constants of the variables that only lambdas capture are ones of the query as well
    let cs := varConsts certificate checked
    let L' := Link.choose certificate checked R' (withVars r cs)
    let ω := L'.ω
    -- what the lambdas of the query capture where the query doesn't mention the variable otherwise
    let la := Thunk.mk fun _ => (Link.choose certificate checked R (withVars r cs)).la.flatMap Prod.snd
    let lb := Thunk.mk fun _ => capturedNames r R' ((L'.lm ++ L'.lc).map fun (y, ps, b, _) => (y, ps, b))
    let own := (new.filter fun p => !isCopy p.1).filterMap fun p =>
      let is (q : Id × Id) : Bool := q.1 == p.1 || failName q.1 == p.1
      -- but for the names of parameters of functions that lift lambdas, which are no constants
      let is (q : Id × Id) : Bool := is q && !(constsNamed r [q.2]).isEmpty
      ((L.ω ++ ω).find? is <|> la.get.find? is <|> lb.get.find? is).map fun q => (p.1, q.2)
    let own := own ++ witnessNames r R' (new.map (·.1)) L.ω own
    let r1 := withVars r (cs ++ constsNamed r (own.map (·.2)))
    let r' := if insts then withInsts r1 L' own else r1
    linkedWhy R.vars.length certificate checked r' R' own (caps := caps) <|>
      letsWhy R.vars.length certificate checked r' R' caps
  else none

/-- The arms of the input `R` with the variables of the quantifiers that its constraints negate (`InputRead.opened`), and with those for
where the bodies of its other quantifiers fail (`InputRead.failed`) if it has any, also in the place of these, and then for those of
the quantifiers in these bodies (`InputRead.failedAll`), next to the quantifiers themselves as well (`InputRead.failedToo`), and with a
second instance of each where the query has more of them (`InputRead.failedTwice`). -/
def existsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) (L : Link)
    (caps : Option Bool := none) : Option String :=
  existsAt certificate checked r R L R.opened caps <|>
    if R.failed.vars.length == R.opened.vars.length then none else
      existsAt certificate checked r R L R.failed caps <|> existsAt certificate checked r R L (R.failed true) caps <|>
        if (R.failedAll 10).vars.length == (R.failed true).vars.length then none else
          existsAt certificate checked r R L (R.failedAll 10) caps <|>
            existsAt certificate checked r R L (R.failedToo 10) caps (insts := true) <|>
              if truths r ≤ (R.failedAll 10).failQuants.length then none else existsAt certificate checked r R L (R.failedTwice 10) caps

/-- Whether a lambda of the input `R` captures a variable of a quantifier that its constraints negate: the query has a constant for
the variable, so that only the arm that names it (`existsWhy`) is likely to link the lambda. -/
def opensCaptured [ByResults] (R : InputRead) : Bool :=
  let O := R.opened
  let ids := (O.vars.drop R.vars.length).map (·.1)
  !ids.isEmpty && O.query.any fun q => (Inox.Joined.lamsIn 1000 q).any fun (_, b) => (Inox.Joined.fvsE b).any ids.contains

/-- The arms of the readings `Rs` of the input: each linked with the query, then each with variables for its
lets, then each with its lambdas named by variables, and then each with variables for its existential quantifiers, which are first
where lambdas capture them (`opensCaptured`). All but the
second read the link of the input, which is computed once. `caps` says whether these are tried without the constants that
only lambdas capture, or only with these (`linkedWhy`). -/
def armsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool) (r : TermSteps)
    (Rs : List InputRead) : Option String :=
  let Ls := Rs.map fun R => (R, Thunk.mk fun _ => Link.choose certificate checked R r)
  ((Ls.filter fun (R, _) => opensCaptured R).findSome? fun (R, L) => existsWhy certificate checked r R L.get caps) <|>
    (Ls.findSome? fun (R, L) => linkedWhy R.vars.length certificate checked r R (first := some L) (caps := caps)) <|>
    Rs.findSome? (fun R => letsWhy R.vars.length certificate checked r R caps) <|>
    (Ls.findSome? fun (R, L) => namedWhy certificate checked r R L.get caps) <|>
    (Ls.filter fun (R, _) => !opensCaptured R).findSome? fun (R, L) => existsWhy certificate checked r R L.get caps

/-- Whether `t` says of terms that they are themselves, up to nested conjunctions and disjunctions (`flatOps`): an equality
of a term, or a conjunction of such, as of the fields of a value. -/
def reflTerm : Term → Bool
  | .Apply (.Apply (.UOp .eq) a) b => a == b || flatOps a == flatOps b
  | .Apply (.Apply (.UOp .and) a) b => reflTerm a && reflTerm b
  | .Boolean true => true
  | _ => false

/-- The steps `r` whose query says of no terms other than constants that they are themselves (`reflTerm`): the solver has a
source expression for what a lambda captures, which is such an equality where the certificate defines the constant of it
as the expression. No constraint of the input is one. Those that aren't an equality of one term are facts. -/
def withoutRefl (r : TermSteps) : TermSteps :=
  let same : Term → Bool
    | .Apply (.Apply (.UOp .eq) a) b => a == b
    | _ => false
  let refl (t : Term) : Bool := reflTerm t && match t with
    | .Apply (.Apply (.UOp .eq) (.UConst _ _)) _ | .Boolean _ => false
    | _ => true
  let new := r.base.filter fun t => refl t && !same t
  { r with base := r.base.filter (!refl ·), query := r.query.filter (!refl ·)
           expressions := r.expressions - ((r.query.take r.expressions).filter refl).length
           facts := new ++ r.facts, kinds := new.map (fun _ => ("Reflexive", .atom "true")) ++ r.kinds
           tags := new.map (fun _ => none) ++ r.tags }

theorem withoutRefl_same (r : TermSteps) :
    (withoutRefl r).assums = r.assums ∧ (withoutRefl r).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The steps `r`, after those without what their query says of a term alone (`withoutRefl`), if it says such: with the
constants of the variables of the input, and with those of what is left out that the lambdas mention. -/
def reflForms (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : List TermSteps :=
  let r' := withoutRefl r
  if r'.query.length == r.query.length then [r] else
    let used := r.lambdas.flatMap fun e => constsOf e.term
    let left := r'.query.flatMap constsOf
    let vars := varConsts certificate checked
    let gone := (r.query.flatMap constsOf).eraseDups.filter fun c =>
      used.contains c && !left.contains c && !vars.contains c
    [withVars r' (vars ++ gone), r]

theorem reflForms_same {certificate : Logos.Sexp} {checked : Checked} {r r' : TermSteps}
    (h : r' ∈ reflForms certificate checked r) : r'.assums = r.assums ∧ r'.trusted = r.trusted := by
  unfold reflForms at h
  dsimp only at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl, rfl⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(withVars_same _ _).1.trans (withoutRefl_same r).1, (withVars_same _ _).2.trans (withoutRefl_same r).2⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl, rfl⟩

/-- `armsWhy` of the steps `r`, or else of these without what their query says of a term alone (`withoutRefl`). -/
def readingsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool) (r : TermSteps)
    (Rs : List InputRead) : Option String :=
  armsWhy certificate checked caps r Rs <|>
    let r' := withoutRefl r
    if r'.query.length == r.query.length then none else
      armsWhy certificate checked caps (withVars r' (varConsts certificate checked)) Rs

/-- The type of function values `T` has results of a type without functions (`foResTy`), or of a type of `L`. -/
def resInB (cs : List Constructor) (ss : List ADTSort) (L : List Ty) (T : Ty) : Bool :=
  foResTy cs ss T || (Inox.Joined.fnResTy T).any (Inox.Joined.memTy · L)

/-- The type of function values `T` has results of a type without type parameters, refinements and dependent
types (`Inox.TypeSubst.plainTy`), which type arguments keep. -/
def plainResTy : Ty → Bool
  | .FunctionType _ U | .PiType _ U => Inox.TypeSubst.plainTy U
  | _ => false

/-- Under total functions, the uninterpreted functions of the encoded input `Re` have results of types without
functions (`foResTy`), or of types of `L` (`resInB`), at the type arguments of their interpretations: none for those
without type parameters, which the encoder interprets (`Inox.BagInput.encInterps`), any for those with type
parameters that it interprets (`closedResTy`, or `plainResTy`), and those of the functions that it adds
(`Inox.BagInput.addedInterps`). The resolved types of `L` are closed under the parts of values and the results of
function values, at which function values have results of their types (`Inox.Joined.closedTysB`). -/
def fnResultsCheckWith (C : Inox.Input.Coverage) (Re : InputRead) (L : List Ty) : Bool :=
  !Re.total || Inox.Joined.closedTysB Re.ctors Re.sorts L && Re.unintTys.all fun (f, tparams, T) =>
    (!tparams.isEmpty || resInB Re.ctors Re.sorts L T) &&
    (!(Inox.BagInput.unintTParams C f).isSome || closedResTy Re.ctors Re.sorts T ||
      plainResTy T && resInB Re.ctors Re.sorts L T) &&
    (Inox.BagInput.addedInterps C.names C.plain.sig Re).all fun
      | .Interpretation g tps _ _ _ _ => g != f || tparams.length != tps.length ||
        resInB Re.ctors Re.sorts L (tyAt (tparams.zip tps) T)

/-- The types that the results of the uninterpreted functions of `Re` reach, at the type arguments of the
interpretations that the encoder adds, in at most 2000 steps. -/
def fnResultTys (C : Inox.Input.Coverage) (Re : InputRead) : List Ty :=
  Inox.Joined.closeTys Re.ctors Re.sorts 2000 (Re.unintTys.flatMap fun (f, tparams, T) =>
    (Inox.Joined.fnResTy T).toList ++ (Inox.BagInput.addedInterps C.names C.plain.sig Re).flatMap fun
      | .Interpretation g tps _ _ _ _ =>
        if g == f && tparams.length == tps.length then (Inox.Joined.fnResTy (tyAt (tparams.zip tps) T)).toList
        else []) []

/-- Under total functions, the uninterpreted functions of the encoded input `Re` have results of types without
functions, or of types whose function values have results of their types at all arguments that their closures
take, as the types that these results reach do (`fnResultsCheckWith`, at the types of `fnResultTys`). Then the
interpretations of `Re`, where they are typed, meet `InputRead.CallsTyped` (`Inox.Joined.callsTyped_of_closed`). -/
def fnResultsCheck (C : Inox.Input.Coverage) (Re : InputRead) : Bool :=
  fnResultsCheckWith C Re (fnResultTys C Re)

/-- The check of the quotients of the encoded input `Re` (`selfsB`), at the names of the encoder of its
coverage. -/
def encodedSelfsB (certificate : Logos.Sexp) (R0 Re : InputRead) : Bool :=
  match Inox.BagInput.coverageOf certificate R0 Re with
  | some (L, _) => selfsB L.N L.inv L.bi L.eq L.b1 L.b2 Re
  | none => false

theorem encodedSelfsB_sound {O : Oracle} {certificate : Logos.Sexp} {R0 Re : InputRead}
    (h : encodedSelfsB certificate R0 Re = true) (is : List Interpretation) : SelfsLaws O Re is := by
  unfold encodedSelfsB at h
  split at h
  · exact selfsB_sound h is
  · cases h

/-- The readings of the encoded input of the certificate: the default one, and it with the kinds of the
others where they are read (`kindInputs`). The encoder's datatypes have type parameters, so that its
functions may have parameters of datatypes at type arguments, whose kinds only the others read. -/
def encodedReadings (certificate : Logos.Sexp) : List InputRead :=
  match readInputKinds (encodedInput certificate) with
  | .ok (R, sigsAt, _) => R :: kindInputs R sigsAt
  | .error _ => []

/-- The arms of the input with bags: those of the encoded input `Re` (`linkedWhy`), where a solution
of the input `R0` gives one of `Re` (`Inox.BagInput.check`), with typed interpretations of its
uninterpreted functions (`Inox.BagInput.encodedInterps`): merges of maps, whose results hold no
functions and are of their types at all arguments (`InputRead.CallsTyped`). `Re` assumes the contracts of its functions
that encode those of `R0` (`Inox.BagInput.keepContract`), which hold where those of `R0` do. `Re` has no
variables of `InputRead.selfs`, or quotients whose laws hold (`encodedSelfsB`): the encoder's bags and
quotients of scalar records. -/
def bagsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R0 : InputRead) :
    Option String :=
  let encoded := encodedInput certificate
  (encodedReadings certificate).findSome? fun Re =>
    let Re := { Re with contracts := Inox.BagInput.keptContracts certificate R0 Re }
    if Inox.BagInput.check certificate R0 Re && Inox.BagInput.contractsCheck certificate R0 Re &&
        Inox.BagInput.MergeTyped.mergesOnlyCheck (fun _ => true) Re
          (Inox.BagInput.encodedInterps certificate R0 Re) &&
        sigsFitB Re (Inox.BagInput.encodedInterps certificate R0 Re) && encodedSelfsB certificate R0 Re then
      (linkedOpen 0 encoded checked r Re <|>
        linkedWhy 0 encoded checked (withConstDefs r) Re (ren := repRen encoded checked r Re)).map fun _ =>
        "the input has no solution, through the encoding of its bags"
    else none

/-- The arms of the input with bags whose variables or uninterpreted functions may be of any types that hold
functions: those of the encoded input `Re` (`linkedWhy`), where a solution of the input `R0` gives one of `Re`
(`Inox.BagInput.varsOf`) and evaluation keeps closures admissible in both (`Inox.BagInput.admCheck`), with
the encodings of the interpretations of the uninterpreted functions of `R0` (`Inox.BagInput.withInterps`),
whose results hold no functions or are of types whose function values have typed results, under total
functions (`fnResultsCheck`), and without variables of
`InputRead.selfs` or with quotients whose laws hold (`selfsB`), where no interpretation is guarded
(`Inox.BagInput.guardsUnused`) or the checks of the guarded interpretations hold (`Inox.BagInput.queryGuardOk` and
the classes of the types that the guards read). Where functions take functions or quantifiers range over them
(`Inox.BagInput.exactFns`), the oracle of `Re` may have closures that it doesn't admit, and the reading says so
(`Inox.BagInput.refinedIn`, `InputRead.exact`). -/
def varsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R0 : InputRead) :
    Option String :=
  let encoded := encodedInput certificate
  (encodedReadings certificate).findSome? fun Re =>
    let Re := { Re with contracts := Inox.BagInput.varsContracts certificate R0 Re }
    match Inox.BagInput.varsOf certificate R0 Re with
    | some (L, C) => if Inox.BagInput.admCheck L C R0 Re && fnResultsCheck C Re &&
        selfsB L.N L.inv L.bi L.eq L.b1 L.b2 Re && (Inox.BagInput.guardsUnused C R0 Re ||
          Inox.BagInput.queryGuardOk R0 && Inox.Joined.fieldsClassCheck R0.ctors R0.sorts &&
          Inox.BagInput.unintClassOk R0 (Inox.BagInput.queryGT R0) &&
          Inox.BagInput.varsClassOk R0 (Inox.BagInput.queryGT R0) &&
          Inox.BagInput.contractsClassOk R0 (Inox.BagInput.queryGT R0)) then
        let typed : TypedLams := ⟨Inox.BagInput.typedEnc C R0 Re⟩
        (@linkedOpen typed ⟨false, [], []⟩ 0 encoded checked r (Inox.BagInput.refinedIn C R0 Re) <|>
            @linkedWhy typed ⟨false, [], []⟩ 0 encoded checked (withConstDefs r) (Inox.BagInput.refinedIn C R0 Re) [] [] [] none none
              (@repRen ⟨false, [], []⟩ encoded checked r (Inox.BagInput.refinedIn C R0 Re))).map fun _ =>
          "the input has no solution, through the encoding of its bags and of its functions"
      else none
    | none => none

/-- The reading `R` with the types of functions whose function values needn't terminate that the classes by results
take, which may be more than those of the certificate (`failTysOf`). -/
def atLooses [ByResults] (R : InputRead) : InputRead :=
  if ByResults.on then { R with loosePats := ByResults.looses } else R

/-- The arms of the terms `r` that Logos reads from the certificate: those of each reading of the
input linked with the query, and those of its bags, whose theorems take that the semantics admits
every function value, which isn't so of the classes by results (`Oracle.AdmitNeed`). The latter are only tried where `caps`
(`armsWhy`) isn't `some true`. -/
def termsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool) (r : TermSteps) :
    Option String :=
  if !trustOk r then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    readingsWhy certificate checked caps (usedSteps checked r)
        ((withTermLets (opReadings certificate (inputReadings R0 sigsAt plain))).map atLooses) <|>
      if ByResults.on || caps == some true then none else
        (reflForms certificate checked r).findSome? fun r =>
          bagsWhy certificate checked r R0 <|> varsWhy certificate checked r R0
  | .error _ => none

read_once termsWhy

/-- `termsWhy` of the reading of the script with the hints `tups` and `h`, and, where its
counterexamples have typings that their unrolling closes, of the reading that closes them. -/
def foldsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool)
    (tups : List SmtEval.native_String) (h : FnHints) : Option String :=
  match termSteps checked tups h with
  | .ok r =>
    termsWhy certificate checked caps r <|>
      if !r.foldable then none else
      match termSteps checked tups { h with fold := true } with
      | .ok r' => termsWhy certificate checked caps r'
      | .error _ => none
  | .error _ => none

/-- `foldsWhy` of the reading with the conclusions of negated instances as source expressions,
and, where it has some, of the reading without them. -/
def hintedWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool)
    (tups : List SmtEval.native_String) (h : FnHints) : Option String :=
  foldsWhy certificate checked caps tups h <|>
    match termSteps checked tups h with
    | .ok r => if r.negs == 0 then none else foldsWhy certificate checked caps tups { h with negs := false }
    | .error _ => none

/-- The arms of the input alone, which need no certificate: a constraint simplifies to `false`
(`no_input_solution_of_false`), or the values of its functions decide it against a solution
(`Inox.Joined.no_input_solution_of_ext`). -/
def inputWhy (certificate : Logos.Sexp) : Option String :=
  match readInput certificate with
  | .ok R =>
    arm R.isFalse "the input has no solution: a constraint simplifies to false" <|>
    arm R.extFalse "the input has no solution: the values of its functions decide a constraint against it"
  | .error _ => none

/-- The hints of the reading of a certificate with quotients: the plain ones, and the class functions of
the quotients, which are functions of the query even where only its steps call them, without the lambdas
that only the bodies of its lambdas mention, as the input isn't extended by them. -/
def quotientHints (certificate : Logos.Sexp) (checked : Checked) : FnHints :=
  let fns := codeHints (namedHints certificate checked)
  let gs := (quotientSyms certificate).ctors.map (·.2)
  let names := logosNames checked gs
  { fns with inner := [], noVals := [], codeFails := fns.codeFails ++ gs.filterMap fun g => (names.lookup g).map fun y =>
      (y.toList.map Char.toNat, y.toList.map Char.toNat) }

mutual
/-- The function types in the type. -/
def arrowTys : Ty → List Ty
  | .FunctionType ts u => .FunctionType ts u :: (arrowTysL ts ++ arrowTys u)
  | .PiType ps u => .PiType ps u :: arrowTys u
  | .ADTType _ ts | .TupleType ts => arrowTysL ts
  | .SetType t | .BagType t | .RefinementType _ t _ => arrowTys t
  | .MapType k v => arrowTys k ++ arrowTys v
  | _ => []
/-- The function types in the types. -/
def arrowTysL : List Ty → List Ty
  | [] => []
  | t :: ts => arrowTys t ++ arrowTysL ts
end

/-- Whether two erased types may have a common instance, as far as their heads tell. -/
def mayMeet : Ty → Ty → Bool
  | .ADTType s _, .ADTType s' _ => s == s'
  | .IntegerType, .ADTType _ _ | .BooleanType, .ADTType _ _ | .ADTType _ _, .IntegerType | .ADTType _ _, .BooleanType
  | .IntegerType, .BooleanType | .BooleanType, .IntegerType => false
  | _, _ => true

/-- The link without the dispatchers of `Link.wa` of types that no function value of the input has: no lambda that the link
names, and no variable, field, parameter or result of a function is of such a type. The solver applies its ranks of the
recursive functions by them, whose arguments may be of any types. -/
def _root_.Inox.Joined.Link.withoutRanks (L : Link) (R : InputRead) : Link :=
  let Ts := ((R.vars.map Prod.snd ++ (R.ctors.flatMap fun (Constructor.Constructor _ _ fs) => fs.map fun (Param.Param _ T) => T) ++
    R.funs.flatMap fun (FunDef.FunDef _ _ _ ts u _) => u :: ts).flatMap arrowTys).map erase
  let Ls := R.codedLams.map fun q => erase_all (param_types q.1)
  let meets (ts us : List Ty) := ts.length == us.length && (ts.zip us).all fun p => mayMeet p.1 p.2
  { L with wa := L.wa.filter fun (g, T) => (L.lc ++ L.lf).any (·.2.2.2 == g) || match erase T with
      | .FunctionType ts _ => Ls.any (meets ts) || Ts.any fun
        | .FunctionType us _ => meets ts us
        | _ => true
      | _ => true }

/-- The arm of the reading `R` of an input with quotients, and of the steps `r`, linked by the class functions of the quotients
(`Link.withQuots`). Each fact holds in the intended model of the steps, by the
rules or the clauses of the solver about quotients, where the solver's assumption of the quotients
holds (`no_input_solution_quotients`), which covers the lambdas that `K` accepts. -/
def quotLinkedWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) (K : Option LamCheck) :
    Option String :=
  -- the lambdas of the bodies of its functions are those that the semantics admits (`GenericBodies`)
  if !genericB R then none else
  -- function values compare by their own classes, not by their results
  let _ : ByResults := ⟨false, [], []⟩
  let r := oneEach r
  -- the constructions that several instances share have definitions
  let r := (sharedDefs r).getD r
  (withFactEqvs certificate checked r).findSome? fun r =>
  withCalls (eqvs := true) R r
      ((((Link.choose certificate checked R r).withSourceFns certificate checked r).withQueryInsts R).withoutRanks R)
      fun r L => match L.withQuots R r with
  | some (L, es) => (L.quotRefs R r).findSome? fun L => match L.quots with
    | some Q =>
      -- the dispatchers that the bodies of the functions of the query call are read by the link with quotients
      let r := (L.withDispatchers R r).getD r
      let r := r.answering Q.ans
      -- the link of the steps with their functions that never get stuck marked, first, to give up early
      if !quotLinked R (markSafe R r L) L Q es then none else
      -- (every construction of the other quotients has a class, which `builtX` reads without these)
      arm ((defChoices (!(nestClasses R r L Q es).isEmpty) r).any fun r => (choicesOf R r L).any fun r' => quotArm R r' L Q es K)
        "the input has no solution, where the equivalences of its quotients are congruences"
    | none => none
  | none => none

/-- The arms of the reading `R` of an input with quotients, and of the steps `r`: that of the input, or, where
its constraints negate quantifiers, that of the input that has their variables (`InputRead.negated`). -/
def quotNegWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (K : Option LamCheck) (R : InputRead) :
    Option String :=
  let _ : ByResults := ⟨false, [], []⟩
  if negCheck R then quotLinkedWhy certificate checked r R.negated K else quotLinkedWhy certificate checked r R K

read_once quotNegWhy

/-- The arms of an input with quotients, over the readings of the kinds of its functions: the
certificate is read with the classes of the constructions of quotients (`quotientRead`), and with its
tuples. -/
def quotientWhy (certificate : Logos.Sexp) (checked : Checked) : Option String :=
  if (quotientSyms certificate).ctors.isEmpty then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, _) =>
    let checked := quotientRead certificate checked
    match termSteps checked ((tupleNames certificate).map fun s => s.toList.map Char.toNat)
        (quotientHints certificate checked) with
    | .ok r =>
      if !r.trusted.isEmpty then none else
      (R0 :: kindInputs R0 sigsAt).findSome? (quotNegWhy certificate checked (quotSteps checked r) none)
    | .error _ => none
  | .error _ => none

/-- The checks of the quotients of an encoded input `Re` for the arm of quotients (`quotNegWhy`): their laws are
those of the bags, in `Re` and in the input with the variables of the quantifiers that its constraints negate
(`encodedQuotsB`), the functions that the constraints reach read the members of the classes alike (`builtsEncB`), and
each equality belongs to one constructor (`Inox.BagInput.eqCtorsB`). -/
def encodedQuotsOk (L : Inox.BagInput.BagLink) (Re : InputRead) : Bool :=
  let _ : ByResults := ⟨false, [], []⟩
  encodedQuotsB L Re && builtsEncB L Re && Inox.BagInput.uintsCongruentB Re &&
    (!negCheck Re || encodedQuotsB L Re.negated && builtsEncB L Re.negated &&
      Inox.BagInput.uintsCongruentB Re.negated) &&
    Inox.BagInput.eqCtorsB Re.program

/-- `e` with the atom `x` renamed `y`, binders included. -/
def renameAtomS (x y : String) : Logos.Sexp → Logos.Sexp
  | .atom a => .atom (if a == x then y else a)
  | .expr es => .expr (es.attach.map fun ⟨e, _⟩ => renameAtomS x y e)

/-- `e` where the variable of each `let` of one variable whose body is an assumption that reads it is named as
those of the source expressions (`src.let`), so that the reading of the equations keeps the `let` around the
assumption (`markAssumes`), as the input has it, instead of inlining its value. -/
partial def keepAssumeLets : Logos.Sexp → Logos.Sexp
  | .expr [.atom "let", .expr [.expr [.atom x, v]], body] =>
    let keep := !x.startsWith "src.let" && match body with
      | .expr [.atom "assume", c, _] => mentionsAtomS x c
      | _ => false
    if keep then
      let y := "src.let." ++ x
      .expr [.atom "let", .expr [.expr [.atom y, keepAssumeLets v]], keepAssumeLets (renameAtomS x y body)]
    else .expr [.atom "let", .expr [.expr [.atom x, keepAssumeLets v]], keepAssumeLets body]
  | .expr es => .expr (es.map keepAssumeLets)
  | a => a

/-- `checked`, where `kl`, with the lets of its functions around assumptions that read them kept (`keepAssumeLets`):
a second reading, for the functions whose bodies evaluate such a value only after a call that may not halt. -/
def keepLetsIf (kl : Bool) (checked : Checked) : Checked :=
  if kl then { checked with sources := checked.sources.map keepAssumeLets } else checked

/-- Whether `keepAssumeLets` keeps a let of the functions of `checked`, so that `keepLetsIf` reads them another way. -/
def keepsLets (checked : Checked) : Bool := checked.sources.any fun s => !(keepAssumeLets s == s)

/-- The arms of the input with bags that its constraints compare: that of the encoded input `Re` with quotients
(`quotNegWhy`), where a solution of the input `R0` gives one of `Re` (`Inox.BagInput.varsOf`) and evaluation keeps
closures admissible in both (`Inox.BagInput.admCheck`), as in `varsWhy`. The steps are read with the classes of the
constructions of the quotients of `Re` (`quotientRead`), whose laws are those of the bags (`encodedQuotsB`), and the
solver assumes nothing else of the quotients of `Re`. -/
def encodedQuotWhy (certificate : Logos.Sexp) (checked : Checked) (R0 : InputRead) (kl : Bool := false) : Option String :=
  let _ : ByResults := ⟨false, [], []⟩
  let encoded := encodedInput certificate
  let checked := keepLetsIf kl (quotientRead encoded checked)
  match termSteps checked ((tupleNames encoded).map fun s => s.toList.map Char.toNat)
      (quotientHints encoded checked) with
  | .ok r =>
    if !r.trusted.isEmpty then none else
    (encodedReadings certificate).findSome? fun Re =>
      let Re := { Re with contracts := Inox.BagInput.varsContracts certificate R0 Re }
      match Inox.BagInput.varsOf certificate R0 Re with
      | some (L, C) =>
        if Inox.BagInput.admCheck L C R0 Re && (Inox.BagInput.exactFns C).isEmpty && encodedQuotsOk L Re &&
            Inox.BagInput.encNoCloCheck C R0 Re &&
            Inox.BagInput.congruentTysB Re.program (Re.vars.map fun p => Re.tyOf p.1 p.2) &&
            (Inox.BagInput.guardsUnused C R0 Re ||
              Inox.BagInput.queryGuardOk R0 && Inox.Joined.fieldsClassCheck R0.ctors R0.sorts &&
              Inox.BagInput.unintClassOk R0 (Inox.BagInput.queryGT R0) &&
              Inox.BagInput.varsClassOk R0 (Inox.BagInput.queryGT R0) &&
              Inox.BagInput.contractsClassOk R0 (Inox.BagInput.queryGT R0)) then
          (quotNegWhy encoded checked (quotSteps checked r) (some (encodedLams L)) (Inox.BagInput.refinedIn C R0 Re)).map fun _ =>
            "the input has no solution, through the encoding of its bags as quotients"
        else none
      | none => none
  | .error _ => none

/-- The arms of the input with bags that its constraints compare, where the encoded input `Re` is that of
`bagsWhy` (`Inox.BagInput.check`), with the merges of maps as interpretations (`Inox.BagInput.encodedInterps`): that
of `Re` with quotients (`quotNegWhy`), as in `encodedQuotWhy`. The interpretations are of the types that `Re`
declares (`Inox.BagInput.interpDeclared`), and the values of the variables of `Re` are congruent by their types
(`Inox.BagInput.congruentTysB`). -/
def encodedBagsWhy (certificate : Logos.Sexp) (checked : Checked) (R0 : InputRead) (kl : Bool := false) : Option String :=
  let _ : ByResults := ⟨false, [], []⟩
  let encoded := encodedInput certificate
  let checked := keepLetsIf kl (quotientRead encoded checked)
  match termSteps checked ((tupleNames encoded).map fun s => s.toList.map Char.toNat)
      (quotientHints encoded checked) with
  | .ok r =>
    if !r.trusted.isEmpty then none else
    (encodedReadings certificate).findSome? fun Re =>
      let Re := { Re with contracts := Inox.BagInput.keptContracts certificate R0 Re }
      match Inox.BagInput.coverageOf certificate R0 Re with
      | some (L, _) =>
        if Inox.BagInput.check certificate R0 Re && Inox.BagInput.contractsCheck certificate R0 Re &&
            Inox.BagInput.MergeTyped.mergesOnlyCheck (fun _ => true) Re
              (Inox.BagInput.encodedInterps certificate R0 Re) &&
            sigsFitB Re (Inox.BagInput.encodedInterps certificate R0 Re) &&
            (Inox.BagInput.encodedInterps certificate R0 Re).all (Inox.BagInput.interpDeclared Re) &&
            encodedQuotsOk L Re &&
            Inox.BagInput.congruentTysB Re.program (Re.vars.map fun p => Re.tyOf p.1 p.2) then
          (quotNegWhy encoded checked (quotSteps checked r) (some (encodedLams L)) Re).map fun _ =>
            "the input has no solution, through the encoding of its bags as quotients"
        else none
      | none => none
  | .error _ => none

/-- `encodedQuotWhy` and `encodedBagsWhy` of the input of the certificate, with the lets of its functions around
assumptions inlined, and then kept (`keepLetsIf`). -/
def encodedWhy (certificate : Logos.Sexp) (checked : Checked) : Option String :=
  match readInputKinds certificate with
  | .ok (R0, _, _) => encodedQuotWhy certificate checked R0 <|> encodedBagsWhy certificate checked R0 <|>
    -- the reading that keeps the lets around assumptions, where the one that inlines them isn't linked
    if keepsLets checked then encodedQuotWhy certificate checked R0 true <|> encodedBagsWhy certificate checked R0 true
    else none
  | .error _ => none

/-- Whether the script compares classes of the quotients of the certificate, by the equivalence of one: the arm of
the encoding of its bags as quotients then comes before those that read classes as their members, which
seldom apply and read the script several times. -/
def comparesClasses (certificate : Logos.Sexp) : Bool :=
  let eqs := (Input.sectionOf certificate "source-definitions").filterMap fun
    | .expr [.atom "datatype-equality", _, .atom f] => some f
    | _ => none
  let names (rows : List Logos.Sexp) (of : String → Bool) := rows.filterMap fun
    | .expr (.atom f :: .atom "function" :: .atom d :: _) => if of f then some d else none
    | _ => none
  let ds := names (Input.sectionOf certificate "source-symbols") eqs.contains
  !ds.isEmpty && (names (Input.sectionOf certificate "solver-symbols") fun _ => true).any ds.contains

/-- `a`, or `b` where `a` is none, in the other order where `swap`. -/
@[macro_inline] def inOrder (swap : Bool) (a b : Option String) : Option String :=
  if swap then b <|> a else a <|> b

theorem isSome_inOrder {swap : Bool} {a b : Option String} (h : (inOrder swap a b).isSome = true) :
    a.isSome = true ∨ b.isSome = true := by
  cases swap <;> cases a <;> cases b <;> simp_all [inOrder]

/-- Why the input of the certificate has no solution of the proofs (`InputSolution`), where a
theorem that trusts nothing says so: the first arm that applies, over the readings of the script
and of the input. The arms of the input alone come first: they need no proof to be read. -/
def inputSolutionWhy [_inst : ByResults] (certificate : Logos.Sexp) : Option String :=
  inputWhy certificate <|> match accept certificate with
    | .ok checked =>
      -- the arm of quotients first: the others can't apply where the query has some
      quotientWhy certificate checked <|>
        -- the arm of the bags that the constraints compare, whose encoding has quotients, reads the
        -- script again, with the hints of these
        inOrder (comparesClasses certificate)
          -- with the constants that only lambdas capture last, as each attempt checks all steps
          ([some false, some true].findSome? fun caps =>
            (hintsOf certificate checked).findSome? fun (tups, h) => hintedWhy certificate checked caps tups h)
          (if _inst.on then none else encodedWhy certificate checked)
    | .error _ => none

/-- The types of function values whose codes are all the integers (`fullTys`), of the input of the
certificate. -/
def fullsOf (on : Bool) (certificate : Logos.Sexp) : List Ty :=
  match readInput certificate with
  | .ok R => fullTys on R
  | .error _ => []

/-- Where functions are total, the types of functions of the input of the certificate whose function values
needn't terminate (`InputRead.loosePats`): the classes that go by results need them. -/
def loosesOf (on : Bool) (certificate : Logos.Sexp) : List Ty :=
  if !on then [] else match readInput certificate with
  | .ok R => R.loosePats
  | .error _ => []

/-- Whether the expression `e` has an operation that needn't have a value, at a depth of at most `n`, also in the bodies
of the functions of `R` that it calls: a field of a constructor of several, a division, or an assumption. -/
def mayFail (R : InputRead) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .ADTSelector a f => (R.ctors.any fun | .Constructor _ s fs => (fs.any (paramName · == f)) &&
        1 < (R.ctors.filter fun | .Constructor _ s' _ => s' == s).length) || mayFail R n a
    | .Division _ _ | .Remainder _ _ | .Modulo _ _ | .Assume _ _ => true
    | .Let _ a b => mayFail R n a || mayFail R n b
    | .Application f es => mayFail R n f || es.any (mayFail R n)
    | .UninterpretedCall _ _ es => es.any (mayFail R n)
    | .FunctionInvocation f _ es => es.any (mayFail R n) || match lookup_fun R.funs f with
      | .Ok (.FunDef _ _ _ _ _ b) => mayFail R (n / 2) b
      | _ => false
    | e => ((Inox.Halts.subs e).getD []).any (mayFail R n)

/-- Whether the evaluation of `e` may call the function `f` of `R`, at a depth of at most `n`, also in the bodies of the functions
that it calls. -/
def mayCall (R : InputRead) (f : Id) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .FunctionInvocation g _ es => g == f || es.any (mayCall R f n) || match lookup_fun R.funs g with
      | .Ok (.FunDef _ _ _ _ _ b) => mayCall R f (n / 2) b
      | _ => false
    | .Lambda _ b => mayCall R f n b
    | .Let _ a b => mayCall R f n a || mayCall R f n b
    | .Application g es => mayCall R f n g || es.any (mayCall R f n)
    | e => ((Inox.Halts.subs e).getD []).any (mayCall R f n)

/-- The types of the parameters of the lambdas in the body of a function of `R` that call the function. -/
def selfLams (R : InputRead) : FunDef → List (List Ty)
  | .FunDef f _ _ _ _ b => (Inox.Joined.lamsAt 1000 b).filterMap fun (ps, b) =>
    if mayCall R f 100 b then some (erase_all (param_types ps)) else none

/-- `As`, with the types of the parameters of those of the lambdas `ls` that have lambdas of parameters of `As` in their
bodies, or function values of `R` that may be of these: they may hand them to a function value, which needn't have a
value at one that doesn't terminate. Again with these, at most `n` times. -/
def outerParams (R : InputRead) (ls : List (List Param × Expr)) : Nat → List (List Ty) → List (List Ty)
  | 0, As => As
  | n + 1, As =>
    let isIn (Ts : List Ty) : Bool := As.any (Inox.Lowered.tysEqB (erase_all Ts))
    let new := ls.filterMap fun (ps, b) =>
      if !isIn (param_types ps) && ((Inox.Joined.lamsAt 1000 b).any (fun l => isIn (param_types l.1)) ||
          (fvE b).any fun x => (R.vars.lookup x).any fun T => (fnTysInL [erase T]).1.any fun
            | .FunctionType Bs _ => isIn Bs
            | _ => false) then some (erase_all (param_types ps)) else none
    if new.isEmpty then As else outerParams R ls n (As ++ new)

/-- Where functions are total, the types of functions of the input `R` other than those of `loosePats` that its lambdas
with an operation that needn't have a value (`mayFail`), or in the body of a function that they call (`selfLams`), may be of,
by the types of their parameters, those of the instances of the functions that it calls included: the function values
of a lambda in the body of a function needn't terminate where the function isn't called. Also those that the semantics
doesn't tell the values of (`toldTy`), as the function in the tail of a stream, with the types that these ask for
(`looseFor`), where these values are the same as themselves all the same (`selfFn`). -/
def failTys (R : InputRead) (outer : Bool := false) : List Ty :=
  if !R.total then [] else
  let bodies := R.query ++ R.funs.map fun | .FunDef _ _ _ _ _ b => b
  let As := (bodies.flatMap (Inox.Joined.lamsAt 1000)).filterMap fun (ps, b) =>
    if mayFail R 100 b then some (erase_all (param_types ps)) else none
  let As := As ++ R.funs.flatMap (selfLams R)
  let As := if outer then outerParams R (bodies.flatMap (Inox.Joined.lamsAt 1000)) 100 As else As
  let tys := R.vars.map (fun (x, T) => R.tyOf x T) ++ R.unintTys.map (·.2.2) ++
    (R.ctors.flatMap fun | .Constructor _ _ ps => param_types ps) ++
    (R.funs.flatMap fun | .FunDef _ _ _ Ts U _ => U :: Ts) ++ bodies.flatMap (tysNamed 1000) ++
    bodies.flatMap fun b => (R.stepGt b).flatMap fun (_, _, Ts, U) => U :: Ts
  let Ts := (fnTysInL tys).1.map erase
  let untold := Ts.flatMap fun T => if Inox.Joined.toldTy R.loosePats true true R.ctors R.sorts T then [] else
    let lo := Inox.Joined.looseFor R.ctors R.sorts T 100 []
    if Inox.Joined.selfFn lo R.ctors R.sorts T then lo else []
  (Ts ++ untold).foldl (fun Ls T => match T with
    | .FunctionType Bs _ =>
      if (As.any (Inox.Lowered.tysEqB Bs) || untold.any (Inox.Lowered.tyEq 100 T)) &&
        !(R.loosePats ++ Ls).any (Inox.Lowered.tyEq 100 T) then Ls ++ [T] else Ls
    | _ => Ls) []

/-- `failTys` of the input of the certificate, for the classes that go by results, and then also with the lambdas around
such ones (`outerParams`), if this gives more. -/
def failTysOf (on : Bool) (certificate : Logos.Sexp) : List (List Ty) :=
  if !on then [] else match readInput certificate with
  | .ok R =>
    let Fs := failTys R
    if Fs.isEmpty then [] else
      let Gs := failTys R true
      if Gs.length == Fs.length then [Fs] else [Fs, Gs]
  | .error _ => []

/-- `inputSolutionWhy` with the classes that go by results or not, as `on` says, where all the integers
are codes of the function values of the types of `fullsOf`, or of none: the link may be of an input
with other datatypes than that of the certificate. Where neither shows it, function values of the types of
`failTysOf` needn't terminate either. -/
def solutionWhyWith (on : Bool) (certificate : Logos.Sexp) : Option String :=
  let Ts := fullsOf on certificate
  let Ls := loosesOf on certificate
  let why (Ls : List Ty) := inputSolutionWhy (_inst := ⟨on, Ts, Ls⟩) certificate <|>
    if Ts.isEmpty then none else inputSolutionWhy (_inst := ⟨on, [], Ls⟩) certificate
  why Ls <|>
    (failTysOf on certificate).findSome? fun Fs => why (Ls ++ Fs)

/-- The equation of `solutionWhyWith`, made here once, so that the modules that unfold it share it. -/
theorem solutionWhyWith_eq_1 : type_of% @solutionWhyWith.eq_1 := @solutionWhyWith.eq_1

/-- The types of `ByResults.looses` where no function value need terminate: a type parameter stands for every
type of functions (`Inox.Joined.anyLooseIn`). -/
def allLoose : List Ty := [.TypeParameter "T"]

/-- Where functions are partial and the input of the certificate has function values, the types of these whose
codes are all the integers (`fullTys`), for the classes that go by results. -/
def partialFulls (certificate : Logos.Sexp) : Option (List Ty) := match readInput certificate with
  | .ok R => if R.total || (R.vars.all fun (_, T) => (fnTysInL [erase T]).1.isEmpty) &&
      (R.ctors.all fun | .Constructor _ _ ps => (fnTysInL (param_types ps)).1.isEmpty) &&
      R.query.all (fun e => (Inox.Joined.lamsAt 1000 e).isEmpty) then none else some (fullTys true R)
  | .error _ => none

/-- `inputSolutionWhy` with the classes that go by results where functions are partial: no function value need
terminate (`allLoose`), and two are the same where neither has a result, or both have the same. -/
def partialWhy (certificate : Logos.Sexp) : Option String :=
  match partialFulls certificate with
  | some Ts => inputSolutionWhy (_inst := ⟨true, Ts, allLoose⟩) certificate <|>
      if Ts.isEmpty then none else inputSolutionWhy (_inst := ⟨true, [], allLoose⟩) certificate
  | none => none

/-- Whether to try the classes that go by results first (`partialWhy`): where the program doesn't compare functions and
a lambda of the constraints applies a function value, which needn't have a value. The answer changes only the time. -/
def partialFirst (certificate : Logos.Sexp) : Bool := match readInput certificate with
  | .ok R => !R.total && !R.extEq && (R.query.flatMap (Inox.Joined.lamsAt 1000)).any fun (_, b) => appliesFn 100 b
  | .error _ => false
where
  appliesFn : Nat → Expr → Bool
    | 0, _ => false
    | n + 1, e => (e matches .Application _ _) || ((Inox.Halts.subs e).getD []).any (appliesFn n)

/-- Why the input of the certificate has no solution, where a theorem that trusts nothing says
so (`inputSolutionWhy`), including on inputs that assume a proposition (`PropAssume`), from the certificates of `certificatesOf`.
The classes of function values go by results (`partialWhy`) or not. -/
def certifyWhy (certificate : Logos.Sexp) : Option String :=
  (certificatesOf certificate).findSome? fun c =>
    if partialFirst c then partialWhy c <|> solutionWhyWith false c else solutionWhyWith false c <|> partialWhy c

/-- Whether a theorem that trusts nothing says that the input of the certificate has no solution
(`certify_sound`, `certify_sound_sem`). -/
def certify (certificate : Logos.Sexp) : Bool := (certifyWhy certificate).isSome

/-- `certifyWhy` with the classes of the function values that have the same results, which `total`
functions that take functions ask for. -/
def certifyWhyTotal (certificate : Logos.Sexp) : Option String :=
  (certificatesOf certificate).findSome? (solutionWhyWith true)

/-- `certify` with the classes of the function values that have the same results
(`certifyTotal_sound`). -/
def certifyTotal (certificate : Logos.Sexp) : Bool := (certifyWhyTotal certificate).isSome

end Inox.Certify
