/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Hints
public import Inox.Certify.OpReadings
public import Inox.Certify.Share
public import Inox.Certify.Trust
public import Inox.Joined
public import Inox.Joined.MadeLams
public import Inox.Joined.NamedLams
public import Inox.Joined.NegInput
public import Inox.Joined.PerLinkCheck
public import Inox.Joined.ExtInput
public import Inox.BagInput.Check
public import Inox.Certify.OwnVars
public import Inox.Certify.Reads
public import Inox.Certify.Cover
public import Inox.Rules.Arrange
public import Inox.Joined.ExtraCalls
public import Inox.Joined.Dispatchers
public import Inox.Certify.QuotCheck
public import Inox.QuotientRead
public import Inox.Certify.SelfsLaws
public import Inox.Joined.GenericCheck
public import Inox.BagInput.ContractsCheck
public import Inox.BagInput.MergeTyped
public import Inox.BagInput.Linked
public import Inox.BagInput.InterpCalls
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
that the input is read as, by the lowering witness: a hint too (`FnHints.codes`). -/
def loweredCodes (certificate : Logos.Sexp) (checked : Checked) : List String :=
  match Inox.Joined.readLowering certificate checked with
  | some N => (N.unints.map (·.2)).eraseDups
  | none => []

/-- The functions that say where the applications of the function values of a type fail, each with the
one that the hints `fns` name as the function that applies these: the one that the hints name, or, where
the script has none, one of a name of its own, which the query doesn't call but the clauses of the
failures of the bodies of lambdas do. -/
def failPairs (fns : FnHints) : List (SmtEval.native_String × SmtEval.native_String) :=
  let fails := fns.fails.filterMap fun f => (fns.apps.find? fun a => beqFnTy a.2 f.2).map fun a => (f.1, a.1)
  fails ++ (fns.apps.filter fun a => fails.all (·.2 != a.1)).map fun a =>
    (a.1 ++ "$fails".toList.map Char.toNat, a.1)

/-- The hints of the certificate's tables, with the names that Logos reads the symbols of the
function values with, and with the symbols of the variables of the input (`loweredVars`), of the
codes of its uninterpreted functions (`loweredCodes`) and of the lambdas that only the bodies of its lambdas
mention (`Inox.Joined.innerTemplateLams`), and with the functions of the constant maps. -/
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
    inner := (Inox.Joined.innerTemplateLams certificate).map (·.1),
    consts := constFunNames checked }

/-- The hints `fns` without the tables of the function values, whose codes are then integers: the
symbols of the variables of the input, of the codes of its uninterpreted functions, of the constant maps and
of the lambdas in the bodies of its lambdas, and which functions say where the applications of codes fail (`failPairs`). -/
def codeHints (fns : FnHints) : FnHints :=
  { named := fns.named, codeFails := failPairs fns, codes := fns.codes, inner := fns.inner,
    consts := fns.consts }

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
def kindInputs (R0 : InputRead) (sigsAt : SigsAt) : List InputRead :=
  kindReadings.filterMap fun (sk, gd) => match sigsAt sk gd with
    | .ok sigs => some { R0 with sigs, reading := (sk, gd) }
    | .error _ => none

/-- The readings of the input: the default one, `R0`, it with the steps of its simplifications
as they are written, `plain`, and it with the kinds of the others where they are read. -/
def inputReadings (R0 : InputRead) (sigsAt : SigsAt) (plain : List (Expr × List Simplified.Step)) :
    List InputRead :=
  R0 :: { R0 with simps := plain } :: kindInputs R0 sigsAt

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
def keptMarks (R : InputRead) (r : TermSteps) (L : Link) : List Equation × List Id :=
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
def markRound (R : InputRead) (L : Link) : Nat → TermSteps → TermSteps
  | 0, r => { r with equations := r.equations.map fun e => { e with safe := false }, safe := [] }
  | n + 1, r =>
    let (equations, safe) := keptMarks R r L
    if equations.map (·.safe) == r.equations.map (·.safe) && safe.length == r.safe.length then r
    else markRound R L n { r with equations, safe }

/-- The marks change nothing that the assumptions of the proof depend on. -/
theorem markRound_fields (R : InputRead) (L : Link) : ∀ (n : Nat) (r : TermSteps),
    (markRound R L n r).assums = r.assums ∧ (markRound R L n r).trusted = r.trusted
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, r => by
    simp only [markRound]
    split
    · exact ⟨rfl, rfl⟩
    · exact markRound_fields R L n _

/-- `r` with its functions that never get stuck marked: those that its equations define, and those
that the link lowers from the input, and its class functions and dispatchers of total functions where it has quotients. Those of
the equations that are `answered` aren't marked where it has none. The bodies of the functions read the calls of its predicates as
propositions. -/
def markSafe (R : InputRead) (r : TermSteps) (L : Link) : TermSteps :=
  let props := ((sigsOf r.equations).filter (·.prop)).map (·.name)
  let equations := r.equations.map fun e => { e with safe := L.quots.isSome || !e.answered, props }
  let fs := (freeSigs r).map (·.name)
  let safe := if L.quots.isSome then fs.filter fun g => L.neverStuck R g || !L.answers g else fs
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

/-- The steps of `r` as the rules read them, with the input `R` that `L` links with its query, for
each choice of the meanings of their targets (`startChoices`): with the functions that never get
stuck marked (`markSafe`), the typing symbols of the link as guards of the instances of quantifiers,
and in an order where each target comes with what it means (`arranged`), and then with the values of
instances read as false where the solver doesn't reach their quantifiers (`strictInsts`). The counterexamples of the query that aren't shown to be ones are read as any
constants. The failures that nothing defines have the definitions of `failDefs`, and those of
the copies of lambdas those of `copyDefs`. -/
def choicesOf [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List TermSteps :=
  let r := copyDefs { r with fresh := r.fresh ++ failDefs r }
  let rm := markSafe R r L
  let rg : TermSteps := { rm with guards := L.guardSyms R rm }
  let rk : TermSteps := { rg with skolems := if cxsOk R rg L then r.skolems else [] }
  let rs := (startChoices r).map fun starts => { rk with starts }
  (rs ++ rs.filterMap Inox.Rules.strictInsts).map Inox.Rules.arranged

theorem copyDefs_same (r : TermSteps) :
    (copyDefs r).assums = r.assums ∧ (copyDefs r).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The choices only change the steps, the facts and what the rules read. -/
theorem choicesOf_same [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOf R r L) :
    r'.assums = (markSafe R r L).assums ∧ r'.trusted = (markSafe R r L).trusted := by
  have key : ∀ r0 : TermSteps, (markSafe R r0 L).assums = r0.assums ∧
      (markSafe R r0 L).trusted = r0.trusted := fun r0 => by
    simp only [markSafe, markRound_fields, and_self]
  have hr := key (copyDefs { r with fresh := r.fresh ++ failDefs r })
  have hb := copyDefs_same { r with fresh := r.fresh ++ failDefs r }
  obtain ⟨r1, h1, rfl⟩ := List.mem_map.mp h
  rw [Inox.Rules.arranged_assums, Inox.Rules.arranged_trusted, (key r).1, (key r).2]
  replace hr := And.intro (hr.1.trans hb.1) (hr.2.trans hb.2)
  rcases List.mem_append.mp h1 with h1 | h1
  · obtain ⟨starts, -, rfl⟩ := List.mem_map.mp h1
    exact hr
  · obtain ⟨r2, h2, h1⟩ := List.mem_filterMap.mp h1
    obtain ⟨starts, -, rfl⟩ := List.mem_map.mp h2
    obtain ⟨ha, ht, -⟩ := Inox.Rules.strictInsts_same h1
    exact ⟨ha.trans hr.1, ht.trans hr.2⟩

/-- The arm `f` of the steps `r` and the link `L`, or else of these with the functions that apply codes
that the bodies of the free functions call and that the certificate doesn't have (`Link.withDispatchers`). -/
def withDispatchers (R : InputRead) (r : TermSteps) (L : Link) (f : TermSteps → Link → Option String) :
    Option String :=
  f r L <|> (L.withDispatchers R r).bind fun r => f r L

/-- The arm `f` of the steps `r` and the link `L`, or else of these with the functions of the input that
the certificate doesn't have (`Link.withCalls`), where its functions call some: the recursive ones, or all, as
calls at arguments other than variables aren't inlined; each with the functions that apply codes that
the certificate doesn't have (`withDispatchers`). -/
def withCalls (R : InputRead) (r : TermSteps) (L : Link) (f : TermSteps → Link → Option String) :
    Option String :=
  withDispatchers R r L f <|> [false, true].findSome? fun all =>
    (L.withCalls R r all).bind fun p => withDispatchers R p.1 p.2 f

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
the lambdas that the solver makes that mention some of these. -/
def linkedAt [ByResults] (n : Nat) (r : TermSteps) (R : InputRead) (L0 : Link)
    (tys : InputRead → List (Id × Ty)) (late : List Expr) : Option String :=
  -- the input extended by the parts of its sets and maps that the query names
  let ps := chooseParts R r L0
  let R := R.addParts ps
  let L0 := { L0.addParts ps with outer := n }
  -- the input extended by the arguments where function values differ if they do, which the
  -- witnesses read
  let ws := witDiffs R r L0 (tys R) late
  -- and then by the lambdas of the solver that mention these
  let R := (R.addVarsL ws).addMade late
  withCalls R r (L0.addWits ws) fun r L =>
    -- the link of the steps with their functions that never get stuck marked, first, to give up early
    if !(R.funTysOk && linkedCheck R (markSafe R r L) L) then none else
    arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
      r'.guards.all (L.guardSyms R r').contains)
      "the input has no solution"

/-- `linkedAt` of the link that the certificate gives (`Link.choose`), or else with constants of the query for
the variables of the input that only lambdas mention (`ownConsts`), if it has some: of the input extended by
the lambdas that the solver makes. -/
def linkedWhy [ByResults] (n : Nat) (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  -- the lambdas of the bodies of its functions are those that the semantics admits (`GenericBodies`)
  if !genericB R then none else
  -- the input extended by the lambdas that the solver makes, which the query names: first those that
  -- mention no variable of the solver
  let tys := solverVarTys certificate checked
  let lams := madeLams certificate checked r
  let late := lams.filter fun e => !(solverVars (tys R) [e]).isEmpty
  let us := solverVars (tys R) late
  let R := R.addMade (lams.filter fun e => (solverVars (tys R) [e]).isEmpty)
  let choose (r : TermSteps) (own : List (Id × Id)) : Link :=
    Link.choose certificate checked ((R.addVars (us.map (·.1)) (us.map (·.2))).addMade late) r
      (own ++ us.map fun (w, _) => (w, w))
  let L0 := choose r []
  linkedAt n r R L0 tys late <|> match ownConsts R r L0 with
    | [] => none
    | own =>
      let r := withOwn r own
      linkedAt n r R (choose r (ownNames own)) tys late

/-- The arm of the input `R` where variables name the lambdas of its constraints that capture
variables which the query leaves out (`chooseNamed`), if it has some: the certificate says nothing
of these lambdas (`no_solution_nameLams`). -/
def namedWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  match chooseNamed R (Link.choose certificate checked R r) with
  | [] => none
  | ds => if namedsCheck R ds then linkedWhy R.vars.length certificate checked r (R.nameLams ds) else none

/-- The arms of the readings `Rs` of the input: each linked with the query, and then each with its
lambdas named by variables. -/
def readingsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (Rs : List InputRead) :
    Option String :=
  (Rs.findSome? fun R => linkedWhy R.vars.length certificate checked r R) <|> Rs.findSome? (namedWhy certificate checked r)

/-- Under total functions, the uninterpreted functions of the encoded input `Re` have results of first-order
types (`foResTy`) at the type arguments of their interpretations: none for those without type parameters,
which the encoder interprets (`Inox.BagInput.encInterps`), any for those with type parameters that it interprets
(`closedResTy`), and those of the functions that it adds (`Inox.BagInput.addedInterps`). Then the interpretations of `Re`, where they are typed, meet
`InputRead.CallsTyped` (`callsTyped_of_foResults`). Where results hold functions, nothing tells that these
have results of their types at all arguments. -/
def foResultsCheck (C : Inox.Input.Coverage) (Re : InputRead) : Bool :=
  !Re.total || Re.unintTys.all fun (f, tparams, T) =>
    (!tparams.isEmpty || foResTy Re.ctors Re.sorts T) &&
    (!(Inox.BagInput.unintTParams C f).isSome || closedResTy Re.ctors Re.sorts T) &&
    (Inox.BagInput.addedInterps C.names C.plain.sig Re).all fun
      | .Interpretation g tps _ _ _ _ => g != f || tparams.length != tps.length ||
        foResTy Re.ctors Re.sorts (tyAt (tparams.zip tps) T)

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
      (linkedWhy 0 encoded checked r Re).map fun _ =>
        "the input has no solution, through the encoding of its bags"
    else none

/-- The arms of the input with bags whose variables or uninterpreted functions may be of any types that hold
functions: those of the encoded input `Re` (`linkedWhy`), where a solution of the input `R0` gives one of `Re`
(`Inox.BagInput.varsOf`) and evaluation keeps closures admissible in both (`Inox.BagInput.admCheck`), with
the encodings of the interpretations of the uninterpreted functions of `R0` (`Inox.BagInput.withInterps`),
whose results are of first-order types under total functions (`foResultsCheck`), and without variables of
`InputRead.selfs` or with quotients whose laws hold (`selfsB`), where no interpretation is guarded
(`Inox.BagInput.guardsUnused`) or the checks of the guarded interpretations hold (`Inox.BagInput.queryGuardOk` and
the classes of the types that the guards read). -/
def varsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R0 : InputRead) :
    Option String :=
  let encoded := encodedInput certificate
  (encodedReadings certificate).findSome? fun Re =>
    let Re := { Re with contracts := Inox.BagInput.varsContracts certificate R0 Re }
    match Inox.BagInput.varsOf certificate R0 Re with
    | some (L, C) => if Inox.BagInput.admCheck L C R0 Re && foResultsCheck C Re &&
        selfsB L.N L.inv L.bi L.eq L.b1 L.b2 Re && (Inox.BagInput.guardsUnused C R0 Re ||
          Inox.BagInput.queryGuardOk R0 && Inox.Joined.fieldsClassCheck R0.ctors R0.sorts &&
          Inox.BagInput.unintClassOk R0 (Inox.BagInput.queryGT R0) &&
          Inox.BagInput.varsClassOk R0 (Inox.BagInput.queryGT R0) &&
          Inox.BagInput.contractsClassOk R0 (Inox.BagInput.queryGT R0)) then
        (@linkedWhy ⟨false, [], []⟩ 0 encoded checked r Re).map fun _ =>
          "the input has no solution, through the encoding of its bags and of its functions"
      else none
    | none => none

/-- The arms of the terms `r` that Logos reads from the certificate: those of each reading of the
input linked with the query, and those of its bags, whose theorems take that the semantics admits
every function value, which isn't so of the classes by results (`Oracle.AdmitNeed`). -/
def termsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : Option String :=
  if !trustOk r then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    readingsWhy certificate checked r (opReadings certificate (inputReadings R0 sigsAt plain)) <|>
      if ByResults.on then none else
        bagsWhy certificate checked r R0 <|> varsWhy certificate checked r R0
  | .error _ => none

read_once termsWhy

/-- `termsWhy` of the reading of the script with the hints `tups` and `h`, and, where its
counterexamples have typings that their unrolling closes, of the reading that closes them. -/
def foldsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  match termSteps checked tups h with
  | .ok r =>
    termsWhy certificate checked r <|>
      if !r.foldable then none else
      match termSteps checked tups { h with fold := true } with
      | .ok r' => termsWhy certificate checked r'
      | .error _ => none
  | .error _ => none

/-- `foldsWhy` of the reading with the conclusions of negated instances as source expressions,
and, where it has some, of the reading without them. -/
def hintedWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  foldsWhy certificate checked tups h <|>
    match termSteps checked tups h with
    | .ok r => if r.negs == 0 then none else foldsWhy certificate checked tups { h with negs := false }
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
  { fns with inner := [], codeFails := gs.filterMap fun g => (names.lookup g).map fun y =>
      (y.toList.map Char.toNat, y.toList.map Char.toNat) }

/-- The arm of the reading `R` of an input with quotients, and of the steps `r`, linked by the class functions of the quotients
(`Link.withQuots`). Each fact holds in the intended model of the steps, by the
rules or the clauses of the solver about quotients, where the solver's assumption of the quotients
holds (`no_input_solution_quotients`). -/
def quotLinkedWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  -- the lambdas of the bodies of its functions are those that the semantics admits (`GenericBodies`)
  if !genericB R then none else
  -- function values compare by their own classes, not by their results
  let _ : ByResults := ⟨false, [], []⟩
  (withFactEqvs certificate checked r).findSome? fun r =>
  withCalls R r (((Link.choose certificate checked R r).withSourceFns certificate checked r).withQueryInsts R)
      fun r L => match L.withQuots R r with
  | some (L, es) => match L.quots with
    | some Q => let r := r.answering Q.ans
      -- (every construction of the other quotients has a class, which `builtX` reads without these)
      arm ((defChoices (!(nestClasses R r L Q es).isEmpty) r).any fun r => (choicesOf R r L).any fun r' =>
        let qs := quotClasses R r' L Q es
        let ns := nestClasses R r' L Q es
        let Bs := quotBuilts R r' L Q es
        quotCheck R r' L Q es (linkX R r' L qs ns Bs (partVars R L es)) (linkVs R r' L qs ns Bs))
        "the input has no solution, where the equivalences of its quotients are congruences"
    | none => none
  | none => none

/-- The arms of the reading `R` of an input with quotients, and of the steps `r`: that of the input, or, where
its constraints negate quantifiers, that of the input that has their variables (`InputRead.negated`). -/
def quotNegWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  let _ : ByResults := ⟨false, [], []⟩
  if negCheck R then quotLinkedWhy certificate checked r R.negated else quotLinkedWhy certificate checked r R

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
      (R0 :: kindInputs R0 sigsAt).findSome? (quotNegWhy certificate checked r)
    | .error _ => none
  | .error _ => none

/-- Why the input of the certificate has no solution of the proofs (`InputSolution`), where a
theorem that trusts nothing says so: the first arm that applies, over the readings of the script
and of the input. The arms of the input alone come first: they need no proof to be read. -/
def inputSolutionWhy [_inst : ByResults] (certificate : Logos.Sexp) : Option String :=
  inputWhy certificate <|> match accept certificate with
    | .ok checked =>
      -- the arm of quotients first: the others can't apply where the query has some
      quotientWhy certificate checked <|>
        (hintsOf certificate checked).findSome? fun (tups, h) => hintedWhy certificate checked tups h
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

/-- `inputSolutionWhy` with the classes that go by results or not, as `on` says, where all the integers
are codes of the function values of the types of `fullsOf`, or of none: the link may be of an input
with other datatypes than that of the certificate. -/
def solutionWhyWith (on : Bool) (certificate : Logos.Sexp) : Option String :=
  let Ts := fullsOf on certificate
  let Ls := loosesOf on certificate
  inputSolutionWhy (_inst := ⟨on, Ts, Ls⟩) certificate <|>
    if Ts.isEmpty then none else inputSolutionWhy (_inst := ⟨on, [], Ls⟩) certificate

/-- Why the input of the certificate has no solution, where a theorem that trusts nothing says
so (`inputSolutionWhy`), including on inputs that assume a proposition (`PropAssume`). The types of
tuples whose components the script gives the same sorts share a datatype (`shareTuples`). -/
def certifyWhy (certificate : Logos.Sexp) : Option String :=
  solutionWhyWith false (shareTuples certificate)

/-- Whether a theorem that trusts nothing says that the input of the certificate has no solution
(`certify_sound`, `certify_sound_sem`). -/
def certify (certificate : Logos.Sexp) : Bool := (certifyWhy certificate).isSome

/-- `certifyWhy` with the classes of the function values that have the same results, which `total`
functions that take functions ask for. -/
def certifyWhyTotal (certificate : Logos.Sexp) : Option String :=
  solutionWhyWith true (shareTuples certificate)

/-- `certify` with the classes of the function values that have the same results
(`certifyTotal_sound`). -/
def certifyTotal (certificate : Logos.Sexp) : Bool := (certifyWhyTotal certificate).isSome

end Inox.Certify
