/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Hints
public import Inox.Certify.OpReadings
public import Inox.Certify.TermLets
public import Inox.Certify.MissingDefs
public import Inox.Certify.Trust
public import Inox.Joined
public import Inox.Joined.MadeLams
public import Inox.Joined.NamedLams
public import Inox.Joined.NegInput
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

/-- The hints of the certificate's tables, with the names that Logos reads the symbols of the
function values with, and with the symbols of the variables of the input (`loweredVars`), of the
codes of its uninterpreted functions (`loweredCodes`) and of the lambdas that only the bodies of its lambdas
mention (`Inox.Joined.innerTemplateLams`), and with the functions of the constant maps and of the classes of quotients. -/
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
    consts := constFunNames checked ++ classFunNames certificate checked }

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
def markSafe (R : InputRead) (r : TermSteps) (L : Link) (bare : Bool := true) : TermSteps :=
  let props := ((sigsOf r.equations).filter (·.prop)).map (·.name)
  let bs := if bare then bareNames R L else []
  let equations := r.equations.map fun e =>
    { e with safe := L.quots.isSome || !e.answered, props, bare := !e.refs.isEmpty && bs.contains (sigOf e).name }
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
the copies of lambdas those of `copyDefs`. The equations of `bareNames` keep the checks of their results
first, and then lose them, so that they may be marked as never getting stuck. -/
def choicesOf [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List TermSteps :=
  let r := copyDefs { r with fresh := r.fresh ++ failDefs r }
  ([false] ++ if (bareNames R L).isEmpty then [] else [true]).flatMap fun b =>
  let rm := markSafe R r L b
  let rg : TermSteps := { rm with guards := L.guardSyms R rm }
  let rk : TermSteps := { rg with skolems := if cxsOk R rg L then r.skolems else [] }
  let rs := (startChoices r).map fun starts => { rk with starts }
  (rs ++ rs.filterMap Inox.Rules.strictInsts).map Inox.Rules.arranged

theorem copyDefs_same (r : TermSteps) :
    (copyDefs r).assums = r.assums ∧ (copyDefs r).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The choices only change the steps, the facts and what the rules read. -/
theorem choicesOf_same [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOf R r L) :
    r'.assums = (markSafe R r L).assums ∧ r'.trusted = (markSafe R r L).trusted := by
  have key : ∀ (b : Bool) (r0 : TermSteps), (markSafe R r0 L b).assums = r0.assums ∧
      (markSafe R r0 L b).trusted = r0.trusted := fun b r0 => by
    simp only [markSafe, markRound_fields, and_self]
  obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
  have hr := key b (copyDefs { r with fresh := r.fresh ++ failDefs r })
  have hb := copyDefs_same { r with fresh := r.fresh ++ failDefs r }
  obtain ⟨r1, h1, rfl⟩ := List.mem_map.mp h
  rw [Inox.Rules.arranged_assums, Inox.Rules.arranged_trusted, (key true r).1, (key true r).2]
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
def linkedAt [ByResults] (n : Nat) (r : TermSteps) (R : InputRead) (L0 : Link)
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

/-- `linkedAt` of the link that the certificate gives (`Link.choose`), or else with constants of the query for
the variables of the input that only lambdas mention (`ownConsts`), if it has some: of the input extended by
the lambdas that the solver makes. `own0` names constants of the query for variables of the input that the
certificate names none for, and the variables of `lets` have the values of their expressions. The input is
extended by the lambdas of `made` too, each with its constant, before those that the solver makes. `first` is
the link of the input itself, where another arm needs it too: that of the extended one where nothing extends it. -/
def linkedWhy [ByResults] (n : Nat) (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead)
    (own0 : List (Id × Id) := []) (lets : List (Id × Expr) := []) (made : List (Term × Expr) := [])
    (first : Option (Thunk Link) := none) : Option String :=
  -- the lambdas of the bodies of its functions are those that the semantics admits (`GenericBodies`)
  if !genericB R then none else
  let r := oneEach r
  -- the input extended by the lambdas that the solver makes, which the query names: after the variables of the solver,
  -- if some of them mention these
  let tys := solverVarTys certificate checked
  let named := ((readLowering certificate checked).map (·.vars)).getD []
  let lams := madeLams certificate checked { r with query := r.query.filter (!(letLamClauses made).contains ·) }
  let late := (splitMade (tys R) lams).2
  let us := solverVars (tys R) late
  let R := R.addMade (letLamConstraints made ++ lateMade certificate checked r R own0 [] (splitMade (tys R) lams).1)
  let late := lateMade certificate checked r R own0 us late
  let choose (r : TermSteps) (own : List (Id × Id)) : Link :=
    Link.choose certificate checked ((R.addVars (us.map (·.1)) (us.map (·.2))).addMade late) r
      (own0 ++ own ++ us.map fun (w, _) => (w, w))
  let L0 := match first with
    | some L => if us.isEmpty && lams.isEmpty then L.get else choose r []
    | none => choose r []
  linkedAt n r R L0 tys late lets <|> match ownConsts R r L0 named with
    | [] => none
    | own =>
      let r := withOwn r own
      linkedAt n r R (choose r (ownNames own)) tys late lets

/-- The arm of the input `R` where variables name the lambdas of its constraints that capture
variables which the query leaves out (`chooseNamed`, by the link `L`), if it has some: the certificate says nothing
of these lambdas (`no_solution_nameLams`). -/
def namedWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) (L : Link) :
    Option String :=
  match chooseNamed R L with
  | [] => none
  | ds => if namedsCheck R ds then linkedWhy R.vars.length certificate checked r (R.nameLams ds) else none

/-- The constants of the script that stand for the variables of the input (`loweredVars`). -/
def varConsts (certificate : Logos.Sexp) (checked : Checked) : List Term :=
  (namedTerms checked (loweredVars certificate checked)).filterMap fun
    | (_, .Apply (.Apply (.UOp .eq) k) _) => some k
    | _ => none

/-- The arm of the input `R` where variables stand for the lets that lambdas of its constraints capture, if it
has some, and of the query with the definitions of their constants (`chooseLets`, `no_solution_nameLets`). -/
def letsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  match letsOf R with
  | [] => none
  | lets =>
    let r := withVars r (varConsts certificate checked)
    let ds := chooseLets (fun R r own => Link.choose certificate checked R r own) R r lets
    let ls := ds.lets.map (·.d)
    if ls.isEmpty then none else
    if nameLetsCheck R ls then
      linkedWhy R.vars.length certificate checked (withLets r ds) (R.nameLets ls) ds.own (fnLets ls) ds.lams
    else none

/-- The arms of the readings `Rs` of the input: each linked with the query, then each with variables for its
lets, and then each with its lambdas named by variables. The first and the last read the link of the input, which
is computed once. -/
def armsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (Rs : List InputRead) :
    Option String :=
  let Ls := Rs.map fun R => (R, Thunk.mk fun _ => Link.choose certificate checked R r)
  (Ls.findSome? fun (R, L) => linkedWhy R.vars.length certificate checked r R (first := some L)) <|>
    Rs.findSome? (letsWhy certificate checked r) <|> Ls.findSome? fun (R, L) => namedWhy certificate checked r R L.get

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

/-- `armsWhy` of the steps `r`, or else of these without what their query says of a term alone (`withoutRefl`). -/
def readingsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (Rs : List InputRead) :
    Option String :=
  armsWhy certificate checked r Rs <|>
    let r' := withoutRefl r
    if r'.query.length == r.query.length then none else
      armsWhy certificate checked (withVars r' (varConsts certificate checked)) Rs

/-- Under total functions, the uninterpreted functions of the encoded input `Re` have results of types
without functions (`foResTy`) at the type arguments of their interpretations: none for those without type parameters,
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
whose results hold no functions under total functions (`foResultsCheck`), and without variables of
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
        (@linkedWhy ⟨false, [], []⟩ 0 encoded checked r (Inox.BagInput.refinedIn C R0 Re)).map fun _ =>
          "the input has no solution, through the encoding of its bags and of its functions"
      else none
    | none => none

/-- The reading `R` with the types of functions whose function values needn't terminate that the classes by results
take, which may be more than those of the certificate (`failTysOf`). -/
def atLooses [ByResults] (R : InputRead) : InputRead :=
  if ByResults.on then { R with loosePats := ByResults.looses } else R

/-- The arms of the terms `r` that Logos reads from the certificate: those of each reading of the
input linked with the query, and those of its bags, whose theorems take that the semantics admits
every function value, which isn't so of the classes by results (`Oracle.AdmitNeed`). -/
def termsWhy [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : Option String :=
  if !trustOk r then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    readingsWhy certificate checked r
        ((withTermLets (opReadings certificate (inputReadings R0 sigsAt plain))).map atLooses) <|>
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
holds (`no_input_solution_quotients`), which covers the lambdas that `K` accepts. -/
def quotLinkedWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) (K : Option LamCheck) :
    Option String :=
  -- the lambdas of the bodies of its functions are those that the semantics admits (`GenericBodies`)
  if !genericB R then none else
  -- function values compare by their own classes, not by their results
  let _ : ByResults := ⟨false, [], []⟩
  (withFactEqvs certificate checked r).findSome? fun r =>
  withCalls (eqvs := true) R r
      (((Link.choose certificate checked R r).withSourceFns certificate checked r).withQueryInsts R)
      fun r L => match L.withQuots R r with
  | some (L, es) => (L.quotRefs R r).findSome? fun L => match L.quots with
    | some Q => let r := r.answering Q.ans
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
      (R0 :: kindInputs R0 sigsAt).findSome? (quotNegWhy certificate checked r none)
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

/-- The arms of the input with bags that its constraints compare: that of the encoded input `Re` with quotients
(`quotNegWhy`), where a solution of the input `R0` gives one of `Re` (`Inox.BagInput.varsOf`) and evaluation keeps
closures admissible in both (`Inox.BagInput.admCheck`), as in `varsWhy`. The steps are read with the classes of the
constructions of the quotients of `Re` (`quotientRead`), whose laws are those of the bags (`encodedQuotsB`), and the
solver assumes nothing else of the quotients of `Re`. -/
def encodedQuotWhy (certificate : Logos.Sexp) (checked : Checked) (R0 : InputRead) : Option String :=
  let _ : ByResults := ⟨false, [], []⟩
  let encoded := encodedInput certificate
  let checked := quotientRead encoded checked
  match termSteps checked ((tupleNames encoded).map fun s => s.toList.map Char.toNat)
      (quotientHints encoded checked) with
  | .ok r =>
    if !r.trusted.isEmpty then none else
    (encodedReadings certificate).findSome? fun Re =>
      let Re := { Re with contracts := Inox.BagInput.varsContracts certificate R0 Re }
      match Inox.BagInput.varsOf certificate R0 Re with
      | some (L, C) =>
        if Inox.BagInput.admCheck L C R0 Re && encodedQuotsOk L Re &&
            Inox.BagInput.encNoCloCheck C R0 Re &&
            Inox.BagInput.congruentTysB Re.program (Re.vars.map fun p => Re.tyOf p.1 p.2) &&
            (Inox.BagInput.guardsUnused C R0 Re ||
              Inox.BagInput.queryGuardOk R0 && Inox.Joined.fieldsClassCheck R0.ctors R0.sorts &&
              Inox.BagInput.unintClassOk R0 (Inox.BagInput.queryGT R0) &&
              Inox.BagInput.varsClassOk R0 (Inox.BagInput.queryGT R0) &&
              Inox.BagInput.contractsClassOk R0 (Inox.BagInput.queryGT R0)) then
          (quotNegWhy encoded checked r (some (encodedLams L)) (Inox.BagInput.refinedIn C R0 Re)).map fun _ =>
            "the input has no solution, through the encoding of its bags as quotients"
        else none
      | none => none
  | .error _ => none

/-- The arms of the input with bags that its constraints compare, where the encoded input `Re` is that of
`bagsWhy` (`Inox.BagInput.check`), with the merges of maps as interpretations (`Inox.BagInput.encodedInterps`): that
of `Re` with quotients (`quotNegWhy`), as in `encodedQuotWhy`. The interpretations are of the types that `Re`
declares (`Inox.BagInput.interpDeclared`), and the values of the variables of `Re` are congruent by their types
(`Inox.BagInput.congruentTysB`). -/
def encodedBagsWhy (certificate : Logos.Sexp) (checked : Checked) (R0 : InputRead) : Option String :=
  let _ : ByResults := ⟨false, [], []⟩
  let encoded := encodedInput certificate
  let checked := quotientRead encoded checked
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
          (quotNegWhy encoded checked r (some (encodedLams L)) Re).map fun _ =>
            "the input has no solution, through the encoding of its bags as quotients"
        else none
      | none => none
  | .error _ => none

/-- `encodedQuotWhy` and `encodedBagsWhy` of the input of the certificate. -/
def encodedWhy (certificate : Logos.Sexp) (checked : Checked) : Option String :=
  match readInputKinds certificate with
  | .ok (R0, _, _) => encodedQuotWhy certificate checked R0 <|> encodedBagsWhy certificate checked R0
  | .error _ => none

/-- Why the input of the certificate has no solution of the proofs (`InputSolution`), where a
theorem that trusts nothing says so: the first arm that applies, over the readings of the script
and of the input. The arms of the input alone come first: they need no proof to be read. -/
def inputSolutionWhy [_inst : ByResults] (certificate : Logos.Sexp) : Option String :=
  inputWhy certificate <|> match accept certificate with
    | .ok checked =>
      -- the arm of quotients first: the others can't apply where the query has some
      quotientWhy certificate checked <|>
        ((hintsOf certificate checked).findSome? fun (tups, h) => hintedWhy certificate checked tups h) <|>
        -- the arm of the bags that the constraints compare, whose encoding has quotients: it reads the
        -- script again, with the hints of these
        if _inst.on then none else encodedWhy certificate checked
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

/-- Where functions are total, the types of functions of the input `R` other than those of `loosePats` that its lambdas
with an operation that needn't have a value (`mayFail`), or in the body of a function that they call (`selfLams`), may be of,
by the types of their parameters, those of the instances of the functions that it calls included: the function values
of a lambda in the body of a function needn't terminate where the function isn't called. Also those that the semantics
doesn't tell the values of (`toldTy`), as the function in the tail of a stream, with the types that these ask for
(`looseFor`), where these values are the same as themselves all the same (`selfFn`). -/
def failTys (R : InputRead) : List Ty :=
  if !R.total then [] else
  let bodies := R.query ++ R.funs.map fun | .FunDef _ _ _ _ _ b => b
  let As := (bodies.flatMap (Inox.Joined.lamsAt 1000)).filterMap fun (ps, b) =>
    if mayFail R 100 b then some (erase_all (param_types ps)) else none
  let As := As ++ R.funs.flatMap (selfLams R)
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

/-- `failTys` of the input of the certificate, for the classes that go by results. -/
def failTysOf (on : Bool) (certificate : Logos.Sexp) : List Ty :=
  if !on then [] else match readInput certificate with
  | .ok R => failTys R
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
    let Fs := failTysOf on certificate
    if Fs.isEmpty then none else why (Ls ++ Fs)

/-- The equation of `solutionWhyWith`, made here once, so that the modules that unfold it share it. -/
theorem solutionWhyWith_eq_1 : type_of% @solutionWhyWith.eq_1 := @solutionWhyWith.eq_1

/-- Why the input of the certificate has no solution, where a theorem that trusts nothing says
so (`inputSolutionWhy`), including on inputs that assume a proposition (`PropAssume`), from the certificates of `certificatesOf`. -/
def certifyWhy (certificate : Logos.Sexp) : Option String :=
  (certificatesOf certificate).findSome? (solutionWhyWith false)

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
