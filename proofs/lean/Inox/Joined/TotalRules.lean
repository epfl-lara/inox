/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.OneObject
public import Inox.CallTables
public import Inox.Uniq
public import Inox.Joined.FreeCalls
public import Inox.Joined.Structural
public import Inox.Rules.StepCalls
public import Inox.Rules.ReachTab
public import Inox.Reached.CondAlls
public import Inox.Reached.LetAlls
public import Inox.Joined.BodyRuns
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The calls that have values without a step that says so, and their equations

A call of a function of the query has a value where the calls of its body have some and its
assumptions hold (`defCalls`). Where the functions of the input are total, the applications of
function values at arguments of the types of their parameters also have values (`totalApps`), and
with them the calls of the functions of the query that only forward to an uninterpreted function.
The intended model answers the calls of the typing symbols, and the codes of the uninterpreted
functions are its constants (`modelCalls`). A function that recurses on a part of an argument, such as
one that reads a list to its end, has values at all arguments (`structCalls`), whether an equation
defines it or not (`callDefs`). The functions that no equation defines have the bodies that the link
gives them (`freeCalls`). `totalK` starts with these and alternates the others,
for the calls that the script and the bodies of the functions name, their assumptions included
(`totalCands`), and `defClauses` has the equations of the calls of functions that it finds, under
their guards.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms
open Inox.Rules (FnDef DefOk eqDef defOk_eqDef guardOf guardOf_sound defConds called_of_defConds clauseCalls
  RespOk respFns respFns_ok callTab defCondsT_eq DefRead defRead defCondsR
  defCondsR_eq)

/-- `defEq`, among the equations `es`, where `D` are the datatypes of the query: read once for all
calls. -/
def defEqIn (es : List Equation) (D : List Data) (c : SmtTerm) : Option Equation :=
  es.find? fun e =>
    decide (smtHead c = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
      decide ((smtArgs c).length = (sigOf e).params.length)

/-- The equation of the function that `c` calls, to all its arguments. -/
def defEq (r : TermSteps) (c : SmtTerm) : Option Equation := defEqIn (funEqs r) (dataOf r) c

/-- The body of the function that `c` calls, at the arguments of `c`. -/
def defBodyIn (es : List Equation) (D : List Data) (c : SmtTerm) : Option SmtTerm :=
  (defEqIn es D c).bind fun e => match __eo_to_smt e.term with
    | .eq _ rhs => some (substSmt (bindParams e.params (smtArgs c)) rhs)
    | _ => none

/-- `defBodyIn` for the functions of the equations of `r`. -/
def defBody (r : TermSteps) (c : SmtTerm) : Option SmtTerm := defBodyIn (funEqs r) (dataOf r) c

/-- What `defEqIn` compares with a call, of the equations `es`: the function of each and the number of
its parameters, with the equation. -/
def defTab (es : List Equation) (D : List Data) : List (SmtTerm × Nat × Equation) :=
  es.map fun e => let s := sigOf e; (.UConst (nm s.name) (s.toDef D).ty, s.params.length, e)

/-- `defEqIn`, from the table `T` of the equations (`defTab`). -/
def defEqT (T : List (SmtTerm × Nat × Equation)) (c : SmtTerm) : Option Equation :=
  let h := smtHead c
  let n := (smtArgs c).length
  (T.find? fun q => decide (h = q.1) && decide (n = q.2.1)).map (·.2.2)

theorem defEqT_eq (es : List Equation) (D : List Data) : defEqT (defTab es D) = defEqIn es D := by
  funext c
  simp only [defEqT, defTab, defEqIn, List.find?_map, Option.map_map, Function.comp_def, Option.map_id']

/-- The calls among the terms `C` of functions of equations, each with a guard where the calls of the
function's body have values, given that those of `J` have some where their guards hold, where the
arguments have values of Inox, which `V` tells, and where the assumptions of the body and the checks of
the refinements of its result hold (`defConds`). The calls
of functions that the graph may answer (`Equation.answered`) are left out. -/
def defCalls (r : TermSteps) (V : ValSig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id)
    (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  C.filterMap fun c => match defEqIn es D c with
    | some e =>
      if !e.answered && decide (spine (smtHead c) (smtArgs c) = c) && paramsB e.params (smtArgs c) then
        (valArgs V.vals ((sigOf e).params.map Prod.snd) (smtArgs c)).bind fun A =>
          let G := A ++ defConds D S J Rs e (smtArgs c)
          if G.contains (.Boolean true) then none else some (guardOf G, c)
      else none
    | none => none

/-- The table `T` of equations (`defTab`), each with the types of its parameters and what `defCondsR` reads. -/
def readTab (D : List Data) (S : List Sig) (T : List (SmtTerm × Nat × Equation)) :
    List (SmtTerm × Nat × Equation × List Ty × DefRead) :=
  T.map fun q => (q.1, q.2.1, q.2.2, (sigOf q.2.2).params.map Prod.snd, defRead D S q.2.2)

/-- `defEqT`, from the table of `readTab`. -/
def readEqT (T : List (SmtTerm × Nat × Equation × List Ty × DefRead)) (c : SmtTerm) :
    Option (Equation × List Ty × DefRead) :=
  let h := smtHead c
  let n := (smtArgs c).length
  (T.find? fun q => decide (h = q.1) && decide (n = q.2.1)).map (·.2.2)

theorem readEqT_eq (D : List Data) (S : List Sig) (T : List (SmtTerm × Nat × Equation)) (c : SmtTerm) :
    readEqT (readTab D S T) c = (defEqT T c).map fun e => (e, (sigOf e).params.map Prod.snd, defRead D S e) := by
  simp only [readEqT, readTab, defEqT, List.find?_map, Option.map_map, Function.comp_def]

/-- `defCalls`, which reads the signatures of the equations and the calls of `J` once for all calls. -/
def defCallsOnce (r : TermSteps) (V : ValSig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id)
    (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  let o := oneObject (dataOf r, J, C)
  let D := o.1; let J := o.2.1; let C := o.2.2
  let S := sigsR r
  let T := readTab D S (defTab (funEqs r) D)
  let Tb := callTab J
  C.filterMap fun c => match readEqT T c with
    | some (e, As, q) =>
      if !e.answered && decide (spine (smtHead c) (smtArgs c) = c) && paramsB e.params (smtArgs c) then
        (valArgs V.vals As (smtArgs c)).bind fun A =>
          let G := A ++ defCondsR D S Tb Rs q (smtArgs c)
          if G.contains (.Boolean true) then none else some (guardOf G, c)
      else none
    | none => none

@[csimp] theorem defCalls_eq_once : @defCalls = @defCallsOnce := by
  funext r V J Rs C
  simp only [defCalls, defCallsOnce, oneObject_eq, readEqT_eq, defEqT_eq]
  refine List.filterMap_congr fun c _ => ?_
  cases defEqIn (funEqs r) (dataOf r) c with
  | none => rfl
  | some e => simp only [Option.map_some, defCondsR_eq, defCondsT_eq]

/-- The applications in the body of the function of the equations `es` that `c` calls, with its
assumptions, at the arguments of `c`, where `D` are the datatypes of the query. -/
def srcCalls (es : List Equation) (D : List Data) (c : SmtTerm) : List SmtTerm :=
  match defEqIn es D c with
  | none => []
  | some e => match __eo_to_smt (e.source.getD e.term) with
    | .eq _ rhs => (appTerms rhs).map (substSmt (bindParams e.params (smtArgs c)))
    | _ => []

/-- `srcCalls`, from the table `T` of the equations (`defTab`), with the parameters and the applications
in the body of each equation in the place of the equation. -/
def srcCallsT (T : List (SmtTerm × Nat × List (native_String × SmtType) × List SmtTerm)) (c : SmtTerm) :
    List SmtTerm :=
  let h := smtHead c
  let as := smtArgs c
  match T.find? fun q => decide (h = q.1) && decide (as.length = q.2.1) with
  | none => []
  | some (_, _, ps, ts) => ts.map (substSmt (bindParams ps as))

/-- The table that `srcCallsT` reads. -/
def srcTab (es : List Equation) (D : List Data) :
    List (SmtTerm × Nat × List (native_String × SmtType) × List SmtTerm) :=
  (defTab es D).map fun (h, n, e) => (h, n, e.params,
    match __eo_to_smt (e.source.getD e.term) with
    | .eq _ rhs => appTerms rhs
    | _ => [])

theorem srcCallsT_eq (es : List Equation) (D : List Data) : srcCallsT (srcTab es D) = srcCalls es D := by
  funext c
  simp only [srcCallsT, srcTab, srcCalls, ← defEqT_eq, defEqT, List.find?_map, Function.comp_def]
  cases (defTab es D).find? fun q => decide (smtHead c = q.1) && decide ((smtArgs c).length = q.2.1) with
  | none => rfl
  | some q =>
    simp only [Option.map_some]
    cases __eo_to_smt (q.2.2.source.getD q.2.2.term) <;> rfl

/-- The function `g` of the query is a typing symbol of the link, also of a type that mentions variables of the
input (`Link.tysD`). -/
def Link.isSym (L : Link) (g : Id) : Bool :=
  (L.tys.find? (·.1 == g)).isSome || (L.tysD.find? (·.1 == g)).isSome

/-- The typing symbol of the link that the call `c` is one of, where the datatypes and the signatures of
the query are `D` and `S`. -/
def symOf (D : List Data) (S : List Sig) (L : Link) (c : SmtTerm) : Option Sig :=
  S.find? fun s => !s.prop &&
    L.isSym s.name && decide (s.params.length = 1) &&
      decide (c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c))

/-- The constants of the query that are the codes of the uninterpreted functions, as calls of functions
of no parameters. -/
def codeCalls (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  L.υ.filterMap fun (f, c) =>
    match R.unintTys.find? (·.1 == L.fn f), L.ψ.lookup f,
      (sigsR r).find? fun s => decide (s.name = c) && s.params.isEmpty && !s.prop with
    | some _, some _, some s => some (.UConst (nm s.name) (s.toDef (dataOf r)).ty)
    | _, _, _ => none

/-- The calls of functions of the query that the intended model answers at any values of Inox, which
`V` tells the arguments to have: those of the typing symbols among `C`, and the codes of the
uninterpreted functions. -/
def modelCalls (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  (codeCalls R r L).map (.Boolean true, ·) ++ C.filterMap fun c => (symOf D S L c).bind fun s =>
    (valArgs V.vals (s.params.map Prod.snd) (smtArgs c)).map fun A => (guardOf A, c)

/-- The terms `C`, and the calls that `keep` accepts of the bodies of the functions that they call,
`n` times over, where `src` gives the calls of the body of the function that a term calls. -/
def bodyCands (src : SmtTerm → List SmtTerm) (keep : SmtTerm → Bool) :
    Nat → List SmtTerm → List SmtTerm
  | 0, C => C
  | n + 1, C => bodyCands src keep n
    (C ++ C.flatMap fun c => (src c).filter keep).uniqT

/-- The terms of `ks` of the sorts of the parameters `ps`, or some constants of `cs` where `ks` has
none, as for a parameter that the quantifier doesn't use. -/
def instTuples (ks : List SmtTerm) (cs : Unit → List SmtTerm) (D : List Data) : List (Id × Ty) → List (List SmtTerm)
  | [] => [[]]
  | p :: ps =>
    let of (l : List SmtTerm) := l.filter fun u => paramsB (ptys D [p]) [u]
    let us := of ks
    let us := if us.isEmpty then (of (cs ())).uniqT.take 4 else us
    (us.flatMap fun u => (instTuples ks cs D ps).map (u :: ·)).take 256

/-- The calls that `keep` accepts of the instances of the quantifiers that the query assumes
(`condAlls`), and of the assumptions in their bodies, which the terms leave out, at the arguments of the
calls `C`, and at those of the calls that the constants among these are defined as, such as the captures of
a lambda. -/
def instCalls (r : TermSteps) (keep : SmtTerm → Bool) (C : List SmtTerm) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let as := C.flatMap smtArgs
  let ks := (as ++ r.fresh.flatMap fun
    | .define c t => if as.contains (__eo_to_smt c) then smtArgs (__eo_to_smt t) else []
    | _ => []).uniqT
  ((queryEv r).flatMap condAlls).flatMap fun a =>
    let ts := ((a.body :: asmConds 1000 a.body).flatMap fun e => appTerms (tr D S (a.ps ++ Γ) e)).uniqT
    (instTuples ks (fun _ => []) D a.ps).flatMap fun us =>
      (ts.map (substSmt (bindParams (ptys D a.ps) us))).filter keep

/-- The equations of the functions whose bodies assume universal quantifiers. -/
def quantEqs (r : TermSteps) : List Equation :=
  (funEqs r).filter fun e => !(qasmsC (dataOf r) (sigsR r) (sigOf e).params [] (bodyOf e)).isEmpty

/-- The calls that `keep` accepts of the instances of the quantifiers that the bodies of the functions of
the calls `C` assume (`qasmsC`), and of the assumptions in the bodies of these, at the arguments of `C`. -/
def bodyInstCalls (r : TermSteps) (keep : SmtTerm → Bool) (C : List SmtTerm) : List SmtTerm :=
  let es := quantEqs r
  if es.isEmpty then [] else
  let D := dataOf r
  let S := sigsR r
  let ks := (C.flatMap smtArgs).uniqT
  C.flatMap fun c => (es.filter fun e => smtHead (lhsOf e) == smtHead c && paramsB e.params (smtArgs c)).flatMap fun e =>
    (qasmsC D S (sigOf e).params (bindParams e.params (smtArgs c)) (bodyOf e)).flatMap fun (_, a) =>
      let ps := paramPairs a.ps
      let ts := ((a.q :: asmConds 1000 a.q).flatMap fun e => appTerms (tr D S (ps ++ a.ctx) e)).uniqT
      (instTuples ks (fun _ => []) D ps).flatMap fun us =>
        (ts.map fun t => substSmt a.σ (substSmt (bindParams (ptys D ps) us) t)).filter keep

/-- The calls that `keep` accepts in the guards of the clauses of the steps and of the facts, such as those
whose values two lambdas capture, in the clause that they are equal where these are. -/
def callsInGuards (r : TermSteps) (keep : SmtTerm → Bool) : List SmtTerm :=
  ((Inox.Extend.extend r.base r.fresh ++ r.facts).map __eo_to_smt).flatMap fun
    | .imp g _ => (appTerms g).filter keep
    | _ => []

/-- The calls that `keep` accepts of the bodies of the lambdas that the calls `C` apply. -/
def lamBodyCalls (r : TermSteps) (keep : SmtTerm → Bool) (C : List SmtTerm) : List SmtTerm :=
  let es := r.lambdas.filterMap fun e => match __eo_to_smt e.term with
    | .eq lhs rhs => (smtArgs lhs).head?.map fun l => (e.params, smtHead lhs, l, appTerms rhs)
    | _ => none
  C.flatMap fun c =>
    let us := smtArgs c
    (es.filter fun (ps, h, l, _) => h == smtHead c && us.head? == some l && paramsB ps us).flatMap
      fun (ps, _, _, ts) => (ts.map (substSmt (bindParams ps us))).filter keep

/-- The calls whose values `totalK` looks for: those of the clauses of the steps and of the facts,
those of the bodies of the lambdas that their guards apply, those of the instances of the quantifiers of the query and of the bodies of its functions at their arguments,
and of the bodies of the functions that they call. -/
def totalCands (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let fs := freeFns R r L
  let keep := fun c => appCallIn R L D S c || (defEqIn es D c).isSome || (symOf D S L c).isSome ||
    (freeOf fs D c).isSome
  let G := (callsInGuards r keep).uniqT
  let C := ((clauseCalls r keep).map Prod.snd ++ G ++ lamBodyCalls r keep G).uniqT
  bodyCands (fun c => srcCalls es D c ++ freeSrc fs D S c) keep 2 (C ++ (instCalls r keep C ++ bodyInstCalls r keep C)).uniqT

/-- The calls of `A`, each with the conjuncts of its guard, that `K` doesn't have under a guard of some
of these conjuncts, nor those of `A` before them. -/
def weakestIn : List (List SmtTerm × SmtTerm × SmtTerm) → List (List SmtTerm × SmtTerm × SmtTerm) →
    List (SmtTerm × SmtTerm)
  | _, [] => []
  | K, p :: A =>
    if K.any fun q => decide (q.2.2 = p.2.2) && q.1.all p.1.contains then weakestIn K A
    else p.2 :: weakestIn (p :: K) A

/-- `weakestIn`, where `T` has the conjuncts of the guards of each call of `K`: a call is only compared with
those of the same call, and the conjuncts of its guard are in a set. -/
def weakestTab (T : @Std.HashMap SmtTerm (List (List SmtTerm)) smtBEq _) :
    List (List SmtTerm × SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | [] => []
  | p :: A =>
    let gs := T.getD p.2.2 []
    if gs.isEmpty then p.2 :: weakestTab (T.insert p.2.2 [p.1]) A
    else
      let s := Inox.Rules.callSet p.1
      if gs.any fun g => g.all s.has then weakestTab T A
      else p.2 :: weakestTab (T.insert p.2.2 (p.1 :: gs)) A

/-- `weakestIn`, by `weakestTab`. -/
def weakestInOnce (K A : List (List SmtTerm × SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  weakestTab (Inox.Rules.groupTab (K.map fun q => (q.2.2, q.1))) A

@[csimp] theorem weakestIn_eq_once : @weakestIn = @weakestInOnce := by
  funext K A
  induction A generalizing K with
  | nil => rfl
  | cons p A ih =>
    have hg : (Inox.Rules.groupTab (K.map fun q => (q.2.2, q.1))).getD p.2.2 [] =
        (K.filter fun q => decide (q.2.2 = p.2.2)).map (·.1) := by
      rw [Inox.Rules.groupTab_getD, List.filter_map, List.map_map]; rfl
    have hs : (Inox.Rules.callSet p.1).has = p.1.contains := by
      funext t
      rw [Bool.eq_iff_iff, Inox.Rules.callSet_has, List.contains_iff_mem]
    have ha : (K.any fun q => decide (q.2.2 = p.2.2) && q.1.all p.1.contains) =
        ((Inox.Rules.groupTab (K.map fun q => (q.2.2, q.1))).getD p.2.2 []).any fun g => g.all p.1.contains := by
      rw [hg, List.any_map, List.any_filter]; rfl
    have hi : weakestIn (p :: K) A = weakestTab ((Inox.Rules.groupTab (K.map fun q => (q.2.2, q.1))).insert p.2.2
        (p.1 :: (Inox.Rules.groupTab (K.map fun q => (q.2.2, q.1))).getD p.2.2 [])) A := by
      rw [ih, weakestInOnce, List.map_cons, Inox.Rules.groupTab_cons]
    unfold weakestInOnce weakestTab weakestIn
    dsimp only
    rw [ha, hi, ih K, weakestInOnce, hs]
    split
    · next h =>
      rw [ite_eq_right fun he => by rw [List.isEmpty_iff.mp he] at h; cases h]
    · cases (Inox.Rules.groupTab (K.map fun q => (q.2.2, q.1))).getD p.2.2 [] <;> rfl

theorem mem_weakestIn {q : SmtTerm × SmtTerm} : ∀ {A K : List (List SmtTerm × SmtTerm × SmtTerm)},
    q ∈ weakestIn K A → ∃ p ∈ A, p.2 = q
  | [], _, h => by simp [weakestIn] at h
  | p :: A, K, h => by
    unfold weakestIn at h
    split at h
    · obtain ⟨p', hp, he⟩ := mem_weakestIn h
      exact ⟨p', List.mem_cons_of_mem _ hp, he⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨p, List.mem_cons_self, rfl⟩
      · obtain ⟨p', hp, he⟩ := mem_weakestIn h
        exact ⟨p', List.mem_cons_of_mem _ hp, he⟩

/-- The nodes that are left of `n` after those of the term `t`, if there are that many. -/
def roomAfter : SmtTerm → Nat → Option Nat
  | _, 0 => none
  | .and a b, n + 1 | .or a b, n + 1 | .imp a b, n + 1 | .eq a b, n + 1 | .Apply a b, n + 1
  | .plus a b, n + 1 | .neg a b, n + 1 | .mult a b, n + 1 | .lt a b, n + 1 | .leq a b, n + 1
  | .gt a b, n + 1 | .geq a b, n + 1 => (roomAfter a n).bind (roomAfter b)
  | .not a, n + 1 => roomAfter a n
  | .ite c a b, n + 1 => ((roomAfter c n).bind (roomAfter a)).bind (roomAfter b)
  | _, n + 1 => some n

/-- The nodes that the guard of a call may have (`weakest`). -/
def guardRoom : Nat := 20000

/-- The calls of `A` that have values under weaker guards than in `K` and than the others of `A`: a
call that has a value under a guard has one under each guard with more conjuncts, so that these say
nothing more. Guards that are too large (`guardRoom`) are left out: with each further iteration of
`totalIter`, that of a call has those of the calls of the function's body in it, at arguments with the
bindings of the body in place. -/
def weakest (K A : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let lits := fun (q : SmtTerm × SmtTerm) => (Inox.Rules.conjuncts q.1, q)
  weakestIn (K.map lits) (((A.filter fun q => (roomAfter q.1 guardRoom).isSome).map lits).mergeSort fun p q => p.1.length ≤ q.1.length)

theorem mem_weakest {K A : List (SmtTerm × SmtTerm)} {q : SmtTerm × SmtTerm} (h : q ∈ weakest K A) :
    q ∈ A := by
  obtain ⟨p, hp, rfl⟩ := mem_weakestIn h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hp)
  exact List.mem_of_mem_filter hq

/-- `totalCands`, which reads the equations of the query once for all calls. -/
def totalCandsOnce (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let T := defTab es D
  let T' := srcTab es D
  let fs := freeFns R r L
  let keep := fun c => appCallIn R L D S c || (defEqT T c).isSome || (symOf D S L c).isSome ||
    (freeOf fs D c).isSome
  let G := (callsInGuards r keep).uniqT
  let C := ((clauseCalls r keep).map Prod.snd ++ G ++ lamBodyCalls r keep G).uniqT
  bodyCands (fun c => srcCallsT T' c ++ freeSrc fs D S c) keep 2 (C ++ (instCalls r keep C ++ bodyInstCalls r keep C)).uniqT

@[csimp] theorem totalCands_eq_once : @totalCands = @totalCandsOnce := by
  funext R r L
  simp only [totalCands, totalCandsOnce, defEqT_eq, srcCallsT_eq]

/-- The calls among `C` that have values, given that those of `J` and `K` have
some, after `K`: the applications of function values under total functions, the calls of the
functions `T`, which recurse on a part of an argument, and those of the
functions whose bodies have values with them, also of those of `fs`, which no equation defines,
under the weakest guards (`weakest`), `n` times over. -/
def totalIter [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (fs : List (Sig × Expr)) (T Rs : List Id)
    (Ca Cd Cf : List SmtTerm) (ls : List TRef)
    (J : List (SmtTerm × SmtTerm)) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, K => K
  | n + 1, K =>
    let A := weakest (J ++ K) (totalApps R r L ls Ca (J ++ K))
    let K1 := K ++ A
    let V := linkVals R r L (J ++ K1)
    let B := weakest (J ++ K1) (structCalls (dataOf r) (sigsR r) T V (Cd ++ Cf) ++ defCalls r V (J ++ K1) Rs Cd ++
      freeCalls fs (dataOf r) (sigsR r) V (J ++ K1) Rs Cf)
    if A.isEmpty && B.isEmpty then K1 else totalIter R r L fs T Rs Ca Cd Cf ls J n (K1 ++ B)

/-- `f` from `a`, until it says that it is done or `n` times over. -/
def untilDone {α : Type} (f : α → α × Bool) : Nat → α → α
  | 0, a => a
  | n + 1, a => match f a with
    | (b, true) => b
    | (b, false) => untilDone f n b

theorem untilDone_step {α : Type} {f : α → α × Bool} {n : Nat} {a b c : α} {p : Bool}
    (h : f a = if p then (b, true) else (c, false)) :
    untilDone f (n + 1) a = if p then b else untilDone f n c := by
  cases p <;> simp [untilDone, h]

/-- One pass of `totalIter`, which is done where it finds no calls. It doesn't recurse, so that the checker reads the
certificate once for all passes (`Inox/ReadOnce.lean`). -/
def totalStep [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (fs : List (Sig × Expr)) (T Rs : List Id)
    (Ca Cd Cf : List SmtTerm) (ls : List TRef) (J K : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) × Bool :=
  let A := weakest (J ++ K) (totalApps R r L ls Ca (J ++ K))
  let K1 := K ++ A
  let V := linkVals R r L (J ++ K1)
  let B := weakest (J ++ K1) (structCalls (dataOf r) (sigsR r) T V (Cd ++ Cf) ++ defCalls r V (J ++ K1) Rs Cd ++
    freeCalls fs (dataOf r) (sigsR r) V (J ++ K1) Rs Cf)
  if A.isEmpty && B.isEmpty then (K1, true) else (K1 ++ B, false)

/-- `totalIter`, in passes of `totalStep`. -/
def totalIterOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (fs : List (Sig × Expr)) (T Rs : List Id)
    (Ca Cd Cf : List SmtTerm) (ls : List TRef) (J : List (SmtTerm × SmtTerm)) (n : Nat)
    (K : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  untilDone (totalStep R r L fs T Rs Ca Cd Cf ls J) n K

@[csimp] theorem totalIter_eq_once : @totalIter = @totalIterOnce := by
  funext _ R r L fs T Rs Ca Cd Cf ls J n K
  unfold totalIterOnce
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    simp only [totalIter, ih]
    exact (untilDone_step rfl).symm

/-- The functions of the query with their bodies: those of its equations, and those of `fs`, which no
equation defines, with the checks of the refinements of their results apart (`splitRefs`), where the
bodies under these are of the types of the results. -/
def callDefs (r : TermSteps) (fs : List (Sig × Expr)) : List FnDef :=
  (funEqs r).map eqDef ++ fs.filterMap fun (s, b) =>
    match infer (dataOf r) (sigsR r) s.params (splitRefs b).2 with
    | some k => if tyBeq k.ty s.ret then some ⟨s, (splitRefs b).1, (splitRefs b).2, false⟩ else none
    | none => none

/-- The names of the typing symbols of the link among the functions `S`: the graph answers them at
every value. -/
def symNames (S : List Sig) (L : Link) : List Id :=
  (S.filter fun s => !s.prop && L.isSym s.name &&
    decide (s.params.length = 1)).map (·.name)

/-- The names of the functions of the query that the graph of the link answers at arguments with the same
normal forms alike (`Link.graphed`), of parameters whose values with the same SMT values have the same
normal forms. -/
def graphNames (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  let SD := foDatas (dataOf r)
  if SD.all (foData (dataOf r) SD) then
    ((sigsR r).filter fun s => !s.prop && !s.app && (s.params.map Prod.snd).all (qArgF (dataOf r) SD) &&
      L.graphed R s.name).map (·.name)
  else []

/-- The functions of the query that have values at all values of the same SMT values, where they have one at
some (`respFns`): the typing symbols, those that the graph of the link answers (`graphNames`), and those
whose bodies show it. -/
def callResp (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  respFns (dataOf r) (sigsR r) (symNames (sigsR r) L ++ graphNames R r L) (callDefs r (freeFns R r L))

unseal Inox.Joined.Link.rtypSym in
theorem callResp_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    callResp { R with interps := is } r L = callResp R r L := rfl

/-- The functions that `callDefs` gives, called at constructions of datatype values: whether `builtRuns`
follows the call `c`. -/
def defCallIn (ds : List FnDef) (D : List Data) (c : SmtTerm) : Bool :=
  ds.any fun e => decide (smtHead c = .UConst (nm e.sig.name) (e.sig.toDef D).ty) &&
    decide ((smtArgs c).length = e.sig.params.length)

/-- The calls that have values where their guards hold, other than those of `J`: `totalApps` adds
applications of function values only under total functions, and those that the calls at constructions
of datatype values go through are followed to the end (`builtRuns`), also those of the typings `ls`. -/
def totalK [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let C := totalCands R r L
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let fs := freeFns R r L
  let ds := callDefs r fs
  let Rs := callResp R r L
  let K := totalIter R r L fs (structFns D S ds Rs (ds.length + 1) (symNames S L)) Rs
    (C.filter (appCallIn R L D S))
    (C.filter fun c => (defEqIn es D c).isSome) (C.filter fun c => (freeOf fs D c).isSome) ls J 8
    (modelCalls R r L (linkVals R r L J) C)
  K ++ (builtRuns D S ds (defCallIn ds D) 16 (J ++ K)).withoutP (J ++ K)

/-- `totalK`, which reads the equations of the query once for all calls. -/
def totalKOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let C := totalCands R r L
  let D := dataOf r
  let S := sigsR r
  let T := defTab (funEqs r) D
  let fs := freeFns R r L
  let ds := callDefs r fs
  let Rs := callResp R r L
  let K := totalIter R r L fs (structFns D S ds Rs (ds.length + 1) (symNames S L)) Rs
    (C.filter (appCallIn R L D S))
    (C.filter fun c => (defEqT T c).isSome) (C.filter fun c => (freeOf fs D c).isSome) ls J 8
    (modelCalls R r L (linkVals R r L J) C)
  K ++ (builtRuns D S ds (defCallIn ds D) 16 (J ++ K)).withoutP (J ++ K)

@[csimp] theorem totalK_eq_once : @totalK = @totalKOnce := by
  funext _ R r L ls J
  simp only [totalK, totalKOnce, defEqT_eq]

/-- The equations of the calls of functions of `J`, which have values where their guards hold, under
these guards. -/
def defClauses (r : TermSteps) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let qs := (Inox.Rules.pathsI r).eqs
  let D := dataOf r
  let es := funEqs r
  J.uniqP.filterMap fun (g, c) => (defBodyIn es D c).bind fun b =>
    if guardedEq0 qs J g c b then some (.imp g (.eq c b)) else none

/-- What `guardedEq0` asks of a guard `g` and a call `lhs` of `J`, where `qs` has the equations with
the functions that they are of, and `m` the sorts of the guards: only the equations of the function of
the call are read. -/
def eqOfCall (m : BoolTab) (qs : List (SmtTerm × Equation)) (g lhs rhs : SmtTerm) : Bool :=
  m.isBool g &&
    let h := smtHead lhs
    qs.any fun q => decide (q.1 = h) && eqInstB q.2 (.eq lhs rhs) (smtArgs lhs)

theorem eqOfCall_eq (qs : List Equation) {J : List (SmtTerm × SmtTerm)} {g lhs : SmtTerm}
    (h : (g, lhs) ∈ J) (gs : List SmtTerm) (rhs : SmtTerm) :
    eqOfCall (boolTab gs) (qs.map fun e => (smtHead (lhsOf e), e)) g lhs rhs = guardedEq0 qs J g lhs rhs := by
  have hc : J.contains (g, lhs) = true := List.contains_iff_mem.mpr h
  simp only [eqOfCall, boolTab_isBool, guardedEq0, hc, Bool.true_and, List.any_map, Function.comp_def, Bool.and_comm]

/-- The body of the function that `c` calls, by the table `T` of the equations (`defTab`), at the arguments of
`c`, where one of the equations `qs` gives it. -/
def eqBody (T : List (SmtTerm × Nat × Equation)) (qs : List (SmtTerm × Equation)) (c : SmtTerm) : Option SmtTerm :=
  ((defEqT T c).bind fun e => match __eo_to_smt e.term with
    | .eq _ rhs => some (substSmt (bindParams e.params (smtArgs c)) rhs)
    | _ => none).bind fun b =>
    let h := smtHead c
    if qs.any fun q => decide (q.1 = h) && eqInstB q.2 (.eq c b) (smtArgs c) then some b else none

/-- `defClauses`, which reads the datatypes and the equations of the query once for all calls, and the
equations of a call once for all its guards. -/
def defClausesOnce (r : TermSteps) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let J := oneObject J
  let qs := (Inox.Rules.pathsI r).eqs.map fun e => (smtHead (lhsOf e), e)
  let T := defTab (funEqs r) (dataOf r)
  let m := boolTab (J.map Prod.fst)
  let bs := Inox.Rules.memoOf (eqBody T qs) (J.map Prod.snd)
  J.uniqP.filterMap fun (g, c) => (Inox.Rules.memoGet (eqBody T qs) bs c).bind fun b =>
    if m.isBool g then some (.imp g (.eq c b)) else none

@[csimp] theorem defClauses_eq_once : @defClauses = @defClausesOnce := by
  funext r J
  simp only [defClauses, defClausesOnce, oneObject_eq, Inox.Rules.memoGet_eq, eqBody, defEqT_eq, defBodyIn]
  refine List.filterMap_congr fun q hq => ?_
  have hq : (q.1, q.2) ∈ J := List.mem_eraseDups.mp hq
  simp only [← eqOfCall_eq _ hq (J.map Prod.fst), eqOfCall, Option.bind_assoc]
  refine congrArg _ (funext fun e => ?_)
  split
  swap
  · rfl
  simp only [Option.bind_some]
  generalize List.any _ _ = x
  cases (boolTab (J.map Prod.fst)).isBool q.1 <;> cases x <;> rfl

/-- The clauses `C` that conclude an equation, `g ⇒ x = y`, for the other side of an equation of `B` of
`y`, `z = y` or `y = z`: the name that the steps give to the body of a call. -/
def viaClauses (B C : List SmtTerm) : List SmtTerm :=
  C.flatMap fun
    | .imp g (.eq x y) =>
      if __smtx_typeof x ≠ .RegLan ∧ __smtx_typeof x ≠ .None then B.filterMap fun
        | .eq z w =>
          if __smtx_typeof z ≠ .RegLan ∧ __smtx_typeof z ≠ .None then
            if w = y then some (.imp g (.eq x z)) else if z = y then some (.imp g (.eq x w)) else none
          else none
        | _ => none
      else []
    | _ => []

/-- The clauses of `viaClauses` hold where those that it reads do. -/
theorem viaClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {B C : List SmtTerm}
    (hB : ∀ c ∈ B, __smtx_model_eval M c = .Boolean true)
    (hC : ∀ c ∈ C, __smtx_model_eval M c = .Boolean true) :
    ∀ c ∈ viaClauses B C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next g x y =>
  split at hc
  swap
  · cases hc
  next hx =>
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next z w =>
  split at hc
  swap
  · cases hc
  next hz =>
  have hzw := eval_eq_of_def hty hw hz.1 hz.2 (hB _ he)
  have himp := hC _ hk
  have key : ∀ u, __smtx_model_eval M u = __smtx_model_eval M y →
      __smtx_model_eval M (.imp g (.eq x u)) = .Boolean true := by
    intro u hu
    simp only [__smtx_model_eval, hu] at himp ⊢
    exact himp
  split at hc
  · next h => cases hc; exact key z (h ▸ hzw)
  · split at hc
    · next h => cases hc; exact key w (h ▸ hzw.symm)
    · cases hc

theorem totalIter_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (fs : List (Sig × Expr)) (T Rs : List Id) (Ca Cd Cf : List SmtTerm) (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    ∀ (n : Nat) (K : _),
    totalIter { R with interps := is } r L fs T Rs Ca Cd Cf ls J n K = totalIter R r L fs T Rs Ca Cd Cf ls J n K
  | 0, _ => rfl
  | n + 1, K => by
    simp only [totalIter, totalApps_interps, linkVals_interps,
      totalIter_interps R is r L fs T Rs Ca Cd Cf ls J n]

unseal Inox.Joined.Link.rtypSym in
theorem freeFns_interpsK (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    freeFns { R with interps := is } r L = freeFns R r L := rfl

unseal Inox.Joined.Link.rtypSym in
theorem appCallIn_interpsK (R : InputRead) (is : List Interpretation) (L : Link) :
    appCallIn { R with interps := is } L = appCallIn R L := rfl

theorem totalCands_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    totalCands { R with interps := is } r L = totalCands R r L := by
  simp only [totalCands, freeFns_interpsK, appCallIn_interpsK]

unseal Inox.Joined.Link.rtypSym in
theorem modelCalls_interpsK [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    modelCalls { R with interps := is } r L = modelCalls R r L := rfl

theorem totalK_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    totalK { R with interps := is } r L ls J = totalK R r L ls J := by
  simp only [totalK, totalIter_interps, totalCands_interps, freeFns_interpsK, appCallIn_interpsK, callResp_interps,
    linkVals_interps, modelCalls_interpsK]

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {P : Program}

/-- The calls of `defCalls` have values where their guards hold. -/
theorem inv_defCalls [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    {Rs : List Id} (hR : RespOk G O P (dataOf r) (sigsR r) Rs) (C : List SmtTerm) :
    Inv G O P (dataOf r) (sigsR r) M (defCalls r V J Rs C) := by
  rintro ⟨g, c⟩ hq hg
  unfold defCalls at hq
  dsimp only at hq
  obtain ⟨c', -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next e he =>
  split at hq
  swap
  · cases hq
  next hc =>
  obtain ⟨A, hA, hq⟩ := Option.bind_eq_some_iff.mp hq
  split at hq
  · cases hq
  cases hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hna, hsp⟩, hpar⟩ := hc
  have hna : e.answered = false := by simpa using hna
  have hh := List.find?_some he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have heb := hE e (List.mem_of_find?_eq_some he)
  rcases valArgs_ok hvals hA with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (guardOf_sound hg x (List.mem_append_left _ hx))
  rcases called_of_defConds hO hty hF hS hP hw hC hJ hR heb hna hpar hvs hus with ⟨x, hx, h⟩ | h
  · exact absurd h (guardOf_sound hg x (List.mem_append_right _ hx))
  · rwa [← hh.1, hsp] at h

/-- The graph answers the typing symbols of the link at every value. -/
def SymsAns (G : Graph) (L : Link) : Prop :=
  ∀ g, L.isSym g = true → ∃ f, G g = some f ∧ ∀ w, ∃ v, f [w] = .Ok v

/-- The graph of a link answers its typing symbols, those of types that mention variables at their values in a
solution. -/
theorem symsAns_of [ByResults] {opn : Id → Mng} {K : CMap} {CF : Ty → Codes} {E : List Binding}
    (hG : Inox.Rules.TysGraph opn G (dataOf r) O R.program K CF L.tys) (hD : DepGraph O R r L G E) :
    SymsAns G L := by
  intro g h
  obtain ⟨-, W, hD⟩ := hD
  cases h1 : L.tys.find? (·.1 == g) with
  | some t => exact ⟨_, hG g t.1 t.2.1 t.2.2 h1, fun _ => ⟨_, rfl⟩⟩
  | none =>
    cases h2 : L.tysD.find? (·.1 == g) with
    | some t => exact ⟨_, hD g t.1 t.2.1 t.2.2.1 t.2.2.2 h1 h2, fun _ => ⟨_, rfl⟩⟩
    | none => simp [Link.isSym, h1, h2] at h

/-- The calls of `modelCalls` have values. -/
theorem inv_modelCalls [ByResults] {M : SmtModel} {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    (hG : SymsAns G L) (hL : LinkTruth O R r L G) (C : List SmtTerm) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (modelCalls R r L V C) := by
  rintro ⟨g, c⟩ hq hg0
  rcases List.mem_append.mp hq with hc | hc
  · obtain ⟨c', hc, he⟩ := List.mem_map.mp hc
    cases he
    obtain ⟨⟨f, c0⟩, hm, h⟩ := List.mem_filterMap.mp hc
    simp only at h
    split at h
    swap
    · cases h
    next ft g s hfd hg hs =>
    obtain ⟨f', tps, T⟩ := ft
    cases h
    have hsm := List.mem_of_find?_eq_some hs
    have hsc := List.find?_some hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at hsc
    obtain ⟨⟨rfl, hsp⟩, hpr⟩ := hsc
    obtain ⟨gc, j, hgc, hj, -⟩ := (hL.codes f _ g hm hg).2 f' tps T hfd
    exact ⟨s, hsm, [], [], rfl, rfl, by rw [hsp]; exact .nil, 1, .IntV j,
      .inl ⟨hpr, by rw [fcall_graph hgc (by decide)]; exact hj⟩⟩
  · obtain ⟨c', -, h⟩ := List.mem_filterMap.mp hc
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A, hA, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hsm := List.mem_of_find?_eq_some hs
    have h := List.find?_some hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨hpr, ht⟩, hl⟩, hsp⟩ := h
    obtain ⟨f, hf, hv⟩ := hG _ ht
    rcases valArgs_ok hvals hA with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
    · exact absurd h (guardOf_sound hg0 x hx)
    obtain ⟨w, rfl⟩ : ∃ w, vs = [w] := by
      have := hvs.length_eq
      rw [List.length_map, hl] at this
      exact List.length_eq_one_iff.mp this
    obtain ⟨v, hv⟩ := hv w
    exact ⟨s, hsm, _, _, hsp, hus, hvs, 1, v,
      .inl ⟨hpr, by rw [fcall_graph hf (by decide)]; exact hv⟩⟩

/-- The equations of `defClauses` hold. -/
theorem defClauses_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    ∀ c ∈ defClauses r J, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨⟨g, c'⟩, -, h⟩ := List.mem_filterMap.mp hc
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hg => cases h; exact guardedEq0_sound hO hty hS hP hC hJ hg
  · cases h

/-- The functions of `callDefs` have their bodies in the program of the link. -/
theorem defOk_callDefs {O : Oracle} {P : Program} (hF : FoData (dataOf r)) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) (hB : FreeOk G P (freeFns R r L)) :
    ∀ e ∈ callDefs r (freeFns R r L), DefOk G O P (dataOf r) (sigsR r) e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact defOk_eqDef (hE e' he')
  obtain ⟨⟨s, b⟩, hm, he⟩ := List.mem_filterMap.mp he
  simp only at he
  split at he
  swap
  · cases he
  next k hk =>
  split at he
  swap
  · cases he
  next hb =>
  cases he
  have hs := (List.of_mem_zip (List.mem_filter.mp hm).1).1
  refine ⟨List.mem_append_right _ hs, .inl ?_, tyBeq_eq _ _ hb ▸ infer_sound hS.data hF _ _ _ _ hk,
    freeSigs_prop r s hs⟩
  have h := hB _ hm
  simp only [HasBody, HasBodyW, wrapRefs] at h ⊢
  rw [wrapRefs_splitRefs]
  exact h

/-- The typing symbols of the link have a value at every value. -/
theorem symNames_ok (hG : SymsAns G L)
    (hS : SigOk (dataOf r) (sigsR r)) {s : Sig} (hs : s ∈ sigsR r) (h : s.name ∈ symNames (sigsR r) L)
    {vs : List Value} (hvs : List.Forall₂ (HasV (dataOf r)) vs (s.params.map Prod.snd)) :
    ∃ v, SRes G O P 1 s vs v := by
  obtain ⟨s', hs', he⟩ := List.mem_map.mp h
  obtain ⟨hs', hc⟩ := List.mem_filter.mp hs'
  obtain rfl := sig_eq_of_name hS.nodup hs' hs he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨hpr, ht⟩, hl⟩ := hc
  obtain ⟨f, hf, hv⟩ := hG _ ht
  obtain ⟨w, rfl⟩ : ∃ w, vs = [w] := by
    have := hvs.length_eq
    rw [List.length_map, hl] at this
    exact List.length_eq_one_iff.mp this
  obtain ⟨v, hv⟩ := hv w
  exact ⟨v, .inl ⟨hpr, by rw [fcall_graph hf (by decide)]; exact hv⟩⟩

/-- The functions of `graphNames` have values at all values of the same SMT values, where they have one at
some. -/
theorem graphNames_ok (hD : DataOk (dataOf r)) (hS : SigOk (dataOf r) (sigsR r))
    (hG : ∀ g, L.graphed R g = true → ∃ f, G g = some f ∧ SameAt f) :
    RespOk G O P (dataOf r) (sigsR r) (graphNames R r L) := by
  intro s hs hn n vs vs' v hvs hvs' he hv
  unfold graphNames at hn
  dsimp only at hn
  split at hn
  case isFalse => cases hn
  next hSD =>
  obtain ⟨s', hs', hnm⟩ := List.mem_map.mp hn
  obtain ⟨hs', hc⟩ := List.mem_filter.mp hs'
  obtain rfl := sig_eq_of_name hS.nodup hs' hs hnm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
  obtain ⟨⟨⟨hpr, ha⟩, hq⟩, hg⟩ := hc
  obtain ⟨f, hf, hsame⟩ := hG _ hg
  have hcan := trVs_canonDs hD hSD vs vs' _ (fun T h => (qArgF_spec (hq T h)).1)
    (fun T h => (qArgF_spec (hq T h)).2) (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') he
  rcases hv with ⟨-, hv⟩ | ⟨ha', -⟩
  · have hn : ¬ n ≤ 0 := fun h => by
      rw [fcall_zero h] at hv; cases hv
    rw [fcall_graph hf hn] at hv
    obtain ⟨v', hv'⟩ := hsame vs vs' v hcan hv
    exact ⟨n, v', .inl ⟨hpr, by rw [fcall_graph hf hn]; exact hv'⟩⟩
  · rw [ha] at ha'; cases ha'

/-- The functions of `callResp` have values at all values of the same SMT values, where they have one at
some. -/
theorem callResp_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hD : DataOk (dataOf r)) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) (hFr : FreeOk G P (freeFns R r L))
    (hG : SymsAns G L)
    (hGs : ∀ g, L.graphed R g = true → ∃ f, G g = some f ∧ SameAt f)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) :
    RespOk G O P (dataOf r) (sigsR r) (callResp R r L) :=
  respFns_ok hO hty hF hS hP hw hC
    (fun s hs hn n vs vs' v hvs hvs' he hv => (List.mem_append.mp hn).elim
      (fun hn => ⟨1, symNames_ok hG hS hs hn hvs'⟩)
      fun hn => graphNames_ok hD hS hGs s hs hn n vs vs' v hvs hvs' he hv)
    (defOk_callDefs hF hS hE hFr)

/-- The calls of `totalK` have values where their guards hold. -/
theorem inv_totalK [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hKi : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hE : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hFr : FreeOk G (linkProgram R r L) (freeFns R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query (R.CallsTyped O L.outer)
        (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hit : R.InterpsTyped O) (hVals : ValsHold G O R r L M)
    {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M ls)
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ totalK R r L ls J) := by
  have hFo := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hDo := dataOk_of_check hsrc'.1.1.1.1
  have hS := sigOk_of_check hDo hFo hsrc'.1.1.1.2
  have hf : ∀ {K : List (SmtTerm × SmtTerm)} (K' : _),
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M K →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (weakest K' K) :=
    fun _ h q hq => h q (mem_weakest hq)
  have hA : SymsAns G L := by obtain ⟨⟨E, -, -, -, hD⟩, -⟩ := hV; exact symsAns_of hG hD
  have hR := callResp_ok hO hty hDo hFo hS hP hE hFr hA hL.same hsat.1 hM.1
  have hT := structFns_ok hO hty hFo hS hP hsat.1 hM.1 (defOk_callDefs hFo hS hE hFr) hR
    ((callDefs r (freeFns R r L)).length + 1) (T := symNames (sigsR r) L)
    fun s hs hn vs hvs => ⟨vs, rfl, hvs, 1, symNames_ok hA hS hs hn hvs⟩
  have hiter : ∀ (Ca Cd Cf : List SmtTerm) (n : Nat) (K : List (SmtTerm × SmtTerm)),
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ K) →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ totalIter R r L (freeFns R r L)
          (structFns (dataOf r) (sigsR r) (callDefs r (freeFns R r L)) (callResp R r L)
            ((callDefs r (freeFns R r L)).length + 1) (symNames (sigsR r) L)) (callResp R r L)
          Ca Cd Cf ls J n K) := by
    intro Ca Cd Cf n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro K hK
      simp only [totalIter]
      have hA := inv_append hK
        (hf (J ++ K)
          (inv_totalApps hO hRsp hTW hty hsrc hKi hP hG hL hV hM hsat hit hVals hK hls Ca))
      rw [List.append_assoc] at hA
      split
      · exact hA
      refine ih _ ?_
      rw [← List.append_assoc]
      exact inv_append hA (hf _ (inv_append
        (inv_append (inv_structCalls hT (hVals _ hA) (Cd ++ Cf))
          (inv_defCalls hO hty hFo hS hP hE hsat.1 hM.1 (hVals _ hA) hA hR Cd))
        (inv_freeCalls hO hty hFo hS hP hFr hsat.1 hM.1 (hVals _ hA) hA hR Cf)))
  have hK := hiter ((totalCands R r L).filter (appCallIn R L (dataOf r) (sigsR r)))
    ((totalCands R r L).filter fun c => (defEqIn (funEqs r) (dataOf r) c).isSome)
    ((totalCands R r L).filter fun c => (freeOf (freeFns R r L) (dataOf r) c).isSome) 8 _
    (inv_append hJ (inv_modelCalls (hVals _ hJ) hA hL (totalCands R r L)))
  simp only [totalK]
  rw [← List.append_assoc]
  have hB := inv_builtRuns hO hty hS hP (defOk_callDefs hFo hS hE hFr) hsat.1 hM.1 (defCallIn (callDefs r (freeFns R r L)) (dataOf r)) 16 hK
  exact inv_append hK fun q hq => hB q (List.mem_of_mem_filter hq)

end Sound

end Inox.Joined
