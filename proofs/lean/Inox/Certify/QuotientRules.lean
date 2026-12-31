/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltClauses
public import Inox.Certify.AllCalls
public import Inox.Certify.TestedCases
public import Inox.Certify.ClosedGuards
public import Inox.Certify.Rules
public import Inox.Joined.SameFns
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The rules theorem on a solution of the query

`no_solutionQ_rules`: the query has no solution whose graph answers the functions with equations
as these say (`AnswerOk`), where the intended model of the steps exists and each fact is covered in it or follows
from the facts before it (`queryRulesCheck`). Unlike `no_input_solution_rules`, it asks nothing of
how the query comes from an input, so that it applies to any link of inputs that gives such
solutions: that of the inputs with quotients (`Inox.Joined.quot_model`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Logos

/-- The calls that have values where their guards hold, by the steps of `r` alone. -/
def queryVals (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  let J := Inox.Rules.callsI r
  J ++ Inox.Rules.stepCalls r (fun _ => true) J

/-- The conditions of the terms that have values of their types, given that the calls of `J` have some. -/
def typedVals (r : TermSteps) (J : List (SmtTerm × SmtTerm)) : Inox.TypedTerms.ValSig :=
  Inox.TypedTerms.queryVals (dataOf r) (sigsR r) (fun _ => none)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) J

/-- The functions of the equations of the query that have values at all values of the same SMT values, where
they have one at some (`respFns`). -/
def queryResp (r : TermSteps) : List Id :=
  Inox.Rules.respFns (dataOf r) (sigsR r) [] ((funEqs r).map Inox.Rules.eqDef)

/-- The calls among `C` of the functions of the equations whose bodies have values, given that the
calls of `J` have some, and that the functions `Rs` have values at all values of the same SMT values, after
`J`, `n` times over. -/
def callsIter (r : TermSteps) (Rs : List Id) (C : List SmtTerm) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, J => J
  | n + 1, J =>
    let B := (defCalls r (typedVals r J) J Rs C).filter fun q => !J.contains q
    if B.isEmpty then J else callsIter r Rs C n (J ++ B)

/-- The calls of `J`, those that have values under any guard under the guards `gs` instead:
`Inox.Rules.stepCalls` asks that the literals that it knows have the guard. -/
def atGuards (gs : List SmtTerm) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  J.flatMap fun q => if q.1 matches .Boolean true then q :: gs.map (·, q.2) else [q]

/-- The literals `gs`, each with what it makes known (`Paths.under`). -/
def underTable (p : Inox.Bridge.Paths) (gs : List SmtTerm) : List (SmtTerm × List (SmtTerm × Bool)) :=
  gs.map fun g => (g, p.under g)

/-- `Paths.under`, read from the table `T` for the literals in it. -/
def underIn (p : Inox.Bridge.Paths) (T : List (SmtTerm × List (SmtTerm × Bool))) (g : SmtTerm) :
    List (SmtTerm × Bool) :=
  match T.find? fun q => decide (q.1 = g) with
  | some q => q.2
  | none => p.under g

theorem underIn_eq (p : Inox.Bridge.Paths) (gs : List SmtTerm) : underIn p (underTable p gs) = p.under := by
  funext g
  simp only [underIn]
  split
  · next q hq =>
    obtain ⟨g', -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
    have := List.find?_some hq
    simp only [decide_eq_true_eq] at this
    rw [this]
  · rfl

/-- The calls among `C` of the steps with the paths `p`, whose literals `u` gives (`Paths.under`), that
evaluation goes through, given that the calls of `J` have values, after `J`, `n` times over: those that
the bodies of the calls of `J` reach, those that their bodies do, and so on. `N` are the calls of `J` that
no round has read yet, and `all` says that none has read the clauses and quantifiers of `p`. -/
def stepIter (p : Inox.Bridge.Paths) (u : SmtTerm → List (SmtTerm × Bool)) (C : List (SmtTerm × SmtTerm)) :
    Nat → Bool → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, _, J, _ => J
  | n + 1, all, J, N =>
    let base := bif all then p.base else []
    let alls := bif all then p.alls else []
    let B := C.filter fun q => !(J.any fun j => decide (j.2 = q.2) && (decide (j.1 = q.1) || (j.1 matches .Boolean true))) &&
      (let gs := (q.1 :: (p.enab.filter fun e => decide (e.1 = q.1)).flatMap (·.2)).eraseDups
       let N := atGuards gs N
       (p.enab.any fun e => decide (e.1 = q.1) && match e.2 with
          | [] => false
          | [b] => Inox.Bridge.reachedBy p.eqs base alls N (u b) q.2
          | bs => bs.all fun b => Inox.Bridge.reachedBy p.eqs p.base p.alls (atGuards gs J) (u b) q.2) ||
        Inox.Bridge.reachedBy p.eqs base alls N (u q.1) q.2)
    if B.isEmpty then J else stepIter p u C n false (J ++ B) B

/-- `Inox.Bridge.reachedBy`, with the base clauses as terms already. -/
def reachedByT (eqs : List Equation) (base : List SmtTerm) (alls : List (native_String × SmtType × SmtTerm))
    (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  let one := fun c => base.any (Inox.Bridge.reaches K c true) ||
    alls.any (fun a => (smtArgs c).any fun u => Inox.Bridge.reachesAll K c a u) ||
    J.any fun p => decide (known K p.1 = some true) && Inox.Bridge.reachesBody eqs K c p.2
  one c || (Inox.Bridge.eqAlts K c).any one

theorem reachedByT_eq (eqs : List Equation) (base : List Term) :
    reachedByT eqs (base.map __eo_to_smt) = Inox.Bridge.reachedBy eqs base := by
  funext alls J K c
  simp only [reachedByT, Inox.Bridge.reachedBy, List.any_map]
  rfl

/-- `stepIter`, given the base clauses of `p` as terms, which it reads for each call. -/
def stepIterT (p : Inox.Bridge.Paths) (bs : List SmtTerm) (u : SmtTerm → List (SmtTerm × Bool))
    (C : List (SmtTerm × SmtTerm)) :
    Nat → Bool → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, _, J, _ => J
  | n + 1, all, J, N =>
    let base := bif all then bs else []
    let alls := bif all then p.alls else []
    let B := C.filter fun q => !(J.any fun j => smtBEq.beq j.2 q.2 && (smtBEq.beq j.1 q.1 || (j.1 matches .Boolean true))) &&
      (let es := p.enab.filter fun e => smtBEq.beq e.1 q.1
       let gs := (q.1 :: es.flatMap (·.2)).uniqT
       let N := atGuards gs N
       (es.any fun e => match e.2 with
          | [] => false
          | [b] => reachedByT p.eqs base alls N (u b) q.2
          | bbs => bbs.all fun b => reachedByT p.eqs bs p.alls (atGuards gs J) (u b) q.2) ||
        reachedByT p.eqs base alls N (u q.1) q.2)
    if B.isEmpty then J else stepIterT p bs u C n false (J ++ B) B

theorem stepIterT_eq (p : Inox.Bridge.Paths) (u : SmtTerm → List (SmtTerm × Bool)) (C : List (SmtTerm × SmtTerm)) :
    ∀ (n : Nat) (all : Bool) (J N : List (SmtTerm × SmtTerm)),
      stepIterT p (p.base.map __eo_to_smt) u C n all J N = stepIter p u C n all J N
  | 0, _, _, _ => rfl
  | n + 1, all, J, N => by
    have hb : ∀ a b : SmtTerm, smtBEq.beq a b = decide (a = b) := fun a b =>
      Bool.eq_iff_iff.mpr ((smtBEq_iff a b).trans decide_eq_true_iff.symm)
    have hm : (bif all then p.base.map __eo_to_smt else []) = (bif all then p.base else []).map __eo_to_smt := by
      cases all <;> rfl
    simp only [stepIterT, stepIter, stepIterT_eq p u C n, hb, hm, reachedByT_eq, List.any_filter]

/-- `stepIterT`, which reads the base clauses once. -/
def stepIterOnce (p : Inox.Bridge.Paths) (u : SmtTerm → List (SmtTerm × Bool)) (C : List (SmtTerm × SmtTerm))
    (n : Nat) (all : Bool) (J N : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  stepIterT p (p.base.map __eo_to_smt) u C n all J N

@[csimp] theorem stepIter_eq_once : @stepIter = @stepIterOnce := by
  funext p u C n all J N
  exact (stepIterT_eq p u C n all J N).symm

/-- Clauses and calls of a query that a certificate reads, given the calls that have values where their
guards hold. -/
abbrev OfCalls (α : Type) := List (SmtTerm × SmtTerm) → List α

/-- The calls `J`, those that the bodies of the lambdas `qs` that they apply reach, and those that
evaluation goes through given these (`step`). -/
def withLams (r : TermSteps) (qs : List Inox.Rules.LamCode)
    (step : List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  if qs.isEmpty then J else
    step (Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) qs J)

/-- The calls, at the arguments of the calls of the steps of `r`, of the functions of one parameter that
quantifiers which the query assumes call and that no step does: Inox puts the bodies of these in the instances, as
those of the functions that say that the quotients in a value are own classes. -/
def unnamedCalls (r : TermSteps) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let hs := (((queryEv r).flatMap condAlls).flatMap fun a =>
    (appTerms (tr D S (a.ps ++ Γ) a.body)).map smtHead).uniqT
  if hs.isEmpty then [] else
  let C := (Inox.Rules.clauseCalls r fun _ => true).map Prod.snd
  let es := (funEqs r).filterMap fun e => match e.params with
    | [(_, A)] => let h := smtHead (lhsOf e)
      if hs.contains h && !C.any (fun c => decide (smtHead c = h)) then some (h, A) else none
    | _ => none
  if es.isEmpty then [] else
  let ts := ((C.flatMap smtArgs).uniqT).map fun t => (t, __smtx_typeof t)
  es.flatMap fun e => ts.filterMap fun t => if decide (t.2 = e.2) then some (spine e.1 [t.1]) else none

/-- The calls `J`, those of the steps of `r` that evaluation goes through given these, those of the bodies of the
lambdas `qs`, and those of the functions whose bodies have values with them, also ones that no step has (`unnamedCalls`), each under the least guards, and
under none where its guard holds (`closeGuards`). -/
def closeVals (r : TermSteps) (qs : List Inox.Rules.LamCode) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let es := funEqs r
  let keep := fun c => (defEqIn es D c).isSome
  let p := Inox.Rules.pathsI r
  let S := Inox.Rules.clauseCalls r fun _ => true
  let T := underTable p (S.map Prod.fst ++ p.enab.flatMap (·.2)).eraseDups
  let step := fun J => stepIter p (underIn p T) S 8 true J J
  let close := fun J => leastGuards (closeGuards p.norm J)
  close (callsIter r (queryResp r) (bodyCands (srcCalls es D) keep 2
      (((Inox.Rules.clauseCalls r keep).map Prod.snd).eraseDups ++ unnamedCalls r)) 3
    (close (withLams r qs step (step J))))

/-- The calls that have values where their guards hold, given that those of `V` do: those of the steps
of `r`, those of the instances of the quantifiers of the query (`allVals`),
those of the bodies of the lambdas `qs`, and those of the functions whose bodies have values with them
(`closeVals`). -/
def callVals (r : TermSteps) (V : OfCalls (SmtTerm × SmtTerm)) (qs : List Inox.Rules.LamCode) :
    List (SmtTerm × SmtTerm) :=
  closeVals r qs (queryVals r ++ (allVals r ++ V (queryVals r)))

/-- The clauses of `Y` with selections of fields of constructions, with the fields in place of these
(`selAll`): Inox simplifies the terms of its clauses. -/
def foldedClauses (Y : List SmtTerm) : List SmtTerm :=
  (Y.filterMap fun c => let c' := selAll c; if decide (c' = c) then none else some c').uniqT

theorem foldedClauses_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {Y : List SmtTerm}
    (hY : ∀ c ∈ Y, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ Y ++ foldedClauses Y, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  refine (List.mem_append.mp hc).elim (hY c) fun hc => ?_
  obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hc)
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    rw [eval_selAll hty hw]
    exact hY u hu

/-- The clauses `X`, and the equations of the calls of `J`, each under the least guards, with the
equalities that they give two results of a call, and what the clauses say of the equalities of the
steps between calls with given results (`eqClauses`), also where the bodies of the functions of these
calls have branches (`caseClauses`), or where the tests of items hold (`testedCases`). -/
def callsX (r : TermSteps) (J : List (SmtTerm × SmtTerm)) (X : OfCalls SmtTerm) : List SmtTerm :=
  let C := defClauses r J
  let Y := X J ++ C
  let Y := Y ++ foldedClauses Y
  let U := unitsOf Y 4
  let T := stepSubterms r
  Y ++ (joinUnits U ++ (eqClauses T U Y ++ (caseClauses (Inox.Rules.pathsI r).normSel T U Y C ++
    testedCases (Inox.Rules.pathsI r).normSel T U Y C)))

/-- Whether `c` calls a typing function of the link (`Link.typFns`) at a term `z` of the sort of the
datatype of its parameter, a datatype that reaches no refined field (`Inox.TypedTerms.plainNames`), so
that the value of `z` is that of a value that the program of the query types. -/
def typCall (R : InputRead) (r : TermSteps) (L : Link) (c : SmtTerm) : Bool :=
  let D := dataOf r
  let ns := Inox.TypedTerms.plainNames (L.refinements R) D
  match smtArgs c with
  | [z] => (sigsR r).any fun s => !s.prop && decide (c = spine (.UConst (nm s.name) (s.toDef D).ty) [z]) &&
      match s.params with
      | [(_, T)] => L.typFns.any (fun m => m.2.1 == s.name && tyBeq T (.ADTType m.2.2 [])) &&
          (kind D T).isSome && fieldTyN ns T && smtNoReal (trT D T) && decide (__smtx_typeof z = trT D T)
      | _ => false
  | _ => false

/-- The calls of the typing functions of the link (`typCall`) in the instances of the quantifiers at the
arguments of the calls of the clauses: they have values, where the datatypes of the query reach no refined
field. -/
def typCalls (R : InputRead) (r : TermSteps) (L : Link) : List (SmtTerm × SmtTerm) :=
  if !L.typFns.isEmpty && fieldDataN (Inox.TypedTerms.plainNames (L.refinements R) (dataOf r)) (dataOf r) then
    (((Inox.Joined.instCalls r (typCall R r L) ((Inox.Rules.clauseCalls r fun _ => true).map Prod.snd)).uniqT).filter
      (typCall R r L)).map (.Boolean true, ·)
  else []

/-- Whether the model of the quotients of the link answers the function `g` of the query that no table of
the link outside the quotients names: `g` gives the class of a value, or is among the functions that the
quotients answer. -/
def _root_.Inox.Joined.Link.quotAnswers (L : Link) (g : Id) : Bool :=
  L.quots.any fun Q => Q.abs.any (·.2.2 == g) || Q.ans.contains g

/-- Whether `t` is a call `(f x)` of a symbol. -/
def isCallOf (t x : SmtTerm) : Bool := match t with
  | .Apply (.UConst _ _) y => decide (y = x)
  | _ => false

/-- The equations of the calls `(f x)` that the clauses `X` say are `x`, such as those of the classes of the
representations that are ones. -/
def fixedCalls (X : List SmtTerm) : List SmtTerm :=
  X.filterMap fun
    | .eq a b =>
      if isCallOf a b then some (.imp (.Boolean true) (.eq a b))
      else if isCallOf b a then some (.imp (.Boolean true) (.eq b a)) else none
    | _ => none

theorem fixedCalls_true {M : SmtModel} {X : List SmtTerm}
    (hX : ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ fixedCalls X, __smtx_model_eval M c = SmtValue.Boolean true := by
  have heq : ∀ a b, __smtx_model_eval M (.eq a b) =
      __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) := fun a b => by
    simp only [__smtx_model_eval]
  have himp : ∀ a b, __smtx_model_eval M (.eq a b) = .Boolean true →
      __smtx_model_eval M (.imp (.Boolean true) (.eq a b)) = .Boolean true := fun a b h => by
    rw [show __smtx_model_eval M (.imp (.Boolean true) (.eq a b)) =
      __smtx_model_eval_imp (.Boolean true) (__smtx_model_eval M (.eq a b)) by simp only [__smtx_model_eval], h]
    rfl
  intro c hc
  obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
  have hu := hX u hu
  split at hc
  swap
  · cases hc
  split at hc
  · cases hc
    exact himp _ _ hu
  split at hc
  swap
  · cases hc
  cases hc
  refine himp _ _ ?_
  rw [heq, Inox.Refute.model_eval_eq_comm, ← heq]
  exact hu

/-- What the tag checks know of the query without its input, where the calls of `J` have values and the
equations `E` hold: also those of the typing functions (`typCalls`) and the equations of the calls
(`defClauses`), and the values of the types that reach no refined field are typed. -/
def queryTe (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) (E : List SmtTerm := []) :
    TagEnv :=
  let J' := J ++ typCalls R r L
  let ns := Inox.TypedTerms.plainNames (L.refinements R) (dataOf r)
  { plain := (L.refinements R).isEmpty, vals := J', resp := queryResp r,
    call := Inox.Rules.failCall r (dataOf r) (sigsR r), eqs := defClauses r J' ++ E,
    alts := fun T _ => if fieldDataN ns (dataOf r) && fieldTyN ns T then [[]] else [],
    frees := (freeChecks R r L).filter fun p => !L.quotAnswers p.1.name,
    syms := Inox.Joined.typingSyms r L }

/-- An instance of a quantifier of the query. -/
structure QuantInst where
  /-- the body of the quantifier -/
  body : SmtTerm
  /-- the terms of the instance in the places of the parameters -/
  subst : SmtTerm → SmtTerm
  /-- the calls of the instance, each with its normal form -/
  calls : List (SmtTerm × SmtTerm)
  /-- the conditions one of which holds where the instance isn't true -/
  conds : List SmtTerm

/-- Evaluation goes through a call of the normal form `c` in one of the instances `I`, which the literals `K`
say is true. -/
def instHit (I : List QuantInst) (c : SmtTerm) (K : List (SmtTerm × Bool)) : Bool :=
  I.any fun i => i.calls.any fun n => decide (n.2 = c) &&
    (i.conds.all (fun g => decide (red K g = .Boolean false)) && reachesW i.subst K n.1 true i.body)

/-- The calls of `unnamedCalls` that the equations of `te` say are true. -/
def unnamedTrue (r : TermSteps) (te : TagEnv) : List (SmtTerm × Bool) :=
  ((unnamedCalls r).filter fun c => entailedBy [] te.eqs [] c).map (·, true)

theorem kSound_unnamedTrue (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {r : TermSteps} {te : TagEnv}
    (hE : ∀ c ∈ te.eqs, __smtx_model_eval M c = SmtValue.Boolean true) : KSound M (unnamedTrue r te) := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  exact entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hw hE
    (fun _ h => absurd h List.not_mem_nil) (List.mem_filter.mp hc).2

/-- The calls of the steps of `r` that evaluation goes through, under their guards, in the instances of the
universal quantifiers that the query assumes under conditions (`queryAlls`), where the bodies of these instances
don't get stuck, given what `te` says: the literals that a guard makes known refute the conditions of the
quantifier, those of `te.alts` for the terms of the instance, and those under which its body may get stuck
(`Inox.Rules.instC`), or those that each of the blockers of the guard makes known do. The instances are at the
arguments of the calls. The calls of `unnamedTrue` are known too. -/
def condVals (r : TermSteps) (te : TagEnv) : List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let As := (queryAlls r te).filter fun a => dataCheck D && a.typed D S Γ
  if As.isEmpty then [] else
  let cs := ratConsts r
  let p := Inox.Rules.pathsI r
  let hs := (As.flatMap fun a => (appTerms (tr D S (a.ps ++ Γ) a.body)).map smtHead).uniqT
  let all := Inox.Rules.clauseCalls r fun _ => true
  -- the calls that aren't known to have values yet
  let C := all.filter fun q => hs.contains (smtHead q.2) &&
    !te.vals.any fun j => decide (j.2 = q.2) && (decide (j.1 = q.1) || (j.1 matches .Boolean true))
  if C.isEmpty then [] else
  let as := all.flatMap fun q => smtArgs q.2
  let ks := (as ++ r.fresh.flatMap fun
    | .define c t => if as.contains (__eo_to_smt c) then smtArgs (__eo_to_smt t) else []
    | _ => []).uniqT
  let I : List QuantInst := As.flatMap fun a =>
    let b := tr D S (a.ps ++ Γ) a.body
    let G := a.guards D S Γ
    let ts := appTerms b
    (instTuples ks (instConsts r) D a.ps).flatMap fun us =>
      let w := substSmt (bindParams (ptys D a.ps) us)
      let N := ts.map fun t => (w t, normCall p (w t))
      -- the instances that have one of the calls
      if !C.any fun q => let c := normCall p q.2; N.any fun n => decide (n.2 = c) then [] else
      let V := Inox.Rules.instC D S te.vals te.resp Γ a.ps a.body us
      if (paramsB (ptys D a.ps) us && (a.ps.zip us).all fun q => valueB cs Γ D q.1.2 q.2) = true ∧
          !V.contains (.Boolean true) then
        (altsOf te a.ps us).map fun A => ⟨b, w, N, (V ++ (G ++ A)).filter (!Inox.TypedTerms.refuted ·)⟩
      else []
  if I.isEmpty then [] else
  let U := unnamedTrue r te
  C.filter fun q =>
    let c := normCall p q.2
    let I := I.filter fun i => i.calls.any fun n => decide (n.2 = c)
    !I.isEmpty && (instHit I c (p.under q.1 ++ U) ||
      p.enab.any fun e => decide (e.1 = q.1) && !e.2.isEmpty && e.2.all fun b => instHit I c (p.under b ++ U))

/-- The equations that the clauses `X` give the calls of `unnamedCalls`, where the calls of `J` have values. -/
def unnamedEqs (r : TermSteps) (X : OfCalls SmtTerm) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  if (unnamedCalls r).isEmpty then [] else fixedCalls (callsX r J X)

theorem unnamedEqs_true {r : TermSteps} {X : OfCalls SmtTerm} {J : List (SmtTerm × SmtTerm)} {M : SmtModel}
    (h : ∀ c ∈ callsX r J X, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ unnamedEqs r X J, __smtx_model_eval M c = SmtValue.Boolean true := by
  unfold unnamedEqs
  split
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fixedCalls_true h

/-- `callVals`, with the calls of the instances of quantifiers that don't get stuck given these (`condVals`)
and the clauses `X`. -/
def quantVals (R : InputRead) (r : TermSteps) (L : Link) (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm))
    (qs : List Inox.Rules.LamCode) : List (SmtTerm × SmtTerm) :=
  let J := callVals r V qs
  let B := condVals r (queryTe R r L J (unnamedEqs r X J))
  if B.isEmpty then J else closeVals r qs (J ++ (B ++ V (J ++ B)))

/-- Whether the steps of `r` are those of the certificate (`closedCheck`), about symbols that the
query doesn't have (`apart`), the intended model of these steps exists, its counterexamples are ones
(`cxAllsCheck`, `cxVacCheck`), no typing symbols guard its quantifiers, and each fact is covered in that model
(`coveredITX`, or `coveredITExt`, which takes longer) or follows from the facts before it (`coverAll`), where the symbols that the query
doesn't constrain are false (`silentX`), and the clauses `X` and those of the predicates that `tot` marks
(`predX`) hold, and the codes of the lambdas `T` have
their meaning. -/
def queryRulesCheck [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (X : OfCalls SmtTerm)
    (V : OfCalls (SmtTerm × SmtTerm)) (T : Inox.Rules.LamTab) (tot : Id → Bool := fun _ => false) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheckAny r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    (cxAllsCheck r || Inox.Justified.cxVacCheck r) && r.guards.isEmpty &&
    (coverAll r true (callsX r (quantVals R r L X V T.run) X ++ (silentX r ++ predX r tot))
      (Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty (callsX r (quantVals R r L X V T.run) X)) ||
    coverAll r true (callsX r (quantVals R r L X V T.run) X ++ (silentX r ++ predX r tot)) fun t =>
      coveredITExt r (L.refinements R) L.fnT.isEmpty (callsX r (quantVals R r L X V T.run) X) T t
        (queryTe R r L (quantVals R r L X V T.run) (fixedCalls (callsX r (quantVals R r L X V T.run) X))))

/-- `coveredITExtWith`, in the order that the check asks its parts. -/
theorem coveredITExtFirst_or_rest [ByResults] (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (ids : List Id)
    (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term) (te : TagEnv) :
    (c.coversFirst r t || ((c.coversQuick r t ||
        coveredITExtRest k (Inox.Rules.stepTab k.B k.F) ids r Rf typed T Jl t te (tagCache r te)) ||
        coveredITExtLast c k (Inox.Rules.stepTab k.B k.F) r t)) =
      coveredITExtWith c k ids r Rf typed T Jl t te := by
  rw [← coveredITExtFirst_or, ← coversFirst_or_rest, ← coveredITExtLast_quick]
  ac_rfl

/-- `queryRulesCheck`, reading the certificate once rather than once for each fact, and asking what
follows with congruence last (`coverAllLast`). The facts that `coveredITX` covers are among those that
`coveredITExt` does, so that one pass over the facts is enough. -/
def queryRulesCheckOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (X : OfCalls SmtTerm)
    (V : OfCalls (SmtTerm × SmtTerm)) (T : Inox.Rules.LamTab) (tot : Id → Bool := fun _ => false) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheckAny r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    (cxAllsCheck r || Inox.Justified.cxVacCheck r) && r.guards.isEmpty &&
    let Rf := L.refinements R
    let typed := L.fnT.isEmpty
    let J := quantVals R r L X V T.run
    let X := callsX r J X
    let c := Inox.Rules.coverITX r Rf typed X
    let rc := Inox.Rules.ruleCtx r X
    let Ts := Inox.Rules.stepTab rc.B rc.F
    let ids := eqIdsOf r
    let te := queryTe R r L J (fixedCalls X)
    let tc := tagCache r te
    let Jl := Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run te.vals
    coverAllLast r true (X ++ (silentX r ++ predX r tot)) (c.coversFirst r)
      (fun t => c.coversQuick r t || coveredITExtRest rc Ts ids r Rf typed T Jl t te tc)
      (coveredITExtLast c rc Ts r)

@[csimp] theorem queryRulesCheck_eq_once : @queryRulesCheck = @queryRulesCheckOnce := by
  funext _ R r L X V T tot
  simp only [queryRulesCheck, queryRulesCheckOnce, coverAllLast_eq, coveredITExtFirst_or_rest,
    coveredITExtWith_eq]
  rw [coverAll_or fun t h => ?_]
  simp only [coveredITExt, h, Bool.true_or]

/-- The calls of `callsIter` have values where their guards hold, where those of `J` do. -/
theorem inv_callsIter {G : Graph} [G.Reads] {O : Oracle} {P : Program} {r : TermSteps}
    [Inox.Bridge.FunTyping] (hO : O.Sound) (hty : LogosTyping)
    (hF : FoData (dataOf r)) (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M)
    (hV : ∀ J, Inv G O P (dataOf r) (sigsR r) M J →
      Inox.TypedTerms.ValsOk (dataOf r) M (typedVals r J).vals)
    {Rs : List Id} (hR : Inox.Rules.RespOk G O P (dataOf r) (sigsR r) Rs) (C : List SmtTerm) :
    ∀ (n : Nat) {J : List (SmtTerm × SmtTerm)}, Inv G O P (dataOf r) (sigsR r) M J →
      Inv G O P (dataOf r) (sigsR r) M (callsIter r Rs C n J)
  | 0, _, h => h
  | n + 1, J, h => by
    simp only [callsIter]
    split
    · exact h
    · exact inv_callsIter hO hty hF hS hP hE hw hC hV hR C n (inv_append h fun q hq =>
        inv_defCalls hO hty hF hS hP hE hw hC (hV _ h) h hR C q (List.mem_filter.mp hq).1)

theorem inv_atGuards {G : Graph} {O : Oracle} {P : Program} [Inox.Bridge.FunTyping] {D : List Data}
    {S : List Sig} {M : SmtModel} (gs : List SmtTerm) {J : List (SmtTerm × SmtTerm)}
    (h : Inv G O P D S M J) : Inv G O P D S M (atGuards gs J) := by
  intro q hq hg
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  split at hq
  · next hb =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h _ hp hg
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hq
    exact (h p hp (by rw [hb]; simp [__smtx_model_eval]) :)
  · cases List.mem_singleton.mp hq
    exact h _ hp hg

/-- What more clauses, quantifiers and calls reach. -/
theorem reachedBy_mono {eqs : List Equation} {base base' : List Term}
    {alls alls' : List (native_String × SmtType × SmtTerm)} {J J' : List (SmtTerm × SmtTerm)}
    (hb : ∀ t ∈ base, t ∈ base') (ha : ∀ a ∈ alls, a ∈ alls') (hJ : ∀ q ∈ J, q ∈ J')
    {K : List (SmtTerm × Bool)} {c : SmtTerm} (h : reachedBy eqs base alls J K c = true) :
    reachedBy eqs base' alls' J' K c = true := by
  have h0 : ∀ {c}, reachedBy0 eqs base alls J K c = true → reachedBy0 eqs base' alls' J' K c = true := by
    intro c h
    simp only [reachedBy0, Bool.or_eq_true, List.any_eq_true] at h ⊢
    exact h.imp (·.imp (fun ⟨t, ht, h⟩ => ⟨t, hb t ht, h⟩) fun ⟨a, hm, h⟩ => ⟨a, ha a hm, h⟩)
      fun ⟨q, hq, h⟩ => ⟨q, hJ q hq, h⟩
  simp only [reachedBy, Bool.or_eq_true, List.any_eq_true] at h ⊢
  exact h.imp h0 fun ⟨c, hc, h⟩ => ⟨c, hc, h0 h⟩

theorem atGuards_mono {gs : List SmtTerm} {J J' : List (SmtTerm × SmtTerm)} (h : ∀ q ∈ J, q ∈ J') :
    ∀ q ∈ atGuards gs J, q ∈ atGuards gs J' := fun _ hq =>
  let ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  List.mem_flatMap.mpr ⟨p, h p hp, hq⟩

/-- The calls of `stepIter` have values where their guards hold, where those of `J` do. -/
theorem inv_stepIter {G : Graph} [G.Reads] {O : Oracle} {P PW : Program} {r : TermSteps}
    [Inox.Bridge.FunTyping] (hO : O.Sound) (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {Γ : List (Id × Ty)}
    {env : Env} (hEnv : EnvTy (dataOf r) Γ env) {M : SmtModel}
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M) :
    ∀ (n : Nat) (all : Bool) {J N : List (SmtTerm × SmtTerm)}, Inv G O P (dataOf r) (sigsR r) M J →
      (∀ q ∈ N, q ∈ J) → Inv G O P (dataOf r) (sigsR r) M
        (stepIter (Inox.Rules.pathsI r) (Inox.Rules.pathsI r).under (Inox.Rules.clauseCalls r fun _ => true) n all J N)
  | 0, _, _, _, h, _ => h
  | n + 1, all, J, N, h, hN => by
    simp only [stepIter]
    split
    · exact h
    · refine inv_stepIter hO hTW hty hS hP hEnv hC n false (inv_append h fun q hq => ?_)
        fun _ hq => List.mem_append_right _ hq
      obtain ⟨hq, hb⟩ := List.mem_filter.mp hq
      replace hb := (Bool.and_eq_true_iff.mp hb).2
      generalize (List.eraseDups (α := SmtTerm) _) = gs at hb
      have hJ' := inv_atGuards gs h
      have hNJ := atGuards_mono (gs := gs) hN
      generalize atGuards gs J = J' at hb hJ' hNJ
      have hmono : ∀ {K c}, reachedBy (Inox.Rules.pathsI r).eqs (bif all then (Inox.Rules.pathsI r).base else [])
          (bif all then (Inox.Rules.pathsI r).alls else []) (atGuards gs N) K c = true →
          reachedBy (Inox.Rules.pathsI r).eqs (Inox.Rules.pathsI r).base (Inox.Rules.pathsI r).alls J' K c =
            true := fun h => reachedBy_mono (by cases all <;> simp) (by cases all <;> simp) hNJ h
      by_cases hm : q ∈ J'
      · exact hJ' q hm
      · refine Inox.Rules.inv_stepCalls hO hTW hty hS hP hEnv hC hJ' (fun _ => true) q
          (List.mem_append_right _ (List.mem_filter.mpr ⟨hq, ?_⟩))
        rw [Bool.and_eq_true]
        refine ⟨by simpa using hm, ?_⟩
        simp only [Paths.guards, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hb ⊢
        refine hb.imp (fun ⟨e, he, hd, hb⟩ => ⟨e, he, ⟨hd, ?_⟩, ?_⟩) hmono
        · split at hb <;> simp_all
        · split at hb
          · cases hb
          · next h => simp only [h, List.all_cons, List.all_nil, Bool.and_true]; exact hmono hb
          · exact hb

/-- The calls of `typCalls` have values, where the typing functions of the link have values at the values
that the program of the query types. -/
theorem inv_typCalls {G : Graph} [G.Reads] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    [Inox.Bridge.FunTyping] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {M : SmtModel} (hw : model_wf M)
    (hTF : ∀ T g s', (T, g, s') ∈ L.typFns → ∀ v,
      O.has_type (linkProgram R r L) (Env.Env [] []) v (.ADTType s' []) = true →
        ∃ n b, fcall G O (linkProgram R r L) n g [] [] [v] = .Ok b) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (typCalls R r L) := by
  have hF := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hD := dataOk_of_check hsrc'.1.1.1.1
  rintro ⟨g, c⟩ hq -
  unfold typCalls at hq
  split at hq
  swap
  · cases hq
  next hns =>
  simp only [Bool.and_eq_true] at hns
  replace hns := hns.2
  obtain ⟨c', hc', he⟩ := List.mem_map.mp hq
  cases he
  have hk := (List.mem_filter.mp hc').2
  unfold typCall at hk
  dsimp only at hk
  split at hk
  swap
  · cases hk
  next z hz =>
  obtain ⟨s, hs, hk⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
  obtain ⟨⟨hpr, hsp⟩, hk⟩ := hk
  split at hk
  swap
  · cases hk
  next x T hps =>
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨m, hm, hmn, hmT⟩, hkd⟩, hft⟩, hR⟩, htz⟩ := hk
  have hFT := fragTy_of_kind hF hkd
  obtain ⟨h1, h2⟩ := Inox.TypedTerms.canonical_of_typeof hty hw htz (trT_ne hD hFT)
  obtain ⟨u, hu, huT, hun⟩ := value_of_sort_k hD hns _ _ T (Nat.lt_succ_self _) hft hFT hR h1 h2
  have hut := Inox.TypedTerms.typed_plainOn hO hTW hD hns hP.data Inox.TypedTerms.plainOn_programWithR _ u T
    (Env.Env [] []) (Nat.lt_succ_self _) hft hFT huT hun
  rw [tyBeq_eq _ _ hmT] at hut
  obtain ⟨n, b, hb⟩ := hTF m.1 m.2.1 m.2.2 hm u hut
  refine ⟨s, hs, [z], [u], hsp, by simp [hu], by rw [hps]; exact .cons huT .nil, n, b, .inl ⟨hpr, ?_⟩⟩
  rw [← beq_iff_eq.mp hmn]
  exact hb

/-- The checks that `queryTe` reads off the bodies of the functions without equations hold, where the graph
answers no function that neither the link nor its quotients answer. -/
theorem checksOk_queryTe [ByResults] {G : Graph} {R : InputRead} {r : TermSteps} {L : Link} (hsrc : sourceCheck r = true)
    (hAns : ∀ g, L.answers g = false → L.quotAnswers g = false → G g = none) (J : List (SmtTerm × SmtTerm)) (E : List SmtTerm := []) :
    Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r) (queryTe R r L J E).frees := by
  intro s ws h
  obtain ⟨h, hq⟩ := List.mem_filter.mp h
  exact checksOk_freeChecks_at hsrc h fun ha => hAns _ ha (by simpa using hq)

/-- What `queryTe` says holds, where its calls have values and its equations hold. -/
theorem queryTe_holds {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    [Inox.Bridge.FunTyping] (hO : O.Sound) (hTW : O.Answered)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {M : SmtModel} {J : List (SmtTerm × SmtTerm)} {E : List SmtTerm}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ typCalls R r L))
    (hR : Inox.Rules.RespOk G O (linkProgram R r L) (dataOf r) (sigsR r) (queryResp r))
    (hE : ∀ c ∈ defClauses r (J ++ typCalls R r L) ++ E, __smtx_model_eval M c = SmtValue.Boolean true)
    (hTS : ∀ g ∈ Inox.Joined.typingSyms r L, ∀ v m, 1 ≤ m →
      fcall G O (linkProgram R r L) m g [] [] [v] = .Ok (.BoolV true)) :
    (queryTe R r L J E).Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  refine ⟨fun _ _ h => (by cases h), fun T z w hFT hwT hwn _ A hA => ?_, hJ, hR, hE, fun _ _ h => (by cases h), hTS⟩
  dsimp only [queryTe] at hA
  split at hA
  · next hf =>
    simp only [Bool.and_eq_true] at hf
    exact .inr ⟨w, rfl, hwT, fun env' => Inox.TypedTerms.typed_plainOn hO hTW
      (dataOk_of_check hsrc'.1.1.1.1) hf.1 hP.data Inox.TypedTerms.plainOn_programWithR _ _ _ env'
      (Nat.lt_succ_self _) hf.2 hFT hwT hwn⟩
  · cases hA

/-- **The calls of `condVals` have values** where their guards hold, in the models where the query does and what
`te` says holds. -/
theorem inv_condVals [ByResults] [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
    (hTQ : O.TypingWF (linkProgram R r L)) (hS_sig : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs))
    (halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    {te : TagEnv} {M : SmtModel}
    (hC : Ctx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
      (Inox.Rules.pathsI r) M)
    (hrc : ∀ c ∈ ratConsts r, Inox.Rules.RatV (__smtx_model_eval M c))
    (hvo : ValsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) M)
    (hte : te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (condVals r te) := by
  intro q hq hd
  unfold condVals at hq
  dsimp only at hq
  split at hq
  · cases hq
  split at hq
  · cases hq
  split at hq
  · cases hq
  have hq := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hq).2).2
  -- the literals that hold, those of the guard or of a blocker of it
  obtain ⟨d, hd, hq⟩ : ∃ d, __smtx_model_eval M d = SmtValue.Boolean true ∧
      instHit _ _ ((Inox.Rules.pathsI r).under d ++ unnamedTrue r te) = true := by
    rcases Bool.or_eq_true_iff.mp hq with hq | hq
    · exact ⟨q.1, hd, hq⟩
    · obtain ⟨e, he, hq⟩ := List.any_eq_true.mp hq
      obtain ⟨hq, hall⟩ := (Bool.and_eq_true _ _).mp hq
      obtain ⟨heq, hne⟩ := (Bool.and_eq_true _ _).mp hq
      obtain ⟨b, hb, hbt⟩ := hC.enab e he (by intro h0; simp [h0] at hne)
        (by rw [of_decide_eq_true heq]; exact hd)
      exact ⟨b, hbt, List.all_eq_true.mp hall b hb⟩
  obtain ⟨⟨b, w, N, C⟩, hI, hq⟩ := List.any_eq_true.mp hq
  replace hI := (List.mem_filter.mp hI).1
  obtain ⟨m, hN, hq⟩ := List.any_eq_true.mp hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq
  obtain ⟨hmc, hG, hr⟩ := hq
  obtain ⟨a, ha, hI⟩ := List.mem_flatMap.mp hI
  obtain ⟨ha, ht⟩ := List.mem_filter.mp ha
  obtain ⟨hB, hn, hb⟩ := CondAll.typed_of_check hS_sig.data ht
  have hg := (queryAlls_ok hO hqs hte.syms a ha).guards hO hty hS_sig hP.data
    (call_ty' hO hty hS_sig hP) hEnv hC.wf hC.calls hC.vars
  obtain ⟨us, -, hI⟩ := List.mem_flatMap.mp hI
  split at hI
  · cases hI
  split at hI
  swap
  · cases hI
  rename_i hp
  obtain ⟨hp, hRT⟩ := (Bool.and_eq_true _ _).mp hp.1
  obtain ⟨A, hA, hI⟩ := List.mem_map.mp hI
  cases hI
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hN
  have hK := kSound_append (kSound_under hty hC.wf
    (kSound_append (kSound_closeK hC.close
      ((Inox.Rules.pathsI r).defs.length + (Inox.Rules.pathsI r).ones.length) (lits_sound d true hd)) hC.known))
    (kSound_unnamedTrue (r := r) hty hC.wf hte.eqs)
  -- none of the conditions holds
  have hno : ∀ g ∈ Inox.Rules.instC (dataOf r) (sigsR r) te.vals te.resp
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) a.ps a.body us ++
        (a.guards (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ++ A),
      __smtx_model_eval M g ≠ SmtValue.Boolean true := by
    intro g hg hgt
    have hf : __smtx_model_eval M g = SmtValue.Boolean false := by
      by_cases hrf : Inox.TypedTerms.refuted g = true
      · exact Inox.TypedTerms.refuted_eval hrf
      · have h := hG g (List.mem_filter.mpr ⟨hg, by simpa using hrf⟩)
        rw [← eval_red hty hC.wf hK g]
        erw [h]
        simp [__smtx_model_eval]
    rw [hf] at hgt
    cases hgt
  have hasm := hg.resolve_left fun ⟨g, hg, hgt⟩ =>
    hno g (List.mem_append_right _ (List.mem_append_left _ hg)) hgt
  obtain ⟨vs, hvs, hv⟩ := (altsOf_hold hO hS_sig.data hP.data hte hrc hvo hB (List.all_eq_true.mp hRT)
    (params_of_paramsB hty hC.wf hp).2 A hA).resolve_left fun ⟨g, hg, hgt⟩ =>
      hno g (List.mem_append_right _ (List.mem_append_right _ hg)) hgt
  have hcall := (Inox.Rules.called_allsInstC hO hTQ hty hS_sig hP hEnv hC.wf hC.calls hC.vars hB hn hb halls.1
    hte.vals hte.resp hasm hp hvs hv hK hr).resolve_left fun ⟨g, hg, hgt⟩ =>
      hno g (List.mem_append_left _ hg) hgt
  have hev := eval_normSel hC hty
  refine (Inox.Rules.called_map hev).mp ?_
  change Called G O _ _ _ M (normCall _ q.2)
  rw [← hmc]
  exact (Inox.Rules.called_map hev).mpr hcall

/-- The query of `r` has no solution under a graph that answers the calls of a function of its
equations only where the equation is marked `answered`, with values of its type that its body has
(`AnswerOk`), where the values are typed in its program, `queryRulesCheck` accepts its steps, and the
clauses `X` that it reads hold in the intended models. The rules that go from a body that has a
value to the call of its function leave the functions of these equations out. -/
theorem no_solutionQ_rules [ByResults] {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : predsCheck (linkQuants R r L) r = true) {X0 : OfCalls SmtTerm}
    {V : OfCalls (SmtTerm × SmtTerm)}
    {T : Inox.Rules.LamTab} {tot : Id → Bool} (hrules : queryRulesCheck R r L X0 V T tot = true)
    [Inox.Bridge.FunTyping] (hTQ : O.TypingWF (linkProgram R r L)) {G : Graph} [G.Reads] {vs' : List Value}
    (hG : ∀ e ∈ r.equations, AnswerOk G O (linkProgram R r L) (dataOf r) e)
    (hU : FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r))
    (hT : List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hX : ∀ {bs : List Binding}, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r)
        r.query).map Prod.fst) vs' = .Ok bs →
      SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        Satisfies M (extend r.base r.fresh) →
        Ctx G O (linkProgram R r L) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
          (Inox.Rules.pathsI r) M →
        Inox.Rules.RespOk G O (linkProgram R r L) (dataOf r) (sigsR r) (queryResp r) →
        ∀ J, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
          (∀ c ∈ X0 J, __smtx_model_eval M c = SmtValue.Boolean true) ∧
            Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (V J))
    (hLams : ∀ {bs : List Binding}, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r)
        r.query).map Prod.fst) vs' = .Ok bs →
      SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) →
      ∀ M, model_wf M → Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
        T.Means G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    (htotP : Inox.Rules.PredTotal G O (linkProgram R r L) (dataOf r) (sigsR r) tot)
    (hTF : ∀ T g s', (T, g, s') ∈ L.typFns → ∀ v,
      O.has_type (linkProgram R r L) (Env.Env [] []) v (.ADTType s' []) = true →
        ∃ n b, fcall G O (linkProgram R r L) n g [] [] [v] = .Ok b)
    (hTS : ∀ g ∈ Inox.Joined.typingSyms r L, ∀ v m, 1 ≤ m →
      fcall G O (linkProgram R r L) m g [] [] [v] = .Ok (.BoolV true))
    (hAns : ∀ g, L.answers g = false → L.quotAnswers g = false → G g = none) :
    ¬ SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) vs' := by
  intro hS
  simp only [queryRulesCheck, Bool.and_eq_true, List.isEmpty_iff] at hrules
  obtain ⟨⟨⟨⟨⟨hcheck, hin⟩, hapart⟩, hcxA⟩, hgs⟩, hall⟩ := hrules
  replace hin := Inox.Rules.intendedCheckExt_of_any hin
  have hnd : (Inox.Rules.targetsOf r.fresh).Nodup := by
    have h := hin
    simp only [Inox.Rules.intendedCheckExt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  refine with_solutionQ_model hO hty hsrc L hplain (fun hS => quantsAgree_link hO hTQ hS) hG hU
    (fun env s _ h => by simp [hgs] at h) hS
    fun {bs} hbs hS_sig hP hEnv hbase hE hEB halls hqs hPE M hA hsat => ?_
  have htot := fun x A hx => Inox.Bridge.bind_lookup_val _ _ _ hbs x A hx
  have hAdt : Inox.AdtTypings.AdtOk O (linkProgram R r L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) :=
    Inox.AdtTypings.adtOk_of_forall₂
      (hT.imp fun _ _ h => hTQ.true_detC _ (by simp [Question.IsExt]) h) hbs
  have hcx : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Inox.Justified.CxOk r M := by
    rcases (Bool.or_eq_true _ _).mp hcxA with h | h
    · exact cxOk_of_alls hO hty hTQ hS_sig hP hEnv halls h
    · exact fun M _ hw hB => Inox.Justified.cxOk_of_vac hty hw h hB
  have hC : Inox.Rules.RulesCtx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r
      (L.refinements R) :=
    { sound, hO, hTW := hTQ.toAnswered, hty, hS := hS_sig, hP, hEnv
      hAccept := ⟨certificate, checked, hAccept, hassums⟩
      hcheck, htrust, hapart, hin, hDr := rfl, hSr := rfl, hbase, hE, hEB, halls, hcx, hΓr := rfl
      hpw := ⟨_, _, _, rfl⟩, hqs }
  have hRs : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      Inox.Rules.RespOk G O (linkProgram R r L) (dataOf r) (sigsR r) (queryResp r) :=
    fun _ hM hsat => Inox.Rules.respFns_ok hO hty (foData_of_source hsrc) hS_sig hP hsat.1 hM.1.1
      Inox.Rules.respOk_nil fun e he => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Inox.Rules.defOk_eqDef (hEB e' he')
  have hclosed : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) → ∀ {J}, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (closeVals r T.run J) := by
    intro M hM hsat J hJ
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    have hclose : ∀ {J : List (SmtTerm × SmtTerm)}, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M
          (leastGuards (closeGuards (Inox.Rules.pathsI r).norm J)) := fun h q hq =>
      inv_closeGuards hty hsat.1 (Inox.Rules.eval_norm hctx hty) h q (List.mem_of_mem_filter hq)
    refine hclose (inv_callsIter hO hty (foData_of_source hsrc) hS_sig hP hEB hsat.1 hM.1.1
      (fun J hJ => Inox.TypedTerms.queryVals_ok hO hty hS_sig (foData_of_source hsrc) hP hsat.1 hM.1.1
        hEnv hM.1.2.1 (fun x T h => (htot x T h)) hJ fun _ _ _ h => by cases h) (hRs M hM hsat) _ _
      (hclose fun q h => ?_))
    have hstep : ∀ {J : List (SmtTerm × SmtTerm)}, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (stepIter (Inox.Rules.pathsI r)
          (Inox.Rules.pathsI r).under (Inox.Rules.clauseCalls r fun _ => true) 8 true J J) := fun h =>
      inv_stepIter hO hTQ hty hS_sig hP hEnv hctx _ _ h fun _ h => h
    have h0 := hstep hJ
    rw [underIn_eq] at h
    unfold withLams at h
    split at h
    · exact h0 q h
    · exact hstep (Inox.Rules.inv_lamCalls hC hctx h0
        (hLams hbs hS_sig hP hEnv M hsat.1 hM.1).runs) q h
  have hJ0 : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (callVals r V T.run) := by
    intro M hM hsat
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    have hq := Inox.Rules.inv_stepCalls hO hTQ hty hS_sig hP hEnv hctx
      (Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hctx) fun _ => true
    exact hclosed M hM hsat (inv_append hq (inv_append (inv_allVals hO hTQ hty hS_sig hP hEnv hctx)
      (hX hbs hS_sig hP M hM hsat hctx (hRs M hM hsat) _ hq).2))
  have hTe : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ {J E}, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
      (∀ c ∈ E, __smtx_model_eval M c = SmtValue.Boolean true) →
      (queryTe R r L J E).Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M := by
    intro M hM hsat J E hJ hE0
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    have hJ' := inv_append hJ (inv_typCalls hO hTQ.toAnswered hty hsrc hP hsat.1 hTF)
    exact queryTe_holds hO hTQ.toAnswered hsrc hP hJ' (hRs M hM hsat)
      (fun c hc => (List.mem_append.mp hc).elim (defClauses_hold hO hty hS_sig hP hctx hJ' c) (hE0 c)) hTS
  have hCX : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ {J}, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
      ∀ c ∈ callsX r J X0, __smtx_model_eval M c = SmtValue.Boolean true := by
    intro M hM hsat J hJ c hc
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    have hY0 : ∀ c ∈ X0 J ++ defClauses r J,
        __smtx_model_eval M c = SmtValue.Boolean true := fun c hc =>
      (List.mem_append.mp hc).elim ((hX hbs hS_sig hP M hM hsat hctx (hRs M hM hsat) _ hJ).1 c)
        (defClauses_hold hO hty hS_sig hP hctx hJ c)
    have hY := foldedClauses_true hty hsat.1 hY0
    exact (List.mem_append.mp hc).elim (hY c) fun hc => (List.mem_append.mp hc).elim
      (joinUnits_true (unitsOf_true hY 4) c) fun hc => (List.mem_append.mp hc).elim
        (eqClauses_true hty hsat.1 (unitsOf_true hY 4) hY c)
        fun hc => (List.mem_append.mp hc).elim
          (caseClauses_true hty hsat.1 (eval_normSel hctx hty) (unitsOf_true hY 4) hY
            (fun u hu => hY0 u (List.mem_append_right _ hu)) c)
          (testedCases_true hty hsat.1 (eval_normSel hctx hty) (unitsOf_true hY 4) hY
            (fun u hu => hY0 u (List.mem_append_right _ hu)) c)
  have hJ : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (quantVals R r L X0 V T.run) := by
    intro M hM hsat
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    have h0 := hJ0 M hM hsat
    unfold quantVals
    dsimp only
    split
    · exact h0
    have hB := inv_condVals hO hty hTQ hS_sig hP hEnv halls hqs hctx (ratConsts_ok hty hEnv htot hM hctx)
      (valsOk_of hEnv htot hctx.vars) (hTe M hM hsat h0 (unnamedEqs_true (hCX M hM hsat h0)))
    have hVB := (hX hbs hS_sig hP M hM hsat hctx (hRs M hM hsat) _ (inv_append h0 hB)).2
    exact hclosed M hM hsat (inv_append h0 (inv_append hB hVB))
  have hX := fun M hM hsat => hCX M hM hsat (hJ M hM hsat)
  have hBt : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      (queryTe R r L (quantVals R r L X0 V T.run) (fixedCalls (callsX r (quantVals R r L X0 V T.run) X0))).Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M :=
    fun M hM hsat => hTe M hM hsat (hJ M hM hsat) (fixedCalls_true (hX M hM hsat))
  let K : SmtModel → Prop := Inox.Rules.Silent (Inox.Rules.silents (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r)
  have hfacts : FactsHoldExcept (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧
        K M)
      (Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty (callsX r (quantVals R r L X0 V T.run) X0))
      (extend r.base r.fresh) r.facts := by
    have hcov := fun cov => coverAll_sound (cx := true) (cov := cov) hty
      (X := callsX r (quantVals R r L X0 V T.run) X0 ++ (silentX r ++ predX r tot))
      (Good := fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
      (fun _ M hM hsat => hcx M hM.1 hsat.1 fun a ha => hsat.2 a (base_subset_extend _ _ ha))
      (fun M hM hsat c hc => (List.mem_append.mp hc).elim (hX M hM.1 hsat c)
        fun hc => (List.mem_append.mp hc).elim (Inox.Rules.silentClauses_hold hty hsat.1 hM.2 c)
          (predX_hold hty hS_sig.data (foData_of_source hsrc) hPE htotP hsat.1 hM.1.1 hEnv htot hsat.2 c))
    rcases Bool.or_eq_true_iff.mp hall with hall | hall
    · exact hcov _ hall
    have hfacts' := hcov _ hall
    have := Inox.Justified.factsHoldExcept_weaken
      (cov1 := Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty (callsX r (quantVals R r L X0 V T.run) X0))
      (cov2 := fun t => coveredITExt r (L.refinements R) L.fnT.isEmpty (callsX r (quantVals R r L X0 V T.run) X0)
        T t (queryTe R r L (quantVals R r L X0 V T.run) (fixedCalls (callsX r (quantVals R r L X0 V T.run) X0))))
      (base := extend r.base r.fresh) (L := r.facts)
      (Good := fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
      (fun t ht => by
        rcases holds_coveredITExt hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls
          (fun _ x A _ hx => htot x A hx) (fun _ => hAdt) hqs htot hin hC
          (T := T) (K := K) (fun st hst s T hc M v h => Inox.Rules.silent_keeps st hst s T hc M v h)
          (fun M hM _ hw => hLams hbs hS_sig hP hEnv M hw hM.1) (fun M hM _ => hX M hM) (te := queryTe R r L (quantVals R r L X0 V T.run) (fixedCalls (callsX r (quantVals R r L X0 V T.run) X0))) (fun h => h)
          (checksOk_queryTe hsrc hAns _ _) (Inox.Rules.failCall_spec hC)
          (fun M hM _ => hBt M hM) ht with hcov | hhold
        · exact .inl hcov
        · exact .inr fun assums hsub M hM hsat => hhold assums hsub M hM hsat)
      [] r.facts rfl (by rw [List.append_nil]; exact hfacts')
    simpa using this
  obtain ⟨M', hA', hsat', hQ, -⟩ :=
    Inox.Rules.exists_silent hty hA hsat (Kp := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial
      Inox.Rules.silents_ok
  exact Inox.Rules.no_agreeing_model_of_rulesITK_nf sound hO hTQ hty hS_sig hP hEnv
    hAccept hassums hcheck htrust hapart hin rfl rfl hbase hE hEB halls hcx rfl rfl hqs
    (fun _ => rfl) (fun _ x A _ hx => htot x A hx)
    (fun _ => Inox.AdtTypings.adtOkNF_of_adtOk hAdt) (K := K)
    (fun st hst s T hc M v h => Inox.Rules.silent_keeps st hst s T hc M v h)
    (fun M hM _ => hX M hM) hfacts M' hA' hQ hsat'

end Inox.Certify
