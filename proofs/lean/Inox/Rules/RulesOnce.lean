/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.LamExtract
import Inox.Rules.EqualityCheck
import Inox.Rules.CycleBlock
import Inox.Reached.BodyInstN
import Inox.Rules.DispatchedOnce

/-!
# The rule recognizers of the rulesIT check, reading the certificate once

`extraRulesB`, `equalityI`, `enablesEqB` and `bodyInstNI` read the paths of the intended model
(`pathsI r`), its calls (`callsI r`), clauses that hold in its intended models (`X`) and the
substituted clauses of the instances (`substituted r`) of the certificate, and the check of the
facts asks them of each fact, so that it reads these again for each fact. The functions here take
them as arguments (`RuleCtx`), and the check reads them once (`ruleCtx`); each is the function it
replaces at `ruleCtx r X` (`extraRulesB_eq_P`, `equalityI_eq_P`, `enablesEqB_eq_P`,
`bodyInstNI_eq_P`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-- What the rule recognizers read of a certificate. -/
structure RuleCtx where
  /-- `pathsI r` -/
  p : Paths
  /-- `callsI r` -/
  J : List (SmtTerm × SmtTerm)
  /-- `dataOf r`, `sigsR r` and the variables of the query -/
  D : List Data
  S : List Sig
  Γ : List (Id × Ty)
  /-- the clauses that hold in the intended models -/
  X : List SmtTerm
  /-- `startCands r` and `semTargets r` -/
  cands : List (SmtTerm × SmtTerm)
  cyc : List SmtTerm
  /-- `substituted r` -/
  sub : List (Term × SmtTerm)
  /-- the clauses and the steps, as SMT terms (`baseC r`, `freshC r`) -/
  B : List SmtTerm
  F : List CStep

/-- What the rule recognizers read of `r`, and the clauses `X` that hold in its intended models. -/
def ruleCtx (r : TermSteps) (X : List SmtTerm) : RuleCtx :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  { p := pathsI r, J := callsI r, D, S, Γ, X
    cands := startCands r, cyc := semTargets r, sub := substituted r,
    B := baseC r, F := freshC r }

/-- `dispatchedB`, from what it reads of the certificate. -/
def dispatchedBP (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asNot prem, asNot conc with
    | some rest, some b =>
      let K := c.p.under prem
      let fuel := r.fresh.length + 4
      dTrueC c.B c.F K prem fuel rest ||
      dFalseC c.B c.F K prem fuel b ||
      contraC c.B c.F K prem fuel
    | _, _ => false
  | none => false

theorem dispatchedB_eq_P (r : TermSteps) (X : List SmtTerm) (t : Term) :
    dispatchedB r t = dispatchedBP (ruleCtx r X) r t := by
  simp only [dispatchedB, dispatchedBP, ruleCtx, dTrueC_eq, dFalseC_eq, contraC_eq]
  rfl

/-- `sameLambdaB`, from what it reads of the certificate. -/
def sameLambdaBP (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) =>
      let K := c.p.under prem
      let fuel := r.fresh.length + 4
      contraC c.B c.F K prem fuel || sameTermC c.B c.F K prem fuel lhs rhs
    | none => false
  | none =>
    match asEq φ with
    | some (lhs, rhs) =>
      let prem := SmtTerm.Boolean true
      let K := c.p.under prem
      let fuel := r.fresh.length + 4
      contraC c.B c.F K prem fuel || sameTermC c.B c.F K prem fuel lhs rhs
    | none => false

theorem sameLambdaB_eq_P (r : TermSteps) (X : List SmtTerm) (t : Term) :
    sameLambdaB r t = sameLambdaBP (ruleCtx r X) r t := by
  simp only [sameLambdaB, sameLambdaBP, ruleCtx, contraC_eq, sameTermC_eq]
  rfl

/-- `witnessB`, from what it reads of the certificate. -/
def witnessBP (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  let (prem, concl) := match asImp φ with
    | some pc => pc
    | none => (SmtTerm.Boolean true, φ)
  let K := c.p.under prem
  let fuel := r.fresh.length + 4
  contraC c.B c.F K prem fuel ||
  dTrueC c.B c.F K prem fuel concl ||
  c.X.any fun wc =>
    match asImp wc with
    | some (wcPrem, wcConc) =>
      decide (__smtx_typeof wcPrem = SmtType.Bool) &&
      (conjuncts wcPrem).all (boolFromTermC c.B c.F K prem fuel) &&
      witConcC c.B c.F K prem fuel wcConc concl
    | none => witConcC c.B c.F K prem fuel wc concl

theorem witnessB_eq_P (r : TermSteps) (X : List SmtTerm) (t : Term) :
    witnessB r X t = witnessBP (ruleCtx r X) r t := by
  simp only [witnessB, witnessBP, ruleCtx, contraC_eq, dTrueC_eq, boolFromTermC_eq', witConcC_eq]
  rfl

/-- `extraRulesB`, from what it reads of the certificate. -/
def extraRulesBP (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  dispatchedBP c r t || sameLambdaBP c r t || witnessBP c r t

theorem extraRulesB_eq_P (r : TermSteps) (X : List SmtTerm) (t : Term) :
    extraRulesB r X t = extraRulesBP (ruleCtx r X) r t := by
  simp only [extraRulesB, extraRulesBP, dispatchedB_eq_P r X, sameLambdaB_eq_P r X,
    witnessB_eq_P]

/-- `extraRulesSitesB`, from what it reads of the certificate. -/
def extraRulesSitesBP (c : RuleCtx) (r : TermSteps) (D : List Data) (sites : List LamSite)
    (t : Term) : Bool :=
  dispatchedBP c r t || sameLambdaSitesB r D sites t || witnessBP c r t

theorem extraRulesSitesB_eq_P (r : TermSteps) (X : List SmtTerm) (D : List Data)
    (sites : List LamSite) (t : Term) :
    extraRulesSitesB r X D sites t = extraRulesSitesBP (ruleCtx r X) r D sites t := by
  simp only [extraRulesSitesB, extraRulesSitesBP, dispatchedB_eq_P r X, witnessB_eq_P]

/-- `equalityI`, from what it reads of the certificate. -/
def equalityIP (c : RuleCtx) (eqs : List Id) (t : Term) : Bool :=
  symmetryBP c.p c.J eqs t || transitivityBP c.p c.J eqs t || reflexivityBP c.p c.J eqs t

theorem equalityI_eq_P (r : TermSteps) (X : List SmtTerm) (eqs : List Id) (t : Term) :
    equalityI r eqs t = equalityIP (ruleCtx r X) eqs t := rfl

/-- `enablesEqB`, from what it reads of the certificate. -/
def enablesEqBC (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  enablesEqBP r c.p c.J c.cands c.cyc t

theorem enablesEqB_eq_P (r : TermSteps) (X : List SmtTerm) (t : Term) :
    enablesEqB r t = enablesEqBC (ruleCtx r X) r t := rfl

/-- `bodyInstNIRaw`, from what it reads of the certificate. -/
def bodyInstNIRawP (c : RuleCtx) (Rf : List Refinement) (typed : Bool) (φ : SmtTerm) : Bool :=
  if Rf.isEmpty then c.p.bodyInstN c.D c.S c.J φ
  else c.p.bodyInstNR c.D c.S Rf c.Γ typed c.J φ

/-- `bodyInstNI`, from what it reads of the certificate. -/
def bodyInstNIP (c : RuleCtx) (Rf : List Refinement) (typed : Bool) (t : Term) : Bool :=
  bodyInstNIRawP c Rf typed (__eo_to_smt t) ||
    c.sub.any fun q => decide (q.1 = t) && bodyInstNIRawP c Rf typed q.2

theorem bodyInstNI_eq_P (r : TermSteps) (X : List SmtTerm) (Rf : List Refinement) (typed : Bool)
    (t : Term) :
    bodyInstNI r Rf typed t = bodyInstNIP (ruleCtx r X) Rf typed t := rfl

end Inox.Rules
