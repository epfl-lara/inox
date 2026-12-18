/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.LamExtract
import Inox.Rules.EqualityCheck
import Inox.Rules.CycleBlock
import Inox.Reached.BodyInstN

/-!
# The rule recognizers of the rulesIT check, reading the certificate once

`extraRulesB`, `equalityI`, `enablesEqB` and `bodyInstNI` read the paths of the intended model
(`pathsI r`), its calls (`callsI r`), the clauses of the witnesses (`witClausesV`) and the
substituted clauses of the instances (`substituted r`) of the certificate, and the check of the
facts asks them of each fact, so that it reads these again for each fact. The functions here take
them as arguments (`RuleCtx`), and the check reads them once (`ruleCtx`); each is the function it
replaces at `ruleCtx r` (`extraRulesB_eq_P`, `equalityI_eq_P`, `enablesEqB_eq_P`,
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
  /-- `witClausesV r D S Γ true` -/
  W : List SmtTerm
  /-- `startCands r` and `allTargets r` -/
  cands : List (SmtTerm × SmtTerm)
  cyc : List SmtTerm
  /-- `substituted r` -/
  sub : List (Term × SmtTerm)

/-- What the rule recognizers read of `r`. -/
def ruleCtx (r : TermSteps) : RuleCtx :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  { p := pathsI r, J := callsI r, D, S, Γ, W := witClausesV r D S Γ true
    cands := startCands r, cyc := allTargets r, sub := substituted r }

/-- `dispatchedB`, from the paths `p`. -/
def dispatchedBP (p : Paths) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asNot prem, asNot conc with
    | some rest, some b =>
      let K := p.under prem
      let fuel := r.fresh.length + 4
      dispatchedTrueIn r K prem fuel rest ||
      dispatchedFalseIn r K prem fuel b ||
      contraIn r K prem fuel
    | _, _ => false
  | none => false

/-- `sameLambdaB`, from the paths `p`. -/
def sameLambdaBP (p : Paths) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) =>
      let K := p.under prem
      let fuel := r.fresh.length + 4
      contraIn r K prem fuel || sameTermIn r K prem fuel lhs rhs
    | none => false
  | none =>
    match asEq φ with
    | some (lhs, rhs) =>
      let prem := SmtTerm.Boolean true
      let K := p.under prem
      let fuel := r.fresh.length + 4
      contraIn r K prem fuel || sameTermIn r K prem fuel lhs rhs
    | none => false

/-- `witnessB`, from the paths `p` and the clauses `W` of the witnesses. -/
def witnessBP (p : Paths) (W : List SmtTerm) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  let (prem, concl) := match asImp φ with
    | some pc => pc
    | none => (SmtTerm.Boolean true, φ)
  let K := p.under prem
  let fuel := r.fresh.length + 4
  contraIn r K prem fuel ||
  dispatchedTrueIn r K prem fuel concl ||
  W.any fun wc =>
    match asImp wc with
    | some (wcPrem, wcConc) =>
      decide (__smtx_typeof wcPrem = SmtType.Bool) &&
      (conjuncts wcPrem).all (boolFromTermIn r K prem fuel) &&
      witConcEntailsIn r K prem fuel wcConc concl
    | none => witConcEntailsIn r K prem fuel wc concl

/-- `extraRulesB`, from what it reads of the certificate. -/
def extraRulesBP (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  dispatchedBP c.p r t || sameLambdaBP c.p r t || witnessBP c.p c.W r t

theorem extraRulesB_eq_P (r : TermSteps) (t : Term) :
    extraRulesB r t = extraRulesBP (ruleCtx r) r t := rfl

/-- `extraRulesSitesB`, from what it reads of the certificate. -/
def extraRulesSitesBP (c : RuleCtx) (r : TermSteps) (D : List Data) (sites : List LamSite)
    (t : Term) : Bool :=
  dispatchedBP c.p r t || sameLambdaSitesB r D sites t || witnessBP c.p c.W r t

theorem extraRulesSitesB_eq_P (r : TermSteps) (D : List Data) (sites : List LamSite) (t : Term) :
    extraRulesSitesB r D sites t = extraRulesSitesBP (ruleCtx r) r D sites t := rfl

/-- `equalityI`, from what it reads of the certificate. -/
def equalityIP (c : RuleCtx) (eqs : List Id) (t : Term) : Bool :=
  symmetryBP c.p c.J eqs t || transitivityBP c.p c.J eqs t || reflexivityBP c.p c.J eqs t

theorem equalityI_eq_P (r : TermSteps) (eqs : List Id) (t : Term) :
    equalityI r eqs t = equalityIP (ruleCtx r) eqs t := rfl

/-- `enablesEqB`, from what it reads of the certificate. -/
def enablesEqBC (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  enablesEqBP r c.p c.J c.cands c.cyc t

theorem enablesEqB_eq_P (r : TermSteps) (t : Term) :
    enablesEqB r t = enablesEqBC (ruleCtx r) r t := rfl

/-- `bodyInstNIRaw`, from what it reads of the certificate. -/
def bodyInstNIRawP (c : RuleCtx) (Rf : List Refinement) (typed : Bool) (φ : SmtTerm) : Bool :=
  if Rf.isEmpty then c.p.bodyInstN c.D c.S c.J φ
  else c.p.bodyInstNR c.D c.S Rf c.Γ typed c.J φ

/-- `bodyInstNI`, from what it reads of the certificate. -/
def bodyInstNIP (c : RuleCtx) (Rf : List Refinement) (typed : Bool) (t : Term) : Bool :=
  bodyInstNIRawP c Rf typed (__eo_to_smt t) ||
    c.sub.any fun q => decide (q.1 = t) && bodyInstNIRawP c Rf typed q.2

theorem bodyInstNI_eq_P (r : TermSteps) (Rf : List Refinement) (typed : Bool) (t : Term) :
    bodyInstNI r Rf typed t = bodyInstNIP (ruleCtx r) Rf typed t := rfl

end Inox.Rules
