/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Model
public import Inox.Justified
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
# The rules theorem, once

Every rules theorem of the intended model has the same hypotheses on the certificate, the program
and the query, and differs from the others only in the facts that it covers and in the models it
considers. `RulesCtx` bundles the shared hypotheses, and `FactRule` is what a family of facts
brings: the models it is about (`Good`), that the fresh symbols of the steps keep them (`keeps`),
the facts it covers (`covers`), and that these hold in the intended models (`sound`).

`no_agreeing_model_of_rules` is then the one rules theorem: where the certificate is accepted, no
model where the calls and the variables agree with a solution, and that the rule selects,
satisfies the query, given that the facts that the rule doesn't cover hold. Rules combine with
`FactRule.or` (and `FactRule.any` for a list), so that a family of facts is added by writing one
`FactRule`, not one more theorem.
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

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

section Ctx
variable [FunTyping] [FunCodes]

/-- The hypotheses that the rules theorems share: Logos is sound and preserves types, the oracle is
sound, the program and the environment are typed, the certificate is accepted and its steps check,
the intended model of its steps exists (`intendedCheck`), and the base clauses, the equations, the
paths and the query are translations of the program and of the query. `Rf` are the refinements of
the program, which the lemmas of the paths read. -/
structure RulesCtx (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) (Rf : List Refinement) : Prop where
  sound : LogosSound
  hO : O.Sound
  hTW : O.Answered
  hty : LogosTyping
  hS : SigOk D S
  hP : ProgTy G O D S P
  hEnv : EnvTy D Γ env
  hAccept : ∃ (certificate : Logos.Sexp) (checked : Checked), accept certificate = .ok checked ∧
    ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds)
  hcheck : closedCheck r = true
  htrust : r.TrustedHold
  hapart : apart D S Γ r = true
  hin : intendedCheckExt r = true
  hDr : D = dataOf r
  hSr : S = sigsR r
  hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
    ∃ n v, feval G O P n env q = .Ok v
  hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e
  hEB : ∀ e ∈ funEqs r, EqBody G O P D S e
  halls : AllsOk G O P D S Γ env (pathsOf r).alls
  hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Justified.CxOk r M
  hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  hpw : ∃ (eqs : List Equation) (extra : List FunDef) (fe : FunctionEquality),
    P = programWithR D Rf eqs extra fe
  hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v

/-- The targets of the steps are distinct, as `intendedCheck` checks. -/
theorem RulesCtx.nodup {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}
    (C : RulesCtx G O P D S Γ env r Rf) : (targetsOf r.fresh).Nodup := by
  have hin := C.hin
  simp only [intendedCheckExt, Bool.and_eq_true, decide_eq_true_eq] at hin
  exact hin.1

/-- A family of facts: the models it is about (`Good`), which the fresh symbols of the steps keep,
the facts it covers, and that these hold in the intended models that it is about, given the
hypotheses of the rules theorems, the clauses of the steps and the facts before them. -/
structure FactRule (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) (Rf : List Refinement) where
  Good : SmtModel → Prop
  keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const
  covers : Term → Bool
  sound : RulesCtx G O P D S Γ env r Rf → ∀ t, covers t = true → ∀ assums,
    (∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)), a ∈ assums) →
    Holds (fun M => Intended G O P D S Γ env r M ∧ Good M) assums t

namespace FactRule

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

/-- The rule that covers no fact, about every model. -/
def none : FactRule G O P D S Γ env r Rf where
  Good := fun _ => True
  keeps := fun _ _ _ _ _ _ _ _ => trivial
  covers := fun _ => false
  sound := fun _ _ h => by cases h

/-- A rule about every model, whose facts hold in every intended model. -/
def ofHolds (covers : Term → Bool)
    (sound : RulesCtx G O P D S Γ env r Rf → ∀ t, covers t = true → ∀ assums,
      extend r.base r.fresh ⊆ assums → Holds (Intended G O P D S Γ env r) assums t) :
    FactRule G O P D S Γ env r Rf where
  Good := fun _ => True
  keeps := fun _ _ _ _ _ _ _ _ => trivial
  covers := covers
  sound := fun C t ht assums hsub M hM hsat =>
    sound C t ht assums (fun a ha => hsub a (List.mem_append_left _ ha)) M hM.1 hsat

/-- Two rules together: the facts that either covers, in the models that both are about. -/
def or (R₁ R₂ : FactRule G O P D S Γ env r Rf) : FactRule G O P D S Γ env r Rf where
  Good := fun M => R₁.Good M ∧ R₂.Good M
  keeps := fun st hst => KeepsConst.and (R₁.keeps st hst) (R₂.keeps st hst)
  covers := fun t => R₁.covers t || R₂.covers t
  sound := fun C t ht assums hsub M hM hsat => by
    rcases Bool.or_eq_true_iff.mp ht with h | h
    · exact R₁.sound C t h assums hsub M ⟨hM.1, hM.2.1⟩ hsat
    · exact R₂.sound C t h assums hsub M ⟨hM.1, hM.2.2⟩ hsat

/-- The rules of a list together. -/
def any : List (FactRule G O P D S Γ env r Rf) → FactRule G O P D S Γ env r Rf
  | [] => none
  | [R] => R
  | R :: Rs => R.or (any Rs)

/-- A rule about fewer models: `R` in the models that `K` also selects. -/
def restrict (R : FactRule G O P D S Γ env r Rf) (K : SmtModel → Prop)
    (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) : FactRule G O P D S Γ env r Rf :=
  R.or { Good := K, keeps := hK, covers := fun _ => false, sound := fun _ _ h => by cases h }

end FactRule

/-- **The rules theorem.** Where the hypotheses of the rules theorems hold, no model where the
calls and the variables agree with a solution, and that the rule `R` is about, satisfies the base
clauses of the certificate, given that the facts that `R` doesn't cover hold in the intended models
that it is about. -/
theorem no_agreeing_model_of_rules {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}
    (C : RulesCtx G O P D S Γ env r Rf) (R : FactRule G O P D S Γ env r Rf)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ R.Good M) R.covers
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → R.Good M → ¬ Satisfies M r.base := by
  obtain ⟨certificate, checked, hAccept, hassums⟩ := C.hAccept
  have := Justified.factsHoldExcept_weaken (cov1 := fun _ => false) (cov2 := R.covers)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := fun M => Intended G O P D S Γ env r M ∧ R.Good M)
    (fun t ht => .inr fun assums hsub => R.sound C t ht assums hsub)
    [] r.facts (by simp) (by simpa using hfacts)
  exact no_agreeing_model_of_intended C.sound C.hO C.hTW C.hty C.hS C.hP C.hEnv hAccept hassums
    C.hcheck C.htrust C.hapart C.hin C.hbase C.hE C.halls
    ⟨C.hDr, C.hSr, C.hΓr, C.hqs, C.hEB⟩ R.keeps
    (factsHold_of_except_sub (covered := fun _ => false) (ctx := extend r.base r.fresh)
      (fun _ ht => by cases ht) (fun _ h => h) (by simpa using this))

end Ctx

end Inox.Rules
