/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamRule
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
# The bodies of lambdas as clauses

A fact of `Unfold` may state the body of a lambda in other terms than the input: the solver's lambdas
compare function values, which those of the input compare by their applications (`Inox.pointCompares`).
Such a fact isn't the body with the arguments in place (`lamUnfoldB'`), but it follows from what this is
equal to (`lamBodyClauses`) and from what the query says of the comparisons.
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

/-- The clause `(=> prem (= lhs b))` of the application `lhs` under `prem` of the lambda of `q`, where
`b` is its body at the arguments, if `lamUnfoldAtB` accepts it. -/
def lamBodyClause? (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem lhs : SmtTerm) (q : LamCode) : Option SmtTerm :=
  let b := substSmt (q.subst D (smtArgs lhs).tail) (q.bodyT D S)
  if lamUnfoldAtB p J D S prem lhs b q && decide (__smtx_typeof (.imp prem (.eq lhs b)) = SmtType.Bool) then
    some (.imp prem (.eq lhs b)) else none

/-- The applications in the guards of the facts of `r`, such as those in the terms that two lambdas capture, in the
fact that they are equal where these are. -/
def guardApps (r : TermSteps) : List SmtTerm :=
  (r.facts.flatMap fun t => match asImp (__eo_to_smt t) with
    | some (prem, _) => (appTerms prem).filter fun c => !(smtArgs c).isEmpty
    | none => []).uniqT

/-- What the bodies of the lambdas `qs` are at the applications that a fact of `r` unfolds to a term that
isn't the body (`lamUnfoldAtB`), at the applications in this term, such as that of the lambda that Inox makes of a
part of the body, and at those of `guardApps`. -/
def lamBodyClauses (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (qs : List LamCode) : List SmtTerm :=
  if qs.isEmpty || !dataCheck D then [] else
  (r.facts.flatMap fun t => match asImp (__eo_to_smt t) with
    | some (prem, conc) => match unfoldConc conc with
      | some (lhs, rhs) =>
        if qs.any (lamUnfoldAtB p J D S prem lhs rhs) then [] else
          (lhs :: (appTerms rhs).filter fun c => !(smtArgs c).isEmpty).flatMap fun lhs =>
            qs.filterMap (lamBodyClause? p J D S prem lhs)
      | none => []
    | none => []).uniqT ++
  ((guardApps r).flatMap fun lhs => qs.filterMap (lamBodyClause? p J D S (.Boolean true) lhs)).uniqT

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

/-- The clauses of `lamBodyClauses` hold where the applications of the lambdas run their bodies. -/
theorem lamBodyClauses_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {p : Paths}
    {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {qs : List LamCode} (hqs : ∀ q ∈ qs, q.Runs G O P D S M) :
    ∀ c ∈ lamBodyClauses r p J D S qs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold lamBodyClauses at hc
  split at hc
  · cases hc
  next hD =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hD
  have key : ∀ {prem lhs : SmtTerm}, c ∈ qs.filterMap (lamBodyClause? p J D S prem lhs) →
      __smtx_model_eval M c = SmtValue.Boolean true := by
    intro prem lhs hc
    obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
    unfold lamBodyClause? at hc
    dsimp only at hc
    split at hc
    swap
    · cases hc
    next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hc
    exact eval_imp_of C.hty hctx.wf h.2 fun hp => lamUnfoldAt_sound C hD.2 hctx hJ (hqs q hq) hp h.1
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hc)
    split at hc
    swap
    · cases hc
    split at hc
    swap
    · cases hc
    split at hc
    · cases hc
    obtain ⟨l, -, hc⟩ := List.mem_flatMap.mp hc
    exact key hc
  · obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hc)
    exact key hc

/-- What the bodies of the lambdas of `T` are (`lamBodyClauses`), in the intended models where their
codes have their meaning. -/
theorem holds_lamBodyClauses [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {T : LamTab} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hT : T.Means G O P D S M)
    (hsat : Satisfies M (extend r.base r.fresh)) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) :
    ∀ c ∈ lamBodyClauses r (pathsI r) (lamCalls r (pathsI r) D S T.run J) D S T.run,
      __smtx_model_eval M c = SmtValue.Boolean true :=
  have hctx := ctx_intended C.hty hI C.nodup (fun _ h => h) hsat C.hbase C.hE C.halls
  lamBodyClauses_sound C hctx (inv_lamCalls C hctx hJ hT.runs) hT.runs

end Sound

end Inox.Rules
