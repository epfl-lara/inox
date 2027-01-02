/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CodeFails
public import Inox.Certify.QuotientRules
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
# The clauses of the failures of applications, next to quotients

Where functions may have no value, the query has functions that say where the applications of codes fail, which the
graph of a link with quotients answers so (`Link.nf`). An application that has a value doesn't fail (`failX`), and one
that doesn't fail has a value, where its arguments have values of the types of the parameters (`failV`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined Inox.Lowered
open Inox.TypedTerms (ValSig valArgs valArgs_ok queryVals_ok)
open Inox.Rules (guardOf guardOf_sound)

set_option linter.unusedSectionVars false

/-- The calls of functions that the calls of the functions of their failures among `ts` say to have a value, each with a
guard where its arguments have values, as `V` tells, and where it doesn't fail. -/
def unfailedCalls (D : List Data) (S : List Sig) (ps : List (Sig × Sig)) (V : ValSig) (ts : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  ts.flatMap fun t => (sigCall D S t).toList.flatMap fun s => ps.filterMap fun p =>
    if p.1.name = s.name then
      (valArgs V.vals (p.2.params.map Prod.snd) (smtArgs t)).map fun A =>
        (guardOf (A ++ [callT D p.1 (smtArgs t)]), callT D p.2 (smtArgs t))
    else none

/-- The applications of codes of the steps that have values where they don't fail. -/
def failV (r : TermSteps) (L : Link) : OfCalls (SmtTerm × SmtTerm) :=
  let ps := failPairsOf (sigsR r) L.nf
  if ps.isEmpty then fun _ => [] else
    let ts := stepSubterms r
    fun J => unfailedCalls (dataOf r) (sigsR r) ps (typedVals r J) ts

/-- The applications of codes that have values don't fail. -/
def failX (r : TermSteps) (L : Link) : OfCalls SmtTerm :=
  let ps := failPairsOf (sigsR r) L.nf
  fun J => calledClauses (dataOf r) ps J

section
variable [FunTyping] [ByResults]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The calls of `unfailedCalls` have values where their guards hold. -/
theorem inv_unfailedCalls {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, FailPair G S p) {V : ValSig} (hV : Inox.TypedTerms.ValsOk D M V.vals) (ts : List SmtTerm) :
    Inv G O P D S M (unfailedCalls D S ps V ts) := by
  intro q hq hg
  obtain ⟨t, -, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s, -, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hcond := guardOf_sound hg
  rcases valArgs_ok hV hA with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (hcond x (List.mem_append_left _ hx))
  · exact called_of_failPair hw hC (hps p hp).saysFail hvs hus
      (hcond _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- The clauses of `failX` hold, where the graph answers the functions of failures so. -/
theorem failX_holds (hty : LogosTyping) {r : TermSteps} {L : Link} (hS : SigOk (dataOf r) (sigsR r)) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M) (hF : ∀ p ∈ L.nf, NoAnswer G p.1 p.2)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    ∀ c ∈ failX r L J, __smtx_model_eval M c = .Boolean true :=
  calledClauses_ok hty hS hw hC (saysFail_of (failPairsOf_ok hF)) hJ

/-- The calls of `failV` have values where their guards hold, where the graph answers the functions of failures so. -/
theorem failV_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) {r : TermSteps} {L : Link}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) (hsrc : sourceCheck r = true)
    {vs : List Value} {bs : List Binding} (hvs : List.Forall₂ (HasV (dataOf r)) vs ((queryVars r).map Prod.snd))
    (hbs : bind_all ((queryVars r).map Prod.fst) vs = .Ok bs) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) (hF : ∀ p ∈ L.nf, NoAnswer G p.1 p.2)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    Inv G O P (dataOf r) (sigsR r) M (failV r L J) := by
  unfold failV
  dsimp only
  split
  · exact fun _ h => absurd h List.not_mem_nil
  have hlook := fun x T hx => bind_lookup_typed _ vs bs hbs hvs x T hx
  exact inv_unfailedCalls hw hC (failPairsOf_ok hF) (queryVals_ok (consts := fun _ => none) hO hty hS (foData_of_source hsrc) hP hw hC
    (fun x T hx v hv => by
      obtain ⟨v', h, hT⟩ := hlook x T hx
      exact Result.Ok.inj (h.symm.trans hv) ▸ hT) hV
    (fun x T hx => (hlook x T hx).imp fun _ h => h.1) hJ fun _ _ _ h => by cases h) _

end
end Inox.Certify
