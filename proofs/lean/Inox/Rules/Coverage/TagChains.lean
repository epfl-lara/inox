/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Rules
public import Inox.Rules.Coverage.Chains
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The facts that the clauses of the checks of tags chain

The instances of quantifiers that the generator tags `forall body` and `forall instance` are
accepted by the checks of the tags (`allInstCheck`, `forallBodyCheck`), and some instance clauses
by the clauses near them (`NearTab.follows`). Each of these checks also accepts, after its
entailment, what unit propagation over its clauses gives (`Coverage.unitFact`). So the premise of
these facts is the same as that of the rules that introduce no symbol: a chain over the clauses of
the check (`UClash`, `Chained`).

* `instCheckAt_of_uclash`, `instCheckAt_of_chained`: the instances of the quantifiers of the query
  and of the bodies at the terms of the fact (`allInstClausesOf`).
* `forallBodyCheck_of_uclash`, `forallBodyCheck_of_chained`: the instances of the quantifiers that
  the base clauses and the steps state.
* `nearFollows_of_uclash`: the clauses near the fact, or the definitions below its conclusion.
* `cxFactCheck_of_congCx`, `cxFactCheck_of_holdsCx`: the literals of instances of counterexamples, under
  the premises of `Congruence` and of `Holds`.
* `tagI_of_check`: a fact that one of the checks of `tagCheckList` accepts is accepted by its tag.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Joined Inox.Certify

/-- The clauses that `instCheckAt ext` reads for the fact `t`. -/
def allInstClausesOf (ext : Bool) (r : TermSteps) (te : TagEnv) (t : Term) : List SmtTerm :=
  let ks0 := instTerms r (__eo_to_smt t)
  let ks0 := ks0 ++ (te.caps ks0).filter fun u => !ks0.contains u
  let ks := ks0 ++ otherTerms r ks0 ++ if ext then (evalWits r te).filter fun u => !ks0.contains u else []
  let I := altInstClauses r te ks ++ failInstClauses r te ks ++ bodyInstClauses r te ks ++
    nestedInstClauses r te ks
  let Ty := te.typs (ks ++ if ext then instGrounds ks I else [])
  let C := allInstClauses r ks ++ Ty ++ I ++ noFailClauses r te ++
    eqsOf te.eqs 3 (I ++ (if ext then Ty else []) ++ r.base.map (__eo_to_smt ·) ++ ks)
  ctxI r ++ withSel (C ++ (congClauses ks C ++ exhaustClauses (dataOf r) C))

/-- Whether the query or the certificate has quantifiers, which `allInstCheck` asks first. -/
def hasQuants (r : TermSteps) : Bool :=
  !(Inox.Rules.pathsI r).alls.isEmpty || ((queryEv r).any fun q => !(condAlls q).isEmpty) ||
    !(quantEqs r).isEmpty

/-- **`instCheckAt` accepts a fact `(=> b φ)` that its clauses chain.** -/
theorem instCheckAt_of_uclash {ext : Bool} {r : TermSteps} {te : TagEnv} {t : Term} {b φ : SmtTerm}
    (ht : __eo_to_smt t = .imp b φ) (hq : hasQuants r = true)
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool)
    (h : UClash (allInstClausesOf ext r te t) [(b, true), (φ, false)]) :
    instCheckAt ext r te t = true := by
  have hu := unitFact_of_uclash (C := allInstClausesOf ext r te t) hb hφ h
  rw [← ht] at hu
  unfold instCheckAt
  refine Bool.and_eq_true_iff.mpr ⟨hq, Bool.or_eq_true_iff.mpr (.inr ?_)⟩
  unfold instCheckOn
  exact Bool.or_eq_true_iff.mpr (.inr hu)

/-- `instCheckAt_of_uclash` of the chains of terms of `Chains.lean`. -/
theorem instCheckAt_of_chained {ext : Bool} {r : TermSteps} {te : TagEnv} {A φ : Term} (hq : hasQuants r = true)
    (hA : __smtx_typeof (__eo_to_smt A) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (h : Chained (allInstClausesOf ext r te (mkImp A φ)) A φ) :
    instCheckAt ext r te (mkImp A φ) = true :=
  instCheckAt_of_uclash (eo_to_smt_mkImp A φ) hq hA hφ h

/-- **`forallBodyCheck` accepts a fact `(=> b φ)` that its clauses chain.** -/
theorem forallBodyCheck_of_uclash {r : TermSteps} {te : TagEnv} {t : Term} {b φ : SmtTerm}
    (ht : __eo_to_smt t = .imp b φ) (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool)
    (h : UClash (Inox.Rules.baseCtx r ++ baseInstClauses r (__eo_to_smt t)) [(b, true), (φ, false)]) :
    forallBodyCheck r te t = true := by
  have hu := unitFact_of_uclash (C := Inox.Rules.baseCtx r ++ baseInstClauses r (__eo_to_smt t)) hb hφ h
  rw [← ht] at hu
  unfold forallBodyCheck
  exact Bool.or_eq_true_iff.mpr (.inr hu)

/-- `forallBodyCheck_of_uclash` of the chains of terms of `Chains.lean`. -/
theorem forallBodyCheck_of_chained {r : TermSteps} {te : TagEnv} {A φ : Term}
    (hA : __smtx_typeof (__eo_to_smt A) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (h : Chained (Inox.Rules.baseCtx r ++ baseInstClauses r (__eo_to_smt (mkImp A φ))) A φ) :
    forallBodyCheck r te (mkImp A φ) = true :=
  forallBodyCheck_of_uclash (eo_to_smt_mkImp A φ) hA hφ h

/-- **`NearTab.follows` accepts a fact `(=> b φ)` that the clauses near it chain**, or the
definitions below its conclusion, where these are at most 400. -/
theorem nearFollows_of_uclash {T : Inox.Rules.NearTab} {b φ : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool)
    (h : (decide ((T.near (.imp b φ)).length ≤ 400) = true ∧ UClash (T.near (.imp b φ)) [(b, true), (φ, false)]) ∨
      (decide ((T.belowConclusion (.imp b φ)).length ≤ 400) = true ∧
        UClash (T.belowConclusion (.imp b φ)) [(b, true), (φ, false)])) :
    T.follows (.imp b φ) = true := by
  unfold Inox.Rules.NearTab.follows
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true]
  exact h.imp (fun h => ⟨h.1, unitFact_of_uclash hb hφ h.2⟩) fun h => ⟨h.1, unitFact_of_uclash hb hφ h.2⟩

/-- **`cxFactCheck` accepts a `Congruence` fact of two instances of counterexamples under its premise**
(`CongCx`), at the clauses of the steps and the base. -/
theorem cxFactCheck_of_congCx {r : TermSteps} {te : TagEnv} {p a b : Term}
    (ht : __smtx_typeof (__eo_to_smt (mkImp p (Inox.Extend.mkEq a b))) = .Bool)
    (h : CongCx (ctxI r) r.fresh p a b) : cxFactCheck r te (mkImp p (Inox.Extend.mkEq a b)) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ht, Bool.or_eq_true_iff.mpr (.inr (congCxB_iff.mpr h))⟩

/-- **`cxFactCheck` accepts a `Holds` fact at a counterexample under its premise** (`HoldsCx`), at the
clauses of the steps and the base. -/
theorem cxFactCheck_of_holdsCx {r : TermSteps} {te : TagEnv} {p i : Term}
    (ht : __smtx_typeof (__eo_to_smt (mkImp p i)) = .Bool)
    (h : HoldsCx (ctxI r) r.fresh p i) : cxFactCheck r te (mkImp p i) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ht, Bool.or_eq_true_iff.mpr (.inl (holdsCxB_iff.mpr h))⟩

/-- A fact of `r` that a check of `tagCheckList` accepts is accepted by its tag (`tagI`). -/
theorem tagI_of_check [ByResults] {r : TermSteps} {te : TagEnv} {t : Term} {tag : ClauseTag}
    (hm : (t, tag) ∈ r.facts.zip r.tags) {k : TagCheck} (hk : k ∈ tagCheckList)
    (h : k.check r te t = true) : tagI r te t = true := by
  unfold tagI tagChecks
  refine List.any_eq_true.mpr ⟨(t, tag), hm, ?_⟩
  simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  exact .inl (.inr ⟨k, hk, h⟩)

end Inox.Rules.Coverage
