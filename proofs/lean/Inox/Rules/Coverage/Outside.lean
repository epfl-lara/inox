/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Steps
public import Inox.Rules.Coverage.Read
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Outside` rule

An `Outside` rule introduces a fresh element `c` of an infinite sort (`Int`, `Real`, or
`Seq Char`) that lies outside finitely many sets under a guard `g`, stating
`(=> g (not (set.member c S)))` for each set `S`. The checker accepts `Outside` rules with at least
one set and no bags (`outside_sets_read`), and refuses every `Outside` rule with bags
(`Read.outside_bags_refused`).

This module gives the `outsideB` sort lemmas, the `freshB` characterization for `Step.outside`,
and proves that `clausesIT` accepts every clause of a `Step.outside` step in `r.fresh`
(`clausesIT_outside`, `clausesIT_outside_all`).
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

theorem outsideB_int {c : Term} {s : native_String}
    (hc : __eo_to_smt c = .UConst s .Int) : outsideB c = true := by
  simp [outsideB, hc]

theorem outsideB_real {c : Term} {s : native_String}
    (hc : __eo_to_smt c = .UConst s .Real) : outsideB c = true := by
  simp [outsideB, hc]

theorem outsideB_string {c : Term} {s : native_String}
    (hc : __eo_to_smt c = .UConst s (.Seq .Char)) : outsideB c = true := by
  simp [outsideB, hc]

theorem freshB_outside {c g : Term} {sets : List Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hT : outsideB c = true) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hg : mentions s T (__eo_to_smt g) = false)
    (hsets : ∀ S ∈ sets, mentions s T (__eo_to_smt S) = false)
    (hbool : ∀ S ∈ sets,
      __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp g (mkNotMember c S))) = .Bool) :
    freshB (Step.outside c g sets) names = true := by
  refine (freshB_iff _ _).mpr ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, ?_, ?_, hT⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | hS
    · exact hg
    · exact hsets t hS
  · intro t ht
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    exact hbool S hS

theorem mem_clausesOfIT_outside {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c g S : Term} {sets : List Term}
    (hs : Step.outside c g sets ∈ r.fresh) (hS : S ∈ sets) :
    __eo_to_smt (Inox.Extend.mkImp g (mkNotMember c S)) ∈
      Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT hs (by
    simp only [Step.clauses]
    exact List.mem_map.mpr ⟨S, hS, rfl⟩)

/-- `clausesIT` accepts each clause `(=> g (not (set.member c S)))` of an `Outside` step in
`r.fresh`. -/
theorem clausesIT_outside {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c g S : Term} {sets : List Term}
    (hs : Step.outside c g sets ∈ r.fresh) (hS : S ∈ sets)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hm : __smtx_typeof (__eo_to_smt (mkNotMember c S)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp g (mkNotMember c S)) = true :=
  clausesIT_imp_of_mem (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_outside hs hS) hg hm

/-- `clausesIT` accepts all clauses of an `Outside` step in `r.fresh`. -/
theorem clausesIT_outside_all {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c g : Term} {sets : List Term}
    (hs : Step.outside c g sets ∈ r.fresh)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hm : ∀ S ∈ sets, __smtx_typeof (__eo_to_smt (mkNotMember c S)) = .Bool) :
    ∀ φ ∈ (Step.outside c g sets).clauses, Inox.Rules.clausesIT r Rf typed X φ = true := by
  intro φ hφ
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hφ
  exact clausesIT_outside hs hS hg (hm S hS)

/-- `ruleClauses` accepts every `Outside` rule with at least one set, no bags, and no set
mentioning the fresh element. Bags are refused (`outside_bags_refused`). -/
theorem outside_sets_read (s e : Logos.Sexp) (sets : List Logos.Sexp)
    (hs : sets ≠ []) (hm : ∀ S ∈ sets, mentionsSexp e S = false) :
    (do ruleClauses "Outside" (← Arguments.make "Outside" (KRule.outside s e sets []).args)) =
      .ok (sets.map fun S => Inox.mkImplies s (Inox.mkNot (Inox.app "set.member" [e, S]))) := by
  have h := ruleClauses_kernel (.outside s e sets []) ⟨hs, rfl⟩ hm
  simpa only [KRule.kind, KRule.clauses, List.map_nil, List.append_nil] using h

end Inox.Rules.Coverage
