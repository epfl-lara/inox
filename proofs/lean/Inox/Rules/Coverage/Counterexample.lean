/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Cover
public import Inox.Rules.Coverage.Steps
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Instances of counterexamples (`Step.skolem` and `cxsOk`)

A counterexample of a quantifier `q` of one variable at a fresh constant `c` with instance `ψ`
is introduced as a `Step.skolem c q ψ` step (with clause `(=> ψ q)` and well-formedness check
`skolemB c q ψ`). For query counterexamples `r.skolems`, `Inox.Certify.cxsOk` checks that either
there are none, each is at a free variable of the link (`Inox.Justified.cxCheck`), or the base
clauses make each instance false or its quantifier's variable-free antecedent false
(`Inox.Justified.cxVacCheck`).

This module proves:

* `skolemB_forall1`, `freshB_skolem`, `mem_clausesOfIT_skolem`, and `clausesIT_skolem` for the
  counterexample step and its clause `(=> ψ q)`;
* `cxsOk_of_empty`, `cxsOk_of_cxCheck`, `cxsOk_of_cxVacCheck`;
* `cxCheck_of_all`, `cxsOk_of_free_all`;
* `vacSkolemB_of_not_inst`, `vacSkolemB_of_ant`, `cxVacCheck_of_all`, and `cxsOk_of_vac_all`.

What remains unproved is that `withSkolems` places every counterexample step in a fresh order
for Inox's output, and that Inox's counterexamples always satisfy `cxCheck` or `cxVacCheck`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## Counterexample steps (`skolemB`, `Step.skolem`) -/

theorem skolemB_forall1 {s : native_String} {T F c ψ : Term} {sc : native_String} {Tc : SmtType}
    (hc : __eo_to_smt c = .UConst sc Tc)
    (hi : Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ = true)
    (hu : Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c)
    (hg : ψ = Inox.Instantiate.unguard ψ)
    (hT : Tc = __eo_to_smt_type T) :
    skolemB c (Inox.Skolem.forall1 s T F) ψ = true := by
  change Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ &&
    decide (Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c) &&
    decide (ψ = Inox.Instantiate.unguard ψ) &&
    (match __eo_to_smt c with
     | .UConst _ T' => decide (T' = __eo_to_smt_type T)
     | _ => false) = true
  rw [hi, hu, hc, hT]
  simp only [decide_eq_true hg, decide_true, Bool.and_self]

theorem freshB_skolem {c q ψ : Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hq : mentions s T (__eo_to_smt q) = false)
    (hbool : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp ψ q)) = .Bool)
    (hwf : skolemB c q ψ = true) :
    freshB (Step.skolem c q ψ) names = true := by
  refine (freshB_iff _ _).mpr
    ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, ?_, ?_, hwf⟩
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hq
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hbool

theorem mem_clausesOfIT_skolem {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c q ψ : Term} (hs : Step.skolem c q ψ ∈ r.fresh) :
    __eo_to_smt (Inox.Extend.mkImp ψ q) ∈ Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT_one hs rfl

/-- `clausesIT` accepts the clause `(=> ψ q)` of a `Step.skolem` step in `r.fresh`. -/
theorem clausesIT_skolem {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c q ψ : Term}
    (hs : Step.skolem c q ψ ∈ r.fresh)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp ψ q) = true :=
  clausesIT_imp_of_mem (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_skolem hs) hψ hq

/-! ## Acceptance by `cxsOk`, `cxCheck`, and `cxVacCheck` -/

theorem cxsOk_of_empty {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    (h : r.skolems = []) : Inox.Certify.cxsOk R r L = true := by
  simp only [Inox.Certify.cxsOk, h, List.isEmpty_nil, Bool.true_or]

theorem cxsOk_of_cxCheck {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    (h : Inox.Justified.cxCheck R r L = true) : Inox.Certify.cxsOk R r L = true := by
  simp only [Inox.Certify.cxsOk, h, Bool.or_true, Bool.true_or]

theorem cxsOk_of_cxVacCheck {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    (h : Inox.Justified.cxVacCheck r = true) : Inox.Certify.cxsOk R r L = true := by
  simp only [Inox.Certify.cxsOk, h, Bool.or_true]

theorem cxCheck_of_all {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    (h : ∀ p ∈ r.skolems,
      skolemB p.2.1 p.2.2.1 p.2.2.2 = true ∧
      (∃ y ∈ Inox.Joined.cxVars R L
          (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
            (Inox.Bridge.sigsR r) r.query),
        __eo_to_smt p.2.1 = .UConst (Inox.Bridge.nm y) .Int ∧
        Unreserved (Inox.Bridge.nm y) ∧
        mentions (Inox.Bridge.nm y) .Int (__eo_to_smt p.2.2.1) = false) ∧
      Inox.entailedBy [] (r.base.map __eo_to_smt) [] (__eo_to_smt p.2.2.2) = true) :
    Inox.Justified.cxCheck R r L = true := by
  unfold Inox.Justified.cxCheck
  refine List.all_eq_true.mpr fun ⟨c, k, q, ψ⟩ hmem => ?_
  obtain ⟨hsk, ⟨y, hy, hk, hu, hm⟩, hent⟩ := h (c, k, q, ψ) hmem
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨⟨hsk, y, hy, ⟨hk, hu⟩, hm⟩, hent⟩

theorem cxsOk_of_free_all {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    (h : ∀ p ∈ r.skolems,
      skolemB p.2.1 p.2.2.1 p.2.2.2 = true ∧
      (∃ y ∈ Inox.Joined.cxVars R L
          (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
            (Inox.Bridge.sigsR r) r.query),
        __eo_to_smt p.2.1 = .UConst (Inox.Bridge.nm y) .Int ∧
        Unreserved (Inox.Bridge.nm y) ∧
        mentions (Inox.Bridge.nm y) .Int (__eo_to_smt p.2.2.1) = false) ∧
      Inox.entailedBy [] (r.base.map __eo_to_smt) [] (__eo_to_smt p.2.2.2) = true) :
    Inox.Certify.cxsOk R r L = true :=
  cxsOk_of_cxCheck (cxCheck_of_all h)

theorem vacSkolemB_of_not_inst {base : List SmtTerm} {qs ψs : SmtTerm}
    (h : Inox.entailedBy [] base [] (.not ψs) = true) :
    Inox.Justified.vacSkolemB base qs ψs = true := by
  simp only [Inox.Justified.vacSkolemB, h, Bool.true_or]

theorem vacSkolemB_of_ant {base : List SmtTerm} {qs ψs A B : SmtTerm}
    {s : native_String} {T : SmtType}
    (hf : Inox.Justified.vacForm qs = some (s, T, A, B))
    (hA : Inox.Fresh.noVarB A = true)
    (hB : __smtx_typeof B = .Bool)
    (hent : Inox.entailedBy [] base [] (.or (.not A) (.not ψs)) = true) :
    Inox.Justified.vacSkolemB base qs ψs = true := by
  simp only [Inox.Justified.vacSkolemB, hf, hA, hB, decide_true, hent, Bool.and_self, Bool.or_true]

theorem cxVacCheck_of_all {r : TermSteps}
    (h : ∀ p ∈ r.skolems,
      Inox.Justified.vacSkolemB (r.base.map __eo_to_smt)
        (__eo_to_smt p.2.2.1) (__eo_to_smt p.2.2.2) = true) :
    Inox.Justified.cxVacCheck r = true := by
  unfold Inox.Justified.cxVacCheck
  exact List.all_eq_true.mpr fun ⟨c, k, q, ψ⟩ hmem => h (c, k, q, ψ) hmem

theorem cxsOk_of_vac_all {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    (h : ∀ p ∈ r.skolems,
      Inox.Justified.vacSkolemB (r.base.map __eo_to_smt)
        (__eo_to_smt p.2.2.1) (__eo_to_smt p.2.2.2) = true) :
    Inox.Certify.cxsOk R r L = true :=
  cxsOk_of_cxVacCheck (cxVacCheck_of_all h)

end Inox.Rules.Coverage
