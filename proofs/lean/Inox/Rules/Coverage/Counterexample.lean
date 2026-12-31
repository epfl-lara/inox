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

`withSkolems` places every counterexample step in a fresh order wherever there is one
(`Introduced.withSkolems_mem`, `Introduced.withSkolems_fresh`). What remains unproved is that Inox's
counterexamples always satisfy `cxCheck` or `cxVacCheck`.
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

/-! ## Exact characterizations and composition helpers -/

theorem skolemB_forall1_iff (s : native_String) (T F c ψ : Term) :
    skolemB c (Inox.Skolem.forall1 s T F) ψ = true ↔
      Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ = true ∧
      Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c ∧
      ψ = Inox.Instantiate.unguard ψ ∧
      ∃ sc, __eo_to_smt c = .UConst sc (__eo_to_smt_type T) := by
  change (Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ &&
    decide (Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c) &&
    decide (ψ = Inox.Instantiate.unguard ψ) &&
    (match __eo_to_smt c with
     | .UConst _ T' => decide (T' = __eo_to_smt_type T)
     | _ => false)) = true ↔ _
  cases hc : __eo_to_smt c <;> simp [and_assoc]

theorem freshB_skolem_spec {c q ψ : Term} {names : Std.HashSet native_String}
    (hf : freshB (Step.skolem c q ψ) names = true) :
    ∃ s T, __eo_to_smt c = .UConst s T ∧
      Unreserved s ∧
      names.contains s = false ∧
      mentions s T (__eo_to_smt q) = false ∧
      __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp ψ q)) = .Bool ∧
      skolemB c q ψ = true := by
  obtain ⟨s, T, hc, _, hU, hn, hparts, hbool, hwf⟩ := (freshB_iff _ _).mp hf
  have hce : __eo_to_smt c = .UConst s T := by
    unfold asConst at hc
    split at hc
    · next s' T' heq => cases hc; exact heq
    · cases hc
  exact ⟨s, T, hce, hU, hn, hparts q List.mem_cons_self, hbool _ List.mem_cons_self, hwf⟩

theorem stepsFreshB_cons_skolem {c q ψ : Term} {names : Std.HashSet native_String}
    {sts : List Step} {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hq : mentions s T (__eo_to_smt q) = false)
    (hbool : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp ψ q)) = .Bool)
    (hwf : skolemB c q ψ = true)
    (hrest : stepsFreshB (addClauseNames names (Step.skolem c q ψ).clauses) sts = true) :
    stepsFreshB names (Step.skolem c q ψ :: sts) = true :=
  (stepsFreshB_cons names _ sts).mpr ⟨freshB_skolem hc hs hn hq hbool hwf, hrest⟩

/-- `clausesIT` accepts `(=> b q)` whenever `Step.skolem c q ψ ∈ r.fresh` and `b` derives `ψ`
in `clausesOfIT`. -/
theorem clausesIT_skolem_of_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c q ψ : Term}
    (hs : Step.skolem c q ψ ∈ r.fresh)
    (hd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt ψ))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_derives
    (.clause (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_skolem hs) (.imp .self hd))
    hb hq

/-- `clausesIT` accepts `(=> b q)` whenever `Step.skolem c q ψ ∈ r.fresh` and a `StepChain`
reaches `ψ` from `b`. -/
theorem clausesIT_skolem_of_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c q ψ : Term}
    (hs : Step.skolem c q ψ ∈ r.fresh)
    (hchain : StepChain r b ψ)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_skolem_of_derives hs (hchain.derives (Rf := Rf) (typed := typed) (X := X)) hb hq

theorem cxsOk_iff (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link) :
    Inox.Certify.cxsOk R r L = true ↔
      r.skolems = [] ∨ Inox.Justified.cxCheck R r L = true ∨
        Inox.Justified.cxVacCheck r = true := by
  simp only [Inox.Certify.cxsOk, Bool.or_eq_true, List.isEmpty_iff, or_assoc]

theorem cxVacCheck_iff (r : TermSteps) :
    Inox.Justified.cxVacCheck r = true ↔
      ∀ p ∈ r.skolems,
        Inox.Justified.vacSkolemB (r.base.map __eo_to_smt)
          (__eo_to_smt p.2.2.1) (__eo_to_smt p.2.2.2) = true := by
  unfold Inox.Justified.cxVacCheck
  simp only [List.all_eq_true]

theorem cxVacCheck_of_not_inst_all {r : TermSteps}
    (h : ∀ p ∈ r.skolems,
      Inox.entailedBy [] (r.base.map __eo_to_smt) [] (.not (__eo_to_smt p.2.2.2)) = true) :
    Inox.Justified.cxVacCheck r = true :=
  cxVacCheck_of_all fun p hp => vacSkolemB_of_not_inst (h p hp)

theorem cxVacCheck_of_ant_all {r : TermSteps}
    (h : ∀ p ∈ r.skolems,
      ∃ s T A B, Inox.Justified.vacForm (__eo_to_smt p.2.2.1) = some (s, T, A, B) ∧
        Inox.Fresh.noVarB A = true ∧
        __smtx_typeof B = .Bool ∧
        Inox.entailedBy [] (r.base.map __eo_to_smt) []
          (.or (.not A) (.not (__eo_to_smt p.2.2.2))) = true) :
    Inox.Justified.cxVacCheck r = true :=
  cxVacCheck_of_all fun p hp => by
    obtain ⟨_, _, _, _, hf, hA, hB, hent⟩ := h p hp
    exact vacSkolemB_of_ant hf hA hB hent

end Inox.Rules.Coverage
