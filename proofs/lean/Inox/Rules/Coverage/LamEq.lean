/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Witness
public import Inox.Rules.Coverage.Refute
public import Inox.Rules.LamRule
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `SameLambda` and `LambdaEquality` rules

A `SameLambda` rule states `(=> start (= lambda representative))`, and a `LambdaEquality` rule
states the equality of two lambdas under a blocker, from the equalities of their closures. The
intended clauses hold the equalities of all pairs of lambdas that a query names (`lamEqClauses`,
`Certify.lamEqX`): `lamEqClause n1 n2 ts` is `impAll gs (= code1 code2)`, the conclusion itself where
`gs` is empty and `(=> (and g1 (and g2 .. true)) (= code1 code2))` otherwise, where `gs` are the
guards of the two lambdas and the equalities of the pairs of `ts` that differ.

`clausesIT_of_premises` proves that `clausesIT` covers any fact `(=> b φ)` given such a clause of `X`
whose conclusion is `φ` and each of whose premises unit propagation derives where `b` holds
(`unitFact_imp`, which knows a conjunction true from its sides), and `clausesIT_of_conclusion` the
case without premises. Building on `Inox.Rules.mem_lamEqClauses`, this module also proves
`clausesIT_of_impAll`, `clausesIT_of_lamEqClause`, `clausesIT_of_lamEqClauses`,
`clausesIT_of_lamEqClauses_no_guards`, `clausesIT_of_lamEqClauses_rev`, `clausesIT_lamEq_refl`,
`clausesIT_sameLambda_of_lamEqClauses`, and `clausesIT_lambdaEquality_of_lamEqClauses`.

What remains unproved is that each pair of lambdas compared by Inox appears in `lamEqClauses` with
guards and closure equalities derived by unit propagation under `b` (and nothing on the intensional
equality of different bodies).
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- `clausesIT` covers `(=> b φ)` given a clause `(=> (and g1 (and g2 .. true)) φ)` of `X` each of
whose premises unit propagation derives where `b` holds and `φ` is false. -/
theorem clausesIT_of_premises {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b φ : Term} {gs : List SmtTerm}
    (hX : SmtTerm.imp (gs.foldr .and (.Boolean true)) (__eo_to_smt φ) ∈ X)
    (hgs : ∀ g ∈ gs, UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (g, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true := by
  have hu := unitFact_imp (mem_clausesOfIT_X hX) (UKnown.foldr_and hgs) hb hφ
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b φ)` given the clause `φ` of `X`. -/
theorem clausesIT_of_conclusion {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b φ : Term} (hX : __eo_to_smt φ ∈ X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true := by
  have hu := unitFact_of_derives (C := Inox.Rules.clausesOfIT r Rf typed X) hb hφ
    (.clause (mem_clausesOfIT_X hX)) (.base (by simp))
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hu, Bool.true_or, Bool.or_true]

/-! ## Coverage from `Inox.Rules.lamEqClause` and `Inox.Rules.lamEqClauses` -/

/-- `clausesIT` covers `(=> b φ)` given `Inox.Rules.impAll gs (__eo_to_smt φ) ∈ X`, handling both
empty and non-empty premise lists. -/
theorem clausesIT_of_impAll {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b φ : Term} {gs : List SmtTerm}
    (hX : Inox.Rules.impAll gs (__eo_to_smt φ) ∈ X)
    (hgs : ∀ g ∈ gs, UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (g, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true := by
  unfold Inox.Rules.impAll at hX
  split at hX
  · exact clausesIT_of_conclusion hX hb hφ
  · exact clausesIT_of_premises hX hgs hb hφ

/-- `clausesIT` covers `(=> b φ)` from a `lamEqClause n1 n2 ts` in `X` when both non-trivial
guards and all differing-pair equalities are derived by unit propagation under `b`. -/
theorem clausesIT_of_lamEqClause {α : Type} {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ : Term}
    {n1 n2 : Inox.Rules.LamName α} {ts : List (SmtTerm × SmtTerm)}
    (hX : Inox.Rules.lamEqClause n1 n2 ts ∈ X)
    (hφeq : __eo_to_smt φ = .eq n1.code n2.code)
    (hg1 : n1.guard = .Boolean true ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (n1.guard, true))
    (hg2 : n2.guard = .Boolean true ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (n2.guard, true))
    (hts : ∀ t ∈ ts, t.1 = t.2 ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (.eq t.1 t.2, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true := by
  have hX' : Inox.Rules.impAll
      ([n1.guard, n2.guard].filter (· ≠ .Boolean true) ++
        (ts.filter fun t => t.1 ≠ t.2).map fun t => .eq t.1 t.2) (__eo_to_smt φ) ∈ X := by
    rw [hφeq]; exact hX
  refine clausesIT_of_impAll hX' ?_ hb hφ
  intro g hg
  rcases List.mem_append.mp hg with hguard | hpair
  · simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hguard
    rcases hguard.1 with rfl | rfl
    · exact hg1.resolve_left hguard.2
    · exact hg2.resolve_left hguard.2
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpair
    simp only [List.mem_filter, decide_eq_true_eq] at ht
    exact (hts t ht.1).resolve_left ht.2

/-- `clausesIT` covers `(=> b φ)` directly from `Inox.Rules.lamEqClauses ns Q ⊆ X`, discharging
the clause-membership hypothesis via `Inox.Rules.mem_lamEqClauses`. -/
theorem clausesIT_of_lamEqClauses {α : Type} {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {ns : List (Inox.Rules.LamName α)}
    {Q : α → α → List (List (SmtTerm × SmtTerm))} {b φ : Term}
    {n1 n2 : Inox.Rules.LamName α} {ts : List (SmtTerm × SmtTerm)}
    (hsub : Inox.Rules.lamEqClauses ns Q ⊆ X)
    (h1 : n1 ∈ ns) (h2 : n2 ∈ ns) (hc : n1.code ≠ n2.code) (htsQ : ts ∈ Q n1.ref n2.ref)
    (hty : __smtx_typeof (Inox.Rules.lamEqClause n1 n2 ts) = .Bool)
    (hφeq : __eo_to_smt φ = .eq n1.code n2.code)
    (hg1 : n1.guard = .Boolean true ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (n1.guard, true))
    (hg2 : n2.guard = .Boolean true ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (n2.guard, true))
    (hts : ∀ t ∈ ts, t.1 = t.2 ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (.eq t.1 t.2, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true :=
  clausesIT_of_lamEqClause (hsub (Inox.Rules.mem_lamEqClauses h1 h2 hc htsQ hty))
    hφeq hg1 hg2 hts hb hφ

/-- Unconditional specialization of `clausesIT_of_lamEqClauses` when both guards are `true` and
all paired capture terms are identical. -/
theorem clausesIT_of_lamEqClauses_no_guards {α : Type} {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {ns : List (Inox.Rules.LamName α)} {Q : α → α → List (List (SmtTerm × SmtTerm))}
    {b φ : Term} {n1 n2 : Inox.Rules.LamName α} {ts : List (SmtTerm × SmtTerm)}
    (hsub : Inox.Rules.lamEqClauses ns Q ⊆ X)
    (h1 : n1 ∈ ns) (h2 : n2 ∈ ns) (hc : n1.code ≠ n2.code) (htsQ : ts ∈ Q n1.ref n2.ref)
    (hty : __smtx_typeof (Inox.Rules.lamEqClause n1 n2 ts) = .Bool)
    (hφeq : __eo_to_smt φ = .eq n1.code n2.code)
    (hg1 : n1.guard = .Boolean true) (hg2 : n2.guard = .Boolean true)
    (hts : ∀ t ∈ ts, t.1 = t.2)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true :=
  clausesIT_of_lamEqClauses hsub h1 h2 hc htsQ hty hφeq (Or.inl hg1) (Or.inl hg2)
    (fun t ht => Or.inl (hts t ht)) hb hφ

/-- Reverse-orientation specialization using `Q n2.ref n1.ref` (since `lamEqClauses` emits both
directions). -/
theorem clausesIT_of_lamEqClauses_rev {α : Type} {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {ns : List (Inox.Rules.LamName α)} {Q : α → α → List (List (SmtTerm × SmtTerm))}
    {b φ : Term} {n1 n2 : Inox.Rules.LamName α} {ts : List (SmtTerm × SmtTerm)}
    (hsub : Inox.Rules.lamEqClauses ns Q ⊆ X)
    (h1 : n1 ∈ ns) (h2 : n2 ∈ ns) (hc : n1.code ≠ n2.code) (htsQ : ts ∈ Q n2.ref n1.ref)
    (hty : __smtx_typeof (Inox.Rules.lamEqClause n2 n1 ts) = .Bool)
    (hφeq : __eo_to_smt φ = .eq n2.code n1.code)
    (hg2 : n2.guard = .Boolean true ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (n2.guard, true))
    (hg1 : n1.guard = .Boolean true ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (n1.guard, true))
    (hts : ∀ t ∈ ts, t.1 = t.2 ∨ UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (.eq t.1 t.2, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true :=
  clausesIT_of_lamEqClauses hsub h2 h1 hc.symm htsQ hty hφeq hg2 hg1 hts hb hφ

/-- Reflexive case when both lambda terms are equal (e.g. `n1.code = n2.code`). -/
theorem clausesIT_lamEq_refl {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hc : __smtx_typeof (__eo_to_smt c) = .Bool)
    (hcc : __smtx_typeof (SmtTerm.eq (__eo_to_smt c) (__eo_to_smt c)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (Inox.Extend.mkEq c c)) = true := by
  have hh := hornFact_refl (C := Inox.Rules.clausesOfIT r Rf typed X) hb hc hcc
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  rw [hh]
  simp

/-- `SameLambda` coverage from `lamEqClauses` when definitions substitute `(= lambda rep)` to
`(= n1.code n2.code)` and the `lamEqClause` has no premises. -/
theorem clausesIT_sameLambda_of_lamEqClauses {α : Type} {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {ns : List (Inox.Rules.LamName α)} {Q : α → α → List (List (SmtTerm × SmtTerm))}
    {start c1 c2 : Term} {n1 n2 : Inox.Rules.LamName α} {ts : List (SmtTerm × SmtTerm)}
    (hsub : Inox.Rules.lamEqClauses ns Q ⊆ X)
    (h1 : n1 ∈ ns) (h2 : n2 ∈ ns) (hc : n1.code ≠ n2.code) (htsQ : ts ∈ Q n1.ref n2.ref)
    (hty : __smtx_typeof (Inox.Rules.lamEqClause n1 n2 ts) = .Bool)
    (hsubst : substituted r.fresh start (Inox.Extend.mkEq c1 c2) = .eq n1.code n2.code)
    (hg1 : n1.guard = .Boolean true) (hg2 : n2.guard = .Boolean true)
    (hts : ∀ t ∈ ts, t.1 = t.2)
    (hs : GapSubstOk r.fresh start (Inox.Extend.mkEq c1 c2))
    (hstart : __smtx_typeof (__eo_to_smt start) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq c1 c2)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start (Inox.Extend.mkEq c1 c2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp start (Inox.Extend.mkEq c1 c2)) = true := by
  have hmem := hsub (Inox.Rules.mem_lamEqClauses h1 h2 hc htsQ hty)
  have hcl_eq : Inox.Rules.lamEqClause n1 n2 ts = .eq n1.code n2.code := by
    unfold Inox.Rules.lamEqClause Inox.Rules.impAll
    have h1 : ([n1.guard, n2.guard].filter fun x => decide (x ≠ .Boolean true)) = [] := by
      simp [hg1, hg2]
    have h2 : (ts.filter fun t => decide (t.1 ≠ t.2)) = [] :=
      List.filter_eq_nil_iff.mpr fun t ht => by simp [hts t ht]
    rw [h1, h2]
    simp
  have hcl : substituted r.fresh start (Inox.Extend.mkEq c1 c2) ∈ X := by
    rw [hsubst, ← hcl_eq]
    exact hmem
  exact clausesIT_of_chain hs hstart hφ hφ' (.clause (mem_clausesOfIT_X hcl) .self)

/-- `LambdaEquality` specialization where both guards follow from `b` along `StepChain`s and all
differing capture-pair equalities are conjuncts of `b` (or equal). -/
theorem clausesIT_lambdaEquality_of_lamEqClauses {α : Type} {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {ns : List (Inox.Rules.LamName α)} {Q : α → α → List (List (SmtTerm × SmtTerm))}
    {b g1 g2 φ : Term} {n1 n2 : Inox.Rules.LamName α} {ts : List (SmtTerm × SmtTerm)}
    (hsub : Inox.Rules.lamEqClauses ns Q ⊆ X)
    (h1 : n1 ∈ ns) (h2 : n2 ∈ ns) (hc : n1.code ≠ n2.code) (htsQ : ts ∈ Q n1.ref n2.ref)
    (hty : __smtx_typeof (Inox.Rules.lamEqClause n1 n2 ts) = .Bool)
    (hφeq : __eo_to_smt φ = .eq n1.code n2.code)
    (hg1eq : __eo_to_smt g1 = n1.guard) (hg2eq : __eo_to_smt g2 = n2.guard)
    (hg1 : StepChain r b g1) (hg2 : StepChain r b g2)
    (hts : ∀ t ∈ ts, t.1 = t.2 ∨
      UDerives (Inox.Rules.clausesOfIT r Rf typed X)
        [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (.eq t.1 t.2, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true :=
  clausesIT_of_lamEqClauses hsub h1 h2 hc htsQ hty hφeq
    (Or.inr (by rw [← hg1eq]; exact hg1.uderives (.base (by simp))))
    (Or.inr (by rw [← hg2eq]; exact hg2.uderives (.base (by simp))))
    hts hb hφ

end Inox.Rules.Coverage
