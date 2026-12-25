/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Steps
public import Inox.Rules.Coverage.Read
public import Inox.Rules.Coverage.Congruence
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Holds` rule

A `Holds` rule states that a quantifier literal `q` holds under a blocker `b`: `holdsClause b q`
is `true` when `q` is the asserted literal `true`, and `(=> b q)` otherwise.

This module proves:

* `holdsClause_true` and `holdsClause_imp` characterizing the clause read by the checker;
* `red_true_or_clash`, `verify_true`, `verifyUnder_of_true`, `verify_imp_true`,
  `hornFact_holds_true`, and `clausesIT_holds_true` for the `true` case;
* `clausesIT_holds_subsumed_*` proving that `clausesIT` accepts `(=> b q)` whenever an earlier
  quantifier literal `p` holds under `b` (via `Derives`, `StepChain`, or `UDerives`) and subsumes
  `q` (via an implication `(=> p q)` or equality `(= p q)` / `(= q p)` in `clausesOfIT` or `X`).
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## The clause shape (`holdsClause`) -/

theorem holdsClause_true (b : Logos.Sexp) : holdsClause b (.atom "true") = tt := rfl

theorem holdsClause_imp (b q : Logos.Sexp) (hq : q ≠ .atom "true") :
    holdsClause b q = Inox.mkImplies b q := by
  unfold holdsClause
  split
  · exact absurd rfl hq
  · rfl

/-! ## The asserted literal `true` -/

theorem red_true_or_clash (K : List (SmtTerm × Bool)) :
    red K (.Boolean true) = .Boolean true ∨ Inox.clash K = true := by
  unfold red lookupOr
  cases hk : Inox.known K (.Boolean true) with
  | none => exact Or.inl rfl
  | some v =>
    cases v
    · right
      simp only [Inox.clash, List.any_eq_true]
      exact ⟨(.Boolean true, false), mem_of_known hk, decide_eq_true rfl⟩
    · exact Or.inl rfl

theorem verify_true (eqs : List Equation) (K : List (SmtTerm × Bool)) :
    verify eqs K (.Boolean true) = true := by
  unfold verify
  rcases red_true_or_clash K with h | h
  · simp [h]
  · simp [h]

theorem verifyUnder_of_true {k : List (SmtTerm × Bool) → Bool} (K : List (SmtTerm × Bool))
    (hk : ∀ K', k K' = true) (p : SmtTerm) : verifyUnder k K p = true := by
  rw [verifyUnder.eq_def]
  split
  · next p1 p2 =>
    simp only [verifyUnder_of_true K hk p1, verifyUnder_of_true K hk p2, Bool.and_self]
  · simp [hk]
termination_by p

theorem verify_imp_true (eqs : List Equation) (K : List (SmtTerm × Bool)) {p : SmtTerm}
    (hp : __smtx_typeof p = .Bool) : verify eqs K (.imp p (.Boolean true)) = true := by
  rw [show verify eqs K (.imp p (.Boolean true)) =
      (decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof (.Boolean true) = .Bool) &&
        verifyUnder (fun K' => verify eqs K' (.Boolean true)) K p) from rfl]
  have ht : __smtx_typeof (SmtTerm.Boolean true) = .Bool := rfl
  simp only [hp, ht, decide_true, Bool.true_and]
  exact verifyUnder_of_true K (fun K' => verify_true eqs K') p

theorem hornFact_holds_true (C : List SmtTerm) {b : SmtTerm}
    (hb : __smtx_typeof b = .Bool) :
    hornFact C (.imp b (.Boolean true)) = true :=
  hornFact_of_derives .tru hb rfl

theorem clausesIT_holds_true {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b : Term} (hb : __smtx_typeof (__eo_to_smt b) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (.Boolean true)) = true :=
  clausesIT_of_derives .tru hb rfl

/-! ## Subsumed quantifier literals -/

theorem clausesIT_holds_subsumed_same {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q : Term}
    (hq_der : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt q))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_derives hq_der hb hq

theorem clausesIT_holds_subsumed_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (hp : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt p))
    (himp : SmtTerm.imp (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_derives (.clause himp (.imp .self hp)) hb hq

theorem clausesIT_holds_subsumed_eq {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (hp : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt p))
    (heq : SmtTerm.eq (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_derives (.clause heq (.eqL .self hp)) hb hq

theorem clausesIT_holds_subsumed_eq_symm {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (hp : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt p))
    (heq : SmtTerm.eq (__eo_to_smt q) (__eo_to_smt p) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_derives (.clause heq (.eqR .self hp)) hb hq

theorem clausesIT_holds_subsumed_chain_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (hp : StepChain r b p)
    (himp : SmtTerm.imp (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_holds_subsumed_imp (hp.derives (Rf := Rf) (typed := typed) (X := X)) himp hb hq

theorem clausesIT_holds_subsumed_chain_eq {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (hp : StepChain r b p)
    (heq : SmtTerm.eq (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_holds_subsumed_eq (hp.derives (Rf := Rf) (typed := typed) (X := X)) heq hb hq

theorem clausesIT_holds_subsumed_chain_eq_symm {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (hp : StepChain r b p)
    (heq : SmtTerm.eq (__eo_to_smt q) (__eo_to_smt p) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_holds_subsumed_eq_symm (hp.derives (Rf := Rf) (typed := typed) (X := X)) heq hb hq

theorem clausesIT_holds_subsumed_unit_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (himp : SmtTerm.imp (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hp : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt q, false)] (__eo_to_smt p, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp]
    exact unitFact_of_derives hb hq (.impT (.clause himp) hp) (.base (by simp)))

theorem clausesIT_holds_subsumed_unit_eq {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (heq : SmtTerm.eq (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hp : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt q, false)] (__eo_to_smt p, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp]
    exact unitFact_of_derives hb hq (.eqT_L (.clause heq) hp) (.base (by simp)))

theorem clausesIT_holds_subsumed_unit_eq_symm {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term}
    (heq : SmtTerm.eq (__eo_to_smt q) (__eo_to_smt p) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hp : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt q, false)] (__eo_to_smt p, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp]
    exact unitFact_of_derives hb hq (.eqT_R (.clause heq) hp) (.base (by simp)))

end Inox.Rules.Coverage
