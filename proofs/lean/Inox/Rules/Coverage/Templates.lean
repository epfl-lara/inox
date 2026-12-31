/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Instance
public import Inox.Rules.Coverage.Decreases
public import Inox.Rules.Coverage.Holds
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Converse acceptance for `Unfold` of capture, quotient, and ground-call value templates

This module extends [`Instance.lean`](Instance.lean), [`Decreases.lean`](Decreases.lean), and
[`Holds.lean`](Holds.lean) to the three template families unfolded by `Rule.Unfold`:

1. **Capture templates** (`TypeTemplates.CaptureTemplate`, `TypeTemplates.scala`):
   - `ClauseTag("capture", "holds")` (`(=> b p)` from `mkTypeClauses` with `CaptureGenerator`,
     where `storeType` produces `true` for function and non-function typings): accepted by
     `clausesIT` when `p = true`, and by `coveredITX` via `Role.holds` whenever `Lits` reduces
     `subst2 σ p` to `true` (including conjunctions `and p1 p2`).
   - Function-order clauses (`Rule.Decreases(b, (< (order f) (order c)), None)`): accepted by
     `clausesIT` via `clausesIT_decreases_plain_derives`, `clausesIT_decreases_plain_uderives`, or
     `clausesIT_decreases_of_mem`, and by `coveredITX` via `Role.holds` when `Lits` reduces the
     order inequality to `true`.
   - Non-function nested `typeBlockers` produce further `CaptureTemplate` unfoldings (or no
     clauses), and `CaptureTemplate` has `failure = None` so it emits no `Unreachable` clauses.

2. **Quotient templates** (`QuotientTemplates.scala`):
   - `QuotientReadTemplate(tpe, built)`: body `(= v r)` (when `built = true`) or `(= v q)` (when
     `built = false`), accepted via `Role.definitionGuarded` (`coveredITX_definition`),
     `Role.definitionRed`, or `clausesIT`; when `built = false`, also emits `mkClauses1` under
     `FreeGenerator` (`ClauseTag("typing", "holds")` and `quotientInvariant` `(=> b (= q abs))`),
     accepted via `Role.holds` / `coveredITX_definition` / `Role.definitionRed`.
   - `QuotientPairTemplate(tpe)`: body `(= (= a1 a2) (eqv (rep a1) (rep a2)))`, emitted with
     `relatingQuotients = true`, accepted via `coveredITX_definition`, `Role.definitionRed`, or
     `Role.holds`.
   - `QuotientHalfTemplate(tpe, equal)` and `QuotientPointTemplate(tpe)`: conditional bodies
     `(ite c equiv true)` / `(ite c true (not equiv))` (and `(ite c at true)` for point
     instantiations), whose `then`/`else` definitions reduce via `red_ite_true`, `red_ite_false`,
     and `red_true` to their respective branches (`Role.definitionRed`), and whose root clause
     `(=> b e)` is accepted via `Role.holds`.
   - `QuotientTieTemplate(tpe)`: body `(and (= z a) (ite (= z r) true equiv))`, emitted with
     `plainQuotientEqualities = true`, whose `then`/`else` definitions reduce via `red_ite_true` /
     `red_ite_false`, whose conjunction reduces via `red_and_true_left`, and whose definition and
     root clauses are accepted via `coveredITX_definition`, `Role.definitionRed`, and `Role.holds`.

3. **Ground-call value templates** (`FunctionTemplates.valueTemplate`, `FunctionTemplates.scala`):
   - Top-level equation `(=> b (= (f args) p))`: accepted directly by `verifyS` / `srcClauseB` via
     `eqInstS` (`startedCall_of_start` or `startedCall_of_reaches`) when the call is a started
     call in `semStarts (startsI r) (instSubst r defs)` and `p` matches a defining equation
     instance (`Inox.eqInstB`), and also via `coveredITX_definition` or `Role.definitionRed` when
     the sides agree after substitution or reduction.
   - Body clauses from `mkExprClauses` on the evaluated expression `value`: accepted by
     `coveredITX_role`, with dedicated corollaries for `failure` (`Role.failure`) and
     `failure-path` (`Role.failurePath`).

## Named gaps

* For `CaptureTemplate`, the `Rule.Decreases(b, (< (order f) (order c)), None)` clause has no
  `unless` literal; well-founded ordering of a function captured by a lambda holds under
  intensional equality (by size), not under extensional equality (where `() => f()` agrees with
  `f` on every input, so `order f < order c` would contradict `order f = order c`). When the
  clause follows from `Derives`/`DerivesG`/`StepChain`/`entailedBy` or transitive `Inox.congB`,
  it is accepted by `capture_decreases_*` / `capture_order_eq_*`.
* For `QuotientReadTemplate(tpe, false)`, the `FreeGenerator` typing clauses rely on the typing
  meanings (including `quotientInvariant`, `sortInvariant`, and recursive `storeType` typings,
  sharing the `type-adttype guarded` gap of `Instance.lean`).
* For `QuotientPairTemplate`, the equivalence `(= (= a1 a2) (eqv (rep a1) (rep a2)))` is accepted
  when derivable via `red`, live transitive `Inox.congB` (including `quotientPair_eq_trans_defs_coveredITX`),
  `setSplit`, `clash`, or `clausesIT`; it is not generally derivable from `red` alone.
* For `QuotientHalfTemplate` / `QuotientPointTemplate` / `QuotientTieTemplate`, equivalences
  whose bodies quantify (`equivalenceOf`) inherit the quantifier-instance gaps of `Instance.lean`,
  `Axiom.lean`, and `Counterexample.lean`.
* For `valueTemplate`, `eqInstS` checks a single step of the defining equation (`eqInstB`) at a
  started or reached call; `RedEqChain`, `BoolEqChain`, `DerivesG`, and transitive `Inox.congB`
  cover multi-step reduction, Boolean, guarded, and equality chains, while arbitrary multi-step
  `evaluator.eval` beyond those remains unproved.
* As in `Instance.lean`, `GapUnknown`, `GapSubstStable`, Boolean typing premises
  `__smtx_typeof _ = .Bool`, and `Lits` guard premises remain explicit hypotheses.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Sources

/-! ## General helpers for `subst2`, `verifyS`, `eqInstS`, and `coveredITX` -/

theorem subst2_boolean (σ : List (native_String × SmtType × SmtTerm)) (b : Bool) :
    subst2 σ (.Boolean b) = .Boolean b := rfl

theorem subst2_not (σ : List (native_String × SmtType × SmtTerm)) (x : SmtTerm) :
    subst2 σ (.not x) = .not (subst2 σ x) := rfl

theorem subst2_and (σ : List (native_String × SmtType × SmtTerm)) (x y : SmtTerm) :
    subst2 σ (.and x y) = .and (subst2 σ x) (subst2 σ y) := rfl

theorem subst2_ite (σ : List (native_String × SmtType × SmtTerm)) (c a b : SmtTerm) :
    subst2 σ (.ite c a b) = .ite (subst2 σ c) (subst2 σ a) (subst2 σ b) := rfl

theorem coveredITX_of_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c : Term} (h : Inox.Rules.clausesIT r Rf typed X c = true) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  simp only [Inox.Rules.coveredITX, h, Bool.or_true]

theorem verifyS_eqInstS {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {lhs rhs : SmtTerm}
    (h : eqInstS eqs starts K (.eq lhs rhs) = true) :
    verifyS eqs starts K (.eq lhs rhs) = true := by
  rw [verifyS_eq]
  simp only [h, Bool.or_true, Bool.true_or]

theorem verifyS_congEq {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {φ : SmtTerm} (hφ : ∀ a b, φ ≠ .imp a b)
    (h : Inox.congEq K φ = true) :
    verifyS eqs starts K φ = true := by
  rw [verifyS_eq]
  split
  · next a b => exact absurd rfl (hφ a b)
  · simp only [h, Bool.or_true, Bool.true_or]

theorem verifyS_setSplit {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {φ : SmtTerm} (hφ : ∀ a b, φ ≠ .imp a b)
    (h : Inox.setSplit K φ = true) :
    verifyS eqs starts K φ = true := by
  rw [verifyS_eq]
  split
  · next a b => exact absurd rfl (hφ a b)
  · simp only [h, Bool.or_true, Bool.true_or]

theorem startedCall_of_start {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {st c : SmtTerm}
    (hmem : (st, c) ∈ starts) (hk : Inox.known K st = some true) :
    startedCall eqs starts K c = true := by
  unfold startedCall
  refine List.any_eq_true.mpr ⟨(st, c), hmem, ?_⟩
  simp [hk]

theorem startedCall_of_reaches {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {st c c0 : SmtTerm}
    (hmem : (st, c0) ∈ starts) (hk : Inox.known K st = some true)
    (hreach : reachesBody eqs K c c0 = true) :
    startedCall eqs starts K c = true := by
  unfold startedCall
  refine List.any_eq_true.mpr ⟨(st, c0), hmem, ?_⟩
  simp [hk, hreach]

theorem eqInstS_of_start {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {st lhs rhs : SmtTerm} {e : Equation}
    (hstart : (st, lhs) ∈ starts) (hk : Inox.known K st = some true)
    (he : e ∈ eqs)
    (hinst : Inox.eqInstB e (.eq lhs rhs) (Inox.smtArgs lhs) = true)
    (hhead : smtHead (lhsOf e) = smtHead lhs) :
    eqInstS eqs starts K (.eq lhs rhs) = true := by
  unfold eqInstS
  simp only [Bool.and_eq_true]
  refine ⟨startedCall_of_start hstart hk, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩
  simp [hinst, hhead]

theorem eqInstS_of_reaches {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {st c0 lhs rhs : SmtTerm} {e : Equation}
    (hstart : (st, c0) ∈ starts) (hk : Inox.known K st = some true)
    (hreach : reachesBody eqs K lhs c0 = true)
    (he : e ∈ eqs)
    (hinst : Inox.eqInstB e (.eq lhs rhs) (Inox.smtArgs lhs) = true)
    (hhead : smtHead (lhsOf e) = smtHead lhs) :
    eqInstS eqs starts K (.eq lhs rhs) = true := by
  unfold eqInstS
  simp only [Bool.and_eq_true]
  refine ⟨startedCall_of_reaches hstart hk hreach, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩
  simp [hinst, hhead]

theorem verifyS_imp_eqInstS {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {b lhs rhs : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (he : __smtx_typeof (.eq lhs rhs) = .Bool)
    (h : Lits K b (fun K' => eqInstS eqs starts K' (.eq lhs rhs) = true)) :
    verifyS eqs starts K (.imp b (.eq lhs rhs)) = true :=
  verifyS_imp hb he fun l hl hf => verifyS_eqInstS (h l hl hf)

theorem coveredITX_imp_eqInstS {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hinst : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      eqInstS (funEqs r)
        ((semStarts (Inox.Rules.startsI r) (instSubst r defs)).map
          fun q => (subst2 (instSubst r defs) q.1, subst2 (instSubst r defs) q.2))
        K' (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_srcClause hi hc (by
    simp only [srcClauseB, hb, Bool.true_and]
    rw [hcl, subst2_imp, subst2_eq]
    exact verifyS_imp_eqInstS hbt het hinst)

theorem coveredITX_definitionRed {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b x y : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq x y))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) x) (subst2 (instSubst r defs) y)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [.eq (subst2 (instSubst r defs) x) (subst2 (instSubst r defs) y)] ∧
        red K' (subst2 (instSubst r defs) x) = red K' (subst2 (instSubst r defs) y))) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq]
  exact .definitionRed hbt het hred

theorem coveredITX_holds {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b m : SmtTerm} (hcl : __eo_to_smt c = .imp b m)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hmt : __smtx_typeof (subst2 (instSubst r defs) m) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) m ≠ .imp a q)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      red K' (subst2 (instSubst r defs) m) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp]
  exact .holds hbt hmt hnimp hred

/-! ## Reduction helpers for conditional and conjunctive template bodies -/

theorem red_ite_true_branch_true {K : List (SmtTerm × Bool)} {c b : SmtTerm}
    (hu : Inox.known K (.ite c (.Boolean true) b) = none)
    (hc : red K c = .Boolean true)
    (ht : Inox.known K (.Boolean true) ≠ some false) :
    red K (.ite c (.Boolean true) b) = .Boolean true := by
  rw [red_ite_true hu hc]
  exact red_true ht

theorem red_ite_false_branch_true {K : List (SmtTerm × Bool)} {c a : SmtTerm}
    (hu : Inox.known K (.ite c a (.Boolean true)) = none)
    (hc : red K c = .Boolean false)
    (ht : Inox.known K (.Boolean true) ≠ some false) :
    red K (.ite c a (.Boolean true)) = .Boolean true := by
  rw [red_ite_false hu hc]
  exact red_true ht

theorem red_and_both_true {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.and x y) = none)
    (hx : red K x = .Boolean true) (hy : red K y = .Boolean true) :
    red K (.and x y) = .Boolean true := by
  have hty : __smtx_typeof (red K y) = .Bool := by rw [hy]; rfl
  rw [red_and_true_left hu hx hty, hy]

/-! ## Capture templates (`TypeTemplates.CaptureTemplate`) -/

/-- `clausesIT` accepts the trivial `ClauseTag("capture", "holds")` clause `(=> b true)` emitted
by `CaptureTemplate` when `mkTypeClauses` reduces to `true`. -/
theorem capture_holds_true_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b : Term}
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (.Boolean true)) = true :=
  clausesIT_holds_true hb

/-- The trivial `ClauseTag("capture", "holds")` clause `(=> b true)` satisfies `Role.holds` once
the meanings are in place, provided `true` is not known false under any live guard leaf. -/
theorem capture_holds_true_role {K : List (SmtTerm × Bool)} {b : SmtTerm}
    (hbt : __smtx_typeof b = .Bool)
    (ht : Lits K b (fun K' => Inox.known K' (.Boolean true) ≠ some false)) :
    Role K (.imp b (.Boolean true)) :=
  .holds hbt rfl (fun _ _ h => by cases h) (fun l hl hf => red_true (ht l hl hf))

/-- `coveredITX` accepts the `ClauseTag("capture", "holds")` clause `(=> b true)` of a
`CaptureTemplate` instance via `Role.holds`. -/
theorem capture_holds_true_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b : SmtTerm} (hcl : __eo_to_smt c = .imp b (.Boolean true))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (ht : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.known K' (.Boolean true) ≠ some false)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt rfl (fun _ _ h => by cases h)
    (fun l hl hf => red_true (ht l hl hf))

/-- `coveredITX` accepts a conjunctive `ClauseTag("capture", "holds")` clause `(=> b (and p1 p2))`
(for tuples or multi-field ADTs) via `Role.holds` when both conjuncts reduce to `true`. -/
theorem capture_holds_and_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b p1 p2 : SmtTerm} (hcl : __eo_to_smt c = .imp b (.and p1 p2))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hpt : __smtx_typeof (.and (subst2 (instSubst r defs) p1) (subst2 (instSubst r defs) p2)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.known K' (.and (subst2 (instSubst r defs) p1) (subst2 (instSubst r defs) p2)) = none ∧
        red K' (subst2 (instSubst r defs) p1) = .Boolean true ∧
        red K' (subst2 (instSubst r defs) p2) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt hpt (fun _ _ h => by cases h) (fun l hl hf => by
    obtain ⟨hu, h1, h2⟩ := hred l hl hf
    exact red_and_both_true hu h1 h2)

/-- General `ClauseTag("capture", "holds")` acceptance for `(=> b p)` via `Role.holds`. -/
theorem capture_holds_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b p : SmtTerm} (hcl : __eo_to_smt c = .imp b p)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hpt : __smtx_typeof (subst2 (instSubst r defs) p) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) p ≠ .imp a q)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      red K' (subst2 (instSubst r defs) p) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt hpt hnimp hred

/-- `clausesIT` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause `(=> b d)`
(ordering a captured function before its container lambda) when `d` is derived from `b`. -/
theorem capture_decreases_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt d))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_derives h hb hd

/-- `clausesIT` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause `(=> b d)` via
unit propagation from `b` true and `d` false. -/
theorem capture_decreases_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hd : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt d, false)] (__eo_to_smt d, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hdt : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_uderives hd hb hdt

/-- `clausesIT` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause already present in
`clausesOfIT`. -/
theorem capture_decreases_of_mem {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hm : SmtTerm.imp (__eo_to_smt b) (__eo_to_smt d) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_of_mem hm hb hd

/-- `coveredITX` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause via `Role.holds`
when the substituted order inequality reduces to `true` under every live guard leaf. -/
theorem capture_decreases_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b d : SmtTerm} (hcl : __eo_to_smt c = .imp b d)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hdt : __smtx_typeof (subst2 (instSubst r defs) d) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) d ≠ .imp a q)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      red K' (subst2 (instSubst r defs) d) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt hdt hnimp hred

/-! ## Quotient templates (`QuotientTemplates.scala`) -/

/-! ### `QuotientReadTemplate(tpe, built)` -/

/-- `coveredITX` accepts the `QuotientReadTemplate` equality clause `(=> b (= v rhs))`
(where `rhs` is `r` for `built = true` and `q` for `built = false`) when `rhs` is the meaning of
the constant `v` and the meanings are stable at `rhs`. -/
theorem quotientRead_eq_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b : SmtTerm} {s : native_String} {T : SmtType} {rhs : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.UConst s T) rhs))
    (hv : substConst (instSubst r defs) s T = rhs)
    (hst : GapSubstStable (instSubst r defs) rhs)
    (hbool : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool ∧
      __smtx_typeof (.eq (substSmt (instSubst r defs) rhs) (substSmt (instSubst r defs) rhs)) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definition hi hc hb hcl hv hst hbool

/-- `coveredITX` accepts the `QuotientReadTemplate` equality clause `(=> b (= v rhs))` via
`Role.definitionRed` when both sides reduce to the same term under every live guard leaf. -/
theorem quotientRead_eq_red_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b v rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq v rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) v) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [.eq (subst2 (instSubst r defs) v) (subst2 (instSubst r defs) rhs)] ∧
        red K' (subst2 (instSubst r defs) v) = red K' (subst2 (instSubst r defs) rhs))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definitionRed hi hc hb hcl hbt het hred

/-- `clausesIT` accepts a `QuotientReadTemplate` equality clause `(=> b (= v rhs))` when
`(= v rhs)` is derived from `b` in `clausesOfIT`. -/
theorem quotientRead_eq_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b v rhs : Term}
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b)
      (__eo_to_smt (Inox.Extend.mkEq v rhs)))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq v rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq v rhs)) = true :=
  clausesIT_of_derives h hb he

/-- `coveredITX` accepts the `ClauseTag("typing", "holds")` clause `(=> b p)` emitted by
`QuotientReadTemplate(tpe, false)` from `mkClauses1(b, tpe, q)(using FreeGenerator)`. -/
theorem quotientRead_free_typing_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b p : SmtTerm} (hcl : __eo_to_smt c = .imp b p)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hpt : __smtx_typeof (subst2 (instSubst r defs) p) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) p ≠ .imp a q)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      red K' (subst2 (instSubst r defs) p) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt hpt hnimp hred

/-- `coveredITX` accepts the `quotientInvariant` definition `(=> b (= q abs))` emitted inside
`QuotientReadTemplate(tpe, false)` when `abs` is the meaning of `q`. -/
theorem quotientRead_invariant_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b : SmtTerm} {s : native_String} {T : SmtType} {abs : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.UConst s T) abs))
    (hv : substConst (instSubst r defs) s T = abs)
    (hst : GapSubstStable (instSubst r defs) abs)
    (hbool : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool ∧
      __smtx_typeof (.eq (substSmt (instSubst r defs) abs) (substSmt (instSubst r defs) abs)) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definition hi hc hb hcl hv hst hbool

/-! ### `QuotientPairTemplate(tpe)` -/

/-- `coveredITX` accepts a `QuotientPairTemplate` definition `(=> b (= eqSym rhs))` when `rhs`
is the meaning of `eqSym`. -/
theorem quotientPair_eq_self_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b : SmtTerm} {s : native_String} {T : SmtType} {rhs : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.UConst s T) rhs))
    (hv : substConst (instSubst r defs) s T = rhs)
    (hst : GapSubstStable (instSubst r defs) rhs)
    (hbool : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool ∧
      __smtx_typeof (.eq (substSmt (instSubst r defs) rhs) (substSmt (instSubst r defs) rhs)) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definition hi hc hb hcl hv hst hbool

/-- `coveredITX` accepts the `QuotientPairTemplate` root clause
`(=> b (= (= a1 a2) (eqv (rep a1) (rep a2))))` (or its named form) via `Role.definitionRed` when
both sides reduce to the same term under every live guard leaf. -/
theorem quotientPair_eq_red_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)] ∧
        red K' (subst2 (instSubst r defs) lhs) = red K' (subst2 (instSubst r defs) rhs))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definitionRed hi hc hb hcl hbt het hred

/-- `coveredITX` accepts a `QuotientPairTemplate` clause `(=> b (= lhs rhs))` via `Role.holds`
when the substituted equality itself reduces to `true` under every live guard leaf. -/
theorem quotientPair_holds_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      red K' (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt het (fun _ _ h => by cases h) hred

/-! ### `QuotientHalfTemplate(tpe, equal)` and `QuotientPointTemplate(tpe)` -/

/-- `then` branch of `QuotientHalfTemplate(tpe, true)` (and `QuotientPointTemplate(tpe)`):
under `b1`, where `c` reduces to `true`, `(ite c equiv true)` reduces to `equiv`. -/
theorem quotientHalf_true_then_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b1 cond equiv : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b1 (.eq (.UConst s T) equiv))
    (hv : substConst (instSubst r defs) s T = .ite cond equiv (.Boolean true))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b1) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite cond equiv (.Boolean true)))
      (subst2 (instSubst r defs) equiv)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b1) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite cond equiv (.Boolean true)))
          (subst2 (instSubst r defs) equiv),
        .ite (substSmt (instSubst r defs) cond)
          (substSmt (instSubst r defs) equiv) (.Boolean true)] ∧
      red K' (substSmt (instSubst r defs) cond) = .Boolean true ∧
      red K' (substSmt (instSubst r defs) equiv) = red K' (subst2 (instSubst r defs) equiv))) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq]
  have heq : subst2 (instSubst r defs) (.UConst s T) =
      substSmt (instSubst r defs) (.ite cond equiv (.Boolean true)) := by
    change substSmt (instSubst r defs) (substConst (instSubst r defs) s T) = _
    rw [hv]
  rw [heq]
  refine .definitionRed hbt het fun l hl hf => ?_
  obtain ⟨hu, hcond, hev⟩ := hred l hl hf
  refine ⟨fun t ht => by
    rw [List.mem_singleton.mp ht]
    exact hu _ (by simp), ?_⟩
  have hite : substSmt (instSubst r defs) (.ite cond equiv (.Boolean true)) =
      .ite (substSmt (instSubst r defs) cond) (substSmt (instSubst r defs) equiv) (.Boolean true) := rfl
  rw [hite]
  have hu2 : Inox.known (under r.baseLits l)
      (.ite (substSmt (instSubst r defs) cond) (substSmt (instSubst r defs) equiv) (.Boolean true)) = none :=
    hu _ (by simp)
  rw [red_ite_true hu2 hcond, hev]

/-- `else` branch of `QuotientHalfTemplate(tpe, true)` (and `QuotientPointTemplate(tpe)`):
under `b2`, where `c` reduces to `false`, `(ite c equiv true)` reduces to `true`. -/
theorem quotientHalf_true_else_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b2 cond equiv : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b2 (.eq (.UConst s T) (.Boolean true)))
    (hv : substConst (instSubst r defs) s T = .ite cond equiv (.Boolean true))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b2) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite cond equiv (.Boolean true)))
      (.Boolean true)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b2) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite cond equiv (.Boolean true))) (.Boolean true),
        .ite (substSmt (instSubst r defs) cond)
          (substSmt (instSubst r defs) equiv) (.Boolean true)] ∧
      red K' (substSmt (instSubst r defs) cond) = .Boolean false ∧
      Inox.known K' (.Boolean true) ≠ some false)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq, subst2_boolean]
  have heq : subst2 (instSubst r defs) (.UConst s T) =
      substSmt (instSubst r defs) (.ite cond equiv (.Boolean true)) := by
    change substSmt (instSubst r defs) (substConst (instSubst r defs) s T) = _
    rw [hv]
  rw [heq]
  refine .definitionRed hbt het fun l hl hf => ?_
  obtain ⟨hu, hcond, ht⟩ := hred l hl hf
  refine ⟨fun t ht' => by
    rw [List.mem_singleton.mp ht']
    exact hu _ (by simp), ?_⟩
  have hite : substSmt (instSubst r defs) (.ite cond equiv (.Boolean true)) =
      .ite (substSmt (instSubst r defs) cond) (substSmt (instSubst r defs) equiv) (.Boolean true) := rfl
  rw [hite]
  have hu2 : Inox.known (under r.baseLits l)
      (.ite (substSmt (instSubst r defs) cond) (substSmt (instSubst r defs) equiv) (.Boolean true)) = none :=
    hu _ (by simp)
  rw [red_ite_false_branch_true hu2 hcond ht, red_true ht]

/-- `then` branch of `QuotientHalfTemplate(tpe, false)`: under `b1`, where `c` reduces to `true`,
`(ite c true (not equiv))` reduces to `true`. -/
theorem quotientHalf_false_then_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b1 cond equiv : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b1 (.eq (.UConst s T) (.Boolean true)))
    (hv : substConst (instSubst r defs) s T = .ite cond (.Boolean true) (.not equiv))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b1) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv)))
      (.Boolean true)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b1) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv))) (.Boolean true),
        .ite (substSmt (instSubst r defs) cond)
          (.Boolean true) (.not (substSmt (instSubst r defs) equiv))] ∧
      red K' (substSmt (instSubst r defs) cond) = .Boolean true ∧
      Inox.known K' (.Boolean true) ≠ some false)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq, subst2_boolean]
  have heq : subst2 (instSubst r defs) (.UConst s T) =
      substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv)) := by
    change substSmt (instSubst r defs) (substConst (instSubst r defs) s T) = _
    rw [hv]
  rw [heq]
  refine .definitionRed hbt het fun l hl hf => ?_
  obtain ⟨hu, hcond, ht⟩ := hred l hl hf
  refine ⟨fun t ht' => by
    rw [List.mem_singleton.mp ht']
    exact hu _ (by simp), ?_⟩
  have hite : substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv)) =
      .ite (substSmt (instSubst r defs) cond) (.Boolean true)
        (.not (substSmt (instSubst r defs) equiv)) := rfl
  rw [hite]
  have hu2 : Inox.known (under r.baseLits l)
      (.ite (substSmt (instSubst r defs) cond) (.Boolean true)
        (.not (substSmt (instSubst r defs) equiv))) = none :=
    hu _ (by simp)
  rw [red_ite_true_branch_true hu2 hcond ht, red_true ht]

/-- `else` branch of `QuotientHalfTemplate(tpe, false)`: under `b2`, where `c` reduces to `false`,
`(ite c true (not equiv))` reduces to `(not equiv)`. -/
theorem quotientHalf_false_else_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b2 cond equiv : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b2 (.eq (.UConst s T) (.not equiv)))
    (hv : substConst (instSubst r defs) s T = .ite cond (.Boolean true) (.not equiv))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b2) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv)))
      (.not (subst2 (instSubst r defs) equiv))) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b2) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv)))
          (.not (subst2 (instSubst r defs) equiv)),
        .ite (substSmt (instSubst r defs) cond)
          (.Boolean true) (.not (substSmt (instSubst r defs) equiv))] ∧
      red K' (substSmt (instSubst r defs) cond) = .Boolean false ∧
      red K' (.not (substSmt (instSubst r defs) equiv)) =
        red K' (.not (subst2 (instSubst r defs) equiv)))) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq, subst2_not]
  have heq : subst2 (instSubst r defs) (.UConst s T) =
      substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv)) := by
    change substSmt (instSubst r defs) (substConst (instSubst r defs) s T) = _
    rw [hv]
  rw [heq]
  refine .definitionRed hbt het fun l hl hf => ?_
  obtain ⟨hu, hcond, hev⟩ := hred l hl hf
  refine ⟨fun t ht => by
    rw [List.mem_singleton.mp ht]
    exact hu _ (by simp), ?_⟩
  have hite : substSmt (instSubst r defs) (.ite cond (.Boolean true) (.not equiv)) =
      .ite (substSmt (instSubst r defs) cond) (.Boolean true)
        (.not (substSmt (instSubst r defs) equiv)) := rfl
  rw [hite]
  have hu2 : Inox.known (under r.baseLits l)
      (.ite (substSmt (instSubst r defs) cond) (.Boolean true)
        (.not (substSmt (instSubst r defs) equiv))) = none :=
    hu _ (by simp)
  rw [red_ite_false hu2 hcond, hev]

/-- Root `ClauseTag("root", "holds")` clause `(=> b e)` of `QuotientHalfTemplate` /
`QuotientPointTemplate` / `QuotientTieTemplate`, accepted via `Role.holds`. -/
theorem quotientHalf_root_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b e : SmtTerm} (hcl : __eo_to_smt c = .imp b e)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (subst2 (instSubst r defs) e) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) e ≠ .imp a q)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      red K' (subst2 (instSubst r defs) e) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt het hnimp hred

/-! ### `QuotientTieTemplate(tpe)` -/

/-- `then` branch of the conditional in `QuotientTieTemplate`: under `b1`, where `(= z r)`
reduces to `true`, `(ite (= z r) true equiv)` reduces to `true`. -/
theorem quotientTie_then_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b1 z rep equiv : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b1 (.eq (.UConst s T) (.Boolean true)))
    (hv : substConst (instSubst r defs) s T = .ite (.eq z rep) (.Boolean true) equiv)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b1) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv))
      (.Boolean true)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b1) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv)) (.Boolean true),
        .ite (substSmt (instSubst r defs) (.eq z rep))
          (.Boolean true) (substSmt (instSubst r defs) equiv)] ∧
      red K' (substSmt (instSubst r defs) (.eq z rep)) = .Boolean true ∧
      Inox.known K' (.Boolean true) ≠ some false)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq, subst2_boolean]
  have heq : subst2 (instSubst r defs) (.UConst s T) =
      substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv) := by
    change substSmt (instSubst r defs) (substConst (instSubst r defs) s T) = _
    rw [hv]
  rw [heq]
  refine .definitionRed hbt het fun l hl hf => ?_
  obtain ⟨hu, hcond, ht⟩ := hred l hl hf
  refine ⟨fun t ht' => by
    rw [List.mem_singleton.mp ht']
    exact hu _ (by simp), ?_⟩
  have hite : substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv) =
      .ite (substSmt (instSubst r defs) (.eq z rep)) (.Boolean true)
        (substSmt (instSubst r defs) equiv) := rfl
  rw [hite]
  have hu2 : Inox.known (under r.baseLits l)
      (.ite (substSmt (instSubst r defs) (.eq z rep)) (.Boolean true)
        (substSmt (instSubst r defs) equiv)) = none :=
    hu _ (by simp)
  rw [red_ite_true_branch_true hu2 hcond ht, red_true ht]

/-- `else` branch of the conditional in `QuotientTieTemplate`: under `b2`, where `(= z r)`
reduces to `false`, `(ite (= z r) true equiv)` reduces to `equiv`. -/
theorem quotientTie_else_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b2 z rep equiv : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b2 (.eq (.UConst s T) equiv))
    (hv : substConst (instSubst r defs) s T = .ite (.eq z rep) (.Boolean true) equiv)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b2) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv))
      (subst2 (instSubst r defs) equiv)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b2) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv))
          (subst2 (instSubst r defs) equiv),
        .ite (substSmt (instSubst r defs) (.eq z rep))
          (.Boolean true) (substSmt (instSubst r defs) equiv)] ∧
      red K' (substSmt (instSubst r defs) (.eq z rep)) = .Boolean false ∧
      red K' (substSmt (instSubst r defs) equiv) = red K' (subst2 (instSubst r defs) equiv))) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq]
  have heq : subst2 (instSubst r defs) (.UConst s T) =
      substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv) := by
    change substSmt (instSubst r defs) (substConst (instSubst r defs) s T) = _
    rw [hv]
  rw [heq]
  refine .definitionRed hbt het fun l hl hf => ?_
  obtain ⟨hu, hcond, hev⟩ := hred l hl hf
  refine ⟨fun t ht => by
    rw [List.mem_singleton.mp ht]
    exact hu _ (by simp), ?_⟩
  have hite : substSmt (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv) =
      .ite (substSmt (instSubst r defs) (.eq z rep)) (.Boolean true)
        (substSmt (instSubst r defs) equiv) := rfl
  rw [hite]
  have hu2 : Inox.known (under r.baseLits l)
      (.ite (substSmt (instSubst r defs) (.eq z rep)) (.Boolean true)
        (substSmt (instSubst r defs) equiv)) = none :=
    hu _ (by simp)
  rw [red_ite_false hu2 hcond, hev]

/-- Conjunction definition `(=> b (= e (and eqza e2)))` in `QuotientTieTemplate`, accepted via
`coveredITX_definition`. -/
theorem quotientTie_def_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b eqza e2 : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b (.eq (.UConst s T) (.and eqza e2)))
    (hv : substConst (instSubst r defs) s T = .and eqza e2)
    (hst : GapSubstStable (instSubst r defs) (.and eqza e2))
    (hbool : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool ∧
      __smtx_typeof (.eq (substSmt (instSubst r defs) (.and eqza e2))
        (substSmt (instSubst r defs) (.and eqza e2))) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definition hi hc hb hcl hv hst hbool

/-- `coveredITX` accepts the `QuotientTieTemplate` body `(and (= z a) (ite (= z r) true equiv))`
under `b` when `(= z a)` reduces to `true` and either `(= z r)` reduces to `true` or `(= z r)`
reduces to `false` and `equiv` reduces to `true`. -/
theorem quotientTie_body_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b z a rep equiv : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.and (.eq z a) (.ite (.eq z rep) (.Boolean true) equiv)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hpt : __smtx_typeof (.and
      (subst2 (instSubst r defs) (.eq z a))
      (subst2 (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv))) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [
        .and (subst2 (instSubst r defs) (.eq z a))
          (subst2 (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv)),
        subst2 (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv)] ∧
      red K' (subst2 (instSubst r defs) (.eq z a)) = .Boolean true ∧
      ((red K' (subst2 (instSubst r defs) (.eq z rep)) = .Boolean true ∧
          Inox.known K' (.Boolean true) ≠ some false) ∨
        (red K' (subst2 (instSubst r defs) (.eq z rep)) = .Boolean false ∧
          red K' (subst2 (instSubst r defs) equiv) = .Boolean true)))) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_holds hi hc hb hcl hbt hpt (fun _ _ h => by cases h) fun l hl hf => ?_
  obtain ⟨hu, hza, hbranch⟩ := hred l hl hf
  have hite : red (under r.baseLits l)
      (subst2 (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv)) = .Boolean true := by
    rw [subst2_ite, subst2_boolean]
    have hu2 : Inox.known (under r.baseLits l)
        (.ite (subst2 (instSubst r defs) (.eq z rep)) (.Boolean true)
          (subst2 (instSubst r defs) equiv)) = none := by
      simpa only [subst2_ite, subst2_boolean] using
        hu _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rcases hbranch with ⟨htrue, ht⟩ | ⟨hfalse, hev⟩
    · exact red_ite_true_branch_true hu2 htrue ht
    · rw [red_ite_false hu2 hfalse, hev]
  exact red_and_both_true (hu _ (List.mem_cons_self)) hza hite

/-! ## Ground-call value templates (`FunctionTemplates.valueTemplate`) -/

/-- `coveredITX` accepts the top-level equation `(=> b (= (f args) p))` of a `valueTemplate`
unfolding directly via `eqInstS` when the substituted call is a started call in `semStarts` (after
applying `subst2`) and the equation is a single-step instance of a defining equation in
`funEqs r`. -/
theorem valueTemplate_eqInst_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs st c0 : SmtTerm} {e : Equation}
    (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hstart : (st, c0) ∈ semStarts (Inox.Rules.startsI r) (instSubst r defs))
    (hc0 : subst2 (instSubst r defs) c0 = subst2 (instSubst r defs) lhs)
    (he : e ∈ funEqs r)
    (hinst : Inox.eqInstB e
      (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs))
      (Inox.smtArgs (subst2 (instSubst r defs) lhs)) = true)
    (hhead : smtHead (lhsOf e) = smtHead (subst2 (instSubst r defs) lhs))
    (hk : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.known K' (subst2 (instSubst r defs) st) = some true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_eqInstS hi hc hb hcl hbt het fun l hl hf =>
    have hmem : (subst2 (instSubst r defs) st, subst2 (instSubst r defs) lhs) ∈
        (semStarts (Inox.Rules.startsI r) (instSubst r defs)).map
          (fun q => (subst2 (instSubst r defs) q.1, subst2 (instSubst r defs) q.2)) :=
      List.mem_map.mpr ⟨(st, c0), hstart, by simp [hc0]⟩
    eqInstS_of_start hmem (hk l hl hf) he hinst hhead

/-- `coveredITX` accepts an equation `(=> b (= lhs rhs))` for a call reached inside the body of a
started call in a `valueTemplate` unfolding via `reachesBody` and `eqInstS`. -/
theorem valueTemplate_eqInst_reaches_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs st c0 : SmtTerm} {e : Equation}
    (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hstart : (st, c0) ∈ semStarts (Inox.Rules.startsI r) (instSubst r defs))
    (he : e ∈ funEqs r)
    (hinst : Inox.eqInstB e
      (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs))
      (Inox.smtArgs (subst2 (instSubst r defs) lhs)) = true)
    (hhead : smtHead (lhsOf e) = smtHead (subst2 (instSubst r defs) lhs))
    (hk : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.known K' (subst2 (instSubst r defs) st) = some true ∧
        reachesBody (funEqs r) K' (subst2 (instSubst r defs) lhs)
          (subst2 (instSubst r defs) c0) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_eqInstS hi hc hb hcl hbt het fun l hl hf =>
    have hmem : (subst2 (instSubst r defs) st, subst2 (instSubst r defs) c0) ∈
        (semStarts (Inox.Rules.startsI r) (instSubst r defs)).map
          (fun q => (subst2 (instSubst r defs) q.1, subst2 (instSubst r defs) q.2)) :=
      List.mem_map.mpr ⟨(st, c0), hstart, rfl⟩
    eqInstS_of_reaches hmem (hk l hl hf).1 (hk l hl hf).2 he hinst hhead

/-- `coveredITX` accepts a `valueTemplate` equation `(=> b (= lhs rhs))` via `Role.definitionRed`
when both sides reduce to the same term under every live guard leaf. -/
theorem valueTemplate_eq_red_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)] ∧
        red K' (subst2 (instSubst r defs) lhs) = red K' (subst2 (instSubst r defs) rhs))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definitionRed hi hc hb hcl hbt het hred

/-- `coveredITX` accepts a `valueTemplate` definition `(=> b (= lhs rhs))` when `rhs` is the
meaning of the constant `lhs` and the meanings are stable at `rhs`. -/
theorem valueTemplate_eq_self_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b : SmtTerm} {s : native_String} {T : SmtType} {rhs : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.UConst s T) rhs))
    (hv : substConst (instSubst r defs) s T = rhs)
    (hst : GapSubstStable (instSubst r defs) rhs)
    (hbool : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool ∧
      __smtx_typeof (.eq (substSmt (instSubst r defs) rhs) (substSmt (instSubst r defs) rhs)) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definition hi hc hb hcl hv hst hbool

/-- `coveredITX` accepts any sub-clause of `mkExprClauses` inside a `valueTemplate` unfolding
whose substitution satisfies `Role`. -/
theorem valueTemplate_body_role_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    (hrole : Role r.baseLits (subst2 (instSubst r defs) (__eo_to_smt c))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_role hi hc hb hrole

/-- `coveredITX` accepts a `failure` clause emitted inside a partial `valueTemplate` unfolding
via `Role.failure`. -/
theorem valueTemplate_failure_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b cond : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.and b (.and (.not cond) (.Boolean true))) (.not cond)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq
      (.and (subst2 (instSubst r defs) b)
        (.and (.not (subst2 (instSubst r defs) cond)) (.Boolean true)))
      (.not (subst2 (instSubst r defs) cond))) = .Bool)
    (hok : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      FailOk K' (subst2 (instSubst r defs) b) (subst2 (instSubst r defs) cond))) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_eq, subst2_and, subst2_and, subst2_not, subst2_boolean]
  exact .failure hbt het hok

/-- `coveredITX` accepts a `failure-path` clause emitted inside a partial `valueTemplate` unfolding
via `Role.failurePath`. -/
theorem valueTemplate_failurePath_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b cond : SmtTerm}
    (hcl : __eo_to_smt c = .imp (.and b (.and (.not cond) (.Boolean true))) b)
    (hpt : __smtx_typeof (.and (subst2 (instSubst r defs) b)
      (.and (.not (subst2 (instSubst r defs) cond)) (.Boolean true))) = .Bool)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hnimp : ∀ x q, subst2 (instSubst r defs) b ≠ .imp x q)
    (hred : Lits r.baseLits
      (.and (subst2 (instSubst r defs) b)
        (.and (.not (subst2 (instSubst r defs) cond)) (.Boolean true)))
      (fun K' => red K' (subst2 (instSubst r defs) b) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_and, subst2_and, subst2_not, subst2_boolean]
  exact .failurePath hpt hbt hnimp hred

/-! ## Closing remaining template gaps -/

/-! ### `verifyS` helpers for `congEq`, `setSplit`, and `clash` -/

theorem verifyS_clash {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {φ : SmtTerm} (hφ : ∀ a b, φ ≠ .imp a b)
    (h : Inox.clash K = true) :
    verifyS eqs starts K φ = true := by
  rw [verifyS_eq]
  split
  · next a b => exact absurd rfl (hφ a b)
  · simp only [h, Bool.or_true]

theorem verifyS_imp_congEq {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {b lhs rhs : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (he : __smtx_typeof (.eq lhs rhs) = .Bool)
    (h : Lits K b (fun K' => Inox.congB K' lhs rhs = true)) :
    verifyS eqs starts K (.imp b (.eq lhs rhs)) = true :=
  verifyS_imp hb he fun l hl hf =>
    verifyS_congEq (fun _ _ e => by cases e) (congEq_of_congB (h l hl hf))

theorem verifyS_imp_setSplit {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {b φ : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hφt : __smtx_typeof φ = .Bool)
    (hφ : ∀ a q, φ ≠ .imp a q)
    (h : Lits K b (fun K' => Inox.setSplit K' φ = true)) :
    verifyS eqs starts K (.imp b φ) = true :=
  verifyS_imp hb hφt fun l hl hf => verifyS_setSplit hφ (h l hl hf)

theorem verifyS_imp_clash {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {b φ : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hφt : __smtx_typeof φ = .Bool)
    (hφ : ∀ a q, φ ≠ .imp a q)
    (h : Lits K b (fun K' => Inox.clash K' = true)) :
    verifyS eqs starts K (.imp b φ) = true :=
  verifyS_imp hb hφt fun l hl hf => verifyS_clash hφ (h l hl hf)

theorem coveredITX_imp_congEq {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_srcClause hi hc (by
    simp only [srcClauseB, hb, Bool.true_and]
    rw [hcl, subst2_imp, subst2_eq]
    exact verifyS_imp_congEq hbt het hcong)

theorem coveredITX_imp_setSplit {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b φ : SmtTerm} (hcl : __eo_to_smt c = .imp b φ)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hφt : __smtx_typeof (subst2 (instSubst r defs) φ) = .Bool)
    (hφ : ∀ a q, subst2 (instSubst r defs) φ ≠ .imp a q)
    (hsp : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.setSplit K' (subst2 (instSubst r defs) φ) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_srcClause hi hc (by
    simp only [srcClauseB, hb, Bool.true_and]
    rw [hcl, subst2_imp]
    exact verifyS_imp_setSplit hbt hφt hφ hsp)

theorem coveredITX_imp_clash {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b φ : SmtTerm} (hcl : __eo_to_smt c = .imp b φ)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hφt : __smtx_typeof (subst2 (instSubst r defs) φ) = .Bool)
    (hφ : ∀ a q, subst2 (instSubst r defs) φ ≠ .imp a q)
    (hclash : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.clash K' = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_srcClause hi hc (by
    simp only [srcClauseB, hb, Bool.true_and]
    rw [hcl, subst2_imp]
    exact verifyS_imp_clash hbt hφt hφ hclash)

/-! ### `QuotientPairTemplate` equivalence beyond `red` -/

theorem quotientPair_eq_cong_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het hcong

theorem quotientPair_eq_cong_apps_same_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b f : SmtTerm} {as bs : List SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (as.foldl .Apply f) (bs.foldl .Apply f)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq
      (subst2 (instSubst r defs) (as.foldl .Apply f))
      (subst2 (instSubst r defs) (bs.foldl .Apply f))) = .Bool)
    (hfold_l : subst2 (instSubst r defs) (as.foldl .Apply f) =
      (as.map (subst2 (instSubst r defs))).foldl .Apply (subst2 (instSubst r defs) f))
    (hfold_r : subst2 (instSubst r defs) (bs.foldl .Apply f) =
      (bs.map (subst2 (instSubst r defs))).foldl .Apply (subst2 (instSubst r defs) f))
    (hargs : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      List.Forall₂ (fun x y => Inox.congB K' x y = true)
        (as.map (subst2 (instSubst r defs))) (bs.map (subst2 (instSubst r defs))))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf => by
    rw [hfold_l, hfold_r]
    exact congB_apps_same _ (hargs l hl hf)

theorem quotientPair_eq_setSplit_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b φ : SmtTerm} (hcl : __eo_to_smt c = .imp b φ)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hφt : __smtx_typeof (subst2 (instSubst r defs) φ) = .Bool)
    (hφ : ∀ a q, subst2 (instSubst r defs) φ ≠ .imp a q)
    (hsp : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.setSplit K' (subst2 (instSubst r defs) φ) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_setSplit hi hc hb hcl hbt hφt hφ hsp

theorem quotientPair_eq_clash_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b φ : SmtTerm} (hcl : __eo_to_smt c = .imp b φ)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hφt : __smtx_typeof (subst2 (instSubst r defs) φ) = .Bool)
    (hφ : ∀ a q, subst2 (instSubst r defs) φ ≠ .imp a q)
    (hclash : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.clash K' = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_clash hi hc hb hcl hbt hφt hφ hclash

theorem quotientPair_eq_clausesIT_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b)
      (__eo_to_smt (Inox.Extend.mkEq lhs rhs)))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  clausesIT_of_derives h hb he

theorem quotientPair_eq_clausesIT_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term} {x : SmtTerm}
    (ht : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt (Inox.Extend.mkEq lhs rhs), false)] (x, true))
    (hf : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt (Inox.Extend.mkEq lhs rhs), false)] (x, false))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  clausesIT_of_unitFact (by rw [eo_to_smt_mkImp]; exact unitFact_of_derives hb he ht hf)

theorem quotientPair_eq_clausesIT_of_mem {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (hm : SmtTerm.imp (__eo_to_smt b) (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) ∈
      Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  clausesIT_imp_of_mem hm hb he

theorem quotientPair_eq_stepChain_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (hchain : StepChain r b (Inox.Extend.mkEq lhs rhs))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  quotientPair_eq_clausesIT_derives (hchain.derives (Rf := Rf) (typed := typed) (X := X)) hb he

/-! ### `QuotientReadTemplate(tpe, false)` free typing meanings -/

theorem quotientRead_free_typing_and_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b p1 p2 : SmtTerm} (hcl : __eo_to_smt c = .imp b (.and p1 p2))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hpt : __smtx_typeof (.and (subst2 (instSubst r defs) p1) (subst2 (instSubst r defs) p2)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.known K' (.and (subst2 (instSubst r defs) p1) (subst2 (instSubst r defs) p2)) = none ∧
        red K' (subst2 (instSubst r defs) p1) = .Boolean true ∧
        red K' (subst2 (instSubst r defs) p2) = .Boolean true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_holds hi hc hb hcl hbt hpt (fun _ _ h => by cases h) (fun l hl hf => by
    obtain ⟨hu, h1, h2⟩ := hred l hl hf
    exact red_and_both_true hu h1 h2)

theorem quotientRead_free_typing_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p : Term}
    (hd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt p))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b p) = true :=
  clausesIT_of_derives hd hb hp

theorem quotientRead_free_typing_stepChain_clausesIT {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b p : Term}
    (hchain : StepChain r b p)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b p) = true :=
  quotientRead_free_typing_clausesIT (hchain.derives (Rf := Rf) (typed := typed) (X := X)) hb hp

theorem quotientRead_free_typing_uderives_clausesIT {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b p : Term}
    {x : SmtTerm}
    (ht : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt p, false)] (x, true))
    (hf : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt p, false)] (x, false))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b p) = true :=
  clausesIT_of_unitFact (by rw [eo_to_smt_mkImp]; exact unitFact_of_derives hb hp ht hf)

theorem quotientRead_invariant_red_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b q abs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq q abs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) q) (subst2 (instSubst r defs) abs)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [.eq (subst2 (instSubst r defs) q) (subst2 (instSubst r defs) abs)] ∧
        red K' (subst2 (instSubst r defs) q) = red K' (subst2 (instSubst r defs) abs))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_definitionRed hi hc hb hcl hbt het hred

theorem quotientRead_invariant_cong_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b q abs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq q abs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) q) (subst2 (instSubst r defs) abs)) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) q) (subst2 (instSubst r defs) abs) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het hcong

theorem quotientRead_eq_of_define_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b v rhs : Term}
    (hs : Step.define v rhs ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (heq : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq v rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq v rhs)) = true :=
  clausesIT_define_under hs hb heq

theorem quotientRead_eq_of_defineGuarded_clausesIT {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b v rhs : Term}
    (hs : Step.defineGuarded v b rhs ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (heq : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq v rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq v rhs)) = true :=
  clausesIT_defineGuarded hs hb heq

/-! ### Multi-step `valueTemplate` evaluation beyond single-step `eqInstB` -/

/-- A chain of equalities `x = y` (in either orientation) present in `C`, enabling multi-step
Boolean propagation in `Derives` and `UDerives`. -/
inductive BoolEqChain (C : List SmtTerm) : SmtTerm → SmtTerm → Prop
  | refl {x : SmtTerm} : BoolEqChain C x x
  | stepL {x y z : SmtTerm} : SmtTerm.eq x y ∈ C → BoolEqChain C y z → BoolEqChain C x z
  | stepR {x y z : SmtTerm} : SmtTerm.eq y x ∈ C → BoolEqChain C y z → BoolEqChain C x z

theorem BoolEqChain.derives_fwd {C : List SmtTerm} {b : SmtTerm} :
    ∀ {x z : SmtTerm}, BoolEqChain C x z → Derives C b x → Derives C b z
  | _, _, .refl, hx => hx
  | _, _, .stepL hmem hrest, hx => hrest.derives_fwd (.clause hmem (.eqL .self hx))
  | _, _, .stepR hmem hrest, hx => hrest.derives_fwd (.clause hmem (.eqR .self hx))

theorem BoolEqChain.derives_bwd {C : List SmtTerm} {b : SmtTerm} :
    ∀ {x z : SmtTerm}, BoolEqChain C x z → Derives C b z → Derives C b x
  | _, _, .refl, hz => hz
  | _, _, .stepL hmem hrest, hz => .clause hmem (.eqR .self (hrest.derives_bwd hz))
  | _, _, .stepR hmem hrest, hz => .clause hmem (.eqL .self (hrest.derives_bwd hz))

theorem BoolEqChain.uderives_fwd {C : List SmtTerm} {S : List Lit} {w : Bool} :
    ∀ {x z : SmtTerm}, BoolEqChain C x z → UDerives C S (x, w) → UDerives C S (z, w)
  | _, _, .refl, hx => hx
  | _, _, .stepL hmem hrest, hx => hrest.uderives_fwd (.eqT_L (.clause hmem) hx)
  | _, _, .stepR hmem hrest, hx => hrest.uderives_fwd (.eqT_R (.clause hmem) hx)

theorem BoolEqChain.uderives_bwd {C : List SmtTerm} {S : List Lit} {w : Bool} :
    ∀ {x z : SmtTerm}, BoolEqChain C x z → UDerives C S (z, w) → UDerives C S (x, w)
  | _, _, .refl, hz => hz
  | _, _, .stepL hmem hrest, hz => .eqT_R (.clause hmem) (hrest.uderives_bwd hz)
  | _, _, .stepR hmem hrest, hz => .eqT_L (.clause hmem) (hrest.uderives_bwd hz)

/-- A chain of equal reductions `red K x = red K y` under the literals `K`. -/
inductive RedEqChain (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm → Prop
  | refl {x : SmtTerm} : RedEqChain K x x
  | step {x y z : SmtTerm} : red K x = red K y → RedEqChain K y z → RedEqChain K x z

theorem RedEqChain.red_eq {K : List (SmtTerm × Bool)} :
    ∀ {x y : SmtTerm}, RedEqChain K x y → red K x = red K y
  | _, _, .refl => rfl
  | _, _, .step hxy hrest => hxy.trans hrest.red_eq

/-- `coveredITX` accepts a multi-step `valueTemplate` equation `(=> b (= lhs rhs))` when the two
sides are connected by a `RedEqChain` under every live guard leaf. -/
theorem valueTemplate_eq_red_chain_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hchain : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)] ∧
        RedEqChain K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  valueTemplate_eq_red_coveredITX hi hc hb hcl hbt het fun l hl hf =>
    ⟨(hchain l hl hf).1, (hchain l hl hf).2.red_eq⟩

theorem valueTemplate_eq_cong_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het hcong

theorem valueTemplate_eq_clash_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hclash : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.clash K' = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_clash hi hc hb hcl hbt het (fun _ _ e => by cases e) hclash

theorem valueTemplate_eq_clausesIT_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (hd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b)
      (__eo_to_smt (Inox.Extend.mkEq lhs rhs)))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  clausesIT_of_derives hd hb he

theorem valueTemplate_eq_clausesIT_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term} {x : SmtTerm}
    (ht : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt (Inox.Extend.mkEq lhs rhs), false)] (x, true))
    (hf : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt (Inox.Extend.mkEq lhs rhs), false)] (x, false))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  clausesIT_of_unitFact (by rw [eo_to_smt_mkImp]; exact unitFact_of_derives hb he ht hf)

theorem valueTemplate_bool_eval_chain_clausesIT {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b start val : Term}
    (hstart : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt start))
    (hchain : BoolEqChain (Inox.Rules.clausesOfIT r Rf typed X)
      (__eo_to_smt start) (__eo_to_smt val))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hv : __smtx_typeof (__eo_to_smt val) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b val) = true :=
  clausesIT_of_derives (hchain.derives_fwd hstart) hb hv

/-! ### `CaptureTemplate` ordering and nested capture clauses -/

theorem capture_decreases_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hchain : StepChain r b d)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  capture_decreases_derives (hchain.derives (Rf := Rf) (typed := typed) (X := X)) hb hd

theorem capture_decreases_trans {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' d : Term}
    (hchain : StepChain r b b')
    (hd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b') (__eo_to_smt d))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hdt : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  capture_decreases_derives
    (Derives.trans (hchain.derives (Rf := Rf) (typed := typed) (X := X)) hd) hb hdt

theorem capture_decreases_of_root {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.root d ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_root_imp hs hb hd

theorem capture_decreases_of_define_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.define b d ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_define_imp hs hb hd

theorem capture_decreases_of_define_imp_symm {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.define d b ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_define_imp_symm hs hb hd

theorem capture_holds_nested_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b φ : SmtTerm} (hcl : __eo_to_smt c = .imp b φ)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hφt : __smtx_typeof (subst2 (instSubst r defs) φ) = .Bool)
    (hrole : ∀ l ∈ orLeaves (subst2 (instSubst r defs) b),
      red r.baseLits l ≠ .Boolean false →
        Role (under r.baseLits l) (subst2 (instSubst r defs) φ)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp]
  exact .nested hbt hφt hrole

theorem capture_order_eq_cong_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b ord f1 f2 : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.Apply ord f1) (.Apply ord f2)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq
      (.Apply (subst2 (instSubst r defs) ord) (subst2 (instSubst r defs) f1))
      (.Apply (subst2 (instSubst r defs) ord) (subst2 (instSubst r defs) f2))) = .Bool)
    (heq : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.eqKnown K' (subst2 (instSubst r defs) f1) (subst2 (instSubst r defs) f2) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf =>
    congB_app_same (congB_of_eqKnown (heq l hl hf))

theorem capture_decreases_clash_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b d : SmtTerm} (hcl : __eo_to_smt c = .imp b d)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hdt : __smtx_typeof (subst2 (instSubst r defs) d) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) d ≠ .imp a q)
    (hclash : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.clash K' = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_clash hi hc hb hcl hbt hdt hnimp hclash

/-! ## Additional non-Boolean `valueTemplate`, `QuotientHalf`/`Point`/`Tie`, and `CaptureTemplate` theorems -/

/-! ### `valueTemplate` non-Boolean evaluation via `reachesBody`, `setSplit`, `entailedBy`, `guardedSubst`, `plainSubst` -/

theorem reachesBody_of_eq {eqs : List Equation} {K : List (SmtTerm × Bool)} {c c' : SmtTerm}
    {e : Equation} {lhs rhs : SmtTerm}
    (he : e ∈ eqs) (hterm : __eo_to_smt e.term = .eq lhs rhs)
    (hhead : smtHead lhs = smtHead c')
    (hpars : paramsB e.params (Inox.smtArgs c') = true)
    (hreach : reachesW (substSmt (bindParams e.params (Inox.smtArgs c'))) K c true rhs = true) :
    reachesBody eqs K c c' = true := by
  unfold reachesBody
  refine List.any_eq_true.mpr ⟨e, he, ?_⟩
  rw [hterm]
  simp [hhead, hpars, hreach]

theorem valueTemplate_eqInst_reaches_eq_coveredITX {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {defs cs : List Term}
    (hi : (defs, cs) ∈ r.instances) {c : Term} (hc : c ∈ cs)
    (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs st c0 elhs erhs : SmtTerm} {e e0 : Equation}
    (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hstart : (st, c0) ∈ semStarts (Inox.Rules.startsI r) (instSubst r defs))
    (he : e ∈ funEqs r)
    (hinst : Inox.eqInstB e
      (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs))
      (Inox.smtArgs (subst2 (instSubst r defs) lhs)) = true)
    (hhead : smtHead (lhsOf e) = smtHead (subst2 (instSubst r defs) lhs))
    (he0 : e0 ∈ funEqs r) (hterm0 : __eo_to_smt e0.term = .eq elhs erhs)
    (hhead0 : smtHead elhs = smtHead (subst2 (instSubst r defs) c0))
    (hpars0 : paramsB e0.params (Inox.smtArgs (subst2 (instSubst r defs) c0)) = true)
    (hk : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.known K' (subst2 (instSubst r defs) st) = some true ∧
        reachesW (substSmt (bindParams e0.params (Inox.smtArgs (subst2 (instSubst r defs) c0))))
          K' (subst2 (instSubst r defs) lhs) true erhs = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  valueTemplate_eqInst_reaches_coveredITX hi hc hb hcl hbt het hstart he hinst hhead
    fun l hl hf => ⟨(hk l hl hf).1,
      reachesBody_of_eq he0 hterm0 hhead0 hpars0 (hk l hl hf).2⟩

theorem valueTemplate_eq_setSplit_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hsp : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.setSplit K' (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_setSplit hi hc hb hcl hbt het (fun _ _ e => by cases e) hsp

/-- Mixed per-leaf `valueTemplate` acceptance: each live guard leaf may close by `eqInstS`,
`red`, `congB`, `setSplit`, or `clash` (for arbitrary equation types, including non-Booleans). -/
theorem valueTemplate_eq_cases_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hleaf : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      eqInstS (funEqs r)
        ((semStarts (Inox.Rules.startsI r) (instSubst r defs)).map
          fun q => (subst2 (instSubst r defs) q.1, subst2 (instSubst r defs) q.2))
        K' (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = true ∨
      (GapUnknown K' [.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)] ∧
        red K' (subst2 (instSubst r defs) lhs) = red K' (subst2 (instSubst r defs) rhs)) ∨
      Inox.congB K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs) = true ∨
      Inox.setSplit K' (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = true ∨
      Inox.clash K' = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_srcClause hi hc (by
    simp only [srcClauseB, hb, Bool.true_and]
    rw [hcl, subst2_imp, subst2_eq]
    refine verifyS_imp hbt het fun l hl hf => ?_
    rcases hleaf l hl hf with hinst | ⟨hu, hred⟩ | hcong | hsp | hcl'
    · exact verifyS_eqInstS hinst
    · have hredEq : red (under r.baseLits l)
          (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) =
          .Boolean true := red_eq_same (hu _ (List.mem_singleton_self _)) hred
      rw [verifyS_eq]
      simp only [hredEq, decide_true, Bool.true_or]
    · exact verifyS_congEq (fun _ _ e => by cases e) (congEq_of_congB hcong)
    · exact verifyS_setSplit (fun _ _ e => by cases e) hsp
    · exact verifyS_clash (fun _ _ e => by cases e) hcl')

/-- `clausesIT` accepts any `valueTemplate` equation `(=> b (= lhs rhs))` (including non-Boolean
types) whenever `clausesOfIT` entails it under `r.baseLits`. -/
theorem valueTemplate_eq_clausesIT_entailedBy {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (hent : Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (__eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs))) = true) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  Inox.Rules.clausesIT_of_base (by
    unfold Inox.Rules.clausesBaseIT
    simp only [hent, Bool.true_or])

/-- `clausesIT` accepts any `valueTemplate` equation `(=> b (= lhs rhs))` (including non-Boolean
types) via `guardedSubst` once the definitions guarded by `b` are in place (or after `selAll`). -/
theorem valueTemplate_eq_clausesIT_guardedSubst {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (hne : guardedBindings r.fresh b ≠ [])
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool)
    (hnb : substNB (guardedBindings r.fresh b) ((guardedBindings r.fresh b).length + 1)
      (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = true)
    (hent : Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
        (.imp (__eo_to_smt b)
          (substN (guardedBindings r.fresh b) ((guardedBindings r.fresh b).length + 1)
            (__eo_to_smt (Inox.Extend.mkEq lhs rhs)))) = true ∨
      (selAll (substN (guardedBindings r.fresh b) ((guardedBindings r.fresh b).length + 1)
          (__eo_to_smt (Inox.Extend.mkEq lhs rhs))) ≠
        substN (guardedBindings r.fresh b) ((guardedBindings r.fresh b).length + 1)
          (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) ∧
        Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
          (.imp (__eo_to_smt b)
            (selAll (substN (guardedBindings r.fresh b) ((guardedBindings r.fresh b).length + 1)
              (__eo_to_smt (Inox.Extend.mkEq lhs rhs))))) = true)) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true := by
  have hgs : guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true := by
    have hne' : (guardedBindings r.fresh b).isEmpty = false := by
      cases h : guardedBindings r.fresh b with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp only [guardedSubst, Inox.Extend.mkImp]
    rw [hne']
    simp only [Bool.not_false, hb, he, decide_true, hnb, Bool.true_and,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact hent
  exact Inox.Rules.clausesIT_of_base (by
    unfold Inox.Rules.clausesBaseIT
    simp only [hgs, Bool.true_or, Bool.or_true])

/-- `clausesIT` accepts any `valueTemplate` equation `(=> b (= lhs rhs))` via `plainSubst`
(unfolding non-Boolean local symbols from `valueBindings r.fresh`, and optionally `selAll`). -/
theorem valueTemplate_eq_clausesIT_plainSubst {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (hne : valueBindings r.fresh ≠ [])
    (hchg : substN (valueBindings r.fresh) 4
      (__eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs))) ≠
      __eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)))
    (hnb : substNB (valueBindings r.fresh) 4
      (__eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs))) = true)
    (hent : Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
        (substN (valueBindings r.fresh) 4
          (__eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)))) = true ∨
      (selAll (substN (valueBindings r.fresh) 4
          (__eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)))) ≠
        substN (valueBindings r.fresh) 4
          (__eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs))) ∧
        Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
          (selAll (substN (valueBindings r.fresh) 4
            (__eo_to_smt (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs))))) = true)) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true := by
  have hps : plainSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true := by
    have hne' : (valueBindings r.fresh).isEmpty = false := by
      cases h : valueBindings r.fresh with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp only [plainSubst, hne', Bool.not_false, hnb, Bool.true_and, Bool.and_true,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hchg, hent⟩
  exact Inox.Rules.clausesIT_of_base (by
    unfold Inox.Rules.clausesBaseIT
    simp only [hps, Bool.true_or, Bool.or_true])

/-! ### `QuotientPointTemplate`, `QuotientHalfTemplate`, and `QuotientTieTemplate` equivalences -/

/-- `then` branch of `QuotientPointTemplate(tpe)`: under `b1`, where `cond` reduces to `true`,
`(ite cond at true)` reduces to `at`. -/
theorem quotientPoint_then_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b1 cond atTerm : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b1 (.eq (.UConst s T) atTerm))
    (hv : substConst (instSubst r defs) s T = .ite cond atTerm (.Boolean true))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b1) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite cond atTerm (.Boolean true)))
      (subst2 (instSubst r defs) atTerm)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b1) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite cond atTerm (.Boolean true)))
          (subst2 (instSubst r defs) atTerm),
        .ite (substSmt (instSubst r defs) cond)
          (substSmt (instSubst r defs) atTerm) (.Boolean true)] ∧
      red K' (substSmt (instSubst r defs) cond) = .Boolean true ∧
      red K' (substSmt (instSubst r defs) atTerm) = red K' (subst2 (instSubst r defs) atTerm))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  quotientHalf_true_then_coveredITX hi hc hb hcl hv hbt het hred

/-- `else` branch of `QuotientPointTemplate(tpe)`: under `b2`, where `cond` reduces to `false`,
`(ite cond at true)` reduces to `true`. -/
theorem quotientPoint_else_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b2 cond atTerm : SmtTerm} {s : native_String} {T : SmtType}
    (hcl : __eo_to_smt c = .imp b2 (.eq (.UConst s T) (.Boolean true)))
    (hv : substConst (instSubst r defs) s T = .ite cond atTerm (.Boolean true))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b2) = .Bool)
    (het : __smtx_typeof (.eq
      (substSmt (instSubst r defs) (.ite cond atTerm (.Boolean true)))
      (.Boolean true)) = .Bool)
    (hred : Lits r.baseLits (subst2 (instSubst r defs) b2) (fun K' =>
      GapUnknown K' [
        .eq (substSmt (instSubst r defs) (.ite cond atTerm (.Boolean true))) (.Boolean true),
        .ite (substSmt (instSubst r defs) cond)
          (substSmt (instSubst r defs) atTerm) (.Boolean true)] ∧
      red K' (substSmt (instSubst r defs) cond) = .Boolean false ∧
      Inox.known K' (.Boolean true) ≠ some false)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  quotientHalf_true_else_coveredITX hi hc hb hcl hv hbt het hred

theorem quotientHalf_root_cong_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het hcong

theorem quotientHalf_root_setSplit_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b e : SmtTerm} (hcl : __eo_to_smt c = .imp b e)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (subst2 (instSubst r defs) e) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) e ≠ .imp a q)
    (hsp : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.setSplit K' (subst2 (instSubst r defs) e) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_setSplit hi hc hb hcl hbt het hnimp hsp

theorem quotientHalf_root_clash_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b e : SmtTerm} (hcl : __eo_to_smt c = .imp b e)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (subst2 (instSubst r defs) e) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) e ≠ .imp a q)
    (hclash : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.clash K' = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_clash hi hc hb hcl hbt het hnimp hclash

theorem quotientHalf_root_nested_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b φ : SmtTerm} (hcl : __eo_to_smt c = .imp b φ)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hφt : __smtx_typeof (subst2 (instSubst r defs) φ) = .Bool)
    (hrole : ∀ l ∈ orLeaves (subst2 (instSubst r defs) b),
      red r.baseLits l ≠ .Boolean false →
        Role (under r.baseLits l) (subst2 (instSubst r defs) φ)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp]
  exact .nested hbt hφt hrole

/-- `QuotientHalfTemplate`/`QuotientPointTemplate`/`QuotientTieTemplate` congruence branch when
`congB` equates the substituted conditional directly to the target equivalence `equiv`. -/
theorem quotientHalf_branch_cong_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het hcong

/-- `QuotientTieTemplate` body accepted via `Role.holds` when `(= z a)` holds and the conditional
branch is proved by `setSplit` or `clash` (or `red`). -/
theorem quotientTie_body_setSplit_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b z a rep equiv : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.and (.eq z a) (.ite (.eq z rep) (.Boolean true) equiv)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hpt : __smtx_typeof (.and
      (subst2 (instSubst r defs) (.eq z a))
      (subst2 (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv))) = .Bool)
    (hsp : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.setSplit K' (.and
        (subst2 (instSubst r defs) (.eq z a))
        (subst2 (instSubst r defs) (.ite (.eq z rep) (.Boolean true) equiv))) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_imp_setSplit hi hc hb hcl hbt (by simpa only [subst2_and] using hpt)
    (fun _ _ e => by rw [subst2_and] at e; cases e) ?_
  intro l hl hf
  simpa only [subst2_and] using hsp l hl hf

/-- A quantifying equivalence clause of `QuotientHalfTemplate` / `QuotientPointTemplate` /
`QuotientTieTemplate` is accepted by `coveredITX` whenever `queryIT` accepts it. -/
theorem quotient_quant_queryIT_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c : Term}
    (hq : Inox.Rules.queryIT r Rf typed c = true) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  simp only [Inox.Rules.coveredITX, hq, Bool.true_or, Bool.or_true]

/-- A quantifying equivalence clause of `QuotientHalfTemplate` / `QuotientPointTemplate` /
`QuotientTieTemplate` is accepted by `coveredITX` whenever `Sources.axiomB` accepts it. -/
theorem quotient_quant_axiomB_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c : Term}
    (ha : Inox.Sources.axiomB r (Inox.Sources.axiomSubst r c) c = true) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  simp only [Inox.Rules.coveredITX, ha, Bool.or_true, Bool.true_or]

/-! ### Additional `CaptureTemplate` `Decreases` acceptance lemmas -/

theorem capture_decreases_setSplit_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b d : SmtTerm} (hcl : __eo_to_smt c = .imp b d)
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (hdt : __smtx_typeof (subst2 (instSubst r defs) d) = .Bool)
    (hnimp : ∀ a q, subst2 (instSubst r defs) d ≠ .imp a q)
    (hsp : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.setSplit K' (subst2 (instSubst r defs) d) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_setSplit hi hc hb hcl hbt hdt hnimp hsp

theorem capture_decreases_entailedBy_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hent : Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (__eo_to_smt (Inox.Extend.mkImp b d)) = true) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  Inox.Rules.clausesIT_of_base (by
    unfold Inox.Rules.clausesBaseIT
    simp only [hent, Bool.true_or])

/-! ### Transitive congruence, `DerivesG`, and multi-step chains (Wave 10) -/

theorem RedEqChain.trans {K : List (SmtTerm × Bool)} :
    ∀ {x y z : SmtTerm}, RedEqChain K x y → RedEqChain K y z → RedEqChain K x z
  | _, _, _, .refl, hyz => hyz
  | _, _, _, .step hxy hrest, hyz => .step hxy (hrest.trans hyz)

theorem RedEqChain.symm {K : List (SmtTerm × Bool)} :
    ∀ {x y : SmtTerm}, RedEqChain K x y → RedEqChain K y x
  | _, _, .refl => .refl
  | _, _, .step hxy hrest => hrest.symm.trans (.step hxy.symm .refl)

theorem BoolEqChain.derivesG_fwd {C : List SmtTerm} {b : SmtTerm} :
    ∀ {x z : SmtTerm}, BoolEqChain C x z → DerivesG C b x → DerivesG C b z
  | _, _, .refl, hx => hx
  | _, _, .stepL hmem hrest, hx => hrest.derivesG_fwd (.clause hmem (.eqL .self hx))
  | _, _, .stepR hmem hrest, hx => hrest.derivesG_fwd (.clause hmem (.eqR .self hx))

/-- `coveredITX` accepts a multi-step `valueTemplate` equation `(=> b (= lhs rhs))` across a
composed `RedEqChain` (`lhs → mid → rhs`) for any sort/type under every live guard leaf. -/
theorem valueTemplate_eq_red_trans_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs mid rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hchain : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      GapUnknown K' [.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)] ∧
        RedEqChain K' (subst2 (instSubst r defs) lhs) mid ∧
        RedEqChain K' mid (subst2 (instSubst r defs) rhs))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  valueTemplate_eq_red_chain_coveredITX hi hc hb hcl hbt het fun l hl hf =>
    ⟨(hchain l hl hf).1, (hchain l hl hf).2.1.trans (hchain l hl hf).2.2⟩

/-- `coveredITX` accepts a `valueTemplate` equation `(=> b (= lhs rhs))` across a two-step
equality chain `(= lhs mid)` and `(= mid rhs)` for any non-`RegLan` sort, with no consistency
premise needed. -/
theorem valueTemplate_eq_chain2_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs mid : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hnl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .None)
    (hrl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .RegLan)
    (hnm : __smtx_typeof mid ≠ .None) (hrm : __smtx_typeof mid ≠ .RegLan)
    (hmem : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      (SmtTerm.eq (subst2 (instSubst r defs) lhs) mid, true) ∈ K' ∧
        (SmtTerm.eq mid (subst2 (instSubst r defs) rhs), true) ∈ K')) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf =>
    congB_of_chain2 (hmem l hl hf).1 (hmem l hl hf).2 hnl hrl hnm hrm

/-- Symmetric right-oriented variant of `valueTemplate_eq_chain2_coveredITX`. -/
theorem valueTemplate_eq_chain2_right_coveredITX {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {defs cs : List Term}
    (hi : (defs, cs) ∈ r.instances) {c : Term} (hc : c ∈ cs)
    (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs mid : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hnl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .None)
    (hrl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .RegLan)
    (hnm : __smtx_typeof mid ≠ .None) (hrm : __smtx_typeof mid ≠ .RegLan)
    (hmem : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      (SmtTerm.eq (subst2 (instSubst r defs) lhs) mid, true) ∈ K' ∧
        (SmtTerm.eq (subst2 (instSubst r defs) rhs) mid, true) ∈ K')) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf =>
    congB_of_chain2_right (hmem l hl hf).1 (hmem l hl hf).2 hnl hrl hnm hrm

/-- `coveredITX` accepts a `valueTemplate` equation `(=> b (= lhs rhs))` across definitions
`(= lhs d1)`, `(= rhs d2)`, and `(= d1 d2)` for any non-`RegLan` sort, with no consistency
premise needed. -/
theorem valueTemplate_eq_trans_defs_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs d1 d2 : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hnl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .None)
    (hrl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .RegLan)
    (hnd1 : __smtx_typeof d1 ≠ .None) (hrd1 : __smtx_typeof d1 ≠ .RegLan)
    (hnd2 : __smtx_typeof d2 ≠ .None) (hrd2 : __smtx_typeof d2 ≠ .RegLan)
    (hmem : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      (SmtTerm.eq (subst2 (instSubst r defs) lhs) d1, true) ∈ K' ∧
        (SmtTerm.eq (subst2 (instSubst r defs) rhs) d2, true) ∈ K' ∧
        (SmtTerm.eq d1 d2, true) ∈ K')) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf =>
    congB_trans_defs (hmem l hl hf).1 (hmem l hl hf).2.1 (hmem l hl hf).2.2
      hnl hrl hnd1 hrd1 hnd2 hrd2

/-- `coveredITX` accepts a multi-argument `valueTemplate` equation `(=> b (= (f as...) (f bs...)))`
for any sort/type whenever each argument pair is equated by live transitive `Inox.congB`. -/
theorem valueTemplate_eq_cong_apps_same_coveredITX {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {defs cs : List Term}
    (hi : (defs, cs) ∈ r.instances) {c : Term} (hc : c ∈ cs)
    (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b f : SmtTerm} {as bs : List SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (as.foldl .Apply f) (bs.foldl .Apply f)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) (as.foldl .Apply f))
      (subst2 (instSubst r defs) (bs.foldl .Apply f))) = .Bool)
    (hsl : subst2 (instSubst r defs) (as.foldl .Apply f) =
      (as.map (subst2 (instSubst r defs))).foldl .Apply (subst2 (instSubst r defs) f))
    (hsr : subst2 (instSubst r defs) (bs.foldl .Apply f) =
      (bs.map (subst2 (instSubst r defs))).foldl .Apply (subst2 (instSubst r defs) f))
    (hargs : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      List.Forall₂ (fun x y => Inox.congB K' x y = true)
        (as.map (subst2 (instSubst r defs))) (bs.map (subst2 (instSubst r defs))))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf => by
    rw [hsl, hsr]
    exact congB_apps_same _ (hargs l hl hf)

/-- `clausesIT` accepts a `valueTemplate` equation `(=> b (= lhs rhs))` for any sort/type via
`DerivesG` (including peeling arbitrary non-`false` guards refuted by `isFalseP`). -/
theorem valueTemplate_eq_derivesG_clausesIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b lhs rhs : Term}
    (hd : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b)
      (__eo_to_smt (Inox.Extend.mkEq lhs rhs)))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq lhs rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq lhs rhs)) = true :=
  clausesIT_of_hornFact (by rw [eo_to_smt_mkImp]; exact hornFact_of_derivesG hd hb he)

/-- `clausesIT` accepts a multi-step Boolean `valueTemplate` evaluation chain combining `DerivesG`
and `BoolEqChain`. -/
theorem valueTemplate_bool_eval_chainG_clausesIT {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b start val : Term}
    (hstart : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt start))
    (hchain : BoolEqChain (Inox.Rules.clausesOfIT r Rf typed X)
      (__eo_to_smt start) (__eo_to_smt val))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hv : __smtx_typeof (__eo_to_smt val) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b val) = true :=
  clausesIT_of_hornFact (by
    rw [eo_to_smt_mkImp]
    exact hornFact_of_derivesG (hchain.derivesG_fwd hstart) hb hv)

/-- `coveredITX` accepts a `QuotientPairTemplate` equivalence `(=> b (= lhs rhs))` across
definitions `(= lhs d1)`, `(= rhs d2)`, and `(= d1 d2)` via live transitive `Inox.congB`, with no
consistency premise needed. -/
theorem quotientPair_eq_trans_defs_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs d1 d2 : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hnl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .None)
    (hrl : __smtx_typeof (subst2 (instSubst r defs) lhs) ≠ .RegLan)
    (hnd1 : __smtx_typeof d1 ≠ .None) (hrd1 : __smtx_typeof d1 ≠ .RegLan)
    (hnd2 : __smtx_typeof d2 ≠ .None) (hrd2 : __smtx_typeof d2 ≠ .RegLan)
    (hmem : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      (SmtTerm.eq (subst2 (instSubst r defs) lhs) d1, true) ∈ K' ∧
        (SmtTerm.eq (subst2 (instSubst r defs) rhs) d2, true) ∈ K' ∧
        (SmtTerm.eq d1 d2, true) ∈ K')) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf =>
    congB_trans_defs (hmem l hl hf).1 (hmem l hl hf).2.1 (hmem l hl hf).2.2
      hnl hrl hnd1 hrd1 hnd2 hrd2

/-- `coveredITX` accepts `(=> b (= (ord f1) (ord f2)))` whenever live transitive `Inox.congB`
equates `f1` and `f2` under every live guard leaf. -/
theorem capture_order_eq_congB_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b ord f1 f2 : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.Apply ord f1) (.Apply ord f2)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq
      (.Apply (subst2 (instSubst r defs) ord) (subst2 (instSubst r defs) f1))
      (.Apply (subst2 (instSubst r defs) ord) (subst2 (instSubst r defs) f2))) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) f1) (subst2 (instSubst r defs) f2) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het fun l hl hf =>
    congB_app_same (hcong l hl hf)

/-- `coveredITX` accepts `(=> b (= (ord f1) (ord f2)))` across definitions `(= f1 d1)`,
`(= f2 d2)`, and `(= d1 d2)` via live transitive `Inox.congB`, with no consistency premise. -/
theorem capture_order_eq_trans_defs_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b ord f1 f2 d1 d2 : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.Apply ord f1) (.Apply ord f2)))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq
      (.Apply (subst2 (instSubst r defs) ord) (subst2 (instSubst r defs) f1))
      (.Apply (subst2 (instSubst r defs) ord) (subst2 (instSubst r defs) f2))) = .Bool)
    (hn1 : __smtx_typeof (subst2 (instSubst r defs) f1) ≠ .None)
    (hr1 : __smtx_typeof (subst2 (instSubst r defs) f1) ≠ .RegLan)
    (hnd1 : __smtx_typeof d1 ≠ .None) (hrd1 : __smtx_typeof d1 ≠ .RegLan)
    (hnd2 : __smtx_typeof d2 ≠ .None) (hrd2 : __smtx_typeof d2 ≠ .RegLan)
    (hmem : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      (SmtTerm.eq (subst2 (instSubst r defs) f1) d1, true) ∈ K' ∧
        (SmtTerm.eq (subst2 (instSubst r defs) f2) d2, true) ∈ K' ∧
        (SmtTerm.eq d1 d2, true) ∈ K')) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  capture_order_eq_congB_coveredITX hi hc hb hcl hbt het fun l hl hf =>
    congB_trans_defs (hmem l hl hf).1 (hmem l hl hf).2.1 (hmem l hl hf).2.2
      hn1 hr1 hnd1 hrd1 hnd2 hrd2

/-- `coveredITX` accepts a `CaptureTemplate` `Rule.Decreases(b, (= lhs rhs), None)` clause via
live transitive `Inox.congB`. -/
theorem capture_decreases_congEq_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances)
    {c : Term} (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b lhs rhs : SmtTerm} (hcl : __eo_to_smt c = .imp b (.eq lhs rhs))
    (hbt : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool)
    (het : __smtx_typeof (.eq (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs)) = .Bool)
    (hcong : Lits r.baseLits (subst2 (instSubst r defs) b) (fun K' =>
      Inox.congB K' (subst2 (instSubst r defs) lhs) (subst2 (instSubst r defs) rhs) = true)) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_imp_congEq hi hc hb hcl hbt het hcong

/-- `clausesIT` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause via `DerivesG`. -/
theorem capture_decreases_derivesG {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (h : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt d))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_derivesG h hb hd

/-- `clausesIT` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause by composing a
`StepChain` with an extended chain `DerivesG`. -/
theorem capture_decreases_transG {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' d : Term}
    (hchain : StepChain r b b')
    (hd : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b') (__eo_to_smt d))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hdt : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_transG hchain hd hb hdt

/-- `clausesIT` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause when
`Step.defineGuarded d b true` is in `r.fresh`. -/
theorem capture_decreases_of_defineGuarded {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.defineGuarded d b (.Boolean true) ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_of_defineGuarded hs hb hd

/-- `coveredITX` accepts a `CaptureTemplate` `Rule.Decreases(b, d, None)` clause whenever
`Inox.entailedBy` accepts it against `clausesOfIT` and `r.baseLits`. -/
theorem capture_decreases_entailedBy_coveredITX {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hent : Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (__eo_to_smt (Inox.Extend.mkImp b d)) = true) :
    Inox.Rules.coveredITX r Rf typed X (Inox.Extend.mkImp b d) = true :=
  coveredITX_of_clausesIT (capture_decreases_entailedBy_clausesIT hent)

end Inox.Rules.Coverage
