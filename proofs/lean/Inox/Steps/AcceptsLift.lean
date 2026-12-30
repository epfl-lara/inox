/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.AcceptsQuant
import all Inox.Semantics

@[expose] public section

/-!
# Converse acceptance for `lift` and remaining `lift-assumptions` arms

Complements `Steps/Accepts.lean` (`lift_accepts` via `rootCheck`) and `Steps/AcceptsQuant.lean`
(`lift-assumptions` via `truthCheck`) with:

- Direct `stepCheck "lift"` characterization (`stepCheck_lift`, `stepCheck_lift_accepts`,
  `stepCheck_lift_iff`, `rootCheck_lift_iff`).
- Exact `avoids || offX` generalizations for `LiftAsm.{liftAsm, liftAsmBare, liftPropAsm,
  liftForallChain}` (matching the exact side condition checked by `LiftAssumptions.lean`).
- Previously uncovered `LiftAsm.liftPropAsm` arms:
  - `PropAssume (PropAnd es) (Forall ps (pAsmChain pqs b))` → `PropAssume (PropAnd (es ++ propLifts [] pqs)) (Forall ps b)`
  - `Assume p (Forall ps (pAsmChain pqs b))` → `PropAssume (PropAnd (p :: propLifts [] pqs)) (Forall ps b)`
  - `Assume (And es) (Forall ps (pAsmChain pqs b))` → `PropAssume (PropAnd (es ++ pqs.map Prod.snd)) (Forall ps b)`
  - `Assume (And es) (Forall ps (pAsmChain pqs b))` → `PropAssume (PropAnd (es ++ propLifts [] pqs)) (Forall ps b)`
  - `Assume p (Forall ps (asmChain qs b))` → `PropAssume (And (p :: qs)) (Forall ps b)`
  - `Assume (And es) (Forall ps (asmChain qs b))` → `PropAssume (And (es ++ qs)) (Forall ps b)`
  - `Assume (And es) (Forall ps (asmChain qs b))` → `PropAssume (And (es ++ lifts [] qs)) (Forall ps b)`
  - `Assume p (Forall ps (asmChain qs b))` → `Assume (And (p :: qs)) (Forall ps b)`
  - `Assume p (Forall ps (asmChain qs b))` → `Assume (And (p :: lifts [] qs)) (Forall ps b)`
  - `Assume (And es) (Forall ps (asmChain qs b))` → `Assume (And (es ++ qs)) (Forall ps b)`
- `truthCheck false "lift-assumptions"` characterization (`truthCheck_liftAssumptions_partial`)
  and exact `LiftAsm.liftConn` biconditional (`truthCheck_liftConn_iff`).
-/

namespace Inox.Steps.AcceptsLift

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Accepts Inox.Steps.AcceptsQuant
  Inox.Steps.Drop Inox.Steps.Quant Inox.Steps.LiftAsm

/-! ## `lift` (`Lift.lift`) via `stepCheck` and `rootCheck` -/

theorem stepCheck_lift (Fs : List Fact) (t t' : Expr) :
    stepCheck "lift" Fs t t' = Lift.lift Fs t t' := by
  simp [stepCheck, table, List.lookup]

theorem stepCheck_lift_accepts (Fs : List Fact) (p f : Expr) (args : List Expr) :
    stepCheck "lift" Fs (.Application (.Assume p f) args) (.Assume p (.Application f args)) =
      true := by
  rw [stepCheck_lift]
  simp [Lift.lift, exprEq_self]

theorem stepCheck_lift_iff (Fs : List Fact) (t t' : Expr) :
    stepCheck "lift" Fs t t' = true ↔
      ∃ p f args, t = .Application (.Assume p f) args ∧ t' = .Assume p (.Application f args) := by
  constructor
  · intro h
    rw [stepCheck_lift] at h
    unfold Lift.lift at h
    split at h
    · next p f args => exact ⟨p, f, args, rfl, (exprEq_eq _ _ _ h).symm⟩
    · cases h
  · rintro ⟨p, f, args, rfl, rfl⟩
    exact stepCheck_lift_accepts Fs p f args

theorem rootCheck_lift (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (t t' : Expr) : rootCheck cs ss "lift" Fs t t' = Lift.lift Fs t t' := by
  simp [rootCheck, ruleCheck, stepCheck_lift]

theorem rootCheck_lift_iff (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (t t' : Expr) :
    rootCheck cs ss "lift" Fs t t' = true ↔
      ∃ p f args, t = .Application (.Assume p f) args ∧ t' = .Assume p (.Application f args) := by
  rw [rootCheck_lift, ← stepCheck_lift]
  exact stepCheck_lift_iff Fs t t'

/-! ## Helper: exact side condition for `lift-assumptions` -/

/-- The exact condition `LiftAsm` requires on each lifted assumption `q` with respect to `ps`. -/
def FreeOf (ps : List Param) (q : Expr) : Prop :=
  avoids (param_ids ps) q = true ∨ offX (param_ids ps) q = true

theorem freeOf_bool {ps : List Param} {q : Expr} (h : FreeOf ps q) :
    (avoids (param_ids ps) q || offX (param_ids ps) q) = true := by
  rcases h with h | h <;> simp [h]

theorem freeOf_of_offX {ps : List Param} {q : Expr} (h : offX (param_ids ps) q = true) :
    FreeOf ps q :=
  Or.inr h

theorem freeOf_of_avoids {ps : List Param} {q : Expr} (h : avoids (param_ids ps) q = true) :
    FreeOf ps q :=
  Or.inl h

/-! ## `liftAsm` with exact `FreeOf` condition -/

theorem lift_assumptions_gen (Fs : List Fact) (p : Expr) (ps : List Param) (qs : List Expr)
    (b : Expr) (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftAsm Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
    have hq : qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun q hm => freeOf_bool (hf q hm)
    simp only [liftAsm, lifts_length, peel_chain, exprEq_self, hq, hin, Bool.and_self]
  rw [truthCheck_liftAssumptions, hc]
  simp

theorem lift_assumptions_avoids (Fs : List Fact) (p : Expr) (ps : List Param) (qs : List Expr)
    (b : Expr) (hav : ∀ q ∈ qs, avoids (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: lifts [] qs)) (.Forall ps b)) = true :=
  lift_assumptions_gen Fs p ps qs b (fun q hq => freeOf_of_avoids (hav q hq)) hin

/-! ## `liftAsmBare` with exact `FreeOf` condition -/

theorem lift_assumptions_bare_lifts_gen (Fs : List Fact) (ps : List Param) (qs : List Expr)
    (b : Expr) (hne : qs ≠ []) (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftAsmBare Fs (.Forall ps (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (.Forall ps b)) = true := by
    have hq : qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun q hm => freeOf_bool (hf q hm)
    have hlne : (lifts [] qs).isEmpty = false := by
      cases qs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    unfold liftAsmBare
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hlne, Bool.not_false, lifts_length, peel_chain, exprEq_self, Bool.true_or, hq, hin,
      Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_assumptions_bare_and_gen (Fs : List Fact) (ps : List Param) (qs : List Expr)
    (b : Expr) (hne : qs ≠ []) (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (asmChain qs b))
      (.Assume (.And qs) (.Forall ps b)) = true := by
  have hc : liftAsmBare Fs (.Forall ps (asmChain qs b))
      (.Assume (.And qs) (.Forall ps b)) = true := by
    have hq : qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun q hm => freeOf_bool (hf q hm)
    have hlne : qs.isEmpty = false := by
      cases qs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    unfold liftAsmBare
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hlne, Bool.not_false, peel_chain, exprEq_self, Bool.or_true, hq, hin, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_assumptions_bare_one_gen (Fs : List Fact) (ps : List Param) (q b : Expr)
    (hf : FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (.Assume q b))
      (.Assume q (.Forall ps b)) = true := by
  have hc : liftAsmBare Fs (.Forall ps (.Assume q b)) (.Assume q (.Forall ps b)) = true := by
    unfold liftAsmBare
    apply Bool.or_eq_true_iff.mpr; right
    simp only [LiftAsm.peel, Option.map_some, exprEq_self, freeOf_bool hf, hin, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

/-! ## Generalized `propOuterCheck` helpers and uncovered `liftPropAsm` arms -/

theorem propOuterCheck_direct_gen {ps0 pqs : List (Bool × Expr)} {ps : List Param} {b : Expr}
    {onlyBool : Bool} (hne : pqs ≠ [])
    (hb : onlyBool = true → ∀ pq ∈ pqs, pq.1 = false)
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    propOuterCheck ps0 ps (pAsmChain pqs b) onlyBool
      (ps0.map Prod.snd ++ pqs.map Prod.snd) (.Forall ps b) = true := by
  have hcs : (pqs.map Prod.snd).isEmpty = false := by
    cases pqs with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hq : pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
    List.all_eq_true.mpr fun pq hm => freeOf_bool (hf pq hm)
  unfold propOuterCheck
  rw [stripPrefix_self_append]
  dsimp only
  rw [List.length_map, peelP_chain]
  simp only [hcs, Bool.not_false, propMatchStep_map_snd onlyBool [] pqs hb, exprEq_self, hq, hin,
    Bool.and_self]

theorem propOuterCheck_propLifts_gen {ps0 pqs : List (Bool × Expr)} {ps : List Param} {b : Expr}
    (hne : pqs ≠ []) (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    propOuterCheck ps0 ps (pAsmChain pqs b) false
      (ps0.map Prod.snd ++ propLifts [] pqs) (.Forall ps b) = true := by
  have hcs : (propLifts [] pqs).isEmpty = false := by
    cases pqs with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hq : pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
    List.all_eq_true.mpr fun pq hm => freeOf_bool (hf pq hm)
  unfold propOuterCheck
  rw [stripPrefix_self_append]
  dsimp only
  rw [propLifts_length, peelP_chain]
  simp only [hcs, Bool.not_false, propMatchStep_propLifts [] pqs, exprEq_self, hq, hin,
    Bool.and_self]

theorem propOuterCheck_bool_lifts_gen {ps0 : List (Bool × Expr)} {qs : List Expr} {ps : List Param}
    {b : Expr} {onlyBool : Bool} (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    propOuterCheck ps0 ps (asmChain qs b) onlyBool
      (ps0.map Prod.snd ++ lifts [] qs) (.Forall ps b) = true := by
  have hcs : (lifts [] qs).isEmpty = false := by
    cases qs with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hq : (qs.map (false, ·)).all
      (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
    List.all_eq_true.mpr fun pq hm => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact freeOf_bool (hf q hq)
  have hlen : (lifts [] qs).length = (qs.map (false, ·)).length := by
    rw [lifts_length, List.length_map]
  unfold propOuterCheck
  rw [stripPrefix_self_append]
  dsimp only
  rw [hlen, ← pAsmChain_false, peelP_chain]
  have hpm := propMatchStep_bool_lifts onlyBool [] qs
  simp only [List.map_nil] at hpm
  simp only [hcs, Bool.not_false, hpm, exprEq_self, hq, hin, Bool.and_self]

private theorem propOuterCheck_bool_direct_gen {ps0 : List (Bool × Expr)} {qs : List Expr}
    {ps : List Param} {b : Expr} {onlyBool : Bool} (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    propOuterCheck ps0 ps (asmChain qs b) onlyBool
      (ps0.map Prod.snd ++ qs) (.Forall ps b) = true := by
  have h := propOuterCheck_direct_gen (ps0 := ps0) (pqs := qs.map (false, ·)) (b := b)
    (onlyBool := onlyBool) (by intro hn; exact hne (by simpa using hn))
    (fun _ pq hm => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm; rfl)
    (fun pq hm => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact hf q hq) hin
  simpa [pAsmChain_false, List.map_map, Function.comp_def] using h

theorem lift_prop_asm_prop_gen (Fs : List Fact) (p : Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: pqs.map Prod.snd)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: pqs.map Prod.snd)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(true, p)], propOuterPrefixes_self_mem true p,
      propOuterCheck_direct_gen hne (fun h => by cases h) hf hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_prop_lifts_gen (Fs : List Fact) (p : Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: propLifts [] pqs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: propLifts [] pqs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(true, p)], propOuterPrefixes_self_mem true p,
      propOuterCheck_propLifts_gen hne hf hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_prop_flat_lifts (Fs : List Fact) (es : List Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (.PropAssume (.PropAnd es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ propLifts [] pqs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.PropAssume (.PropAnd es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ propLifts [] pqs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (true, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (true, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using propOuterCheck_propLifts_gen (ps0 := es.map (true, ·)) hne hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_prop_lifts (Fs : List Fact) (p : Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: propLifts [] pqs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: propLifts [] pqs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(false, p)], propOuterPrefixes_self_mem false p,
      propOuterCheck_propLifts_gen hne hf hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_prop_flat (Fs : List Fact) (es : List Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume (.And es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ pqs.map Prod.snd)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume (.And es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ pqs.map Prod.snd)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (false, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (false, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using
      propOuterCheck_direct_gen (ps0 := es.map (false, ·)) hne (fun h => by cases h) hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_prop_flat_lifts (Fs : List Fact) (es : List Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume (.And es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ propLifts [] pqs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume (.And es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ propLifts [] pqs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (false, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (false, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using propOuterCheck_propLifts_gen (ps0 := es.map (false, ·)) hne hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_prop_and_direct (Fs : List Fact) (p : Expr) (ps : List Param)
    (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (p :: qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (p :: qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(false, p)], propOuterPrefixes_self_mem false p,
      propOuterCheck_bool_direct_gen (ps0 := [(false, p)]) (onlyBool := true) hne hf hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_prop_and_flat (Fs : List Fact) (es : List Expr) (ps : List Param)
    (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (es ++ qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (es ++ qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (false, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (false, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using
      propOuterCheck_bool_direct_gen (ps0 := es.map (false, ·)) (onlyBool := true) hne hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_prop_and_flat_lifts (Fs : List Fact) (es : List Expr)
    (ps : List Param) (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (es ++ lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (es ++ lifts [] qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (false, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (false, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using
      propOuterCheck_bool_lifts_gen (ps0 := es.map (false, ·)) (onlyBool := true) hne hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_bool_direct (Fs : List Fact) (p : Expr) (ps : List Param)
    (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(false, p)], propOuterPrefixes_self_mem false p,
      propOuterCheck_bool_direct_gen (ps0 := [(false, p)]) (onlyBool := true) hne hf hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_to_bool_lifts (Fs : List Fact) (p : Expr) (ps : List Param)
    (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(false, p)], propOuterPrefixes_self_mem false p,
      propOuterCheck_bool_lifts_gen (ps0 := [(false, p)]) (onlyBool := true) hne hf hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bool_flat_direct (Fs : List Fact) (es : List Expr) (ps : List Param)
    (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hf : ∀ q ∈ qs, FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.Assume (.And (es ++ qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.Assume (.And (es ++ qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (false, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (false, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using
      propOuterCheck_bool_direct_gen (ps0 := es.map (false, ·)) (onlyBool := true) hne hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bare_many_gen (Fs : List Fact) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    apply Bool.or_eq_true_iff.mpr; left
    simpa using propOuterCheck_direct_gen (ps0 := []) hne (fun h => by cases h) hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bare_lifts_gen (Fs : List Fact) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hf : ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    apply Bool.or_eq_true_iff.mpr; left
    simpa using propOuterCheck_propLifts_gen (ps0 := []) hne hf hin
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_prop_asm_bare_one_gen (Fs : List Fact) (ps : List Param) (fl : Bool) (q b : Expr)
    (hf : FreeOf ps q) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (pAsmChain [(fl, q)] b))
      (.PropAssume q (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Forall ps (pAsmChain [(fl, q)] b))
      (.PropAssume q (.Forall ps b)) = true := by
    unfold liftPropAsm
    apply Bool.or_eq_true_iff.mpr; right
    cases fl <;> simp [peelP, pAsmChain, exprEq_self, freeOf_bool hf, hin]
  rw [truthCheck_liftAssumptions]; simp [hc]

/-! ## `liftForallChain` with exact `FreeOf` condition -/

theorem lift_forall_chain_prop_one_gen (Fs : List Fact) (pss : List (List Param)) (fl : Bool)
    (q b : Expr) (hne : pss ≠ [])
    (hf : ∀ ps ∈ pss, FreeOf ps q) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (forallChain pss (pAsmChain [(fl, q)] b))
      (.PropAssume q (forallChain pss b)) = true := by
  have hm := matchForallPrefix_chain pss (pAsmChain [(fl, q)] b) b hne
    (matchForallPrefix_pAsmChain_none (by simp))
  have hall : pss.all (fun ps => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
    List.all_eq_true.mpr fun ps hps => freeOf_bool (hf ps hps)
  have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
  have hc : liftForallChain Fs (forallChain pss (pAsmChain [(fl, q)] b))
      (.PropAssume q (forallChain pss b)) = true := by
    unfold liftForallChain
    dsimp only
    rw [hm]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; right
    cases fl <;> simp [peelP, pAsmChain, exprEq_self, hall, hinh]
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_forall_chain_prop_many_gen (Fs : List Fact) (pss : List (List Param))
    (pqs : List (Bool × Expr)) (b : Expr) (hpss : pss ≠ []) (hpqs : pqs ≠ [])
    (hf : ∀ ps ∈ pss, ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (forallChain pss b)) = true := by
  have hm := matchForallPrefix_chain pss (pAsmChain pqs b) b hpss
    (matchForallPrefix_pAsmChain_none hpqs)
  have hne : (pqs.map Prod.snd).isEmpty = false := by
    cases pqs with
    | nil => exact absurd rfl hpqs
    | cons _ _ => rfl
  have hall : pss.all (fun ps => pqs.all
      (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2)) = true :=
    List.all_eq_true.mpr fun ps hps => List.all_eq_true.mpr fun pq hpq =>
      freeOf_bool (hf ps hps pq hpq)
  have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
  have hc : liftForallChain Fs (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (forallChain pss b)) = true := by
    unfold liftForallChain
    dsimp only
    rw [hm]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    rw [List.length_map, peelP_chain]
    simp only [hne, Bool.not_false, exprEq_self,
      propMatchStep_map_snd false [] pqs (fun h => by cases h), hall, hinh, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_forall_chain_prop_lifts_gen (Fs : List Fact) (pss : List (List Param))
    (pqs : List (Bool × Expr)) (b : Expr) (hpss : pss ≠ []) (hpqs : pqs ≠ [])
    (hf : ∀ ps ∈ pss, ∀ pq ∈ pqs, FreeOf ps pq.2) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (forallChain pss b)) = true := by
  have hm := matchForallPrefix_chain pss (pAsmChain pqs b) b hpss
    (matchForallPrefix_pAsmChain_none hpqs)
  have hne : (propLifts [] pqs).isEmpty = false := by
    cases pqs with
    | nil => exact absurd rfl hpqs
    | cons _ _ => rfl
  have hall : pss.all (fun ps => pqs.all
      (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2)) = true :=
    List.all_eq_true.mpr fun ps hps => List.all_eq_true.mpr fun pq hpq =>
      freeOf_bool (hf ps hps pq hpq)
  have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
  have hc : liftForallChain Fs (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (forallChain pss b)) = true := by
    unfold liftForallChain
    dsimp only
    rw [hm]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    rw [propLifts_length, peelP_chain]
    simp only [hne, Bool.not_false, exprEq_self, propMatchStep_propLifts [] pqs, hall, hinh,
      Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_forall_chain_bool_one_gen (Fs : List Fact) (pss : List (List Param)) (q b : Expr)
    (hne : pss ≠ []) (hf : ∀ ps ∈ pss, FreeOf ps q) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (forallChain pss (asmChain [q] b))
      (.Assume q (forallChain pss b)) = true := by
  have hm := matchForallPrefix_chain pss (asmChain [q] b) b hne
    (matchForallPrefix_asmChain_none (by simp))
  have hall : pss.all (fun ps => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
    List.all_eq_true.mpr fun ps hps => freeOf_bool (hf ps hps)
  have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
  have hc : liftForallChain Fs (forallChain pss (asmChain [q] b))
      (.Assume q (forallChain pss b)) = true := by
    unfold liftForallChain
    dsimp only
    rw [hm]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; right
    simp [LiftAsm.peel, asmChain, exprEq_self, hall, hinh]
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_forall_chain_bool_and_gen (Fs : List Fact) (pss : List (List Param))
    (qs : List Expr) (b : Expr) (hpss : pss ≠ []) (hqs : qs ≠ [])
    (hf : ∀ ps ∈ pss, ∀ q ∈ qs, FreeOf ps q) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (forallChain pss (asmChain qs b))
      (.Assume (.And qs) (forallChain pss b)) = true := by
  have hm := matchForallPrefix_chain pss (asmChain qs b) b hpss
    (matchForallPrefix_asmChain_none hqs)
  have hne : qs.isEmpty = false := by
    cases qs with
    | nil => exact absurd rfl hqs
    | cons _ _ => rfl
  have hall : pss.all (fun ps => qs.all
      (fun q => avoids (param_ids ps) q || offX (param_ids ps) q)) = true :=
    List.all_eq_true.mpr fun ps hps => List.all_eq_true.mpr fun q hq =>
      freeOf_bool (hf ps hps q hq)
  have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
  have hc : liftForallChain Fs (forallChain pss (asmChain qs b))
      (.Assume (.And qs) (forallChain pss b)) = true := by
    unfold liftForallChain
    dsimp only
    rw [hm]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    rw [peel_chain]
    simp only [hne, Bool.not_false, exprEq_self, Bool.or_true, hall, hinh, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

theorem lift_forall_chain_bool_lifts_gen (Fs : List Fact) (pss : List (List Param))
    (qs : List Expr) (b : Expr) (hpss : pss ≠ []) (hqs : qs ≠ [])
    (hf : ∀ ps ∈ pss, ∀ q ∈ qs, FreeOf ps q) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (forallChain pss (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (forallChain pss b)) = true := by
  have hm := matchForallPrefix_chain pss (asmChain qs b) b hpss
    (matchForallPrefix_asmChain_none hqs)
  have hne : (lifts [] qs).isEmpty = false := by
    cases qs with
    | nil => exact absurd rfl hqs
    | cons _ _ => rfl
  have hall : pss.all (fun ps => qs.all
      (fun q => avoids (param_ids ps) q || offX (param_ids ps) q)) = true :=
    List.all_eq_true.mpr fun ps hps => List.all_eq_true.mpr fun q hq =>
      freeOf_bool (hf ps hps q hq)
  have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
  have hc : liftForallChain Fs (forallChain pss (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (forallChain pss b)) = true := by
    unfold liftForallChain
    dsimp only
    rw [hm]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    rw [lifts_length, peel_chain]
    simp only [hne, Bool.not_false, exprEq_self, Bool.true_or, hall, hinh, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

/-! ## `liftConn` exact characterization (partial functions) -/

theorem truthCheck_liftAssumptions_partial (Fs : List Fact) (t t' : Expr) :
    truthCheck false "lift-assumptions" Fs t t' = liftConn Fs t t' := by
  rw [truthCheck_liftAssumptions]
  simp

theorem truthCheck_liftConn_iff (Fs : List Fact) (t t' : Expr) :
    truthCheck false "lift-assumptions" Fs t t' = true ↔
      (∃ a q b, t = .PropImplies a (.PropAssume q b) ∧
        t' = .PropAssume (.PropImplies a q) (.PropImplies a b)) ∨
      (∃ a q b, t = .Implies a (.Assume q b) ∧
        t' = .Assume (.Implies a q) (.Implies a b)) ∨
      (∃ a q b, t = .PropAnd [a, .PropAssume q b] ∧
        t' = .PropAssume (.PropImplies a q) (.PropAnd [a, b])) ∨
      (∃ a q b, t = .And [a, .Assume q b] ∧
        t' = .Assume (.Implies a q) (.And [a, b])) ∨
      (∃ a q b, t = .PropAnd [.PropAssume q b, a] ∧
        t' = .PropAssume q (.PropAnd [b, a])) ∨
      (∃ a q b, t = .And [.Assume q b, a] ∧
        t' = .Assume q (.And [b, a])) := by
  rw [truthCheck_liftAssumptions_partial]
  constructor
  · intro h
    unfold liftConn at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · unfold liftConnRight at h
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
        exact Or.inl ⟨_, _, _, rfl, rfl⟩
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
        exact Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩)
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩))
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩)))
      · cases h
    · unfold liftConnLeft at h
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩))))
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))))
      · cases h
  · rintro (⟨a, q, b, rfl, rfl⟩ | ⟨a, q, b, rfl, rfl⟩ | ⟨a, q, b, rfl, rfl⟩ |
      ⟨a, q, b, rfl, rfl⟩ | ⟨a, q, b, rfl, rfl⟩ | ⟨a, q, b, rfl, rfl⟩)
    · simp [liftConn, liftConnRight, exprEq_self]
    · simp [liftConn, liftConnRight, exprEq_self]
    · simp [liftConn, liftConnRight, exprEq_self]
    · simp [liftConn, liftConnRight, exprEq_self]
    · simp [liftConn, liftConnLeft, exprEq_self]
    · simp [liftConn, liftConnLeft, exprEq_self]

end Inox.Steps.AcceptsLift
