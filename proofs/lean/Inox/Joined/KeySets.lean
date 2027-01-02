/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
public import Inox.FEval
public import Inox.Lowered.Eval
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Sets of values that are compared by keys

The semantics compares the values of sets of some types by their SMT values: the equality of two sets of
such values is that of the sets of their keys. `setUnfold_eval` and `setUnfold_eval_self` evaluate the
unfolded typing of a set, `(ite (= q ∅) true (assume (= q (∪ {e} rest)) b))`, where its element and its
rest have values of the set.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-! ## Sets of values that are compared by keys -/

section
variable {O : Oracle} {P : Program} {m : Int} {β : Type} {κ : Value → β} {L : Value → Prop}

/-- The values of `L` have no function values, and the semantics compares them by their keys `κ`. -/
structure KeyEq (O : Oracle) (P : Program) (m : Int) (κ : Value → β) (L : Value → Prop) : Prop where
  noFn : ∀ a, L a → contains_function a = false
  eq : ∀ a b, L a → L b → ∃ c, O.value_eq P m a b = .Ok c ∧ (c = true ↔ κ a = κ b)

theorem KeyEq.contains (hO : O.Sound) (hK : KeyEq O P m κ L) {v : Value} (hv : L v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, L x) →
      ∃ c, O.set_contains P m xs v = .Ok c ∧ (c = true ↔ κ v ∈ xs.map κ)
  | [], _ => ⟨false, by rw [hO.set_contains], by simp⟩
  | x :: xs, h => by
    obtain ⟨c, hc, hk⟩ := hK.eq x v (h x (.head _)) hv
    rw [hO.set_contains]
    simp only [hc]
    cases c with
    | true => exact ⟨true, by simp, by simp [hk.mp rfl]⟩
    | false =>
      obtain ⟨c', hc', hk'⟩ := KeyEq.contains hO hK hv fun y hy => h y (.tail _ hy)
      have : κ v ≠ κ x := fun e => by simpa using hk.mpr e.symm
      exact ⟨c', by simpa using hc', by simp [hk', this]⟩

theorem KeyEq.insert (hO : O.Sound) (hK : KeyEq O P m κ L) {v : Value} (hv : L v) {xs : List Value}
    (h : ∀ x ∈ xs, L x) : ∃ ys, set_insert O P m xs v = .Ok ys ∧ (∀ y ∈ ys, L y) ∧
      ∀ k, k ∈ ys.map κ ↔ k = κ v ∨ k ∈ xs.map κ := by
  obtain ⟨c, hc, hk⟩ := KeyEq.contains hO hK hv h
  unfold set_insert
  simp only [hK.noFn v hv, Inox.without_functions_eq fun x hx => hK.noFn x (h x hx), hc,
    Bool.false_eq_true, dite_false]
  cases c with
  | true =>
    refine ⟨xs, by simp, h, fun k => ⟨.inr, ?_⟩⟩
    rintro (rfl | h)
    · exact hk.mp rfl
    · exact h
  | false =>
    refine ⟨v :: xs, by simp, fun y hy => ?_, fun k => by simp⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact h y hy

theorem KeyEq.insertAll (hO : O.Sound) (hK : KeyEq O P m κ L) :
    ∀ {vs xs : List Value}, (∀ x ∈ vs, L x) → (∀ x ∈ xs, L x) →
      ∃ ys, set_insert_all O P m xs vs = .Ok ys ∧ (∀ y ∈ ys, L y) ∧
        ∀ k, k ∈ ys.map κ ↔ k ∈ vs.map κ ∨ k ∈ xs.map κ
  | [], xs, _, h => ⟨xs, by rw [set_insert_all], h, by simp⟩
  | v :: vs, xs, hv, h => by
    obtain ⟨ys, h1, h2, h3⟩ := KeyEq.insert hO hK (hv v (.head _)) h
    obtain ⟨zs, g1, g2, g3⟩ := KeyEq.insertAll hO hK (fun x hx => hv x (.tail _ hx)) h2
    refine ⟨zs, by rw [set_insert_all, h1]; exact g1, g2, fun k => ?_⟩
    rw [g3, h3, List.map_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩

theorem KeyEq.subset (hO : O.Sound) (hK : KeyEq O P m κ L) {ys : List Value} (hy : ∀ y ∈ ys, L y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, L x) →
      ∃ c, O.subset P m xs ys = .Ok c ∧ (c = true ↔ ∀ k ∈ xs.map κ, k ∈ ys.map κ)
  | [], _ => ⟨true, by rw [hO.subset], by simp⟩
  | x :: xs, h => by
    obtain ⟨c, hc, hk⟩ := KeyEq.contains hO hK (h x (.head _)) hy
    rw [hO.subset]
    simp only [hc]
    cases c with
    | false => exact ⟨false, by simp, iff_of_false (by simp) fun h =>
      absurd (hk.mpr (h _ (.head _))) (by simp)⟩
    | true =>
      obtain ⟨c', hc', hk'⟩ := KeyEq.subset hO hK hy fun y hy => h y (.tail _ hy)
      refine ⟨c', by simpa using hc', ?_⟩
      rw [hk', List.map_cons, List.forall_mem_cons]
      exact ⟨fun h => ⟨hk.mp rfl, h⟩, And.right⟩

/-- Sets are equal where they have the same keys. -/
theorem KeyEq.set (hO : O.Sound) (hK : KeyEq O P m κ L) {A B : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, L x) (hy : ∀ y ∈ ys, L y) : ∃ c, O.value_eq P m (.SetV A xs) (.SetV B ys) = .Ok c ∧
      (c = true ↔ ∀ k, k ∈ xs.map κ ↔ k ∈ ys.map κ) := by
  obtain ⟨c, hc, hk⟩ := KeyEq.subset hO hK hy hx
  obtain ⟨c', hc', hk'⟩ := KeyEq.subset hO hK hx hy
  rw [hO.value_eq]
  simp only [hc, hc']
  cases c with
  | false =>
    exact ⟨false, by simp, iff_of_false (by simp) fun h => by simpa using hk.mpr fun k => (h k).mp⟩
  | true =>
    refine ⟨c', by simp, hk'.trans ⟨fun h k => ⟨hk.mp rfl k, h k⟩, fun h k => (h k).mpr⟩⟩

/-- **The unfolded typing of a set** `q` holds where the set is empty, or where its element `e` and its rest
`rest` are the first of its elements and the set of the others and what `b` states of these holds. -/
theorem setUnfold_eval {A : Asm} {G : Graph} (hO : O.Sound) (hK : KeyEq O P m κ L) {bs : List Binding}
    {q : Expr} {e rest : Id} {B0 B1 : Ty} {b : Expr} {B : Ty} {xs : List Value}
    (hq : fevalA A G O P m (.Env [] bs) q = .Ok (.SetV B xs)) (hL : ∀ x ∈ xs, L x)
    (hne : xs ≠ [] → ∃ x xs' B', xs = x :: xs' ∧ lookup_var bs e = .Ok x ∧
      lookup_var bs rest = .Ok (.SetV B' xs') ∧ fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals q (.FiniteSet [] B0))
      (.BooleanLiteral true) (.Assume (.Equals q
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true := by
  have hV : ∀ y, fevalA A G O P m (.Env [] bs) (.Variable y) = lookup_var bs y := fun y => by
    rw [fevalA]; rfl
  have hF : ∀ B, fevalA A G O P m (.Env [] bs) (.FiniteSet [] B) = .Ok (.SetV (O.resolve [] B) []) :=
    fun B => by rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hEq : ∀ l r a c, fevalA A G O P m (.Env [] bs) l = .Ok a →
      fevalA A G O P m (.Env [] bs) r = .Ok c →
      fevalA A G O P m (.Env [] bs) (.Equals l r) = (match O.value_eq P m a c with
        | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    intro l r a c hl hr
    rw [fevalA, hl, hr]
    rfl
  have hc0 := hEq _ _ _ _ hq (hF B0)
  obtain ⟨c, hc, hk⟩ := hK.set hO (A := B) (B := O.resolve [] B0) hL (ys := []) (by simp)
  rw [hc] at hc0
  cases xs with
  | nil =>
    obtain rfl : c = true := hk.mpr (by simp)
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  | cons x0 xs0 =>
    obtain ⟨x, xs, B', he0, he, hr, hb⟩ := hne (by simp)
    obtain ⟨rfl, rfl⟩ := List.cons.inj he0
    have hcf : c = false := Bool.eq_false_iff.mpr fun h => by
      have := (hk.mp h (κ x0)).mp (.head _)
      cases this
    subst hcf
    obtain ⟨ks, h1, h2, h3⟩ := hK.insert hO (hL x0 (.head _)) (xs := []) (by simp)
    obtain ⟨ks2, g1, g2, g3⟩ := hK.insertAll hO (fun y hy => hL y (.tail _ hy)) h2
    have hadd : feval_setA A G O P m (.Env [] bs) (.SetAdd (.FiniteSet [] B1) (.Variable e)) =
        .Ok (.SetV (O.resolve [] B1) ks) := by
      rw [feval_setA, fevalA, feval_setA, hF, hV, he]
      dsimp only [set_elems]
      rw [h1]
      rfl
    have hun : fevalA A G O P m (.Env [] bs)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest)) =
        .Ok (.SetV (O.resolve [] B1) ks2) := by
      rw [fevalA, hadd, feval_setA, hV, hr]
      dsimp only [set_elems]
      rw [g1]
      rfl
    have hc1 := hEq _ _ _ _ hq hun
    obtain ⟨c', hc', hk'⟩ := hK.set hO (A := B) (B := O.resolve [] B1) hL g2
    obtain rfl : c' = true := hk'.mpr fun k => by
      rw [g3, h3]
      simp only [List.map_cons, List.mem_cons, List.map_nil, List.not_mem_nil, or_false]
      exact or_comm
    rw [hc'] at hc1
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, feval_boolA, hc1]
    simp [hb]

/-- `setUnfold_eval`, where the rest of the set is the set itself, of which the element is one. -/
theorem setUnfold_eval_self {A : Asm} {G : Graph} (hO : O.Sound) (hK : KeyEq O P m κ L) {bs : List Binding}
    {q : Expr} {e rest : Id} {B0 B1 : Ty} {b : Expr} {B : Ty} {xs : List Value}
    (hq : fevalA A G O P m (.Env [] bs) q = .Ok (.SetV B xs)) (hL : ∀ x ∈ xs, L x)
    (hne : xs ≠ [] → ∃ x B', x ∈ xs ∧ lookup_var bs e = .Ok x ∧
      lookup_var bs rest = .Ok (.SetV B' xs) ∧ fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals q (.FiniteSet [] B0))
      (.BooleanLiteral true) (.Assume (.Equals q
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true := by
  have hV : ∀ y, fevalA A G O P m (.Env [] bs) (.Variable y) = lookup_var bs y := fun y => by
    rw [fevalA]; rfl
  have hF : ∀ B, fevalA A G O P m (.Env [] bs) (.FiniteSet [] B) = .Ok (.SetV (O.resolve [] B) []) :=
    fun B => by rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hEq : ∀ l r a c, fevalA A G O P m (.Env [] bs) l = .Ok a →
      fevalA A G O P m (.Env [] bs) r = .Ok c →
      fevalA A G O P m (.Env [] bs) (.Equals l r) = (match O.value_eq P m a c with
        | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    intro l r a c hl hr
    rw [fevalA, hl, hr]
    rfl
  have hc0 := hEq _ _ _ _ hq (hF B0)
  obtain ⟨c, hc, hk⟩ := hK.set hO (A := B) (B := O.resolve [] B0) hL (ys := []) (by simp)
  rw [hc] at hc0
  cases xs with
  | nil =>
    obtain rfl : c = true := hk.mpr (by simp)
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  | cons x0 xs0 =>
    obtain ⟨x, B', hx, he, hr, hb⟩ := hne (by simp)
    have hcf : c = false := Bool.eq_false_iff.mpr fun h => by
      have := (hk.mp h (κ x0)).mp (.head _)
      cases this
    subst hcf
    obtain ⟨ks, h1, h2, h3⟩ := hK.insert hO (hL x hx) (xs := []) (by simp)
    obtain ⟨ks2, g1, g2, g3⟩ := hK.insertAll hO hL h2
    have hadd : feval_setA A G O P m (.Env [] bs) (.SetAdd (.FiniteSet [] B1) (.Variable e)) =
        .Ok (.SetV (O.resolve [] B1) ks) := by
      rw [feval_setA, fevalA, feval_setA, hF, hV, he]
      dsimp only [set_elems]
      rw [h1]
      rfl
    have hun : fevalA A G O P m (.Env [] bs)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest)) =
        .Ok (.SetV (O.resolve [] B1) ks2) := by
      rw [fevalA, hadd, feval_setA, hV, hr]
      dsimp only [set_elems]
      rw [g1]
      rfl
    have hc1 := hEq _ _ _ _ hq hun
    obtain ⟨c', hc', hk'⟩ := hK.set hO (A := B) (B := O.resolve [] B1) hL g2
    obtain rfl : c' = true := hk'.mpr fun k => by
      rw [g3, h3]
      simp only [List.map_nil, List.not_mem_nil, or_false]
      constructor
      · exact .inl
      · rintro (h | rfl)
        · exact h
        · exact List.mem_map_of_mem hx
    rw [hc'] at hc1
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, feval_boolA, hc1]
    simp [hb]

/-- The unfolded typing of a set that names its rest only, `(ite (= q ∅) true b)`, holds where `b`
holds of the sets that are not empty. -/
theorem setUnfold_eval_plain {A : Asm} {G : Graph} (hO : O.Sound) (hK : KeyEq O P m κ L) {bs : List Binding}
    {q : Expr} {B0 : Ty} {b : Expr} {B : Ty} {xs : List Value}
    (hq : fevalA A G O P m (.Env [] bs) q = .Ok (.SetV B xs)) (hL : ∀ x ∈ xs, L x)
    (hne : xs ≠ [] → fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals q (.FiniteSet [] B0))
      (.BooleanLiteral true) b) = .Ok true := by
  have hF : fevalA A G O P m (.Env [] bs) (.FiniteSet [] B0) = .Ok (.SetV (O.resolve [] B0) []) := by
    rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hc0 : fevalA A G O P m (.Env [] bs) (.Equals q (.FiniteSet [] B0)) = (match O.value_eq P m
      (.SetV B xs) (.SetV (O.resolve [] B0) []) with
      | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    rw [fevalA, hq, hF]
    rfl
  obtain ⟨c, hc, hk⟩ := hK.set hO (A := B) (B := O.resolve [] B0) hL (ys := []) (by simp)
  rw [hc] at hc0
  cases xs with
  | nil =>
    obtain rfl : c = true := hk.mpr (by simp)
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  | cons x0 xs0 =>
    have hcf : c = false := Bool.eq_false_iff.mpr fun h => by
      have := (hk.mp h (κ x0)).mp (.head _)
      cases this
    subst hcf
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    simp [hne (by simp)]

end

section
variable [FunCodes] [FunTyping] {O : Oracle} {P : Program} {D : List Data}

theorem keyEq_hasV (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {A : Ty} (hE : EqTy D A) (m : Int) :
    KeyEq O P m (trV D) (HasV D · A) where
  noFn _ h := no_closure_hasV hE h
  eq _ _ ha hb := ⟨_, value_eq_hasV hD hO P hPD hE ha hb, by simp⟩

end

end Inox.Joined
