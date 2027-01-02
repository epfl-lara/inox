/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassLower
public import Inox.Joined.ExtTy
public import Inox.Quotient.Bound
import all Inox.Semantics

@[expose] public section


/-!
# The equality of values of one class

Two values of one class that hold no function value are equal to the same values, as the program's equality finds
(`value_eq_csame`), whatever the sorts of the data that they hold: this equality is a computation of the program, which
gives equal results at the values of one class. The values of first-order types are those of one normal form
(`csame_fo`), but the sorts with an equality of their own have none.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge

variable [ByResults] {O : Oracle} {P : Program}

/-- Values of one class hold function values alike. -/
theorem csame_noFn {T : Ty} {a b : Value} (h : CSame O P T a b) : contains_function a = contains_function b := by
  induction h with
  | step h =>
    obtain ⟨-, -, h | h⟩ := h
    · obtain ⟨l, h, -⟩ := h.trq world_self
      exact tr_contains_function h
    · exact Inox.Equivalent.contains_function_eqv h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Values of one class are equal to the same values**, where they hold no function value. -/
theorem value_eq_csame (off : ¬ByResults.on) (hO : O.Sound) (hR : O.Respects) {P' : Program} [EvalAdmits (.admitted O P) P] (_hT : O.TypingWF P') {T : Ty} {a b c : Value}
    (h : CSame O P T a b) (hc : TCV O P T c) (hfa : contains_function a = false)
    (hfc : contains_function c = false) {r : Bool} :
    (∃ n, O.value_eq P n c a = .Ok r) ↔ ∃ n, O.value_eq P n c b = .Ok r := by
  have hM := callMono_withAnswers (P := P) hO O.answer
  induction h with
  | step h =>
    obtain ⟨-, -, h | h⟩ := h
    · obtain ⟨l, hl, h1, h2⟩ : ∃ l, Takes (.admitted O P) P l ∧ TRq (· = O) P l T _ _ ∧ TRq (· = O) P l T _ _ := by
        cases h with
        | tr l hl h1 h2 => exact ⟨l, hl.takes, trq_mono (fun _ e => e ▸ world_self) h1, trq_mono (fun _ e => e ▸ world_self) h2⟩
        | per on _ => exact absurd on off
      have key : ∀ {x y : Value}, contains_function x = false → TRq (· = O) P l T x y →
          (∃ n, O.value_eq P n c x = .Ok r) → ∃ n, O.value_eq P n c y = .Ok r := by
        intro x y hx hxy ⟨n, hn⟩
        obtain ⟨N, _, rfl, hm⟩ := sr_hv (Ws := (· = O)) (l := l) hO.toSoundRest hM (eqResp_all hO.toSoundRest hM n) T
          (sizeOf c + sizeOf x + 1) c x c y (by omega) (by omega) ⟨tcv_tr hc, hfc⟩ ⟨hxy, hx⟩ _ hn
        exact ⟨N, hm N (Int.le_refl _)⟩
      exact ⟨key hfa h1, key ((tr_contains_function h1).symm.trans hfa) h2⟩
    · exact exists_congr fun n => by
        rw [Inox.Equivalent.value_eq_eq hR (Inox.Equivalent.eqv_refl c) h]
  | symm h ih => exact (ih ((csame_noFn h).trans hfa)).symm
  | trans h1 _ ih1 ih2 => exact (ih1 hfa).trans (ih2 ((csame_noFn h1).symm.trans hfa))

omit [ByResults] in
/-- The values of `NoFn` hold no function value. -/
theorem contains_function_of_noFn {v : Value} (h : Inox.Quotient.NoFn v) : contains_function v = false := by
  have key : ∀ {xs : List Value}, (∀ x ∈ xs, contains_function x = false) → any_contains_function xs = false := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro h
      simp [any_contains_function, h x (.head _), ih fun y hy => h y (.tail _ hy)]
  induction h with
  | @scalar v h => cases v <;> first | rfl | (simp [Inox.Equivalent.scalar] at h)
  | tup _ ih | set _ ih | adt _ ih => simpa only [contains_function] using key ih
  | @bag t xs _ ih =>
    simp only [contains_function]
    clear * - ih
    induction xs with
    | nil => rfl
    | cons e xs ihx =>
      cases e
      simp [any_contains_function_bag, ih _ _ (.head _), ihx fun x n h => ih x n (.tail _ h)]
  | @map k t xs d _ _ _ ih1 ih2 ih3 =>
    have : any_contains_function_map xs = false := by
      clear * - ih1 ih2
      induction xs with
      | nil => rfl
      | cons e xs ihx =>
        cases e
        simp [any_contains_function_map, ih1 _ _ (.head _), ih2 _ _ (.head _),
          ihx (fun x v h => ih1 x v (.tail _ h)) fun x v h => ih2 x v (.tail _ h)]
    simp [contains_function, this, ih3]

end Inox.Joined
