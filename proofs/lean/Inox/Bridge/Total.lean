/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.NoStuck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Operations that have a value on every value of their types

The operations on maps compare keys. At the types whose values the semantics compares (`EqTy`) they
always have a value, as those on sets do (`Inox.Bridge.NoStuck`), and so does the selection of a component of a tuple,
or of a field of the constructor that a value has.
-/

namespace Inox.Bridge
open Inox.Semantics Inox.FMono

theorem nth_ok : ∀ {vs : List Value} {i : Int}, 1 ≤ i → (i - 1).toNat < vs.length →
    ∃ v, nth vs i = .Ok v
  | [], _, _, h => by simp at h
  | v :: vs, i, h1, h2 => by
    rw [nth]
    by_cases hi : i = 1
    · exact ⟨v, by simp [hi]⟩
    · rw [dite_eq_right hi]
      apply nth_ok (by omega)
      simp only [List.length_cons] at h2
      omega

/-- The selection of the field of index `j` of a constructor that has it. -/
theorem select_field_ok : ∀ {fs : List (Id × Ty)} {vs : List Value} {j : Nat} {x : Id} {T : Ty},
    vs.length = fs.length → fs[j]? = some (x, T) →
    ∃ v, select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok v
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | (g, U) :: fs, v :: vs, j, x, T, hl, hj => by
    rw [List.map_cons, select_field]
    by_cases hg : g = x
    · exact ⟨v, by simp [hg]⟩
    · rw [dite_eq_right hg]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        exact absurd hj.1 hg
      | succ j => exact select_field_ok (by simpa using hl) (by simpa using hj)

section Maps
variable [FunTyping] [FunCodes] {D : List Data} {O : Oracle} {fuel : Int}
  (hD : DataOk D) (hO : O.Sound) (P : Program) (hPD : ProgData D P) {A : Ty}
  (hE : EqTy D A)

include hD hO hPD hE

theorem map_put_total {k v : Value} (hk : HasV D k A) {xs : List MapEntry}
    (h : ∀ e ∈ xs, HasV D (entKey e) A) : ∃ ys, map_put O P fuel xs k v = .Ok ys := by
  have hr : ∀ xs : List MapEntry, (∀ e ∈ xs, HasV D (entKey e) A) →
      ∃ ys, map_remove O P fuel xs k = .Ok ys := by
    intro xs
    induction xs with
    | nil => intro _; rw [map_remove]; exact ⟨_, rfl⟩
    | cons e xs ih =>
      intro h
      obtain ⟨x, w⟩ := e
      obtain ⟨ys, hys⟩ := ih fun e he => h e (.tail _ he)
      have hx : HasV D x A := h _ (.head _)
      rw [map_remove, value_eq_hasV hD hO P hPD hE hx hk]
      dsimp only
      split
      · exact ⟨_, hys⟩
      · rw [hys]; exact ⟨_, rfl⟩
  obtain ⟨ys, hys⟩ := hr xs h
  rw [map_put, hys]
  exact ⟨_, rfl⟩

end Maps

end Inox.Bridge
