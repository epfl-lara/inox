/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmCheck
import all Inox.Semantics

@[expose] public section

/-!
# Programs whose assumptions hold alike of equal function values

What the functions of a program assume about function values holds alike of equal ones, without a premise about it, where no
recursion reaches an assumption (`ranked`) and what is assumed type checks once (`BodiesOk`, which `bodiesB` decides):
`asmsAlike_of_bodies`. With partial functions, no sort may have an equality of its own, and what assumed quantifiers range
over ends (`AssumedEnds`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The ranks of a list are bounded. -/
theorem lookup_bounded : ∀ (r : List (Id × Nat)), ∃ B, ∀ g, (r.lookup g).getD 0 ≤ B
  | [] => ⟨0, fun _ => Nat.le_refl 0⟩
  | (x, k) :: r => by
    obtain ⟨B, h⟩ := lookup_bounded r
    refine ⟨max k B, fun g => ?_⟩
    rw [List.lookup_cons]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h g) (Nat.le_max_right _ _)

/-- **No premise about what is assumed**: where no recursion reaches an assumption, and what the bodies of the program assume type
checks once with their type parameters, it holds alike of equal function values, if what assumed quantifiers range over ends. -/
theorem asmsAlike_of_bodies {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hP : AdmitsPure O P)
    (hEq : progPartial P = true → ∀ c, sort_equality P c = none) (hN : AssumedEnds O P) {S0 S : USig} (hLL : LamsListed O P S) (hB : BodiesOk P S0 S) (h : ranked P = true) : AsmsAlike O P := by
  obtain ⟨B, hb⟩ := lookup_bounded (ranksOf (safeFns P) P).1
  exact asmsAlike_of_ranked hO hR hT hP hEq hN h
    (asmsTyped_of_ranked hLL h hb (foAsms_of_roots hO hLL (rootsOk_of_bodies hO.toSoundRest hB)))

end Inox.Joined
