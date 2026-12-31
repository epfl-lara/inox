/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
import all Inox.Semantics

@[expose] public section


/-!
# The constant maps of the input next to quotients

A constant map of the input is lowered to a call of a free function of the query on its default value
(`LSig.consts`), which the graph of the query answers with the constant map of its argument
(`ConstOk`). `constsBy` is the graph that answers each of a list of such functions with `constG`, and
the others as another graph: these functions then evaluate to the constant maps of their arguments
(`constOk_of_constG`). A constant map has no keys, so that this holds whatever the keys are lowered to,
also where they are classes of quotients.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The graph that answers the functions of `cs`, each with the types of the keys and the values of its
maps, with their constant maps, and the other functions as `G`. -/
def constsBy (cs : List (Id × Ty × Ty)) (G : Graph) : Graph where
  call g := match cs.find? (·.1 == g) with
  | some (_, K, V) => some (constG K V)
  | none => G g
  app := G.app
  sel := G.sel

variable {cs : List (Id × Ty × Ty)} {G : Graph}

instance [h : G.Unfolds] : (constsBy cs G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (constsBy cs G).Reads := ⟨h.sel⟩

theorem constsBy_none {g : Id} (h : ∀ c ∈ cs, c.1 ≠ g) : constsBy cs G g = G g := by
  show (match cs.find? (·.1 == g) with
    | some (_, K, V) => some (constG K V)
    | none => G g) = G g
  rw [List.find?_eq_none.mpr fun c hc he => h c hc (by simpa using he)]

theorem constsBy_find {g : Id} {c : Id × Ty × Ty} (h : cs.find? (·.1 == g) = some c) :
    constsBy cs G g = some (constG c.2.1 c.2.2) := by
  show (match cs.find? (·.1 == g) with
    | some (_, K, V) => some (constG K V)
    | none => G g) = _
  rw [h]

/-- A function of `cs` is answered with a constant map. -/
theorem constsBy_const {g : Id} (h : cs.any (·.1 == g) = true) :
    ∃ K V, (cs.find? (·.1 == g)).map (·.2.1) = some K ∧ constsBy cs G g = some (constG K V) := by
  cases hf : cs.find? (·.1 == g) with
  | none =>
    obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
    exact absurd he (by simpa using List.find?_eq_none.mp hf c hc)
  | some c => exact ⟨_, _, rfl, constsBy_find hf⟩

/-- **The functions of `cs` evaluate to the constant maps of their arguments**, on any graph that
answers them as `constsBy` does. -/
theorem constOk_of_constG {G' : Graph} {O : Oracle} {P : Program} {g : Id} {A0 : Option Ty}
    (h : ∃ K V, (∀ K', A0 = some K' → K = K') ∧ G' g = some (constG K V)) : ConstOk G' O P g A0 := by
  obtain ⟨K, V, hA, h⟩ := h
  exact constOk_graph h hA

end Inox.Lowered
