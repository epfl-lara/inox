/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Joined.ShTy
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Sets and maps that Inox types where their kinds do

The values of a type of sets, or of maps, whose elements, or keys, are primitive or of a type
parameter are those that `OfTy` and Inox type alike (`has_type_collPlain`), as the values of the
types of `argTyOk` are: the equality of the semantics compares these elements as values, so that it
finds distinct ones distinct.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified

variable {cs : List Constructor} {ss : List ADTSort}

/-- The types of the elements and the keys that the equality of the semantics compares as values:
the integers, the Booleans, the reals, the strings, the bit-vectors and the type parameters. -/
def eqPrimTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .TypeParameter _ => true
  | .BVType _ w => decide (0 < w)
  | _ => false

/-- The types of sets of elements of `eqPrimTy`, and of maps from these to values of `argTyOk`. -/
def collPlain (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .SetType A => eqPrimTy A
  | .MapType A B => eqPrimTy A && argTyOk cs ss B
  | _ => false

theorem argTyOk_eqPrimTy {T : Ty} (h : eqPrimTy T = true) : argTyOk cs ss T = true := by
  cases T <;> simp_all [eqPrimTy, argTyOk, argTyOk0]

/-- The values of a type of `eqPrimTy` are compared as values. -/
theorem eqPrimTy_ofTy {T : Ty} (hT : eqPrimTy T = true) {v : Value} (h : OfTy cs ss T v) :
    eqPrim v = true ∧ contains_function v = false := by
  cases h <;> simp_all [eqPrimTy, eqPrim, contains_function]

open Classical in
/-- The equality of the semantics compares the values of a type of `eqPrimTy` as values. -/
theorem value_eq_eqPrimTy {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {T : Ty}
    (hT : eqPrimTy T = true) {a b : Value} (ha : OfTy cs ss T a) (hb : OfTy cs ss T b) :
    O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases ha <;> simp only [eqPrimTy, Bool.false_eq_true] at hT <;> cases hb <;> simp

open Classical in
/-- Distinct values of a type of `eqPrimTy` are distinct for the semantics. -/
theorem distinct_eqPrimTy {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {T : Ty}
    (hT : eqPrimTy T = true) {xs : List Value} (h : ∀ x ∈ xs, OfTy cs ss T x) (hn : xs.Nodup) :
    distinct_values O P fuel xs = .Ok true := by
  rw [Inox.Bridge.distinct_of_eq hO (κ := id) (fun a ha => (eqPrimTy_ofTy hT (h a ha)).2)
    fun a ha b hb => value_eq_eqPrimTy hO hT (h a ha) (h b hb), List.map_id, decide_eq_true hn]

/-- Inox types the values of the types of `collPlain`. -/
theorem has_type_collPlain {O : Oracle} (hO : O.Sound) {fns is eqs}
    (hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {vars : List Binding} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) (hT : collPlain cs ss T = true) :
    O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T = true := by
  cases T with
  | SetType A =>
    simp only [collPlain] at hT
    cases h with
    | set hx he hn =>
    exact (Inox.Lowered.has_type_set hO hTW).2 ⟨_, _, rfl, by
      simpa only [env_types, Inox.Bridge.resolve_empty hO] using he,
      fun x hm => has_type_arg hO hTW (hx x hm) (argTyOk_eqPrimTy hT), 0,
      distinct_eqPrimTy hO hT hx (hn fun x hm => (eqPrimTy_ofTy hT (hx x hm)).1)⟩
  | MapType A B =>
    simp only [collPlain, Bool.and_eq_true] at hT
    cases h with
    | map hk hw hd hek hew hn =>
    have hks : ∀ x ∈ map_keys _, OfTy cs ss A x := fun x hx =>
      let ⟨w, hm⟩ := Inox.mem_keys.1 hx; hk x w hm
    exact (Inox.Lowered.has_type_map hO hTW).2 ⟨_, _, _, _, rfl, by
      simpa only [env_types, Inox.Bridge.resolve_empty hO] using hek, by
      simpa only [env_types, Inox.Bridge.resolve_empty hO] using hew,
      has_type_arg hO hTW hd hT.2, fun a b hm =>
        ⟨has_type_arg hO hTW (hk a b hm) (argTyOk_eqPrimTy hT.1), has_type_arg hO hTW (hw a b hm) hT.2⟩,
      0, distinct_eqPrimTy hO hT.1 hks (hn fun x hm => (eqPrimTy_ofTy hT.1 (hks x hm)).1)⟩
  | _ => simp [collPlain] at hT

end Inox.Joined
