/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ScopedTyping
public import Inox.Joined.Stored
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
# The elements of sets and the keys of maps that equality compares as values

The values of type-checked closures of a set or a map type (`TCVA`) keep distinct elements where these
are of a type of `elemTy`: the semantics compares them as values (`value_eq_elem`), so that it finds
them distinct as well (`distinct_of_prims`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The types whose values equality compares as values. -/
def elemTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .TypeParameter _ | .BVType _ _ => true
  | _ => false

variable {A : Ask} {O : Oracle} {P : Program}

/-- Different values of such a type are different for the semantics. -/
theorem value_eq_elem (hO : O.Sound) {T : Ty} (hT : elemTy T = true) {a b : Value}
    (ha : TCVA A P T a) (hb : TCVA A P T b) (hab : a ≠ b)
    (Q : Program) (n : Int) : O.value_eq Q n a b = .Ok false := by
  cases T <;> simp only [elemTy, Bool.false_eq_true] at hT <;> cases ha <;> cases hb <;>
    rename_i ha hb <;> cases a <;> simp only [baseV, Bool.false_eq_true] at ha <;>
    cases b <;> simp only [baseV, Bool.false_eq_true] at hb <;> rw [hO.value_eq] <;>
    simp_all

theorem eq_prim_elem {T : Ty} (hT : elemTy T = true) {a : Value} (ha : TCVA A P T a) :
    eq_prim a = true := by
  cases T <;> simp only [elemTy, Bool.false_eq_true] at hT <;> cases ha <;> rename_i ha <;>
    cases a <;> simp_all [baseV, eq_prim]

theorem noFunctions_elem {T : Ty} (hT : elemTy T = true) {a : Value} (ha : TCVA A P T a) :
    contains_function a = false := by
  have := eq_prim_elem hT ha
  cases a <;> simp_all [eq_prim, contains_function]

theorem noFunctions_elems {T : Ty} (hT : elemTy T = true) : ∀ {xs : List Value}, TCVEA A P T xs →
    ∀ x ∈ xs, contains_function x = false
  | [], _ => by simp
  | _ :: _, .cons h t => List.forall_mem_cons.mpr ⟨noFunctions_elem hT h, noFunctions_elems hT t⟩

theorem not_contains_elem (hO : O.Sound) {T : Ty} (hT : elemTy T = true) {a : Value}
    (ha : TCVA A P T a) (Q : Program) (n : Int) : ∀ {xs : List Value}, TCVEA A P T xs → a ∉ xs →
      O.set_contains Q n xs a = .Ok false
  | [], _, _ => by rw [hO.set_contains]
  | x :: xs, h, hm => by
    cases h with
    | cons h t =>
    simp only [List.mem_cons, not_or] at hm
    rw [hO.set_contains]
    simp only [value_eq_elem hO hT h ha (Ne.symm hm.1),
      not_contains_elem hO hT ha Q n t hm.2]
    simp

/-- The elements that `prims_distinct` finds distinct are distinct for the semantics. -/
theorem distinct_of_prims (hO : O.Sound) {T : Ty} (hT : elemTy T = true) (Q : Program) (n : Int) :
    ∀ {xs : List Value}, TCVEA A P T xs → prims_distinct xs = true →
      distinct_values O Q n xs = .Ok true
  | [], _, _ => by rw [distinct_values]
  | x :: xs, h, hd => by
    cases h with
    | cons h t =>
    have hp := (prims_distinct_iff _).mp hd
    rw [List.pairwise_cons] at hp
    have hx : x ∉ xs := fun hm => hp.1 x hm (eq_prim_elem hT h) rfl
    have ih := distinct_of_prims hO hT Q n t ((prims_distinct_iff _).mpr hp.2)
    have hc : ¬ contains_function x = true := by simp [noFunctions_elem hT h]
    rw [distinct_values, dite_eq_right hc, without_functions_eq (noFunctions_elems hT t),
      not_contains_elem hO hT h Q n t hx]
    simp [ih]

/-- The keys of a map are of the type of its keys. -/
theorem tcve_keys {K V : Ty} : ∀ {xs : List MapEntry}, TCVMA A P K V xs → TCVEA A P K (map_keys xs)
  | _, .nil => by rw [map_keys]; exact .nil
  | _, .cons h _ t => by rw [map_keys]; exact .cons h (tcve_keys t)

end Inox.Joined
