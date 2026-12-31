/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagQuotient
import all Inox.Semantics

@[expose] public section


/-!
# The trees of the encoder of bags, read from their shape

A value of the type of trees that has the shape of the type, for any representations of the quotients in it, is a tree
whose keys have the shape of the elements (`tree_of_shape`), so two of them are equal as bags where they have equal
multiplicities at their keys (`equals_of_keys`).
-/

namespace Inox.Quotient.Bag
open Inox.Semantics Inox.Bridge
open Inox.Bags (Names)

variable {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id} (T : Theory N eq b1 b2 inv bi P)
  (hO : O.Sound) {Rep : Id → List Ty → Value → Prop}
include T hO

/-- A value of the type of trees and of its shape is a tree. -/
theorem tree_of_shape {P0 : Program} (hT : O.TypingWF P0) {A : Ty} {x : Value} (h : HasE O P A x) :
    ∀ {θ}, A = .ADTType N.bag θ → HasS O P (fieldShapes P) Rep (.adt N.bag θ) x → Trees O P N Rep θ x := by
  induction h with
  | prim h => rintro θ rfl; simp [prim_has_type] at h
  | generic | tuple | set | bag | map | clo | prop => intro θ e; cases e
  | @adt s c tps ts vs hs hf hl he ht ih =>
    intro θ e hx
    cases e
    cases hx with
    | quot h1 h2 _ => rw [T.tree_eq h1] at h2; cases h2
    | adt _ _ hf' hl' hx =>
    rcases T.trees hs with rfl | rfl | rfl
    · rw [T.fields_node] at hf; cases hf
      simp only [fieldShapes, T.fields_node, Option.map_some, shapeA, Option.some.injEq] at hf'
      subst hf'
      match vs, hl with
      | [a, l, r], _ =>
        have h1 := he (a, .IntegerType) (by simp)
        have h2 := ih (l, .ADTType N.bag [argTy N.T tps]) (by simp) rfl
          (by simpa [shapeT] using hx (l, shapeT (.ADTType N.bag [argTy N.T tps])) (by simp))
        have h3 := ih (r, .ADTType N.bag [argTy N.T tps]) (by simp) rfl
          (by simpa [shapeT] using hx (r, shapeT (.ADTType N.bag [argTy N.T tps])) (by simp))
        rw [Trees, argTy_arg] at h2 h3
        cases h1 with | prim h1 =>
        cases a <;> simp only [prim_has_type, Bool.false_eq_true] at h1
        exact .node _ _ h2 h3
    · rw [T.fields_elem] at hf; cases hf
      simp only [fieldShapes, T.fields_elem, Option.map_some, shapeA, Option.some.injEq] at hf'
      subst hf'
      match vs, hl with
      | [a, b], _ =>
        have h1 := he (b, .IntegerType) (by simp)
        cases h1 with | prim h1 =>
        cases b <;> simp only [prim_has_type, Bool.false_eq_true] at h1
        refine .elem _ (hx (a, shapeT (argTy N.T tps)) (by simp)) ?_
        obtain ⟨env, args, ht⟩ := ht
        have hP := T.bags
        have hS := T.sort
        obtain ⟨m, r, h1, h2⟩ := call_inv_of_type (k := N.elem) (n := N.bag) (ys := [N.T])
          (e := none) (f := inv) (fs := [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType])
          hT hO ht (by cases P; exact hP.2.2) (by cases P; exact hS.2.1)
        rw [inv_elem T _ _ (inv_fuel T _ h1)] at h1
        cases h1
        simpa using h2
    · rw [T.fields_leaf] at hf; cases hf
      cases vs with
      | nil => exact .leaf _
      | cons => cases hl

/-- Two trees with equal multiplicities at the keys of both are equal as bags. -/
theorem equals_of_keys (hL : Laws O P Rep) {θ : List Ty} {a b : Value} (ha : Trees O P N Rep θ a)
    (hb : Trees O P N Rep θ b) (tps : List Ty)
    (h : ∀ k ∈ keys N a ++ keys N b, mul N (eqB O P) k a = mul N (eqB O P) k b) :
    ∃ n, call O P false n eq tps [] [a, b] = .Ok (.BoolV true) :=
  (eq_iff T hO hL ha hb tps).2 fun _ hw => mul_of_keys (cmp_shape hO hL _).equiv ha hb
    (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => h k (List.mem_append_right _ hk)) hw

end Inox.Quotient.Bag
