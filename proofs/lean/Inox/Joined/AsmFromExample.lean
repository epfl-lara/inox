/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedClosures
import all Inox.Semantics

public section

/-!
# A program whose assumption holds of its parameter

In `f(k: Int => Int) = assume(forall x: Int. k(x) > 0) 0`, evaluation comes to the assumption with the quantified type `Int`.
The theorems on the program ask that it holds alike (`AsmsAlike`) for this type, also where it is written as a type
parameter `T` that is bound to `Int` (`asmFrom_int`). They don't ask it where `T` is bound to a refinement
of `Int` (`not_asmFrom_refined`), whose predicate the answers needn't determine.
-/

namespace Inox.Joined.AsmFromExample

open Inox.Semantics

/-- `forall x: T. k(x) > 0` -/
def positive (T : Ty) : Expr :=
  .Forall [.Param "x" T] (.GreaterThan (.Application (.Variable "k") [.Variable "x"]) (.IntegerLiteral 0))

/-- `f(k: Int => Int) = assume(forall x: Int. k(x) > 0) 0` -/
def f : FunDef :=
  .FunDef "f" [] ["k"] [.FunctionType [.IntegerType] .IntegerType] .IntegerType
    (.PropAssume (positive .IntegerType) (.IntegerLiteral 0))

/-- The program of `f` alone. -/
def P (eq : FunctionEquality) (ft : FunctionTypes) : Program := .Program [f] [] [] [] eq ft

theorem progAssumes_iff {eq : FunctionEquality} {ft : FunctionTypes} {p : Expr} :
    ProgAssumes (P eq ft) p ↔ p = positive .IntegerType := by
  constructor
  · rintro (⟨_, _, _, _, _, _, hm, h⟩ | ⟨_, _, _, _, _, _, hm, -⟩)
    · cases List.mem_singleton.1 hm
      cases h with
      | here => rfl
      | kid ha h =>
        simp only [valKids, List.mem_singleton] at ha
        subst ha
        cases h with
        | kid ha => simp [valKids] at ha
    · cases hm
  · rintro rfl
    exact .inl ⟨_, _, _, _, _, _, List.mem_singleton_self _, .here⟩

/-- The premise asks about the assumption where `T` is bound to `Int`. -/
theorem asmFrom_int {eq : FunctionEquality} {ft : FunctionTypes} :
    AsmFrom (P eq ft) [.TypeBinding "T" .IntegerType []] (positive (.TypeParameter "T")) := by
  have h : (pair_expr [] [.TypeBinding "T" .IntegerType []] [] (positive .IntegerType) (positive (.TypeParameter "T"))).isSome =
      true := by
    simp [positive, pair_expr, pair_exprs, pair_params, pair_type, pair_unfold_right, bound, pair_shape, pair_var, join_pairs,
      closed_pairs, lookup_type, bind_pairs]
  obtain ⟨ps, h⟩ := Option.isSome_iff_exists.1 h
  exact ⟨_, _, _, ps, progAssumes_iff.2 rfl, h⟩

/-- The premise doesn't ask about the assumption where `T` is bound to a refinement of `Int`. -/
theorem not_asmFrom_refined {eq : FunctionEquality} {ft : FunctionTypes} {y : Id} {pred : Expr} {env : List TypeBinding} :
    ¬AsmFrom (P eq ft) [.TypeBinding "T" (.RefinementType y .IntegerType pred) env] (positive (.TypeParameter "T")) := by
  rintro ⟨p0, tys0, rho, ps, h0, h⟩
  cases progAssumes_iff.1 h0
  simp [positive, pair_expr, pair_params, pair_type, pair_unfold_right, pair_shape, join_pairs, bound, lookup_type, closed_pairs] at h

end Inox.Joined.AsmFromExample
