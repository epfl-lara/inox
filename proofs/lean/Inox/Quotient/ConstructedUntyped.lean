/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.ConstructedTypes
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# A value that is constructed and has no type

The invariant of the sort `S` is `forall((x: Int) => false)`. Its result is a proposition, which the
construction of a value of `S` asks the assumptions to hold: the value is constructed where they say
that it does (`constructed`), while no value of `S` has a type (`not_typed`). So what is constructed
only has its type where the assumptions are sound, and the invariants that are propositions are
known to hold where they say so.
-/

namespace Inox.Quotient.Untyped
open Inox.Semantics Inox.Bridge Inox.QEquiv

/-- `forall((x: Int) => false)`. -/
def never : Expr := .Forall [.Param "x" .IntegerType] (.BooleanLiteral false)

def prog : Program := .Program [.FunDef "never" [] ["s"] [.ADTType "S" []] .BooleanType never]
  [.Constructor "C" "S" [.Param "n" .IntegerType]] [.Sort "S" [] (some "never") none] []
  .NoFunctionEquality .TotalFunctions

/-- The value `C(z)`. -/
def value (z : Int) : Value := .ADTV "C" [] [.IntV z]

variable {O : Oracle}

/-- The value is constructed, with any graph that doesn't answer the invariant, where the assumptions
say that the proposition of the invariant holds. -/
theorem constructed (hO : O.Sound) {G : Graph} (hG : G "never" = none) (X : Asm) (z : Int)
    (hX : X.as (capture (.Env [] [.Binding "s" (value z)]) never) never = some true) :
    fconstructA X G O prog 2 (.Env [] []) "C" [] [.IntV z] = .Ok (value z) := by
  have e : O.resolve_all [] [] = [] := resolveAll_nil hO.toSoundRest []
  rw [fconstructA]
  simp only [prog, lookup_ctor, lookup_sort, dite_true, env_types, e, erase_all]
  rw [fcallA]
  simp only [hG, lookup_fun, dite_true, bind_all, bind_types, never]
  rw [fevalA]
  simp only [value, never] at hX
  simp [value, hX]

/-- The value has no type. -/
theorem not_typed {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) (env : Env) (T : List Ty)
    (z : Int) : O.has_type prog env (value z) (.ADTType "S" T) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  have hS := hT.sound hO.toSoundRest
  rw [hS.has_type _ _ _ _ (hT.has_type h)] at h
  simp only [value, prog, lookup_ctor, lookup_sort, dite_true, Bool.and_eq_true] at h
  have h := h.2.2
  rw [hS.invariant_holds _ _ _ _ _ (hT.wf (q := .invariant_holds ..) h)] at h
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, r, h1, h2⟩ := h
  rw [call] at h1
  split at h1
  · cases h1
  simp only [lookup_fun, dite_true, bind_all, never] at h1
  rw [eval] at h1
  cases h1
  have h2 : O.answer (.prop_holds prog _ never) = true := h2
  have h3 := (hT.answer (hT.wf h2)).symm.trans h2
  simp only [never, Oracle.rhsWith] at h3
  have h3 := @of_decide_eq_true _ (_) h3 [.IntV 0] 1 (.BoolV false)
  have hp : ∀ e : Env, O.answer (.params_have_types prog e [.IntV 0] [.Param "x" .IntegerType]) =
      true := fun e => hT.detC _ _ <| hT.step fun qa hq => by
    have h1 : ∀ e : Env, qa (.has_type prog e (.IntV 0) .IntegerType) = true := fun e =>
      hq.2 _ _ (hT.step fun _ _ => by simp [Oracle.rhsWith, prim_has_type])
    have h2 : ∀ e : Env, qa (.params_have_types prog e [] []) = true := fun e =>
      hq.2 _ _ (hT.step fun _ _ => by simp [Oracle.rhsWith])
    simp [Oracle.rhsWith, h1, h2]
  rw [hp] at h3
  generalize capture _ (Expr.Forall _ (.BooleanLiteral false)) = e at h3
  obtain ⟨tys, vars⟩ := e
  simp only [param_ids, bind_all, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h3
  have h3 := h3.1
  rw [eval_with] at h3
  simp [value_holds_with] at h3

end Inox.Quotient.Untyped
