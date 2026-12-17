/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Joined.LamTR

/-!
# Lowering values along their types

Codes of function values are taken at the type at which the query uses them (`chainCode`), so
the lowering of a value follows its type: a closure of a function type `T` is lowered to its
code at `T`, and the components of tuples and the fields of data values are lowered at their
types (`ctorTys`). Where the type doesn't match the value, the value is lowered as `lowerV`
lowers it, with codes at that type. Values without function values are lowered alike with any
codes (`lowerV_noClo`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The value of the query of a value `v` of the type `T`, with the codes `cd T` of function
values at their types. -/
noncomputable def lowerT (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) : Ty → Value → Value
  | .FunctionType Ts U, .ClosureV ps b e => .IntV (cd (.FunctionType Ts U) (.ClosureV ps b e))
  | .TupleType Ts, .TupleV vs => .TupleV (lowerTs cs ss cd K Ts vs)
  | .ADTType s tps, .ADTV c t vs => match ctorTys cs ss s tps c with
    | some Fs => .ADTV ((K c).getD c) [] (lowerTs cs ss cd K Fs vs)
    | none => lowerV (cd (.ADTType s tps)) K (.ADTV c t vs)
  | T, v => lowerV (cd T) K v

/-- `lowerT` position by position. -/
noncomputable def lowerTs (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) : List Ty → List Value → List Value
  | T :: Ts, v :: vs => lowerT cs ss cd K T v :: lowerTs cs ss cd K Ts vs
  | _, vs => lowerVs (cd .UnitType) K vs
end

mutual
/-- Values without function values are lowered alike with every codes. -/
theorem lowerV_noClo (cd cd' : Value → Int) (K : Id → Option Id) :
    ∀ v : Value, has_closure v = false → lowerV cd K v = lowerV cd' K v
  | .ClosureV .., h => by simp [has_closure] at h
  | .TupleV vs, h => by
    simp only [has_closure] at h; simp only [lowerV, lowerVs_noClo cd cd' K vs h]
  | .ADTV c t vs, h => by
    simp only [has_closure] at h; simp only [lowerV, lowerVs_noClo cd cd' K vs h]
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .SetV _ _, _ | .BagV _ _, _
  | .MapV _ _ _ _, _ | .PropV _ _, _ => by simp [lowerV]

theorem lowerVs_noClo (cd cd' : Value → Int) (K : Id → Option Id) :
    ∀ vs : List Value, any_has_closure vs = false → lowerVs cd K vs = lowerVs cd' K vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at h
    simp only [lowerVs, lowerV_noClo cd cd' K v h.1, lowerVs_noClo cd cd' K vs h.2]
end

end Inox.Joined
