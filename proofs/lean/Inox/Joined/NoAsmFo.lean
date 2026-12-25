/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerClass
public import Inox.Joined.NoAsmEval
public import Inox.Joined.FoEq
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

/-! # Values without closures assume nothing

`noAsmV S v` says that the closures of the value `v` assume nothing. It holds of the values that
have no closures (`noAsmV_of_noFn`), such as those of first-order types (`noAsmV_of_fo`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {S : Safe}

mutual
/-- Values without closures have no assumptions. -/
theorem noAsmV_of_noFn : ∀ (v : Value), contains_function v = false → noAsmV S v = true
  | .TupleV xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmVs_of_noFn xs h
  | .ADTV _ _ xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmVs_of_noFn xs h
  | .SetV _ xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmVs_of_noFn xs h
  | .BagV _ xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmBag_of_noFn xs h
  | .MapV _ _ xs d, h => by
    rw [contains_function, Bool.or_eq_false_iff] at h
    rw [noAsmV, noAsmMap_of_noFn xs h.1, noAsmV_of_noFn d h.2, Bool.and_self]
  | .ClosureV .., h => by simp [contains_function] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ | .PropV _ _, _ => by
    simp [noAsmV]

theorem noAsmVs_of_noFn : ∀ (xs : List Value), any_contains_function xs = false →
    noAsmVs S xs = true
  | [], _ => by simp [noAsmVs]
  | x :: xs, h => by
    rw [any_contains_function, Bool.or_eq_false_iff] at h
    rw [noAsmVs, noAsmV_of_noFn x h.1, noAsmVs_of_noFn xs h.2, Bool.and_self]

theorem noAsmBag_of_noFn : ∀ (xs : List BagEntry), any_contains_function_bag xs = false →
    noAsmBag S xs = true
  | [], _ => by simp [noAsmBag]
  | .BagEntry x _ :: xs, h => by
    rw [any_contains_function_bag, Bool.or_eq_false_iff] at h
    rw [noAsmBag, noAsmV_of_noFn x h.1, noAsmBag_of_noFn xs h.2, Bool.and_self]

theorem noAsmMap_of_noFn : ∀ (xs : List MapEntry), any_contains_function_map xs = false →
    noAsmMap S xs = true
  | [], _ => by simp [noAsmMap]
  | .MapEntry k v :: xs, h => by
    rw [any_contains_function_map, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
    rw [noAsmMap, noAsmV_of_noFn k h.1.1, noAsmV_of_noFn v h.1.2, noAsmMap_of_noFn xs h.2,
      Bool.and_self, Bool.and_self]
end

/-- Values of first-order types have no assumptions. -/
theorem noAsmV_of_fo {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (hT : foTy ss (foSorts cs ss) T = true) (hv : valTy cs ss T v = true) : noAsmV S v = true :=
  noAsmV_of_noFn v (fo_no_closure hT hv)

end Inox.Joined
