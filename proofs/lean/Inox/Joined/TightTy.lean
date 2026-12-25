/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ByResults
public import Inox.Joined.LamTR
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
# Types whose functions are all total

Where functions are total, the semantics types a function value only if it terminates at the arguments
of its type. The function values of a type with refined parameters needn't outside of the refinements,
and their codes are at the type without them, which `ByResults.looses` lists. At the types that
are made of none of these (`tightTy`), the semantics gives exactly the values of the classes by
results.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The type `T` is made of no types of functions of `lo` (`looseUp`), whose function values needn't terminate, given the constructors `cs`
and the sorts `ss`. Where there are such types, those of the fields of datatypes aren't looked at: these are
first-order ones only. -/
def tightTy (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => !looseUp lo (.FunctionType Ts U) && (tightTys lo cs ss Ts && tightTy lo cs ss U)
  | .TupleType Ts => tightTys lo cs ss Ts
  | .SetType T => tightTy lo cs ss T
  | .MapType _ V => tightTy lo cs ss V
  | .ADTType s tps => lo.isEmpty || foTy ss (foSorts cs ss) (.ADTType s tps)
  | _ => true
/-- `tightTy` of each type. -/
def tightTys (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => tightTy lo cs ss T && tightTys lo cs ss Ts
end

variable {lo : List Ty} {cs : List Constructor} {ss : List ADTSort}

theorem tightTys_iff : ∀ {Ts : List Ty}, tightTys lo cs ss Ts = true ↔ ∀ T ∈ Ts, tightTy lo cs ss T = true
  | [] => by simp [tightTys]
  | T :: Ts => by simp [tightTys, tightTys_iff (Ts := Ts)]

theorem tightTy_fn {Ts : List Ty} {U : Ty} (h : tightTy lo cs ss (.FunctionType Ts U) = true) :
    looseUp lo (.FunctionType Ts U) = false ∧ (∀ T ∈ Ts, tightTy lo cs ss T = true) ∧
      tightTy lo cs ss U = true := by
  simpa only [tightTy, Bool.and_eq_true, Bool.not_eq_true', tightTys_iff] using h

mutual
/-- Every type is one of `tightTy` where no type of functions is loose. -/
theorem tightTy_empty (h : lo.isEmpty = true) : ∀ T : Ty, tightTy lo cs ss T = true
  | .FunctionType Ts U => by
    simp only [tightTy, looseUp_empty h, tightTys_empty h Ts, tightTy_empty h U, Bool.not_false,
      Bool.and_self]
  | .TupleType Ts => by simp only [tightTy, tightTys_empty h Ts]
  | .SetType T => by simp only [tightTy, tightTy_empty h T]
  | .MapType _ V => by simp only [tightTy, tightTy_empty h V]
  | .ADTType _ _ => by simp only [tightTy, h, Bool.true_or]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by simp only [tightTy]
theorem tightTys_empty (h : lo.isEmpty = true) : ∀ Ts : List Ty,
    tightTys lo cs ss Ts = true
  | [] => by simp only [tightTys]
  | T :: Ts => by simp only [tightTys, tightTy_empty h T, tightTys_empty h Ts, Bool.and_self]
end

mutual
/-- First-order types are of `tightTy`: they hold no functions. -/
theorem tightTy_of_fo : ∀ {T : Ty}, foTy ss (foSorts cs ss) T = true → tightTy lo cs ss T = true
  | .FunctionType _ _, h => by simp [foTy] at h
  | .TupleType Ts, h => by
    simp only [foTy] at h; simp only [tightTy]; exact tightTys_of_fo h
  | .SetType _, h => by simp only [foTy] at h; simp only [tightTy]; exact tightTy_of_fo h
  | .MapType _ V, h => by
    simp only [foTy, Bool.and_eq_true] at h; simp only [tightTy]; exact tightTy_of_fo h.2
  | .ADTType _ _, h => by simp only [tightTy, h, Bool.or_true]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ | .RefinementType _ _ _, _ => by
    simp only [tightTy]
theorem tightTys_of_fo : ∀ {Ts : List Ty}, foTys ss (foSorts cs ss) Ts = true →
    tightTys lo cs ss Ts = true
  | [], _ => by simp only [tightTys]
  | T :: Ts, h => by
    simp only [foTys, Bool.and_eq_true] at h
    simp only [tightTys, tightTy_of_fo h.1, tightTys_of_fo h.2, Bool.and_self]
end

mutual
/-- Whether every function value of the type `T` that type checks is the same as itself as a function (`up`),
or two that are the same as functions have the same results (`perS_sameRes`): function values that needn't
terminate, of `looseUp`, take arguments of types of the second sort to results of the first, and the others
take those of the first to results of the second. The parts of `T` that are no functions nor tuples are
first-order. -/
def selfResTy (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (up : Bool) : Ty → Bool
  | .FunctionType Ts U => (!up || looseUp lo (.FunctionType Ts U)) &&
      (selfResTys lo cs ss (!up) Ts && selfResTy lo cs ss up U)
  | .TupleType Ts => selfResTys lo cs ss up Ts
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T
/-- `selfResTy` of each type. -/
def selfResTys (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (up : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => selfResTy lo cs ss up T && selfResTys lo cs ss up Ts
end

theorem selfResTys_iff {up : Bool} : ∀ {Ts : List Ty}, selfResTys lo cs ss up Ts = true ↔
    ∀ T ∈ Ts, selfResTy lo cs ss up T = true
  | [] => by simp [selfResTys]
  | T :: Ts => by simp [selfResTys, selfResTys_iff (Ts := Ts)]

/-- Whether `T` is a type of functions whose function values needn't terminate, and are the same as themselves as
functions (`selfResTy`). -/
def selfFn (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => selfResTy lo cs ss true (.FunctionType Ts U)
  | _ => false

theorem selfFn_loose {lo : List Ty} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : selfFn lo cs ss T = true) : looseUp lo T = true := by
  cases T <;> simp only [selfFn, selfResTy, Bool.false_eq_true, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  exact h.1

end Inox.Joined
