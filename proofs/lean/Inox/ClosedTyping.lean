/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LocalTyping
import all Inox.Semantics

@[expose] public section


/-!
# Typing at closed types reads no environment

A type is closed (`tyClosed`) when it has no type parameters, no refinements and no dependent
types, and its datatypes have no type arguments. Typing at such a type reads neither the values
nor the types that its environment binds: the questions it consults are at closed types too, in
the same environment, and those that read the types of the environment only resolve closed types
or call invariants without type arguments. So a typing at a closed type is determined alike in
any two environments, from one with type bindings (`det_has_type_closed`), which `det_rel` gives from the agreement of the
definitions of the questions with their types moved to other bindings (`rel_comm_tys`).
-/

namespace Inox.Bridge
open Inox.Semantics

variable {O : Oracle}

mutual
/-- Without bindings, a type has no type parameters to resolve. -/
theorem resolve_empty (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .TypeParameter _ => by rw [hO.resolve]; simp only [lookup_type]
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_empty hO ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_empty hO u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_empty hO u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_empty hO u, resolve_empty hO w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_empty hO ts, resolve_empty hO u]
  | .ADTType _ ts => by rw [hO.resolve]; simp only [resolve_all_empty hO ts]
  | .RefinementType _ u _ => by rw [hO.resolve]; simp only [resolve_empty hO u]
  | .PiType ps u => by
    rw [hO.resolve]; simp only [resolve_params_empty hO ps, resolve_empty hO u]
  | .SigmaType ps u => by
    rw [hO.resolve]; simp only [resolve_params_empty hO ps, resolve_empty hO u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]

theorem resolve_all_empty (hO : O.Sound) : ∀ Ts : List Ty, O.resolve_all [] Ts = Ts
  | [] => by rw [hO.resolve_all]
  | T :: Ts => by
    rw [hO.resolve_all]; simp only [resolve_empty hO T, resolve_all_empty hO Ts]

theorem resolve_params_empty (hO : O.Sound) : ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param _ T :: ps => by
    rw [hO.resolve_params]; simp only [resolve_empty hO T, resolve_params_empty hO ps]
end

end Inox.Bridge

namespace Inox.Local
open Inox.Semantics Classical

mutual
/-- The type has no type parameters, refinements or dependent types, and its datatypes have no
type arguments. -/
def tyClosed : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts => tysClosed ts
  | .SetType u | .BagType u => tyClosed u
  | .MapType u w => tyClosed u && tyClosed w
  | .FunctionType ts u => tysClosed ts && tyClosed u
  | .ADTType _ args => args.isEmpty
  | _ => false
/-- `tyClosed` of each type. -/
def tysClosed : List Ty → Bool
  | [] => true
  | t :: ts => tyClosed t && tysClosed ts
end

mutual
theorem erase_closed : ∀ {t : Ty}, tyClosed t = true → erase t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [erase]
  | .TupleType ts, h => by simp only [tyClosed] at h; simp [erase, erase_all_closed h]
  | .SetType u, h => by simp only [tyClosed] at h; simp [erase, erase_closed h]
  | .BagType u, h => by simp only [tyClosed] at h; simp [erase, erase_closed h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h; simp [erase, erase_closed h.1, erase_closed h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [erase, erase_all_closed h.1, erase_closed h.2]
  | .ADTType s args, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h; simp [erase, erase_all]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem erase_all_closed : ∀ {ts : List Ty}, tysClosed ts = true → erase_all ts = ts
  | [], _ => by simp [erase_all]
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    simp [erase_all, erase_closed h.1, erase_all_closed h.2]
end

mutual
theorem fv_closed (z : Id) : ∀ {t : Ty}, tyClosed t = true → occurs_free_type z t = false
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [occurs_free_type]
  | .TupleType ts, h => by simp only [tyClosed] at h; simp [occurs_free_type, fvs_closed z h]
  | .SetType u, h => by simp only [tyClosed] at h; simp [occurs_free_type, fv_closed z h]
  | .BagType u, h => by simp only [tyClosed] at h; simp [occurs_free_type, fv_closed z h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [occurs_free_type, fv_closed z h.1, fv_closed z h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [occurs_free_type, fvs_closed z h.1, fv_closed z h.2]
  | .ADTType s args, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h; simp [occurs_free_type, occurs_free_types]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem fvs_closed (z : Id) : ∀ {ts : List Ty}, tysClosed ts = true →
    occurs_free_types z ts = false
  | [], _ => by simp [occurs_free_types]
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    simp [occurs_free_types, fv_closed z h.1, fvs_closed z h.2]
end

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
theorem resolve_closed (tys : List TypeBinding) : ∀ {t : Ty}, tyClosed t = true →
    O.resolve tys t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    rw [hO.resolve]
  | .TupleType ts, h => by
    simp only [tyClosed] at h; rw [hO.resolve]; simp [resolve_all_closed tys h]
  | .SetType u, h => by
    simp only [tyClosed] at h; rw [hO.resolve]; simp [resolve_closed tys h]
  | .BagType u, h => by
    simp only [tyClosed] at h; rw [hO.resolve]; simp [resolve_closed tys h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_closed tys h.1, resolve_closed tys h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_all_closed tys h.1, resolve_closed tys h.2]
  | .ADTType s args, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h
    rw [hO.resolve]; simp [hO.resolve_all]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem resolve_all_closed (tys : List TypeBinding) : ∀ {ts : List Ty}, tysClosed ts = true →
    O.resolve_all tys ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp [resolve_closed tys h.1, resolve_all_closed tys h.2]
end

end

mutual
/-- The type has no type parameters, refinements or dependent types: `tyClosed` but with
datatypes of type arguments of their own. -/
def tyGround : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts => tysGround ts
  | .SetType u | .BagType u => tyGround u
  | .MapType u w => tyGround u && tyGround w
  | .FunctionType ts u => tysGround ts && tyGround u
  | .ADTType _ args => tysGround args
  | _ => false
/-- `tyGround` of each type. -/
def tysGround : List Ty → Bool
  | [] => true
  | t :: ts => tyGround t && tysGround ts
end

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
theorem resolve_ground (tys : List TypeBinding) : ∀ {t : Ty}, tyGround t = true →
    O.resolve tys t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    rw [hO.resolve]
  | .TupleType ts, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_all_ground tys h]
  | .SetType u, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_ground tys h]
  | .BagType u, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_ground tys h]
  | .MapType u w, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_ground tys h.1, resolve_ground tys h.2]
  | .FunctionType ts u, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_all_ground tys h.1, resolve_ground tys h.2]
  | .ADTType s args, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_all_ground tys h]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyGround] at h
theorem resolve_all_ground (tys : List TypeBinding) : ∀ {ts : List Ty}, tysGround ts = true →
    O.resolve_all tys ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [tysGround, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp [resolve_ground tys h.1, resolve_all_ground tys h.2]
end

end

theorem bind_types_nil (ids : List Id) (tys : List TypeBinding) : bind_types ids [] tys = [] := by
  cases ids <;> rfl

/-! ## Questions at closed types -/

/-- The question is at closed types, or calls an invariant without type arguments. -/
def CQ : Question → Bool
  | .has_type _ _ _ t | .all_have_type _ _ _ t | .bag_has_type _ _ _ t => tyClosed t
  | .have_types _ _ _ ts | .function_terminates _ _ _ ts => tysClosed ts
  | .map_has_type _ _ _ t u => tyClosed t && tyClosed u
  | .function_has_type _ _ _ ts u => tysClosed ts && tyClosed u
  | .invariant_holds _ _ args _ _ => args.isEmpty
  | _ => false

/-- The types that the question reads. -/
def tysOf : Question → Option (List TypeBinding)
  | .has_type _ e _ _ | .all_have_type _ e _ _ | .bag_has_type _ e _ _ | .have_types _ e _ _
  | .function_terminates _ e _ _ | .map_has_type _ e _ _ _
  | .function_has_type _ e _ _ _ => some (env_types e)
  | .invariant_holds _ _ _ t _ => some t
  | _ => none

/-- The environment with the types `t2`. -/
def reT (t2 : List TypeBinding) : Env → Env
  | .Env _ w => .Env t2 w

/-- The question with the types `t2`. -/
def retys (t2 : List TypeBinding) : Question → Question
  | .has_type P e v t => .has_type P (reT t2 e) v t
  | .all_have_type P e vs t => .all_have_type P (reT t2 e) vs t
  | .bag_has_type P e xs t => .bag_has_type P (reT t2 e) xs t
  | .have_types P e vs ts => .have_types P (reT t2 e) vs ts
  | .function_terminates P e f ts => .function_terminates P (reT t2 e) f ts
  | .map_has_type P e xs t u => .map_has_type P (reT t2 e) xs t u
  | .function_has_type P e f ts u => .function_has_type P (reT t2 e) f ts u
  | .invariant_holds P f args _ v => .invariant_holds P f args t2 v
  | q => q

/-- The questions at closed types that read the types `t`, moved to `t2`. -/
noncomputable def gt (t t2 : List TypeBinding) (r : Question) : Question :=
  open Classical in if CQ r = true ∧ tysOf r = some t then retys t2 r else r

theorem gt_of {t t2 : List TypeBinding} {r : Question} (hc : CQ r = true)
    (ht : tysOf r = some t) : gt t t2 r = retys t2 r := by
  simp [gt, hc, ht]

set_option hygiene false in
/-- Moves a consulted question at closed types to the other bindings. -/
macro "gmove" : tactic => `(tactic|
  (intros; apply gt_of <;> simp_all [CQ, tysOf, env_types, tyClosed, tysClosed]))

theorem call_with_tys {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}
    (f : Id) (t t2 : List TypeBinding) (vs : List Value) :
    call_with O qa P g n f [] t vs = call_with O qa P g n f [] t2 vs := by
  rw [call_with, call_with]
  simp only [bind_types_nil]

end Inox.Local
