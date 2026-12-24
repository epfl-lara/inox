/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
import all Inox.Semantics

@[expose] public section

/-!
# Types at free type parameters

`closedTy` accepts the types that resolve to themselves in every type environment, which have no
type parameters. A type parameter that no type binding binds resolves to itself too: those of the
input, such as `T` of `(declare-type-var T)`, which no definition binds, at the top of the input,
where the type environment is empty. `unboundTy` accepts the types of `closedTy` and these type
parameters: such a type resolves to itself wherever its type parameters do
(`resolve_unboundTy`), and in particular in the empty type environment (`resolve_unbound_nil`).
-/

namespace Inox.Lowered

open Inox.Semantics

mutual
/-- A type without dependent types other than those of `closedTy`, where type parameters may be:
it resolves to itself where its type parameters do. -/
def unboundTy : Ty → Bool
  | .TypeParameter _ => true
  | .TupleType ts => unboundTys ts
  | .SetType u | .BagType u => unboundTy u
  | .MapType u w => unboundTy u && unboundTy w
  | .FunctionType ts u => unboundTys ts && unboundTy u
  | .ADTType _ ts => unboundTys ts
  | .RefinementType _ u _ => unboundTy u
  | .PiType ps u | .SigmaType ps u => unboundPs ps && unboundTy u
  | _ => true
/-- `unboundTy` of each type. -/
def unboundTys : List Ty → Bool
  | [] => true
  | t :: ts => unboundTy t && unboundTys ts
/-- `unboundTy` of the type of each parameter. -/
def unboundPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => unboundTy t && unboundPs ps
end

mutual
theorem unboundTy_of_closed : ∀ {t : Ty}, closedTy t = true → unboundTy t = true
  | .TypeParameter _, _ => rfl
  | .TupleType _, h => by simp only [closedTy, unboundTy] at h ⊢; exact unboundTys_of_closed h
  | .SetType _, h | .BagType _, h => by simp only [closedTy, unboundTy] at h ⊢; exact unboundTy_of_closed h
  | .MapType _ _, h => by
    simp only [closedTy, unboundTy, Bool.and_eq_true] at h ⊢
    exact ⟨unboundTy_of_closed h.1, unboundTy_of_closed h.2⟩
  | .FunctionType _ _, h => by
    simp only [closedTy, unboundTy, Bool.and_eq_true] at h ⊢
    exact ⟨unboundTys_of_closed h.1, unboundTy_of_closed h.2⟩
  | .ADTType _ _, h => by simp only [closedTy, unboundTy] at h ⊢; exact unboundTys_of_closed h
  | .RefinementType _ _ _, h => by simp only [closedTy, unboundTy] at h ⊢; exact unboundTy_of_closed h
  | .PiType _ _, h | .SigmaType _ _, h => by
    simp only [closedTy, unboundTy, Bool.and_eq_true] at h ⊢
    exact ⟨unboundPs_of_closed h.1, unboundTy_of_closed h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem unboundTys_of_closed : ∀ {ts : List Ty}, closedTys ts = true → unboundTys ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [closedTys, unboundTys, Bool.and_eq_true] at h ⊢
    exact ⟨unboundTy_of_closed h.1, unboundTys_of_closed h.2⟩
theorem unboundPs_of_closed : ∀ {ps : List Param}, closedPs ps = true → unboundPs ps = true
  | [], _ => rfl
  | .Param _ _ :: _, h => by
    simp only [closedPs, unboundPs, Bool.and_eq_true] at h ⊢
    exact ⟨unboundTy_of_closed h.1, unboundPs_of_closed h.2⟩
end

mutual
/-- A type of `unboundTy` resolves to itself where its type parameters do. -/
theorem resolve_unboundTy {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding}
    (hT : ∀ a, O.resolve tenv (.TypeParameter a) = .TypeParameter a) :
    ∀ {t : Ty}, unboundTy t = true → O.resolve tenv t = t
  | .TypeParameter a, _ => hT a
  | .TupleType ts, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy] at h; rw [resolve_unboundTys hO hT h]
  | .SetType u, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy] at h; rw [resolve_unboundTy hO hT h]
  | .BagType u, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy] at h; rw [resolve_unboundTy hO hT h]
  | .MapType u w, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy, Bool.and_eq_true] at h
    rw [resolve_unboundTy hO hT h.1, resolve_unboundTy hO hT h.2]
  | .FunctionType ts u, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy, Bool.and_eq_true] at h
    rw [resolve_unboundTys hO hT h.1, resolve_unboundTy hO hT h.2]
  | .ADTType _ ts, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy] at h; rw [resolve_unboundTys hO hT h]
  | .RefinementType _ u _, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy] at h; rw [resolve_unboundTy hO hT h]
  | .PiType ps u, h | .SigmaType ps u, h => by
    rw [hO.resolve]; dsimp only; simp only [unboundTy, Bool.and_eq_true] at h
    rw [resolve_unboundPs hO hT h.1, resolve_unboundTy hO hT h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]
theorem resolve_unboundTys {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding}
    (hT : ∀ a, O.resolve tenv (.TypeParameter a) = .TypeParameter a) :
    ∀ {ts : List Ty}, unboundTys ts = true → O.resolve_all tenv ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [unboundTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]; dsimp only; rw [resolve_unboundTy hO hT h.1, resolve_unboundTys hO hT h.2]
theorem resolve_unboundPs {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding}
    (hT : ∀ a, O.resolve tenv (.TypeParameter a) = .TypeParameter a) :
    ∀ {ps : List Param}, unboundPs ps = true → O.resolve_params tenv ps = ps
  | [], _ => by rw [hO.resolve_params]
  | .Param _ t :: ps, h => by
    simp only [unboundPs, Bool.and_eq_true] at h
    rw [hO.resolve_params]; dsimp only
    rw [resolve_unboundTy hO hT h.1, resolve_unboundPs hO hT h.2]
end

/-- Every type parameter resolves to itself in the empty type environment. -/
theorem resolve_tp_nil {O : Oracle} (hO : O.Sound) (a : Id) :
    O.resolve [] (.TypeParameter a) = .TypeParameter a :=
  resolve_unbound hO rfl

/-- A type of `unboundTy` resolves to itself in the empty type environment. -/
theorem resolve_unbound_nil {O : Oracle} (hO : O.Sound) {t : Ty} (h : unboundTy t = true) :
    O.resolve [] t = t :=
  resolve_unboundTy hO (resolve_tp_nil hO) h

/-- Types of `unboundTy` resolve to themselves in the empty type environment. -/
theorem resolve_all_unbound_nil {O : Oracle} (hO : O.Sound) {ts : List Ty} (h : unboundTys ts = true) :
    O.resolve_all [] ts = ts :=
  resolve_unboundTys hO (resolve_tp_nil hO) h

end Inox.Lowered
