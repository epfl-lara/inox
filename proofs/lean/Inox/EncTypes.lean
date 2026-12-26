/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bags
import all Inox.Semantics

@[expose] public section


/-!
# What the encoder of bags makes of types

The encoder turns a bag type into the datatype of the encoder (`encTy`). On types that don't use
that datatype (`noBag`), `decTy` undoes it, so that the encoded types determine the types they
encode. Resolving type parameters and erasing refinements commute with it, on types and on
the type bindings of environments (`encTBs`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

mutual
/-- What the encoder makes of a type: a bag is a value of the datatype of the encoder. The
predicates of refinements are kept. -/
def encTy (N : Names) : Ty → Ty
  | .BagType t => .ADTType N.wbag [encTy N t]
  | .TupleType ts => .TupleType (encTys N ts)
  | .SetType t => .SetType (encTy N t)
  | .MapType k v => .MapType (encTy N k) (encTy N v)
  | .FunctionType ts t => .FunctionType (encTys N ts) (encTy N t)
  | .ADTType s ts => .ADTType s (encTys N ts)
  | .RefinementType y t p => .RefinementType y (encTy N t) p
  | .PiType ps t => .PiType (encParams N ps) (encTy N t)
  | .SigmaType ps t => .SigmaType (encParams N ps) (encTy N t)
  | t => t
def encTys (N : Names) : List Ty → List Ty
  | [] => []
  | t :: ts => encTy N t :: encTys N ts
def encParams (N : Names) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (encTy N t) :: encParams N ps
end

mutual
/-- The type doesn't use the datatype of the encoder, so that `encTy` can be undone. -/
def noBag (N : Names) : Ty → Bool
  | .BagType t => noBag N t
  | .TupleType ts => noBags N ts
  | .SetType t => noBag N t
  | .MapType k v => noBag N k && noBag N v
  | .FunctionType ts t => noBags N ts && noBag N t
  | .ADTType s ts => s != N.wbag && noBags N ts
  | .RefinementType _ t _ => noBag N t
  | .PiType ps t => noBagPs N ps && noBag N t
  | .SigmaType ps t => noBagPs N ps && noBag N t
  | _ => true
def noBags (N : Names) : List Ty → Bool
  | [] => true
  | t :: ts => noBag N t && noBags N ts
def noBagPs (N : Names) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noBag N t && noBagPs N ps
end

mutual
/-- Undoes `encTy` on the types that don't use the datatype of the encoder. -/
def decTy (N : Names) : Ty → Ty
  | .ADTType s [t] => if s = N.wbag then .BagType (decTy N t) else .ADTType s [decTy N t]
  | .ADTType s ts => .ADTType s (decTys N ts)
  | .TupleType ts => .TupleType (decTys N ts)
  | .SetType t => .SetType (decTy N t)
  | .MapType k v => .MapType (decTy N k) (decTy N v)
  | .FunctionType ts t => .FunctionType (decTys N ts) (decTy N t)
  | .RefinementType y t p => .RefinementType y (decTy N t) p
  | .PiType ps t => .PiType (decParams N ps) (decTy N t)
  | .SigmaType ps t => .SigmaType (decParams N ps) (decTy N t)
  | t => t
def decTys (N : Names) : List Ty → List Ty
  | [] => []
  | t :: ts => decTy N t :: decTys N ts
def decParams (N : Names) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (decTy N t) :: decParams N ps
end

mutual
theorem dec_enc (N : Names) : ∀ t, noBag N t = true → decTy N (encTy N t) = t
  | .BagType t, h => by
    simp only [noBag] at h; simp only [encTy, decTy, ite_true, dec_enc N t h]
  | .TupleType ts, h => by
    simp only [noBag] at h; simp only [encTy, decTy, decs_encs N ts h]
  | .SetType t, h => by
    simp only [noBag] at h; simp only [encTy, decTy, dec_enc N t h]
  | .MapType k v, h => by
    simp only [noBag, Bool.and_eq_true] at h; simp only [encTy, decTy, dec_enc N k h.1, dec_enc N v h.2]
  | .FunctionType ts t, h => by
    simp only [noBag, Bool.and_eq_true] at h
    simp only [encTy, decTy, decs_encs N ts h.1, dec_enc N t h.2]
  | .ADTType s [t], h => by
    simp only [noBag, noBags, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [encTy, encTys, decTy, h.1, ite_false, dec_enc N t h.2.1]
  | .ADTType s ts, h => by
    simp only [noBag, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have := decs_encs N ts h.2
    cases ts with
    | nil => simp [encTy, encTys, decTy, decTys]
    | cons t rest =>
      cases rest with
      | nil =>
        simp only [noBags, Bool.and_eq_true] at h
        simp only [encTy, encTys, decTy, h.1, ite_false, dec_enc N t h.2.1]
      | cons t2 rest => simp only [encTy, encTys, decTy] at this ⊢; rw [this]
  | .RefinementType y t p, h => by
    simp only [noBag] at h; simp only [encTy, decTy, dec_enc N t h]
  | .PiType ps t, h => by
    simp only [noBag, Bool.and_eq_true] at h
    simp only [encTy, decTy, decPs_encPs N ps h.1, dec_enc N t h.2]
  | .SigmaType ps t, h => by
    simp only [noBag, Bool.and_eq_true] at h
    simp only [encTy, decTy, decPs_encPs N ps h.1, dec_enc N t h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [encTy, decTy]
theorem decs_encs (N : Names) : ∀ ts, noBags N ts = true → decTys N (encTys N ts) = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBags, Bool.and_eq_true] at h
    simp only [encTys, decTys, dec_enc N t h.1, decs_encs N ts h.2]
theorem decPs_encPs (N : Names) : ∀ ps, noBagPs N ps = true → decParams N (encParams N ps) = ps
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [noBagPs, Bool.and_eq_true] at h
    simp only [encParams, decParams, dec_enc N t h.1, decPs_encPs N ps h.2]
end

theorem param_ids_encParams (N : Names) : ∀ ps, param_ids (encParams N ps) = param_ids ps
  | [] => rfl
  | .Param x t :: ps => by simp [encParams, param_ids, param_ids_encParams N ps]

/-- Parameters with the same names and types are the same. -/
theorem params_eq_of : ∀ {ps qs : List Param}, param_ids ps = param_ids qs →
    param_types ps = param_types qs → ps = qs
  | [], [], _, _ => rfl
  | [], .Param _ _ :: _, h, _ => by simp [param_ids] at h
  | .Param _ _ :: _, [], h, _ => by simp [param_ids] at h
  | .Param x t :: ps, .Param y u :: qs, h1, h2 => by
    simp only [param_ids, param_types, List.cons.injEq] at h1 h2
    rw [h1.1, h2.1, params_eq_of h1.2 h2.2]

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
      sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp +arith
    · have := lookup_type_size h
      simp +arith only [List.cons.sizeOf_spec] at *
      omega

mutual
/-- What the encoder makes of a type binding: its type, and those of its environment. -/
def encTB (N : Names) : TypeBinding → TypeBinding
  | .TypeBinding x t env => .TypeBinding x (encTy N t) (encTBs N env)
/-- `encTB` of each binding. -/
def encTBs (N : Names) : List TypeBinding → List TypeBinding
  | [] => []
  | b :: bs => encTB N b :: encTBs N bs
end

theorem lookup_encTBs (N : Names) (x : Id) : ∀ tenv : List TypeBinding,
    lookup_type (encTBs N tenv) x = (lookup_type tenv x).map (encTB N)
  | [] => by simp [encTBs, lookup_type]
  | .TypeBinding y t env :: rest => by
    simp only [encTBs, encTB, lookup_type]
    split
    · rfl
    · exact lookup_encTBs N x rest

theorem encTys_append (N : Names) : ∀ ts us : List Ty,
    encTys N (append_types ts us) = append_types (encTys N ts) (encTys N us)
  | [], _ => by simp [append_types, encTys]
  | t :: ts, us => by simp [append_types, encTys, encTys_append N ts us]

mutual
theorem erase_enc (N : Names) : ∀ t : Ty, erase (encTy N t) = encTy N (erase t)
  | .BagType t => by simp [encTy, erase, erase_all, erase_enc N t]
  | .TupleType ts => by simp [encTy, erase, erase_all_enc N ts]
  | .SetType t => by simp [encTy, erase, erase_enc N t]
  | .MapType k v => by simp [encTy, erase, erase_enc N k, erase_enc N v]
  | .FunctionType ts t => by simp [encTy, erase, erase_all_enc N ts, erase_enc N t]
  | .ADTType s ts => by simp [encTy, erase, erase_all_enc N ts]
  | .RefinementType y t p => by simp [encTy, erase, erase_enc N t]
  | .PiType ps t => by simp [encTy, erase, erase_params_enc N ps, erase_enc N t]
  | .SigmaType ps t => by
    simp [encTy, erase, erase_params_enc N ps, erase_enc N t, encTys_append, encTys]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [encTy, erase]
theorem erase_all_enc (N : Names) : ∀ ts : List Ty, erase_all (encTys N ts) = encTys N (erase_all ts)
  | [] => by simp [encTys, erase_all]
  | t :: ts => by simp [encTys, erase_all, erase_enc N t, erase_all_enc N ts]
theorem erase_params_enc (N : Names) : ∀ ps : List Param,
    erase_params (encParams N ps) = encTys N (erase_params ps)
  | [] => by simp [encParams, erase_params, encTys]
  | .Param x t :: ps => by simp [encParams, erase_params, encTys, erase_enc N t, erase_params_enc N ps]
end

theorem append_types_snoc_inj : ∀ {ts us : List Ty} {t u : Ty},
    append_types ts [t] = append_types us [u] → ts = us ∧ t = u
  | [], [], _, _, h => by simpa [append_types] using h
  | [], _ :: us, _, _, h => by cases us <;> simp [append_types] at h
  | _ :: ts, [], _, _, h => by cases ts <;> simp [append_types] at h
  | t :: ts, u :: us, _, _, h => by
    simp only [append_types, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := append_types_snoc_inj h.2
    exact ⟨by rw [h.1, h1], h2⟩

mutual
/-- The encoder keeps a type if it keeps it without its refinements. -/
theorem enc_of_erase (N : Names) : ∀ t : Ty, encTy N (erase t) = erase t → encTy N t = t
  | .BagType t, h => by simp [encTy, erase] at h
  | .TupleType ts, h => by
    simp only [encTy, erase, Ty.TupleType.injEq] at h ⊢; exact encs_of_erase N ts h
  | .SetType t, h => by
    simp only [encTy, erase, Ty.SetType.injEq] at h ⊢; exact enc_of_erase N t h
  | .MapType k v, h => by
    simp only [encTy, erase, Ty.MapType.injEq] at h ⊢
    exact ⟨enc_of_erase N k h.1, enc_of_erase N v h.2⟩
  | .FunctionType ts t, h => by
    simp only [encTy, erase, Ty.FunctionType.injEq] at h ⊢
    exact ⟨encs_of_erase N ts h.1, enc_of_erase N t h.2⟩
  | .ADTType s ts, h => by
    simp only [encTy, erase, Ty.ADTType.injEq, true_and] at h ⊢; exact encs_of_erase N ts h
  | .RefinementType y t p, h => by
    simp only [erase] at h
    simp only [encTy, enc_of_erase N t h]
  | .PiType ps t, h => by
    simp only [encTy, erase, Ty.FunctionType.injEq] at h
    simp only [encTy, encPs_of_erase N ps h.1, enc_of_erase N t h.2]
  | .SigmaType ps t, h => by
    simp only [encTy, erase, Ty.TupleType.injEq, encTys_append, encTys] at h
    obtain ⟨h1, h2⟩ := append_types_snoc_inj h
    simp only [encTy, encPs_of_erase N ps h1, enc_of_erase N t h2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [encTy]
theorem encs_of_erase (N : Names) : ∀ ts : List Ty,
    encTys N (erase_all ts) = erase_all ts → encTys N ts = ts
  | [], _ => by simp only [encTys]
  | t :: ts, h => by
    simp only [encTys, erase_all, List.cons.injEq] at h
    simp only [encTys, enc_of_erase N t h.1, encs_of_erase N ts h.2]
theorem encPs_of_erase (N : Names) : ∀ ps : List Param,
    encTys N (erase_params ps) = erase_params ps → encParams N ps = ps
  | [], _ => by simp only [encParams]
  | .Param x t :: ps, h => by
    simp only [encTys, erase_params, List.cons.injEq] at h
    simp only [encParams, enc_of_erase N t h.1, encPs_of_erase N ps h.2]
end

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
/-- Resolving the type parameters of an encoded type in encoded bindings gives the encoding of
the resolved type. -/
theorem resolve_enc (N : Names) : ∀ (tenv : List TypeBinding) (t : Ty),
    O.resolve (encTBs N tenv) (encTy N t) = encTy N (O.resolve tenv t)
  | tenv, .TypeParameter x => by
    rw [show encTy N (.TypeParameter x) = .TypeParameter x by simp [encTy], hO.resolve,
      hO.resolve tenv (.TypeParameter x)]
    simp only [lookup_encTBs]
    cases hl : lookup_type tenv x with
    | none => simp [encTy]
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have := lookup_type_size hl
      simp only [Option.map_some, encTB]
      exact resolve_enc N uenv u
  | tenv, .BagType u => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]
    simp [hO.resolve_all, resolve_enc N tenv u]
  | tenv, .TupleType ts => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]; simp [resolve_all_enc N tenv ts]
  | tenv, .SetType u => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]; simp [resolve_enc N tenv u]
  | tenv, .MapType u w => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]
    simp [resolve_enc N tenv u, resolve_enc N tenv w]
  | tenv, .FunctionType ts u => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]
    simp [resolve_all_enc N tenv ts, resolve_enc N tenv u]
  | tenv, .ADTType s ts => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]; simp [resolve_all_enc N tenv ts]
  | tenv, .RefinementType y u p => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]; simp [resolve_enc N tenv u]
  | tenv, .PiType ps u => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]
    simp [resolve_params_enc N tenv ps, resolve_enc N tenv u]
  | tenv, .SigmaType ps u => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]
    simp [resolve_params_enc N tenv ps, resolve_enc N tenv u]
  | tenv, .IntegerType | tenv, .BooleanType | tenv, .UnitType | tenv, .CharType
  | tenv, .RealType | tenv, .StringType | tenv, .BVType _ _ | tenv, .FPType _ _
  | tenv, .RoundingModeType | tenv, .PropType => by
    rw [hO.resolve tenv]; simp only [encTy]; rw [hO.resolve]
termination_by tenv t => (sizeOf tenv, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp; done)
    | (apply Prod.Lex.right; simp; omega)
/-- `resolve_enc` of each type. -/
theorem resolve_all_enc (N : Names) : ∀ (tenv : List TypeBinding) (ts : List Ty),
    O.resolve_all (encTBs N tenv) (encTys N ts) = encTys N (O.resolve_all tenv ts)
  | tenv, [] => by rw [hO.resolve_all, hO.resolve_all]; rfl
  | tenv, t :: ts => by
    rw [hO.resolve_all, hO.resolve_all tenv]
    simp [encTys, resolve_enc N tenv t, resolve_all_enc N tenv ts]
termination_by tenv ts => (sizeOf tenv, sizeOf ts)
decreasing_by all_goals (apply Prod.Lex.right; simp; omega)
/-- `resolve_enc` of the types of parameters. -/
theorem resolve_params_enc (N : Names) : ∀ (tenv : List TypeBinding) (ps : List Param),
    O.resolve_params (encTBs N tenv) (encParams N ps) = encParams N (O.resolve_params tenv ps)
  | tenv, [] => by rw [hO.resolve_params, hO.resolve_params]; rfl
  | tenv, .Param x t :: ps => by
    rw [hO.resolve_params, hO.resolve_params tenv]
    simp [encParams, resolve_enc N tenv t, resolve_params_enc N tenv ps]
termination_by tenv ps => (sizeOf tenv, sizeOf ps)
decreasing_by all_goals (apply Prod.Lex.right; simp; omega)
end

end

/-- The type bindings of an encoded environment are what the encoder makes of those of the
input's, which bind type parameters to types that don't use the datatype of the encoder: the
types that they resolve to, for the oracles that resolve types as the semantics does. The types of a
binding that nothing reads are any types. -/
def TysRel (N : Names) (tys tys' : List TypeBinding) : Prop :=
  tys' = encTBs N tys ∧ ∀ O : Oracle, O.Sound → ∀ x, noBag N (O.resolve tys (.TypeParameter x)) = true

mutual
theorem noBag_erase (N : Names) : ∀ t : Ty, noBag N t = true → noBag N (erase t) = true
  | .BagType t, h => by simp only [noBag, erase] at h ⊢; exact noBag_erase N t h
  | .TupleType ts, h => by simp only [noBag, erase] at h ⊢; exact noBags_erase N ts h
  | .SetType t, h => by simp only [noBag, erase] at h ⊢; exact noBag_erase N t h
  | .MapType k v, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢; exact ⟨noBag_erase N k h.1, noBag_erase N v h.2⟩
  | .FunctionType ts t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_erase N ts h.1, noBag_erase N t h.2⟩
  | .ADTType s ts, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noBags_erase N ts h.2⟩
  | .RefinementType y t p, h => by simp only [noBag, erase] at h ⊢; exact noBag_erase N t h
  | .PiType ps t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_erase N ps h.1, noBag_erase N t h.2⟩
  | .SigmaType ps t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    exact noBags_append N (noBagPs_erase N ps h.1) (by simp [noBags, noBag_erase N t h.2])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [noBag, erase]
theorem noBags_erase (N : Names) : ∀ ts : List Ty, noBags N ts = true → noBags N (erase_all ts) = true
  | [], _ => by simp [erase_all, noBags]
  | t :: ts, h => by
    simp only [noBags, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_erase N t h.1, noBags_erase N ts h.2⟩
theorem noBagPs_erase (N : Names) : ∀ ps : List Param, noBagPs N ps = true →
    noBags N (erase_params ps) = true
  | [], _ => by simp [erase_params, noBags]
  | .Param x t :: ps, h => by
    simp only [noBagPs, erase_params, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_erase N t h.1, noBagPs_erase N ps h.2⟩
theorem noBags_append (N : Names) : ∀ {ts us : List Ty}, noBags N ts = true → noBags N us = true →
    noBags N (append_types ts us) = true
  | [], _, _, h => by simpa [append_types] using h
  | t :: ts, us, h, h' => by
    simp only [noBags, append_types, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noBags_append N h.2 h'⟩
end

theorem TysRel.nil (N : Names) : TysRel N [] [] :=
  ⟨rfl, fun O hO x => by rw [hO.resolve]; simp [lookup_type, noBag]⟩

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
/-- Resolving type parameters in bindings that don't use the datatype of the encoder doesn't
use it either. -/
theorem noBag_resolve (N : Names) : ∀ (tenv : List TypeBinding) (t : Ty), (∀ x, noBag N (O.resolve tenv (.TypeParameter x)) = true) →
    noBag N t = true → noBag N (O.resolve tenv t) = true
  | tenv, .TypeParameter x, hn, _ => hn x
  | tenv, .BagType u, hn, h => by
    rw [hO.resolve]; simp only [noBag] at h ⊢; exact noBag_resolve N tenv u hn h
  | tenv, .TupleType ts, hn, h => by
    rw [hO.resolve]; simp only [noBag] at h ⊢; exact noBags_resolve N tenv ts hn h
  | tenv, .SetType u, hn, h => by
    rw [hO.resolve]; simp only [noBag] at h ⊢; exact noBag_resolve N tenv u hn h
  | tenv, .MapType u w, hn, h => by
    rw [hO.resolve]; simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_resolve N tenv u hn h.1, noBag_resolve N tenv w hn h.2⟩
  | tenv, .FunctionType ts u, hn, h => by
    rw [hO.resolve]; simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_resolve N tenv ts hn h.1, noBag_resolve N tenv u hn h.2⟩
  | tenv, .ADTType s ts, hn, h => by
    rw [hO.resolve]; simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noBags_resolve N tenv ts hn h.2⟩
  | tenv, .RefinementType y u p, hn, h => by
    rw [hO.resolve]; simp only [noBag] at h ⊢; exact noBag_resolve N tenv u hn h
  | tenv, .PiType ps u, hn, h => by
    rw [hO.resolve]; simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_resolve N tenv ps hn h.1, noBag_resolve N tenv u hn h.2⟩
  | tenv, .SigmaType ps u, hn, h => by
    rw [hO.resolve]; simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_resolve N tenv ps hn h.1, noBag_resolve N tenv u hn h.2⟩
  | tenv, .IntegerType, _, _ | tenv, .BooleanType, _, _ | tenv, .UnitType, _, _
  | tenv, .CharType, _, _ | tenv, .RealType, _, _ | tenv, .StringType, _, _
  | tenv, .BVType _ _, _, _ | tenv, .FPType _ _, _, _ | tenv, .RoundingModeType, _, _
  | tenv, .PropType, _, _ => by rw [hO.resolve]; simp [noBag]
/-- `noBag_resolve` of each type. -/
theorem noBags_resolve (N : Names) : ∀ (tenv : List TypeBinding) (ts : List Ty), (∀ x, noBag N (O.resolve tenv (.TypeParameter x)) = true) →
    noBags N ts = true → noBags N (O.resolve_all tenv ts) = true
  | tenv, [], _, _ => by rw [hO.resolve_all]; rfl
  | tenv, t :: ts, hn, h => by
    rw [hO.resolve_all]; simp only [noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_resolve N tenv t hn h.1, noBags_resolve N tenv ts hn h.2⟩
/-- `noBag_resolve` of the types of parameters. -/
theorem noBagPs_resolve (N : Names) : ∀ (tenv : List TypeBinding) (ps : List Param),
    (∀ x, noBag N (O.resolve tenv (.TypeParameter x)) = true) → noBagPs N ps = true → noBagPs N (O.resolve_params tenv ps) = true
  | tenv, [], _, _ => by rw [hO.resolve_params]; rfl
  | tenv, .Param x t :: ps, hn, h => by
    rw [hO.resolve_params]; simp only [noBagPs, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_resolve N tenv t hn h.1, noBagPs_resolve N tenv ps hn h.2⟩
end

end

/-- Binding type parameters to types and to what the encoder makes of them keeps the bindings
related. -/
theorem TysRel.bind {N : Names} {tys tys' : List TypeBinding} (h : TysRel N tys tys') :
    ∀ (ids : List Id) {tps : List Ty}, noBags N tps = true →
      TysRel N (bind_types ids tps tys) (bind_types ids (encTys N tps) tys')
  | [], _, _ => by simp only [bind_types]; exact TysRel.nil N
  | _ :: _, [], _ => by simp only [bind_types, encTys]; exact TysRel.nil N
  | x :: xs, t :: ts, hn => by
    simp only [noBags, Bool.and_eq_true] at hn
    obtain ⟨h1, h2⟩ := h.bind xs hn.2
    obtain ⟨rfl, h3⟩ := h
    simp only [bind_types, encTys]
    refine ⟨by rw [h1]; rfl, fun O hO y => ?_⟩
    have h2 := h2 O hO y
    rw [hO.resolve] at h2 ⊢
    simp only [lookup_type] at h2 ⊢
    by_cases hy : y = x
    · simp only [hy, ↓reduceDIte]; exact noBag_resolve hO N tys t (h3 O hO) hn.1
    · simp only [hy, ↓reduceDIte]; exact h2

section
variable {O : Oracle} (hO : O.Sound)
include hO

/-- The type arguments that a constructor of the encoded program gets are what the encoder
makes of those of the input, and these don't use the datatype of the encoder. -/
theorem tps_enc (N : Names) {tys tys' : List TypeBinding} (h : TysRel N tys tys') {tps : List Ty}
    (hnb : noBags N tps = true) :
    erase_all (O.resolve_all tys' (encTys N tps)) = encTys N (erase_all (O.resolve_all tys tps)) ∧
      noBags N (erase_all (O.resolve_all tys tps)) = true := by
  obtain ⟨rfl, hn⟩ := h
  exact ⟨by rw [resolve_all_enc hO, erase_all_enc], noBags_erase N _ (noBags_resolve hO N tys tps (hn O hO) hnb)⟩

end

end Inox.Encoded
