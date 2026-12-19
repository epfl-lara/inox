/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bags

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
  | .BagType t => .ADTType N.bag [encTy N t]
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
  | .ADTType s ts => s != N.bag && noBags N ts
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
  | .ADTType s [t] => if s = N.bag then .BagType (decTy N t) else .ADTType s [decTy N t]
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

theorem encTys_inj {N : Names} {ts ts' : List Ty} (h : noBags N ts = true) (h' : noBags N ts' = true)
    (e : encTys N ts = encTys N ts') : ts = ts' := by
  rw [← decs_encs N ts h, e, decs_encs N ts' h']

theorem encParams_inj {N : Names} {ps ps' : List Param} (h : noBagPs N ps = true)
    (h' : noBagPs N ps' = true) (e : encParams N ps = encParams N ps') : ps = ps' := by
  rw [← decPs_encPs N ps h, e, decPs_encPs N ps' h']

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

end Inox.Encoded
