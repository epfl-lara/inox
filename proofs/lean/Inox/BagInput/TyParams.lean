/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncoder
public import Inox.CheckEquiv
public import Inox.EncTypeLaws
import all Inox.Semantics

@[expose] public section


/-!
# Substitutions of type parameters

The type parameters of a type (`mentionsIn`, `tpsIn`), and the substitutions `zip_params xs us` of the types
`us` for the type parameters `xs`: of types without these (`subst_unmentioned`), of substitutions
(`subst_comp`), and of the erasures of `us` (`erase_subst_erase`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded

mutual
/-- Whether a type has one of the type parameters `xs`, outside of the predicates of refinements. -/
def mentionsIn (xs : List Id) : Ty → Bool
  | .TypeParameter a => xs.contains a
  | .TupleType ts => mentionsInL xs ts
  | .SetType t | .BagType t | .RefinementType _ t _ => mentionsIn xs t
  | .MapType k v => mentionsIn xs k || mentionsIn xs v
  | .FunctionType ts t => mentionsInL xs ts || mentionsIn xs t
  | .ADTType _ ts => mentionsInL xs ts
  | .PiType ps t | .SigmaType ps t => mentionsInP xs ps || mentionsIn xs t
  | _ => false
def mentionsInL (xs : List Id) : List Ty → Bool
  | [] => false
  | t :: ts => mentionsIn xs t || mentionsInL xs ts
def mentionsInP (xs : List Id) : List Param → Bool
  | [] => false
  | .Param _ t :: ps => mentionsIn xs t || mentionsInP xs ps
end

mutual
/-- Whether the type parameters of a type, outside of the predicates of refinements, are among `xs`. -/
def tpsIn (xs : List Id) : Ty → Bool
  | .TypeParameter a => xs.contains a
  | .TupleType ts | .ADTType _ ts => tpsInL xs ts
  | .SetType t | .BagType t | .RefinementType _ t _ => tpsIn xs t
  | .MapType k v => tpsIn xs k && tpsIn xs v
  | .FunctionType ts t => tpsInL xs ts && tpsIn xs t
  | .PiType ps t | .SigmaType ps t => tpsInP xs ps && tpsIn xs t
  | _ => true
def tpsInL (xs : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => tpsIn xs t && tpsInL xs ts
def tpsInP (xs : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => tpsIn xs t && tpsInP xs ps
end

/-- The position of `a` in `xs`. -/
def idx : List Id → Id → Option Nat
  | [], _ => none
  | x :: xs, a => if a = x then some 0 else (idx xs a).map (· + 1)


theorem ctx_type_zip : ∀ (xs : List Id) (ts : List Ty) (a : Id),
    ctx_type (zip_params xs ts) a = (idx xs a).bind (ts[·]?)
  | [], _, a => by simp [zip_params, ctx_type, idx]
  | x :: xs, [], a => by
    simp only [zip_params, ctx_type, idx]
    split <;> simp
  | x :: xs, t :: ts, a => by
    simp only [zip_params, ctx_type, idx]
    split
    · simp
    · rw [ctx_type_zip xs ts a]; cases idx xs a <;> simp

theorem idx_lt : ∀ {xs : List Id} {a : Id} {i : Nat}, idx xs a = some i → i < xs.length
  | [], _, _, h => by simp [idx] at h
  | x :: xs, a, i, h => by
    simp only [idx] at h
    split at h
    · cases h; simp
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using idx_lt hj

theorem same_arity_iff : ∀ (xs : List Id) (ts : List Ty),
    same_arity xs ts = true ↔ xs.length = ts.length
  | [], [] => by simp [same_arity]
  | [], _ :: _ => by simp [same_arity]
  | _ :: _, [] => by simp [same_arity]
  | _ :: xs, _ :: ts => by simp [same_arity, same_arity_iff xs ts]

theorem idx_none {xs : List Id} {a : Id} (h : xs.contains a = false) : idx xs a = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [idx, h.1, ih h.2]

mutual
/-- A type without the type parameters `xs` is its erasure under a substitution of these. -/
theorem subst_unmentioned (xs : List Id) (us : List Ty) : ∀ t : Ty, mentionsIn xs t = false →
    subst_type (zip_params xs us) t = erase t
  | .TypeParameter a, h => by
    simp only [mentionsIn] at h
    simp [subst_type, erase, ctx_type_zip, idx_none h]
  | .TupleType ts, h => by
    simp only [mentionsIn] at h
    simp only [subst_type, erase, subst_unmentionedL xs us ts h]
  | .SetType t, h => by
    simp only [mentionsIn] at h
    simp only [subst_type, erase, subst_unmentioned xs us t h]
  | .BagType t, h => by
    simp only [mentionsIn] at h
    simp only [subst_type, erase, subst_unmentioned xs us t h]
  | .RefinementType _ t _, h => by
    simp only [mentionsIn] at h
    simp only [subst_type, erase, subst_unmentioned xs us t h]
  | .MapType k v, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h
    simp only [subst_type, erase, subst_unmentioned xs us k h.1, subst_unmentioned xs us v h.2]
  | .FunctionType ts t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h
    simp only [subst_type, erase, subst_unmentionedL xs us ts h.1, subst_unmentioned xs us t h.2]
  | .ADTType _ ts, h => by
    simp only [mentionsIn] at h
    simp only [subst_type, erase, subst_unmentionedL xs us ts h]
  | .PiType ps t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h
    simp only [subst_type, erase, subst_unmentionedP xs us ps h.1, subst_unmentioned xs us t h.2]
  | .SigmaType ps t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h
    simp only [subst_type, erase, subst_unmentionedP xs us ps h.1, subst_unmentioned xs us t h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [subst_type, erase]
theorem subst_unmentionedL (xs : List Id) (us : List Ty) : ∀ ts : List Ty, mentionsInL xs ts = false →
    subst_types (zip_params xs us) ts = erase_all ts
  | [], _ => by simp [subst_types, erase_all]
  | t :: ts, h => by
    simp only [mentionsInL, Bool.or_eq_false_iff] at h
    simp only [subst_types, erase_all, subst_unmentioned xs us t h.1, subst_unmentionedL xs us ts h.2]
theorem subst_unmentionedP (xs : List Id) (us : List Ty) : ∀ ps : List Param, mentionsInP xs ps = false →
    subst_params (zip_params xs us) ps = erase_params ps
  | [], _ => by simp [subst_params, erase_params]
  | .Param _ t :: ps, h => by
    simp only [mentionsInP, Bool.or_eq_false_iff] at h
    simp only [subst_params, erase_params, subst_unmentioned xs us t h.1, subst_unmentionedP xs us ps h.2]
end

theorem idx_some {a : Id} : ∀ {xs : List Id}, xs.contains a = true → ∃ i, idx xs a = some i
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [idx]
    by_cases hax : a = x
    · exact ⟨0, by simp [hax]⟩
    · simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, hax, false_or] at h
      obtain ⟨i, hi⟩ := idx_some (xs := xs) (by simpa using h)
      exact ⟨i + 1, by simp [hax, hi]⟩

theorem ctx_type_zip_map (ys : List Id) (vs : List Ty) (F : Ty → Ty) (a : Id) :
    ctx_type (zip_params ys (vs.map F)) a = (ctx_type (zip_params ys vs) a).map F := by
  rw [ctx_type_zip, ctx_type_zip]
  cases idx ys a <;> simp [List.getElem?_map]

theorem ctx_type_zip_some_of {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length) {a : Id}
    (h : ys.contains a = true) : ∃ v, ctx_type (zip_params ys vs) a = some v := by
  obtain ⟨i, hi⟩ := idx_some h
  have hlt := idx_lt hi
  rw [ctx_type_zip, hi]
  exact ⟨vs[i], by simp only [Option.bind_some]; exact List.getElem?_eq_getElem (by omega)⟩

section Comp
variable (xs : List Id) (us : List Ty) {ys : List Id} {vs : List Ty}

mutual
/-- **Substitutions of substitutions**: substituting `us` for `xs` in the type where `vs` stand for
`ys` is substituting for `ys` the types `vs` where `us` stand for `xs`, for types whose type
parameters are of `ys`. -/
theorem subst_comp (hl : ys.length = vs.length) : ∀ T : Ty, tpsIn ys T = true →
    erase (subst_type (zip_params xs us) (subst_type (zip_params ys vs) T)) =
      erase (subst_type (zip_params ys (vs.map fun v => erase (subst_type (zip_params xs us) v))) T)
  | .TypeParameter a, h => by
    simp only [tpsIn] at h
    obtain ⟨v, hv⟩ := ctx_type_zip_some_of hl h
    simp only [subst_type, ctx_type_zip_map, hv, Option.map_some, erase_erase]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TupleType ts, h => by
    simp only [tpsIn] at h; simp only [subst_type, erase, subst_comp_all hl ts h]
  | .ADTType _ ts, h => by
    simp only [tpsIn] at h; simp only [subst_type, erase, subst_comp_all hl ts h]
  | .SetType t, h => by simp only [tpsIn] at h; simp only [subst_type, erase, subst_comp hl t h]
  | .BagType t, h => by simp only [tpsIn] at h; simp only [subst_type, erase, subst_comp hl t h]
  | .RefinementType _ t _, h => by simp only [tpsIn] at h; simp only [subst_type, subst_comp hl t h]
  | .MapType k v, h => by
    simp only [tpsIn, Bool.and_eq_true] at h; simp only [subst_type, erase, subst_comp hl k h.1, subst_comp hl v h.2]
  | .FunctionType ts t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, erase, subst_comp_all hl ts h.1, subst_comp hl t h.2]
  | .PiType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, erase, subst_comp_params hl ps h.1, subst_comp hl t h.2]
  | .SigmaType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, erase, Inox.QEquiv.subst_types_append, Inox.QEquiv.erase_all_append',
      subst_comp_params hl ps h.1, subst_types, erase_all, subst_comp hl t h.2]
theorem subst_comp_all (hl : ys.length = vs.length) : ∀ ts : List Ty, tpsInL ys ts = true →
    erase_all (subst_types (zip_params xs us) (subst_types (zip_params ys vs) ts)) =
      erase_all (subst_types (zip_params ys (vs.map fun v => erase (subst_type (zip_params xs us) v))) ts)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tpsInL, Bool.and_eq_true] at h
    simp only [subst_types, erase_all, subst_comp hl t h.1, subst_comp_all hl ts h.2]
theorem subst_comp_params (hl : ys.length = vs.length) : ∀ ps : List Param, tpsInP ys ps = true →
    erase_all (subst_types (zip_params xs us) (subst_params (zip_params ys vs) ps)) =
      erase_all (subst_params (zip_params ys (vs.map fun v => erase (subst_type (zip_params xs us) v))) ps)
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tpsInP, Bool.and_eq_true] at h
    simp only [subst_params, subst_types, erase_all, subst_comp hl t h.1, subst_comp_params hl ps h.2]
end

end Comp

theorem erase_all_eq_map_erase : ∀ us : List Ty, erase_all us = us.map erase
  | [] => rfl
  | u :: us => by simp [erase_all, erase_all_eq_map_erase us]

mutual
/-- Substituting types or their erasures erases to the same type. -/
theorem erase_subst_erase (xs : List Id) (us : List Ty) : ∀ T : Ty,
    erase (subst_type (zip_params xs (erase_all us)) T) = erase (subst_type (zip_params xs us) T)
  | .TypeParameter a => by
    simp only [subst_type, erase_all_eq_map_erase, ctx_type_zip_map]
    cases ctx_type (zip_params xs us) a <;> simp [erase_erase]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
  | .TupleType ts => by simp only [subst_type, erase, erase_subst_erase_all xs us ts]
  | .ADTType _ ts => by simp only [subst_type, erase, erase_subst_erase_all xs us ts]
  | .SetType t => by simp only [subst_type, erase, erase_subst_erase xs us t]
  | .BagType t => by simp only [subst_type, erase, erase_subst_erase xs us t]
  | .RefinementType _ t _ => by simp only [subst_type, erase_subst_erase xs us t]
  | .MapType k v => by simp only [subst_type, erase, erase_subst_erase xs us k, erase_subst_erase xs us v]
  | .FunctionType ts t => by
    simp only [subst_type, erase, erase_subst_erase_all xs us ts, erase_subst_erase xs us t]
  | .PiType ps t => by
    simp only [subst_type, erase, erase_subst_erase_params xs us ps, erase_subst_erase xs us t]
  | .SigmaType ps t => by
    simp only [subst_type, erase, Inox.QEquiv.erase_all_append', erase_subst_erase_params xs us ps, erase_all,
      erase_subst_erase xs us t]
theorem erase_subst_erase_all (xs : List Id) (us : List Ty) : ∀ ts : List Ty,
    erase_all (subst_types (zip_params xs (erase_all us)) ts) = erase_all (subst_types (zip_params xs us) ts)
  | [] => rfl
  | t :: ts => by simp only [subst_types, erase_all, erase_subst_erase xs us t, erase_subst_erase_all xs us ts]
theorem erase_subst_erase_params (xs : List Id) (us : List Ty) : ∀ ps : List Param,
    erase_all (subst_params (zip_params xs (erase_all us)) ps) = erase_all (subst_params (zip_params xs us) ps)
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [subst_params, erase_all, erase_subst_erase xs us t, erase_subst_erase_params xs us ps]
end

theorem length_erase_all : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, length_erase_all ts]

/-- The erasure of the types that `us` for `xs` make of `ts`. -/
theorem erase_all_subst_types (xs : List Id) (us ts : List Ty) :
    erase_all (subst_types (zip_params xs us) ts) = ts.map fun v => erase (subst_type (zip_params xs us) v) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [subst_types, erase_all, List.map_cons, ih]

end Inox.BagInput
