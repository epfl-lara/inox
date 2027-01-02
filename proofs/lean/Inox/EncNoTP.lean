/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeParams
public import Inox.EncPure
public import Inox.EncTypeLaws
import all Inox.Semantics

@[expose] public section

/-!
# The encoder keeps expressions without type parameters

The encoding of an expression whose annotations have no type parameters, and that assumes no
proposition (`noTPE`), has none either (`nt_enc`, `nt_encLamBody`), in a context of types without type
parameters, where the types that `type_of` gives such expressions have none and the types of the
elements of bags keep none: the encoder annotates only with encodings of annotations, of the types of
elements of bags, and of the types of maps that `type_of` gives.
-/

namespace Inox.Encoded

open Inox.Semantics

theorem noTPs_append_types : ∀ {ts us : List Ty}, noTPs ts = true → noTPs us = true → noTPs (append_types ts us) = true
  | [], _, _, h => by simpa [append_types] using h
  | t :: ts, us, h1, h2 => by
    simp only [noTPs, Bool.and_eq_true] at h1
    simp only [append_types, noTPs, h1.1, noTPs_append_types h1.2 h2, Bool.and_self]

mutual
theorem noTP_erase : ∀ t : Ty, noTP t = true → noTP (erase t) = true
  | .TupleType ts, h => by simp only [noTP] at h; simp only [erase, noTP, noTPs_erase_all ts h]
  | .ADTType _ ts, h => by simp only [noTP] at h; simp only [erase, noTP, noTPs_erase_all ts h]
  | .SetType t, h => by simp only [noTP] at h; simp only [erase, noTP, noTP_erase t h]
  | .BagType t, h => by simp only [noTP] at h; simp only [erase, noTP, noTP_erase t h]
  | .RefinementType _ t _, h => by simp only [noTP] at h; simp only [erase, noTP_erase t h]
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true] at h; simp only [erase, noTP, noTP_erase k h.1, noTP_erase v h.2, Bool.and_self]
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTPs_erase_all ts h.1, noTP_erase t h.2, Bool.and_self]
  | .PiType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTPs_erase_params ps h.1, noTP_erase t h.2, Bool.and_self]
  | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP]
    exact noTPs_append_types (noTPs_erase_params ps h.1) (by simp [noTPs, noTP_erase t h.2])
  | .TypeParameter _, h => by simp [noTP] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by simp [erase, noTP]
theorem noTPs_erase_all : ∀ ts : List Ty, noTPs ts = true → noTPs (erase_all ts) = true
  | [], _ => by simp [erase_all, noTPs]
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [erase_all, noTPs, noTP_erase t h.1, noTPs_erase_all ts h.2, Bool.and_self]
theorem noTPs_erase_params : ∀ ps : List Param, noTPPs ps = true → noTPs (erase_params ps) = true
  | [], _ => by simp [erase_params, noTPs]
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [erase_params, noTPs, noTP_erase t h.1, noTPs_erase_params ps h.2, Bool.and_self]
end

mutual
theorem noTP_encTy (N : Inox.Bags.Names) : ∀ t : Ty, noTP t = true → noTP (encTy N t) = true
  | .TupleType ts, h => by simp only [noTP] at h; simp only [encTy, noTP, noTPs_encTys N ts h]
  | .ADTType _ ts, h => by simp only [noTP] at h; simp only [encTy, noTP, noTPs_encTys N ts h]
  | .SetType t, h => by simp only [noTP] at h; simp only [encTy, noTP, noTP_encTy N t h]
  | .BagType t, h => by simp only [noTP] at h; simp only [encTy, noTP, noTPs, noTP_encTy N t h, Bool.and_self]
  | .RefinementType _ t _, h => by simp only [noTP] at h; simp only [encTy, noTP, noTP_encTy N t h]
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [encTy, noTP, noTP_encTy N k h.1, noTP_encTy N v h.2, Bool.and_self]
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [encTy, noTP, noTPs_encTys N ts h.1, noTP_encTy N t h.2, Bool.and_self]
  | .PiType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [encTy, noTP, noTPPs_encParams N ps h.1, noTP_encTy N t h.2, Bool.and_self]
  | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [encTy, noTP, noTPPs_encParams N ps h.1, noTP_encTy N t h.2, Bool.and_self]
  | .TypeParameter _, h => by simp [noTP] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by simp [encTy, noTP]
theorem noTPs_encTys (N : Inox.Bags.Names) : ∀ ts : List Ty, noTPs ts = true → noTPs (encTys N ts) = true
  | [], _ => by simp [encTys, noTPs]
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [encTys, noTPs, noTP_encTy N t h.1, noTPs_encTys N ts h.2, Bool.and_self]
theorem noTPPs_encParams (N : Inox.Bags.Names) : ∀ ps : List Param, noTPPs ps = true → noTPPs (encParams N ps) = true
  | [], _ => by simp [encParams, noTPPs]
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [encParams, noTPPs, noTP_encTy N t h.1, noTPPs_encParams N ps h.2, Bool.and_self]
end

theorem noTPPs_zip : ∀ (qs : List Id) {ts : List Ty}, noTPs ts = true → noTPPs (zip_params qs ts) = true
  | [], _, _ => by simp [zip_params, noTPPs]
  | _ :: _, [], _ => by simp [zip_params, noTPPs]
  | _ :: qs, t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [zip_params, noTPPs, h.1, noTPPs_zip qs h.2, Bool.and_self]


theorem noTPs_all' : ∀ {ts : List Ty}, ts.any (fun t => !noTP t) = false → noTPs ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [noTPs, h.1, noTPs_all' h.2, Bool.and_self]

theorem any_of_noTPs : ∀ {ts : List Ty}, noTPs ts = true → ts.any (fun t => !noTP t) = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [List.any_cons, h.1, any_of_noTPs h.2, Bool.not_true, Bool.or_self]

theorem noTPs_param_types : ∀ {ps : List Param}, noTPPs ps = true ↔ noTPs (param_types ps) = true
  | [] => by simp [noTPPs, noTPs, param_types]
  | .Param _ t :: ps => by simp [noTPPs, noTPs, param_types, noTPs_param_types (ps := ps)]

theorem noTPPs_append : ∀ {ps qs : List Param}, noTPPs ps = true → noTPPs qs = true →
    noTPPs (append_params ps qs) = true
  | [], _, _, h => by simpa [append_params] using h
  | .Param _ t :: ps, qs, h1, h2 => by
    simp only [noTPPs, Bool.and_eq_true] at h1
    simp only [append_params, noTPPs, h1.1, noTPPs_append h1.2 h2, Bool.and_self]

theorem noTPs_erase_subst (sub : List Param) {ts : List Ty} (h : noTPs ts = true) :
    noTPs (erase_all (subst_types sub ts)) = true := by
  rw [subst_types_noTP sub [] ts h, erase_substs_nil]; exact noTPs_erase_all ts h


/-- The predicate of `anyE` on the types with type parameters. -/
abbrev tq : Ty → Bool := fun t => !noTP t

theorem any_tq_iff {ts : List Ty} : ts.any tq = false ↔ noTPs ts = true :=
  ⟨noTPs_all', any_of_noTPs⟩

theorem tq_false_iff {t : Ty} : tq t = false ↔ noTP t = true := by simp [tq]

section NoTP
variable {N : Inox.Bags.Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub : List Param}
  (hK : ∀ t, noTP t = true → noTP (K.elemTy t) = true)
  (hTy : ∀ ctx e T, noTPPs ctx = true → anyE isAsmE tq e = false → type_of P gt sub ctx e = some T →
    noTP T = true)
include hK hTy

theorem nt_bagElemTy {ctx : List Param} (hc : noTPPs ctx = true) {b : Expr} (hb : anyE isAsmE tq b = false) :
    noTP (bagElemTy K P gt sub ctx b) = true := by
  unfold bagElemTy
  split
  · rename_i t ht
    have := hTy _ _ _ hc hb ht
    simp only [noTP] at this
    exact hK t this
  · rfl

omit hK in
theorem nt_mergeTys {ctx : List Param} (hc : noTPPs ctx = true) {m : Expr} (hm : anyE isAsmE tq m = false) :
    noTPs (mergeTys N P gt sub ctx m) = true := by
  unfold mergeTys
  split
  · rename_i k v hkv
    have := hTy _ _ _ hc hm hkv
    simp only [noTP, Bool.and_eq_true] at this
    simp [noTPs, noTP_encTy N _ (noTP_erase _ this.1), noTP_encTy N _ (noTP_erase _ this.2)]
  · rfl

omit hK hTy in
theorem nt_singleTree {A : Ty} (hA : noTP A = true) {e' m' : Expr} (he : anyE isAsmE tq e' = false)
    (hm : anyE isAsmE tq m' = false) : anyE isAsmE tq (singleTree N A e' m') = false := by
  simp [singleTree, anyE, anyL, isAsmE, hA, he, hm]

omit hK hTy in
theorem nt_encSingle {A : Ty} (hA : noTP A = true) {m e' m' : Expr} (he : anyE isAsmE tq e' = false)
    (hm : anyE isAsmE tq m' = false) : anyE isAsmE tq (encSingle N K A m e' m') = false := by
  unfold encSingle
  split
  · split
    · simp [anyE, anyL, isAsmE, hA, he]
    · simp [anyE, isAsmE, he, nt_singleTree hA (e' := .Variable _) (m' := .IntegerLiteral _) (by simp [anyE, isAsmE])
        (by simp [anyE, isAsmE])]
  · simp [anyE, isAsmE, he, nt_singleTree (N := N) hA (e' := .Variable _) (by simp [anyE, isAsmE]) hm]

omit hK hTy in
theorem nt_snocs {A : Ty} (hA : noTP A = true) : ∀ (l : List ExprPair) {acc : Expr},
    anyE isAsmE tq acc = false → anyPairs isAsmE tq l = false → anyE isAsmE tq (snocs N K A acc l) = false
  | [], _, ha, _ => ha
  | .ExprPair e' m' :: l, _, ha, hl => by
    simp only [anyPairs, Bool.or_eq_false_iff] at hl
    exact nt_snocs hA l (by simp [snocStep, setTree, anyE, anyL, isAsmE, hA, ha, hl.1.1, hl.1.2]) hl.2

omit hK hTy in
theorem any_encTys {ts : List Ty} (h : ts.any tq = false) : (encTys N ts).any tq = false :=
  any_tq_iff.2 (noTPs_encTys N _ (any_tq_iff.1 h))

omit hK hTy in
theorem tq_encTy {t : Ty} (h : tq t = false) : tq (encTy N t) = false :=
  tq_false_iff.2 (noTP_encTy N _ (tq_false_iff.1 h))

omit hK hTy in
theorem any_encParams {ps : List Param} (h : (param_types ps).any tq = false) :
    (param_types (encParams N ps)).any tq = false := by
  rw [param_types_encParams]; exact any_encTys h

omit hK hTy in
theorem noTPPs_bodyCtx {ps ctx : List Param} (h : (param_types ps).any tq = false) (hc : noTPPs ctx = true) :
    noTPPs (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) = true :=
  noTPPs_append (noTPPs_zip _ (noTPs_erase_subst sub (any_tq_iff.1 h))) hc

theorem nt_elemTy_of {ctx : List Param} (hc : noTPPs ctx = true) {b : Expr} (hb : anyE isAsmE tq b = false)
    {t : Ty} (ht : type_of P gt sub ctx b = some (.BagType t)) : noTP (encTy N (K.elemTy t)) = true :=
  noTP_encTy N _ (hK t (by simpa [noTP] using hTy _ _ _ hc hb ht))

omit hTy in
theorem nt_rebuildTs {us : List Ty} (h : noTPs us = true) :
    ∀ A, some A ∈ (us.map K.elemTy).map (Inox.Bags.rebuildT N K.dropTys) → tq A = false := by
  intro A hA
  obtain ⟨u, hu, t, ht, rfl, -⟩ := rebuildTs_elem hA
  exact tq_false_iff.2 (noTP_encTy N _ (hK t (noTP_bagElemOf (noTPs_of_mem h hu) ht)))

/-- The body of a closure, as the encoder gives it, keeps no type parameters where its encoding keeps none. -/
theorem nt_lamBody_of {ctx : List Param} (hc : noTPPs ctx = true) {b : Expr} (hb : anyE isAsmE tq b = false)
    (ih : anyE isAsmE tq (enc N K P gt sub ctx b) = false) :
    anyE isAsmE tq (encLamBody N K P gt sub ctx b) = false := by
  rcases encLamBody_cases N K P gt sub ctx b with e | ⟨t, d, ht, -, -, e⟩ | ⟨us, d, ht, -, -, e⟩ <;> rw [e]
  · exact ih
  · have := nt_elemTy_of (N := N) hK hTy hc hb ht
    simp [anyE, anyL, isAsmE, ih, this]
  · have hus : noTPs us = true := by simpa [noTP] using hTy _ _ _ hc hb ht
    exact anyE_tupleBody (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (nt_rebuildTs hK hus) ih

macro "nt_tac" : tactic => `(tactic| (
  intro h
  simp only [enc, encL, encPairs, anyE, anyL, anyPairs, isAsmE, treeOf, Bool.or_eq_false_iff, Bool.false_or,
    Bool.or_false, true_and, and_true, List.any_nil] at h ⊢
  (first | done | (simp_all [any_encTys, tq_encTy]; done) | grind [any_encTys, tq_encTy])))

set_option linter.unusedSectionVars false in
mutual
/-- **The encoder introduces no type parameters**: the encoding of an expression without type parameters, in a
context without type parameters, has none. -/
theorem nt_enc : ∀ (e : Expr) (ctx : List Param), noTPPs ctx = true →
    anyE isAsmE tq e = false → anyE isAsmE tq (enc N K P gt sub ctx e) = false
  | .Let y v b, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hc' : noTPPs (match type_of P gt sub ctx v with
        | some t => .Param y t :: ctx
        | none => ctx) = true := by
      split
      · rename_i t ht; simp only [noTPPs, hTy _ _ _ hc h.1 ht, hc, Bool.and_self]
      · exact hc
    simp only [enc, anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff]
    exact ⟨nt_enc v ctx hc h.1, nt_enc b _ hc' h.2⟩
  | .Lambda ps b, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hc' := noTPPs_bodyCtx (sub := sub) h.1 hc
    rw [enc_lambda]
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff]
    exact ⟨any_encParams h.1, nt_lamBody_of hK hTy hc' h.2 (nt_enc b _ hc' h.2)⟩
  | .FiniteBag [] base, ctx, hc => by
    intro h
    simp only [anyE, anyPairs, isAsmE, Bool.false_or] at h
    have hA := noTP_encTy N _ (hK base (tq_false_iff.1 h))
    simp [enc, anyE, anyL, isAsmE, hA]
  | .FiniteBag [.ExprPair e m] base, ctx, hc => by
    intro h
    simp only [anyE, anyPairs, isAsmE, Bool.false_or, Bool.or_false, Bool.or_eq_false_iff] at h
    have hA := noTP_encTy N _ (hK base (tq_false_iff.1 h.2))
    exact nt_encSingle hA (nt_enc e ctx hc h.1.1) (nt_enc m ctx hc h.1.2)
  | .FiniteBag (.ExprPair e m :: q :: qs) base, ctx, hc => by
    intro h
    simp only [anyE, anyPairs, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hA := noTP_encTy N _ (hK base (tq_false_iff.1 h.2))
    have hq : anyPairs isAsmE tq (q :: qs) = false := by
      cases q; simpa only [anyPairs, Bool.or_eq_false_iff, and_assoc] using h.1.2
    exact nt_snocs hA _ (nt_encSingle hA (nt_enc e ctx hc h.1.1.1) (nt_enc m ctx hc h.1.1.2))
      (nt_encPairs (q :: qs) ctx hc hq)
  | .MapMerge a0 a1 a2, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hm := any_tq_iff.2 (nt_mergeTys (N := N) hTy hc h.1.2)
    simp only [enc]
    cases K.merge <;> simp [anyE, anyL, isAsmE, hm, nt_enc a0 ctx hc h.1.1, nt_enc a1 ctx hc h.1.2, nt_enc a2 ctx hc h.2]
  | .BagAdd a0 a1, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hA := noTP_encTy N _ (nt_bagElemTy hK hTy hc h.1)
    simp [enc, anyE, anyL, isAsmE, treeOf, hA, nt_enc a0 ctx hc h.1, nt_enc a1 ctx hc h.2]
  | .MultiplicityInBag a0 a1, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hA := noTP_encTy N _ (nt_bagElemTy hK hTy hc h.2)
    simp [enc, anyE, anyL, isAsmE, treeOf, hA, nt_enc a0 ctx hc h.1, nt_enc a1 ctx hc h.2]
  | .BagUnion a0 a1, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hA := noTP_encTy N _ (nt_bagElemTy hK hTy hc h.1)
    simp [enc, anyE, anyL, isAsmE, treeOf, hA, nt_enc a0 ctx hc h.1, nt_enc a1 ctx hc h.2]
  | .BagIntersection a0 a1, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hA := noTP_encTy N _ (nt_bagElemTy hK hTy hc h.1)
    simp [enc, anyE, anyL, isAsmE, treeOf, hA, nt_enc a0 ctx hc h.1, nt_enc a1 ctx hc h.2]
  | .BagDifference a0 a1, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hA := noTP_encTy N _ (nt_bagElemTy hK hTy hc h.1)
    simp [enc, anyE, anyL, isAsmE, treeOf, hA, nt_enc a0 ctx hc h.1, nt_enc a1 ctx hc h.2]
  | .Assume a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .Variable _, ctx, hc => by nt_tac
  | .Application a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_encL a1 ctx hc; nt_tac
  | .Forall a0 a1, ctx, hc => by
    intro h
    simp only [anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff] at h
    have hc' := noTPPs_bodyCtx (sub := sub) h.1 hc
    simp only [enc, anyE, isAsmE, Bool.false_or, Bool.or_eq_false_iff]
    exact ⟨any_encParams h.1, nt_enc a1 _ hc' h.2⟩
  | .UninterpretedCall _ a1 a2, ctx, hc => by have h2 := nt_encL a2 ctx hc; nt_tac
  | .Error, ctx, hc => by nt_tac
  | .FunctionInvocation _ a1 a2, ctx, hc => by have h2 := nt_encL a2 ctx hc; nt_tac
  | .IfExpr a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .CharLiteral _, ctx, hc => by nt_tac
  | .BVLiteral _ _ _, ctx, hc => by nt_tac
  | .IntegerLiteral _, ctx, hc => by nt_tac
  | .FractionLiteral _ _, ctx, hc => by nt_tac
  | .FPLiteral _ _ _, ctx, hc => by nt_tac
  | .BooleanLiteral _, ctx, hc => by nt_tac
  | .StringLiteral _, ctx, hc => by nt_tac
  | .UnitLiteral, ctx, hc => by nt_tac
  | .RoundNearestTiesToEven, ctx, hc => by nt_tac
  | .RoundNearestTiesToAway, ctx, hc => by nt_tac
  | .RoundTowardPositive, ctx, hc => by nt_tac
  | .RoundTowardNegative, ctx, hc => by nt_tac
  | .RoundTowardZero, ctx, hc => by nt_tac
  | .ADT _ a1 a2, ctx, hc => by have h2 := nt_encL a2 ctx hc; nt_tac
  | .IsConstructor a0 _, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .ADTSelector a0 _, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .Equals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .And a0, ctx, hc => by have h0 := nt_encL a0 ctx hc; nt_tac
  | .Or a0, ctx, hc => by have h0 := nt_encL a0 ctx hc; nt_tac
  | .Implies a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .Not a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .StringConcat a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .SubString a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .StringLength a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .Plus a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .Minus a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .UMinus a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .Times a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .Division a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .Remainder a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .Modulo a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .LessThan a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .GreaterThan a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .LessEquals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .GreaterEquals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .BVNot a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .BVAnd a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .BVOr a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .BVXor a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .BVShiftLeft a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .BVAShiftRight a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .BVLShiftRight a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .BVNarrowingCast a0 _, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .BVWideningCast a0 _, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .BVUnsignedToSigned a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .BVSignedToUnsigned a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .BVToInt a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .IntToBV _ _ a2, ctx, hc => by have h2 := nt_enc a2 ctx hc; nt_tac
  | .FPEquals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPAdd a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .FPSub a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .FPUMinus a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPFMA a0 a1 a2 a3, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; have h3 := nt_enc a3 ctx hc; nt_tac
  | .FPMul a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .FPDiv a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .FPAbs a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPMax a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPMin a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPRound a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .Sqrt a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPCast _ _ a2 a3, ctx, hc => by have h2 := nt_enc a2 ctx hc; have h3 := nt_enc a3 ctx hc; nt_tac
  | .FPFromBinary _ _ a2, ctx, hc => by have h2 := nt_enc a2 ctx hc; nt_tac
  | .FPToBV _ _ a2 a3, ctx, hc => by have h2 := nt_enc a2 ctx hc; have h3 := nt_enc a3 ctx hc; nt_tac
  | .FPToReal a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPLessThan a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPGreaterThan a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPLessEquals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPGreaterEquals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FPIsZero a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPIsInfinite a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPIsNaN a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPIsNegative a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPIsPositive a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPIsNormal a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FPIsSubnormal a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .Tuple a0, ctx, hc => by have h0 := nt_encL a0 ctx hc; nt_tac
  | .TupleSelect a0 _, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .FiniteSet a0 a1, ctx, hc => by have h0 := nt_encL a0 ctx hc; nt_tac
  | .SetAdd a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .ElementOfSet a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .SubsetOf a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .SetIntersection a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .SetUnion a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .SetDifference a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .FiniteMap a0 a1 a2 a3, ctx, hc => by have h0 := nt_encPairs a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .MapApply a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .MapUpdated a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .PropAnd a0, ctx, hc => by have h0 := nt_encL a0 ctx hc; nt_tac
  | .PropOr a0, ctx, hc => by have h0 := nt_encL a0 ctx hc; nt_tac
  | .PropImplies a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .PropNot a0, ctx, hc => by have h0 := nt_enc a0 ctx hc; nt_tac
  | .PropEquals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .PropIf a0 a1 a2, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; have h2 := nt_enc a2 ctx hc; nt_tac
  | .PropAssume a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .ExtEquals a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .ExtElementOfSet a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
  | .ExtSubsetOf a0 a1, ctx, hc => by have h0 := nt_enc a0 ctx hc; have h1 := nt_enc a1 ctx hc; nt_tac
theorem nt_encL : ∀ (es : List Expr) (ctx : List Param), noTPPs ctx = true →
    anyL isAsmE tq es = false → anyL isAsmE tq (encL N K P gt sub ctx es) = false
  | [], _, _ => by simp [encL, anyL]
  | e :: es, ctx, hc => by have h0 := nt_enc e ctx hc; have h1 := nt_encL es ctx hc; nt_tac
theorem nt_encPairs : ∀ (es : List ExprPair) (ctx : List Param), noTPPs ctx = true →
    anyPairs isAsmE tq es = false → anyPairs isAsmE tq (encPairs N K P gt sub ctx es) = false
  | [], _, _ => by simp [encPairs, anyPairs]
  | .ExprPair a b :: es, ctx, hc => by
    have h0 := nt_enc a ctx hc; have h1 := nt_enc b ctx hc; have h2 := nt_encPairs es ctx hc
    nt_tac
end

/-- The body of a closure, as the encoder gives it, keeps no type parameters where the body has none. -/
theorem nt_encLamBody {ctx : List Param} (hc : noTPPs ctx = true) {b : Expr} (h : anyE isAsmE tq b = false) :
    anyE isAsmE tq (encLamBody N K P gt sub ctx b) = false :=
  nt_lamBody_of hK hTy hc h (nt_enc hK hTy b ctx hc h)

end NoTP

end Inox.Encoded
