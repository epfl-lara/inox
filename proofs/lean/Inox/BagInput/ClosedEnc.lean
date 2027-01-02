/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.ClosedTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-!
# Encodings without type parameters

What the encoder makes of an expression without type parameters (`noTPE`), in a context without type parameters, is
annotated with types without type parameters (`enc_ann`, `encLamBody_ann`): the types that it reads off the typing of
the expression have none (`type_of_noTP_closed`), in a closed program whose interpretations have none.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded

mutual
theorem noTP_encTy_eq (N : Inox.Bags.Names) : ∀ t : Ty, noTP (encTy N t) = noTP t
  | .BagType t => by simp only [encTy, noTP, noTPs, noTP_encTy_eq N t, Bool.and_true]
  | .TupleType ts => by simp only [encTy, noTP, noTPs_encTys_eq N ts]
  | .SetType t => by simp only [encTy, noTP, noTP_encTy_eq N t]
  | .MapType k v => by simp only [encTy, noTP, noTP_encTy_eq N k, noTP_encTy_eq N v]
  | .FunctionType ts t => by simp only [encTy, noTP, noTPs_encTys_eq N ts, noTP_encTy_eq N t]
  | .ADTType s ts => by simp only [encTy, noTP, noTPs_encTys_eq N ts]
  | .RefinementType y t p => by simp only [encTy, noTP, noTP_encTy_eq N t]
  | .PiType ps t => by simp only [encTy, noTP, noTPPs_encParams_eq N ps, noTP_encTy_eq N t]
  | .SigmaType ps t => by simp only [encTy, noTP, noTPPs_encParams_eq N ps, noTP_encTy_eq N t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by simp only [encTy]
theorem noTPs_encTys_eq (N : Inox.Bags.Names) : ∀ ts : List Ty, noTPs (encTys N ts) = noTPs ts
  | [] => rfl
  | t :: ts => by simp only [encTys, noTPs, noTP_encTy_eq N t, noTPs_encTys_eq N ts]
theorem noTPPs_encParams_eq (N : Inox.Bags.Names) : ∀ ps : List Param, noTPPs (encParams N ps) = noTPPs ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [encParams, noTPPs, noTP_encTy_eq N t, noTPPs_encParams_eq N ps]
end

@[simp] theorem any_encTys_eq (N : Inox.Bags.Names) : ∀ ts : List Ty,
    (encTys N ts).any (fun t => !noTP t) = ts.any (fun t => !noTP t)
  | [] => rfl
  | t :: ts => by simp only [encTys, List.any_cons, noTP_encTy_eq N t, any_encTys_eq N ts]

theorem any_noTPs : ∀ {ts : List Ty}, ts.any (fun t => !noTP t) = false → noTPs ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [noTPs, h.1, any_noTPs h.2, Bool.and_self]

/-- The types of a context have no type parameters. -/
def CtxC (ctx : List Param) : Prop := ∀ x t, ctx_type ctx x = some t → noTP t = true

theorem ctxC_cons {ctx : List Param} (h : CtxC ctx) {y : Id} {t : Ty} (ht : noTP t = true) :
    CtxC (.Param y t :: ctx) := fun x u hx => by
  simp only [ctx_type] at hx
  split at hx
  · cases hx; exact ht
  · exact h x u hx

theorem ctx_type_zip_mem {x : Id} {t : Ty} : ∀ {ids : List Id} {ts : List Ty},
    ctx_type (zip_params ids ts) x = some t → t ∈ ts
  | [], _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], h => by simp [zip_params, ctx_type] at h
  | y :: ids, u :: ts, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_mem h)

theorem ctx_type_append (x : Id) : ∀ A c : List Param,
    ctx_type (append_params A c) x = (ctx_type A x).or (ctx_type c x)
  | [], c => by simp [append_params, ctx_type]
  | .Param y t :: A, c => by
    simp only [append_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, ctx_type_append x A c]

theorem noTPs_mem_erase_subst {sub : List Param} {ts : List Ty} (h : ts.any (fun t => !noTP t) = false) :
    ∀ t ∈ erase_all (subst_types sub ts), noTP t = true := by
  rw [subst_types_noTP sub [] ts (any_noTPs h), subst_nils]
  exact noTPs_mem (noTPs_erase_of (noTPs_erase_of (any_noTPs h)))

/-- The context of the parameters of a lambda or a quantifier without type parameters. -/
theorem ctxC_params {sub ctx : List Param} {ps : List Param} (hps : (param_types ps).any (fun t => !noTP t) = false)
    (h : CtxC ctx) :
    CtxC (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) :=
  fun x t hx => by
    rw [ctx_type_append] at hx
    cases hz : ctx_type (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) x with
    | some u =>
      rw [hz] at hx; cases hx
      exact noTPs_mem_erase_subst hps t (ctx_type_zip_mem hz)
    | none => rw [hz] at hx; exact h x t hx

theorem noTPE_of {e : Expr} (h : anyE isAsmE (fun t => !noTP t) e = false) : noTPE e = true := by
  simp [noTPE, h]

section Enc
variable {N : Inox.Bags.Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub : List Param}

theorem bagElemTy_noTP (hK : ∀ t, noTP t = true → noTP (K.elemTy t) = true) (hcl : TypeOfSubst.closedCheck P = true)
    (hok : instances_ok P gt gt = true) (hg : InterpsNoTPs (TypeOfSubst.progIs P)) {ctx : List Param} {b : Expr}
    (hb : anyE isAsmE (fun t => !noTP t) b = false) (hctx : CtxC ctx) :
    noTP (bagElemTy K P gt sub ctx b) = true := by
  unfold bagElemTy
  split
  · next t ht =>
    have := type_of_noTP_closed hcl hok hg (noTPE_of hb) hctx ht
    simp only [noTP] at this
    exact hK t this
  · rfl

theorem mergeTys_noTP (hcl : TypeOfSubst.closedCheck P = true)
    (hok : instances_ok P gt gt = true) (hg : InterpsNoTPs (TypeOfSubst.progIs P)) {ctx : List Param} {b : Expr}
    (hb : anyE isAsmE (fun t => !noTP t) b = false) (hctx : CtxC ctx) :
    (mergeTys N P gt sub ctx b).any (fun t => !noTP t) = false := by
  unfold mergeTys
  split
  · next k v ht =>
    have := type_of_noTP_closed hcl hok hg (noTPE_of hb) hctx ht
    simp only [noTP, Bool.and_eq_true] at this
    simp [noTP_encTy_eq, noTP_erase_of this.1, noTP_erase_of this.2]
  · rfl

theorem encSingle_ann {A : Ty} (hA : noTP A = true) {m e' m' : Expr}
    (he : anyE (fun _ => false) (fun t => !noTP t) e' = false)
    (hm : anyE (fun _ => false) (fun t => !noTP t) m' = false) :
    anyE (fun _ => false) (fun t => !noTP t) (encSingle N K A m e' m') = false := by
  unfold encSingle
  split
  · split <;> simp [anyE, anyL, singleTree, hA, he]
  · simp [anyE, anyL, singleTree, hA, he, hm]

theorem snocs_ann {A : Ty} (hA : noTP A = true) : ∀ (qs : List ExprPair) {acc : Expr},
    anyE (fun _ => false) (fun t => !noTP t) acc = false → anyPairs (fun _ => false) (fun t => !noTP t) qs = false →
    anyE (fun _ => false) (fun t => !noTP t) (snocs N K A acc qs) = false
  | [], _, h, _ => h
  | .ExprPair e' m' :: qs, acc, h, hq => by
    simp only [anyPairs, Bool.or_eq_false_iff] at hq
    refine snocs_ann hA qs ?_ hq.2
    simp [snocStep, setTree, anyE, anyL, hA, h, hq.1.1, hq.1.2]

theorem encLamBody_ann (hK : ∀ t, noTP t = true → noTP (K.elemTy t) = true) (hcl : TypeOfSubst.closedCheck P = true)
    (hok : instances_ok P gt gt = true) (hg : InterpsNoTPs (TypeOfSubst.progIs P)) {ctx : List Param} {b : Expr}
    (hb : anyE isAsmE (fun t => !noTP t) b = false) (hctx : CtxC ctx)
    (ih : anyE (fun _ => false) (fun t => !noTP t) (enc N K P gt sub ctx b) = false) :
    anyE (fun _ => false) (fun t => !noTP t) (encLamBody N K P gt sub ctx b) = false := by
  rcases encLamBody_cases N K P gt sub ctx b with e | ⟨t, d, ht, -, -, e⟩ | ⟨us, d, ht, -, -, e⟩ <;> rw [e]
  · exact ih
  · have := type_of_noTP_closed hcl hok hg (noTPE_of hb) hctx ht
    simp only [noTP] at this
    simp [anyE, anyL, noTP_encTy_eq, hK t this, ih]
  · have hus := type_of_noTP_closed hcl hok hg (noTPE_of hb) hctx ht
    simp only [noTP] at hus
    refine anyE_tupleBody (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun A hA => ?_) ih
    obtain ⟨u, hu, t, ht, rfl, -⟩ := rebuildTs_elem hA
    simp [noTP_encTy_eq, hK t (noTP_bagElemOf (noTPs_of_mem hus hu) ht)]

mutual
/-- **What the encoder makes of an expression without type parameters**, in a context without type parameters, has
no type parameters in its annotations. -/
theorem enc_ann (hK : ∀ t, noTP t = true → noTP (K.elemTy t) = true) (hcl : TypeOfSubst.closedCheck P = true)
    (hok : instances_ok P gt gt = true) (hg : InterpsNoTPs (TypeOfSubst.progIs P)) :
    ∀ (e : Expr) (ctx : List Param), anyE isAsmE (fun t => !noTP t) e = false → CtxC ctx →
      anyE (fun _ => false) (fun t => !noTP t) (enc N K P gt sub ctx e) = false
  | .Let y v b, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have ihv := enc_ann hK hcl hok hg v ctx (by simp_all) hctx
    have hctx' : CtxC (match type_of P gt sub ctx v with
        | some t => .Param y t :: ctx
        | none => ctx) := by
      split
      · next t ht => exact ctxC_cons hctx (type_of_noTP_closed hcl hok hg (noTPE_of (by simp_all)) hctx ht)
      · exact hctx
    have ihb := enc_ann hK hcl hok hg b _ (by simp_all) hctx'
    simp only [enc, anyE, Bool.or_eq_false_iff, Bool.false_or]
    exact ⟨ihv, ihb⟩
  | .Lambda ps b, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have hps : (param_types ps).any (fun t => !noTP t) = false := by simp_all
    have hb : anyE isAsmE (fun t => !noTP t) b = false := by simp_all
    have hctx' := ctxC_params (sub := sub) hps hctx
    have ihb := enc_ann hK hcl hok hg b _ hb hctx'
    have := encLamBody_ann hK hcl hok hg hb hctx' ihb
    rw [enc_lambda]
    simp only [anyE, Bool.or_eq_false_iff, param_types_encParams, any_encTys_eq]
    simp_all
  | .Forall ps b, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have hps : (param_types ps).any (fun t => !noTP t) = false := by simp_all
    have hb : anyE isAsmE (fun t => !noTP t) b = false := by simp_all
    have ihb := enc_ann hK hcl hok hg b _ hb (ctxC_params (sub := sub) hps hctx)
    simp only [enc, anyE, Bool.or_eq_false_iff, param_types_encParams, any_encTys_eq]
    simp_all
  | .FiniteBag [] base, ctx, h, hctx => by
    simp only [anyE, anyPairs, Bool.or_eq_false_iff] at h
    have hb : noTP base = true := by simp_all
    have := hK base hb
    simp only [enc, anyE, anyL, Bool.or_eq_false_iff, List.any_cons, List.any_nil, noTP_encTy_eq]
    simp_all
  | .FiniteBag [.ExprPair e m] base, ctx, h, hctx => by
    simp only [anyE, anyPairs, Bool.or_eq_false_iff] at h
    have hb : noTP base = true := by simp_all
    have ihe := enc_ann hK hcl hok hg e ctx (by simp_all) hctx
    have ihm := enc_ann hK hcl hok hg m ctx (by simp_all) hctx
    simp only [enc]
    exact encSingle_ann (by rw [noTP_encTy_eq]; exact hK base hb) ihe ihm
  | .FiniteBag (.ExprPair e m :: q :: qs) base, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have hb : noTP base = true := by simp_all
    have hq : anyPairs isAsmE (fun t => !noTP t) (q :: qs) = false := by
      simp only [anyPairs, Bool.or_eq_false_iff] at h ⊢; simp_all
    simp only [anyPairs, Bool.or_eq_false_iff] at h
    have ihe := enc_ann hK hcl hok hg e ctx (by simp_all) hctx
    have ihm := enc_ann hK hcl hok hg m ctx (by simp_all) hctx
    have ihq := encPairs_ann hK hcl hok hg (q :: qs) ctx hq hctx
    have hA : noTP (encTy N (K.elemTy base)) = true := by rw [noTP_encTy_eq]; exact hK base hb
    simp only [enc]
    exact snocs_ann hA _ (encSingle_ann hA ihe ihm) ihq
  | .BagAdd b e, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have ihb := enc_ann hK hcl hok hg b ctx (by simp_all) hctx
    have ihe := enc_ann hK hcl hok hg e ctx (by simp_all) hctx
    have := bagElemTy_noTP (sub := sub) hK hcl hok hg (b := b) (by simp_all) hctx
    simp only [enc, anyE, anyL, treeOf, Bool.or_eq_false_iff, List.any_cons, List.any_nil, noTP_encTy_eq]
    simp_all
  | .MultiplicityInBag e b, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have ihb := enc_ann hK hcl hok hg b ctx (by simp_all) hctx
    have ihe := enc_ann hK hcl hok hg e ctx (by simp_all) hctx
    have := bagElemTy_noTP (sub := sub) hK hcl hok hg (b := b) (by simp_all) hctx
    simp only [enc, anyE, anyL, treeOf, Bool.or_eq_false_iff, List.any_cons, List.any_nil, noTP_encTy_eq]
    simp_all
  | .BagUnion a b, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have iha := enc_ann hK hcl hok hg a ctx (by simp_all) hctx
    have ihb := enc_ann hK hcl hok hg b ctx (by simp_all) hctx
    have := bagElemTy_noTP (sub := sub) hK hcl hok hg (b := a) (by simp_all) hctx
    simp only [enc, anyE, anyL, treeOf, Bool.or_eq_false_iff, List.any_cons, List.any_nil, noTP_encTy_eq]
    simp_all
  | .BagDifference a b, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have iha := enc_ann hK hcl hok hg a ctx (by simp_all) hctx
    have ihb := enc_ann hK hcl hok hg b ctx (by simp_all) hctx
    have := bagElemTy_noTP (sub := sub) hK hcl hok hg (b := a) (by simp_all) hctx
    simp only [enc, anyE, anyL, treeOf, Bool.or_eq_false_iff, List.any_cons, List.any_nil, noTP_encTy_eq]
    simp_all
  | .BagIntersection a b, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have iha := enc_ann hK hcl hok hg a ctx (by simp_all) hctx
    have ihb := enc_ann hK hcl hok hg b ctx (by simp_all) hctx
    have := bagElemTy_noTP (sub := sub) hK hcl hok hg (b := a) (by simp_all) hctx
    simp only [enc, anyE, anyL, treeOf, Bool.or_eq_false_iff, List.any_cons, List.any_nil, noTP_encTy_eq]
    simp_all
  | .MapMerge a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have ih0 := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have ih1 := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have ih2 := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    have := mergeTys_noTP (N := N) (sub := sub) hcl hok hg (b := a1) (by simp_all) hctx
    simp only [enc]
    split <;> simp only [anyE, anyL, Bool.or_eq_false_iff] <;> simp_all
  | .Assume a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Variable a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Application a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := encL_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .UninterpretedCall a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Error, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FunctionInvocation a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .IfExpr a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .CharLiteral a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVLiteral a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .IntegerLiteral a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FractionLiteral a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPLiteral a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BooleanLiteral a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .StringLiteral a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .UnitLiteral, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .RoundNearestTiesToEven, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .RoundNearestTiesToAway, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .RoundTowardPositive, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .RoundTowardNegative, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .RoundTowardZero, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .ADT a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .IsConstructor a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .ADTSelector a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Equals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .And a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Or a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Implies a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Not a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .StringConcat a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .SubString a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .StringLength a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Plus a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Minus a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .UMinus a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Times a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Division a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Remainder a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Modulo a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .LessThan a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .GreaterThan a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .LessEquals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .GreaterEquals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVNot a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVAnd a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVOr a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVXor a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVShiftLeft a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVAShiftRight a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVLShiftRight a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVNarrowingCast a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVWideningCast a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVUnsignedToSigned a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVSignedToUnsigned a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .BVToInt a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .IntToBV a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPEquals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPAdd a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPSub a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPUMinus a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPFMA a0 a1 a2 a3, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a3 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPMul a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPDiv a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPAbs a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPMax a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPMin a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPRound a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Sqrt a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPCast a0 a1 a2 a3, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a3 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPFromBinary a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPToBV a0 a1 a2 a3, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a3 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPToReal a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPLessThan a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPGreaterThan a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPLessEquals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPGreaterEquals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPIsZero a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPIsInfinite a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPIsNaN a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPIsNegative a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPIsPositive a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPIsNormal a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FPIsSubnormal a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .Tuple a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .TupleSelect a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FiniteSet a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .SetAdd a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .ElementOfSet a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .SubsetOf a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .SetIntersection a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .SetUnion a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .SetDifference a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .FiniteMap a0 a1 a2 a3, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := encPairs_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .MapApply a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .MapUpdated a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .PropAnd a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .PropOr a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := encL_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .PropImplies a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .PropNot a0, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .PropEquals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .PropIf a0 a1 a2, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a2 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .PropAssume a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .ExtEquals a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .ExtElementOfSet a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
  | .ExtSubsetOf a0 a1, ctx, h, hctx => by
    simp only [anyE, Bool.or_eq_false_iff] at h
    have := enc_ann hK hcl hok hg a0 ctx (by simp_all) hctx
    have := enc_ann hK hcl hok hg a1 ctx (by simp_all) hctx
    simp only [enc, anyE, Bool.or_eq_false_iff, any_encTys_eq, noTP_encTy_eq]
    simp_all
theorem encL_ann (hK : ∀ t, noTP t = true → noTP (K.elemTy t) = true) (hcl : TypeOfSubst.closedCheck P = true)
    (hok : instances_ok P gt gt = true) (hg : InterpsNoTPs (TypeOfSubst.progIs P)) :
    ∀ (es : List Expr) (ctx : List Param), anyL isAsmE (fun t => !noTP t) es = false → CtxC ctx →
      anyL (fun _ => false) (fun t => !noTP t) (encL N K P gt sub ctx es) = false
  | [], _, _, _ => rfl
  | e :: es, ctx, h, hctx => by
    simp only [anyL, Bool.or_eq_false_iff] at h
    simp only [encL, anyL, Bool.or_eq_false_iff]
    exact ⟨enc_ann hK hcl hok hg e ctx h.1 hctx, encL_ann hK hcl hok hg es ctx h.2 hctx⟩
theorem encPairs_ann (hK : ∀ t, noTP t = true → noTP (K.elemTy t) = true) (hcl : TypeOfSubst.closedCheck P = true)
    (hok : instances_ok P gt gt = true) (hg : InterpsNoTPs (TypeOfSubst.progIs P)) :
    ∀ (es : List ExprPair) (ctx : List Param), anyPairs isAsmE (fun t => !noTP t) es = false → CtxC ctx →
      anyPairs (fun _ => false) (fun t => !noTP t) (encPairs N K P gt sub ctx es) = false
  | [], _, _, _ => rfl
  | .ExprPair a b :: es, ctx, h, hctx => by
    simp only [anyPairs, Bool.or_eq_false_iff] at h
    simp only [encPairs, anyPairs, Bool.or_eq_false_iff]
    exact ⟨⟨enc_ann hK hcl hok hg a ctx h.1.1 hctx, enc_ann hK hcl hok hg b ctx h.1.2 hctx⟩,
      encPairs_ann hK hcl hok hg es ctx h.2 hctx⟩
end

end Enc

end Inox.BagInput
