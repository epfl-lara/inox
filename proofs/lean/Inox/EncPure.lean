module

public import Inox.TypedEncoder
public import Inox.TypeOfDeclared
import all Inox.Semantics

@[expose] public section


/-!
# The encoder keeps bodies pure

What the encoder makes of an expression that `pure-expr` accepts is accepted by `pure-expr`: the
encoder introduces only datatypes, bindings, conditionals and calls (`pure_enc`). Also the erasure of
types substituted by no type parameters (`erase_subst_nil`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section Pure
variable {N : Names} {K : EncCfg} {A : Ty} {ss : List ADTSort}

theorem pure_encSingle {m e' m' : Expr} (hA : declared_type ss A = true)
    (he : pure_expr ss e' = true) (hm : pure_expr ss m' = true) :
    pure_expr ss (encSingle N K A m e' m') = true := by
  unfold encSingle
  split
  · split <;> simp [pure_expr, pure_exprs, declared_types, singleTree, he, hA]
  · simp [pure_expr, pure_exprs, declared_types, singleTree, he, hm, hA]

theorem pure_snocStep {acc e' m' : Expr} (hA : declared_type ss A = true)
    (ha : pure_expr ss acc = true) (he : pure_expr ss e' = true)
    (hm : pure_expr ss m' = true) : pure_expr ss (snocStep N K A acc e' m') = true := by
  simp [snocStep, setTree, pure_expr, pure_exprs, declared_types, ha, he, hm, hA]

theorem pure_snocs (hA : declared_type ss A = true) : ∀ (l : List ExprPair) {acc : Expr},
    pure_expr ss acc = true → pure_entries ss l = true → pure_expr ss (snocs N K A acc l) = true
  | [], _, ha, _ => ha
  | .ExprPair e' m' :: l, _, ha, hl => by
    simp only [pure_entries, Bool.and_eq_true] at hl
    exact pure_snocs hA l (pure_snocStep hA ha hl.1.1 hl.1.2) hl.2

end Pure
section Enc
variable {N : Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub : List Param}
  {ss ss' : List ADTSort}
  (hD : ∀ t, declared_type ss t = true → declared_type ss' (encTy N t) = true)
  (hKd : ∀ t, declared_type ss t = true → declared_type ss (K.elemTy t) = true)
  (hsub : ∀ x u, ctx_type sub x = some u → declared_type ss u = true)
  (hTy : ∀ ctx e T, CtxDeclared ss ctx → pure_expr ss e = true → type_of P gt sub ctx e = some T →
    declared_type ss T = true)

include hD in
theorem encTys_decl : ∀ ts : List Ty, declared_types ss ts = true →
    declared_types ss' (encTys N ts) = true
  | [], _ => by simp [encTys, declared_types]
  | t :: ts, h => by
    simp only [declared_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨hD t h.1, encTys_decl ts h.2⟩

include hD in
theorem encParams_decl : ∀ ps : List Param, declared_params ss ps = true →
    declared_params ss' (encParams N ps) = true
  | [], _ => by simp [encParams, declared_params]
  | .Param _ t :: ps, h => by
    simp only [declared_params, encParams, Bool.and_eq_true] at h ⊢
    exact ⟨hD t h.1, encParams_decl ps h.2⟩

include hD hKd hTy in
theorem bagElemTy_decl {ctx : List Param} (hc : CtxDeclared ss ctx) {b : Expr}
    (hb : pure_expr ss b = true) : declared_type ss' (encTy N (bagElemTy K P gt sub ctx b)) = true := by
  unfold bagElemTy
  split
  · rename_i t ht
    have := hTy _ _ _ hc hb ht
    simp only [declared_type] at this
    exact hD _ (hKd _ this)
  · simp [encTy, declared_type]

include hD hTy in
theorem mergeTys_decl {ctx : List Param} (hc : CtxDeclared ss ctx) {m : Expr}
    (hm : pure_expr ss m = true) : declared_types ss' (mergeTys N P gt sub ctx m) = true := by
  unfold mergeTys
  split
  · rename_i k v hkv
    have := hTy _ _ _ hc hm hkv
    simp only [declared_type, Bool.and_eq_true] at this
    simp only [declared_types, hD _ (declared_erase ss _ this.1), hD _ (declared_erase ss _ this.2),
      Bool.and_self]
  · simp [declared_types]

theorem declared_of_mem {ss : List ADTSort} : ∀ {ts : List Ty} {u : Ty}, declared_types ss ts = true → u ∈ ts →
    declared_type ss u = true
  | t :: ts, u, h, hu => by
    simp only [declared_types, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact declared_of_mem h.2 hu

theorem declared_bagElemOf {ss : List ADTSort} {u t : Ty} (h : declared_type ss u = true) (ht : bagElemOf u = some t) :
    declared_type ss t = true := by
  cases u <;> simp only [bagElemOf, reduceCtorEq] at ht
  · cases ht; simpa [declared_type] using h
  · exact declared_bagElemOf (by simpa [declared_type] using h) ht

theorem pure_dropComps {ss : List ADTSort} {d : Id} :
    ∀ {cs : List Expr} {Ts : List (Option Ty)}, (∀ A, some A ∈ Ts → declared_type ss A = true) →
    pure_exprs ss cs = true → pure_exprs ss (dropComps d cs Ts) = true
  | [], [], _, h | [], _ :: _, _, h | _ :: _, [], _, h => h
  | c :: cs, T :: Ts, hA, h => by
    simp only [pure_exprs, Bool.and_eq_true] at h
    simp only [dropComps, pure_exprs, Bool.and_eq_true]
    refine ⟨?_, pure_dropComps (fun A h' => hA A (List.mem_cons_of_mem _ h')) h.2⟩
    cases T with
    | none => exact h.1
    | some A => simp [pure_expr, pure_exprs, declared_types, hA A List.mem_cons_self, h.1]

theorem pure_rebuildComps {ss : List ADTSort} {d : Id} {e : Expr} (he : pure_expr ss e = true) :
    ∀ (j : Int) {Ts : List (Option Ty)}, (∀ A, some A ∈ Ts → declared_type ss A = true) →
    pure_exprs ss (rebuildComps d e j Ts) = true
  | _, [], _ => by simp [rebuildComps, pure_exprs]
  | j, T :: Ts, hA => by
    simp only [rebuildComps, pure_exprs, Bool.and_eq_true]
    refine ⟨?_, pure_rebuildComps he (j + 1) (fun A h' => hA A (List.mem_cons_of_mem _ h'))⟩
    cases T with
    | none => simp [pure_expr, he]
    | some A => simp [pure_expr, pure_exprs, declared_types, hA A List.mem_cons_self, he]

/-- A rebuilt body of a lambda that gives tuples is pure where its encoding is, at declared types of components. -/
theorem pure_tupleBody {ss : List ADTSort} {d : Id} {Ts : List (Option Ty)} {b e' : Expr}
    (hA : ∀ A, some A ∈ Ts → declared_type ss A = true) (he : pure_expr ss e' = true) :
    pure_expr ss (tupleBody d Ts b e') = true := by
  unfold tupleBody
  split
  · simp only [pure_expr] at he ⊢; exact pure_dropComps hA he
  · simp only [rebuildTuple, pure_expr]; exact pure_rebuildComps he 1 hA

include hD hKd hTy in
/-- The encoding of the body of a lambda is pure where that of the expression is. -/
theorem pure_encLamBody {ctx : List Param} (hc : CtxDeclared ss ctx) {b : Expr} (hb : pure_expr ss b = true)
    (he : pure_expr ss' (enc N K P gt sub ctx b) = true) :
    pure_expr ss' (encLamBody N K P gt sub ctx b) = true := by
  rcases encLamBody_cases N K P gt sub ctx b with h | ⟨t, d, ht, -, -, h⟩ | ⟨us, d, ht, -, -, h⟩ <;> rw [h]
  · exact he
  · have := hTy _ _ _ hc hb ht
    simp only [declared_type] at this
    simp [pure_expr, pure_exprs, declared_types, hD _ (hKd _ this), he]
  · have hus := hTy _ _ _ hc hb ht
    simp only [declared_type] at hus
    refine pure_tupleBody (fun A hA => ?_) he
    obtain ⟨u, hu, t, ht, rfl, -⟩ := rebuildTs_elem hA
    exact hD _ (hKd _ (declared_bagElemOf (declared_of_mem hus hu) ht))

set_option hygiene false in
macro "pu_tac" : tactic => `(tactic| (
  intro h
  have hbe := fun {x} => bagElemTy_decl hD hKd hTy hc (b := x)
  have hme := fun {x} => mergeTys_decl hD hTy hc (m := x)
  have hDs := encTys_decl hD
  simp only [enc, encL, encPairs, pure_expr, pure_exprs, pure_entries, treeOf, declared_types, *,
    Bool.and_eq_true, Bool.false_eq_true, imp_false, true_and, and_true] at h ⊢
  (first | done | assumption | (simp_all; done) | grind)))

set_option linter.unusedSectionVars false

include hD hKd hsub hTy in
mutual
/-- What the encoder makes of a pure expression is pure, in a context of declared types. -/
theorem pure_enc : ∀ (e : Expr) (ctx : List Param), CtxDeclared ss ctx →
    pure_expr ss e = true → pure_expr ss' (enc N K P gt sub ctx e) = true
  | .Let y v b, ctx => by
    intro hc h
    simp only [pure_expr, Bool.and_eq_true] at h
    have hc' : CtxDeclared ss (match type_of P gt sub ctx v with
        | some t => .Param y t :: ctx
        | none => ctx) := by
      split
      · rename_i t ht; exact ctxDeclared_cons (hTy _ _ _ hc h.1 ht) hc
      · exact hc
    simp only [enc, pure_expr, Bool.and_eq_true]
    exact ⟨pure_enc v ctx hc h.1, pure_enc b _ hc' h.2⟩
  | .Lambda ps b, ctx => by
    intro hc h
    simp only [pure_expr, Bool.and_eq_true] at h
    rw [enc_lambda]
    simp only [pure_expr, Bool.and_eq_true]
    have hc' : CtxDeclared ss (append_params (zip_params (param_ids ps)
        (erase_all (subst_types sub (param_types ps)))) ctx) := ctxDeclared_append (ctxDeclared_zip (declared_erase_all ss _
      (declared_subst_types hsub _ (declared_param_types ss h.1)))) hc
    exact ⟨encParams_decl hD ps h.1, pure_encLamBody hD hKd hTy hc' h.2 (pure_enc b _ hc' h.2)⟩
  | .FiniteBag [] base, ctx => by
    intro _ h
    simp only [pure_expr, pure_entries, Bool.true_and] at h
    simp [enc, pure_expr, pure_exprs, declared_types, hD _ (hKd _ h)]
  | .FiniteBag [.ExprPair e m] base, ctx => by
    intro hc h
    simp only [pure_expr, pure_entries, Bool.and_eq_true] at h
    exact pure_encSingle (hD _ (hKd _ h.2)) (pure_enc e ctx hc h.1.1.1) (pure_enc m ctx hc h.1.1.2)
  | .FiniteBag (.ExprPair e m :: q :: qs) base, ctx => by
    intro hc h
    simp only [pure_expr, pure_entries, Bool.and_eq_true] at h
    exact pure_snocs (hD _ (hKd _ h.2)) _
      (pure_encSingle (hD _ (hKd _ h.2)) (pure_enc e ctx hc h.1.1.1) (pure_enc m ctx hc h.1.1.2))
      (pure_encPairs (q :: qs) ctx hc h.1.2)
  | .BagAdd a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .MultiplicityInBag a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BagUnion a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BagIntersection a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BagDifference a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .MapMerge a0 a1 a2, ctx => by
    intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc
    cases hm : K.merge <;> pu_tac
  | .Assume a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .Variable _, ctx => by intro hc; pu_tac
  | .Application a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_encL a1 ctx hc; pu_tac
  | .Forall a0 a1, ctx => by intro hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .UninterpretedCall _ a1 a2, ctx => by intro hc; have h2 := pure_encL a2 ctx hc; pu_tac
  | .Error, ctx => by intro hc; pu_tac
  | .FunctionInvocation _ a1 a2, ctx => by intro hc; have h2 := pure_encL a2 ctx hc; pu_tac
  | .IfExpr a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .CharLiteral _, ctx => by intro hc; pu_tac
  | .BVLiteral _ _ _, ctx => by intro hc; pu_tac
  | .IntegerLiteral _, ctx => by intro hc; pu_tac
  | .FractionLiteral _ _, ctx => by intro hc; pu_tac
  | .FPLiteral _ _ _, ctx => by intro hc; pu_tac
  | .BooleanLiteral _, ctx => by intro hc; pu_tac
  | .StringLiteral _, ctx => by intro hc; pu_tac
  | .UnitLiteral, ctx => by intro hc; pu_tac
  | .RoundNearestTiesToEven, ctx => by intro hc; pu_tac
  | .RoundNearestTiesToAway, ctx => by intro hc; pu_tac
  | .RoundTowardPositive, ctx => by intro hc; pu_tac
  | .RoundTowardNegative, ctx => by intro hc; pu_tac
  | .RoundTowardZero, ctx => by intro hc; pu_tac
  | .ADT _ a1 a2, ctx => by intro hc; have h2 := pure_encL a2 ctx hc; pu_tac
  | .IsConstructor a0 _, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .ADTSelector a0 _, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .Equals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .And a0, ctx => by intro hc; have h0 := pure_encL a0 ctx hc; pu_tac
  | .Or a0, ctx => by intro hc; have h0 := pure_encL a0 ctx hc; pu_tac
  | .Implies a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .Not a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .StringConcat a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .SubString a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .StringLength a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .Plus a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .Minus a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .UMinus a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .Times a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .Division a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .Remainder a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .Modulo a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .LessThan a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .GreaterThan a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .LessEquals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .GreaterEquals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BVNot a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .BVAnd a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BVOr a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BVXor a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BVShiftLeft a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BVAShiftRight a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BVLShiftRight a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .BVNarrowingCast a0 _, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .BVWideningCast a0 _, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .BVUnsignedToSigned a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .BVSignedToUnsigned a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .BVToInt a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .IntToBV _ _ a2, ctx => by intro hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .FPEquals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPAdd a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .FPSub a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .FPUMinus a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPFMA a0 a1 a2 a3, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; have h3 := pure_enc a3 ctx hc; pu_tac
  | .FPMul a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .FPDiv a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .FPAbs a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPMax a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPMin a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPRound a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .Sqrt a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPCast _ _ a2 a3, ctx => by intro hc; have h2 := pure_enc a2 ctx hc; have h3 := pure_enc a3 ctx hc; pu_tac
  | .FPFromBinary _ _ a2, ctx => by intro hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .FPToBV _ _ a2 a3, ctx => by intro hc; have h2 := pure_enc a2 ctx hc; have h3 := pure_enc a3 ctx hc; pu_tac
  | .FPToReal a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPLessThan a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPGreaterThan a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPLessEquals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPGreaterEquals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FPIsZero a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPIsInfinite a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPIsNaN a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPIsNegative a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPIsPositive a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPIsNormal a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FPIsSubnormal a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .Tuple a0, ctx => by intro hc; have h0 := pure_encL a0 ctx hc; pu_tac
  | .TupleSelect a0 _, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .FiniteSet a0 a1, ctx => by intro hc; have h0 := pure_encL a0 ctx hc; pu_tac
  | .SetAdd a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .ElementOfSet a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .SubsetOf a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .SetIntersection a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .SetUnion a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .SetDifference a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .FiniteMap a0 a1 a2 a3, ctx => by intro hc; have h0 := pure_encPairs a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .MapApply a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .MapUpdated a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .PropAnd a0, ctx => by intro hc; have h0 := pure_encL a0 ctx hc; pu_tac
  | .PropOr a0, ctx => by intro hc; have h0 := pure_encL a0 ctx hc; pu_tac
  | .PropImplies a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .PropNot a0, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; pu_tac
  | .PropEquals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .PropIf a0 a1 a2, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; have h2 := pure_enc a2 ctx hc; pu_tac
  | .PropAssume a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .ExtEquals a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .ExtElementOfSet a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
  | .ExtSubsetOf a0 a1, ctx => by intro hc; have h0 := pure_enc a0 ctx hc; have h1 := pure_enc a1 ctx hc; pu_tac
theorem pure_encL : ∀ (es : List Expr) (ctx : List Param), CtxDeclared ss ctx →
    pure_exprs ss es = true → pure_exprs ss' (encL N K P gt sub ctx es) = true
  | [], _ => by simp [encL, pure_exprs]
  | e :: es, ctx => by intro hc; have h0 := pure_enc e ctx hc; have h1 := pure_encL es ctx hc; pu_tac
theorem pure_encPairs : ∀ (es : List ExprPair) (ctx : List Param), CtxDeclared ss ctx →
    pure_entries ss es = true → pure_entries ss' (encPairs N K P gt sub ctx es) = true
  | [], _ => by simp [encPairs, pure_entries]
  | .ExprPair a b :: es, ctx => by
    intro hc
    have h0 := pure_enc a ctx hc; have h1 := pure_enc b ctx hc; have h2 := pure_encPairs es ctx hc
    pu_tac
end

end Enc

/-! ## Substitutions without type parameters -/

mutual
theorem erase_subst_nil : ∀ t : Ty, erase (subst_type [] t) = erase t
  | .TypeParameter x => by simp [subst_type, ctx_type]
  | .BagType t => by simp only [subst_type, erase, erase_subst_nil t]
  | .TupleType ts => by simp only [subst_type, erase, erase_substs_nil ts]
  | .SetType t => by simp only [subst_type, erase, erase_subst_nil t]
  | .MapType k v => by simp only [subst_type, erase, erase_subst_nil k, erase_subst_nil v]
  | .FunctionType ts t => by simp only [subst_type, erase, erase_substs_nil ts, erase_subst_nil t]
  | .ADTType _ ts => by simp only [subst_type, erase, erase_substs_nil ts]
  | .RefinementType _ t _ => by simp only [subst_type, erase, erase_subst_nil t]
  | .PiType ps t => by simp only [subst_type, erase, erase_substp_nil ps, erase_subst_nil t]
  | .SigmaType ps t => by
    simp only [subst_type, erase, erase_all_append, erase_substp_nil ps, erase_all, erase_subst_nil t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by simp [subst_type]
theorem erase_substs_nil : ∀ ts : List Ty, erase_all (subst_types [] ts) = erase_all ts
  | [] => rfl
  | t :: ts => by simp only [subst_types, erase_all, erase_subst_nil t, erase_substs_nil ts]
theorem erase_substp_nil : ∀ ps : List Param, erase_all (subst_params [] ps) = erase_params ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [subst_params, erase_all, erase_params, erase_subst_nil t, erase_substp_nil ps]
end

end Inox.Encoded
