/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmPair
public import Inox.Joined.AsmVariants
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
# What type-checked code assumes of function values type checks

An expression that type checks with some instances assumes propositions about values that evaluation tells apart, or that
are assumptions of these instances (`asmOf_typed`). The latter type check with instances that extend the others
(`assumed_opT`): the instances have the type check of a proposition of the program that assumes the same. So what an
expression of some rank assumes type checks (`typedParts_of`), if what it assumes about values that evaluation tells apart
does.
-/

namespace Inox.Joined

open Inox.Semantics Inox.QEquiv

section
variable {P : Program}

/-- The operands of the proposition `p` are Boolean expressions that type check; any other expression is such a one. -/
def opT (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ Γ : List (Id × Ty)) (p : Expr) : Bool :=
  operT P GT σ (fun _ _ => true) Γ p

theorem opersT_iff {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {ok : List (Id × Ty) → Expr → Bool} : ∀ {es : List Expr},
    opersT P GT σ ok Γ es = true ↔ ∀ e ∈ es, operT P GT σ ok Γ e = true
  | [] => by simp [opersT]
  | e :: es => by simp [opersT, opersT_iff (es := es)]

theorem opersTc_iff {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} : ∀ {es : List Expr}, opersTc cs ss GT σ Γ es = true ↔ ∀ e ∈ es, operTc cs ss GT σ Γ e = true
  | [] => by simp [opersTc]
  | e :: es => by simp [opersTc, opersTc_iff (es := es)]

/-- A proposition that type checks has operands that do. -/
theorem opT_of_operTc {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} : ∀ (s : Nat) (e : Expr),
    sizeOf e < s → ∀ Γ, operTc (pCs P) (pSs P) GT σ Γ e = true → opT P GT σ Γ e = true
  | 0, _, h => by omega
  | s + 1, e, hs => by
    intro Γ h
    have ih : ∀ a : Expr, sizeOf a < s → ∀ {Γ}, operTc (pCs P) (pSs P) GT σ Γ a = true →
        operT P GT σ (fun _ _ => true) Γ a = true := fun a ha Γ h => opT_of_operTc s a ha Γ h
    have ihL : ∀ es : List Expr, sizeOf es < s → ∀ {Γ}, opersTc (pCs P) (pSs P) GT σ Γ es = true →
        opersT P GT σ (fun _ _ => true) Γ es = true := fun es hes Γ h =>
      opersT_iff.2 fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) (opersTc_iff.1 h a ha)
    unfold opT
    rw [operTc, Bool.or_eq_true] at h
    cases e <;> simp only [operT, Bool.and_true, Bool.and_eq_true] <;>
      first
        | (rcases h with h | h
           · exact h
           · simp [propTc] at h)
        | (rcases h with h | h
           · have ht := isTy_some h
             simp only [tcE] at ht
             split at ht <;> cases ht
           · simp only [propTc, Bool.and_eq_true] at h
             simp at hs
             first
              | exact ih _ (by omega) h
              | exact ihL _ (by omega) h
              | exact ih _ (by omega) h.2
              | exact ⟨ih _ (by omega) h.1, ih _ (by omega) h.2⟩
              | exact ⟨⟨ih _ (by omega) h.1.1, ih _ (by omega) h.1.2⟩, ih _ (by omega) h.2⟩)

theorem operTc_of_propTc {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {p : Expr} (h : propTc cs ss GT σ Γ p = true) : operTc cs ss GT σ Γ p = true := by
  rw [operTc, h, Bool.or_true]

/-- `opT` holds with more instances, and in contexts of the same types. -/
theorem opT_mono_of {GT GT' : List (Callee × List Ty × List Ty × Ty)} {σ σ' : List (Id × Ty)} (hA : InstAgree GT GT')
    (hσ : SubstAgree σ σ') : ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ {Γ Γ' : List (Id × Ty)}, CtxAgree Γ Γ' →
      opT P GT σ Γ e = true → opT P GT' σ' Γ' e = true
  | 0, _, h => by omega
  | s + 1, e, hs => by
    rename_i Γ Γ'; intro hC h
    have ih : ∀ a : Expr, sizeOf a < s → ∀ {Γ Γ' : List (Id × Ty)}, CtxAgree Γ Γ' →
        operT P GT σ (fun _ _ => true) Γ a = true → operT P GT' σ' (fun _ _ => true) Γ' a = true :=
      fun a ha _ _ hC h => opT_mono_of hA hσ s a ha hC h
    have ihL : ∀ es : List Expr, sizeOf es < s → opersT P GT σ (fun _ _ => true) Γ es = true →
        opersT P GT' σ' (fun _ _ => true) Γ' es = true := fun es hes h =>
      opersT_iff.2 fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) hC (opersT_iff.1 h a ha)
    have hb : ∀ {a : Expr}, isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) = true →
        isTy .BooleanType (tcE (pCs P) (pSs P) GT' σ' Γ' a) = true := fun {a} h => by
      cases hx : tcE (pCs P) (pSs P) GT σ Γ a with
      | none => rw [hx] at h; simp [isTy] at h
      | some T => rw [tcE_mono_of hA hσ a hC T hx, ← hx]; exact h
    unfold opT at h ⊢
    cases e <;> simp only [operT, Bool.and_true, Bool.and_eq_true] at h ⊢ <;>
      first
        | exact hb h
        | (simp at hs; exact ihL _ (by omega) h)
        | (simp at hs; exact ih _ (by omega) hC h)
        | (simp at hs; exact ⟨ih _ (by omega) hC h.1, ih _ (by omega) hC h.2⟩)
        | (simp at hs; exact ⟨⟨ih _ (by omega) hC h.1.1, ih _ (by omega) hC h.1.2⟩, ih _ (by omega) hC h.2⟩)
        | (simp at hs
           refine ih _ (by omega) ?_ h
           rw [paramCtx, paramCtx, hσ.all]
           exact hC.append _)

theorem opT_mono {GT GT' : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} (hA : InstAgree GT GT') {e : Expr}
    (h : opT P GT σ Γ e = true) : opT P GT' σ Γ e = true :=
  opT_mono_of hA (substAgree_refl σ) _ e (Nat.lt_succ_self _) (ctxAgree_refl Γ) h

theorem pair_forall_inv {ta tb : List TypeBinding} {rho ps : List IdPair} {xs : List Param} {b p : Expr}
    (h : pair_expr ta tb rho (.Forall xs b) p = some ps) : ∃ ys c, p = .Forall ys c := by
  cases p <;> unfold pair_expr at h <;> first | exact ⟨_, _, rfl⟩ | cases h

/-- **What matches a proposition whose operands type check has such operands**, with more instances. -/
theorem opT_pair {ta tb : List TypeBinding} {s1 s2 : List Param} (HS : SubPair ta tb s1 s2) : ∀ (s : Nat) (q p : Expr),
    sizeOf q < s → ∀ {rho ps : List IdPair} {c1 c2 : List Param} {gt : List Inst}, GoodInsts P gt →
      pair_expr ta tb rho q p = some ps → CRel rho ps c1 c2 → opT P (instL gt) (ctxL s1) (ctxL c1) q = true →
        ∃ gt', GoodInsts P gt' ∧ InstAgree (instL gt) (instL gt') ∧ opT P (instL gt') (ctxL s2) (ctxL c2) p = true
  | 0, _, _, h => by omega
  | s + 1, q, p, hs => by
    rename_i rho ps c1 c2 gt; intro hg hp hC h
    have ih : ∀ {a b : Expr} {rho ps : List IdPair} {c1 c2 : List Param} {gt : List Inst}, sizeOf a < s →
        GoodInsts P gt → pair_expr ta tb rho a b = some ps → CRel rho ps c1 c2 →
        operT P (instL gt) (ctxL s1) (fun _ _ => true) (ctxL c1) a = true →
        ∃ gt', GoodInsts P gt' ∧ InstAgree (instL gt) (instL gt') ∧
          operT P (instL gt') (ctxL s2) (fun _ _ => true) (ctxL c2) b = true :=
      fun hs hg hp hC h => opT_pair HS s _ _ hs hg hp hC h
    have ihL : ∀ {as bs : List Expr} {ps : List IdPair} {gt : List Inst}, sizeOf as < s →
        GoodInsts P gt → pair_exprs ta tb rho as bs = some ps → CRel rho ps c1 c2 →
        opersT P (instL gt) (ctxL s1) (fun _ _ => true) (ctxL c1) as = true →
        ∃ gt', GoodInsts P gt' ∧ InstAgree (instL gt) (instL gt') ∧
          opersT P (instL gt') (ctxL s2) (fun _ _ => true) (ctxL c2) bs = true := by
      intro as
      induction as with
      | nil =>
        intro bs ps gt _ hg h _ _
        cases bs with
        | nil => exact ⟨gt, hg, instAgree_refl _, rfl⟩
        | cons b bs => simp [pair_exprs] at h
      | cons a as iha =>
        intro bs ps gt hs hg hp hC h
        cases bs with
        | nil => simp [pair_exprs] at hp
        | cons b bs =>
          simp only [pair_exprs, join_iff] at hp
          obtain ⟨xs, ys, h1, h2, rfl⟩ := hp
          simp only [opersT, Bool.and_eq_true] at h
          simp only [List.cons.sizeOf_spec] at hs
          obtain ⟨gt1, hg1, hA1, t1⟩ := ih (by omega) hg h1 (hC.mono fun _ hq => List.mem_append_left _ hq) h.1
          obtain ⟨gt2, hg2, hA2, t2⟩ := iha (by omega) hg1 h2 (hC.mono fun _ hq => List.mem_append_right _ hq)
            (opersT_iff.2 fun e he => opT_mono hA1 (opersT_iff.1 h.2 e he))
          refine ⟨gt2, hg2, instAgree_trans hA1 hA2, ?_⟩
          simp only [opersT, Bool.and_eq_true]
          exact ⟨opT_mono hA2 t1, t2⟩
    have ih2 : ∀ {a b a' b' : Expr} {xs ys : List IdPair}, sizeOf a < s → sizeOf b < s →
        pair_expr ta tb rho a a' = some xs → pair_expr ta tb rho b b' = some ys → CRel rho (xs ++ ys) c1 c2 →
        operT P (instL gt) (ctxL s1) (fun _ _ => true) (ctxL c1) a = true →
        operT P (instL gt) (ctxL s1) (fun _ _ => true) (ctxL c1) b = true →
        ∃ gt', GoodInsts P gt' ∧ InstAgree (instL gt) (instL gt') ∧
          operT P (instL gt') (ctxL s2) (fun _ _ => true) (ctxL c2) a' = true ∧
          operT P (instL gt') (ctxL s2) (fun _ _ => true) (ctxL c2) b' = true := by
      intro a b a' b' xs ys ha hb h1 h2 hC t1 t2
      obtain ⟨gt1, hg1, hA1, t1⟩ := ih ha hg h1 (hC.mono fun _ hq => List.mem_append_left _ hq) t1
      obtain ⟨gt2, hg2, hA2, t2⟩ := ih hb hg1 h2 (hC.mono fun _ hq => List.mem_append_right _ hq) (opT_mono hA1 t2)
      exact ⟨gt2, hg2, instAgree_trans hA1 hA2, opT_mono hA2 t1, t2⟩
    have hb : isTy .BooleanType (tcE (pCs P) (pSs P) (instL gt) (ctxL s1) (ctxL c1) q) = true →
        ∃ gt', GoodInsts P gt' ∧ InstAgree (instL gt) (instL gt') ∧
          isTy .BooleanType (tcE (pCs P) (pSs P) (instL gt') (ctxL s2) (ctxL c2) p) = true := by
      intro h
      obtain ⟨gt', hg', hA, H⟩ := exists_variants hg HS q p
      refine ⟨gt', hg', hA, ?_⟩
      have := H _ _ _ _ hp hC
      obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
      rw [type_of_eq fs cs ss is eqs fx _ _ q (Nat.lt_succ_self _), type_of_eq fs cs ss is eqs fx _ _ p (Nat.lt_succ_self _)] at this
      change isTy _ (tcE cs ss _ _ _ p) = true
      have hm := tcE_mono hA q _ _ (isTy_some h)
      simp only [pCs, pSs] at hm
      rw [← this, hm]
      rfl
    unfold opT at h ⊢
    have hp0 := hp
    by_cases hq : ∃ xs b, q = .Forall xs b
    · obtain ⟨xs, b, rfl⟩ := hq
      obtain ⟨ys, c, rfl⟩ := pair_forall_inv hp
      unfold pair_expr at hp
      obtain ⟨as, bs, h1, h2, rfl⟩ := join_iff.1 hp
      simp only [operT] at h ⊢
      simp at hs
      have e := HS.params _ _ _ _ h1
      have hl := Inox.Equivalent.pair_params_length h1
      have hz : ∀ (σ : List Param) (zs : List Param) (Γ : List Param), paramCtx (ctxL σ) zs ++ ctxL Γ =
          ctxL (append_params (zip_params (param_ids zs) (erase_all (subst_types σ (param_types zs)))) Γ) := fun σ zs Γ => by
        rw [ctxL_append, ctxL_zip, subst_types_map, paramCtx]
      rw [hz] at h
      obtain ⟨gt', hg', hA, t⟩ := ih (by omega) hg h2 (CRel.binds _ _ _ hl
        (by simp [erase_all_len, Inox.QEquiv.subst_types_length, Inox.QEquiv.param_types_length])
        (hC.mono fun _ hq => List.mem_append_right _ hq)) h
      refine ⟨gt', hg', hA, ?_⟩
      rw [hz, ← e]; exact t
    cases q <;> unfold pair_expr at hp <;> split at hp <;> (try (cases hp; done)) <;>
      (try exact absurd ⟨_, _, rfl⟩ hq)
    all_goals
      first
      | (simp only [operT, Bool.and_true] at h ⊢; exact hb h)
      | (simp only [operT] at h ⊢
         simp at hs
         first
          | exact ihL (by omega) hg hp hC h
          | exact ih (by omega) hg hp hC h)
      | (obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 hp
         simp only [operT, Bool.and_eq_true] at h ⊢
         simp at hs
         first
          | exact ih2 (by omega) (by omega) h1 h2 hC h.1 h.2
          | (obtain ⟨ys, zs, h4, h3, rfl⟩ := join_iff.1 h2
             obtain ⟨gt1, hg1, hA1, t1, t2⟩ := ih2 (by omega) (by omega) h1 h4
               (hC.mono fun _ hq => by simp only [List.mem_append] at hq ⊢; exact hq.elim .inl fun h => .inr (.inl h)) h.1.1 h.1.2
             obtain ⟨gt2, hg2, hA2, t3⟩ := ih (by omega) hg1 h3 (hC.mono fun _ hq => by simp [hq]) (opT_mono hA1 h.2)
             exact ⟨gt2, hg2, instAgree_trans hA1 hA2, ⟨opT_mono hA2 t1, opT_mono hA2 t2⟩, t3⟩))

/-- Propositions with the same assumption have operands that type check alike, with more instances. -/
theorem opT_same {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ σ' Γ' : List (Id × Ty)} {q p : Expr}
    (hs : SameAsm q σ' Γ' p σ Γ) (h : opT P GT σ' (eraseCtx Γ') q = true) :
    ∃ GT', GTOk P GT' ∧ InstAgree GT GT' ∧ opT P GT' σ (eraseCtx Γ) p = true := by
  obtain ⟨ta, tb, ps, hT, hp, hv⟩ := hs
  have hi := instL_surj hGT.shape
  have hg : GoodInsts P (GT.map tupInst) := instances_ok_of_gtOk (by rwa [hi])
  have HS : SubPair ta tb (pCtx σ') (pCtx σ) := fun rho t u qs h => by
    rw [subst_type_eq, subst_type_eq, ctxL_pCtx, ctxL_pCtx]; exact hT rho t u qs h
  have hC : CRel [] ps (eCtx Γ') (eCtx Γ) := fun x y qs hq hm => by
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    rw [ctx_type_eCtx, ctx_type_eCtx]; exact hv x y (hm _ List.mem_cons_self)
  have h1 : opT P (instL (GT.map tupInst)) (ctxL (pCtx σ')) (ctxL (eCtx Γ')) q = true := by
    rw [hi, ctxL_pCtx, eCtx_eq]; exact h
  obtain ⟨gt', hg', hA, h2⟩ := opT_pair HS _ q p (Nat.lt_succ_self _) hg hp hC h1
  rw [hi] at hA
  rw [ctxL_pCtx, eCtx_eq] at h2
  exact ⟨instL gt', gtOk_of_instances_ok hg', hA, h2⟩

theorem opT_eraseCtx {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr}
    (h : opT P GT σ Γ e = true) : opT P GT σ (eraseCtx Γ) e = true :=
  opT_mono_of (instAgree_refl _) (substAgree_refl _) _ e (Nat.lt_succ_self _) (ctxAgree_erase Γ) h

/-- The operands of a proposition that has the assumption of one of the program type check, with more instances. -/
theorem asmOk_opT {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {p : Expr}
    (h : AsmOk (progFuns P) (pCs P) (pSs P) GT p σ Γ) :
    ∃ GT', GTOk P GT' ∧ InstAgree GT GT' ∧ opT P GT' σ (eraseCtx Γ) p = true := by
  induction h with
  | base _ _ hp => exact ⟨GT, hGT, instAgree_refl _, opT_eraseCtx (opT_of_operTc _ _ (Nat.lt_succ_self _) _ (operTc_of_propTc hp))⟩
  | step _ hs ih =>
    obtain ⟨GT1, h1, hA1, t⟩ := ih
    obtain ⟨GT2, h2, hA2, t⟩ := opT_same h1 hs t
    exact ⟨GT2, h2, instAgree_trans hA1 hA2, t⟩

/-- **The assumptions of type-checked instances have operands that type check**, with more instances. -/
theorem assumed_opT {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {p : Expr}
    (h : assumedAt GT σ Γ p = true) : ∃ GT', GTOk P GT' ∧ opT P GT' σ (eraseCtx Γ) p = true := by
  obtain ⟨⟨k, tps, Ts, U⟩, hq, hk⟩ := List.any_eq_true.1 h
  dsimp only at hk
  split at hk
  swap
  · cases hk
  next p' σ0 Γ0 =>
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨hp, hs⟩, hc⟩ := hk
  obtain rfl := exprBeq_eq _ _ hp
  obtain ⟨-, ho⟩ := hGT _ hq
  have hsame : SameAsm p' σ0 Γ0 p' σ Γ := by
    obtain ⟨ps, hp0, hd⟩ := Inox.Equivalent.refl_expr (tys1 := []) (tys2 := []) (fun x => by
      simp [pair_type, bound, lookup_type, pair_shape]) Inox.Equivalent.Diag.nil p'
    refine ⟨[], [], ps, fun rho t u qs h => ?_, hp0, fun x y hxy => ?_⟩
    · have e := (Intended.pair_resolve_k _ [] [] (Nat.lt_succ_self _) _).1 t u rho qs (Nat.lt_succ_self _) h
      rw [Inox.QEquiv.resolveT_nil, Inox.QEquiv.resolveT_nil] at e
      rw [substSame_all hs t, ← ctxL_pCtx σ, ← subst_type_eq, ← subst_type_eq, ← Inox.QEquiv.subst_erase _ t,
        ← Inox.QEquiv.subst_erase _ u, e]
    · obtain rfl := hd x y hxy
      have := List.all_eq_true.1 hc x (fvE_sound p' (Inox.Equivalent.fr_expr hp0 hxy).1)
      revert this
      cases ibVarTy Γ0 x <;> cases ibVarTy Γ x <;> simp only [Option.map_none, Option.map_some, Bool.false_eq_true, false_implies]
      intro h; rw [ebeq_iff_l (erase_erase _)] at h; rw [h]
  obtain ⟨GT', h1, -, h2⟩ := asmOk_opT hGT (.step ho hsame)
  exact ⟨GT', h1, h2⟩

theorem tcE_lam_typed {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {T : Ty} (h : tcE cs ss GT σ Γ (.Lambda ps b) = some T) :
    ∃ U, tcE cs ss GT σ (paramCtx σ ps ++ Γ) b = some U := by
  simp only [tcE] at h
  split at h
  · obtain ⟨U, h, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨U, h⟩
  · cases h

theorem lamIn_size {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) : sizeOf b < sizeOf e := by
  induction h with
  | lam => simp
  | kid ha _ ih => exact Nat.lt_trans ih (sizeOf_valKid ha)
  | letV _ _ ih => simp; omega
  | letA _ ih => simp; omega

theorem lamIn_rank {quant arg : Ty → Bool} {silent : Id → Bool} {r : Id → Nat} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    ∀ {k : Nat} {Θ : List (Id × Ty)}, partsOk (rankParts quant arg silent r P k) (fun _ _ => some .UnitType) Θ e = true →
      SomeRank quant arg silent r P b := by
  induction h with
  | lam =>
    intro k _ h
    cases k with
    | zero => cases h
    | succ k => exact ⟨k, h⟩
  | kid ha _ ih => exact fun h => ih (partsOk_kid h ha)
  | letV _ _ ih => intro k _ h; simp only [partsOk, Bool.and_eq_true] at h; exact ih h.2
  | letA _ ih => intro k _ h; simp only [partsOk, Bool.and_eq_true] at h; exact ih h.1

/-- What a type-checked expression assumes is about values that evaluation tells apart, or an assumption of the instances. -/
theorem asmOf_typed {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {e p : Expr}
    (h : AsmOf P GT σ Γ e Δ p) : ∀ {T : Ty}, tcE (pCs P) (pSs P) GT σ Γ e = some T →
      eqVars (pCs P) (pSs P) Δ p = true ∨ assumedAt GT σ Δ p = true := by
  induction h with
  | here =>
    intro T hT
    simp only [tcE] at hT
    split at hT
    · next h => simpa only [Bool.or_eq_true] using h
    · cases hT
  | kid ha h ih => exact fun hT => ih (tcE_kid hT ha (asmOf_not_error h)).choose_spec
  | letV ha _ ih =>
    intro T hT
    simp only [tcE, ha] at hT
    exact ih hT
  | letA _ ih =>
    intro T hT
    simp only [tcE] at hT
    split at hT
    · next V hV => exact ih hV
    · cases hT
  | lam _ ih =>
    intro T hT
    obtain ⟨U, hU⟩ := tcE_lam_typed hT
    exact ih hU

theorem assumed_size {p e : Expr} (h : Assumed p e) : sizeOf p < sizeOf e := by
  induction h with
  | here => simp; omega
  | kid ha _ ih => exact Nat.lt_trans ih (sizeOf_valKid ha)
  | letA _ ih => simp; omega
  | letB _ ih => simp; omega
  | lam _ ih => simp; omega

/-- Pure expressions are of `typedParts` of their depth. -/
theorem pure_typed {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} : ∀ (m : Nat) {e : Expr} {Γ : List (Id × Ty)},
    sizeOf e ≤ m → pure_expr (pSs P) e = true → partsOk (typedParts P GT σ m) (tcE (pCs P) (pSs P) GT σ) Γ e = true
  | m, e, Γ, hs, hp => by
    refine partsOk_of_lams_asms (by cases m <;> exact fun _ => rfl) (by cases m <;> exact fun _ => rfl) (by cases m <;> rfl)
      (by cases m <;> rfl) _ e (Nat.lt_succ_self _) Γ (fun Δ ps b hm => ?_) fun Δ p hm => ?_
    · have := lamIn_size hm
      cases m with
      | zero => omega
      | succ m => exact pure_typed m (by omega) (pure_lamIn hm hp).1
    · exact absurd hp (by rw [not_assumed_of_pure hm.assumed]; simp)

/-- Propositions whose operands type check and are of some rank have operands of `typedParts`. -/
theorem operT_of_rank {quant arg : Ty → Bool} {silent : Id → Bool} {r : Id → Nat} {k m : Nat}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {p : Expr}
    (harg : ∀ T, arg T = true → declared_type (pSs P) T = true)
    (hr : (rankParts quant arg silent r P k).asm [] p = true) (hm : sizeOf p ≤ m) (h : opT P GT σ Γ p = true) :
    operT P GT σ (partsOk (typedParts P GT σ m) (tcE (pCs P) (pSs P) GT σ)) Γ p = true := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => cases hr
    | succ k => exact ⟨k, rfl⟩
  simp only [rankParts] at hr
  have hok : ∀ (e : Expr) Γ, sizeOf e ≤ m → partsOk (noNested arg (rankParts quant arg silent r P k)) (fun _ _ => some .UnitType) [] e = true →
      partsOk (typedParts P GT σ m) (tcE (pCs P) (pSs P) GT σ) Γ e = true := fun e Γ hs he => by
    have he : partsOk (plainParts arg) (tcE (pCs P) (pSs P) GT σ) Γ e = true := noNested_plain (by cases k <;> rfl) (fun _ h => h) he
    refine partsOk_of_lams_asms (by cases m <;> exact fun _ => rfl) (by cases m <;> exact fun _ => rfl) (by cases m <;> rfl)
      (by cases m <;> rfl) _ e (Nat.lt_succ_self _) Γ (fun Δ ps b hm => ?_) fun Δ p hm => absurd hm (plain_noAsm harg he)
    have h1 := lamIn_size hm
    have hb := typesE_pure harg _ (partsOk_lam hm he)
    simp only [pure_expr, Bool.and_eq_true] at hb
    cases m with
    | zero => omega
    | succ m => exact pure_typed m (by omega) hb.2
  have key : ∀ (s : Nat) (e : Expr), sizeOf e < s → s ≤ m + 1 → ∀ Γ,
      operB quant (partsOk (noNested arg (rankParts quant arg silent r P k)) (fun _ _ => some .UnitType) []) e = true →
        operT P GT σ (fun _ _ => true) Γ e = true →
          operT P GT σ (partsOk (typedParts P GT σ m) (tcE (pCs P) (pSs P) GT σ)) Γ e = true := by
    intro s
    induction s with
    | zero => exact fun _ h => by omega
    | succ s ih =>
      intro e hs hsm Γ hb h
      have ihL : ∀ es : List Expr, sizeOf es < s →
          opersB quant (partsOk (noNested arg (rankParts quant arg silent r P k)) (fun _ _ => some .UnitType) []) es = true →
            opersT P GT σ (fun _ _ => true) Γ es = true →
              opersT P GT σ (partsOk (typedParts P GT σ m) (tcE (pCs P) (pSs P) GT σ)) Γ es = true := by
        intro es
        induction es with
        | nil => exact fun _ _ _ => rfl
        | cons a es ihe =>
          intro hs hb h
          simp only [opersB, opersT, Bool.and_eq_true] at hb h ⊢
          simp only [List.cons.sizeOf_spec] at hs
          exact ⟨ih a (by omega) (by omega) Γ hb.1 h.1, ihe (by omega) hb.2 h.2⟩
      cases e <;> simp only [operB, operT, Bool.and_eq_true, and_true] at hb h ⊢ <;>
        first
          | exact ⟨h, hok _ _ (by omega) hb⟩
          | (simp at hs; exact ihL _ (by omega) hb h)
          | (simp at hs; exact ih _ (by omega) (by omega) _ hb h)
          | (simp at hs; exact ih _ (by omega) (by omega) _ hb.2 h)
          | (simp at hs; exact ⟨ih _ (by omega) (by omega) _ hb.1 h.1, ih _ (by omega) (by omega) _ hb.2 h.2⟩)
          | (simp at hs; exact ⟨⟨ih _ (by omega) (by omega) _ hb.1.1 h.1.1, ih _ (by omega) (by omega) _ hb.1.2 h.1.2⟩, ih _ (by omega) (by omega) _ hb.2 h.2⟩)
  exact key _ p (Nat.lt_succ_self _) (by omega) Γ hr h

/-- What `e` assumes of values that evaluation tells apart type checks with some instances. -/
def FoTyped (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ Δ p, AsmOf P GT σ Γ e Δ p → eqVars (pCs P) (pSs P) Δ p = true →
    ∃ GT', GTOk P GT' ∧ opT P GT' σ (eraseCtx Δ) p = true

/-- **What a type-checked expression of some rank assumes type checks**, if what it assumes of values that evaluation tells
apart does. -/
theorem typedParts_of {quant arg : Ty → Bool} (harg : ∀ T, arg T = true → declared_type (pSs P) T = true) {silent : Id → Bool} {r : Id → Nat} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ : List (Id × Ty)} : ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ {Γ : List (Id × Ty)} {T : Ty},
      tcE (pCs P) (pSs P) GT σ Γ e = some T → SomeRank quant arg silent r P e → FoTyped P GT σ Γ e →
        partsOk (typedParts P GT σ s) (tcE (pCs P) (pSs P) GT σ) Γ e = true
  | 0, _, h => by omega
  | s + 1, e, hs => by
    rename_i Γ T; intro hT hr hF
    refine partsOk_of_lams_asms (Q := typedParts P GT σ (s + 1)) (fun _ => rfl) (fun _ => rfl) rfl rfl _ e
      (Nat.lt_succ_self _) Γ (fun Δ ps b hm => ?_) fun Δ p hm => ?_
    · obtain ⟨_, hU⟩ := lamIn_tc hm hT
      obtain ⟨U, hU⟩ := tcE_lam_typed hU
      have hb : SomeRank quant arg silent r P b := hr.elim fun k hk => lamIn_rank hm hk
      exact typedParts_of harg hGT s b (by have := lamIn_size hm; omega) hU hb fun Θ p hp => hF Θ p (AsmOf.of_lam (.lam hp) hm)
    · obtain ⟨k, hk⟩ := hr.asm hm.assumed
      have ht : ∃ GT', GTOk P GT' ∧ opT P GT' σ (eraseCtx Δ) p = true :=
        (asmOf_typed hm hT).elim (hF Δ p hm) (assumed_opT hGT)
      obtain ⟨GT', hg, ht⟩ := ht
      simp only [typedParts, decide_eq_true_eq]
      exact ⟨GT', hg, operT_of_rank harg hk (by have := assumed_size hm.assumed; omega) ht⟩
end

/-! ## The premise about what the program assumes -/

section
variable {P : Program}

/-- What the code of the program assumes about values that evaluation tells apart type checks. -/
structure FoAsms (O : Oracle) (P : Program) : Prop where
  fn : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ q ∈ GT, ∀ g, q.1 = .DefinedFun g →
    ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr},
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
    FoTyped P GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body
  it : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ q ∈ GT, ∀ f, q.1 = .UninterpretedFun f →
    ∀ {f' : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty} {body : Expr},
    lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
    FoTyped P GT [] (ps.zip q.2.2.1) body
  clo : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {tys : List TypeBinding} {vs : List Binding}, GTOk P GT → tcE (pCs P) (pSs P) GT σ (paramCtx σ ps ++ Γ) b = some U →
    CtxBound Γ vs (.Lambda ps b) → CtxVA (.admitted O P) P Γ vs → TyAgree σ tys →
    admissible O P (O.lambdas P) (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true → FoTyped P GT σ (paramCtx σ ps ++ Γ) b

open Classical in
/-- **`AsmsTyped` of a program that passes the check**: of its assumptions, only those about values that evaluation tells
apart are left to type check. -/
theorem asmsTyped_of_ranked {O : Oracle} {T : USig} (hLL : LamsListed O P T) {S : Safe} {r sr : Id → Nat}
    {top B : Nat} (h : rankedBy S r sr top P = true) (hB : ∀ g, r g ≤ B) (hF : FoAsms O P) :
    AsmsTyped O P (silentName (pCs P) (pSs P) (progFuns P) S (pIs P)) r where
  fn {GT} hGT q hq g hg {nm tparams ids pts t body} hl := by
    obtain ⟨_, _, _, _, _, _, hl', -, -, ht⟩ := hGT.fn hq hg
    cases hl.symm.trans hl'
    obtain ⟨rfl, hmem⟩ := lookup_fun_mem_na hl
    exact ⟨_, typedParts_of nameTy_declared hGT _ body (Nat.lt_succ_self _) ht (fn_someRank h hmem) (hF.fn hGT q hq _ hg hl)⟩
  it {GT} hGT q hq f hf {f' us ps pts t body} hl := by
    obtain ⟨k, tps, Ts, U⟩ := q
    dsimp only at hf hl ⊢
    subst hf
    obtain ⟨-, _, _, _, _, _, _, hl', -, -, ht⟩ := hGT _ hq
    cases hl.symm.trans hl'
    obtain ⟨rfl, -, hmem⟩ := lookup_interpretation_spec hl
    exact ⟨_, typedParts_of nameTy_declared hGT _ body (Nat.lt_succ_self _) ht (it_someRank h hmem) (hF.it hGT _ hq _ rfl hl)⟩
  clo {GT σ Γ ps b U tys vs} hGT hU hb hv hag hA := by
    have hA := CloAsk.admissible (O := O) (P := P) hA
    obtain ⟨k, hk⟩ := admissible_rank h hLL hB hA
    exact ⟨k, _, hk, typedParts_of (argAt_declared tys) hGT _ b (Nat.lt_succ_self _) hU ⟨k, hk⟩ (hF.clo hGT hU hb hv hag hA)⟩
  asms {GT σ Γ tys vs p} hGT hag hp ha hv hb hx := by
    obtain ⟨k, hk⟩ := asmFrom_rank h ha
    obtain ⟨GT', hg, ht⟩ := assumed_opT hGT hp
    exact ⟨k, sizeOf p + 1, hk, decide_eq_true (p := ∃ GT', GTOk P GT' ∧ operT P GT' σ (partsOk (typedParts P GT' σ (sizeOf p))
      (tcE (pCs P) (pSs P) GT' σ)) (eraseCtx Γ) p = true) ⟨GT', hg, operT_of_rank (argAt_declared tys) hk (Nat.le_refl _) ht⟩⟩
end

end Inox.Joined
