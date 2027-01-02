/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GTMono
public import Inox.Joined.EvalAdmitted
public import Inox.Joined.LamsGeneric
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
# The lambdas of an expression, with more instances

A check reads the types of the functions that an expression calls in a list of instances. Evaluation keeps
the types that a list gives where each instance is one of a function whose body type checks with the list
(`GTOk`). Where the instances of a check are only among those of such a list (`GTSub`), the lambdas that the
evaluation of an expression comes to are the same with both lists: at the same contexts, for expressions that type
check (`LamIn.back`), and at contexts without refinements (`LamIn.erased`). So what the semantics asks of
the closures that evaluation makes holds with either list (`LamsAt.up`, `LamsAt.down`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {A : Ask} {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)}

/-- The instances of `GT` are among some that Inox accepts, with the same types. A check that reads the
types of calls in `GT` finds types that evaluation keeps. -/
def GTSub (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∃ GT', GTOk P GT' ∧ InstAgree GT GT'

theorem GTOk.sub (h : GTOk P GT) : GTSub P GT := ⟨GT, h, instAgree_refl GT⟩

/-- The lambdas that the evaluation of an expression comes to, with instances that extend others with
which it type checks, are those with the others, and type check with them. -/
theorem LamIn.back (hA : InstAgree GT GT') {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr} (h : LamIn P GT' σ Γ e Δ ps b) :
    ∀ {T : Ty}, tcE (pCs P) (pSs P) GT σ Γ e = some T →
      LamIn P GT σ Γ e Δ ps b ∧ ∃ V, tcE (pCs P) (pSs P) GT σ Δ (.Lambda ps b) = some V := by
  induction h with
  | lam => exact fun h => ⟨.lam, _, h⟩
  | kid ha h ih =>
    intro T hT
    have := ih (tcE_kid hT ha (lamIn_not_error h)).choose_spec
    exact ⟨.kid ha this.1, this.2⟩
  | @letV Γ Δ y a c U ps b ha h ih =>
    intro T hT
    simp only [tcE] at hT
    split at hT
    · next V hV =>
      cases (tcE_mono hA _ _ _ hV).symm.trans ha
      exact ⟨.letV hV (ih hT).1, (ih hT).2⟩
    · cases hT
  | letA h ih =>
    intro T hT
    simp only [tcE] at hT
    split at hT
    · next V hV => exact ⟨.letA (ih hV).1, (ih hV).2⟩
    · cases hT

/-- The lambdas that the evaluation of an expression comes to, with instances that extend the others, in
the contexts without refinements. -/
theorem LamIn.erased (hA : InstAgree GT GT') {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    LamIn P GT' σ (Γ.map fun p => (p.1, erase p.2)) e (Δ.map fun p => (p.1, erase p.2)) ps b := by
  induction h with
  | lam => exact .lam
  | kid ha _ ih => exact .kid ha ih
  | letA _ ih => exact .letA ih
  | letV ha _ ih =>
    refine .letV (tcE_mono_of hA (substAgree_refl _) _ (ctxAgree_erase _) _ ha) ?_
    simpa only [List.map_cons, tcE_erased' ha] using ih

/-- The lambdas that the evaluation of an expression comes to, with instances that extend the others. -/
theorem LamIn.mono (hA : InstAgree GT GT') {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) : LamIn P GT' σ Γ e Δ ps b := by
  induction h with
  | lam => exact .lam
  | kid ha _ ih => exact .kid ha ih
  | letA _ ih => exact .letA ih
  | letV ha _ ih => exact .letV (tcE_mono hA _ _ _ ha) ih

theorem pure_exprs_iff {ss : List ADTSort} : ∀ {es : List Expr}, pure_exprs ss es = true ↔ ∀ a ∈ es, pure_expr ss a = true
  | [] => by simp [pure_exprs]
  | e :: es => by simp [pure_exprs, pure_exprs_iff (es := es)]

theorem pure_entries_iff {ss : List ADTSort} : ∀ {es : List ExprPair}, pure_entries ss es = true ↔
    ∀ a ∈ es.flatMap (fun | .ExprPair a b => [a, b]), pure_expr ss a = true
  | [] => by simp [pure_entries]
  | .ExprPair a b :: es => by
    simp [pure_entries, pure_entries_iff (es := es), or_imp, forall_and, and_assoc]

set_option linter.unusedTactic false in
/-- The expressions that the evaluation of a pure expression comes to are pure. -/
theorem pure_kid {ss : List ADTSort} {e a : Expr} (h : pure_expr ss e = true) (ha : a ∈ valKids e) :
    pure_expr ss a = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [pure_expr, Bool.and_eq_true, pure_exprs_iff, pure_entries_iff] at h <;>
    first
    | exact h _ ha
    | exact h.2 _ ha
    | exact h.1 _ ha
    | exact h.1.1 _ ha
    | (rcases ha with rfl | ha
       · first | exact h.1 | exact h.1.2 | exact h.2
       · first | exact h.2 _ ha | exact h.1.1 _ ha)
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp_all)

/-- A pure expression assumes no proposition. -/
theorem not_assumed_of_pure {ss : List ADTSort} {p e : Expr} (h : Assumed p e) : pure_expr ss e = false := by
  refine Bool.eq_false_iff.2 ?_
  induction h with
  | here => simp [pure_expr]
  | kid ha _ ih => exact fun h => ih (pure_kid h ha)
  | letA _ ih => intro h; simp only [pure_expr, Bool.and_eq_true] at h; exact ih h.1
  | letB _ ih => intro h; simp only [pure_expr, Bool.and_eq_true] at h; exact ih h.2
  | lam _ ih => intro h; simp only [pure_expr, Bool.and_eq_true] at h; exact ih h.2

theorem asmOf_not_error {σ Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) : isError e = false := by
  cases h with
  | kid ha => cases e <;> first | rfl | simp [valKids] at ha
  | _ => rfl

/-- The assumptions that the evaluation of an expression that type checks comes to, with instances that extend the
others, are those with the others. -/
theorem AsmOf.back (hA : InstAgree GT GT') {σ Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT' σ Γ e Δ p) :
    ∀ {T : Ty}, tcE (pCs P) (pSs P) GT σ Γ e = some T → AsmOf P GT σ Γ e Δ p := by
  induction h with
  | here => exact fun _ => .here
  | kid ha h ih => exact fun hT => .kid ha (ih (tcE_kid hT ha (asmOf_not_error h)).choose_spec)
  | letV ha h ih =>
    intro T hT
    simp only [tcE] at hT
    split at hT
    · next V hV =>
      cases (tcE_mono hA _ _ _ hV).symm.trans ha
      exact .letV hV (ih hT)
    · cases hT
  | letA h ih =>
    intro T hT
    simp only [tcE] at hT
    split at hT
    · next V hV => exact .letA (ih hV)
    · cases hT
  | lam h ih =>
    intro T hT
    simp only [tcE] at hT
    obtain ⟨U, hU, -⟩ := Option.map_eq_some_iff.mp (ite_none_some hT)
    exact .lam (ih hU)

theorem AsmOf.erased (hA : InstAgree GT GT') {σ Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) :
    AsmOf P GT' σ (Γ.map fun p => (p.1, erase p.2)) e (Δ.map fun p => (p.1, erase p.2)) p := by
  induction h with
  | here => exact .here
  | kid ha _ ih => exact .kid ha ih
  | letA _ ih => exact .letA ih
  | letV ha _ ih =>
    refine .letV (tcE_mono_of hA (substAgree_refl _) _ (ctxAgree_erase _) _ ha) ?_
    simpa only [List.map_cons, tcE_erased' ha] using ih
  | lam _ ih =>
    refine .lam ?_
    rwa [List.map_append, zip_map_erase, erase_all_erase_all] at ih

theorem AsmOf.mono (hA : InstAgree GT GT') {σ Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) :
    AsmOf P GT' σ Γ e Δ p := by
  induction h with
  | here => exact .here
  | kid ha _ ih => exact .kid ha ih
  | letA _ ih => exact .letA ih
  | letV ha _ ih => exact .letV (tcE_mono hA _ _ _ ha) ih
  | lam _ ih => exact .lam ih

/-- What `LamsAt` says of an expression that type checks holds with instances that extend the others. -/
theorem LamsAt.up (hA : InstAgree GT GT') {σ Γ0 Γ : List (Id × Ty)} {tys : List TypeBinding}
    {vs0 : List Binding} {e : Expr} {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T)
    (h : LamsAt A P GT σ Γ0 tys vs0 Γ e) : LamsAt A P GT' σ Γ0 tys vs0 Γ e := by
  refine ⟨?_, fun Δ p hp => h.asms Δ p (hp.back hA hT)⟩
  intro Δ ps b hm U hU
  obtain ⟨hm, V, hV⟩ := hm.back hA hT
  simp only [tcE] at hV
  obtain ⟨U', hU', -⟩ := Option.map_eq_some_iff.mp (ite_none_some hV)
  cases (tcE_mono hA _ _ _ hU').symm.trans hU
  exact h.lams Δ ps b hm _ hU'

theorem LamsAt.down (hA : InstAgree GT GT') {σ Γ0 Γ : List (Id × Ty)} {tys : List TypeBinding}
    {vs0 : List Binding} {e : Expr} (h : LamsAt A P GT' σ Γ0 tys vs0 Γ e) :
    LamsAt A P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun Δ ps b hm U hU => h.lams Δ ps b (hm.mono hA) U (tcE_mono hA _ _ _ hU), fun Δ p hp => h.asms Δ p (hp.mono hA)⟩

/-- What `LamsOk` says of an expression that type checks holds with instances that extend the others. -/
theorem LamsOk.up (hA : InstAgree GT GT') {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (h : LamsOk A P GT σ Γ e) : LamsOk A P GT' σ Γ e := by
  refine ⟨?_, fun Δ p hp => h.asms Δ p (hp.back hA hT)⟩
  intro Δ ps b hm U hU
  obtain ⟨hm, V, hV⟩ := hm.back hA hT
  simp only [tcE] at hV
  obtain ⟨U', hU', -⟩ := Option.map_eq_some_iff.mp (ite_none_some hV)
  cases (tcE_mono hA _ _ _ hU').symm.trans hU
  exact h.lams Δ ps b hm _ hU'

/-- What `LamsOk` says in a context without refinements holds in the context, with fewer instances. -/
theorem LamsOk.of_erased (hA : InstAgree GT GT') {σ Γ : List (Id × Ty)} {e : Expr}
    (h : LamsOk A P GT' σ (Γ.map fun p => (p.1, erase p.2)) e) : LamsOk A P GT σ Γ e := by
  refine ⟨?_, fun Δ p hp tys => AsmAsk.erased.1 (h.asms _ p (hp.erased hA) tys)⟩
  intro Δ ps b hm U hU tys vs hag hty hB hV
  have hc := tcE_mono_of hA (substAgree_refl _) _ (ctxAgree_erase _) _ hU
  rw [List.map_append, zip_map_erase, erase_all_erase_all] at hc
  exact h.lams _ ps b (hm.erased hA) U hc tys vs hag hty
    (fun x hx => by rw [ibVarTy_map_erase, Option.isSome_map]; exact hB x hx)
    (fun x T a hT ha => by
      rw [ibVarTy_map_erase] at hT
      obtain ⟨T', hT', rfl⟩ := Option.map_eq_some_iff.mp hT
      rw [erase_erase]; exact hV x T' a hT' ha)

/-- The instance without the refinements of the types of its parameters and result. -/
def eraseInst (q : Callee × List Ty × List Ty × Ty) : Callee × List Ty × List Ty × Ty :=
  (q.1, q.2.1, erase_all q.2.2.1, erase q.2.2.2)

theorem findK_erased (GT : List (Callee × List Ty × List Ty × Ty)) (k : Callee) (tps : List Ty) :
    findK (GT.map eraseInst) k tps = (findK GT k tps).map fun q => (erase_all q.1, erase q.2) := by
  unfold findK
  rw [List.find?_map]
  simp only [Function.comp_def, eraseInst, Option.map_map]

theorem instAgree_erased (GT : List (Callee × List Ty × List Ty × Ty)) :
    InstAgree GT (GT.map eraseInst) := fun k tps Ts U h =>
  ⟨_, _, by rw [findK_erased, h]; rfl, erase_all_erase_all _, erase_erase _⟩

/-- Instances whose bodies type check do so without refinements. -/
theorem GTOk.erased (h : GTOk P GT) : GTOk P (GT.map eraseInst) := by
  intro q hq
  obtain ⟨⟨k, tps, Ts, U⟩, hm, rfl⟩ := List.mem_map.mp hq
  have hA := instAgree_erased GT
  cases k with
  | DefinedFun g =>
    obtain ⟨nm, tparams, ids, pts, r, body, hl, h1, ⟨h2, h3, h4⟩, h5⟩ := h.fn (q := (.DefinedFun g, tps, Ts, U)) hm rfl
    refine ⟨nm, tparams, ids, pts, r, body, hl, by simpa only [eraseInst, erase_all_len] using h1,
      ⟨by simpa only [eraseInst, erase_all_erase_all] using h2,
        by simpa only [eraseInst, erase_erase] using h3, h4⟩, ?_⟩
    have := tcE_mono_of hA (substAgree_refl _) _ (ctxAgree_erase _) _ h5
    rw [zip_map_erase] at this
    simpa only [eraseInst, erase_erase] using this
  | UninterpretedFun f =>
    obtain ⟨h0, nm, us, ps, pts, r, body, hl, h1, ⟨h2, h3⟩, h5⟩ := h.unint (q := (.UninterpretedFun f, tps, Ts, U)) hm rfl
    refine ⟨h0, nm, us, ps, pts, r, body, hl, by simpa only [eraseInst, erase_all_len] using h1,
      ⟨by simpa only [eraseInst, erase_all_erase_all] using h2,
        by simpa only [eraseInst, erase_erase] using h3⟩, ?_⟩
    have := tcE_mono_of hA (substAgree_refl _) _ (ctxAgree_erase _) _ h5
    rw [zip_map_erase] at this
    simpa only [eraseInst, erase_erase] using this
  | Assumption p σ Γ =>
    obtain ⟨⟨rfl, rfl, rfl⟩, h1⟩ := h _ hm
    exact ⟨⟨rfl, rfl, rfl⟩, h1.imp fun _ _ _ => propTc_mono hA⟩

/-- The list of `GTSub` may have no refinements. -/
theorem GTSub.erased (h : GTSub P GT) : ∃ GT', GTOk P GT' ∧ InstAgree GT GT' ∧
    ∀ q ∈ GT', erase_all q.2.2.1 = q.2.2.1 := by
  obtain ⟨GT', h1, h2⟩ := h
  refine ⟨_, h1.erased, instAgree_trans h2 (instAgree_erased GT'), fun q hq => ?_⟩
  obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
  exact erase_all_erase_all _

end Inox.Joined
