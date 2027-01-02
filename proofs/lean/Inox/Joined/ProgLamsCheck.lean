/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GenericCheck
public import Inox.Joined.EvalAdmitsOf
public import Inox.ExprEq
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

/-!
# A check of the lambdas that a program lists

`listedLams P S` is not computable: it reads the types of the variables that lets bind with
`someTy`, a choice. Where the bodies type check generically under the instances that `genTable`
reads off the input (`genericAt`), `progLamsC` computes it (`progLamsC_eq`), and
`lamsListedB` checks that a list of entries is, as a membership test, that of its lambdas
(`lamsListed_of_check`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- `lamsOf`, with the types of the variables that lets bind read with the instances `GT`. -/
def lamsC (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → Expr → List (List (Id × Ty) × List Param × Expr)
  | 0, _, _ => []
  | n + 1, Γ, .Lambda ps b => (Γ, ps, b) :: lamsC cs ss GT n (lamCtx ps (ctxL (lamFrees Γ ps b))) b
  | n + 1, Γ, .Let y a c => lamsC cs ss GT n Γ a ++
      match tcE cs ss GT [] Γ a with
      | some U => lamsC cs ss GT n ((y, U) :: Γ) c
      | none => []
  | n + 1, Γ, e => (valKids e).flatMap (lamsC cs ss GT n Γ)

theorem lamsC_eq {R : InputRead} {S : USig} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTSig R.program S GT) : ∀ {n m : Nat} {Γ : List (Id × Ty)} {e : Expr},
    lamsDeclB R.ctors R.sorts GT n Γ e = true → sizeOf e < m →
      lamsC R.ctors R.sorts GT n Γ e = lamsOf R.program S m Γ e
  | 0, _, _, _, h, _ => by cases h
  | _ + 1, 0, _, _, _, hm => by omega
  | n + 1, m + 1, Γ, e, h, hm => by
    cases e
    case Lambda ps b =>
      simp only [lamsDeclB, Bool.and_eq_true] at h
      simp only [Expr.Lambda.sizeOf_spec] at hm
      simp only [lamsC, lamsOf, lamsC_eq hGT h.2 (m := m) (by omega)]
    case Let y a c =>
      simp only [lamsDeclB, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      simp only [Expr.Let.sizeOf_spec] at hm
      split at h2
      · next U hU =>
        simp only [lamsC, lamsOf, hU, someTy_eq hGT hU, lamsC_eq hGT h1 (m := m) (by omega),
          lamsC_eq hGT h2 (m := m) (by omega)]
      · cases h2
    all_goals
      refine List.flatMap_congr fun a ha => ?_
      exact lamsC_eq hGT (List.all_eq_true.1 h a ha) (by have := sizeOf_valKid ha; omega)

/-- `genLams`, where the expression has no lambdas or type checks generically as `genericAt`
says. -/
def genLamsC (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) :
    List (List (Id × Ty) × List Param × Expr) :=
  if hasLam (lamFuel e) e && genericAt R Γ e then lamsC R.ctors R.sorts (genTable R Γ e) (lamFuel e) Γ e else []

theorem genLamsC_eq {R : InputRead} {S : USig}
    (hS : R.SigAgree S) {Γ : List (Id × Ty)}
    {e : Expr} (h : (!hasLam (lamFuel e) e || genericAt R Γ e) = true) :
    genLamsC R Γ e = genLams R.program S Γ e := by
  unfold genLamsC
  cases hl : hasLam (lamFuel e) e
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold genLams
    split
    · rw [lamsAll, lamsOf_nil _ hl]
    · rfl
  · rw [hl, Bool.not_true, Bool.false_or] at h
    simp only [h, Bool.true_and, ↓reduceIte]
    obtain ⟨hg, -⟩ := genericAt_ok hS h
    unfold genLams
    simp only [hg, ↓reduceIte, lamsAll]
    simp only [genericAt, Bool.and_eq_true] at h
    exact lamsC_eq (genTable_ok hS Γ e) h.2 (Nat.lt_succ_self _)

/-- The generic bodies of the functions of the input. -/
def bodiesGeneric (R : InputRead) : Bool :=
  R.funs.all fun
    | .FunDef _ _ ids pts _ body => !hasLam (lamFuel body) body || genericAt R (ids.zip (erase_all pts)) body

/-- `funLamsWith`, computed: the listed lambdas, where the bodies of the interpretations are pure. -/
def progLamsC (R : InputRead) : List (List (Id × Ty) × List Param × Expr) :=
  R.funs.flatMap fun | .FunDef _ _ ids pts _ body => genLamsC R (ids.zip (erase_all pts)) body

theorem progLamsC_eq {R : InputRead} {S : USig}
    (hS : R.SigAgree S) (h : bodiesGeneric R = true) :
    progLamsC R = funLamsWith R.program S := by
  simp only [bodiesGeneric, List.all_eq_true] at h
  unfold progLamsC funLamsWith
  refine List.flatMap_congr fun d hd => ?_
  obtain ⟨nm, tparams, ids, pts, r, body⟩ := d
  exact genLamsC_eq hS (h _ hd)

/-- Computable equality of lists of parameters, sound. -/
def paramsBeq : List Param → List Param → Bool
  | [], [] => true
  | .Param x T :: ps, .Param y U :: qs => x == y && tyBeq T U && paramsBeq ps qs
  | _, _ => false

theorem paramsBeq_eq : ∀ {ps qs : List Param}, paramsBeq ps qs = true → ps = qs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [paramsBeq] at h
  | _ :: _, [], h => by cases ‹Param›; simp [paramsBeq] at h
  | .Param x T :: ps, .Param y U :: qs, h => by
    simp only [paramsBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyBeq_eq _ _ h.1.2, paramsBeq_eq h.2]

/-- Whether the entry is in the list, computably. -/
def entryIn (ps : List Param) (b : Expr) (ctx : List Param) (L : List LambdaEntry) : Bool :=
  L.any fun | .LambdaEntry qs c d => paramsBeq ps qs && exprBeq b c && paramsBeq ctx d

theorem entryIn_mem {ps : List Param} {b : Expr} {ctx : List Param} {L : List LambdaEntry}
    (h : entryIn ps b ctx L = true) : LambdaEntry.LambdaEntry ps b ctx ∈ L := by
  obtain ⟨⟨qs, c, d⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  rw [paramsBeq_eq h.1.1, exprBeq_eq _ _ h.1.2, paramsBeq_eq h.2]
  exact hm

/-- Whether the entries `Ls` are, as a membership test, those of the lambdas of the input. -/
def lamsListedB (R : InputRead) (Ls : List LambdaEntry) : Bool :=
  bodiesGeneric R &&
    (Ls.all fun | .LambdaEntry ps b ctx => entryIn ps b ctx ((progLamsC R).map lamEntry)) &&
    ((progLamsC R).map lamEntry).all fun | .LambdaEntry ps b ctx => entryIn ps b ctx Ls

/-- **The entries that `lamsListedB` accepts are, as a membership test, those of the lambdas of the
input**, with the types of uninterpreted functions that it declares, where the bodies of its interpretations are
pure. -/
theorem lamsListed_of_check {R : InputRead} {S : USig}
    (hS : R.SigAgree S) (hIP : InterpsPure R.program) {Ls : List LambdaEntry}
    (h : lamsListedB R Ls = true) :
    ∀ ps b ctx, mem_lambda ps b ctx Ls = true ↔
      ∃ Δ, ctx = lamFrees Δ ps b ∧ (Δ, ps, b) ∈ listedLams R.program S := by
  simp only [lamsListedB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hg, h1⟩, h2⟩ := h
  rw [listedLams_pure hIP, ← progLamsC_eq hS hg]
  have hE : ∀ ps b ctx, mem_lambda ps b ctx ((progLamsC R).map lamEntry) = true ↔
      ∃ Δ, ctx = lamFrees Δ ps b ∧ (Δ, ps, b) ∈ progLamsC R := fun ps b ctx => by
    rw [mem_lambda_iff]
    constructor
    · intro h
      obtain ⟨⟨Δ, qs, c⟩, hm, he⟩ := List.mem_map.1 h
      cases he
      exact ⟨Δ, rfl, hm⟩
    · rintro ⟨Δ, rfl, h⟩
      exact List.mem_map.2 ⟨_, h, rfl⟩
  intro ps b ctx
  rw [← hE]
  constructor
  · intro h
    have := h1 _ (mem_lambda_iff.1 h)
    exact mem_lambda_iff.2 (entryIn_mem this)
  · intro h
    have := h2 _ (mem_lambda_iff.1 h)
    exact mem_lambda_iff.2 (entryIn_mem this)

/-- `lamsListed_of_check`, for an oracle that lists the entries. -/
theorem lamsListed_of_lists {O : Oracle} {R : InputRead} {S : USig}
    (hS : R.SigAgree S) (hIP : InterpsPure R.program)
    (h : lamsListedB R (O.lambdas R.program) = true) : LamsListed O R.program S :=
  lamsListed_of_check hS hIP h

end Inox.Joined
