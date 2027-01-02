/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ProgLamsCheck
public import Inox.EncodesSubst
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
# The lambdas of interpretations without lambdas in their bodies

Where the bodies of the interpretations of a program that aren't pure have no lambdas, such as the encodings of
quantified bodies, the lambdas of its interpretations that `listedLams` lists are the interpretations themselves
(`interpLamsWith_noLam`), whatever types of the uninterpreted functions, where these type check: `nonPureEntries`
lists them without types. With entries that `lamsListedB` accepts for the functions, the oracle that lists both
lists the lambdas of the program (`lamsListed_of_check_noLam`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Encoded

theorem anyL_of_mem' {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List Expr} {a : Expr}, a ∈ es →
    anyE p q a = true → anyL p q es = true
  | e :: es, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [anyL, h]
    · simp [anyL, anyL_of_mem' ha h]

theorem anyPairs_of_mem' {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List ExprPair} {a : Expr},
    a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) → anyE p q a = true → anyPairs p q es = true
  | .ExprPair c d :: es, a, ha, h => by
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · simp [anyPairs, h]
    · simp [anyPairs, h]
    · simp [anyPairs, anyPairs_of_mem' ha h]

set_option linter.unusedTactic false in
/-- What `anyE` finds in an expression that evaluation comes to, it finds in the expression. -/
theorem anyE_of_valKid {p : Expr → Bool} {q : Ty → Bool} {e a : Expr} (ha : a ∈ valKids e)
    (h : anyE p q a = true) : anyE p q e = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [anyE, Bool.or_eq_true] <;>
    first
    | exact .inr (anyL_of_mem' ha h)
    | exact .inr (.inl (anyL_of_mem' ha h))
    | simp [anyL_of_mem' ha h]
    | simp [anyPairs_of_mem' ha h]
    | exact .inr (.inr (anyL_of_mem' ha h))
    | exact .inr (.inl (anyPairs_of_mem' ha h))
    | exact .inr (.inl (.inl (anyPairs_of_mem' ha h)))
    | exact .inr (anyPairs_of_mem' ha h)
    | (rcases ha with rfl | ha
       · simp [h]
       · first
         | simp [anyL_of_mem' ha h]
         | simp [anyPairs_of_mem' ha h])
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp [h])

/-- The evaluation of an expression without lambdas comes to none. -/
theorem anyE_isLam_of_lamIn' {q : Ty → Bool} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    anyE isLam q e = true := by
  induction h with
  | lam => simp [anyE, isLam]
  | kid ha _ ih => exact anyE_of_valKid ha ih
  | letV _ _ ih => simp [anyE, ih]
  | letA _ ih => simp [anyE, ih]

/-- An expression without lambdas comes to none (`lamsOf`). -/
theorem lamsOf_noLam {P : Program} {S : USig} {q : Ty → Bool} : ∀ (n : Nat) {Γ : List (Id × Ty)} {e : Expr},
    anyE isLam q e = false → lamsOf P S n Γ e = []
  | 0, _, _, _ => by simp [lamsOf]
  | n + 1, Γ, e, h => by
    cases e
    case Lambda => simp [anyE, isLam] at h
    case Let y a c =>
      simp only [anyE, isLam, Bool.false_or, Bool.or_eq_false_iff] at h
      simp only [lamsOf, lamsOf_noLam n h.1, lamsOf_noLam n h.2, List.append_nil]
    all_goals
      simp only [lamsOf]
      refine List.flatMap_eq_nil_iff.2 fun a ha => lamsOf_noLam (q := q) n ?_
      cases hq : anyE isLam q a
      · rfl
      · rw [anyE_of_valKid ha hq] at h; cases h

/-- An expression is closed (`ctxVars []`) where no variable occurs free in it. -/
theorem ctxVars_nil_iff {e : Expr} : ctxVars [] e = true ↔ ∀ z, occurs_free z e = false := by
  constructor
  · intro h z
    cases hz : occurs_free z e
    · rfl
    · have := List.all_eq_true.1 h z (fvE_sound e hz)
      simp [ibVarTy] at this
  · intro h
    refine List.all_eq_true.2 fun z hz => ?_
    have := fvE_complete e hz
    rw [h z] at this
    cases this

/-- The interpretations of `P` whose bodies aren't pure, as lambdas, with the empty context. -/
def nonPureLams (P : Program) : List (List (Id × Ty) × List Param × Expr) :=
  (pIs P).flatMap fun
    | .Interpretation _ _ ps pts _ body =>
      if pure_expr (pSs P) body then [] else [([], zip_params ps (erase_all pts), body)]

/-- The entries of the interpretations of `P` whose bodies aren't pure, as lambdas. -/
def nonPureEntries (P : Program) : List LambdaEntry := (nonPureLams P).map lamEntry

/-- The bodies of the interpretations of `P` that aren't pure have no lambdas. -/
def NonPureNoLam (P : Program) : Prop :=
  ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P →
    pure_expr (pSs P) body = false → anyE isLam (fun _ => false) body = false

/-- The interpretations of `P` whose bodies aren't pure type check as lambdas, with the types `S` of the
uninterpreted functions. -/
def NonPureGeneric (P : Program) (S : USig) : Prop :=
  ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P →
    pure_expr (pSs P) body = false → Generic P S [] (.Lambda (zip_params qs (erase_all pts)) body)

theorem genLams_noLam {P : Program} {S : USig} {ps : List Param} {b : Expr}
    (hg : Generic P S [] (.Lambda ps b)) (h : anyE isLam (fun _ => false) b = false) :
    genLams P S [] (.Lambda ps b) = [([], ps, b)] := by
  rw [genLams, ite_eq_left hg, lamsAll]
  simp only [lamsOf, lamsOf_noLam _ h]

/-- **The lambdas of the interpretations of `P` are the interpretations themselves**, where the bodies that
aren't pure have no lambdas and type check. -/
theorem interpLamsWith_noLam {P : Program} {S : USig} (hN : NonPureNoLam P) (hG : NonPureGeneric P S) :
    interpLamsWith P S = nonPureLams P := by
  unfold interpLamsWith nonPureLams
  refine List.flatMap_congr fun i hi => ?_
  obtain ⟨f, us, qs, pts, r, body⟩ := i
  dsimp only
  cases hp : pure_expr (pSs P) body
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact genLams_noLam (hG _ _ _ _ _ _ hi hp) (hN _ _ _ _ _ _ hi hp)
  · rfl

theorem mem_lamEntry_map {L : List (List (Id × Ty) × List Param × Expr)} {ps : List Param} {b : Expr}
    {ctx : List Param} :
    LambdaEntry.LambdaEntry ps b ctx ∈ L.map lamEntry ↔ ∃ Δ, ctx = lamFrees Δ ps b ∧ (Δ, ps, b) ∈ L := by
  constructor
  · intro h
    obtain ⟨⟨Δ, qs, c⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    exact ⟨Δ, rfl, hm⟩
  · rintro ⟨Δ, rfl, h⟩
    exact List.mem_map.2 ⟨_, h, rfl⟩

/-- **The entries that `lamsListedB` accepts for the functions, with those of the interpretations that aren't
pure, are, as a membership test, those of the lambdas of the input**, where the bodies of these interpretations
have no lambdas and type check. -/
theorem lamsListed_of_check_noLam {R : InputRead} {S : USig}
    (hS : R.SigAgree S) (hN : NonPureNoLam R.program) (hG : NonPureGeneric R.program S) {Ls : List LambdaEntry}
    (h : lamsListedB R Ls = true) :
    ∀ ps b ctx, mem_lambda ps b ctx (Ls ++ nonPureEntries R.program) = true ↔
      ∃ Δ, ctx = lamFrees Δ ps b ∧ (Δ, ps, b) ∈ listedLams R.program S := by
  simp only [lamsListedB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hg, h1⟩, h2⟩ := h
  rw [listedLams, ← progLamsC_eq hS hg, interpLamsWith_noLam hN hG]
  intro ps b ctx
  rw [mem_lambda_iff, List.mem_append, nonPureEntries, mem_lamEntry_map]
  have hL : LambdaEntry.LambdaEntry ps b ctx ∈ Ls ↔ LambdaEntry.LambdaEntry ps b ctx ∈ (progLamsC R).map lamEntry :=
    ⟨fun h => entryIn_mem (h1 _ h), fun h => entryIn_mem (h2 _ h)⟩
  rw [hL, mem_lamEntry_map]
  constructor
  · rintro (⟨Δ, e, h⟩ | ⟨Δ, e, h⟩)
    · exact ⟨Δ, e, List.mem_append.2 (.inl h)⟩
    · exact ⟨Δ, e, List.mem_append.2 (.inr h)⟩
  · rintro ⟨Δ, e, h⟩
    rcases List.mem_append.1 h with h | h
    · exact .inl ⟨Δ, e, h⟩
    · exact .inr ⟨Δ, e, h⟩

end Inox.Joined
