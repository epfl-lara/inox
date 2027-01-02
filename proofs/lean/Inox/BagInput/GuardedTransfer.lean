/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardedLinked
public import Inox.Joined.InterpApply
public import Inox.Joined.ClosureSwap
public import Inox.Joined.GuardedApps
public import Inox.Joined.TypedEvalIn
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.TcvEquiv
public import Inox.Joined.InterpHypsOf
public import Inox.Joined.CollsAsk
import all Inox.Semantics

@[expose] public section

/-!
# The guarded interpretations keep the properties of the interpretations

`guardInterps C R0 Re is` replaces the bodies of the interpretations that `guardCheck` accepts by bodies that check
the refinements of their results (`guardWrap`). The functions, type arguments, types of the parameters and results
of the interpretations are kept, and the new bodies are pure where the old ones are, with the lambdas of the old
ones. So the guarded interpretations are of the declared types (`interpsDeclared_guardInterps`), fit the same
signatures (`sigsFit_guardInterps`), and are pure where the interpretations are (`interpsPure_guardInterps`).
Only the interpretations that `guardCheck` accepts need be pure (`GuardedInterpsOk`): the others, which may have
quantifiers, are kept as they are, and their bodies come to no assumption (`guardedOk_guardInterps`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ### The expressions that evaluation comes to are among the subexpressions -/

theorem anyL_of_mem {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List Expr} {a : Expr}, a ∈ es →
    anyE p q a = true → anyL p q es = true
  | e :: es, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [anyL, h]
    · simp [anyL, anyL_of_mem ha h]

theorem anyPairs_of_mem {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List ExprPair} {a : Expr},
    a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) → anyE p q a = true → anyPairs p q es = true
  | .ExprPair c d :: es, a, ha, h => by
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · simp [anyPairs, h]
    · simp [anyPairs, h]
    · simp [anyPairs, anyPairs_of_mem ha h]

set_option linter.unusedTactic false in
/-- What `anyE` finds in an expression that evaluation comes to, it finds in the expression. -/
theorem anyE_kid {p : Expr → Bool} {q : Ty → Bool} {e a : Expr} (ha : a ∈ valKids e)
    (h : anyE p q a = true) : anyE p q e = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [anyE, Bool.or_eq_true] <;>
    first
    | exact .inr (anyL_of_mem ha h)
    | exact .inr (.inl (anyL_of_mem ha h))
    | simp [anyL_of_mem ha h]
    | simp [anyPairs_of_mem ha h]
    | exact .inr (.inr (anyL_of_mem ha h))
    | exact .inr (.inl (anyPairs_of_mem ha h))
    | exact .inr (.inl (.inl (anyPairs_of_mem ha h)))
    | exact .inr (anyPairs_of_mem ha h)
    | (rcases ha with rfl | ha
       · simp [h]
       · first
         | simp [anyL_of_mem ha h]
         | simp [anyPairs_of_mem ha h])
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp [h])

/-- The evaluation of an expression of no lambdas comes to none. -/
theorem anyE_isLam_of_lamIn {q : Ty → Bool} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    anyE Encoded.isLam q e = true := by
  induction h with
  | lam => simp [anyE, Encoded.isLam]
  | kid ha _ ih => exact anyE_kid ha ih
  | letV _ _ ih => simp [anyE, ih]
  | letA _ ih => simp [anyE, ih]

/-- The lambdas that evaluation comes to read the program only through its constructors and sorts. -/
theorem lamIn_congr {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P')
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) : LamIn P' GT σ Γ e Δ ps b := by
  induction h with
  | lam => exact .lam
  | kid ha _ ih => exact .kid ha ih
  | letV ha _ ih => exact .letV (by rw [← hc, ← hs]; exact ha) ih
  | letA _ ih => exact .letA ih

theorem not_lamIn_variable {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {z : Id} {ps : List Param} {b : Expr} :
    ¬ LamIn P GT σ Γ (.Variable z) Δ ps b := fun h => by
  have := anyE_isLam_of_lamIn (q := fun _ => false) h
  simp [anyE, Encoded.isLam] at this

/-- The lambdas that evaluating `letVars xs zs e` comes to are those of `e`, in a larger context. -/
theorem lamIn_letVars {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Δ : List (Id × Ty)}
    {ps : List Param} {b : Expr} : ∀ {xs zs : List Id} {Γ : List (Id × Ty)} {e : Expr},
    LamIn P GT σ Γ (letVars xs zs e) Δ ps b → ∃ Γ', LamIn P GT σ Γ' e Δ ps b
  | x :: xs, z :: zs, Γ, e, h => by
    simp only [letVars] at h
    cases h with
    | kid ha => simp [valKids] at ha
    | letV _ h => exact lamIn_letVars h
    | letA h => exact absurd h not_lamIn_variable
  | [], _, Γ, e, h => ⟨Γ, by simpa [letVars] using h⟩
  | _ :: _, [], Γ, e, h => ⟨Γ, by simpa [letVars] using h⟩

/-- The lambdas that evaluating `guardWrap` comes to are those of the body that it wraps, where the guard has no
lambdas. -/
theorem lamIn_guardWrap {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)}
    {ps' : List Param} {b' : Expr} {ps qs xs : List Id} {y y0 : Id} {c p : Expr}
    (hp : anyE Encoded.isLam (fun _ => false) p = false) (h : LamIn P GT σ Γ (guardWrap ps qs xs y y0 c p) Δ ps' b') :
    ∃ Γ', LamIn P GT σ Γ' c Δ ps' b' := by
  simp only [guardWrap] at h
  cases h with
  | kid ha => simp [valKids] at ha
  | letA h => exact lamIn_letVars h
  | letV _ h =>
    obtain ⟨Γ', h⟩ := lamIn_letVars h
    simp only [guardBody] at h
    cases h with
    | kid ha => simp [valKids] at ha
    | letA h => exact absurd h not_lamIn_variable
    | letV _ h =>
      cases h with
      | kid ha hk =>
        simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha
        have := anyE_isLam_of_lamIn (q := fun _ => false) hk
        rcases ha with e | e | e <;> rw [e] at this
        · rw [hp] at this; cases this
        · simp [anyE, Encoded.isLam] at this
        · simp [anyE, Encoded.isLam] at this

/-! ### The shape of the guarded interpretations -/

section
variable {C : Coverage} {R0 Re : InputRead}

/-- A guarded interpretation is the interpretation, or the same function at the same type arguments and types, with a
body that wraps the original one in the check of the refinement that `guardCheck` accepts. -/
theorem guardInterp_cases (f : Id) (tps : List Ty) (qs : List Id) (pts : List Ty) (r : Ty) (c : Expr) :
    guardInterp C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs pts r c ∨
      ∃ T' y B q, unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B q ∧ tps = [] ∧
        guardCheck C R0 Re f = true ∧ qs.length = (refParams T').length ∧
        guardInterp C R0 Re (.Interpretation f tps qs pts r c) =
          .Interpretation f tps (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) pts r
            (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
              (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f)) := by
  simp only [guardInterp]
  split
  · next T' hT' =>
    split
    · next y B q hr =>
      split
      · next hg =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hg
        exact .inr ⟨T', y, B, q, hT', hr, hg.1.1, hg.1.2, hg.2, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- The interpretations that `guardInterps` gives are of the functions, type arguments and types of interpretations
of `is`, with their parameters and bodies or the wrapped ones. -/
theorem mem_guardInterps {is : List Interpretation} {f : Id} {tps : List Ty} {qs' : List Id} {pts : List Ty}
    {r : Ty} {c' : Expr} (h : Interpretation.Interpretation f tps qs' pts r c' ∈ guardInterps C R0 Re is) :
    ∃ qs c, Interpretation.Interpretation f tps qs pts r c ∈ is ∧
      guardInterp C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs' pts r c' ∧
      ((qs' = qs ∧ c' = c) ∨ ∃ T' y B q, unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B q ∧ tps = [] ∧
        guardCheck C R0 Re f = true ∧ qs.length = (refParams T').length ∧
        qs' = freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length ∧
        c' = guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
          (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f)) := by
  obtain ⟨i, hi, he⟩ := List.mem_map.1 h
  obtain ⟨g, us, qs, pts0, r0, c⟩ := i
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) g us qs pts0 r0 c with hg | ⟨T', y, B, q, hT', hr, hu, hk, hl, hg⟩
  · have he' := he
    rw [hg] at he'
    injection he' with e1 e2 e3 e4 e5 e6
    subst e1 e2 e3 e4 e5 e6
    exact ⟨qs, c, hi, he, .inl ⟨rfl, rfl⟩⟩
  · have he' := he
    rw [hg] at he'
    injection he' with e1 e2 e3 e4 e5 e6
    subst e1 e2 e4 e5
    exact ⟨qs, c, hi, he, .inr ⟨T', y, B, q, hT', hr, hu, hk, hl, e3.symm, e6.symm⟩⟩

/-! ### Declared types, signatures and purity -/

/-- The guarded interpretations are of the declared types where the interpretations are. -/
theorem interpsDeclared_guardInterps {is : List Interpretation} (h : InterpsDeclared { R0 with interps := is }) :
    InterpsDeclared { R0 with interps := guardInterps C R0 Re is } := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, -, -⟩ := mem_guardInterps hm
  exact h f tps qs pts r c hi

/-- The guarded interpretations fit the signatures that the interpretations fit. -/
theorem sigsFit_guardInterps {is : List Interpretation} (h : InputRead.SigsFit { R0 with interps := is }) :
    InputRead.SigsFit { R0 with interps := guardInterps C R0 Re is } := by
  obtain ⟨S, ⟨hS1, hS2⟩, hS3, hS4⟩ := h
  refine ⟨S, ⟨hS1, fun f us qs' pts r c' hm => ?_⟩, hS3, hS4⟩
  obtain ⟨qs, c, hi, -, -⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) (is := is) hm
  exact hS2 f us qs pts r c hi

/-- The guarded interpretations are pure where the interpretations are, with the lambdas of the interpretations, so
at declared types where these are. -/
theorem interpsPure_guardInterps {is : List Interpretation}
    (h : InterpsPure ({ R0 with interps := is } : InputRead).program) :
    InterpsPure ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, -, hc⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) (is := is) hm
  obtain ⟨hp, hl⟩ := h f tps qs pts r c hi
  have hl' : (∃ GT σ Γ Δ ps b, LamIn ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      GT σ Γ c Δ ps b) → declared_types (pSs ({ R0 with interps := is } : InputRead).program) (erase_all pts) = true :=
    fun ⟨GT, σ, Γ, Δ, ps, b, hb⟩ => hl ⟨GT, σ, Γ, Δ, ps, b, lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
      (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl hb⟩
  rcases hc with ⟨-, rfl⟩ | ⟨T', y, B, q, hT', hr, -, hk, -, -, rfl⟩
  · exact ⟨hp, hl'⟩
  · obtain ⟨-, -, -, T, -, y1, B1, -, p1, -, -, -, hT, -, hr1, -, -, -, -, -, -, -, -, -, -, -, -, -, hla, -, -, hgt, -⟩ :=
      guardCheck_spec hk
    rw [resGuard_eq hT hr1]
    refine ⟨by rw [pure_guardWrap, Bool.and_eq_true]; exact ⟨hp, (guardTyped_spec hgt).1⟩, fun ⟨GT, σ, Γ, Δ, ps, b, hb⟩ => ?_⟩
    obtain ⟨Γ', hb⟩ := lamIn_guardWrap hla hb
    exact hl' ⟨GT, σ, Γ', Δ, ps, b, hb⟩

/-! ### What the guarded program asks of the interpretations -/

/-- The bodies of pure expressions come to no assumption: `pure_expr` is false at assumptions. -/
theorem asmsOk_of_pure {ss : List ADTSort} : ∀ s, ∀ e : Expr, sizeOf e < s → pure_expr ss e = true →
    AsmsOk (fun _ => False) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs h
    cases e
    case PropAssume => simp [pure_expr] at h
    case Let x v b =>
      unfold AsmsOk
      simp only [pure_expr, Bool.and_eq_true] at h
      simp at hs
      exact ⟨ih v (by omega) h.1, ih b (by omega) h.2⟩
    case Lambda ps b =>
      unfold AsmsOk
      simp only [pure_expr, Bool.and_eq_true] at h
      simp at hs
      exact ih b (by omega) h.2
    all_goals
      unfold AsmsOk
      intro a ha
      exact ih a (by have := sizeOf_valKid ha; omega) (pure_kid h ha)

/-- The bodies of the interpretations of `P` come to no assumption, also in the bodies of their lambdas and of the
lambdas that these come to. -/
def InterpsNoAsm (P : Program) : Prop :=
  ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P → AsmsOk (fun _ => False) body

/-- Pure interpretations come to no assumption. -/
theorem InterpsPure.noAsm {P : Program} (h : InterpsPure P) : InterpsNoAsm P :=
  fun _ _ _ _ _ _ hm => asmsOk_of_pure _ _ (Nat.lt_succ_self _) (h _ _ _ _ _ _ hm).1

/-- Interpretations whose bodies come to no assumption, found by a lookup, come to none. -/
theorem InterpsNoAsm.na {P : Program} (h : InterpsNoAsm P) : InterpsNA P := by
  intro f ts f' us ps pts r body hl
  exact h _ _ _ _ _ _ (lookup_interpretation_mem hl).1

/-- The bodies of the oracle's lambdas of the input `R0` come to no assumption. -/
def _root_.Inox.Semantics.Oracle.LamsNA (O : Oracle) (R0 : InputRead) : Prop :=
  ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas R0.program) = true → AsmsOk (fun _ => False) b

/-- Pure lambdas come to no assumption. -/
theorem _root_.Inox.Semantics.Oracle.LamsPure.na {O : Oracle} {R0 : InputRead} (h : O.LamsPure R0) : O.LamsNA R0 :=
  fun ps b ctx hm => asmsOk_of_pure _ b (Nat.lt_succ_self _) (h ps b ctx hm)

/-- **What the guarded program asks of the interpretations `is` of the input `R0`**, in place of `InterpsPure`: their
lambdas declare their types (`InterpsWf`), their bodies come to no assumption, and those of the functions that
`guardCheck` accepts are pure. The others may have quantifiers. The guarded program lists then, as a membership test,
the lambdas of the program (`listedLams_interps`): the guarded bodies are pure where the bodies are. -/
structure GuardedInterpsOk (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop where
  wf : InterpsWf ({ R0 with interps := is } : InputRead).program
  noAsm : InterpsNoAsm ({ R0 with interps := is } : InputRead).program
  guardedPure : ∀ f us qs pts r c, Interpretation.Interpretation f us qs pts r c ∈ is →
    guardCheck C R0 Re f = true → pure_expr R0.sorts c = true

/-- Pure interpretations are as the guarded program asks. -/
theorem InterpsPure.guardedOk {is : List Interpretation} (h : InterpsPure ({ R0 with interps := is } : InputRead).program) :
    GuardedInterpsOk C R0 Re is :=
  ⟨InterpsPure.wf h, InterpsPure.noAsm h, fun f us qs pts r c hm _ => (h f us qs pts r c hm).1⟩

/-- The guarded body of an interpretation of a pure body is pure: the guard that `guardCheck` accepts is. -/
theorem pure_guarded {f : Id} {T' : Ty} {y : Id} (hk : guardCheck C R0 Re f = true) {qs : List Id} {c : Expr}
    (hc : pure_expr R0.sorts c = true) :
    pure_expr R0.sorts (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
      (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f)) = true := by
  obtain ⟨-, -, -, T, -, y1, B1, -, p1, -, -, -, hT, -, hr1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgt, -⟩ :=
    guardCheck_spec hk
  rw [resGuard_eq hT hr1, pure_guardWrap, Bool.and_eq_true]
  exact ⟨hc, (guardTyped_spec hgt).1⟩

/-- An interpretation of the guarded program is one of the program, or a pure guarded one of a pure one. -/
theorem mem_guardInterps_ok {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) {f : Id} {tps : List Ty}
    {qs' : List Id} {pts : List Ty} {r : Ty} {c' : Expr}
    (h : Interpretation.Interpretation f tps qs' pts r c' ∈ guardInterps C R0 Re is) :
    Interpretation.Interpretation f tps qs' pts r c' ∈ is ∨
      (pure_expr R0.sorts c' = true ∧ ∃ qs c, Interpretation.Interpretation f tps qs pts r c ∈ is ∧
        pure_expr R0.sorts c = true ∧ qs.length = qs'.length ∧ ∀ GT σ Γ Δ ps b,
          LamIn ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT σ Γ c' Δ ps b →
            ∃ Γ', LamIn ({ R0 with interps := is } : InputRead).program GT σ Γ' c Δ ps b) := by
  obtain ⟨qs, c, hi, -, hc⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) (is := is) h
  rcases hc with ⟨rfl, rfl⟩ | ⟨T', y, B, q, hT', hr, -, hk, -, rfl, rfl⟩
  · exact .inl hi
  · have hp := hok.guardedPure _ _ _ _ _ _ hi hk
    refine .inr ⟨pure_guarded (T' := T') (y := y) hk hp, qs, c, hi, hp, (freshNames_length _ _).symm, fun GT σ Γ Δ ps b hb => ?_⟩
    obtain ⟨-, -, -, T, -, y1, B1, -, p1, -, -, -, hT, -, hr1, -, -, -, -, -, -, -, -, -, -, -, -, -, hla, -, -, -, -⟩ :=
      guardCheck_spec hk
    rw [resGuard_eq hT hr1] at hb
    obtain ⟨Γ', hb⟩ := lamIn_guardWrap hla hb
    exact ⟨Γ', lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
      (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl hb⟩

/-- The guarded interpretations come to no assumption where the interpretations are as the guarded program asks. -/
theorem interpsNoAsm_guardInterps {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) :
    InterpsNoAsm ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := by
  intro f tps qs' pts r c' hm
  rcases mem_guardInterps_ok hok hm with hi | ⟨hp, -⟩
  · exact hok.noAsm _ _ _ _ _ _ hi
  · exact asmsOk_of_pure _ _ (Nat.lt_succ_self _) hp

/-- The guarded interpretations are as the guarded program asks of interpretations, where the interpretations are:
the impure ones are not guarded, and the guarded ones are pure. The lambdas of the impure ones declare their types as in
the program, where `S` fits the guarded ones where it fits the others (`hS`). -/
theorem guardedOk_guardInterps {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is)
    (hL : ∀ S, SigsOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program S →
      ∀ t ∈ interpLamsWith ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program S,
        LamDeclares ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program S t) :
    GuardedInterpsOk C R0 Re (guardInterps C R0 Re is) where
  wf :=
    { params := fun f tps qs' pts r c' hm hp hx => by
        rcases mem_guardInterps_ok hok hm with hi | ⟨-, qs, c, hi, hpc, -, hlam⟩
        · exact hok.wf.params _ _ _ _ _ _ hi hp
            (let ⟨GT, σ, Γ, Δ, ps, b, h⟩ := hx; ⟨GT, σ, Γ, Δ, ps, b,
              lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
                (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl h⟩)
        · obtain ⟨GT, σ, Γ, Δ, ps, b, h⟩ := hx
          obtain ⟨Γ', h'⟩ := hlam GT σ Γ Δ ps b h
          exact hok.wf.params _ _ _ _ _ _ hi hpc ⟨GT, σ, Γ', Δ, ps, b, h'⟩
      lams := hL
      closed := fun f tps qs' pts r c' hm hp => by
        rcases mem_guardInterps_ok hok hm with hi | ⟨hp', -⟩
        · exact hok.wf.closed _ _ _ _ _ _ hi hp
        · exact Bool.noConfusion (hp'.symm.trans hp) }
  noAsm := interpsNoAsm_guardInterps hok
  guardedPure := fun f us qs' pts r c' hm hk => by
    rcases mem_guardInterps_ok hok hm with hi | ⟨hp, -⟩
    · exact hok.guardedPure _ _ _ _ _ _ hi hk
    · exact hp

end

/-! ### The results of the guarded interpretations -/

/-- **The results of a guarded interpretation are of the type of its result**, refinement included, at all the
arguments of the types of its parameters without their refinements, where it is a function value of its type. -/
theorem resultsRefined_guardInterp {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {C : Coverage} {R0 Re R : InputRead}
    (hcs : R.ctors = R0.ctors) (hss : R.sorts = R0.sorts) {f : Id} {qs : List Id} {c : Expr} {T' : Ty} {y : Id}
    (hk : guardCheck C R0 Re f = true) (hT' : unintTyOf Re f = some T') {B0 : Ty} {q0 : Expr}
    (hr : resTyOf T' = .RefinementType y B0 q0) (hl : qs.length = (refParams T').length) {T : Ty}
    (hT : unintTyOf R0 f = some T)
    (hv : FunTyped O R T (interpClosure T (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length)
      (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
        (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f)))) :
    ResultsRefined O R T (interpClosure T (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length)
      (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
        (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f))) := by
  obtain ⟨-, -, -, T1, T2, y1, B1, B2, p1, p2, -, -, hT1, hT2, hr1, hr2, -, hA, -, hxs, -, hB, -, -, -, hf, -, -, -, -, -, -, -⟩ :=
    guardCheck_spec hk
  have e1 : T1 = T := Option.some.inj (hT1.symm.trans hT)
  have e2 : T2 = T' := Option.some.inj (hT2.symm.trans hT')
  rw [e2, hr] at hr2
  injection hr2 with ey
  rw [e1] at hr1 hA hxs hf
  rw [e2] at hxs
  subst ey
  rw [resGuard_eq hT hr1] at hv ⊢
  rw [hxs] at hv ⊢ hl
  have hres : fnResultTy T = .RefinementType y B1 p1 := by
    cases T <;> exact hr1
  have hB' : argTyOk R.ctors R.sorts B1 = true := by rw [hcs, hss]; exact hB
  exact resultsRefined_guardWrap hO hTW hA hres (param_ids_interpParams _ _) (freshNames_nodup _ _)
    (freshNames_length _ _).symm (by rw [freshNames_length]; exact hl.symm)
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
    (freshAfter_not_mem_names _ _)
    (fun hm => freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))))
    (fun z hz => hf z (fvE_sound _ hz)) hB' hv

/-! ### The typings of the guarded interpretations -/

/-- The erased types of the parameters of a type of functions, dependent or not. -/
def argTysE : Ty → List Ty
  | .FunctionType ts _ => erase_all (Intended.resolveA [] ts)
  | .PiType ps _ => erase_params (Intended.resolveP [] ps)
  | _ => []

theorem interpParams_types : ∀ {qs qs' : List Id} (Ts : List Ty), qs.length = qs'.length →
    param_types (interpParams qs Ts) = param_types (interpParams qs' Ts)
  | [], [], _, _ => rfl
  | _ :: qs, _ :: qs', [], h => by
    simp only [interpParams, param_types, interpParams_types (qs := qs) (qs' := qs') [] (by simpa using h)]
  | _ :: qs, _ :: qs', _ :: Ts, h => by
    simp only [interpParams, param_types, interpParams_types (qs := qs) (qs' := qs') Ts (by simpa using h)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-! ### Solutions across interpretations -/

theorem forall₂_imp_of_mem {α β : Type} {Rl Rr : α → β → Prop} {Q : β → Prop}
    (h : ∀ a b, Q b → Rl a b → Rr a b) : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ Rl l1 l2 →
      (∀ b ∈ l2, Q b) → List.Forall₂ Rr l1 l2
  | _, _, .nil, _ => .nil
  | _, _, .cons hab hs, hq =>
    .cons (h _ _ (hq _ List.mem_cons_self) hab) (forall₂_imp_of_mem h hs fun b hb => hq b (List.mem_cons_of_mem _ hb))

/-- **Solutions across interpretations.** A solution of an input is one of the input with other
interpretations, where the typings of the variables are of the class and the queries hold alike. -/
theorem inputSolution_interps {O : Oracle} {R : InputRead} {is' : List Interpretation} {A A' : Ask}
    [hc : AdmitsCaptured A O R.program] [hc' : AdmitsCaptured A' O ({ R with interps := is' } : InputRead).program]
    (hH : InterpsHyps O R.funs R.ctors R.sorts R.interps is'
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions) A)
    (hTW : O.Answered)
    (hGT' : ∀ GT, GTOk ({ R with interps := is' } : InputRead).program GT → GTOk R.program GT)
    (hA' : ∀ T v, A' T v → A T v) {vs : List Value}
    (hty : ∀ T ∈ R.vars.map (fun p => R.tyOf p.1 p.2),
      TyC O R.program ({ R with interps := is' } : InputRead).program A (.Env [] (R.bindsOf vs)) T ∧
        tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] T)) = true)
    (hq : ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ q ∈ R.query,
      (∃ n, ftruth noGraph O R.program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R with interps := is' } : InputRead).program n (.Env [] bs) q = .Ok true)
    (h : InputSolution O R vs) : InputSolution O { R with interps := is' } vs := by
  obtain ⟨hvs, bs, hbs, hQ⟩ := h
  have : AdmitsCaptured A O (.Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hc
  have : AdmitsCaptured A' O (.Program R.funs R.ctors R.sorts is'
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hc'
  have ht : ∀ T, TyC O R.program ({ R with interps := is' } : InputRead).program A (.Env [] (R.bindsOf vs)) T →
      tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] T)) = true → ∀ v,
      O.has_type R.program (.Env [] (R.bindsOf vs)) v T = true →
      O.has_type ({ R with interps := is' } : InputRead).program (.Env [] (R.bindsOf vs)) v T = true :=
    fun T h1 h2 v h3 => has_type_interps (A' := A') hH hTW hGT' hA' h1 h2 h3
  refine ⟨forall₂_imp_of_mem (fun v T hT hv => ?_) hvs hty, bs, hbs, fun q hm => hq bs hbs q hm (hQ q hm)⟩
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl ⟨h1, ht T hT.1 hT.2 v h2, h3⟩
  · exact .inr ⟨ht T hT.1 hT.2 v h2, h3⟩

/-! ### The refined results of the interpretations that aren't guarded -/

/-- The bindings that the type of the result of a type of functions `T` is read in, at the arguments `xs`: none for
a type of functions, those of the parameters for a dependent one (`ResultAt`). -/
def ResVars (T : Ty) (xs : List Value) (vars : List Binding) : Prop :=
  match T with
  | .FunctionType _ _ => vars = []
  | .PiType ps _ => ∃ bs, bind_all (param_ids ps) xs = .Ok bs ∧ vars = append_env bs []
  | _ => False

/-- **Results across interpretations.** A result that is of the type of the result of a type of functions in the
first program is in the second, where the type of the result is of the class in the bindings of the parameters at the
arguments (`ResVars`). -/
theorem resultAt_interps {O : Oracle} {R : InputRead} {is' : List Interpretation} {A A' : Ask}
    [hc : AdmitsCaptured A O R.program] [hc' : AdmitsCaptured A' O ({ R with interps := is' } : InputRead).program]
    (hH : InterpsHyps O R.funs R.ctors R.sorts R.interps is'
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions) A)
    (hTW : O.Answered)
    (hGT' : ∀ GT, GTOk ({ R with interps := is' } : InputRead).program GT → GTOk R.program GT)
    (hA' : ∀ T v, A' T v → A T v) {T : Ty} (hT : isArrow T = true) {xs : List Value}
    (hty : ∀ vars, ResVars T xs vars →
      TyC O R.program ({ R with interps := is' } : InputRead).program A (.Env [] vars) (fnResultTy T) ∧
        tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] (fnResultTy T))) = true)
    {r : Value} (h : ResultAt O R T xs r) : ResultAt O { R with interps := is' } T xs r := by
  have : AdmitsCaptured A O (.Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hc
  have : AdmitsCaptured A' O (.Program R.funs R.ctors R.sorts is'
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hc'
  cases T with
  | FunctionType ts U => exact has_type_interps (A' := A') hH hTW hGT' hA' (hty [] rfl).1 (hty [] rfl).2 h
  | «PiType» ps U =>
    exact fun bs hbs => has_type_interps (A' := A') hH hTW hGT' hA'
      (hty (append_env bs []) ⟨bs, hbs, rfl⟩).1 (hty (append_env bs []) ⟨bs, hbs, rfl⟩).2 (h bs hbs)
  | _ => simp [isArrow] at hT


theorem argTysE_eq {T : Ty} (hT : isArrow T = true) : argTysE T = erase_all (paramTys T) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT
  · simp only [argTysE, paramTys, QEquiv.resolveA_nil]
  · simp only [argTysE, paramTys, erase_params_resolveP, QEquiv.resolveA_nil]

/-- **Refined results across interpretations.** The results of a function value with the same results in another
program, at the arguments of the erased types of its parameters, are of the type of its result there where they are
in the first program and the typings of the results carry. -/
theorem resultsRefined_interps {O : Oracle} {R : InputRead} {is' : List Interpretation} {A : Ask} {T : Ty} {v : Value}
    (hmono : ∀ T v, Ask.admitted O R.program T v → A T v) (hT : isArrow T = true)
    (hGT' : ∀ GT, GTOk ({ R with interps := is' } : InputRead).program GT → GTOk R.program GT)
    (hA' : ∀ T v, Ask.admitted O ({ R with interps := is' } : InputRead).program T v →
      Ask.admitted O R.program T v)
    (hap : AppAgree O A R.program ({ R with interps := is' } : InputRead).program (argTysE T) v v)
    (hres : ∀ xs r, List.Forall₂ (ArgOf O R) xs (paramTys T) → ResultAt O R T xs r →
      ResultAt O { R with interps := is' } T xs r)
    (hRR : ResultsRefined O R T v) : ResultsRefined O { R with interps := is' } T v := by
  intro xs hxs n r hr
  have hxs' : List.Forall₂ (ArgOf O R) xs (paramTys T) :=
    hxs.imp fun _ _ h => ⟨h.1, tcva_interps (fun GT h => ⟨GT, instAgree_refl GT, hGT' GT h⟩) hA' h.2⟩
  have hv := args_tcv hxs'
  rw [← argTysE_eq hT] at hv
  obtain ⟨m, hm⟩ := (hap O.answer O.answer xs r (tcvla_mono hmono hv)).2 ⟨n, by rw [apply_with_answer']; exact hr⟩
  rw [apply_with_answer'] at hm
  exact hres xs r hxs' (hRR xs hxs' m r hm)

/-- **The guarded interpretations are typed** where the interpretations are: the typings of the closures of the
interpretations carry to those of the guarded ones, which have the results of the interpretations at the arguments of
the erased types of the parameters (`has_type_swap_fn`, `has_type_swap_pi`), and the guarded ones have the refinements
of their results (`resultsRefined_guardInterp`); the others keep theirs (`resultsRefined_interps`). This asks the
contracts in the guarded program, the class of the types of the functions and of their results at the bindings of
the parameters at arguments of their types (`ResVars`), and, of the guarded
closures, that they have the results of the interpretations and that the guarded program admits them. -/
theorem interpsTyped_guardInterps {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {C : Coverage}
    {R0 Re : InputRead} {is : List Interpretation} {A : Ask}
    [KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    [hc : AdmitsCaptured A O ({ R0 with interps := is } : InputRead).program]
    [hc' : AdmitsCaptured A O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (hmono : ∀ T v, Ask.admitted O ({ R0 with interps := is } : InputRead).program T v → A T v)
    (hH : InterpsHyps O R0.funs R0.ctors R0.sorts is (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) A)
    (hGT' : ∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT → GTOk ({ R0 with interps := is } : InputRead).program GT)
    (hA' : ∀ T v, Ask.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program T v → Ask.admitted O ({ R0 with interps := is } : InputRead).program T v)
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hC' : InputRead.ContractsHold O { R0 with interps := guardInterps C R0 Re is })
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hcl : ∀ f tparams T tps qs pts r c, (f, tparams, T) ∈ R0.unintTys →
      Interpretation.Interpretation f tps qs pts r c ∈ is → tparams.length = tps.length →
        TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] []) (tyAt (tparams.zip tps) T) ∧
        ∀ xs, List.Forall₂ (ArgOf O { R0 with interps := is }) xs (paramTys (tyAt (tparams.zip tps) T)) →
          ∀ vars, ResVars (tyAt (tparams.zip tps) T) xs vars →
          TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] vars) (fnResultTy (tyAt (tparams.zip tps) T)) ∧
          tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts)
            (erase (Intended.resolveT [] (fnResultTy (tyAt (tparams.zip tps) T)))) = true)
    (hguard : ∀ f T qs pts r c T'' y B q, (f, [], T) ∈ R0.unintTys →
      Interpretation.Interpretation f [] qs pts r c ∈ is → guardCheck C R0 Re f = true → unintTyOf Re f = some T'' →
      resTyOf T'' = .RefinementType y B q → qs.length = (refParams T'').length →
        AppAgree O A ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (argTysE T) (interpClosure T qs c)
          (interpClosure T (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length)
            (guardWrap qs (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) (refParams T'') y
              (freshAfter (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f))) ∧
        admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.resolve [] T)
          (interpClosure T (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length)
            (guardWrap qs (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) (refParams T'') y
              (freshAfter (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f))) = true) :
    InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is } := by
  have : AdmitsCaptured A O (.Program R0.funs R0.ctors R0.sorts is
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions)) := hc
  refine ⟨hC', fun f T hf => ?_, fun f tparams T hf tps qs' pts r c' hm hl => ?_⟩
  · obtain ⟨ps, pts, r, b, hb⟩ := hit.2.1 f T hf
    have hb' := List.mem_map_of_mem (f := guardInterp C R0 Re) hb
    rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f [] ps pts r b with hg | ⟨_, _, _, _, -, -, -, -, -, hg⟩
    · rw [hg] at hb'; exact ⟨_, _, _, _, hb'⟩
    · rw [hg] at hb'; exact ⟨_, _, _, _, hb'⟩
  obtain ⟨qs, c, hi, -, hc⟩ := mem_guardInterps hm
  have ht := hit.2.2 f tparams T hf tps qs pts r c hi hl
  obtain ⟨hty, hres⟩ := hcl f tparams T tps qs pts r c hf hi hl
  dsimp only at ht ⊢
  obtain ⟨hF, hT, hRR⟩ := ht
  have hA : isArrow (tyAt (tparams.zip tps) T) = true := by
    have h2 := hF.2
    revert h2
    cases tyAt (tparams.zip tps) T <;> simp [isArrow]
  -- the closures of the interpretations have their results in the guarded program at the arguments
  have hself : AppAgree O A ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (argTysE (tyAt (tparams.zip tps) T))
        (interpClosure (tyAt (tparams.zip tps) T) qs c) (interpClosure (tyAt (tparams.zip tps) T) qs c) ∧
      AppTyped O A ({ R0 with interps := is } : InputRead).program (argTysE (tyAt (tparams.zip tps) T))
        (erase (Intended.resolveT [] (fnResultTy (tyAt (tparams.zip tps) T))))
        (interpClosure (tyAt (tparams.zip tps) T) qs c) ∧
      admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.resolve [] (tyAt (tparams.zip tps) T)) (interpClosure (tyAt (tparams.zip tps) T) qs c) = true := by
    generalize tyAt (tparams.zip tps) T = T' at hT hA ⊢
    cases T' with
    | FunctionType ts t => exact appAgree_of_has_type_fn hH hTW hT
    | «PiType» ps t => exact appAgree_of_has_type_pi hH hTW hT
    | _ => simp [isArrow] at hA
  have hlen : qs.length = qs'.length := by
    rcases hc with ⟨rfl, -⟩ | ⟨-, -, -, -, -, -, -, -, -, rfl, -⟩
    · rfl
    · exact (freshNames_length _ _).symm
  have hapc : AppAgree O A ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (argTysE (tyAt (tparams.zip tps) T))
        (interpClosure (tyAt (tparams.zip tps) T) qs c) (interpClosure (tyAt (tparams.zip tps) T) qs' c') ∧
      admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.resolve [] (tyAt (tparams.zip tps) T)) (interpClosure (tyAt (tparams.zip tps) T) qs' c') = true := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨T'', y, B, q, hT'', hr, rfl, hk, hlq, rfl, rfl⟩
    · exact ⟨hself.1, hself.2.2⟩
    · have h0 : tparams = [] := List.eq_nil_of_length_eq_zero hl
      subst h0
      simp only [List.zip_nil_left, tyAt_nil]
      exact hguard f T qs pts r c T'' y B q hf hi hk hT'' hr hlq
  have hty' : O.has_type ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (.Env [] [])
      (interpClosure (tyAt (tparams.zip tps) T) qs' c') (tyAt (tparams.zip tps) T) = true := by
    obtain ⟨hap, hadm⟩ := hapc
    have hapt := hself.2.1
    generalize tyAt (tparams.zip tps) T = T' at hT hty hap hapt hadm hA ⊢
    cases T' with
    | FunctionType ts t =>
      exact has_type_swap_fn hH hTW hT hty (by simp only [interpParams_types _ hlen.symm]) hap hapt hadm
    | «PiType» ps t =>
      exact has_type_swap_pi hH hTW hT hty (by simp only [interpParams_types _ hlen.symm]) hap hapt hadm
    | _ => simp [isArrow] at hA
  have hF' := funTyped_of_has_type hO hTW hA hty'
  refine ⟨hF', hty', fun htot => ?_⟩
  rcases hc with ⟨rfl, rfl⟩ | ⟨T'', y, B, q, hT'', hr, rfl, hk, hlq, rfl, rfl⟩
  · exact resultsRefined_interps (R := { R0 with interps := is }) hmono hA hGT'
      hA' hself.1
      (fun xs r hx h => resultAt_interps (A' := A) hH hTW hGT' (fun _ _ h => h) hA (hres xs hx) h) (hRR htot)
  · have h0 : tparams = [] := List.eq_nil_of_length_eq_zero hl
    subst h0
    simp only [List.zip_nil_left, tyAt_nil] at hF' ⊢
    exact resultsRefined_guardInterp (C := C) (R0 := R0) (Re := Re) (R := { R0 with interps := guardInterps C R0 Re is })
      hO hTW rfl rfl hk hT'' hr hlq (hU f T hf) hF'

/-! ### The guarded closures -/

theorem param_types_interpParams_len : ∀ (qs : List Id) (Ts : List Ty), qs.length = Ts.length →
    param_types (interpParams qs Ts) = Ts
  | [], [], _ => rfl
  | _ :: qs, T :: Ts, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [interpParams, param_types, param_types_interpParams_len qs Ts h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem mem_param_ids_zip_params {z : Id} : ∀ {xs : List Id} {ts : List Ty}, z ∈ param_ids (zip_params xs ts) → z ∈ xs
  | [], _, h => by simp [zip_params, param_ids] at h
  | _ :: _, [], h => by simp [zip_params, param_ids] at h
  | x :: xs, _ :: ts, h => by
    simp only [zip_params, param_ids, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr (mem_param_ids_zip_params h)

theorem paramTysOf_eq (T : Ty) : paramTysOf T = paramTys T := by cases T <;> rfl

theorem resTyOf_eq (T : Ty) : resTyOf T = fnResultTy T := by cases T <;> rfl

/-- **The guarded closures have the results of the interpretations and are admitted** in the program of the
guarded interpretations, from what `guardCheck` says of the refinement of the result
(`appAgree_guardWrap_interp`, `admitted_guardWrap_interp`). This asks that the oracle admit the closures of the
program with the interpretations, that the interpretations of the guarded functions be pure, that the bodies of the interpretations depend on their
parameters alone, that the types of the parameters and of the result be declared, and that the input be total where
the encoded input is. -/
theorem guarded_of_check {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {C : Coverage} {R0 Re : InputRead}
    {is : List Interpretation} [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    {A : Ask} [hc : AdmitsCaptured A O ({ R0 with interps := is } : InputRead).program]
    (hH : InterpsHyps O R0.funs R0.ctors R0.sorts is (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) A)
    (hAg : ∀ f T, unintTyOf R0 f = some T → guardCheck C R0 Re f = true → ∀ {vs},
      TCVLA A ({ R0 with interps := is } : InputRead).program (erase_all (paramTys T)) vs →
        TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program) ({ R0 with interps := is } : InputRead).program
          (erase_all (paramTys T)) vs)
    (hTWF : AdmitsChecked O ({ R0 with interps := is } : InputRead).program)
    (hgp : ∀ f us qs pts r c, Interpretation.Interpretation f us qs pts r c ∈ is → guardCheck C R0 Re f = true →
      pure_expr R0.sorts c = true)
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (htot : GuardsRefined O C R0 Re is)
    (hd : ∀ f T, (f, [], T) ∈ R0.unintTys → declared_type R0.sorts (erase T) = true) :
    ∀ f T qs pts r c T'' y B q, (f, [], T) ∈ R0.unintTys →
      Interpretation.Interpretation f [] qs pts r c ∈ is → guardCheck C R0 Re f = true → unintTyOf Re f = some T'' →
      resTyOf T'' = .RefinementType y B q → qs.length = (refParams T'').length →
        AppAgree O A ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (argTysE T) (interpClosure T qs c)
          (interpClosure T (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length)
            (guardWrap qs (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) (refParams T'') y
              (freshAfter (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f))) ∧
        admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.resolve [] T)
          (interpClosure T (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length)
            (guardWrap qs (freshNames (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) (refParams T'') y
              (freshAfter (qs ++ refParams T'' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f))) = true := by
  intro f T qs pts r c T'' y B q hf hi hk hT'' hr hlq
  have : AdmitsCaptured A O (.Program R0.funs R0.ctors R0.sorts is
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions)) := hc
  obtain ⟨-, -, -, T1, T1', y1, B1, B1', p, p', ks, k, hT1, hT1', hr1, hr1', -, hA, -, hxs, hl, -, -, -, -, hfp, -,
    -, -, -, -, hgt, -⟩ := guardCheck_spec hk
  rw [hU f T hf, Option.some.injEq] at hT1
  subst hT1
  rw [hT'', Option.some.injEq] at hT1'
  subst hT1'
  rw [hr, Ty.RefinementType.injEq] at hr1'
  obtain ⟨rfl, -, -⟩ := hr1'
  have hrg : resGuard R0 f = p := resGuard_eq (hU f T hf) hr1
  rw [hrg, hxs]
  rw [hxs] at hlq
  obtain ⟨hF, hty, hRR⟩ := hit.2.2 f [] T hf [] qs pts r c hi rfl
  simp only [List.zip_nil_left, tyAt_nil] at hF hty hRR
  have hRR := htot f T qs pts r c hf hi hk
  have hres : O.resolve [] T = T := by rw [Intended.soundRest_resolve_eq hO.toSoundRest, QEquiv.resolveT_nil]
  -- the closure of the interpretation has its results in the guarded program
  have hself : AppAgree O A ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (argTysE T) (interpClosure T qs c) (interpClosure T qs c) ∧
      AppTyped O A ({ R0 with interps := is } : InputRead).program (argTysE T) (erase (Intended.resolveT [] (fnResultTy T)))
        (interpClosure T qs c) := by
    cases T with
    | FunctionType ts t => exact ⟨(appAgree_of_has_type_fn hH hTW hty).1, (appAgree_of_has_type_fn hH hTW hty).2.1⟩
    | «PiType» ps t => exact ⟨(appAgree_of_has_type_pi hH hTW hty).1, (appAgree_of_has_type_pi hH hTW hty).2.1⟩
    | _ => simp [isArrow] at hA
  rw [argTysE_eq hA] at hself ⊢
  rw [QEquiv.resolveT_nil] at hself
  have hrt : fnResultTy T = .RefinementType y B1 p := by rw [← resTyOf_eq]; exact hr1
  -- the shape of the guarded closure
  have hm1 : ∀ x ∈ qs, x ∉ freshNames (qs ++ refParams T ++ [y] ++ fvE c) qs.length := fun x hx hx' =>
    freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  have hm2 : ∀ x ∈ refParams T, x ∉ freshNames (qs ++ refParams T ++ [y] ++ fvE c) qs.length := fun x hx hx' =>
    freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  have hy0 := freshAfter_not_mem_names (qs ++ refParams T ++ [y] ++ fvE c) qs.length
  have hy0x : freshAfter (qs ++ refParams T ++ [y] ++ fvE c) qs.length ∉ refParams T := fun h =>
    freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have hlen := (freshNames_length (qs ++ refParams T ++ [y] ++ fvE c) qs.length).symm
  have hfp' : ∀ z, occurs_free z p = true → z = y ∨ z ∈ refParams T := fun z hz => hfp z (fvE_sound _ hz)
  -- no new name is free in the body of the interpretation
  have hfc : ∀ x ∈ freshNames (qs ++ refParams T ++ [y] ++ fvE c) qs.length, occurs_free x c = false := by
    intro x hx
    cases h : occurs_free x c
    · rfl
    · exact absurd (List.mem_append_right _ (fvE_sound _ h)) (freshNames_not_mem hx)
  -- the declared types of the parameters and of the result
  have hd' : ∀ t ∈ erase (resTyOf T) :: erase_all (paramTysOf T), declared_type R0.sorts t = true := by
    have h := hd f T hf
    rw [arrow_erase hA] at h
    simp only [declared_type, Bool.and_eq_true] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.2
    · exact declared_types_mem _ h.1 t ht
  -- the guard
  rw [← guardTyped_interps R0 is] at hgt
  obtain ⟨hpp, -, hg0, hp⟩ := guardTyped_spec hgt
  have hU' : erase (Intended.resolveT [] (fnResultTy T)) = erase (resTyOf T) := by
    rw [QEquiv.resolveT_nil, resTyOf_eq]
  refine ⟨?_, ?_⟩
  · have hts : erase_all (param_types (interpParams (y :: refParams T)
        (erase (resTyOf T) :: erase_all (paramTys T)))) = erase (resTyOf T) :: erase_all (paramTys T) := by
      rw [param_types_interpParams_len _ _ (by simp [hl, paramTysOf_eq, QEquiv.erase_all_length'])]
      simp [erase_all, erase_erase, erase_all_erase_all]
    have hgad := admitted_guard (O := O) (P := ({ R0 with interps := is } : InputRead).program) hTWF
      (t := .FunctionType (erase (resTyOf T) :: erase_all (paramTys T)) .BooleanType) (U := .BooleanType) (by simp [erase, erase_all, erase_erase, erase_all_erase_all]) hts hpp
      (fun t ht => by
        rw [param_types_interpParams_len _ _ (by simp [hl, paramTysOf_eq, QEquiv.erase_all_length'])] at ht
        exact hd' t (by rw [paramTysOf_eq]; exact ht))
      hg0 (by rw [param_ids_interpParams]; rw [paramTysOf_eq] at hp; simpa [zip_params, erase_erase, erase] using hp)
    rw [← resTyOf_eq] at hself
    exact appAgree_guardWrap_interp hH hTW (R := { R0 with interps := is }) rfl hA (hAg f T (hU f T hf) hk) hrt hRR
      hself.1 hself.2 (tg := .FunctionType (erase (resTyOf T) :: erase_all (paramTys T)) .BooleanType)
      (by simp [erase, erase_all, erase_erase, erase_all_erase_all]) hgad (param_ids_interpParams _ _)
      (freshNames_nodup _ _) hlen (by rw [← hlq]; exact hlen) hm1 hm2 hy0 hy0x hfc hfp'
  · rw [hres]
    refine admitted_guardWrap_interp hH hTWF (arrow_erase hA) (Inox.Semantics.admissible_of_admitted hF.1)
      (fun t ht => hd' t ?_) hg0 hp hpp (freshNames_nodup _ _) hlen
      (by rw [← hlq]; exact hlen) hm1 hm2 hy0 hy0x hfc hfp' (hgp _ _ _ _ _ _ hi hk)
    rw [param_types_interpParams_len _ _ (by simp [hlq, hl, paramTysOf_eq, QEquiv.erase_all_length'])] at ht
    exact List.mem_cons_of_mem _ (by rw [paramTysOf_eq]; exact ht)

/-! ### Calls of interpretations -/

/-- **A call of an interpretation is an application of its closure**: where the call has a result, the lookup finds
an interpretation whose closure, with parameters of any types, has that result at the arguments, with the same fuel. -/
theorem callInterp_apply {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {xs : List Value} {r : Value}
    (h : callInterp (O.withAnswers qa) P true n f tps tenv xs = .Ok r) :
    ∃ f' us ps pts rt body, lookup_interpretation (pIs P) f (erase_all ((O.withAnswers qa).resolve_all tenv tps)) =
        .Ok (.Interpretation f' us ps pts rt body) ∧
      ∀ Ts, apply_with O qa P true n (.ClosureV (interpParams ps Ts) body (.Env [] [])) xs = .Ok r := by
  unfold callInterp at h
  split at h
  · cases h
  next hn =>
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  dsimp only at h
  split at h
  next f' us ps pts rt body hl =>
    refine ⟨f', us, ps, pts, rt, body, hl, fun Ts => ?_⟩
    split at h
    next bs hbs =>
      obtain ⟨rfl, hlen⟩ := bind_all_bindsOf hbs
      refine apply_with_closed_iff.2 ⟨by omega, by rw [param_ids_interpParams]; exact hlen, ?_⟩
      rw [param_ids_interpParams, Inox.QEquiv.eval_with_eq]
      exact h
    all_goals cases h
  all_goals cases h

/-- **The instance of an uninterpreted function in a table that a program accepts is of the declared signature of the
interpretation** that the lookup in the program finds. -/
theorem findInterp_sig {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {f : Id}
    {tps Ts : List Ty} {U : Ty} (h : findInterp GT f tps = some (Ts, U)) :
    ∃ f' us ps pts r body, lookup_interpretation (pIs P) f tps = .Ok (.Interpretation f' us ps pts r body) ∧
      ps.length = Ts.length ∧ erase_all Ts = erase_all pts ∧ erase U = erase r := by
  obtain ⟨q, hq, hk, htps, hTU⟩ := findK_some h
  obtain ⟨-, f', us, ps, pts, r, body, hl, hlen, ⟨hts, hu⟩, -⟩ := hGT.unint hq hk
  rw [htps] at hl
  rw [hTU] at hlen hts hu
  exact ⟨f', us, ps, pts, r, body, hl, hlen, hts, hu⟩

/-! ### Stand-in interpretations, which call the functions that they interpret -/

/-- The interpretation `i` with fresh parameters, whose body calls the function that it interprets at the parameters:
of the same function, type arguments and signature as `i`. A program of such interpretations accepts the tables that
the program of `i` does (`gtOk_standIns`). -/
def standIn : Interpretation → Interpretation
  | .Interpretation f us ps pts r _ =>
    .Interpretation f us (freshNames [] ps.length) pts r
      (.UninterpretedCall f us ((freshNames [] ps.length).map .Variable))

theorem interpKey_standIn (i : Interpretation) : interpKey (standIn i) = interpKey i := by
  obtain ⟨f, us, ps, pts, r, c⟩ := i; rfl

theorem lookup_interpretation_spec {f : Id} {tps : List Ty} : ∀ {is : List Interpretation} {g : Id} {us : List Ty}
    {ps : List Id} {pts : List Ty} {r : Ty} {c : Expr},
    lookup_interpretation is f tps = .Ok (.Interpretation g us ps pts r c) →
      g = f ∧ us = tps ∧ Interpretation.Interpretation g us ps pts r c ∈ is
  | [], _, _, _, _, _, _, h => by simp [lookup_interpretation] at h
  | i :: is, g, us, ps, pts, r, c, h => by
    obtain ⟨g', us', ps', pts', r', c'⟩ := i
    simp only [lookup_interpretation] at h
    by_cases hc : f = g' ∧ tps = us'
    · simp only [hc, and_self, dite_true, Result.Ok.injEq, Interpretation.Interpretation.injEq] at h
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, List.mem_cons_self⟩
    · simp only [hc, dite_false] at h
      obtain ⟨h1, h2, h3⟩ := lookup_interpretation_spec h
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩

theorem lookup_interpretation_map_of {g : Interpretation → Interpretation} (hg : ∀ i, interpKey (g i) = interpKey i)
    {f : Id} {tps : List Ty} : ∀ {is : List Interpretation} {i : Interpretation},
      lookup_interpretation is f tps = .Ok i → lookup_interpretation (is.map g) f tps = .Ok (g i)
  | [], _, h => by simp [lookup_interpretation] at h
  | i0 :: is, i, h => by
    obtain ⟨f', tps', qs, pts, r, c⟩ := i0
    have hk := hg (.Interpretation f' tps' qs pts r c)
    generalize e : g (.Interpretation f' tps' qs pts r c) = gi at hk
    obtain ⟨f'', tps'', qs'', pts'', r'', c''⟩ := gi
    simp only [interpKey, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [List.map_cons, e]
    simp only [lookup_interpretation] at h ⊢
    by_cases hc : f = f'' ∧ tps = tps''
    · simp only [hc, and_self, dite_true, Result.Ok.injEq] at h ⊢
      rw [← h, e]
    · simp only [hc, dite_false] at h ⊢
      exact lookup_interpretation_map_of hg h

theorem tcL_vars {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} : ∀ {ys : List Id} {Ts : List Ty}, List.Forall₂ (fun y T => ibVarTy Γ y = some T) ys Ts →
      tcL cs ss GT σ Γ (ys.map .Variable) = some (erase_all Ts)
  | _, _, .nil => by simp [tcL, erase_all]
  | _, _, .cons h hs => by
    simp only [List.map_cons, tcL, tcE, h, Option.map_some, tcL_vars hs, erase_all]

theorem forall₂_ibVarTy_zip : ∀ {xs : List Id} {Ts : List Ty}, xs.Nodup → xs.length = Ts.length →
    List.Forall₂ (fun y T => ibVarTy (xs.zip Ts) y = some T) xs Ts
  | [], [], _, _ => .nil
  | x :: xs, T :: Ts, hn, hl => by
    simp only [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    refine .cons (by simp [ibVarTy]) ?_
    have h := forall₂_ibVarTy_zip hn.2 hl
    have : ∀ {ys : List Id} {Us : List Ty}, (∀ y ∈ ys, y ≠ x) →
        List.Forall₂ (fun y U => ibVarTy (xs.zip Ts) y = some U) ys Us →
        List.Forall₂ (fun y U => ibVarTy ((x, T) :: xs.zip Ts) y = some U) ys Us := by
      intro ys Us hy h
      induction h with
      | nil => exact .nil
      | cons hab _ ih =>
        refine .cons ?_ (ih fun y hy' => hy y (List.mem_cons_of_mem _ hy'))
        simp only [ibVarTy, hy _ List.mem_cons_self, ite_false]
        exact hab
    rw [List.zip_cons_cons]
    exact this (fun y hy e => hn.1 (e ▸ hy)) h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem findK_isSome {GT : List (Callee × List Ty × List Ty × Ty)} {q : Callee × List Ty × List Ty × Ty}
    (hq : q ∈ GT) : ∃ r, findK GT q.1 (erase_all q.2.1) = some r := by
  unfold findK
  have : (GT.find? fun q' => q'.1 == q.1 && ebeqs (erase_all q'.2.1) (erase_all q.2.1)).isSome := by
    rw [List.find?_isSome]
    exact ⟨q, hq, by simp [(ebeqs_iff_l (erase_all_erase_all _)).2 rfl]⟩
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 this
  exact ⟨_, by rw [hq']; rfl⟩

/-- **The program of the stand-in interpretations accepts the tables that the program accepts**: an instance of an
uninterpreted function finds a stand-in of the same signature, whose call types through the table. -/
theorem gtOk_standIns {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eq : FunctionEquality} {ft : FunctionTypes} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk (.Program fs cs ss is eq ft) GT) : GTOk (.Program fs cs ss (is.map standIn) eq ft) GT := by
  intro q hq
  obtain ⟨k, tps, Ts, U⟩ := q
  cases k with
  | DefinedFun g => exact hGT _ hq
  | Assumption => exact hGT _ hq
  | UninterpretedFun f =>
    obtain ⟨hd, f', us, ps, pts, r, body, hl, hlen, ⟨hts, hu⟩, -⟩ := hGT.unint hq rfl
    obtain ⟨rfl, rfl, -⟩ := lookup_interpretation_spec hl
    refine ⟨hd, f', erase_all tps, freshNames [] ps.length, pts, r, _,
      lookup_interpretation_map_of interpKey_standIn hl, by rw [freshNames_length]; exact hlen, ⟨hts, hu⟩, ?_⟩
    -- the instance that the call finds is of the same interpretation
    obtain ⟨⟨Ts', U'⟩, hf⟩ := findK_isSome hq
    obtain ⟨q', hq', hk', htps', hTU'⟩ := findK_some hf
    obtain ⟨-, f'', us'', ps'', pts'', r'', body'', hl', -, ⟨hts', hu'⟩, -⟩ := hGT.unint hq' hk'
    rw [htps'] at hl'
    rw [hl'] at hl
    simp only [Result.Ok.injEq, Interpretation.Interpretation.injEq] at hl
    obtain ⟨-, -, -, rfl, rfl, -⟩ := hl
    rw [hTU'] at hts' hu'
    have hfi : findInterp GT f' (erase_all (List.map (esubst fun x => List.lookup x []) (erase_all tps))) =
        some (Ts', U') := by
      have he : (esubst fun x => List.lookup x []) = erase := funext esubst_nil0
      rw [he, ← erase_all_eq_map_erase, erase_all_erase_all]
      rw [erase_all_erase_all]; exact hf
    simp only [tcE, hfi, tcL_vars (forall₂_ibVarTy_zip (freshNames_nodup [] ps.length)
      (by rw [freshNames_length]; exact hlen))]
    have hs : tysSame (erase_all Ts) (erase_all Ts') = true := by
      rw [tysSame, hts, ← hts']
      exact (ebeqs_iff_l (erase_all_erase_all _)).2 rfl
    simp only [hs, ite_true, hu, ← hu']

/-- The program of the stand-ins of the interpretations of `R`: the typing program of the evaluation in `R.program`. -/
def standInProgram (R : InputRead) : Program :=
  .Program R.funs R.ctors R.sorts (R.interps.map standIn)
    (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (if R.total then .TotalFunctions else .PartialFunctions)

/-- The program of the stand-ins has the data of the program, and accepts its tables. -/
theorem sameData_standIn (R : InputRead) : SameData R.program (standInProgram R) :=
  ⟨rfl, rfl, fun _ hGT => gtOk_standIns hGT⟩

/-- Values of type-checked closures of the program are such values of the program of the stand-ins. -/
theorem tcva_standIn {A : Ask} {R : InputRead} {T : Ty} {v : Value} (h : TCVA A R.program T v) :
    TCVA A (standInProgram R) T v :=
  tcva_prog (sameData_standIn R) h

theorem ctxL_zip_params : ∀ (xs : List Id) (ts : List Ty), ctxL (zip_params xs ts) = xs.zip ts
  | [], _ => by simp [zip_params, ctxL]
  | _ :: _, [] => by simp [zip_params, ctxL]
  | x :: xs, t :: ts => by
    have := ctxL_zip_params xs ts
    simp only [ctxL] at this ⊢
    simp [zip_params, this]

theorem param_types_interpParams_length : ∀ (ps : List Id) (Ts : List Ty),
    (param_types (interpParams ps Ts)).length = ps.length
  | [], _ => by simp [interpParams, param_types]
  | _ :: ps, [] => by
    simp only [interpParams, param_types, List.length_cons, param_types_interpParams_length ps []]
  | _ :: ps, _ :: Ts => by
    simp only [interpParams, param_types, List.length_cons, param_types_interpParams_length ps Ts]

theorem resolveP_length (tys : List TypeBinding) : ∀ ps : List Param, (Intended.resolveP tys ps).length = ps.length
  | [] => by rw [Intended.resolveP]
  | .Param _ _ :: ps => by rw [Intended.resolveP, List.length_cons, resolveP_length tys ps]; rfl

/-- The interpretation of a function type has as many parameters as the type. -/
theorem interp_params_len {O : Oracle} (hO : O.SoundRest) {R : InputRead} {ps : List Id} {b : Expr} :
    ∀ {T : Ty}, FunTyped O R T (interpClosure T ps b) → ps.length = (paramTysOf T).length
  | .FunctionType Ts U, h => by
    unfold FunTyped FunTypedE at h
    obtain ⟨-, ⟨ps', b', e', hv, he⟩, -⟩ := h
    simp only [interpClosure, Value.ClosureV.injEq] at hv
    obtain ⟨rfl, -, rfl⟩ := hv
    have := congrArg List.length he
    rw [Intended.soundRest_resolve_all_eq hO] at this
    simp only [erase_all_len, resolveA_length, param_types_interpParams_length] at this
    simpa [paramTysOf] using this
  | .PiType qs U, h => by
    unfold FunTyped FunTypedE at h
    obtain ⟨-, ⟨ps', b', e', hv, he⟩, -⟩ := h
    simp only [interpClosure, Value.ClosureV.injEq] at hv
    obtain ⟨rfl, -, rfl⟩ := hv
    have := congrArg List.length he
    rw [Intended.soundRest_resolve_all_eq hO, Intended.soundRest_resolve_params_eq hO] at this
    simp only [erase_all_len, resolveA_length, param_types_interpParams_length, erase_params_length,
      resolveP_length] at this
    simpa [paramTysOf, Inox.QEquiv.param_types_length] using this
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h
  | .PropType, h | .SigmaType _ _, h => by unfold FunTyped FunTypedE at h; exact h.2.elim

/-- **The instances of the uninterpreted functions are ok in the program of the stand-ins**: an instance of a
function that the input declares without type parameters, at the erased declared types, where the table finds such
an instance for its calls, is ok (`InstOk`), since the input has an interpretation of the function, of as many
parameters as the type (`interp_params_len`), whose stand-in calls the function. -/
theorem instOk_unint_standIn {O : Oracle} (hO : O.SoundRest) {R : InputRead} (hid : InterpsDeclared R)
    (hit : InputRead.InterpsTyped O R) (hU : ∀ f T, (f, [], T) ∈ R.unintTys → unintTyOf R f = some T)
    {GT : List (Callee × List Ty × List Ty × Ty)} {f : Id} {T : Ty} {Ts : List Ty} {U : Ty}
    (hT : (f, [], T) ∈ R.unintTys) (hTs : erase_all Ts = erase_all (paramTysOf T))
    (hUe : erase U = erase (resTyOf T)) {Ts₁ : List Ty} {U₁ : Ty} (hf : findInterp GT f [] = some (Ts₁, U₁))
    (hTs₁ : erase_all Ts₁ = erase_all Ts) (hU₁ : erase U₁ = erase U) :
    InstOk (standInProgram R) GT (.UninterpretedFun f, [], Ts, U) := by
  obtain ⟨ps0, pts0, r0, b0, hm⟩ := hit.2.1 f T hT
  obtain ⟨ps, pts, r, b, hl⟩ := lookup_interpretation_of_mem hm
  obtain ⟨-, -, hi⟩ := lookup_interpretation_spec hl
  obtain ⟨tparams, T0, hT0, htl, hpts, hr⟩ := hid _ _ _ _ _ _ hi
  have htp : tparams = [] := List.eq_nil_of_length_eq_zero htl
  subst htp
  have hTT : T0 = T := by
    have h1 := hU f T0 hT0; rw [hU f T hT] at h1; exact (Option.some.inj h1).symm
  subst hTT
  rw [List.zip_nil_left, tyAt_nil] at hpts hr
  obtain ⟨hF, -, -⟩ := hit.2.2 f [] T0 hT0 [] ps pts r b hi rfl
  rw [List.zip_nil_left, tyAt_nil] at hF
  have hlen := interp_params_len hO hF
  have hlT : Ts.length = (paramTysOf T0).length := by
    have := congrArg List.length hTs; simpa [erase_all_len] using this
  have hl' := lookup_interpretation_map_of interpKey_standIn hl
  refine ⟨by simp [declared_types], f, [], freshNames [] ps.length, pts, r, _, hl', ?_, ⟨hTs.trans hpts.symm,
    hUe.trans hr.symm⟩, ?_⟩
  · rw [freshNames_length, hlen, hlT]
  · have hv := tcL_vars (cs := pCs (standInProgram R)) (ss := pSs (standInProgram R)) (GT := GT) (σ := [])
      (forall₂_ibVarTy_zip (freshNames_nodup [] ps.length) (by rw [freshNames_length, hlen, hlT]))
    simp only [tcE, List.map_nil, erase_all, hf, hv, tysSame, hTs₁, ebeqs_erase, ite_true, hU₁]

/-- **The bodies of the interpretations type check in the program of the stand-ins**, at the instances of a table that
it accepts: the body of the interpretation that the lookup finds has, in the context of its parameters at the erased
types of the instance, the erased type of its result, under a table that the program of the stand-ins accepts. This
is what `interpsTypedAt_of_bodies` asks, from the typings of the interpretations (`closed_checks`), for an `A` as
which the lambdas of the bodies make closures (`hB`). -/
theorem bodies_standIn {O : Oracle} (hO : O.SoundRest) {R : InputRead} {A : Ask}
    (hB : ∀ GT Γ f tps f' us ps pts r body,
      lookup_interpretation (pIs R.program) f tps = .Ok (.Interpretation f' us ps pts r body) →
        LamsOk A (standInProgram R) GT [] Γ body)
    (hid : InterpsDeclared R) (hit : InputRead.InterpsTyped O R)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk (standInProgram R) GT) {f : Id} {tps Ts : List Ty}
    {U : Ty} (hf : findInterp GT f tps = some (Ts, U)) {f' : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hl : lookup_interpretation (pIs R.program) f tps = .Ok (.Interpretation f' us ps pts r body)) :
    ∃ GT', GTOk (standInProgram R) GT' ∧ ps.length = Ts.length ∧
      tcE (pCs (standInProgram R)) (pSs (standInProgram R)) GT' [] (ps.zip (erase_all Ts)) body = some (erase U) ∧
      LamsOk A (standInProgram R) GT' [] (ps.zip (erase_all Ts)) body := by
  -- the signature of the instance
  obtain ⟨f0, us0, ps0, pts0, r0, b0, hl0, hlen0, hts0, hu0⟩ := findInterp_sig hGT hf
  have hl' : lookup_interpretation (R.interps.map standIn) f tps = .Ok (standIn _) :=
    lookup_interpretation_map_of interpKey_standIn hl
  have hl0' : lookup_interpretation (R.interps.map standIn) f tps = .Ok (.Interpretation f0 us0 ps0 pts0 r0 b0) := hl0
  rw [hl'] at hl0'
  simp only [standIn, Result.Ok.injEq, Interpretation.Interpretation.injEq] at hl0'
  obtain ⟨-, -, rfl, rfl, rfl, -⟩ := hl0'
  rw [freshNames_length] at hlen0
  obtain ⟨rfl, rfl, hi⟩ := lookup_interpretation_spec hl
  -- the declared type of the interpretation
  obtain ⟨tparams, T, hT, htl, hpts, hr⟩ := hid _ _ _ _ _ _ hi
  obtain ⟨hF, -, -⟩ := hit.2.2 _ tparams T hT _ ps pts r body hi htl
  have hA' : isArrow (tyAt (tparams.zip us) T) = true := by
    have h2 := hF.2
    revert h2
    cases tyAt (tparams.zip us) T <;> simp [isArrow]
  obtain ⟨gt, hgt, -, hty⟩ := Inox.QEquiv.closed_typed (P := R.program) hO (arrow_erase hA')
    (by rw [← interpClosure_eq]; exact Inox.Semantics.admissible_of_admitted hF.1)
  rw [param_ids_interpParams] at hty
  have hGT' : GTOk (standInProgram R) (instL gt) := gtOk_standIns (gtOk_of_instances_ok hgt)
  refine ⟨instL gt, hGT', hlen0, ?_, hB _ _ _ _ _ _ _ _ _ _ hl⟩
  rw [type_of_eq _ _ _ _ _ _ _ (sizeOf body + 1) body (by omega)] at hty
  rw [ctxL_zip_params, ← hpts, ← hts0, hu0, hr] at *
  simpa [ctxL, standInProgram, pCs, pSs, InputRead.program] using hty

/-- **The interpretations of `R` are typed in the program of their stand-ins**, at every fuel and with any answers:
the calls of the interpretations in `R.program`, at arguments of the types of an instance of a table that the program
of the stand-ins accepts, have results of the type of its result (`interpsTypedAt_of_bodies`, `bodies_standIn`). -/
theorem interpsTypedAt_standIn {O : Oracle} (hO : O.Sound) {R : InputRead} {A : Ask} [EvalAdmits A (standInProgram R)]
    (hC : ∀ qa, CollsIn A (O.withAnswers qa) (standInProgram R) R.program)
    (hB : ∀ GT Γ f tps f' us ps pts r body,
      lookup_interpretation (pIs R.program) f tps = .Ok (.Interpretation f' us ps pts r body) →
        LamsOk A (standInProgram R) GT [] Γ body) (hid : InterpsDeclared R)
    (hit : InputRead.InterpsTyped O R) :
    ∀ qa n, InterpsTypedAt A (standInProgram R) (O.withAnswers qa) R.program n := fun qa n =>
  have := hC qa
  interpsTypedAt_of_bodies (P := standInProgram R) (Pe := R.program)
    (Oracle.soundRest_withAnswers hO.toSoundRest qa) (by unfold AlikeBut; rfl)
    (fun _ hGT _ _ _ _ hf _ _ _ _ _ _ hl =>
      bodies_standIn hO.toSoundRest (A := A) hB hid hit hGT hf hl)
    n.toNat n le_rfl

/-- In a program without interpretations, the tables have no instance of an interpretation, so the calls of
interpretations are typed vacuously. -/
theorem interpsTypedAt_nil {A : Ask} {O : Oracle} {P Pe : Program} (h : pIs P = []) (n : Int) :
    InterpsTypedAt A P O Pe n := by
  intro GT hGT f tps Ts U hf
  obtain ⟨_, _, _, _, _, _, hl, -⟩ := findInterp_sig hGT hf
  rw [h] at hl; simp [lookup_interpretation] at hl

/-- `interpsTypedAt_standIn` at the values whose collections the semantics admits (`Ask.colls`), where the program and
that of the stand-ins compare values alike. -/
theorem interpsTypedAt_colls {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hEq : EqAlike O (standInProgram R) R.program) (hid : InterpsDeclared R)
    (hit : InputRead.InterpsTyped O R) :
    ∀ qa n, InterpsTypedAt (Ask.colls O (standInProgram R)) (standInProgram R) (O.withAnswers qa) R.program n :=
  interpsTypedAt_standIn hO (collsIn_colls_with hO hEq)
    (fun _ _ _ _ _ _ _ _ _ _ _ => lamsOk_colls) hid hit

theorem standIn_guardInterp (C : Coverage) (R0 Re : InputRead) (i : Interpretation) :
    standIn (guardInterp C R0 Re i) = standIn i := by
  obtain ⟨f, tps, qs, pts, r, c⟩ := i
  simp only [guardInterp]
  split
  · split
    · split
      · simp only [standIn, freshNames_length]
      · rfl
    · rfl
  · rfl

/-- The guarded interpretations have the stand-ins of the interpretations that they guard. -/
theorem standInProgram_guardInterps (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) :
    standInProgram { R0 with interps := guardInterps C R0 Re is } = standInProgram { R0 with interps := is } := by
  simp only [standInProgram, guardInterps, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => standIn_guardInterp C R0 Re i

/-- Values of type-checked closures of the guarded program are such values of the program of the stand-ins of the
original interpretations. -/
theorem tcva_guarded_standIn {A : Ask} {C : Coverage} {R0 Re : InputRead} {is : List Interpretation} {T : Ty}
    {v : Value} (h : TCVA A ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program T v) :
    TCVA A (standInProgram { R0 with interps := is }) T v := by
  rw [← standInProgram_guardInterps C R0 Re is]; exact tcva_standIn h

/-! ### The transfer to the guarded interpretations -/

theorem ibVarTy_mem : ∀ {Γ : List (Id × Ty)} {x : Id} {T : Ty}, ibVarTy Γ x = some T → (x, T) ∈ Γ
  | [], _, _, h => by cases h
  | (y, U) :: Γ, x, T, h => by
    simp only [ibVarTy] at h
    split at h
    · cases h; subst x; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ibVarTy_mem h)

theorem ibVarTy_eq_lookup : ∀ (Γ : List (Id × Ty)) (x : Id), ibVarTy Γ x = Γ.lookup x
  | [], _ => rfl
  | (y, U) :: Γ, x => by
    simp only [ibVarTy, List.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      simp [h, this, ibVarTy_eq_lookup Γ x]

theorem ibVarTy_isSome_of_mem : ∀ {Γ : List (Id × Ty)} {x : Id}, x ∈ Γ.map Prod.fst → (ibVarTy Γ x).isSome = true
  | [], _, h => by cases h
  | (y, U) :: Γ, x, h => by
    simp only [ibVarTy]
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at h
      exact ibVarTy_isSome_of_mem (h.resolve_left hne)

theorem lookup_of_bind_all : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ z ∈ ids, ∃ v, lookup_var bs z = .Ok v
  | [], _, _, _, z, hz => by cases hz
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, z, hz => by
    rw [bind_all] at h
    split at h
    · rename_i bs' hbs'
      cases h
      by_cases hzx : z = x
      · subst hzx; exact ⟨v, by simp [lookup_var]⟩
      · obtain ⟨w, hw⟩ := lookup_of_bind_all hbs' z ((List.mem_cons.1 hz).resolve_left hzx)
        exact ⟨w, by simp [lookup_var, hzx, hw]⟩
    · cases h
    · cases h

/-- **The bindings of a solution fit the context of the declared types of the variables**, where the declared types
are restricted (`declV_input`), at values of `A` in `P0` that values of `TCV` are. -/
theorem ctxVA_input {A : Ask} {P0 : Program} {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program)
    (hok : ∀ p ∈ R.vars, (hasTyFieldsB R.program && HasTyOk (pSs R.program) (R.tyOf p.1 p.2) &&
      eqCovB R.program (erase (R.tyOf p.1 p.2))) = true)
    (hA : ∀ p ∈ R.vars, ∀ v, TCV O R.program (erase (R.tyOf p.1 p.2)) v →
      TCVA A P0 (erase (R.tyOf p.1 p.2)) v) {vs : List Value} (h : InputSolution O R vs)
    {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    CtxVA A P0 (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) bs ∧
      ∀ e, CtxBound (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) bs e := by
  refine ⟨fun x T a hx ha => ?_, fun e x _ => ⟨fun _ => ?_, fun ⟨a, ha⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (ibVarTy_mem hx)
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    have hd : declTy R.program (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) (fun _ => none) p.1 =
        some (R.tyOf p.1 p.2) := by
      unfold declTy
      rw [← ibVarTy_eq_lookup, hx]
      simp only [hok p hp, ite_true]
    obtain ⟨w, hw, hT⟩ := declV_input hO hTW h hbs _ _ hd
    rw [hw] at ha; cases ha
    exact hA p hp _ hT
  · refine lookup_of_bind_all hbs x ?_
    have hx := ‹(ibVarTy _ x).isSome = true›
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (ibVarTy_mem hT)
    simp only [Prod.mk.injEq] at hpe
    exact List.mem_map.2 ⟨p, hp, hpe.1⟩
  · obtain ⟨-, hx, -⟩ := bind_all_lookup hbs ha
    exact ibVarTy_isSome_of_mem (by simpa [List.map_map] using hx)

/-- **The queries of a solution stay true at the guarded interpretations** where the hypotheses of the agreement of
truth hold (`ftruth_true_of_hyps`): the queries pass the checks of `ftruth_interps_iff` in the context `Γ`, which the
bindings of every solution fit. This is `guardTransfer_parts`'s `hq`. -/
theorem hq_of_hyps {A : Ask} {O : Oracle} {R0 : InputRead} {is is' : List Interpretation} {P0 Pu : Program}
    {GT : List (Callee × List Ty × List Ty × Ty)} [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (H : InterpHyps A O P0 Pu ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := is' } : InputRead).program GT) (hTW : O.Answered)
    {pok : List (Id × Ty) → List Param → Bool}
    (hpa : ParamsAgree A O P0 ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := is' } : InputRead).program pok) {Γ : List (Id × Ty)}
    (hqc : ∀ q ∈ R0.query, tcQ (pCs P0) (pSs P0) GT pok Γ q = true ∧ qNoAsm q = true)
    (hE : ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      CtxVA A P0 Γ bs ∧ ∀ q ∈ R0.query, CtxBound Γ bs q) :
    ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      ∀ q ∈ R0.query, (∃ n, ftruth noGraph O ({ R0 with interps := is } : InputRead).program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R0 with interps := is' } : InputRead).program n (.Env [] bs) q = .Ok true :=
  fun vs hs bs hbs q hq h =>
    ftruth_true_of_hyps H hTW hpa (hqc q hq).1 (hqc q hq).2 (hE vs hs bs hbs).1 ((hE vs hs bs hbs).2 q hq) h

/-- **`guardTransfer_parts`'s `hq` from the parts of the agreement**, with values typed in the program of the
stand-ins `P0`, and in `Pu` for the unguarded agreement (`P0` without its interpretations, for instance): the questions agree by `opsAgreeAt_false`, so what is left is that
the interpretations agree at each fuel where evaluation agrees below it (`hI`, `hIU`, `hI'`, `hIU'`), the collections and the calls of the interpretations are typed
in `P0`, the parameters agree (`ParamsAgree`), the table `GT` of the queries is accepted by `P0`, the queries pass the
checks of `ftruth_interps_iff` in the context of the variables, whose declared types are restricted, and what the
semantics admits is of `A`. -/
theorem hq_of_parts {A : Ask} {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {R0 : InputRead}
    {is is' : List Interpretation} {Pu : Program} [EvalAdmits A (standInProgram { R0 with interps := is })] [EvalAdmits A Pu] [DataFree A]
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program)
    (hC : ∀ qa, CollsIn A (O.withAnswers qa) (standInProgram { R0 with interps := is })
      ({ R0 with interps := is } : InputRead).program)
    (hu : AlikeBut Pu ({ R0 with interps := is } : InputRead).program)
    (hu' : AlikeBut Pu ({ R0 with interps := is' } : InputRead).program)
    (hPu : EqTyIn A (standInProgram { R0 with interps := is }) Pu)
    (hCU : ∀ qa, CollsIn A (O.withAnswers qa).unguarded Pu
      ({ R0 with interps := is } : InputRead).program)
    (hIT : ∀ qa n, InterpsTypedAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa)
      ({ R0 with interps := is } : InputRead).program n)
    (hITU : ∀ qa n, InterpsTypedAt A Pu (O.withAnswers qa).unguarded
      ({ R0 with interps := is } : InputRead).program n)
    (hI : ∀ qa qa' n, EvAgreeBelow A (standInProgram { R0 with interps := is }) Pu (fun _ => False) (O.withAnswers qa)
        ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is' } : InputRead).program n →
      InterpsAgreeAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa)
        ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is' } : InputRead).program n)
    (hIU : ∀ qa qa' n, EvAgreeBelow A (standInProgram { R0 with interps := is }) Pu (fun _ => False) (O.withAnswers qa)
        ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is' } : InputRead).program n →
      InterpsAgreeAt A Pu (O.withAnswers qa).unguarded ({ R0 with interps := is } : InputRead).program
        (O.withAnswers qa').unguarded ({ R0 with interps := is' } : InputRead).program n)
    (hI' : ∀ qa qa' n, EvAgreeBelow A (standInProgram { R0 with interps := is }) Pu (fun _ => False) (O.withAnswers qa')
        ({ R0 with interps := is' } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n →
      InterpsAgreeAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa')
        ({ R0 with interps := is' } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n)
    (hIU' : ∀ qa qa' n, EvAgreeBelow A (standInProgram { R0 with interps := is }) Pu (fun _ => False) (O.withAnswers qa')
        ({ R0 with interps := is' } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n →
      InterpsAgreeAt A Pu (O.withAnswers qa').unguarded ({ R0 with interps := is' } : InputRead).program
        (O.withAnswers qa).unguarded ({ R0 with interps := is } : InputRead).program n)
    (hQ : AsmsIn A (standInProgram { R0 with interps := is }) (fun _ => False))
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk (standInProgram { R0 with interps := is }) GT)
    {pok : List (Id × Ty) → List Param → Bool}
    (hpa : ParamsAgree A O (standInProgram { R0 with interps := is }) ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := is' } : InputRead).program pok)
    (hqc : ∀ q ∈ R0.query, tcQ (pCs (standInProgram { R0 with interps := is }))
      (pSs (standInProgram { R0 with interps := is })) GT pok
      (R0.vars.map fun p => (p.1, ({ R0 with interps := is } : InputRead).tyOf p.1 p.2)) q = true ∧ qNoAsm q = true)
    (hok : ∀ p ∈ R0.vars, (hasTyFieldsB ({ R0 with interps := is } : InputRead).program &&
      HasTyOk (pSs ({ R0 with interps := is } : InputRead).program) (({ R0 with interps := is } : InputRead).tyOf p.1 p.2) &&
      eqCovB ({ R0 with interps := is } : InputRead).program (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2))) = true)
    (hAd : ∀ p ∈ R0.vars, ∀ v, TCV O ({ R0 with interps := is } : InputRead).program
      (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2)) v →
        TCVA A ({ R0 with interps := is } : InputRead).program
          (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2)) v) :
    ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      ∀ q ∈ R0.query, (∃ n, ftruth noGraph O ({ R0 with interps := is } : InputRead).program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R0 with interps := is' } : InputRead).program n (.Env [] bs) q = .Ok true := by
  have H : InterpHyps A O (standInProgram { R0 with interps := is }) Pu
      ({ R0 with interps := is } : InputRead).program ({ R0 with interps := is' } : InputRead).program GT :=
    interpHyps_of hO (by unfold AlikeBut; rfl) (by unfold AlikeBut; rfl) hu hu' hC hCU hIT hITU hPu
      hI hIU hI' hIU' hQ hGT
      (fun _ _ h => tcva_standIn h)
  refine hq_of_hyps H hTW hpa hqc fun vs hs bs hbs => ?_
  have := ctxVA_input hO hTWF hok (fun p hp v h => tcva_standIn (hAd p hp v h)) hs hbs
  exact ⟨this.1, fun q _ => this.2 q⟩

/-- **The guarded interpretations keep what the checker asks of the interpretations**, with the same oracle: they
are of the declared types, fit the signatures and are typed, and the solutions of the input with the
interpretations are solutions with the guarded ones. This is all of `GuardTransfer` at `O' = O` but the facts of the
oracle. It asks, of the programs with the interpretations and with the guarded ones, the hypotheses of the moves of
typings across interpretations (`hH`, `hGT'`, `hA'`), the contracts in the guarded program, the class of the types of
the functions and of the variables, what `guarded_of_check` asks for the guarded closures (the oracle admits the
admissible closures of the program, the interpretations of the guarded functions are pure, the
types of the uninterpreted functions are declared, the input is total where the encoded input is), and the truth of
the queries across the interpretations. -/
theorem guardTransfer_parts {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {C : Coverage} {R0 Re : InputRead}
    {is : List Interpretation}
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program] [KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (hid : InterpsDeclared { R0 with interps := is })
    (hok : GuardedInterpsOk C R0 Re is)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    {A : Ask} [hc : AdmitsCaptured A O ({ R0 with interps := is } : InputRead).program]
    [hc' : AdmitsCaptured A O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (hmono : ∀ T v, Ask.admitted O ({ R0 with interps := is } : InputRead).program T v → A T v)
    (hH : InterpsHyps O R0.funs R0.ctors R0.sorts is (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) A)
    (hAg : ∀ f T, unintTyOf R0 f = some T → guardCheck C R0 Re f = true → ∀ {vs},
      TCVLA A ({ R0 with interps := is } : InputRead).program (erase_all (paramTys T)) vs →
        TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program) ({ R0 with interps := is } : InputRead).program
          (erase_all (paramTys T)) vs)
    (hGT' : ∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT →
      GTOk ({ R0 with interps := is } : InputRead).program GT)
    (hA' : ∀ T v, Ask.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program T v → Ask.admitted O ({ R0 with interps := is } : InputRead).program T v)
    (hC' : InputRead.ContractsHold O { R0 with interps := guardInterps C R0 Re is })
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hcl : ∀ f tparams T tps qs pts r c, (f, tparams, T) ∈ R0.unintTys →
      Interpretation.Interpretation f tps qs pts r c ∈ is → tparams.length = tps.length →
        TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] []) (tyAt (tparams.zip tps) T) ∧
        ∀ xs, List.Forall₂ (ArgOf O { R0 with interps := is }) xs (paramTys (tyAt (tparams.zip tps) T)) →
          ∀ vars, ResVars (tyAt (tparams.zip tps) T) xs vars →
          TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] vars) (fnResultTy (tyAt (tparams.zip tps) T)) ∧
          tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts)
            (erase (Intended.resolveT [] (fnResultTy (tyAt (tparams.zip tps) T)))) = true)
    (hTWF : AdmitsChecked O ({ R0 with interps := is } : InputRead).program)
    (htot : GuardsRefined O C R0 Re is)
    (hd : ∀ f T, (f, [], T) ∈ R0.unintTys → declared_type R0.sorts (erase T) = true)
    (hty : ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ T ∈ R0.vars.map (fun p => ({ R0 with interps := is } : InputRead).tyOf p.1 p.2),
      TyC O ({ R0 with interps := is } : InputRead).program
          ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A
          (.Env [] (({ R0 with interps := is } : InputRead).bindsOf vs)) T ∧
        tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts) (erase (Intended.resolveT [] T)) = true)
    (hq : ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      ∀ q ∈ R0.query, (∃ n, ftruth noGraph O ({ R0 with interps := is } : InputRead).program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n (.Env [] bs) q =
          .Ok true) :
    InterpsDeclared { R0 with interps := guardInterps C R0 Re is } ∧
      InputRead.SigsFit { R0 with interps := guardInterps C R0 Re is } ∧
      InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is } ∧
      ∀ vs, InputSolution O { R0 with interps := is } vs →
        InputSolution O { R0 with interps := guardInterps C R0 Re is } vs := by
  exact ⟨interpsDeclared_guardInterps hid, sigsFit_guardInterps hfit,
    interpsTyped_guardInterps hO hTW hmono hH hGT' hA' hit hC' hU hcl
      (guarded_of_check hO hTW hH hAg hTWF hok.guardedPure hit hU htot hd),
    fun vs h => inputSolution_interps (R := { R0 with interps := is }) (A' := A) hH hTW hGT' (fun _ _ h => h) (hty vs h)
      (hq vs h) h⟩

end Inox.BagInput
