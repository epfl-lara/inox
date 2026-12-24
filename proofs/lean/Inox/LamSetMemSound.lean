/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamSetMem
import all Inox.FEval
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
# Soundness of the check of the membership of a lambda in a set of lambdas

Where `lamSetMemCheck` holds, the input has no solution (`no_input_solution_lamSetMem`): the set
evaluates to the closures of its lambdas (`feval_lamSet`), the membership of the lambda holds as
`ext_member` of their closures where the oracle's answers to their extensional equalities are
determined, and the outcomes of the bodies determine these answers (`det_ext_same`,
`det_ext_differ`), which make the constraint false.
-/

namespace Inox.LamInput
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- The closure, in what it captures of the environment of the bindings `bs`, of a lambda of one
integer parameter. -/
def intClo (bs : List Binding) (p : Id × Expr) : Value :=
  .ClosureV [.Param p.1 .IntegerType] p.2 (capture (.Env [] bs) (.Lambda [.Param p.1 .IntegerType] p.2))

theorem lamSet_spec_some {A G O P n bs} {ls : List (Id × Expr)} :
    ∀ {s : Expr}, lamSet s = some ls → ∃ base, fevalA A G O P n (.Env [] bs) s =
      .Ok (.SetV base (ls.map (intClo bs))) := by
  induction ls with
  | nil =>
    intro s h
    unfold lamSet at h
    split at h
    · rename_i t
      refine ⟨O.resolve (env_types (.Env [] bs)) t, ?_⟩
      rw [fevalA]
      simp [feval_listA, set_insert_all]
    · simp at h
    · cases h
  | cons p ls ih =>
    intro s h
    unfold lamSet at h
    split at h
    · simp at h
    · rename_i s' x b
      simp only [Option.map_eq_some_iff, List.cons.injEq] at h
      obtain ⟨ls', hs, rfl, rfl⟩ := h
      obtain ⟨base, hb⟩ := ih hs
      refine ⟨base, ?_⟩
      rw [fevalA, feval_setA, hb]
      simp [fevalA, set_insert, contains_function, set_elems, set_with, intClo]
    · cases h

theorem ext_member_of_mem {O : Oracle} {P : Program} {xs : List Value} {a x : Value}
    (hx : x ∈ xs) (h : O.ext_equal P a x = true) : ext_member O P xs a = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [ext_member]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · simp [ih hx]

theorem ext_member_of_all {O : Oracle} {P : Program} {xs : List Value} {a : Value}
    (h : ∀ x ∈ xs, O.ext_equal P a x = false) : ext_member O P xs a = false := by
  induction xs with
  | nil => rw [ext_member]
  | cons y ys ih =>
    rw [ext_member]
    simp [h y (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Where it is determined, the truth of the membership of a lambda in a set of lambdas is
`ext_member` of their closures. -/
theorem ftruth_lamSet {A G O P n bs} {x : Id} {b s : Expr} {ls : List (Id × Expr)}
    (hs : lamSet s = some ls) {r : Bool}
    (h : ftruthA A G O P n (.Env [] bs) (.ExtElementOfSet (.Lambda [.Param x .IntegerType] b) s) =
      .Ok r) :
    ext_member O P (ls.map (intClo bs)) (intClo bs (x, b)) = r := by
  obtain ⟨base, hb⟩ := lamSet_spec_some hs (A := A) (G := G) (O := O) (P := P) (n := n) (bs := bs)
  have hl : fevalA A G O P n (.Env [] bs) (.Lambda [.Param x .IntegerType] b) =
      .Ok (intClo bs (x, b)) := by rw [fevalA]; rfl
  rw [ftruthA, hl, hb] at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h

section
variable {O : Oracle}

/-- The input has no solution: where `lamSetMemCheck` holds, the oracle's answers to the
extensional equalities of the lambda and the elements of the set are determined and make the
constraint false. -/
theorem no_input_solution_lamSetMem (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (h : lamSetMemCheck R = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  unfold lamSetMemCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hext, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i q hq
  split at h
  case h_2 => cases h
  rename_i neg x b ls he
  obtain ⟨_, bs, _, hs⟩ := hsol
  obtain ⟨n, hn⟩ := hs q (by rw [hq]; exact List.mem_singleton_self _)
  -- the outcomes of the bodies that `lamCmp` compares determine the extensional equality
  have hcmp : ∀ p ∈ ls, ∀ β, lamCmp R x b p.1 p.2 = some β →
      O.ext_equal R.program (intClo bs (x, b)) (intClo bs p) = β := by
    intro p _ β hp
    unfold lamCmp at hp
    split at hp
    case h_2 => cases hp
    rename_i D1 D2 h1 h2
    split at hp
    · rename_i hD
      cases hp
      subst hD
      simp only [intClo, capture]
      exact (det_ext_same hO hEC hext .IntV (fun a b => det_ext_int hO a b) _ _
        (appOut_int hO h1 _) (appOut_int hO h2 _) fun _ => rfl)
    · split at hp
      · cases hp
        rename_i hi
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hi
        simp only [intClo, capture]
        exact (det_ext_differ hO hEC .IntV (fun a b => det_ext_int hO a b) _ _
          (appOut_int hO h1 _) (appOut_int hO h2 _) (gOut_differ hi))
      · cases hp
  unfold memLams at he
  split at he
  · -- that the lambda isn't a member: an element is equal to it
    rename_i x' b' s
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
    obtain ⟨ls', hs', rfl, rfl, rfl, rfl⟩ := he
    simp only [ite_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨p, hp, hpc⟩ := h
    rw [ftruthA] at hn
    split at hn
    · rename_i r hr
      have hm := ftruth_lamSet hs' hr
      rw [ext_member_of_mem (List.mem_map_of_mem hp) (hcmp p hp true hpc)] at hm
      subst hm
      cases hn
    · cases hn
    · cases hn
  · -- that the lambda is a member: every element differs from it
    rename_i x' b' s
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
    obtain ⟨ls', hs', rfl, rfl, rfl, rfl⟩ := he
    simp only [Bool.false_eq_true, ite_false, List.all_eq_true, beq_iff_eq] at h
    have hm := ftruth_lamSet hs' hn
    rw [ext_member_of_all] at hm
    · cases hm
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact hcmp p hp false (h p hp)
  · cases he

end

end Inox.LamInput
