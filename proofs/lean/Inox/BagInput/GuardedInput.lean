/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.CheckInput
import all Inox.Semantics

@[expose] public section

/-!
# Interpretations that check the refinements of their results

Where `guardCheck` holds of an uninterpreted function `f`, the encoded interpretation of `f` checks the
refinement of the result of the type of `f` in the encoded input (`guardedBody`), and the theorems of the
checker ask the interpretation of `f` in the input to check the refinement of its own type (`GuardsOk`).
`guardInterps` makes such interpretations of any: the body `c` of the interpretation, on parameters
renamed to fresh names, and then the check of the refinement on its result (`guardWrap`).

* `freshNames`: names that differ from each other and from those of a list;
* `guardInterps_ok`: the interpretations of `guardInterps` have the shape that `GuardsOk` asks for, where
  those that the lookup finds have as many parameters as the type of the function.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ## Fresh names -/

/-- A name of `k` characters. -/
def nameOfLen (k : Nat) : Id := "".pushn 'g' k

theorem nameOfLen_length (k : Nat) : (nameOfLen k).length = k := by
  simp [nameOfLen, String.length_pushn]

/-- The length of the longest name of `avoid`. -/
def maxLen (avoid : List Id) : Nat := (avoid.map String.length).foldr max 0

theorem length_le_maxLen : ∀ {avoid : List Id} {x : Id}, x ∈ avoid → x.length ≤ maxLen avoid
  | _ :: _, _, .head _ => by simp [maxLen]
  | a :: as, x, .tail _ h => by
    have := length_le_maxLen h
    simp only [maxLen, List.map_cons, List.foldr_cons] at this ⊢
    omega

/-- `n` names, of distinct lengths above those of the names of `avoid`. -/
def freshNames (avoid : List Id) (n : Nat) : List Id :=
  (List.range n).map fun i => nameOfLen (maxLen avoid + 1 + i)

/-- A name longer than those of `freshNames avoid n`. -/
def freshAfter (avoid : List Id) (n : Nat) : Id := nameOfLen (maxLen avoid + 1 + n)

theorem freshNames_length (avoid : List Id) (n : Nat) : (freshNames avoid n).length = n := by
  simp [freshNames]

theorem mem_freshNames {avoid : List Id} {n : Nat} {x : Id} (h : x ∈ freshNames avoid n) :
    ∃ i < n, x.length = maxLen avoid + 1 + i := by
  simp only [freshNames, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, nameOfLen_length _⟩

theorem freshNames_nodup (avoid : List Id) (n : Nat) : (freshNames avoid n).Nodup := by
  unfold freshNames
  refine List.Nodup.map_on (fun i _ j _ e => ?_) List.nodup_range
  have := congrArg String.length e
  rw [nameOfLen_length, nameOfLen_length] at this
  omega

theorem freshNames_not_mem {avoid : List Id} {n : Nat} {x : Id} (h : x ∈ freshNames avoid n) : x ∉ avoid :=
  fun hx => by
    obtain ⟨i, -, e⟩ := mem_freshNames h
    have := length_le_maxLen hx
    omega

theorem freshAfter_not_mem (avoid : List Id) (n : Nat) : freshAfter avoid n ∉ avoid := fun hx => by
  have := length_le_maxLen hx
  rw [freshAfter, nameOfLen_length] at this
  omega

theorem freshAfter_not_mem_names (avoid : List Id) (n : Nat) : freshAfter avoid n ∉ freshNames avoid n := fun hx => by
  obtain ⟨i, hi, e⟩ := mem_freshNames hx
  rw [freshAfter, nameOfLen_length] at e
  omega

/-! ## Guarded interpretations -/

/-- The interpretation `i`, where `guardCheck` holds of its function and it has as many parameters as the type of the
function in the encoded input `Re`, with parameters of fresh names, also apart from the free variables of its body, its body on the parameters of `i`, and then the
refinement of the result of the type of the function in the input `R0` (`resGuard`). -/
noncomputable def guardInterp (C : Coverage) (R0 Re : InputRead) : Interpretation → Interpretation
  | .Interpretation f tps qs pts r c =>
    match unintTyOf Re f with
    | some T' => match resTyOf T' with
      | .RefinementType y _ _ =>
        if tps.isEmpty && guardCheck C R0 Re f && qs.length == (refParams T').length then
          .Interpretation f tps (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) pts r
            (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
              (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f))
        else .Interpretation f tps qs pts r c
      | _ => .Interpretation f tps qs pts r c
    | none => .Interpretation f tps qs pts r c

/-- The guarded interpretations of `is`. -/
noncomputable def guardInterps (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : List Interpretation :=
  is.map (guardInterp C R0 Re)

/-- The function and the type arguments of an interpretation. -/
def interpKey : Interpretation → Id × List Ty
  | .Interpretation f tps _ _ _ _ => (f, tps)

theorem interpKey_guardInterp (C : Coverage) (R0 Re : InputRead) (i : Interpretation) :
    interpKey (guardInterp C R0 Re i) = interpKey i := by
  obtain ⟨f, tps, qs, pts, r, c⟩ := i
  simp only [guardInterp]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The lookup of an interpretation in a list mapped by a function that keeps the functions and the type arguments of
interpretations finds the image of the one that the lookup in the list finds. -/
theorem lookup_interpretation_map {g : Interpretation → Interpretation} (hg : ∀ i, interpKey (g i) = interpKey i)
    {f : Id} {tps : List Ty} : ∀ {is : List Interpretation} {j : Interpretation},
      lookup_interpretation (is.map g) f tps = .Ok j → ∃ i, lookup_interpretation is f tps = .Ok i ∧ j = g i
  | [], _, h => by simp [lookup_interpretation] at h
  | i :: is, j, h => by
    obtain ⟨f', tps', qs, pts, r, c⟩ := i
    have hk := hg (.Interpretation f' tps' qs pts r c)
    generalize e : g (.Interpretation f' tps' qs pts r c) = gi at hk
    obtain ⟨f'', tps'', qs'', pts'', r'', c''⟩ := gi
    simp only [interpKey, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [List.map_cons, e] at h
    simp only [lookup_interpretation] at h ⊢
    by_cases hc : f = f'' ∧ tps = tps''
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, dite_true, Result.Ok.injEq] at h ⊢
      exact ⟨_, rfl, h ▸ e.symm⟩
    · simp only [hc, dite_false] at h ⊢
      exact lookup_interpretation_map hg h

theorem guardInterp_of {C : Coverage} {R0 Re : InputRead} {f : Id} {qs : List Id} {pts : List Ty} {r : Ty} {c : Expr}
    {T' : Ty} (hT' : unintTyOf Re f = some T') {y : Id} {B' : Ty} {p' : Expr}
    (hr : resTyOf T' = .RefinementType y B' p') (hg : guardCheck C R0 Re f = true)
    (hl : qs.length = (refParams T').length) :
    guardInterp C R0 Re (.Interpretation f [] qs pts r c) =
      .Interpretation f [] (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) pts r
        (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
          (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f)) := by
  have hc : (([] : List Ty).isEmpty && guardCheck C R0 Re f && qs.length == (refParams T').length) = true := by
    simp [hg, hl]
  simp only [guardInterp, hT', hr, hc, ↓reduceIte]

/-- **The guarded interpretations check the refinements of the results that `GuardsOk` asks for**, where the
interpretations that the lookup finds of the functions that `guardCheck` accepts have as many parameters as the
types of these functions. -/
theorem guardInterps_ok {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}
    (hl : ∀ f T' qs pts r c, guardCheck C R0 Re f = true → unintTyOf Re f = some T' →
      lookup_interpretation is f [] = .Ok (.Interpretation f [] qs pts r c) → qs.length = (refParams T').length) :
    GuardsOk C { R0 with interps := guardInterps C R0 Re is } Re := by
  intro f hg T' y B' p' hT' hr qs pts r c hlk
  rw [guardCheck_interps_l] at hg
  obtain ⟨i, hi, e⟩ := lookup_interpretation_map (interpKey_guardInterp C R0 Re) hlk
  obtain ⟨f0, tps0, qs0, pts0, r0, c0⟩ := i
  have hk : interpKey (.Interpretation f0 tps0 qs0 pts0 r0 c0) = (f, []) := by
    rw [← interpKey_guardInterp C R0 Re, ← e]; rfl
  simp only [interpKey, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  have hl0 := hl f0 T' qs0 pts0 r0 c0 hg hT' hi
  rw [guardInterp_of hT' hr hg hl0, Interpretation.Interpretation.injEq] at e
  obtain ⟨-, -, rfl, -, -, rfl⟩ := e
  have hres : resGuard { R0 with interps := guardInterps C R0 Re is } f0 = resGuard R0 f0 := rfl
  rw [hres]
  refine ⟨qs0, freshAfter (qs0 ++ refParams T' ++ [y] ++ fvE c0) qs0.length, c0, rfl, freshNames_nodup _ _,
    (freshNames_length _ _).symm, by rw [freshNames_length, hl0], fun x hx hx' => ?_, fun x hx hx' => ?_, ?_, ?_⟩
  · exact freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  · exact freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  · exact freshAfter_not_mem_names _ _
  · exact fun hx => freshAfter_not_mem _ _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))

end Inox.BagInput
