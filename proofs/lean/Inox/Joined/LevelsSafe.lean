/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerCheck
public import Inox.Joined.PartsNoAsm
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
# The levels assume nothing

The parts of the levels refuse propositions and uninterpreted calls, and their calls are to
functions of the levels, whose bodies are of the parts of their levels: the functions of the levels
are safe, and so are the bodies of the lambdas of the levels (`lam_noAsm`).
-/

namespace Inox.Joined
open Inox.Semantics

section
variable (P : Program)

/-- The names of the functions of the levels `L`, with the safe names of the program, and the
constructors whose invariants are functions of those. -/
noncomputable def lvSafe (L : List (List Id)) : Safe :=
  ⟨fun g => L.flatten.contains g || (safeAll P).fn g, (safeAll P).it,
    fun c => (match ctorInv P c with
      | some g => L.flatten.contains g || (safeAll P).fn g
      | none => true) || (safeAll P).ct c⟩
end

variable {P : Program} {GT : List (Id × List Ty × List Ty × Ty)}

theorem le_lvSafe (L : List (List Id)) : (safeAll P).Le (lvSafe P L) where
  fn x h := by simp [lvSafe, h]
  it _ h := h
  ct x h := by simp [lvSafe, h]

/-- The parts below a level of the rest `L`. -/
def belowOf (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) :
    List (List Id) → Option (List (Id × Ty) → Parts)
  | [] => none
  | L => some (levelFns.partsAt P GT L)

theorem partsAt_cons (S : List Id) : ∀ L : List (List Id),
    levelFns.partsAt P GT (S :: L) = mkParts P GT S (belowOf P GT L)
  | [] => rfl
  | _ :: _ => rfl

theorem partsAt_nil : levelFns.partsAt P GT [] = mkParts P GT [] none := rfl

/-- Expressions of the parts of a level of safe functions, whose lambdas have bodies of safe
parts, assume nothing. -/
theorem mkParts_noAsm {Lb : List (List Id)} {S : List Id}
    {below : Option (List (Id × Ty) → Parts)} (hS : ∀ g ∈ S, g ∈ Lb.flatten)
    (hb : ∀ Q, below = some Q → ∀ σ Γ e, partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
      noAsm (lvSafe P Lb) e = true)
    {σ : List (Id × Ty)} {tc : List (Id × Ty) → Expr → Option Ty} {Γ : List (Id × Ty)} {e : Expr}
    (h : partsOk (mkParts P GT S below σ) tc Γ e = true) : noAsm (lvSafe P Lb) e = true := by
  refine partsOk_noAsm rfl rfl (fun g hg => ?_) (fun c hc => ?_) (fun Γ ps b hl => ?_) h
  · have := hS g (by simpa [mkParts] using hg)
    simp only [lvSafe, Bool.or_eq_true]
    exact .inl (List.contains_iff_mem.mpr this)
  · simp only [mkParts] at hc
    simp only [lvSafe, Bool.or_eq_true]
    refine .inl ?_
    split at hc
    · next g hg =>
      simp only [hg, Bool.or_eq_true, List.contains_iff_mem]
      exact .inl (hS g (by simpa using hc))
    · next hg => simp only [hg]
  · simp only [mkParts] at hl
    split at hl
    · cases hl
    · next Q =>
      split at hl
      · simp only [Bool.and_eq_true] at hl
        exact hb Q rfl σ _ b hl.1.2
      · cases hl

/-- Expressions of the parts of levels of safe functions assume nothing. -/
theorem partsAt_noAsm {Lb : List (List Id)} :
    ∀ (L : List (List Id)), (∀ S ∈ L, ∀ g ∈ S, g ∈ Lb.flatten) →
    ∀ σ {tc : List (Id × Ty) → Expr → Option Ty} Γ e,
      partsOk (levelFns.partsAt P GT L σ) tc Γ e = true → noAsm (lvSafe P Lb) e = true
  | [], _, σ, tc, Γ, e, h => by
    rw [partsAt_nil] at h
    exact mkParts_noAsm (by simp) (by simp) h
  | S :: L, hL, σ, tc, Γ, e, h => by
    rw [partsAt_cons] at h
    refine mkParts_noAsm (fun g hg => hL S (.head _) g hg) (fun Q hQ σ Γ e h => ?_) h
    cases L with
    | nil => cases hQ
    | cons S' L' =>
      simp only [belowOf, Option.some.injEq] at hQ
      subst hQ
      exact partsAt_noAsm (S' :: L') (fun S hS => hL S (.tail _ hS)) σ Γ e h

/-- The functions of `callsFix` have bodies of the parts that they give, and are of the names
that it starts from. -/
theorem callsFix_mem (below : Option (List (Id × Ty) → Parts)) : ∀ (n : Nat) (S : List Id),
    ∀ g ∈ callsFix P GT below n S,
      bodiesOk P GT (mkParts P GT (callsFix P GT below n S) below) g = true ∧ g ∈ S
  | 0, S, g, h => by simp [callsFix] at h
  | n + 1, S, g, h => by
    by_cases hall : S.all (bodiesOk P GT (mkParts P GT S below)) = true
    · have e : callsFix P GT below (n + 1) S = S := by simp [callsFix, hall]
      rw [e] at h ⊢
      exact ⟨List.all_eq_true.mp hall g h, h⟩
    · have e : callsFix P GT below (n + 1) S =
          callsFix P GT below n (S.filter (bodiesOk P GT (mkParts P GT S below))) := by
        simp [callsFix, hall]
      rw [e] at h ⊢
      obtain ⟨hb, hm⟩ := callsFix_mem below n _ g h
      exact ⟨hb, (List.mem_filter.mp hm).1⟩

/-- Each level has bodies of its parts, above the parts of the levels below it. -/
def LvOk (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) : List (List Id) → Prop
  | [] => True
  | S :: L => (∀ g ∈ S, bodiesOk P GT (mkParts P GT S (belowOf P GT L)) g = true ∧
      g ∈ GT.map (·.1)) ∧ LvOk P GT L

theorem lvOk_levelFns : ∀ k, LvOk P GT (levelFns P GT k)
  | 0 => by
    simp only [levelFns, LvOk, and_true]
    exact fun g hg => callsFix_mem none _ _ g hg
  | k + 1 => by
    simp only [levelFns, LvOk]
    refine ⟨fun g hg => ?_, lvOk_levelFns k⟩
    have hne : levelFns P GT k ≠ [] := by cases k <;> simp [levelFns]
    have hb : belowOf P GT (levelFns P GT k) = some (levelFns.partsAt P GT (levelFns P GT k)) := by
      cases h : levelFns P GT k with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    rw [hb]
    exact callsFix_mem _ _ _ g hg

/-- The functions of levels have bodies that assume nothing. -/
theorem lv_body_noAsm {Lb : List (List Id)} :
    ∀ (L : List (List Id)), LvOk P GT L → (∀ S ∈ L, ∀ g ∈ S, g ∈ Lb.flatten) →
    ∀ g ∈ L.flatten, ∀ {g' tps ps pts r b}, lookup_fun (progFuns P) g = .Ok (.FunDef g' tps ps pts r b) →
      noAsm (lvSafe P Lb) b = true
  | [], _, _, g, hg, _, _, _, _, _, _, _ => by simp at hg
  | S :: L, hL, hsub, g, hg, g', tps, ps, pts, r, b, hf => by
    simp only [List.flatten_cons, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨hbo, hm⟩ := hL.1 g hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      have := List.all_eq_true.mp hbo q hq
      simp only [bne_self_eq_false, Bool.false_or, hf] at this
      rw [← partsAt_cons] at this
      exact partsAt_noAsm (S :: L) hsub _ _ _ this
    · exact lv_body_noAsm L hL.2 (fun S' hS' => hsub S' (.tail _ hS')) g hg hf

/-- The functions of the levels are safe. -/
theorem safeIn_lvSafe (k : Nat) :
    SafeIn (lvSafe P (levelFns P GT k)) P := by
  have hle := le_lvSafe (P := P) (levelFns P GT k)
  have hA := safeIn_safeAll P
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  simp only [SafeIn, safeOk, Bool.and_eq_true, List.all_eq_true] at hA ⊢
  refine ⟨⟨fun fd hfd => ?_, fun i hi => ?_⟩, fun c hc => ?_⟩
  · obtain ⟨f, _, _, _, _, _⟩ := fd
    have h1 := hA.1.1 _ hfd
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1 ⊢
    cases hf : (lvSafe (.Program fs cs ss is eqs ft) (levelFns (.Program fs cs ss is eqs ft) GT k)).fn f
    · exact .inl rfl
    refine .inr ?_
    simp only [lvSafe, Bool.or_eq_true, List.contains_iff_mem] at hf
    rcases hf with hf | hf
    · split
      · next hl => exact lv_body_noAsm _ (lvOk_levelFns k) (fun _ hS _ hg =>
          List.mem_flatten.mpr ⟨_, hS, hg⟩) f hf hl
      · rfl
    · replace h1 := h1.resolve_left (by simp [hf])
      split at h1
      · exact noAsm_mono hle h1
      · rfl
  · obtain ⟨f, _, _, b⟩ := i
    have h1 := hA.1.2 _ hi
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1 ⊢
    exact h1.imp id (noAsm_mono hle)
  · obtain ⟨c, s, _⟩ := c
    have h1 := hA.2 _ hc
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1 ⊢
    cases hct : (lvSafe (.Program fs cs ss is eqs ft) (levelFns (.Program fs cs ss is eqs ft) GT k)).ct c
    · exact .inl rfl
    refine .inr ?_
    simp only [lvSafe, Bool.or_eq_true] at hct
    rcases hct with hct | hct
    · split
      · next d s' fl hl =>
        unfold Semantics.invOk
        split
        · next i' x tps i eq hs =>
          have hci : ctorInv (.Program fs cs ss is eqs ft) c = some i := by
            simp only [ctorInv, hl, hs]
          rw [hci] at hct
          simpa only [lvSafe, Bool.or_eq_true] using hct
        · rfl
      · rfl
    · replace h1 := h1.resolve_left (by simp [hct])
      split at h1
      · exact Semantics.invOk_mono hle h1
      · rfl

/-- The bodies of the lambdas of the levels assume nothing. -/
theorem lam_noAsm {k : Nat} {σ Γ : List (Id × Ty)}
    {ps : List Param} {b : Expr} (h : (levelParts P GT k σ).lam Γ ps b = true) :
    noAsm (safeAll P) b = true := by
  have hS := le_safeAll (safeIn_lvSafe (P := P) (GT := GT) k)
  refine noAsm_mono hS ?_
  unfold levelParts at h
  cases hL : levelFns P GT k with
  | nil => cases k <;> simp [levelFns] at hL
  | cons S L =>
    rw [hL, partsAt_cons] at h
    simp only [mkParts] at h
    split at h
    · cases h
    · next Q hQ =>
      split at h
      · simp only [Bool.and_eq_true] at h
        cases L with
        | nil => cases hQ
        | cons S' L' =>
          simp only [belowOf, Option.some.injEq] at hQ
          subst hQ
          rw [← hL]
          exact partsAt_noAsm _ (fun S hS g hg => by
            rw [hL]; exact List.mem_flatten.mpr ⟨S, .tail _ hS, hg⟩) _ _ _ h.1.2
      · cases h

end Inox.Joined
