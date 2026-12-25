/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CmpGround
public import Inox.CmpTypes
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
# The type parameters that the checks of a body read

Where a body passes `cmpE` at a substitution `σ`, the image under `σ` of each type parameter `x` that a
check of the body reads passes that check. `cmpF` at a map that rejects the types where the check reads
`x` (`gC`, `gE`, `gFo`) decides at `[]` whether a check of the body reads `x`: where it fails, the image
of `x` passes the check (`cmp_checked`, `eq_checked`, `fo_checked`).

The other way, `cmpF` at maps that keep the types whose type parameters satisfy given predicates (`kMaps`)
gives `cmpE` at a substitution where the images of these pass the checks (`chkTo_kMaps`).
-/

namespace Inox.TypeOfSubst

open Inox.Semantics Inox.Encoded Inox.BagInput

/-- A type that no check accepts. -/
def badT : Ty := .FunctionType [] .UnitType

/-- Rejects the types where `comparable_type` reads `x`. -/
def gC (x : Id) : CMaps :=
  ⟨fun t => if relC x t then badT else .IntegerType, fun _ => .IntegerType, fun _ => .IntegerType,
    fun _ => .IntegerType⟩

/-- Rejects the types where `eq_type` reads `x`, in elements of bags and fields of constructors. -/
def gE (ss : List ADTSort) (x : Id) : CMaps :=
  ⟨fun _ => .IntegerType, fun t => if relE ss x t then badT else .IntegerType, fun _ => .IntegerType,
    fun t => if relE ss x t then badT else .IntegerType⟩

/-- Rejects the types where `fo_type` reads `x`. -/
def gFo (x : Id) : CMaps :=
  ⟨fun _ => .IntegerType, fun _ => .IntegerType, fun t => if relF x t then badT else .IntegerType,
    fun _ => .IntegerType⟩

/-- Keeps the types whose type parameters satisfy `p`, erased, and rejects the others. -/
def keepIn (p : Id → Bool) (t : Ty) : Ty := if tpsP p (erase t) then erase t else badT

/-- `keepIn` for each kind of check. -/
def kMaps (pc pe pf : Id → Bool) : CMaps := ⟨keepIn pc, keepIn pe, keepIn pf, keepIn pe⟩

theorem bag_elem_eq (P : Program) (t : Ty) :
    bag_elem_type P t = eq_type (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true t := by
  cases P; rfl

theorem eq_types_int (ss : List ADTSort) (es : List Id) : ∀ fs : List Ty,
    eq_types ss es true (fs.map fun _ => .IntegerType) = true
  | [] => rfl
  | _ :: fs => by simp only [List.map_cons, eq_types, eq_type, Bool.true_and]; exact eq_types_int ss es fs

section
variable {P : Program} {gt : List Inst} {s ctx : List Param} {e : Expr} {σ : List Param} {x : Id}

/-- **Where a check of comparisons reads `x`, the image of `x` compares.** -/
theorem cmp_checked (hb : cmpE P gt s σ ctx e = true) (hx : cmpF P gt s (gC x) ctx e = false) :
    comparable_type (progCmp P) (sty σ (.TypeParameter x)) = true := by
  by_contra hn
  have hC : ChkFrom P σ (gC x) := {
    cmp := fun t h => by
      cases hr : relC x t
      · simp [gC, hr, comparable_type]
      · exact absurd (sty_cmp t h hr) hn
    bag := fun _ _ => by simp [gC, bag_elem_eq, eq_type]
    fo := fun _ _ => by simp [gC, fo_type]
    eqs := fun fs _ => eq_types_int _ _ fs }
  rw [cmpE_cmpF hC e ctx hb] at hx; cases hx

theorem eq_types_gE {hn : ¬ eq_type (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true
      (sty σ (.TypeParameter x)) = true} : ∀ fs : List Ty,
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (sty σ)) = true →
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true
      (fs.map (gE (program_sorts P) x).e) = true
  | [], _ => rfl
  | t :: fs, h => by
    simp only [List.map_cons, eq_types, Bool.and_eq_true] at h ⊢
    refine ⟨?_, eq_types_gE (hn := hn) fs h.2⟩
    cases hr : relE (program_sorts P) x t
    · simp [gE, hr, eq_type]
    · exact absurd (sty_eq t h.1 hr) hn

/-- **Where a check of equalities reads `x`, the image of `x` has an equality.** -/
theorem eq_checked (hb : cmpE P gt s σ ctx e = true)
    (hx : cmpF P gt s (gE (program_sorts P) x) ctx e = false) :
    eq_type (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (sty σ (.TypeParameter x)) =
      true := by
  by_contra hn
  have hC : ChkFrom P σ (gE (program_sorts P) x) := {
    cmp := fun _ _ => by simp [gE, comparable_type]
    bag := fun t h => by
      rw [bag_elem_eq] at h ⊢
      cases hr : relE (program_sorts P) x t
      · simp [gE, hr, eq_type]
      · exact absurd (sty_eq t h hr) hn
    fo := fun _ _ => by simp [gE, fo_type]
    eqs := eq_types_gE (hn := hn) }
  rw [cmpE_cmpF hC e ctx hb] at hx; cases hx

/-- **Where a check of first-order keys reads `x`, the image of `x` is first-order.** -/
theorem fo_checked (hb : cmpE P gt s σ ctx e = true) (hx : cmpF P gt s (gFo x) ctx e = false) :
    fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (sty σ (.TypeParameter x)) = true := by
  by_contra hn
  have hC : ChkFrom P σ (gFo x) := {
    cmp := fun _ _ => by simp [gFo, comparable_type]
    bag := fun _ _ => by simp [gFo, bag_elem_eq, eq_type]
    fo := fun t h => by
      cases hr : relF x t
      · simp [gFo, hr, fo_type]
      · exact absurd (sty_fo t h hr) hn
    eqs := fun fs _ => eq_types_int _ _ fs }
  rw [cmpE_cmpF hC e ctx hb] at hx; cases hx

end

section
variable {P : Program} {σ : List Param} {pc pe pf : Id → Bool}

theorem keepIn_cases (p : Id → Bool) (t : Ty) :
    (tpsP p (erase t) = true ∧ keepIn p t = erase t) ∨ keepIn p t = badT := by
  unfold keepIn
  by_cases h : tpsP p (erase t) = true
  · left; simp [h]
  · right; simp [h]

theorem eq_types_keep
    (he : ∀ y, pe y = true → eq_type (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true
      (sty σ (.TypeParameter y)) = true) : ∀ fs : List Ty,
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (keepIn pe)) = true →
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (sty σ)) = true
  | [], _ => rfl
  | t :: fs, h => by
    simp only [List.map_cons, eq_types, Bool.and_eq_true] at h ⊢
    refine ⟨?_, eq_types_keep he fs h.2⟩
    rcases keepIn_cases pe t with ⟨hk, e⟩ | e <;> rw [e] at h
    · rw [← sty_erase]; exact eq_sty he _ h.1 hk
    · simp [badT, eq_type] at h

/-- **`cmpF` at the maps that keep the types whose type parameters satisfy `pc`, `pe`, `pf` gives `cmpE`
at `σ`**, where the images of these pass the checks. -/
theorem chkTo_kMaps
    (hc : ∀ y, pc y = true → comparable_type (progCmp P) (sty σ (.TypeParameter y)) = true)
    (he : ∀ y, pe y = true → eq_type (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true
      (sty σ (.TypeParameter y)) = true)
    (hf : ∀ y, pf y = true → fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P))
      (sty σ (.TypeParameter y)) = true) :
    ChkTo P (kMaps pc pe pf) σ where
  cmp t h := by
    simp only [kMaps] at h
    rcases keepIn_cases pc t with ⟨hk, e⟩ | e <;> rw [e] at h
    · rw [← sty_erase]; exact cmp_sty hc _ h hk
    · simp [badT, comparable_type] at h
  bag t h := by
    simp only [kMaps] at h
    rw [bag_elem_eq] at h ⊢
    rcases keepIn_cases pe t with ⟨hk, e⟩ | e <;> rw [e] at h
    · rw [← sty_erase]; exact eq_sty he _ h hk
    · simp [badT, eq_type] at h
  fo t h := by
    simp only [kMaps] at h
    rcases keepIn_cases pf t with ⟨hk, e⟩ | e <;> rw [e] at h
    · rw [← sty_erase]; exact fo_sty hf _ h hk
    · simp [badT, fo_type] at h
  eqs := eq_types_keep he

end

end Inox.TypeOfSubst
