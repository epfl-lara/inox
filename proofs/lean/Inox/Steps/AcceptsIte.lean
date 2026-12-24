/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.AcceptsLogic
import all Inox.Semantics

@[expose] public section

/-!
# The checks accept the merges of conditionals of any type

`IteTree.iteTree` reads conditionals as trees whose leaves are the other terms. `iteTree_complete`
says that it accepts every rewrite of a conditional that picks the same leaf wherever the facts
hold, in the logic without a depth, for trees less than 100 deep. `SymbolOps.ifExpr` (`ifC`) is
such a rewrite where no leaf is a Boolean literal, whatever the type of the branches.
-/

namespace Inox.Steps.AcceptsIte

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Accepts Inox.Steps.AcceptsLogic
open Inox.Steps.IteTree

/-- The leaf of the tree of conditionals `e` that the values of the atoms `ρ` pick, in the logic
without a depth: `some none` where a condition has no value. -/
def pickV (ρ : Expr → Option Bool) : Expr → Option (Option Expr)
  | .IfExpr c a b =>
    match av ρ c with
    | some true => pickV ρ a
    | some false => pickV ρ b
    | none => some none
  | e => some (some e)

/-- The depth of a tree of conditionals, with those of its conditions. -/
def tdepth : Expr → Nat
  | .IfExpr c a b => max (depth c) (max (tdepth a) (tdepth b)) + 1
  | _ => 0

theorem pickV_ne_none (ρ : Expr → Option Bool) (e : Expr) : pickV ρ e ≠ none := by
  fun_induction pickV ρ e <;> simp_all

theorem pick_depth (ρ : Expr → Option Bool) :
    ∀ n e, n ≤ 100 → tdepth e < n → IteTree.pick ρ n e = pickV ρ e
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hn, h => by
    cases e
    case IfExpr c a b =>
      simp only [tdepth] at h
      simp only [IteTree.pick, pickV]
      rw [aeval_depth ρ c 1000 (by omega), pick_depth ρ n a (by omega) (by omega), pick_depth ρ n b (by omega) (by omega)]
      cases av ρ c with
      | none => rfl
      | some b => cases b <;> rfl
    all_goals rfl

theorem condAtoms_covers {l : List Expr} {a : Expr} (h : a ∈ l) :
    (dedup l).any (fun b => exprEq 1000 b a) = true :=
  dedup_covers l [] a h

/-- `iteTree` accepts every rewrite of a conditional that picks the same leaf wherever the facts
hold, in the logic without a depth, for trees less than 100 deep and facts less than 1000. -/
theorem iteTree_complete {Fs : List Expr} {c a b t' : Expr} (hd : tdepth (.IfExpr c a b) < 100)
    (hd' : tdepth t' < 100) (hdF : ∀ f ∈ Fs, depth f < 1000)
    (hsem : ∀ ρ l, pickV ρ (.IfExpr c a b) = some (some l) → (∀ f ∈ Fs, av ρ f = some true) →
      pickV ρ t' = some (some l)) :
    iteTree Fs (.IfExpr c a b) t' = true := by
  unfold iteTree
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun x hx => condAtoms_covers hx, fun vals _ => ?_⟩
  generalize lookupAtom _ = ρ
  rw [pick_depth ρ 100 _ (le_refl _) hd]
  cases hv : pickV ρ (.IfExpr c a b) with
  | none => exact absurd hv (pickV_ne_none ρ _)
  | some r =>
    cases r with
    | none => rfl
    | some l =>
      simp only [pick_depth ρ 100 t' (le_refl _) hd']
      have hF : ∀ f ∈ Fs, aeval ρ 1000 f = some (av ρ f) :=
        fun f hf => aeval_depth ρ f 1000 (hdF f hf)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
        Option.isSome_iff_exists]
      refine ⟨fun f hf => ⟨_, hF f hf⟩, ?_⟩
      by_cases hall : ∀ f ∈ Fs, av ρ f = some true
      · right
        rw [hsem ρ l hv hall]
        exact exprEq_self l
      · left
        simp only [not_forall] at hall
        obtain ⟨f, hf, hne⟩ := hall
        exact List.all_eq_false.mpr ⟨f, hf, by simp [hF f hf, hne]⟩

/-! ## `SymbolOps.ifExpr` on branches of any type -/

/-- No leaf of the tree of conditionals `e` is a Boolean literal. -/
def noLit : Expr → Bool
  | .IfExpr _ a b => noLit a && noLit b
  | .BooleanLiteral _ => false
  | _ => true

section
variable (ρ : Expr → Option Bool)

theorem noLit_ne {e : Expr} (h : noLit e = true) (b : Bool) : e ≠ .BooleanLiteral b := by
  rintro rfl; simp [noLit] at h

theorem pickV_if_and (c c2 a e : Expr) :
    pickV ρ (.IfExpr (andC [c, c2]) a e) = pickV ρ (.IfExpr c (.IfExpr c2 a e) e) := by
  simp only [pickV, av_andC, avAnd]
  cases av ρ c with
  | none => rfl
  | some b =>
    cases b
    · rfl
    · cases av ρ c2 with
      | none => rfl
      | some b2 => cases b2 <;> rfl

theorem pickV_if_or (c c2 t e2 : Expr) :
    pickV ρ (.IfExpr (orC [c, c2]) t e2) = pickV ρ (.IfExpr c t (.IfExpr c2 t e2)) := by
  simp only [pickV, av_orC, avOr]
  cases av ρ c with
  | none => rfl
  | some b =>
    cases b
    · cases av ρ c2 with
      | none => rfl
      | some b2 => cases b2 <;> rfl
    · rfl

theorem pickV_ifLit {c t e : Expr} (ht : noLit t = true) (he : noLit e = true) :
    pickV ρ (ifLit c t e) = pickV ρ (.IfExpr c t e) := by
  have h1 := noLit_ne ht
  have h2 := noLit_ne he
  unfold ifLit
  split <;> simp_all
  split
  · simp [pickV, av]
  · simp [pickV, av]
  · rfl

theorem pickV_ifC (pur : Expr → Bool) : ∀ (n : Nat) (c t e : Expr) (l : Expr),
    noLit t = true → noLit e = true → pickV ρ (.IfExpr c t e) = some (some l) →
      pickV ρ (ifC pur n c t e) = some (some l)
  | 0, _, _, _, _, _, _, h => h
  | n + 1, c, t, e, l, ht, he, h => by
    unfold ifC
    split
    · next hp =>
      simp only [Bool.and_eq_true] at hp
      rw [Inox.exprBeq_eq _ _ hp.2] at h
      simp only [pickV] at h
      split at h <;> simp_all
    · rename_i hnp
      clear hnp
      have hsecond : ∀ r, (match e with
          | .IfExpr c2 t' e2 => if exprBeq t' t then some (ifC pur n (orC [c, c2]) t e2) else none
          | _ => none) = some r → pickV ρ r = some (some l) := by
        intro r hr
        cases e
        case IfExpr c2 t' e2 =>
          simp only at hr
          split at hr
          · next ht' =>
            cases hr
            rw [Inox.exprBeq_eq _ _ ht', ← pickV_if_or] at h
            simp only [noLit, Bool.and_eq_true] at he
            exact pickV_ifC pur n _ t e2 l ht he.2 h
          · cases hr
        all_goals simp at hr
      have hdef : ∀ o : Option Expr, (∀ r, o = some r → pickV ρ r = some (some l)) →
          pickV ρ (o.getD (ifLit c t e)) = some (some l) := by
        intro o ho
        cases o with
        | none => rw [Option.getD_none, pickV_ifLit ρ ht he]; exact h
        | some r => exact ho r rfl
      cases t
      case IfExpr c2 thenn e' =>
        simp only
        split
        · next he' =>
          rw [Inox.exprBeq_eq _ _ he', ← pickV_if_and] at h
          simp only [noLit, Bool.and_eq_true] at ht
          exact pickV_ifC pur n _ thenn e l ht.1 he h
        · exact hdef _ hsecond
      all_goals exact hdef _ hsecond

end

/-- L14: a conditional becomes `SymbolOps.ifExpr` of its condition and branches, of any type,
where no leaf of the branches is a Boolean literal, for trees less than 100 deep. -/
theorem logic_if_any (cs : List Constructor) (ss : List ADTSort) {Fs : List Fact}
    (pur : Expr → Bool) (n : Nat) (c t e : Expr) (ht : noLit t = true) (he : noLit e = true)
    (hd : tdepth (.IfExpr c t e) < 100) (hd' : tdepth (ifC pur n c t e) < 100)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) :
    rootCheck cs ss "logic" Fs (.IfExpr c t e) (ifC pur n c t e) = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨IteTree.iteCheckAll, fun _ _ h => IteTree.iteCheckAll_refines h⟩)
    (by simp [table])
    (iteTree_complete hd hd' hdF fun ρ l h _ => pickV_ifC ρ pur n c t e l ht he h))

end Inox.Steps.AcceptsIte
