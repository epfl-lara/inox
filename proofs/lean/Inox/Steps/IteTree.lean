/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Steps of `logic` on conditionals of any type

`SymbolOps.ifExpr` merges nested conditionals: `if c then t else (if c2 then t else e2)` becomes
`if (c || c2) then t else e2`, `if c then (if c2 then t else e) else e` becomes
`if (c && c2) then t else e`, and a conditional of a pure condition and equal branches its branch.
`Simplified.logicCheck` takes those steps only for branches of Boolean shape. `iteTree` takes them
for branches of any type: it reads the conditionals of both terms as trees whose leaves are the
other terms, and checks that wherever the atoms of the conditions have values under which the
facts are `true` and `t` picks a leaf, `t'` picks the same leaf.
-/

namespace Inox.Steps.IteTree

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The leaf of the tree of conditionals `e` that the values of the atoms `ρ` pick: `some none`
where a condition has no value, and `none` where `n` is not deep enough. -/
def pick (ρ : Expr → Option Bool) : Nat → Expr → Option (Option Expr)
  | 0, _ => none
  | n + 1, .IfExpr c a b =>
    match aeval ρ 1000 c with
    | some (some true) => pick ρ n a
    | some (some false) => pick ρ n b
    | some none => some none
    | none => none
  | _ + 1, e => some (some e)

/-- The atoms of the conditions of the tree of conditionals `e`, `n` deep. -/
def condAtoms : Nat → Expr → List Expr
  | n + 1, .IfExpr c a b => atoms 1000 c ++ condAtoms n a ++ condAtoms n b
  | _, _ => []

/-- `logic`: a conditional `t` that picks the same leaves as `t'` wherever the facts `Fs` are
`true`, of a value of any type. -/
def iteTree (Fs : List Expr) (t t' : Expr) : Bool :=
  match t with
  | .IfExpr _ _ _ =>
    let all := Fs.flatMap (atoms 1000) ++ condAtoms 100 t ++ condAtoms 100 t'
    let A := dedup all
    all.all (fun a => A.any fun b => exprEq 1000 b a) &&
    (assigns A.length).all fun vals =>
      let ρ := lookupAtom (A.zip vals)
      match pick ρ 100 t with
      | some (some l) =>
        Fs.all (fun f => (aeval ρ 1000 f).isSome) &&
          (!(Fs.all fun f => aeval ρ 1000 f == some (some true)) ||
            match pick ρ 100 t' with
            | some (some l') => exprEq 1000 l l'
            | _ => false)
      | some none => true
      | none => false
  | _ => false

/-- `iteTree` over the expressions among the facts. -/
def iteCheckAll (Fs : List Fact) (t t' : Expr) : Bool := iteTree (Fs.filterMap Fact.expr?) t t'

theorem pick_congr {ρ ρ' : Expr → Option Bool} :
    ∀ n e, (∀ a ∈ condAtoms n e, ρ a = ρ' a) → pick ρ n e = pick ρ' n e
  | 0, _, _ => rfl
  | n + 1, e, h => by
    cases e
    case IfExpr c a b =>
      simp only [condAtoms, List.mem_append] at h
      simp only [pick]
      rw [aeval_congr 1000 c fun x hx => h x (Or.inl (Or.inl hx)),
        pick_congr n a fun x hx => h x (Or.inl (Or.inr hx)),
        pick_congr n b fun x hx => h x (Or.inr hx)]
    all_goals rfl

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem pick_eval (fuel : Int) (env : Env) :
    ∀ n e l, pick (fun a => boolOf (fevalA As noGraph O P fuel env a)) n e = some (some l) →
      fevalA As noGraph O P fuel env e = fevalA As noGraph O P fuel env l
  | 0, _, _, h => by simp [pick] at h
  | n + 1, e, l, h => by
    cases e
    case IfExpr c a b =>
      simp only [pick] at h
      split at h
      · next hc =>
        have := ok_of_boolOf (aeval_sound fuel env _ _ _ hc)
        rw [← pick_eval fuel env n a l h]
        simp [fevalA, feval_boolA, this]
      · next hc =>
        have := ok_of_boolOf (aeval_sound fuel env _ _ _ hc)
        rw [← pick_eval fuel env n b l h]
        simp [fevalA, feval_boolA, this]
      · cases h
      · cases h
    all_goals (simp only [pick, Option.some.injEq] at h; rw [h])

/-- Where a tree of conditionals has a value, the values of the atoms in `env` pick a leaf, or
`n` is not deep enough. -/
theorem pick_ne_none (fuel : Int) (env : Env) {v : Value} :
    ∀ n e, fevalA As noGraph O P fuel env e = .Ok v →
      pick (fun a => boolOf (fevalA As noGraph O P fuel env a)) n e ≠ some none
  | 0, _, _ => by simp [pick]
  | n + 1, e, hv => by
    cases e
    case IfExpr c a b =>
      simp only [pick]
      simp only [fevalA, feval_boolA] at hv
      split
      · next hc =>
        have := ok_of_boolOf (aeval_sound fuel env _ _ _ hc)
        rw [this] at hv
        exact pick_ne_none fuel env n a hv
      · next hc =>
        have := ok_of_boolOf (aeval_sound fuel env _ _ _ hc)
        rw [this] at hv
        exact pick_ne_none fuel env n b hv
      · next hc =>
        have := aeval_sound fuel env _ _ _ hc
        exfalso
        split at hv
        · next b' hb =>
          revert hb this
          cases fevalA As noGraph O P fuel env c with
          | Ok w => cases w <;> simp [boolOf]
          | Stuck => simp
          | OutOfFuel => simp
        · cases hv
        · cases hv
      · simp
    all_goals simp [pick]

theorem iteCheckAll_refines {Gs : List Fact} {t t' : Expr}
    (h : iteCheckAll Gs t t' = true) : Refines (A := As) O P Gs t t' := by
  intro fuel env v hGs hv
  unfold iteCheckAll at h
  generalize hFs' : Gs.filterMap Fact.expr? = Fs at h
  have hFs : ∀ f ∈ Fs, fevalA As noGraph O P fuel env f = .Ok (.BoolV true) := by
    intro f hf
    rw [← hFs'] at hf
    obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp hf
    cases g with
    | holds e => cases he; exact hGs _ hg
    | _ => cases he
  unfold iteTree at h
  split at h
  · next c a b =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hall, hvals⟩ := h
    generalize hL : Fs.flatMap (atoms 1000) ++ condAtoms 100 (.IfExpr c a b) ++ condAtoms 100 t' = L
      at hall hvals
    generalize hA : dedup L = A at hall hvals
    let val := fun a => boolOf (fevalA As noGraph O P fuel env a)
    have hρ : ∀ a ∈ L, lookupAtom (A.zip (A.map val)) a = val a :=
      fun a ha => lookupAtom_zip (hall a ha)
    have hc := hvals (A.map val) (by have := mem_assigns (A.map val); rwa [List.length_map] at this)
    have ht : pick (lookupAtom (A.zip (A.map val))) 100 (.IfExpr c a b) =
        pick val 100 (.IfExpr c a b) :=
      pick_congr _ _ fun a ha => hρ a (by rw [← hL]; simp [ha])
    have ht' : pick (lookupAtom (A.zip (A.map val))) 100 t' = pick val 100 t' :=
      pick_congr _ _ fun a ha => hρ a (by rw [← hL]; simp [ha])
    have hf : ∀ f ∈ Fs, aeval (lookupAtom (A.zip (A.map val))) 1000 f = aeval val 1000 f := by
      intro f hf
      refine aeval_congr _ _ fun a ha => hρ a ?_
      rw [← hL]
      simp only [List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨f, hf, ha⟩)
    simp only [ht, ht'] at hc
    split at hc
    · next l hl =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
      obtain ⟨hsome, hc⟩ := hc
      rcases hc with hc | hc
      · exfalso
        obtain ⟨f, hfm, hne⟩ := List.all_eq_false.mp hc
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hsome f hfm)
        rw [hf f hfm] at hr
        have := aeval_sound fuel env _ _ _ hr
        rw [hFs f hfm] at this
        rw [hf f hfm, hr, ← this] at hne
        simp [boolOf] at hne
      · split at hc
        · next l' hl' =>
          rw [pick_eval fuel env 100 t' l' hl', ← exprEq_eq _ _ _ hc,
            ← pick_eval fuel env 100 _ l hl]
          exact hv
        · cases hc
    · next hn => exact absurd hn (pick_ne_none fuel env 100 _ hv)
    · cases hc
  · cases h

end

end Inox.Steps.IteTree
