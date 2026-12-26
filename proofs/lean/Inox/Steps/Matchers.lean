/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `matchers`

A set of elements is its elements inserted one after the other in the empty set: Inox's
simplifier makes `(set.add (… (set.add {} e₁) …) eₙ)` of `{e₁, …, eₙ}` (`matchSet`), for the
instantiation of quantifiers. Both evaluate the elements in order, and insert their values in
order into the empty set of the same type (`setAdds_eval`). A certificate prints a set of
elements as these insertions, a map of pairs as its updates of the map that is its default
everywhere, and a bag of pairs as the unions of the empty bag with their singletons where no later
key is equal (`bagUnions` of Inox), which is how the simplifier writes them: such a step reads as
the term it rewrites (`matchSame`).
-/

namespace Inox.Steps.Matchers

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- `s` with the elements `es` inserted in order. -/
def setAdds (s : Expr) : List Expr → Expr
  | [] => s
  | e :: es => setAdds (.SetAdd s e) es

/-- `matchers` on a set: a set of elements is their insertions in the empty set. -/
def matchSet (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .FiniteSet es base => exprEq 1000 (setAdds (.FiniteSet [] base) es) t'
  | _ => false

/-- `matchers` as a certificate prints it, where the term reads as what it is rewritten into. -/
def matchSame (_ : List Fact) (t t' : Expr) : Bool := exprEq 1000 t t'

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem matchSame_refines {Fs : List Fact} {t t' : Expr} (h : matchSame Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  unfold matchSame at h
  rw [← exprEq_eq _ _ _ h]
  exact refines_refl

/-- Inserting the elements one after the other inserts their values in order. -/
theorem setAdds_eval {fuel : Int} {env : Env} {T : Ty} : ∀ (es : List Expr) (s : Expr)
    (xs vs zs : List Value),
    fevalA As noGraph O P fuel env s = .Ok (.SetV T xs) →
    feval_listA As noGraph O P fuel env es = .Ok vs →
    set_insert_all O P fuel xs vs = .Ok zs →
    fevalA As noGraph O P fuel env (setAdds s es) = .Ok (.SetV T zs)
  | [], s, xs, vs, zs, hs, hl, hi => by
    simp [feval_listA] at hl
    subst hl
    simp [set_insert_all] at hi
    subst hi
    exact hs
  | e :: es, s, xs, vs, zs, hs, hl, hi => by
    rw [feval_listA] at hl
    cases he : fevalA As noGraph O P fuel env e with
    | Ok v =>
      rw [he] at hl
      cases hl' : feval_listA As noGraph O P fuel env es with
      | Ok vs' =>
        rw [hl'] at hl
        simp at hl
        subst hl
        rw [set_insert_all] at hi
        cases hy : set_insert O P fuel xs v with
        | Ok ys =>
          rw [hy] at hi
          refine setAdds_eval es (.SetAdd s e) ys vs' zs ?_ hl' hi
          simp [fevalA, feval_setA, hs, he, set_elems, hy, set_with]
        | Stuck => rw [hy] at hi; simp at hi
        | OutOfFuel => rw [hy] at hi; simp at hi
      | Stuck => rw [hl'] at hl; simp at hl
      | OutOfFuel => rw [hl'] at hl; simp at hl
    | Stuck => rw [he] at hl; simp at hl
    | OutOfFuel => rw [he] at hl; simp at hl

theorem matchSet_refines {Fs : List Fact} {t t' : Expr} (h : matchSet Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold matchSet at h
  split at h
  · next es base =>
    rw [← exprEq_eq _ _ _ h]
    simp only [fevalA] at hv
    cases hl : feval_listA As noGraph O P fuel env es with
    | Ok vs =>
      rw [hl] at hv
      simp only at hv
      cases hi : set_insert_all O P fuel [] vs with
      | Ok xs =>
        rw [hi] at hv
        simp at hv
        subst hv
        exact setAdds_eval es _ [] vs xs (by simp [fevalA, feval_listA, set_insert_all]) hl hi
      | Stuck => rw [hi] at hv; simp at hv
      | OutOfFuel => rw [hi] at hv; simp at hv
    | Stuck => rw [hl] at hv; simp at hv
    | OutOfFuel => rw [hl] at hv; simp at hv
  · cases h

end

end Inox.Steps.Matchers
