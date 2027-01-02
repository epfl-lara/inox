/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach

@[expose] public section

/-!
# A cost of terms that the generator doesn't raise

`outCost o C t` is the size of `t` with a cost `C F s` for each call of the function `F` whose arguments cost `s`
in all, and with weights that pay for what the generator adds where it gives back the operands of a conjunction
or a disjunction joined by `andC` or `orC` (`glueW`), and for the parts of the bodies of quantifiers that it gives
back. `termSize` is no such cost: of a simple `(or a b)` the generator gives back `(or a (or b false))`, as Logos
reads it, with two more nodes, and `termSize` doesn't see into the body of a quantifier.

- A node of a conjunction weighs 1 where its second operand is a conjunction or `true` (where it is a node of
  the chain that `andOf` makes), and 3 where it is not (which pays for the node and the `true` that `andC` adds
  after it). The nodes of disjunctions weigh alike, with `false`.
- An implication weighs 4, which pays for the disjunction `(or (not l) (or r false))` that it is read as.
- A quantifier weighs `(c + 1) * (2 * c + 8)` more, where `c` is the cost of its body: the conjuncts of the body
  that the generator gives back are at most `c + 1` in all, and each costs at most `2 * c + 5`, with the
  conjuncts before it that may fail (`guardedConjs`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-- The weight of the node at the top of a term (`outCost`). -/
def glueW : SmtTerm → Nat
  | .or _ (.or _ _) => 1
  | .or _ (.Boolean false) => 1
  | .or _ _ => 3
  | .and _ (.and _ _) => 1
  | .and _ (.Boolean true) => 1
  | .and _ _ => 3
  | .imp _ _ => 4
  | _ => 1

theorem bodiesOf_lt_oc {t b : SmtTerm} (h : b ∈ bodiesOf t) : sizeOf b < sizeOf t := by
  unfold bodiesOf at h
  split at h <;> simp at h
  subst h; simp

/-- **The cost of a term**: `glueW` at each node, the cost of the bodies of the quantifiers, and at each call
`C` of its function (the bottom of its chain of applications, `spine`) at the cost of its arguments. -/
def outCost (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) : Nat :=
  glueW t + ((argsOf t).attach.map fun ⟨a, _⟩ => outCost o C a).sum +
    ((bodiesOf t).attach.map fun ⟨b, _⟩ => (outCost o C b + 1) * (2 * outCost o C b + 8)).sum +
    (if o.call t then C (spine t).1 ((argsOf t).attach.map fun ⟨a, _⟩ => outCost o C a).sum else 0)
termination_by sizeOf t
decreasing_by
  all_goals first | exact argsOf_lt ‹_› | exact bodiesOf_lt_oc ‹_›

theorem outCost_eq (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) :
    outCost o C t = glueW t + ((argsOf t).map (outCost o C)).sum +
      ((bodiesOf t).map fun b => (outCost o C b + 1) * (2 * outCost o C b + 8)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).map (outCost o C)).sum else 0) := by
  rw [outCost]
  simp only [List.map_attach_eq_pmap, List.pmap_eq_map]

end Inox.Rules.Coverage.Gen
