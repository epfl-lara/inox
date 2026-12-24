/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.AcceptsLogic
public import Inox.Closures
import all Inox.Semantics

@[expose] public section

/-!
# The checks accept the steps of `logic` on lets and testers

`ruleCheck` accepts a step of `logic` that substitutes the values of lets into their bodies
(`unlet`) as far as `Simplified.subst` goes: in bodies without binders. `Closures.ruleV0` adds
`testerCheck`, which decides the testers of constructions. `ruleV0` takes a step that `rootCheck`
accepts where it doesn't have to keep stuck terms stuck (`sp` false).
-/

namespace Inox.Steps.AcceptsLets

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Accepts Inox.Closures

section
variable (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)

/-- `ruleV0` takes every step that `rootCheck` accepts, of any rule, where stuck terms needn't
stay stuck. -/
theorem ruleV0_of_rootCheck (fns : List FunDef) (fe : Bool) (s : Step) (B : List Id) (G : List (Id × Expr))
    {t : Expr} (h : rootCheck cs ss s.rule Fs t s.result = true) :
    ruleV0 cs ss fns fe s false Fs B G t = some s.result := by
  unfold rootCheck at h
  simp [ruleV0, h]

/-- L18, L19, L21: a term becomes the one where the values of its lets are substituted into
their bodies, as far as `subst` goes (`unlet`), with any facts. -/
theorem logic_unlet (t : Expr) : rootCheck cs ss "logic" Fs t (unlet 100 t) = true :=
  rootCheck_of_ruleCheck (by simp [ruleCheck, exprEq_self])

theorem unlet_succ_let {n : Nat} {x : Id} {v b b' : Expr} (h : subst x v 1000 b = some b') :
    unlet (n + 1) (.Let x v b) = unlet n b' := by
  simp only [unlet, h]

theorem unlet_not_let {n : Nat} {e : Expr} (h : ∀ x v b, e ≠ .Let x v b) : unlet n e = e := by
  cases n with
  | zero => rfl
  | succ n => cases e <;> first | rfl | exact absurd rfl (h _ _ _)

/-- L18, L19: a let becomes its body where the variable is the value, for a body without
binders (where `subst` succeeds) that isn't a let. -/
theorem logic_let {x : Id} {v b b' : Expr} (hs : subst x v 1000 b = some b')
    (hb : ∀ y w c, b' ≠ .Let y w c) : rootCheck cs ss "logic" Fs (.Let x v b) b' = true := by
  have h := logic_unlet cs ss Fs (.Let x v b)
  rwa [show (100 : Nat) = 99 + 1 from rfl, unlet_succ_let hs, unlet_not_let hb] at h

/-- L21: the lets of the parameters of an unfolded call become the body where the parameters are
the arguments, substituted from the inside out, for a body without binders (`Lets.unletIn`). -/
theorem logic_lets {x : Id} {v b t' : Expr} (h : Lets.unletIn 100 (.Let x v b) = some t') :
    rootCheck cs ss "logic" Fs (.Let x v b) t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Lets.unletAll, fun _ _ h => Lets.unletAll_refines h⟩)
    (by simp [table]) (by simp [Lets.unletAll, h, exprEq_self]))

/-- L17: a let of a conditional whose body is a conditional on the same condition becomes the
conditional of the lets of the branches, where the variable is not free in the condition. -/
theorem logic_let_ite {x : Id} {c a b a2 b2 : Expr} (hx : occurs_free x c = false) :
    rootCheck cs ss "logic" Fs (.Let x (.IfExpr c a b) (.IfExpr c a2 b2))
      (.IfExpr c (.Let x a a2) (.Let x b b2)) = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨LetIte.letIte, fun _ hA h => LetIte.letIte_refines hA h⟩)
    (by simp [table]) (by simp [LetIte.letIte, hx, exprEq_self]))

/-- L16, L24: the tester of a construction becomes whether it is of that constructor. -/
theorem logic_tester_ctor (fns : List FunDef) (fe : Bool) (pos : List Nat) (B : List Id) (G : List (Id × Expr))
    (d : Id) (tps : List Ty) (es : List Expr) (c : Id) :
    ruleV0 cs ss fns fe ⟨"logic", pos, .BooleanLiteral (decide (c = d))⟩ false Fs B G
      (.IsConstructor (.ADT d tps es) c) = some (.BooleanLiteral (decide (c = d))) := by
  simp [ruleV0, testerCheck]

/-- L16: a tester becomes `true` where the facts leave only its constructor for the tested term,
and `false` where they rule its constructor out, for a term whose kind the facts give
(`Exact.kindOf`: a variable of a `kinded` fact, a selection of such a variable). -/
theorem logic_tester_path (fns : List FunDef) (fe : Bool) (pos : List Nat) (B : List Id) (G : List (Id × Expr))
    {a : Expr} {c : Id} {b : Bool} (h : Exact.tester cs Fs (.IsConstructor a c) (.BooleanLiteral b)) :
    ruleV0 cs ss fns fe ⟨"logic", pos, .BooleanLiteral b⟩ false Fs B G (.IsConstructor a c) =
      some (.BooleanLiteral b) := by
  simp [ruleV0, h]

/-- F5: a bag or a map, which the certificates print as its updates, is the same term. -/
theorem matchers_same (t : Expr) : rootCheck cs ss "matchers" Fs t t = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Matchers.matchSame, fun _ _ h => Matchers.matchSame_refines h⟩)
    (by simp [table, List.lookup]) (by simp [Matchers.matchSame, exprEq_self]))

end

end Inox.Steps.AcceptsLets
