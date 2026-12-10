/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Codes
import Inox.Scoped
import Inox.FMono

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Scoped

/-!
## The codes of the closures of lambdas

A lambda whose body makes no closure, quantifies over nothing and names no type arguments, and
whose free variables are its parameters and the variables it captures (`capsOf`), has closures
that apply alike wherever these variables have the same values (`fapply_scoped`). Where the
program doesn't compare functions, the link gives each closure of such a lambda the code of its
closure in the environment of the captured values only (`lamCode`), so that one code, which the
query names by a constant, stands for the lambda wherever it is evaluated with these values. The codes still have the same values at the same arguments
(`codesBeh_lamCode`).
-/

/-- Function values that `nm` maps to values with the same parameters and the same values at all
arguments keep `CodesBeh` through `nm`. -/
theorem codesBeh_comp {O : Oracle} {P : Program} {cd : Value → Int} (hD : CodesBeh O P cd)
    (nm : Value → Value) (hp : ∀ u, ptypes O (nm u) = ptypes O u)
    (ha : ∀ u xs r, (∃ n, apply O P n u xs = .Ok r) ↔ (∃ n, apply O P n (nm u) xs = .Ok r)) :
    CodesBeh O P (fun v => cd (nm v)) := by
  intro u w h
  rcases hD h with he | ⟨As, hA, hu, hw, hb⟩ | hb
  · exact .inr (.inr fun xs r => (ha u xs r).trans (he ▸ (ha w xs r).symm))
  · refine .inr (.inl ⟨As, hA, (hp u) ▸ hu, (hp w) ▸ hw, fun xs hxs r => ?_⟩)
    exact (ha u xs r).trans ((hb xs hxs r).trans (ha w xs r).symm)
  · exact .inr (.inr fun xs r => (ha u xs r).trans ((hb xs r).trans (ha w xs r).symm))

mutual
/-- The free variables of an expression of `inScope`, possibly with repetitions. -/
def fvsE : Expr → List Id
  | .Variable x => [x]
  | .Let y a b => fvsE a ++ (fvsE b).filter (· != y)
  | .Assume a b | .Equals a b | .Implies a b | .Plus a b | .Minus a b | .Times a b
  | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b => fvsE a ++ fvsE b
  | .IfExpr a b c => fvsE a ++ fvsE b ++ fvsE c
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => fvsE a
  | .Application f es => fvsE f ++ fvsL es
  | .FunctionInvocation _ _ es | .ADT _ _ es | .Tuple es | .And es | .Or es
  | .UninterpretedCall _ _ es => fvsL es
  | _ => []
/-- `fvsE` of each expression. -/
def fvsL : List Expr → List Id
  | [] => []
  | e :: es => fvsE e ++ fvsL es
end

/-- The variables that the lambda of the parameters `ps` and the body `b` captures. -/
def capsOf (ps : List Param) (b : Expr) : List Id :=
  ((fvsE b).filter fun x => !(param_ids ps).contains x).eraseDups

/-- The bindings of the variables `X` that have values in `vs`, with these values. -/
def canon : List Id → List Binding → List Binding
  | [], _ => []
  | x :: X, vs => match lookup_var vs x with
    | .Ok v => .Binding x v :: canon X vs
    | _ => canon X vs

theorem lookup_ne_oof (vars : List Binding) (x : Id) : lookup_var vars x ≠ .OutOfFuel := by
  induction vars with
  | nil => simp [lookup_var]
  | cons b vars ih => cases b; simp only [lookup_var]; split <;> simp [ih]

theorem lookup_canon_ne : ∀ (X : List Id) (vs : List Binding) (x : Id), x ∉ X →
    lookup_var (canon X vs) x = .Stuck
  | [], _, x, _ => by simp [canon, lookup_var]
  | y :: X, vs, x, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [canon]
    split
    · simp only [lookup_var]
      rw [dite_eq_right_of_eq_false (eq_false hx.1)]
      exact lookup_canon_ne X vs x hx.2
    · exact lookup_canon_ne X vs x hx.2

/-- The variables of `X` have the same values in `canon X vs` as in `vs`. -/
theorem lookup_canon : ∀ (X : List Id) (vs : List Binding) (x : Id), x ∈ X →
    lookup_var (canon X vs) x = lookup_var vs x
  | [], _, x, hx => by cases hx
  | y :: X, vs, x, hx => by
    simp only [canon]
    by_cases hxy : x = y
    · subst hxy
      split
      · next v hv => simp only [lookup_var, dite_true]; exact hv.symm
      · next hv =>
        have hs : lookup_var vs x = .Stuck := by
          cases h : lookup_var vs x with
          | Ok v => exact absurd h (hv v)
          | Stuck => rfl
          | OutOfFuel => exact absurd h (lookup_ne_oof vs x)
        rw [hs]
        by_cases hm : x ∈ X
        · rw [lookup_canon X vs x hm, hs]
        · exact lookup_canon_ne X vs x hm
    · have hm : x ∈ X := (List.mem_cons.mp hx).resolve_left hxy
      split
      · simp only [lookup_var]
        rw [dite_eq_right_of_eq_false (eq_false hxy)]
        exact lookup_canon X vs x hm
      · exact lookup_canon X vs x hm

theorem canon_congr : ∀ (X : List Id) {vs vs' : List Binding},
    (∀ x ∈ X, lookup_var vs x = lookup_var vs' x) → canon X vs = canon X vs'
  | [], _, _, _ => rfl
  | y :: X, vs, vs', h => by
    simp only [canon]
    rw [h y (.head _), canon_congr X fun x hx => h x (.tail _ hx)]

/-- A closure of a lambda whose body is in scope of its parameters and of the variables that it
captures, outside programs that compare functions: the closure in the environment of the values
of these variables only. -/
noncomputable def lamNorm (P : Program) : Value → Value
  | .ClosureV ps b (.Env tys vs) => open Classical in
    if ¬IsExt P ∧ (param_types ps).all intOrBool = true ∧
        inScope (param_ids ps ++ capsOf ps b) b = true then
      .ClosureV ps b (.Env tys (canon (capsOf ps b) vs))
    else .ClosureV ps b (.Env tys vs)
  | v => v

/-- The codes of the link with the closures of each lambda that agree on what it captures coded
alike. -/
noncomputable def lamCode (O : Oracle) (P : Program) (v : Value) : Int :=
  linkCode O P (lamNorm P v)

theorem ptypes_lamNorm (P : Program) (u : Value) : ptypes O (lamNorm P u) = ptypes O u := by
  cases u <;> try rfl
  rename_i ps b env
  obtain ⟨tys, vs⟩ := env
  simp only [lamNorm]
  split <;> rfl

theorem apply_lamNorm {O : Oracle} (hO : O.Sound) (P : Program) (u : Value) (xs : List Value)
    (r : Value) :
    (∃ n, apply O P n u xs = .Ok r) ↔ (∃ n, apply O P n (lamNorm P u) xs = .Ok r) := by
  cases u <;> try exact Iff.rfl
  rename_i ps b env
  obtain ⟨tys, vs⟩ := env
  simp only [lamNorm]
  split
  · next h =>
    have hv : ∀ x ∈ capsOf ps b, lookup_var vs x = lookup_var (canon (capsOf ps b) vs) x :=
      fun x hx => (lookup_canon _ vs x hx).symm
    refine ⟨fun ⟨n, hn⟩ => ⟨n, ?_⟩, fun ⟨n, hn⟩ => ⟨n, ?_⟩⟩
    · exact (apply_scoped hO h.2.2 hv xs r).mp hn
    · exact (apply_scoped hO h.2.2 hv xs r).mpr hn
  · exact Iff.rfl

theorem codesBeh_lamCode {O : Oracle} (hO : O.Sound) (P : Program) :
    CodesBeh O P (lamCode O P) :=
  codesBeh_comp (codesBeh_linkCode hO) (lamNorm P) (ptypes_lamNorm P) (apply_lamNorm hO P)

/-- The closures of a lambda whose captured variables have the same values have one code,
outside programs that compare functions. -/
theorem lamCode_clo {O : Oracle} {P : Program} {ps : List Param} {b : Expr} (hE : ¬IsExt P)
    (hp : (param_types ps).all intOrBool = true)
    (hs : inScope (param_ids ps ++ capsOf ps b) b = true) {tys : List TypeBinding}
    {vs vs' : List Binding} (hv : ∀ x ∈ capsOf ps b, lookup_var vs x = lookup_var vs' x) :
    lamCode O P (.ClosureV ps b (.Env tys vs)) = lamCode O P (.ClosureV ps b (.Env tys vs')) := by
  have hc : canon (capsOf ps b) vs = canon (capsOf ps b) vs' := canon_congr _ hv
  simp only [lamCode, lamNorm]
  rw [if_pos (show ¬IsExt P ∧ _ from ⟨hE, hp, hs⟩), if_pos (show ¬IsExt P ∧ _ from ⟨hE, hp, hs⟩),
    hc]

end Inox.Joined
