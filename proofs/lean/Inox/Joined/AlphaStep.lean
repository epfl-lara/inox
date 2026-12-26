/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.StepIn
public import Inox.Rules.LamCheck
public import Inox.Rules.FRespectsGraph
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Steps that rename bound variables

Inox renames the bound variables of the terms it simplifies, as where `evaluate` gives a lambda
with fresh parameters. Where the expression after such a step matches the one before it with
each free variable paired with itself (`alphaSame`, by `pair_expr`), the two hold and fail alike
(`FEquivalent.feval_respects_k`), whatever the function equality of the program, under the laws
of the oracle alone (`Rules.fRespects_noGraph_answered`). So the step needs no check of its own:
`putExprAt` puts its result at its position, through any term, and `alphaSame` compares the whole
expressions.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Equivalent Inox.FEquivalent Inox.Closures

/-- `e` and `e'` match, with each free variable paired with itself. -/
def alphaSame (e e' : Expr) : Bool :=
  match Inox.Rules.pairExprFuel (exprDepth e + 1) [] e e' with
  | some (some ps) => ps.all fun | .IdPair x y => x == y
  | _ => false

/-- `e` with `t` at the position `p`, through the operands of any term: the value of a let is
at `1 0 1`, and the bodies of lambdas and quantifiers at `2`. -/
def putExprAt (t : Expr) : List Nat → Expr → Option Expr
  | [], _ => some t
  | i :: p, e => match e with
    | .Let x v b =>
      if i = 2 then (putExprAt t p b).map (.Let x v ·)
      else match p with
        | 0 :: 1 :: p => (putExprAt t p v).map (.Let x · b)
        | _ => none
    | .Lambda ps b => if i = 2 then (putExprAt t p b).map (.Lambda ps ·) else none
    | .Forall ps b => if i = 2 then (putExprAt t p b).map (.Forall ps ·) else none
    | .IfExpr c a b => if i = 1 then (putExprAt t p c).map (.IfExpr · a b)
      else if i = 2 then (putExprAt t p a).map (.IfExpr c · b)
      else if i = 3 then (putExprAt t p b).map (.IfExpr c a ·) else none
    | .PropIf c a b => if i = 1 then (putExprAt t p c).map (.PropIf · a b)
      else if i = 2 then (putExprAt t p a).map (.PropIf c · b)
      else if i = 3 then (putExprAt t p b).map (.PropIf c a ·) else none
    | .Assume c a => if i = 1 then (putExprAt t p c).map (.Assume · a)
      else if i = 2 then (putExprAt t p a).map (.Assume c ·) else none
    | .PropAssume c a => if i = 1 then (putExprAt t p c).map (.PropAssume · a)
      else if i = 2 then (putExprAt t p a).map (.PropAssume c ·) else none
    | .Implies c a => if i = 1 then (putExprAt t p c).map (.Implies · a)
      else if i = 2 then (putExprAt t p a).map (.Implies c ·) else none
    | .PropImplies c a => if i = 1 then (putExprAt t p c).map (.PropImplies · a)
      else if i = 2 then (putExprAt t p a).map (.PropImplies c ·) else none
    | .PropEquals c a => if i = 1 then (putExprAt t p c).map (.PropEquals · a)
      else if i = 2 then (putExprAt t p a).map (.PropEquals c ·) else none
    | .ExtEquals c a => if i = 1 then (putExprAt t p c).map (.ExtEquals · a)
      else if i = 2 then (putExprAt t p a).map (.ExtEquals c ·) else none
    | .ExtElementOfSet c a => if i = 1 then (putExprAt t p c).map (.ExtElementOfSet · a)
      else if i = 2 then (putExprAt t p a).map (.ExtElementOfSet c ·) else none
    | .ExtSubsetOf c a => if i = 1 then (putExprAt t p c).map (.ExtSubsetOf · a)
      else if i = 2 then (putExprAt t p a).map (.ExtSubsetOf c ·) else none
    | .PropNot a => if i = 1 then (putExprAt t p a).map .PropNot else none
    | .And es => (match i with | 0 => none | j + 1 => (es[j]?.bind (putExprAt t p)).map (es.set j ·)).map .And
    | .Or es => (match i with | 0 => none | j + 1 => (es[j]?.bind (putExprAt t p)).map (es.set j ·)).map .Or
    | .PropAnd es => (match i with | 0 => none | j + 1 => (es[j]?.bind (putExprAt t p)).map (es.set j ·)).map .PropAnd
    | .PropOr es => (match i with | 0 => none | j + 1 => (es[j]?.bind (putExprAt t p)).map (es.set j ·)).map .PropOr
    | e => (view e).bind fun (op, es) => (match i with | 0 => none | j + 1 => (es[j]?.bind (putExprAt t p)).map (es.set j ·)).map op

/-- `e` after the step `s`, where the step only renames bound variables (`alphaSame`). -/
def stepAlpha (e : Expr) (s : Inox.Simplified.Step) : Option Expr :=
  (putExprAt s.result s.pos e).filter (alphaSame e)

section
variable {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered)
include hO hR hTW

/-- Matching expressions hold and fail alike, in the environments without type bindings. -/
theorem alphaSame_refines {H : Env → Prop} (hH : ∀ env, H env → ∃ vars, env = .Env [] vars)
    {Fs : List Inox.Simplified.Fact} {e e' : Expr} (h : alphaSame e e' = true) :
    RefinesH O P H Fs e e' := by
  intro fuel env r _ hE ht
  obtain ⟨vars, rfl⟩ := hH env hE
  unfold alphaSame at h
  split at h
  · next ps hps =>
    have hpe : pair_expr [] [] [] e e' = some ps := Inox.Rules.pairExprFuel_eq hps
    have hF := Rules.fRespects_noGraph_answered (P := P) hO hR hTW
    have hG : G [] vars vars (pair_expr [] [] [] e e') := by
      refine ⟨ps, hpe, Rel.of_captures ((captures_iff _ _ _).2 fun x y hm => ?_)⟩
      have := List.all_eq_true.mp h _ hm
      simp only [beq_iff_eq] at this
      subst this
      exact lookup_refl vars x fun v _ => eqv_refl v
    have hrl := (feval_respects_k hF.oracle hF.graph
      (asmC_respects hF.sound hF.oracle hF.graph hF.ext hF.types) hF.ext
      fuel.toNat fuel (Nat.le_refl _) e e' [] vars vars [] [] hG).2
    obtain ⟨r', h', rfl⟩ := hrl.ok ht
    exact ⟨fuel, h'⟩
  · cases h

theorem stepAlpha_refines {H : Env → Prop} (hH : ∀ env, H env → ∃ vars, env = .Env [] vars)
    {Fs : List Inox.Simplified.Fact} {e e' : Expr} {s : Inox.Simplified.Step}
    (h : stepAlpha e s = some e') : RefinesH O P H Fs e e' := by
  obtain ⟨_, h⟩ := Option.filter_eq_some_iff.mp h
  exact alphaSame_refines hO hR hTW hH h

end

end Inox.Joined
