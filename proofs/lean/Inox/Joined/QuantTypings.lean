/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.DropGuards
public import Inox.TypedTerms.FnTypes
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The typings of applications in the bodies of quantifiers

The solver assumes the typing of the result of an uninterpreted function where it applies the function, also
in the body of a quantifier. An instance of the quantifier may get stuck, and then says nothing, or have
no value, where the quantifier has no truth. A typing may thus only be removed from a body if that doesn't
change which of these happens.

`dropLead` removes the typings of what the expression under them evaluates first (`leadIn`), and those of
variables. The expression has the same value without them, and gets stuck or runs out of fuel where it
does with them (`dropLead_eval`), so that quantifiers have the same truth. Their parameters may be of any
number and of any types.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The part of `e` that is evaluated first. -/
def leadPart : Expr → Option Expr
  | .Application a _ => some a
  | .FunctionInvocation _ _ (e :: _) | .ADT _ _ (e :: _) | .And (e :: _) | .Or (e :: _) => some e
  | .ADTSelector a _ | .IsConstructor a _ | .Not a | .UMinus a => some a
  | .Equals a _ | .Plus a _ | .Minus a _ | .Times a _ | .LessThan a _ | .GreaterThan a _
  | .LessEquals a _ | .GreaterEquals a _ | .Assume a _ | .Implies a _ | .IfExpr a _ _ => some a
  | _ => none

/-- The expression `t` is `e` or what it evaluates first, at most `n` deep. -/
def leadIn (t : Expr) : Nat → Expr → Bool
  | 0, e => exprEq 1000 t e
  | n + 1, e => exprEq 1000 t e || (leadPart e).any (leadIn t n)

/-- `c` is `true`, or the call of a function of `ts` at one of the variables `xs` or at what `e` evaluates
first. -/
def heldLead (ts xs : List Id) (e : Expr) : Expr → Bool
  | .FunctionInvocation g [] [t] =>
    ts.contains g && ((match t with | .Variable y => xs.contains y | _ => false) || leadIn t 10 e)
  | .BooleanLiteral b => b
  | _ => false

/-- `e` without the assumptions of `heldLead`, also in the bodies of the quantifiers that it assumes, `n` deep,
where the variables `xs` are bound. -/
def dropLead (ts : List Id) : Nat → List Id → Expr → Expr
  | 0, _, e => e
  | n + 1, xs, e => match e with
    | .Assume a b =>
      let a' := dropLead ts n xs a
      let b' := dropLead ts n xs b
      if heldLead ts xs b' a' then b' else .Assume a' b'
    | .PropAssume (.Forall ps b) c =>
      let b' := dropLead ts n (param_ids ps ++ xs) b
      .PropAssume (.Forall ps (if Inox.FMono.propForm b || Inox.FMono.propForm b' then b else b'))
        (dropLead ts n xs c)
    | e => mapParts (dropLead ts n xs) e

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

/-- An expression has no value where what it evaluates first has none, and for the same reason. -/
theorem leadPart_eval {e p : Expr} (hp : leadPart e = some p) :
    (fevalA A G O P n env p = .Stuck → fevalA A G O P n env e = .Stuck) ∧
      (fevalA A G O P n env p = .OutOfFuel → fevalA A G O P n env e = .OutOfFuel) := by
  unfold leadPart at hp
  split at hp <;> cases hp
  all_goals
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [fevalA, feval_listA, feval_boolA, feval_andA, feval_orA, h]

theorem leadIn_eval {t : Expr} : ∀ {k : Nat} {e : Expr}, leadIn t k e = true →
    (fevalA A G O P n env t = .Stuck → fevalA A G O P n env e = .Stuck) ∧
      (fevalA A G O P n env t = .OutOfFuel → fevalA A G O P n env e = .OutOfFuel)
  | 0, e, h => by rw [exprEq_eq _ _ _ h]; exact ⟨id, id⟩
  | k + 1, e, h => by
    simp only [leadIn, Bool.or_eq_true, Option.any_eq_true] at h
    rcases h with h | ⟨p, hp, h⟩
    · rw [exprEq_eq _ _ _ h]; exact ⟨id, id⟩
    · have h1 := leadIn_eval h
      have h2 := leadPart_eval (A := A) (G := G) (O := O) (P := P) (n := n) (env := env) hp
      exact ⟨h2.1 ∘ h1.1, h2.2 ∘ h1.2⟩

end

section
variable {G : Graph} {O : Oracle} {P : Program}

/-- **An expression has the same value without the typings of what is evaluated first under them**, also in
the bodies of the quantifiers that it assumes. -/
theorem dropLead_eval (hO : O.Sound) {ts : List Id}
    (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true)) :
    ∀ (k : Nat) (xs : List Id) (vars : List Binding) (e : Expr) (m : Int), 1 ≤ m →
      (∀ y ∈ xs, ∃ v, lookup_var vars y = .Ok v) →
      feval G O P m (.Env [] vars) (dropLead ts k xs e) = feval G O P m (.Env [] vars) e
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, xs, vars, e, m, hm, hx => by
    have ih := fun e => dropLead_eval hO hts k xs vars e m hm hx
    unfold dropLead
    dsimp only
    split
    · next a b =>
      split
      · next hc =>
        have ha := ih a
        have hb := ih b
        generalize dropLead ts k xs a = a' at hc ha
        generalize dropLead ts k xs b = b' at hc hb ⊢
        have hab : feval G O P m (.Env [] vars) (.Assume a b) = feval G O P m (.Env [] vars) (.Assume a' b') := by
          simp only [fevalA, feval_boolA, ha, hb]
        rw [hab]
        unfold heldLead at hc
        split at hc
        · next _ g t =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
          have hv : ∀ v, feval G O P m (.Env [] vars) t = .Ok v →
              feval G O P m (.Env [] vars) b' = feval G O P m (.Env [] vars)
                (.Assume (.FunctionInvocation g [] [t]) b') := by
            intro v hv
            simp only [fevalA, feval_boolA, feval_listA, hv, env_types, hts g hc.1 v m hm, dite_true]
          rcases hc.2 with h | h
          · split at h
            · next y =>
              obtain ⟨v, hv'⟩ := hx y (List.contains_iff_mem.mp h)
              exact hv v (by simp only [fevalA, env_vars, hv'])
            · cases h
          · have hl := leadIn_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := m) (env := .Env [] vars) h
            cases ht : feval G O P m (.Env [] vars) t with
            | Ok v => exact hv v ht
            | Stuck => rw [hl.1 ht]; simp only [fevalA, feval_boolA, feval_listA, ht]
            | OutOfFuel => rw [hl.2 ht]; simp only [fevalA, feval_boolA, feval_listA, ht]
        · subst hc; simp [fevalA, feval_boolA]
        · cases hc
      · simp only [fevalA, feval_boolA, ih]
    · next ps b c =>
      have hq : (asmC G O P).as (.Env [] vars) (.Forall ps (if Inox.FMono.propForm b ||
          Inox.FMono.propForm (dropLead ts k (param_ids ps ++ xs) b) then b
          else dropLead ts k (param_ids ps ++ xs) b)) = (asmC G O P).as (.Env [] vars) (.Forall ps b) := by
        split
        · rfl
        next hp =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
        refine Inox.Subst.asmC_as_congr hO fun r => ?_
        simp only [Inox.FMono.ftruth_forall]
        rw [asmC_eventually hO (N := 1) hp.2 hp.1 fun us bs hb m hm =>
          dropLead_eval hO hts k (param_ids ps ++ xs) (append_env bs vars) b m hm fun y hy => by
            by_cases hyp : y ∈ param_ids ps
            · obtain ⟨v, hv⟩ := Inox.Closures.bind_all_bound _ _ hb y hyp
              exact ⟨v, Inox.TypedTerms.lookup_append_ok hv⟩
            · rw [Inox.SameUpTo.lookup_append_bind _ us bs vars hb y hyp]
              exact hx y ((List.mem_append.mp hy).resolve_left hyp)]
      simp only [fevalA, hq, ih]
    · exact mapParts_eval ih _

end

end Inox.Joined
