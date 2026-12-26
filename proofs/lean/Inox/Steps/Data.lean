/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Steps of the rules `bind` and `expand` that Inox makes on data

Inox's simplifier keeps the operands of a selection that it drops for their effects: it binds
each of them to a fresh variable around the selection (`bind`), as in
`let f = e in sel(C(e, ...))`, also for the components of a tuple and for the tested term of a
constructor test (`SimplifierWithPC.recordedBinds`). `Simplified.bindCheck` takes such a step only
where the substitution of the variable goes through the term, which it doesn't through lets,
lambdas, quantifiers and collections, and its strict operands don't include those of tuples.
`bindFree` takes it wherever the variable is not free in the term, and `evaluatedS` follows the
operands of tuples and of their selections too.

The path of the simplifier binds a variable to the term that its binding has, and a variable that
is bound to a variable to what that one is bound to (`SimplifierWithPath.Env.withBinding`). A
variable then becomes that term (`expand`), which `Simplified.expandCheck` takes from a fact of
the binding of the variable to it, and `expandChain` also through the bindings of variables to
variables.
-/

namespace Inox.Steps.Data

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The operands that an expression always evaluates: those of `strictKids`, and those of tuples,
of their selections and of applications. -/
def strictArgs : Expr → List Expr
  | .TupleSelect a _ => [a]
  | .Tuple es => es
  | .Application f es => f :: es
  | e => strictKids e

/-- Whether `e` always evaluates `a`, `n` deep. -/
def evaluatedS (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprEq 1000 a e || (strictArgs e).any (evaluatedS a n)

/-- `bind`: binding a subterm that the term always evaluates, to a variable that isn't free in
the term. -/
def bindFree (_ : List Fact) (t t' : Expr) : Bool :=
  match t' with
  | .Let x a b => exprEq 1000 b t && evaluatedS a 1000 t && !occurs_free x t
  | _ => false

/-- The variable `x` is bound to `t'` by the facts, through at most `n` bindings of variables to
variables. -/
def chainTo (Fs : List Fact) : Nat → Id → Expr → Bool
  | 0, _, _ => false
  | n + 1, x, t' => Fs.any fun
    | .binds y v => y == x && (exprEq 1000 v t' || match v with
      | .Variable z => chainTo Fs n z t'
      | _ => false)
    | _ => false

/-- `expand`: a variable is the term that it is bound to, through the bindings of variables to
variables. -/
def expandChain (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Variable x => chainTo Fs 100 x t'
  | _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem strictArgs_eval {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hv : fevalA As noGraph O P fuel env e = .Ok v) :
    ∀ k ∈ strictArgs e, ∃ vk, fevalA As noGraph O P fuel env k = .Ok vk := by
  intro k hk
  unfold strictArgs at hk
  split at hk
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, ‹_›⟩
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · exact eval_list_ok _ ‹_› k hk
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · next f hf =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨f, hf⟩
      split at hv
      · exact eval_list_ok _ ‹_› k hk
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · exact strictKids_eval hv k hk

theorem evaluatedS_eval {fuel : Int} {env : Env} {a : Expr} :
    ∀ n e {v : Value}, evaluatedS a n e = true → fevalA As noGraph O P fuel env e = .Ok v →
      ∃ va, fevalA As noGraph O P fuel env a = .Ok va
  | 0, _, _, h, _ => by simp [evaluatedS] at h
  | n + 1, e, v, h, hv => by
    simp only [evaluatedS, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨k, hk, hka⟩
    · rw [exprEq_eq _ _ _ h]; exact ⟨v, hv⟩
    · obtain ⟨vk, hvk⟩ := strictArgs_eval hv k hk
      exact evaluatedS_eval n k hka hvk

theorem bindFree_refines (hA : Inox.FLocal.ALocal As) {Fs : List Fact} {t t' : Expr}
    (h : bindFree Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold bindFree at h
  split at h
  · next x a b =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨hb, hev⟩, hx⟩ := h
    rw [exprEq_eq _ _ _ hb]
    obtain ⟨va, hva⟩ := evaluatedS_eval 1000 t hev hv
    simp only [fevalA, hva]
    cases env with
    | Env tys vars =>
      have hag : Inox.Local.Agree t (.Binding x va :: vars) vars := by
        intro z hz
        have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
        show lookup_var (.Binding x va :: vars) z = lookup_var vars z
        rw [lookup_var]
        simp only [hzx, dite_false]
      simp only [env_bind]
      rw [(Inox.FLocal.flocal_all hA (sizeOf t + 1)).1 t (Nat.lt_succ_self _) fuel tys _ _ hag]
      exact hv
  · cases h

theorem chainTo_eval {fuel : Int} {env : Env} {Fs : List Fact}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∀ n x t' {w : Value}, chainTo Fs n x t' = true → lookup_var (env_vars env) x = .Ok w →
      fevalA As noGraph O P fuel env t' = .Ok w
  | 0, _, _, _, h, _ => by simp [chainTo] at h
  | n + 1, x, t', w, h, hx => by
    simp only [chainTo, List.any_eq_true] at h
    obtain ⟨f, hf, hm⟩ := h
    cases f with
    | binds y v =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm
      obtain ⟨rfl, hm⟩ := hm
      obtain ⟨u, hu, huv⟩ := hF _ hf
      rw [hx] at hu
      cases hu
      rcases hm with he | hm
      · rw [← exprEq_eq _ _ _ he]; exact huv
      · split at hm
        · next z =>
          simp only [fevalA] at huv
          exact chainTo_eval hF n z t' hm huv
        · cases hm
    | _ => simp at hm

theorem expandChain_refines {Fs : List Fact} {t t' : Expr} (h : expandChain Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  intro fuel env v hF hv
  unfold expandChain at h
  split at h
  · next x =>
    simp only [fevalA] at hv
    exact chainTo_eval hF 100 x t' h hv
  · cases h

end

end Inox.Steps.Data
