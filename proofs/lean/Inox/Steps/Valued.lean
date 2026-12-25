/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Data
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Terms that have a value by the facts

In the body of a let, what the value of its variable evaluates has a value too: under
`(let ((p (tuple a b))) …)`, the terms `a` and `b` have one, whatever they call. `valuedBy` tells such
terms, and the variables, tuples and selections of tuples of them. They never get stuck, which the
steps in the bodies of quantifiers need.
-/

namespace Inox.Steps.Valued

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Data

/-- Whether `e` has a value where the facts hold and the variables `B` have values, `n` deep. -/
def valuedBy (Fs : List Fact) (B : List Id) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (Fs.any fun
      | .binds _ v => evaluatedS e 1000 v
      | _ => false) ||
    match e with
    | .Variable y => B.contains y
    | .IntegerLiteral _ | .BooleanLiteral _ | .CharLiteral _ | .UnitLiteral | .Lambda _ _ => true
    | .Tuple es => es.all (valuedBy Fs B n)
    | .TupleSelect (.Tuple es) i => es.all (valuedBy Fs B n) && (nthE es i).isSome
    | _ => false

section
variable {A : Asm} {O : Oracle} {P : Program}

theorem eval_list_all {n : Int} {env : Env} :
    ∀ (es : List Expr), (∀ e ∈ es, ∃ v, fevalA A noGraph O P n env e = .Ok v) →
      ∃ vs, feval_listA A noGraph O P n env es = .Ok vs
  | [], _ => ⟨[], by rw [feval_listA]⟩
  | e :: es, h => by
    obtain ⟨v, hv⟩ := h e List.mem_cons_self
    obtain ⟨vs, hvs⟩ := eval_list_all es fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨v :: vs, by rw [feval_listA, hv, hvs]⟩

theorem nth_of_nthE {n : Int} {env : Env} :
    ∀ (es : List Expr) {vs : List Value} {i : Int}, feval_listA A noGraph O P n env es = .Ok vs →
      (nthE es i).isSome = true → ∃ v, nth vs i = .Ok v
  | [], _, _, _, h => by simp [nthE] at h
  | e :: es, vs, i, hl, h => by
    rw [feval_listA] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [nthE] at h
        rw [nth]
        by_cases hi : i = 1
        · exact ⟨w, by simp [hi]⟩
        · simp only [hi, ↓reduceIte, ↓reduceDIte] at h ⊢
          exact nth_of_nthE es hws h
      all_goals cases hl
    all_goals cases hl

theorem valuedBy_eval {Fs : List Fact} {B : List Id} {n : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := A) O P n env) (hB : ∀ x ∈ B, ∃ v, lookup_var (env_vars env) x = .Ok v) :
    ∀ (m : Nat) (e : Expr), valuedBy Fs B m e = true → ∃ v, fevalA A noGraph O P n env e = .Ok v
  | 0, _, h => by simp [valuedBy] at h
  | m + 1, e, h => by
    have hs : ∀ {es : List Expr}, es.all (valuedBy Fs B m) = true →
        ∃ vs, feval_listA A noGraph O P n env es = .Ok vs := fun {es} h =>
      eval_list_all es fun a ha => valuedBy_eval hF hB m a (List.all_eq_true.mp h a ha)
    unfold valuedBy at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
      split at h
      · obtain ⟨w, _, hw⟩ := hF _ hf
        exact evaluatedS_eval 1000 _ h hw
      · cases h
    · split at h
      · next y =>
        obtain ⟨v, hv⟩ := hB y (by simpa using h)
        exact ⟨v, by rw [fevalA]; exact hv⟩
      · exact ⟨_, by rw [fevalA]⟩
      · exact ⟨_, by rw [fevalA]⟩
      · exact ⟨_, by rw [fevalA]⟩
      · exact ⟨_, by rw [fevalA]⟩
      · exact ⟨_, by rw [fevalA]⟩
      · obtain ⟨vs, hvs⟩ := hs h
        exact ⟨.TupleV vs, by simp only [fevalA, hvs]⟩
      · rw [Bool.and_eq_true] at h
        obtain ⟨vs, hvs⟩ := hs h.1
        obtain ⟨v, hv⟩ := nth_of_nthE _ hvs h.2
        exact ⟨v, by simp only [fevalA, hvs]; exact hv⟩
      · cases h

end

end Inox.Steps.Valued
