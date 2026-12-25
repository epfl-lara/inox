/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BehOps
public import Inox.Joined.EvalBnd
public import Inox.MonoAll
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation keeps Howe's closure

Environments related by Howe's closure give eventually related results (`hv_eval`), by induction
on the fuel and then on the expression, through the chains of `bnd` of `EvalBnd`. Applying a
closure built alike runs its body in related environments, one unit of fuel lower; a bisimilarity
step after it is absorbed by `hv_bisim`, with the fuel that the bisimilar closure needs, which
monotonicity of the fuel (`apply_mono_all`) makes eventual.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

variable {O : Oracle} {P : Program}

/-! ## Environments -/

theorem he_bind_all : ∀ (ids : List Id) {xs ys : List Value}, HL O P xs ys →
    RR (HE O P) (bind_all ids xs) (bind_all ids ys)
  | [], [], [], .nil => by simp [bind_all, RR]; exact .nil
  | [], _ :: _, _ :: _, .cons _ _ => by simp [bind_all, RR]
  | _ :: _, [], [], .nil => by simp [bind_all, RR]
  | x :: ids, _ :: _, _ :: _, .cons h t => by
    simp only [bind_all]
    have := he_bind_all ids t
    revert this
    cases bind_all ids _ <;> cases bind_all ids _ <;> simp [RR]; exact fun hb => .cons h hb

/-! ## Applications and calls -/

/-- Evaluation keeps Howe's closure at the fuel `n`, in every pair of related environments. -/
def HvEval (O : Oracle) (P : Program) (gd : Bool) (n : Int) : Prop :=
  ∀ tys vs ws e, HE O P vs ws →
    ER2 (HV O P) (eval O P gd n (.Env tys vs) e) (fun m => eval O P gd m (.Env tys ws) e)

theorem er2_shift {α β : Type} {R : α → β → Prop} {r : Result α} {G : Int → Result β}
    (h : ER2 R r G) : ER2 R r (fun m => G (m - 1)) := by
  intro hne
  obtain ⟨N, r', hr, hG⟩ := h hne
  exact ⟨N + 1, r', hr, fun m hm => hG _ (by omega)⟩

theorem er2_refl {α : Type} (r : Result α) : ER2 Eq r (fun _ => r) :=
  er2_const (RR.refl (fun _ => rfl) r)

theorem hv_call {gd : Bool} {n : Int} (hpred : 0 < n → HvEval O P gd (n - 1)) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) {xs ys : List Value} (hl : HL O P xs ys) :
    ER2 (HV O P) (call O P gd n f tps tenv xs) (fun m => call O P gd m f tps tenv ys) := by
  simp only [call_bnd]
  by_cases hn : n ≤ 0
  · intro hne; simp [hn] at hne
  · simp only [hn, dite_false]
    cases P with
    | Program fs cs ss is eqs ft =>
      refine er2_tail 1 (G' := fun m => bnd (lookup_fun fs f) (fun fd => match fd with
        | .FunDef _ tparams params _ _ body => bnd (bind_all params ys) (fun bs =>
          eval O (.Program fs cs ss is eqs ft) gd (m - 1) (.Env (bind_types tparams tps tenv) bs)
            body))) (fun m hm => by simp only [show ¬ m ≤ 0 by omega, dite_false]) ?_
      refine er2_eq_bnd (er2_refl _) fun fd => ?_
      cases fd with
      | FunDef _ tparams params _ _ body =>
        exact er2_bnd (er2_const (he_bind_all _ hl)) fun bs cs hbc =>
          er2_shift (hpred (by omega) _ _ _ body hbc)

theorem hv_hc {v w : Value} (h : HC O P v w) : HV O P v w := .mk h (bisim_refl _)

/-! ## The cases of evaluation -/

theorem er2_dite {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {A : c → Result α}
    {B : ¬c → Result α} {A' : Int → c → Result β} {B' : Int → ¬c → Result β}
    (ha : ∀ h : c, ER2 R (A h) (fun m => A' m h)) (hb : ∀ h : ¬c, ER2 R (B h) (fun m => B' m h)) :
    ER2 R (dite c A B) (fun m => dite c (A' m) (B' m)) := by
  by_cases h : c
  · simp only [h, dite_true]; exact ha h
  · simp only [h, dite_false]; exact hb h

macro "strict_tac" : tactic => `(tactic| (
  intros a b h
  first
  | (cases a <;> simp [scalar] at h <;> rfl)
  | (cases b <;> simp [scalar] at h <;> cases a <;> rfl)))

macro "strict3_tac" : tactic => `(tactic| (
  intros a b c h
  first
  | (cases a <;> simp [scalar] at h <;> rfl)
  | (cases b <;> simp [scalar] at h <;> cases a <;> rfl)
  | (cases c <;> simp [scalar] at h <;> cases a <;> cases b <;> rfl)))

macro "strict1_tac" : tactic => `(tactic| (intros a h; cases a <;> simp [scalar] at h <;> rfl))

macro "hv_auto" : tactic => `(tactic| repeat' (first
  | exact er2_const trivial
  | exact er2_const (hv_refl _)
  | exact er2_const (RR.refl (fun _ => rfl) _)
  | exact er2_const (RR.refl hv_refl _)
  | assumption
  | exact er2_and (by assumption)
  | exact er2_or (by assumption)
  | exact er2_const (hv_hc (HC.tuple (by assumption)))
  | exact er2_const (hv_hc (HC.set (by assumption)))
  | exact er2_const (hv_hc (HC.bag (by assumption)))
  | (refine er2_bnd (by assumption) fun _ _ h => ?_
     rcases hv_scalar_or h with e | ⟨_, _⟩ <;> (try subst e))
  | (refine er2_eq_bnd (er2_bool (by assumption)) fun _ => ?_)
  | (refine er2_eq_bnd (er2_int (by assumption)) fun _ => ?_)
  | (refine er2_eq_bnd (er2_rm (by assumption)) fun _ => ?_)
  | (refine er2_eq_bnd (er2_string (by assumption)) fun _ => ?_)
  | (refine er2_bnd (er2_set (by assumption)) fun _ _ _ => ?_)
  | (refine er2_bnd (er2_bag (by assumption)) fun _ _ _ => ?_)
  | (refine er2_bnd (er2_list (by assumption)) fun _ _ _ => ?_)
  | (refine er2_dite (fun _ => ?_) (fun _ => ?_))
  | (refine er2_eq_bnd (er2_refl _) fun _ => ?_)
  | (exact er2_const (by
      (try simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
        arith_neg, arith_lt, arith_le, bv_binary, bv_cast, fp_class, fp_binary, fp_rel, fp_cast])
      (repeat' split) <;> simp_all [RR, scalar, hv_refl, bnd]))))

end Inox.Joined
