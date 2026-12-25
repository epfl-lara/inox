/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelTypes
import all Inox.FEval
import all Inox.Semantics
import all Inox.Founded
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelExt
import all Inox.InputRelQuant
import all Inox.InputRelTypes

@[expose] public section

/-!
# Values of plain types hold no expressions

A value that the oracle gives a type whose check runs no code (`TyOk`, which excludes functions
and propositions), in a program of plain sorts without equalities of sorts, holds no closures and no
propositions: it is related to itself by the empty relation (`Free`), and so by every relation
(`rvs_of_params_have_types`).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.Bridge

set_option linter.unusedTactic false

/-- The empty relation of expressions. -/
def NoRel (_ _ : Expr) : Prop := False

/-- The values of a question hold no expressions. -/
def Free : Question → Prop
  | .has_type _ _ v _ => RV NoRel v v
  | .have_types _ _ vs _ => RVs NoRel vs vs
  | .params_have_types _ _ vs _ => RVs NoRel vs vs
  | .all_have_type _ _ vs _ => RVs NoRel vs vs
  | .bag_has_type _ _ xs _ => RBag NoRel xs xs
  | .map_has_type _ _ xs _ _ => RMap NoRel xs xs
  | .sigma_has_type _ _ vs _ _ => RVs NoRel vs vs
  | _ => True

variable {O : Oracle}

/-- `qa` says of the questions of `Q` of plain types about values below `n` that they hold only of
values that hold no expressions. -/
def FreeBelow (qa : Question → Bool) (Q : Program) (n : Nat) : Prop :=
  ∀ r, Corr Q Q r r → PQ r → meas r < n → qa r = true → Free r

theorem free_has_type {Q : Program} (hPl : PlainProg Q) {qa : Question → Bool} :
    ∀ (k : Nat) (tys : List TypeBinding) (vars : List Binding) (v : Value) (t : Ty),
    sizeOf (Env.Env tys vars) + sizeOf t < k → TyOk tys t → FreeBelow qa Q (sizeOf v) →
    O.rhsWith qa (.has_type Q (.Env tys vars) v t) = true → RV NoRel v v
  | 0, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, tys, vars, v, t, hk, ht, hq, h => by
    have ih := free_has_type hPl (qa := qa) k
    cases ht with
    | tpNone hl =>
      simp only [Oracle.rhsWith, env_types] at h
      split at h
      · rename_i hl'
        rw [hl] at hl'
        cases hl'
      · cases v <;> first | exact .scalar rfl | simp at h
    | @tpSome _ x y u uenv hl hu =>
      simp only [Oracle.rhsWith, env_types] at h
      split at h
      · rename_i hl'
        rw [hl] at hl'
        cases hl'
        rw [Oracle.rhs_has_type_eq] at h
        have hs := Oracle.tparam_sizeOf (env := Env.Env tys vars) hl
        exact ih uenv [] v u (by omega) hu hq h
      · rename_i hl'
        simp [hl] at hl'
    | tuple hts =>
      simp only [Oracle.rhsWith] at h
      cases v <;> try simp at h
      rename_i vs
      exact .tuple (hq (.have_types Q (.Env tys vars) vs _) ⟨rfl, rfl, rfl, rfl, rfl⟩ hts
        (by simp only [meas, Value.TupleV.sizeOf_spec]; omega) h)
    | set hu =>
      simp only [Oracle.rhsWith, env_types] at h
      cases v <;> try simp at h
      rename_i base xs
      exact .set (hq (.all_have_type Q (.Env tys vars) xs _) ⟨rfl, rfl, rfl, rfl, rfl⟩ hu
        (by simp only [meas, Value.SetV.sizeOf_spec]; omega) h.2.1)
    | bag hu =>
      simp only [Oracle.rhsWith, env_types] at h
      cases v <;> try simp at h
      rename_i base xs
      exact .bag (hq (.bag_has_type Q (.Env tys vars) xs _) ⟨rfl, rfl, rfl, rfl, rfl⟩ hu
        (by simp only [meas, Value.BagV.sizeOf_spec]; omega) h.2.1)
    | map hu hw =>
      simp only [Oracle.rhsWith, env_types] at h
      cases v <;> try simp at h
      rename_i kt vt xs d
      exact .map (hq (.map_has_type Q (.Env tys vars) xs _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hu, hw⟩
          (by simp only [meas, Value.MapV.sizeOf_spec]; omega) h.2.2.1)
        (hq (.has_type Q (.Env tys vars) d _) ⟨rfl, rfl, rfl, rfl, rfl⟩ hw
          (by simp only [meas, Value.MapV.sizeOf_spec]; omega) h.2.1)
    | sigma hps hr =>
      simp only [Oracle.rhsWith] at h
      cases v <;> try simp at h
      rename_i vs
      exact .tuple (hq (.sigma_has_type Q (.Env tys vars) vs _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hps, hr⟩
        (by simp only [meas, Value.TupleV.sizeOf_spec]; omega) h)
    | adt hargs =>
      cases Q with
      | Program fs cs ss is eq ft =>
      simp only [Oracle.rhsWith, env_types] at h
      cases v <;> try simp at h
      rename_i c tps vs
      split at h
      · rename_i c0 s2 fields hc
        split at h
        · rename_i s1 tparams inv eqs hs
          have hf := hPl.1 _ _ _ (lookup_ctor_mem hc)
          simp only [Bool.and_eq_true] at h
          exact .adt (hq (.params_have_types (.Program fs cs ss is eq ft)
              (.Env (bind_types tparams _ tys) []) vs fields) ⟨rfl, rfl, rfl, rfl, rfl⟩
            (fun x t h => (hf x t h).tyOk_bind hargs) (by simp only [meas, Value.ADTV.sizeOf_spec]; omega)
            h.2.1)
        · simp at h
      · simp at h
    | _ => cases v <;> first | exact .scalar rfl | simp [Oracle.rhsWith, prim_has_type] at h

/-- The questions of plain types hold only of values that hold no expressions, where the questions
about smaller values do. -/
theorem free_rhs {Q : Program} (hPl : PlainProg Q) {qa : Question → Bool} :
    ∀ q, Corr Q Q q q → PQ q → FreeBelow qa Q (meas q) → O.rhsWith qa q = true → Free q := by
  intro q hc hq hb h
  cases q <;> try exact False.elim hq
  case has_type Q0 e v t =>
    obtain ⟨rfl, -, -, -, -⟩ := hc
    obtain ⟨tys, vars⟩ := e
    exact free_has_type hPl _ tys vars v t (Nat.lt_succ_self _) hq hb h
  case have_types Q0 e vs ts =>
    obtain ⟨rfl, -, -, -, -⟩ := hc
    cases vs with
    | nil => exact .nil
    | cons v rest =>
      cases ts with
      | nil => simp [Oracle.rhsWith] at h
      | cons t more =>
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        exact .cons (hb (.has_type Q e v t) ⟨rfl, rfl, rfl, rfl, rfl⟩ (hq t List.mem_cons_self)
            (by simp only [meas, List.cons.sizeOf_spec]; omega) h.1)
          (hb (.have_types Q e rest more) ⟨rfl, rfl, rfl, rfl, rfl⟩
            (fun t' h => hq t' (List.mem_cons_of_mem _ h)) (by simp only [meas, List.cons.sizeOf_spec]; omega) h.2)
  case params_have_types Q0 e vs ps =>
    obtain ⟨rfl, -, -, -, -⟩ := hc
    cases vs with
    | nil => exact .nil
    | cons v rest =>
      cases ps with
      | nil => simp [Oracle.rhsWith] at h
      | cons p more =>
        obtain ⟨x, t⟩ := p
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        exact .cons (hb (.has_type Q e v t) ⟨rfl, rfl, rfl, rfl, rfl⟩ (hq x t List.mem_cons_self)
            (by simp only [meas, List.cons.sizeOf_spec]; omega) h.1)
          (hb (.params_have_types Q (env_bind e x v) rest more) ⟨rfl, rfl, rfl, rfl, rfl⟩
            (by simp only [PQ, env_types_bind]; exact fun y t' h => hq y t' (List.mem_cons_of_mem _ h))
            (by simp only [meas, List.cons.sizeOf_spec]; omega) h.2)
  case all_have_type Q0 e vs t =>
    obtain ⟨rfl, -, -, -, -⟩ := hc
    cases vs with
    | nil => exact .nil
    | cons v rest =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      exact .cons (hb (.has_type Q e v t) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec]; omega) h.1)
        (hb (.all_have_type Q e rest t) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec]; omega) h.2)
  case bag_has_type Q0 e xs t =>
    obtain ⟨rfl, -, -, -, -⟩ := hc
    cases xs with
    | nil => exact .nil
    | cons x rest =>
      obtain ⟨x, n⟩ := x
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      exact .cons (hb (.has_type Q e x t) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec]; omega) h.1.2)
        (hb (.bag_has_type Q e rest t) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec]; omega) h.2)
  case map_has_type Q0 e xs t u =>
    obtain ⟨rfl, -, -, -, -, -⟩ := hc
    cases xs with
    | nil => exact .nil
    | cons x rest =>
      obtain ⟨k, w⟩ := x
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      exact .cons (hb (.has_type Q e k t) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq.1
          (by simp only [meas, List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec]; omega) h.1.1)
        (hb (.has_type Q e w u) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq.2
          (by simp only [meas, List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec]; omega) h.1.2)
        (hb (.map_has_type Q e rest t u) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec]; omega) h.2)
  case sigma_has_type Q0 e vs ps r =>
    obtain ⟨rfl, -, -, -, -, -⟩ := hc
    cases ps with
    | nil =>
      cases vs with
      | nil => simp [Oracle.rhsWith] at h
      | cons v rest =>
        cases rest with
        | cons => simp [Oracle.rhsWith] at h
        | nil =>
          simp only [Oracle.rhsWith] at h
          exact .cons (hb (.has_type Q e v r) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq.2
            (by simp only [meas, List.cons.sizeOf_spec]; omega) h) .nil
    | cons p more =>
      obtain ⟨x, t⟩ := p
      cases vs with
      | nil => simp [Oracle.rhsWith] at h
      | cons v rest =>
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        exact .cons (hb (.has_type Q e v t) ⟨rfl, rfl, rfl, rfl, rfl⟩ (hq.1 x t List.mem_cons_self)
            (by simp only [meas, List.cons.sizeOf_spec]; omega) h.1)
          (hb (.sigma_has_type Q (env_bind e x v) rest more r) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by simp only [PQ, env_types_bind]; exact ⟨fun y t' h => hq.1 y t' (List.mem_cons_of_mem _ h), hq.2⟩)
            (by simp only [meas, List.cons.sizeOf_spec]; omega) h.2)

/-- A sound oracle says the questions of plain types, in a program of plain sorts without equalities
of sorts, only of values that hold no expressions. -/
theorem free_all (hO : O.Sound) {Q : Program} (hPl : PlainProg Q)
    (hEq : ∀ c, sort_equality Q c = none) :
    ∀ N q, Corr Q Q q q → PQ q → meas q < N → O.answer q = true → Free q
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, q, hc, hq, _, h => by
    have e := ((typesAt_all hO (meas q + 1)).1 Q hPl hEq q q hc hq (Nat.lt_succ_self _)).2
    rw [e] at h
    exact free_rhs hPl q hc hq (fun r hr hpr hmr h' => free_all hO hPl hEq N r hr hpr (by omega) h') h

/-- **Values of plain types hold no expressions.** Values that a sound oracle gives parameters whose
checks run no code, in a program of plain sorts without equalities of sorts, are related to
themselves by every relation. -/
theorem rvs_of_params_have_types (hO : O.Sound) {Q : Program} (hPl : PlainProg Q)
    (hEq : ∀ c, sort_equality Q c = none) {penv : Env} {vs : List Value} {ps : List Param}
    (hps : TyOkPs (env_types penv) ps) (h : O.params_have_types Q penv vs ps = true)
    (R : Expr → Expr → Prop) : RVs R vs vs :=
  RVs.mono (fun _ _ h => False.elim h)
    (free_all hO hPl hEq _ (.params_have_types Q penv vs ps) ⟨rfl, rfl, rfl, rfl, rfl⟩ hps
      (Nat.lt_succ_self _) h)

end Inox.InputNorm
