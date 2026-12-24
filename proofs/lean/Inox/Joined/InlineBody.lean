/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BodySteps
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The calls in the bodies of the functions of the input, as their bodies

The body of a function of the input may call a function that the query has no function for, as
none of its terms mentions it: the invariant `p.v > 0` of a datatype may be the call
`isPositive(p.v)`. `inlBody` reads such a call as the body of the function that it calls, where the
arguments are given names: `let x = p.v; x > 0`. It evaluates as the call does, with less fuel
(`inlE_le`), and so stands for the body (`inlBody_to`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.FMono
open Inox.Bridge (Le Le.ok Le.stuck Le.refl)

/-- The lets of the names `ys` for the expressions `as` around `e`. -/
def argLets : List Id → List Expr → Expr → Expr
  | y :: ys, a :: as, e => .Let y a (argLets ys as e)
  | _, _, e => e

/-- `n` names for the arguments of the call of a function of the parameters `xs`, none of `used`. -/
def argNames (n : Nat) (used : List Id) (xs : List Id) : Option (List Id) :=
  let ys := xs.map fun x => x ++ "$" ++ toString n
  if ys.Nodup ∧ ∀ y ∈ ys, y ∉ used then some ys else none

mutual
/-- The expression `e` at the names that `σ` gives its variables, in which the calls of the functions of
`fs` are their bodies, `n` deep, but for those that `keep` accepts: `none` where `e` has other
constructs than those of predicates on the fields of values. -/
def inlE (fs : List FunDef) (keep : Id → Bool) : Nat → List (Id × Id) → Expr → Option Expr
  | _, σ, .Variable x => (σ.lookup x).map .Variable
  | _, _, .IntegerLiteral i => some (.IntegerLiteral i)
  | _, _, .BooleanLiteral b => some (.BooleanLiteral b)
  | _, _, .StringLiteral s => some (.StringLiteral s)
  | _, _, .BVLiteral s w x => some (.BVLiteral s w x)
  | n, σ, .ADTSelector a f => (inlE fs keep n σ a).map (.ADTSelector · f)
  | n, σ, .IsConstructor a c => (inlE fs keep n σ a).map (.IsConstructor · c)
  | n, σ, .Not a => (inlE fs keep n σ a).map .Not
  | n, σ, .Plus a b => (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.Plus a')
  | n, σ, .Minus a b => (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.Minus a')
  | n, σ, .Times a b => (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.Times a')
  | n, σ, .LessThan a b => (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.LessThan a')
  | n, σ, .GreaterThan a b =>
    (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.GreaterThan a')
  | n, σ, .LessEquals a b =>
    (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.LessEquals a')
  | n, σ, .GreaterEquals a b =>
    (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.GreaterEquals a')
  | n, σ, .Equals a b => (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.Equals a')
  | n, σ, .Implies a b => (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.Implies a')
  | n, σ, .Assume a b => (inlE fs keep n σ a).bind fun a' => (inlE fs keep n σ b).map (.Assume a')
  | n, σ, .IfExpr c a b => (inlE fs keep n σ c).bind fun c' => (inlE fs keep n σ a).bind fun a' =>
      (inlE fs keep n σ b).map (.IfExpr c' a')
  | n, σ, .And es => (inlL fs keep n σ es).map .And
  | n, σ, .Or es => (inlL fs keep n σ es).map .Or
  | n, σ, .FunctionInvocation f tps es => match inlL fs keep n σ es with
    | none => none
    | some es' =>
      if keep f then if tps.isEmpty then some (.FunctionInvocation f [] es') else none
      else match n, lookup_fun fs f with
        | n + 1, .Ok (.FunDef _ _ ps _ _ body) =>
          if ps.length = es'.length then
            match argNames n (σ.map Prod.snd) ps with
            | some ys => (inlE fs keep n (ps.zip ys) body).map (argLets ys es')
            | none => none
          else none
        | _, _ => none
  | _, _, _ => none
termination_by n _ e => (n, sizeOf e)

/-- `inlE` of each expression. -/
def inlL (fs : List FunDef) (keep : Id → Bool) : Nat → List (Id × Id) → List Expr → Option (List Expr)
  | _, _, [] => some []
  | n, σ, e :: es => match inlE fs keep n σ e, inlL fs keep n σ es with
    | some e', some es' => some (e' :: es')
    | _, _ => none
termination_by n _ es => (n, sizeOf es)
end

/-- The variables that `σ` names have the same values in `v1` as their names in `v2`. -/
def SameVars (σ : List (Id × Id)) (v1 v2 : List Binding) : Prop :=
  ∀ x y, σ.lookup x = some y → lookup_var v1 x = lookup_var v2 y

theorem lookup_snd_mem {σ : List (Id × Id)} {x y : Id} (h : σ.lookup x = some y) :
    y ∈ σ.map Prod.snd := by
  induction σ with
  | nil => simp at h
  | cons p σ ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- A new name doesn't change the values of the others. -/
theorem SameVars.bind {σ : List (Id × Id)} {v1 v2 : List Binding} (h : SameVars σ v1 v2) {y : Id}
    (hy : y ∉ σ.map Prod.snd) (v : Value) : SameVars σ v1 (.Binding y v :: v2) := by
  intro x z hz
  have hne : z ≠ y := fun e => hy (e ▸ lookup_snd_mem hz)
  rw [h x z hz, lookup_var, dite_eq_right hne]

variable {A : Asm} {O : Oracle} {P : Program} {n m : Int}

/-- The values `vs` bound to the names `ys`, the last one first. -/
def bindNames : List Id → List Value → List Binding → List Binding
  | y :: ys, w :: vs, bs => bindNames ys vs (.Binding y w :: bs)
  | _, _, bs => bs

theorem bindNames_other : ∀ {ys : List Id} {vs : List Value} {bs : List Binding} {y : Id}, y ∉ ys →
    lookup_var (bindNames ys vs bs) y = lookup_var bs y
  | [], _, _, _, _ => by simp [bindNames]
  | _ :: _, [], _, _, _ => by simp [bindNames]
  | z :: ys, w :: vs, bs, y, h => by
    simp only [List.mem_cons, not_or] at h
    rw [bindNames, bindNames_other h.2, lookup_var, dite_eq_right h.1]

/-- The names of the values that a call binds to its parameters have these values. -/
theorem bindNames_params : ∀ {xs ys : List Id} {vs : List Value} {bs v2 : List Binding}, ys.Nodup →
    xs.length = ys.length → bind_all xs vs = .Ok bs → SameVars (xs.zip ys) bs (bindNames ys vs v2)
  | [], _, _, _, _, _, _, _ => fun _ _ h => by simp at h
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hb => by simp [bind_all] at hb
  | a :: xs, b :: ys, v :: vs, bs, v2, hn, hl, hb => by
    intro x y h
    have hn := List.nodup_cons.mp hn
    rw [bind_all] at hb
    split at hb
    · next bs1 hbs =>
      cases hb
      rw [List.zip_cons_cons, List.lookup_cons] at h
      rw [bindNames, lookup_var]
      by_cases hx : x = a
      · subst hx
        simp only [BEq.rfl, Option.some.injEq] at h
        subst h
        rw [bindNames_other hn.1]
        simp [lookup_var]
      · rw [show (x == a) = false by simpa using hx] at h
        rw [dite_eq_right hx]
        exact bindNames_params hn.2 (by simpa using hl) hbs x y h
    · cases hb
    · cases hb

/-- The lets of names for the arguments of a call evaluate them, as the call does, and bind them. -/
theorem lets_le {t1 t2 : List TypeBinding} {v1 : List Binding} {σ : List (Id × Id)} {e' : Expr} :
    ∀ {es es' : List Expr} {ys : List Id} {v2 : List Binding} {k : List Value → Result Value},
      es.length = es'.length →
      ys.length = es'.length → SameVars σ v1 v2 → (∀ y ∈ ys, y ∉ σ.map Prod.snd) →
      (∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A noGraph O P n (.Env t1 v1) p.1) (fevalA A noGraph O P m (.Env t2 v2) p.2)) →
      (∀ vs, vs.length = ys.length →
        Le (k vs) (fevalA A noGraph O P m (.Env t2 (bindNames ys vs v2)) e')) →
      Le (match feval_listA A noGraph O P n (.Env t1 v1) es with
        | .Ok vs => k vs | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        (fevalA A noGraph O P m (.Env t2 v2) (argLets ys es' e'))
  | [], [], [], v2, _, _, _, _, _, _, hk => by
    simp only [feval_listA, argLets]
    exact hk [] rfl
  | [], [], _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | e :: es, a :: es', y :: ys, v2, k, hl, hl', hS, hf, he, hk => by
    rw [feval_listA, argLets, fevalA]
    rcases he (e, a) (by simp) v2 hS with h | h
    · simp only at h; rw [h]; exact .inl rfl
    · simp only at h; rw [h]
      cases hv : fevalA A noGraph O P n (.Env t1 v1) e with
      | Stuck => exact Le.refl _
      | OutOfFuel => exact Le.refl _
      | Ok v =>
        have := lets_le (t1 := t1) (t2 := t2) (v1 := v1) (σ := σ) (e' := e') (k := fun vs => k (v :: vs))
          (es := es) (es' := es') (ys := ys) (v2 := .Binding y v :: v2) (by simpa using hl)
          (by simpa using hl') (hS.bind (hf y (by simp)) v)
          (fun z hz => hf z (List.mem_cons_of_mem _ hz))
          (fun p hp => he p (by simp [hp])) (fun vs hvs => hk (v :: vs) (by simp [hvs]))
        simp only [env_bind]
        cases hvs : feval_listA A noGraph O P n (.Env t1 v1) es with
        | Ok vs => rw [hvs] at this; exact this
        | Stuck => rw [hvs] at this; exact this
        | OutOfFuel => exact .inl rfl

theorem inlL_length {fs : List FunDef} {keep : Id → Bool} {d : Nat} {σ : List (Id × Id)} :
    ∀ {es es' : List Expr}, inlL fs keep d σ es = some es' → es.length = es'.length
  | [], _, h => by simp only [inlL, Option.some.injEq] at h; subst h; rfl
  | e :: es, _, h => by
    rw [inlL] at h
    split at h
    · next hs => cases h; simp [inlL_length hs]
    · cases h

theorem inlL_zip {fs : List FunDef} {keep : Id → Bool} {d : Nat} {σ : List (Id × Id)} :
    ∀ {es es' : List Expr}, inlL fs keep d σ es = some es' → ∀ p ∈ es.zip es',
      inlE fs keep d σ p.1 = some p.2
  | [], _, h, p, hp => by simp at hp
  | e :: es, _, h, p, hp => by
    rw [inlL] at h
    split at h
    · next he hs =>
      cases h
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact he
      · exact inlL_zip hs p hp
    · cases h

theorem inl_list_le {E1 E2 : Env} : ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', Le (fevalA A noGraph O P n E1 p.1) (fevalA A noGraph O P m E2 p.2)) →
    Le (feval_listA A noGraph O P n E1 es) (feval_listA A noGraph O P m E2 es')
  | [], [], _, _ => by simp only [feval_listA]; exact Le.refl _
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | e :: es, a :: es', hl, h => by
    rw [feval_listA, feval_listA]
    le_step (h (e, a) (by simp))
    le_step (inl_list_le (by simpa using hl) fun p hp => h p (by simp [hp]))
    exact Le.refl _

theorem inl_bool_le {E1 E2 : Env} {a b : Expr}
    (h : Le (fevalA A noGraph O P n E1 a) (fevalA A noGraph O P m E2 b)) :
    Le (feval_boolA A noGraph O P n E1 a) (feval_boolA A noGraph O P m E2 b) := by
  rw [feval_boolA, feval_boolA]; le_step h; exact Le.refl _

theorem inl_and_le {E1 E2 : Env} : ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', Le (fevalA A noGraph O P n E1 p.1) (fevalA A noGraph O P m E2 p.2)) →
    Le (feval_andA A noGraph O P n E1 es) (feval_andA A noGraph O P m E2 es')
  | [], [], _, _ => by simp only [feval_andA]; exact Le.refl _
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | e :: es, a :: es', hl, h => by
    rw [feval_andA, feval_andA]
    le_step (inl_bool_le (h (e, a) (by simp)))
    split
    · exact inl_and_le (by simpa using hl) fun p hp => h p (by simp [hp])
    · exact Le.refl _

theorem inl_or_le {E1 E2 : Env} : ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', Le (fevalA A noGraph O P n E1 p.1) (fevalA A noGraph O P m E2 p.2)) →
    Le (feval_orA A noGraph O P n E1 es) (feval_orA A noGraph O P m E2 es')
  | [], [], _, _ => by simp only [feval_orA]; exact Le.refl _
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | e :: es, a :: es', hl, h => by
    rw [feval_orA, feval_orA]
    le_step (inl_bool_le (h (e, a) (by simp)))
    split
    · exact Le.refl _
    · exact inl_or_le (by simpa using hl) fun p hp => h p (by simp [hp])

theorem bind_all_some : ∀ {xs : List Id} {vs : List Value}, xs.length = vs.length →
    ∃ bs, bind_all xs vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: xs, v :: vs, h => by
    obtain ⟨bs, hb⟩ := bind_all_some (xs := xs) (vs := vs) (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hb]⟩

theorem argNames_spec {d : Nat} {used xs ys : List Id} (h : argNames d used xs = some ys) :
    ys.Nodup ∧ (∀ y ∈ ys, y ∉ used) ∧ ys.length = xs.length := by
  unfold argNames at h
  dsimp only at h
  split at h
  · next hc => cases h; exact ⟨hc.1, hc.2, by simp⟩
  · cases h

set_option maxHeartbeats 1000000 in
/-- An expression evaluates as the one of `inlE`, up to the fuel. -/
theorem inlE_le (hO : O.Sound) {fs : List FunDef}
    (hP : ∃ cs ss is eq ft, P = .Program fs cs ss is eq ft) {keep : Id → Bool} :
    ∀ (d s : Nat) (e : Expr), sizeOf e < s → ∀ {σ : List (Id × Id)} {e' : Expr},
      inlE fs keep d σ e = some e' → ∀ {n m : Int}, n ≤ m → ∀ {t1 t2 : List TypeBinding}
        {v1 v2 : List Binding}, SameVars σ v1 v2 →
        Le (fevalA A noGraph O P n (.Env t1 v1) e) (fevalA A noGraph O P m (.Env t2 v2) e') := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro s
  induction s with
  | zero => intro e h; omega
  | succ s ih =>
  intro e hs σ e' h n m hnm t1 t2 v1 v2 hS
  have hl : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs keep d σ es = some es' →
      ∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A noGraph O P n (.Env t1 v1) p.1) (fevalA A noGraph O P m (.Env t2 v2) p.2) := by
    intro es es' hes hi p hp v2 hS
    have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).1
    exact ih p.1 (by omega) (inlL_zip hi p hp) hnm hS
  have hve : ∀ a b, Inox.Bridge.VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  cases e <;> simp only [inlE, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
    Option.some.injEq] at h
  case Variable x =>
    obtain ⟨y, hy, rfl⟩ := h
    rw [fevalA, fevalA]
    simp only [env_vars]
    rw [hS x y hy]
    exact Le.refl _
  case FunctionInvocation f tps es =>
    simp only [Expr.FunctionInvocation.sizeOf_spec] at hs
    split at h
    · cases h
    next es' hes =>
    have hlen := inlL_length hes
    have hz := hl (by omega) hes
    split at h
    · split at h
      · next ht =>
        cases h
        obtain rfl : tps = [] := by simpa using ht
        rw [fevalA, fevalA]
        le_step (inl_list_le hlen fun p hp => hz p hp v2 hS)
        simp only [env_types]
        rw [Inox.Lowered.fcall_nil_tenv f t1, Inox.Lowered.fcall_nil_tenv f t2]
        exact fcall_mono_all hO hnm _ _ _ _
      · cases h
    · split at h
      · next d f0 tparams ps pts rt body hf =>
        split at h
        · next hps =>
          split at h
          · next ys hys =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hn, hfr, hyl⟩ := argNames_spec hys
            rw [fevalA]
            refine lets_le hlen (hyl.trans hps) hS hfr hz ?_
            intro vs hvs
            by_cases h0 : n ≤ 0
            · rw [fcallA, dite_eq_left_of_eq_true (eq_true h0)]; exact .inl rfl
            · obtain ⟨cs, ss, is, eq, ft, rfl⟩ := hP
              rw [fcallA, dite_eq_right_of_eq_false (eq_false h0)]
              simp only [hf, env_types]
              cases hbs : bind_all ps vs with
              | Ok bs =>
                exact ihd d (Nat.lt_succ_self d) _ body (Nat.lt_succ_self _) hb' (by omega)
                  (bindNames_params hn hyl.symm hbs)
              | Stuck =>
                exact absurd hbs (by
                  obtain ⟨bs, h⟩ := bind_all_some (hvs.trans hyl).symm
                  rw [h]; simp)
              | OutOfFuel => exact .inl rfl
          · cases h
        · cases h
      · cases h
  case And es =>
    simp only [Expr.And.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact inl_and_le (inlL_length hes) fun p hp => hl (by omega) hes p hp v2 hS
  case Or es =>
    simp only [Expr.Or.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact inl_or_le (inlL_length hes) fun p hp => hl (by omega) hes p hp v2 hS
  case IfExpr c a b =>
    simp only [Expr.IfExpr.sizeOf_spec] at hs
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih c (by omega) hc hnm hS))
    split
    · exact ih a (by omega) ha hnm hS
    · exact ih b (by omega) hb hnm hS
  case IntegerLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BooleanLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case StringLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BVLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case ADTSelector a f =>
    simp only [Expr.ADTSelector.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ih a (by omega) ha hnm hS)
    exact Le.refl _
  case IsConstructor a c =>
    simp only [Expr.IsConstructor.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ih a (by omega) ha hnm hS)
    exact Le.refl _
  case Not a =>
    simp only [Expr.Not.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih a (by omega) ha hnm hS))
    exact Le.refl _
  case Equals a b =>
    simp only [Expr.Equals.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ih a (by omega) ha hnm hS)
    le_step (ih b (by omega) hb hnm hS)
    le_step (hve _ _)
    exact Le.refl _
  case Implies a b =>
    simp only [Expr.Implies.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih a (by omega) ha hnm hS))
    split
    · le_step (inl_bool_le (ih b (by omega) hb hnm hS))
      exact Le.refl _
    · exact Le.refl _
  case Assume a b =>
    simp only [Expr.Assume.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih a (by omega) ha hnm hS))
    split
    · exact ih b (by omega) hb hnm hS
    · exact Le.refl _
  all_goals
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Expr.Plus.sizeOf_spec, Expr.Minus.sizeOf_spec, Expr.Times.sizeOf_spec,
      Expr.LessThan.sizeOf_spec, Expr.GreaterThan.sizeOf_spec, Expr.LessEquals.sizeOf_spec,
      Expr.GreaterEquals.sizeOf_spec] at hs
    rw [fevalA, fevalA]
    le_step (ih _ (by omega) ha hnm hS)
    le_step (ih _ (by omega) hb hnm hS)
    exact Le.refl _

/-- As `lets_le`, the other way around. -/
theorem lets_ge {t1 t2 : List TypeBinding} {v1 : List Binding} {σ : List (Id × Id)} {e' : Expr} :
    ∀ {es es' : List Expr} {ys : List Id} {v2 : List Binding} {k : List Value → Result Value},
      es.length = es'.length →
      ys.length = es'.length → SameVars σ v1 v2 → (∀ y ∈ ys, y ∉ σ.map Prod.snd) →
      (∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A noGraph O P m (.Env t2 v2) p.2) (fevalA A noGraph O P n (.Env t1 v1) p.1)) →
      (∀ vs, vs.length = ys.length →
        Le (fevalA A noGraph O P m (.Env t2 (bindNames ys vs v2)) e') (k vs)) →
      Le (fevalA A noGraph O P m (.Env t2 v2) (argLets ys es' e'))
        (match feval_listA A noGraph O P n (.Env t1 v1) es with
        | .Ok vs => k vs | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
  | [], [], [], v2, _, _, _, _, _, _, hk => by
    simp only [feval_listA, argLets]
    exact hk [] rfl
  | [], [], _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | e :: es, a :: es', y :: ys, v2, k, hl, hl', hS, hf, he, hk => by
    rw [feval_listA, argLets, fevalA]
    rcases he (e, a) (by simp) v2 hS with h | h
    · simp only at h; rw [h]; exact .inl rfl
    · simp only at h; rw [h]
      cases hv : fevalA A noGraph O P m (.Env t2 v2) a with
      | Stuck => exact Le.refl _
      | OutOfFuel => exact Le.refl _
      | Ok v =>
        have := lets_ge (t1 := t1) (t2 := t2) (v1 := v1) (σ := σ) (e' := e') (k := fun vs => k (v :: vs))
          (es := es) (es' := es') (ys := ys) (v2 := .Binding y v :: v2) (by simpa using hl)
          (by simpa using hl') (hS.bind (hf y (by simp)) v)
          (fun z hz => hf z (List.mem_cons_of_mem _ hz))
          (fun p hp => he p (by simp [hp])) (fun vs hvs => hk (v :: vs) (by simp [hvs]))
        simp only [env_bind]
        cases hvs : feval_listA A noGraph O P n (.Env t1 v1) es with
        | Ok vs => rw [hvs] at this; exact this
        | Stuck => rw [hvs] at this; exact this
        | OutOfFuel => rw [hvs] at this; exact this

theorem mem_zip_flip {α β : Type} {xs : List α} {ys : List β} {p : β × α} (h : p ∈ ys.zip xs) :
    (p.2, p.1) ∈ xs.zip ys := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip] at he
  subst he
  exact List.mem_iff_getElem.mpr ⟨i, by
    rw [List.length_zip] at hi ⊢; omega, by simp⟩

set_option maxHeartbeats 1000000 in
/-- The expression of `inlE` evaluates as the one that it is of, with the fuel of the calls that it has
as bodies. -/
theorem inlE_ge (hO : O.Sound) {fs : List FunDef}
    (hP : ∃ cs ss is eq ft, P = .Program fs cs ss is eq ft) {keep : Id → Bool} :
    ∀ (d s : Nat) (e : Expr), sizeOf e < s → ∀ {σ : List (Id × Id)} {e' : Expr},
      inlE fs keep d σ e = some e' → ∀ {n m : Int}, 0 ≤ m → m + d ≤ n → ∀ {t1 t2 : List TypeBinding}
        {v1 v2 : List Binding}, SameVars σ v1 v2 →
        Le (fevalA A noGraph O P m (.Env t2 v2) e') (fevalA A noGraph O P n (.Env t1 v1) e) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro s
  induction s with
  | zero => intro e h; omega
  | succ s ih =>
  intro e hs σ e' h n m hm0 hnm t1 t2 v1 v2 hS
  have hl : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs keep d σ es = some es' →
      ∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A noGraph O P m (.Env t2 v2) p.2) (fevalA A noGraph O P n (.Env t1 v1) p.1) := by
    intro es es' hes hi p hp v2 hS
    have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).1
    exact ih p.1 (by omega) (inlL_zip hi p hp) hm0 hnm hS
  have hmn : m ≤ n := by omega
  have hve : ∀ a b, Inox.Bridge.VeLe O P m n a b := Inox.Bridge.value_eq_mono_all hO hmn
  cases e <;> simp only [inlE, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
    Option.some.injEq] at h
  case Variable x =>
    obtain ⟨y, hy, rfl⟩ := h
    rw [fevalA, fevalA]
    simp only [env_vars]
    rw [hS x y hy]
    exact Le.refl _
  case FunctionInvocation f tps es =>
    simp only [Expr.FunctionInvocation.sizeOf_spec] at hs
    split at h
    · cases h
    next es' hes =>
    have hlen := inlL_length hes
    have hz := hl (by omega) hes
    split at h
    · split at h
      · next ht =>
        cases h
        obtain rfl : tps = [] := by simpa using ht
        rw [fevalA, fevalA]
        le_step (inl_list_le hlen.symm fun p hp => hz _ (mem_zip_flip hp) v2 hS)
        simp only [env_types]
        rw [Inox.Lowered.fcall_nil_tenv f t1, Inox.Lowered.fcall_nil_tenv f t2]
        exact fcall_mono_all hO hmn _ _ _ _
      · cases h
    · split at h
      · next d f0 tparams ps pts rt body hf =>
        split at h
        · next hps =>
          split at h
          · next ys hys =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hn, hfr, hyl⟩ := argNames_spec hys
            rw [fevalA]
            refine lets_ge hlen (hyl.trans hps) hS hfr hz ?_
            intro vs hvs
            have h0 : ¬ n ≤ 0 := by push_cast at hnm; omega
            · obtain ⟨cs, ss, is, eq, ft, rfl⟩ := hP
              rw [fcallA, dite_eq_right_of_eq_false (eq_false h0)]
              simp only [hf, env_types]
              cases hbs : bind_all ps vs with
              | Ok bs =>
                exact ihd d (Nat.lt_succ_self d) _ body (Nat.lt_succ_self _) hb' hm0 (by push_cast at hnm; omega)
                  (bindNames_params hn hyl.symm hbs)
              | Stuck =>
                exact absurd hbs (by
                  obtain ⟨bs, h⟩ := bind_all_some (hvs.trans hyl).symm
                  rw [h]; simp)
              | OutOfFuel =>
                exact absurd hbs (by
                  obtain ⟨bs, h⟩ := bind_all_some (hvs.trans hyl).symm
                  rw [h]; simp)
          · cases h
        · cases h
      · cases h
  case And es =>
    simp only [Expr.And.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact inl_and_le (inlL_length hes).symm fun p hp =>
      hl (by omega) hes _ (mem_zip_flip hp) v2 hS
  case Or es =>
    simp only [Expr.Or.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact inl_or_le (inlL_length hes).symm fun p hp =>
      hl (by omega) hes _ (mem_zip_flip hp) v2 hS
  case IfExpr c a b =>
    simp only [Expr.IfExpr.sizeOf_spec] at hs
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih c (by omega) hc hm0 hnm hS))
    split
    · exact ih a (by omega) ha hm0 hnm hS
    · exact ih b (by omega) hb hm0 hnm hS
  case IntegerLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BooleanLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case StringLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BVLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case ADTSelector a f =>
    simp only [Expr.ADTSelector.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ih a (by omega) ha hm0 hnm hS)
    exact Le.refl _
  case IsConstructor a c =>
    simp only [Expr.IsConstructor.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ih a (by omega) ha hm0 hnm hS)
    exact Le.refl _
  case Not a =>
    simp only [Expr.Not.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih a (by omega) ha hm0 hnm hS))
    exact Le.refl _
  case Equals a b =>
    simp only [Expr.Equals.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ih a (by omega) ha hm0 hnm hS)
    le_step (ih b (by omega) hb hm0 hnm hS)
    le_step (hve _ _)
    exact Le.refl _
  case Implies a b =>
    simp only [Expr.Implies.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih a (by omega) ha hm0 hnm hS))
    split
    · le_step (inl_bool_le (ih b (by omega) hb hm0 hnm hS))
      exact Le.refl _
    · exact Le.refl _
  case Assume a b =>
    simp only [Expr.Assume.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ih a (by omega) ha hm0 hnm hS))
    split
    · exact ih b (by omega) hb hm0 hnm hS
    · exact Le.refl _
  all_goals
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Expr.Plus.sizeOf_spec, Expr.Minus.sizeOf_spec, Expr.Times.sizeOf_spec,
      Expr.LessThan.sizeOf_spec, Expr.GreaterThan.sizeOf_spec, Expr.LessEquals.sizeOf_spec,
      Expr.GreaterEquals.sizeOf_spec] at hs
    rw [fevalA, fevalA]
    le_step (ih _ (by omega) ha hm0 hnm hS)
    le_step (ih _ (by omega) hb hm0 hnm hS)
    exact Le.refl _

/-- The body `b` of a function of the parameters `params`, in which the calls of functions of `fs` but
for those that `keep` accepts are their bodies (`inlE`), if it is one that `inlE` reads. -/
def inlBody (fs : List FunDef) (keep : Id → Bool) (params : List Id) (b : Expr) : Expr :=
  (inlE fs keep 20 (params.map fun x => (x, x)) b).getD b

theorem lookup_diag {xs : List Id} {x y : Id} (h : (xs.map fun x => (x, x)).lookup x = some y) :
    y = x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.map_cons, List.lookup_cons] at h
    split at h
    · next hx => cases h; exact (eq_of_beq hx).symm
    · exact ih h

/-- Where `b1` stands for the body of a function, so does it with its calls inlined. -/
theorem inlBody_to (hO : O.Sound) {S : LSig} {params ps : List Id} {ks : List LK} {k : LK}
    {b b1 : Expr} {fs : List FunDef} (hP : ∃ cs ss is eq ft, P = .Program fs cs ss is eq ft)
    (keep : Id → Bool) (h : BodyTo noGraph O P S params ks k b b1) :
    BodyTo noGraph O P S params ks k b (inlBody fs keep ps b1) := by
  unfold inlBody
  cases hi : inlE fs keep 20 (ps.map fun x => (x, x)) b1 with
  | none => exact h
  | some b2 =>
    intro A hA hl hK Cd tys vs bs hv hb fuel
    obtain ⟨h1, h2⟩ := h A hA hl hK Cd tys vs bs hv hb fuel
    have hle := inlE_le (A := A) hO hP 20 _ b1 (Nat.lt_succ_self _) hi (Int.le_refl fuel)
      (t1 := tys) (t2 := tys) (v1 := bs) (v2 := bs) fun x y hxy => by rw [lookup_diag hxy]
    refine ⟨fun v hv => let ⟨v1, hv1, hs⟩ := h1 v hv; ⟨v1, hle.ok hv1, hs⟩,
      fun hp => ⟨fun hs => hle.stuck ((h2 hp).1 hs), fun h0 hf => ?_⟩⟩
    have hge := inlE_ge (A := A) hO hP 20 _ b1 (Nat.lt_succ_self _) hi h0
      (Int.le_refl (fuel + (20 : Nat))) (t1 := tys) (t2 := tys) (v1 := bs) (v2 := bs)
      fun x y hxy => by rw [lookup_diag hxy]
    obtain ⟨m, hm, hr⟩ := ((h A hA hl hK Cd tys vs bs hv hb (fuel + (20 : Nat))).2 hp).2
      (by omega) (by rw [hge.resolve_left hf]; exact hf)
    exact ⟨m, hm, hr⟩

end Inox.Joined
