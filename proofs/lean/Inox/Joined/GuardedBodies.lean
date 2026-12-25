/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.Local
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# Bodies that check the refinement of their results

The body `let y := b in if p then y else error` has the result `y` of `b` only where the refinement `p`
of `y` holds (`guardBody`, `eval_guard`). `guardWrap` puts such a body in a closure of fresh
parameters `qs`: it binds the parameters `ps` of `b` and the parameters `xs` that `p` reads to the
arguments, one at a time, so that neither shadows the other (`eval_guardWrap`), and it has the type of
`b` where `p` is a predicate (`type_of_guardWrap`).
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## Bindings of variables to the values of others -/

/-- `let x₁ := z₁ in … let xₙ := zₙ in e`: binds each `xᵢ` to the value of `zᵢ`, one at a time. -/
def letVars : List Id → List Id → Expr → Expr
  | x :: xs, z :: zs, e => .Let x (.Variable z) (letVars xs zs e)
  | _, _, e => e

/-- The bindings of the variables `xs` to the values `vs`. -/
def bindsOf : List Id → List Value → List Binding
  | x :: xs, v :: vs => .Binding x v :: bindsOf xs vs
  | _, _ => []

theorem lookup_not_key {x z : Id} {v : Value} {vars : List Binding} (h : z ≠ x) :
    lookup_var (.Binding x v :: vars) z = lookup_var vars z := by
  simp [lookup_var, h]

theorem lookup_rev_append {z : Id} : ∀ {xs : List Id} {vs : List Value} {vars : List Binding},
    z ∉ xs → lookup_var ((bindsOf xs vs).reverse ++ vars) z = lookup_var vars z
  | [], _, _, _ => by simp [bindsOf]
  | _ :: _, [], _, _ => by simp [bindsOf]
  | x :: xs, v :: vs, vars, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [bindsOf, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [lookup_rev_append h.2, lookup_not_key h.1]

theorem lookup_bindsOf_not {z : Id} : ∀ {xs : List Id} {vs : List Value} {vars : List Binding},
    z ∉ xs → lookup_var (bindsOf xs vs ++ vars) z = lookup_var vars z
  | [], _, _, _ => by simp [bindsOf]
  | _ :: _, [], _, _ => by simp [bindsOf]
  | x :: xs, v :: vs, vars, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [bindsOf, List.cons_append]
    rw [lookup_not_key h.1, lookup_bindsOf_not h.2]

/-- `letVars` binds the variables to the values of the others, the last one first. -/
theorem eval_letVars {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding} {e : Expr} :
    ∀ {xs zs : List Id} {vs : List Value} {vars : List Binding}, xs.length = zs.length →
      (∀ x ∈ xs, x ∉ zs) → zs.map (lookup_var vars) = vs.map .Ok →
      eval O P g n (.Env tys vars) (letVars xs zs e) =
        eval O P g n (.Env tys ((bindsOf xs vs).reverse ++ vars)) e
  | [], [], vs, _, _, _, hv => by
    cases vs with
    | nil => simp [letVars, bindsOf]
    | cons => simp at hv
  | x :: xs, z :: zs, [], vars, _, _, hv => by simp at hv
  | x :: xs, z :: zs, v :: vs, vars, hl, hd, hv => by
    simp only [List.map_cons, List.cons.injEq] at hv
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hd' : ∀ x' ∈ xs, x' ∉ zs := fun x' hx hm =>
      hd x' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm)
    have hxz : ∀ z' ∈ zs, z' ≠ x := fun z' hm e =>
      hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hm)
    rw [letVars, eval, eval]
    simp only [env_vars, hv.1, env_bind]
    have hv' : zs.map (lookup_var (.Binding x v :: vars)) = vs.map .Ok := by
      rw [← hv.2]
      exact List.map_congr_left fun z' hm => lookup_not_key (hxz z' hm)
    rw [eval_letVars hl hd' hv']
    simp [bindsOf]
  | [], _ :: _, _, _, hl, _, _ | _ :: _, [], _, _, hl, _, _ => by simp at hl

theorem bindsOf_snoc {x : Id} {v : Value} : ∀ {a : List Id} {b : List Value}, a.length = b.length →
    bindsOf (a ++ [x]) (b ++ [v]) = bindsOf a b ++ [.Binding x v]
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [bindsOf, bindsOf_snoc h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem bindsOf_reverse : ∀ {xs : List Id} {vs : List Value}, xs.length = vs.length →
    (bindsOf xs.reverse vs.reverse).reverse = bindsOf xs vs
  | [], [], _ => rfl
  | x :: xs, v :: vs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.reverse_cons]
    rw [bindsOf_snoc (by simp [h])]
    simp [bindsOf, bindsOf_reverse h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem lookups_bindsOf : ∀ {qs : List Id} {vs : List Value} (vars : List Binding), qs.Nodup →
    qs.length = vs.length → qs.map (lookup_var (bindsOf qs vs ++ vars)) = vs.map .Ok
  | [], [], _, _, _ => rfl
  | q :: qs, v :: vs, vars, hn, hl => by
    simp only [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.map_cons, bindsOf, List.cons_append, List.cons.injEq]
    refine ⟨by simp [lookup_var], ?_⟩
    rw [← lookups_bindsOf vars hn.2 hl]
    exact List.map_congr_left fun z hz => lookup_not_key (fun e => hn.1 (e ▸ hz))
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl

/-- The body that has the result `y` of `b` where the refinement `p` of `y` holds, and none
elsewhere. -/
def guardBody (y : Id) (b p : Expr) : Expr := .Let y b (.IfExpr p (.Variable y) .Error)
/-- The body that checks the refinement `p` of the result of `b` has a result exactly where `b` has
one of which `p` evaluates to `true`. -/
theorem eval_guard {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {y : Id} {b p : Expr} {r : Value} :
    eval O P g n env (guardBody y b p) = .Ok r ↔
      eval O P g n env b = .Ok r ∧ eval O P g n (env_bind env y r) p = .Ok (.BoolV true) := by
  have hv : ∀ v, eval O P g n (env_bind env y v) (.Variable y) = .Ok v := fun v => by
    cases env; simp [eval, env_bind, env_vars, lookup_var]
  rw [guardBody, eval]
  constructor
  · intro h
    split at h <;> try cases h
    rename_i v hb
    rw [eval, eval_bool] at h
    split at h <;> try cases h
    rename_i c hc
    split at h
    · rename_i hct
      subst hct
      rw [hv] at h; cases h
      refine ⟨hb, ?_⟩
      revert hc; split <;> intro hc <;> simp_all
      rename_i w _; cases w <;> simp_all
    · simp [eval] at h
  · rintro ⟨hb, hp⟩
    rw [hb]; simp only
    rw [eval, eval_bool, hp]; simp only [dite_true]; exact hv r

/-- The body of an interpretation of the parameters `qs` that evaluates `b` where its parameters `ps`
are the arguments, and has its result `y` where the refinement `p` of the result, on the parameters
`xs`, holds of the arguments. `y0` keeps the result while `xs` are bound. -/
def guardWrap (ps qs xs : List Id) (y y0 : Id) (b p : Expr) : Expr :=
  .Let y0 (letVars ps.reverse qs.reverse b)
    (letVars xs.reverse qs.reverse (guardBody y (.Variable y0) p))

/-- `guardWrap` has a result where `b` has one, with the parameters `ps` bound to the arguments,
of which `p` evaluates to `true`, with the parameters `xs` bound to the arguments. -/
theorem eval_guardWrap {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {ps qs xs : List Id} {y y0 : Id} {b p : Expr} {vs : List Value} {vars : List Binding} {r : Value}
    (hq : qs.Nodup) (hl : qs.length = vs.length) (hps : ps.length = qs.length) (hxs : xs.length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs) :
    eval O P g n (.Env tys (bindsOf qs vs ++ vars)) (guardWrap ps qs xs y y0 b p) = .Ok r ↔
      eval O P g n (.Env tys (bindsOf ps vs ++ bindsOf qs vs ++ vars)) b = .Ok r ∧
        eval O P g n (.Env tys (.Binding y r :: bindsOf xs vs ++ .Binding y0 r :: bindsOf qs vs ++ vars)) p =
          .Ok (.BoolV true) := by
  have hlk := lookups_bindsOf vars hq hl
  have hr1 : qs.reverse.map (lookup_var (bindsOf qs vs ++ vars)) = vs.reverse.map .Ok := by
    rw [List.map_reverse, hlk, List.map_reverse]
  rw [guardWrap, eval, eval_letVars (by simp [hps]) (fun x hx hm => hpq x (List.mem_reverse.1 hx)
    (List.mem_reverse.1 hm)) hr1, bindsOf_reverse (hps.trans hl)]
  cases hb : eval O P g n (.Env tys (bindsOf ps vs ++ (bindsOf qs vs ++ vars))) b with
  | Ok v =>
    simp only [env_bind, List.append_assoc, hb]
    have hr2 : qs.reverse.map (lookup_var (.Binding y0 v :: (bindsOf qs vs ++ vars))) = vs.reverse.map .Ok := by
      rw [← hr1]
      exact List.map_congr_left fun z hz => lookup_not_key (fun e => hy0 (e ▸ List.mem_reverse.1 hz))
    rw [eval_letVars (by simp [hxs]) (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hr2,
      bindsOf_reverse (hxs.trans hl), eval_guard]
    have hv : eval O P g n (.Env tys (bindsOf xs vs ++ .Binding y0 v :: (bindsOf qs vs ++ vars)))
        (.Variable y0) = .Ok v := by
      rw [eval]; simp only [env_vars]
      rw [lookup_bindsOf_not hy0x]; simp [lookup_var]
    rw [hv]
    constructor
    · rintro ⟨h1, h2⟩; cases h1; exact ⟨rfl, by simpa [env_bind] using h2⟩
    · rintro ⟨h1, h2⟩; cases h1; exact ⟨rfl, by simpa [env_bind] using h2⟩
  | _ => simp [hb]

/-! ## The types of guarded bodies -/

/-- The type of the body that checks the refinement `p` of `y0`. -/
theorem type_of_guardBody {P gt sub ctx} {y y0 : Id} {p : Expr} {U : Ty} (hU : ctx_type ctx y0 = some U)
    (hp : is_type .BooleanType (type_of P gt sub (.Param y (erase U) :: ctx) p) = true) :
    type_of P gt sub ctx (guardBody y (.Variable y0) p) = some (erase (erase U)) := by
  have hv : ∀ c x, type_of P gt sub c (.Variable x) = erase_type (ctx_type c x) := fun c x => by rw [type_of]
  rw [guardBody, type_of, hv, hU]
  simp only [erase_type]
  rw [type_of]
  simp only [hp, is_error, hv, ctx_type, erase_type, dite_true, Bool.false_eq_true, dite_false]


/-- The context after `letVars`. -/
def varsCtx : List Id → List Ty → List Param → List Param
  | x :: xs, t :: ts, ctx => varsCtx xs ts (.Param x (erase t) :: ctx)
  | _, _, ctx => ctx

theorem ctx_type_cons_ne {x z : Id} {t : Ty} {ctx : List Param} (h : z ≠ x) :
    ctx_type (.Param x t :: ctx) z = ctx_type ctx z := by
  simp [ctx_type, h]

theorem type_of_letVars {P : Program} {gt : List Inst} {sub : List Param} {e : Expr} :
    ∀ {xs zs : List Id} {ts : List Ty} {ctx : List Param}, xs.length = zs.length →
      zs.map (ctx_type ctx) = ts.map some → (∀ x ∈ xs, x ∉ zs) →
      type_of P gt sub ctx (letVars xs zs e) = type_of P gt sub (varsCtx xs ts ctx) e
  | [], [], ts, _, _, hk, _ => by
    cases ts with
    | nil => simp [letVars, varsCtx]
    | cons => simp at hk
  | x :: xs, z :: zs, [], _, _, hk, _ => by simp at hk
  | x :: xs, z :: zs, t :: ts, ctx, hl, hk, hd => by
    simp only [List.map_cons, List.cons.injEq] at hk
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hd' : ∀ x' ∈ xs, x' ∉ zs := fun x' hx hm =>
      hd x' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm)
    have hk' : zs.map (ctx_type (.Param x (erase t) :: ctx)) = ts.map some := by
      rw [← hk.2]
      refine List.map_congr_left fun z' hm => ctx_type_cons_ne fun e =>
        hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hm)
    rw [letVars, type_of, type_of, hk.1]
    simp only [erase_type]
    rw [type_of_letVars hl hk' hd']
    rfl
  | [], _ :: _, _, _, hl, _, _ | _ :: _, [], _, _, hl, _, _ => by simp at hl

theorem ctx_type_varsCtx_not {z : Id} : ∀ {xs : List Id} {ts : List Ty} {ctx : List Param}, z ∉ xs →
    ctx_type (varsCtx xs ts ctx) z = ctx_type ctx z
  | [], _, _, _ => by simp [varsCtx]
  | _ :: _, [], _, _ => by simp [varsCtx]
  | x :: xs, t :: ts, ctx, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [varsCtx]
    rw [ctx_type_varsCtx_not h.2, ctx_type_cons_ne h.1]

/-- The type of the body that checks the refinement of the result is that of the body. -/
theorem type_of_guardWrap {P : Program} {gt : List Inst} {sub ctx : List Param} {ps qs xs : List Id}
    {ts : List Ty} {y y0 : Id} {b p : Expr} {U : Ty}
    (hps : ps.length = qs.length) (hxs : xs.length = qs.length) (hk : qs.map (ctx_type ctx) = ts.map some)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hb : type_of P gt sub (varsCtx ps.reverse ts.reverse ctx) b = some U)
    (hp : is_type .BooleanType (type_of P gt sub
      (.Param y (erase U) :: varsCtx xs.reverse ts.reverse (.Param y0 U :: ctx)) p) = true) :
    type_of P gt sub ctx (guardWrap ps qs xs y y0 b p) = some (erase (erase U)) := by
  have hkr : qs.reverse.map (ctx_type ctx) = ts.reverse.map some := by
    rw [List.map_reverse, hk, List.map_reverse]
  have hk0 : qs.reverse.map (ctx_type (.Param y0 U :: ctx)) = ts.reverse.map some := by
    rw [← hkr]
    exact List.map_congr_left fun z hz => ctx_type_cons_ne fun e => hy0 (e ▸ List.mem_reverse.1 hz)
  rw [guardWrap, type_of, type_of_letVars (by simp [hps]) hkr
    (fun x hx hm => hpq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)), hb]
  simp only
  rw [type_of_letVars (by simp [hxs]) hk0
    (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm))]
  refine type_of_guardBody ?_ hp
  rw [ctx_type_varsCtx_not (fun h => hy0x (List.mem_reverse.1 h))]
  simp [ctx_type]

/-! ## The results of guarded closures -/

theorem lookup_bindsOf_mem {z : Id} : ∀ {xs : List Id} {vs : List Value} (l1 l2 : List Binding),
    xs.length = vs.length → z ∈ xs → lookup_var (bindsOf xs vs ++ l1) z = lookup_var (bindsOf xs vs ++ l2) z
  | [], [], _, _, _, h => by simp at h
  | x :: xs, v :: vs, l1, l2, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [bindsOf, List.cons_append]
    by_cases hzx : z = x
    · simp [lookup_var, hzx]
    · rw [lookup_not_key hzx, lookup_not_key hzx]
      exact lookup_bindsOf_mem l1 l2 hl ((List.mem_cons.1 h).resolve_left hzx)
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

/-- Environments that bind `y` and then `xs` alike agree on an expression on these variables. -/
theorem agree_bindsOf {p : Expr} {y : Id} {r : Value} {xs : List Id} {vs : List Value} (l1 l2 : List Binding)
    (hfv : ∀ z, occurs_free z p = true → z = y ∨ z ∈ xs) (hl : xs.length = vs.length) :
    Inox.Local.Agree p (.Binding y r :: (bindsOf xs vs ++ l1)) (.Binding y r :: (bindsOf xs vs ++ l2)) := by
  intro z hz
  by_cases hzy : z = y
  · simp [lookup_var, hzy]
  · rw [lookup_not_key hzy, lookup_not_key hzy]
    exact lookup_bindsOf_mem l1 l2 hl ((hfv z hz).resolve_left hzy)

theorem bind_all_bindsOf : ∀ {xs : List Id} {vs : List Value} {bs : List Binding},
    bind_all xs vs = .Ok bs → bs = bindsOf xs vs ∧ xs.length = vs.length
  | [], [], bs, h => by simp [bind_all] at h; subst h; exact ⟨rfl, rfl⟩
  | x :: xs, v :: vs, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs' h' =>
      cases h
      obtain ⟨rfl, hl⟩ := bind_all_bindsOf h'
      exact ⟨rfl, by simp [hl]⟩
    all_goals cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [bind_all] at h

theorem append_env_eq' : ∀ (bs vs : List Binding), append_env bs vs = bs ++ vs
  | [], _ => rfl
  | b :: bs, vs => by simp [append_env, append_env_eq' bs vs]

/-- The parameters that the refinement of the result of a function of the type `T` reads: those of a
dependent type. -/
def refParams : Ty → List Id
  | .PiType ps _ => param_ids ps
  | _ => []

/-- The type of the result of a function of the type `T`. -/
def fnResultTy : Ty → Ty
  | .FunctionType _ U => U
  | .PiType _ U => U
  | T => T

end Inox.Joined
