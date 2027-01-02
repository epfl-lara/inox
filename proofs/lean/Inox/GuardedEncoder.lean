/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.TypedEncoder
public import Inox.Joined.GuardedBodies
public import Inox.Joined.GuardedChecks
import all Inox.Semantics

@[expose] public section

/-!
# The encoder on guarded bodies

The encoder keeps the shape of a body that checks a refinement of its result (`guardWrap`): it encodes
the body and the guard in the contexts of their bindings (`enc_guardWrap`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags
open Inox.Joined (letVars guardBody guardWrap varsCtx)

variable (N : Names) (K : EncCfg) (P : Program) (gt : List Inst) (sub : List Param)

theorem enc_letVars {e : Expr} :
    ∀ {xs zs : List Id} {ts : List Ty} {ctx : List Param}, xs.length = zs.length →
      zs.map (ctx_type ctx) = ts.map some → (∀ x ∈ xs, x ∉ zs) →
      enc N K P gt sub ctx (letVars xs zs e) = letVars xs zs (enc N K P gt sub (varsCtx xs ts ctx) e)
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
      refine List.map_congr_left fun z' hm => ?_
      have : z' ≠ x := fun e => hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hm)
      simp [ctx_type, this]
    have hv : type_of P gt sub ctx (.Variable z) = some (erase t) := by
      rw [type_of, hk.1]; rfl
    simp only [letVars, varsCtx]
    rw [enc, hv]
    simp only [enc]
    rw [enc_letVars hl hk' hd']
  | [], _ :: _, _, _, hl, _, _ | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- **The encoding of a guarded body** is the guarded body of the encodings of the body and of the guard,
in the contexts of their bindings. -/
theorem enc_guardWrap {ctx : List Param} {ps qs xs : List Id} {ts : List Ty} {y y0 : Id} {b p : Expr}
    {U : Ty} (hps : ps.length = qs.length) (hxs : xs.length = qs.length)
    (hk : qs.map (ctx_type ctx) = ts.map some)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hb : type_of P gt sub (varsCtx ps.reverse ts.reverse ctx) b = some U) :
    enc N K P gt sub ctx (guardWrap ps qs xs y y0 b p) =
      guardWrap ps qs xs y y0 (enc N K P gt sub (varsCtx ps.reverse ts.reverse ctx) b)
        (enc N K P gt sub (.Param y (erase U) :: varsCtx xs.reverse ts.reverse (.Param y0 U :: ctx)) p) := by
  have hkr : qs.reverse.map (ctx_type ctx) = ts.reverse.map some := by
    rw [List.map_reverse, hk, List.map_reverse]
  have hk0 : qs.reverse.map (ctx_type (.Param y0 U :: ctx)) = ts.reverse.map some := by
    rw [← hkr]
    exact List.map_congr_left fun z hz => Inox.Joined.ctx_type_cons_ne fun e => hy0 (e ▸ List.mem_reverse.1 hz)
  have hpr : ∀ x ∈ ps.reverse, x ∉ qs.reverse := fun x hx hm =>
    hpq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)
  have hxr : ∀ x ∈ xs.reverse, x ∉ qs.reverse := fun x hx hm =>
    hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)
  have ht : type_of P gt sub ctx (letVars ps.reverse qs.reverse b) = some U := by
    rw [Inox.Joined.type_of_letVars (by simp [hps]) hkr hpr, hb]
  simp only [guardWrap]
  rw [enc, ht]
  simp only
  rw [enc_letVars N K P gt sub (by simp [hps]) hkr hpr, enc_letVars N K P gt sub (by simp [hxs]) hk0 hxr]
  have hU : type_of P gt sub (varsCtx xs.reverse ts.reverse (.Param y0 U :: ctx)) (.Variable y0) =
      some (erase U) := by
    rw [type_of, Inox.Joined.ctx_type_varsCtx_not (fun h => hy0x (List.mem_reverse.1 h))]
    simp [ctx_type, erase_type]
  simp only [guardBody]
  rw [enc, hU]
  simp only [enc]

/-- **The encoding of a guarded body as the body of a closure** is a guarded body, where the body isn't of a type
of bags, nor of a type of tuples that the encoder rebuilds. -/
theorem encLamBody_guardWrap {ctx : List Param} {ps qs xs : List Id} {ts : List Ty} {y y0 : Id} {b p : Expr}
    {T : Ty} (hps : ps.length = qs.length) (hxs : xs.length = qs.length)
    (hk : qs.map (ctx_type ctx) = ts.map some)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hT : type_of P gt sub ctx (guardWrap ps qs xs y y0 b p) = some T) (hnb : ∀ t, T ≠ .BagType t)
    (hnt : ∀ us, T = .TupleType us → dropTuple N K.dropTys (us.map K.elemTy) = false) :
    ∃ b' p', encLamBody N K P gt sub ctx (guardWrap ps qs xs y y0 b p) = guardWrap ps qs xs y y0 b' p' := by
  have he : encLamBody N K P gt sub ctx (guardWrap ps qs xs y y0 b p) =
      enc N K P gt sub ctx (guardWrap ps qs xs y y0 b p) := by
    rcases encLamBody_cases N K P gt sub ctx (guardWrap ps qs xs y y0 b p) with h | ⟨t, -, ht, -⟩ |
      ⟨us, -, ht, -, hdt, -⟩
    · exact h
    · rw [hT] at ht; cases ht; exact absurd rfl (hnb t)
    · rw [hT] at ht; cases ht; rw [hnt us rfl] at hdt; cases hdt
  obtain ⟨U, hb, -, -⟩ := Inox.Joined.type_of_guardWrap_inv hps hxs hk hpq hxq hy0 hy0x hT
  rw [he, enc_guardWrap N K P gt sub hps hxs hk hpq hxq hy0 hy0x hb]
  exact ⟨_, _, rfl⟩

end Inox.Encoded
