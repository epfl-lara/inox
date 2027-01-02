/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.Encoded
public import Inox.EncodesCl
public import Inox.Joined.GuardedBodies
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
# Encodings of the bodies that check the refinements of their results

An encoding in a context is one in any context that gives the same kinds to the variables that it
gives one (`Encodes.mono_ctx`). Bindings of variables to others encode as themselves
(`encodes_letVars`), and so does the body of a closure that checks the refinement of its result
(`encodes_guardWrap`), where its body and its refinement do.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags
open Inox.Joined (letVars guardBody guardWrap)

variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop}

/-- `Γ'` gives the variables that `Γ` gives a kind the same kind. -/
def CtxExt (Γ Γ' : Id → Option Kind) : Prop := ∀ x k, Γ x = some k → Γ' x = some k

theorem CtxExt.upd {Γ Γ' : Id → Option Kind} (h : CtxExt Γ Γ') (x : Id) (o : Option Kind) :
    CtxExt (fun y => if y = x then o else Γ y) (fun y => if y = x then o else Γ' y) := fun y k hy => by
  by_cases e : y = x
  · simp only [e, ite_true] at hy ⊢; exact hy
  · simp only [e, ite_false] at hy ⊢; exact h _ _ hy

theorem CtxExt.upd' {Γ Γ' : Id → Option Kind} (h : CtxExt Γ Γ') (x : Id) (k : Kind) :
    CtxExt (fun y => if y = x then some k else Γ y) (fun y => if y = x then some k else Γ' y) := h.upd x _

theorem CtxExt.updN {Γ Γ' : Id → Option Kind} (h : CtxExt Γ Γ') (x : Id) :
    CtxExt (fun y => if y = x then none else Γ y) (fun y => if y = x then none else Γ' y) := h.upd x _

theorem CtxExt.upd2 {Γ Γ' : Id → Option Kind} (h : CtxExt Γ Γ') (x b : Id) :
    CtxExt (fun z => if z = x then none else if z = b then none else Γ z)
      (fun z => if z = x then none else if z = b then none else Γ' z) := (h.updN b).updN x

theorem CtxExt.or {Γ Γ' : Id → Option Kind} (h : CtxExt Γ Γ') (f : Id → Option Kind) :
    CtxExt (fun x => (f x).or (Γ x)) (fun x => (f x).or (Γ' x)) := fun y k hy => by
  cases hf : f y with
  | none => simp only [hf, Option.none_or] at hy ⊢; exact h _ _ hy
  | some k' => simp only [hf, Option.some_or] at hy ⊢; exact hy

theorem CtxExt.unless {Γ Γ' : Id → Option Kind} (h : CtxExt Γ Γ') (l : List Id) :
    CtxExt (fun x => if x ∈ l then none else Γ x) (fun x => if x ∈ l then none else Γ' x) := fun y k hy => by
  by_cases e : y ∈ l
  · simp [e] at hy
  · simp only [e, ite_false] at hy ⊢; exact h _ _ hy

theorem ParamsOk.mono_ctx {b : Bool} {Γ : Id → Option Kind} {ps ps' : List Param} {ks : List Kind}
    (h : ParamsOk S N Te b Γ ps ps' ks) : ∀ {Γ' : Id → Option Kind}, CtxExt Γ Γ' →
      ParamsOk S N Te b Γ' ps ps' ks := by
  induction h with
  | nil => intro _ _; exact .nil
  | cons hk _ ih => intro Γ' hΓ; exact .cons hk (ih (hΓ.upd' _ _))
  | oneWay hb hk hΓ0 _ ih =>
    intro Γ' hΓ
    exact .oneWay hb hk (fun y ky hy => let ⟨a, b, c⟩ := hΓ0 y ky hy; ⟨hΓ _ _ a, b, c⟩) (ih (hΓ.upd' _ _))

local macro "mcu" : tactic => `(tactic| first | exact CtxExt.upd' ‹_› _ _ | exact CtxExt.updN ‹_› _ | exact CtxExt.upd2 ‹_› _ _ | exact CtxExt.or ‹_› _ | exact CtxExt.unless ‹_› _ | exact ParamsOk.mono_ctx ‹_› ‹_›)

local macro "mc" : tactic => `(tactic| first | assumption | (apply_assumption <;> (first | assumption | mcu)) | mcu | (intros; apply_assumption <;> assumption))
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1000000 in
/-- An encoding in a context is one in any context that extends it. -/
theorem Encodes.mono_ctx {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ e e' k u) : ∀ {Γ' : Id → Option Kind}, CtxExt Γ Γ' →
      Encodes N S Te cl Γ' e e' k u := by
  induction h <;> intro Γ' hΓ
  case var x k h => exact .var x _ (hΓ _ _ h)
  case lambda =>
    apply Encodes.lambda <;> first | assumption | exact fun p hp => hΓ _ _ (by apply_assumption; exact hp)
  case int => apply Encodes.int <;> mc
  case bool => apply Encodes.bool <;> mc
  case plus => apply Encodes.plus <;> mc
  case minus => apply Encodes.minus <;> mc
  case lt => apply Encodes.lt <;> mc
  case gt => apply Encodes.gt <;> mc
  case le => apply Encodes.le <;> mc
  case ge => apply Encodes.ge <;> mc
  case times => apply Encodes.times <;> mc
  case idiv => apply Encodes.idiv <;> mc
  case irem => apply Encodes.irem <;> mc
  case imod => apply Encodes.imod <;> mc
  case uminus => apply Encodes.uminus <;> mc
  case eq => apply Encodes.eq <;> mc
  case not => apply Encodes.not <;> mc
  case andNil => apply Encodes.andNil <;> mc
  case andCons => apply Encodes.andCons <;> mc
  case orNil => apply Encodes.orNil <;> mc
  case orCons => apply Encodes.orCons <;> mc
  case implies => apply Encodes.implies <;> mc
  case ite => apply Encodes.ite <;> mc
  case let_ => apply Encodes.let_ <;> mc
  case assume => apply Encodes.assume <;> mc
  case empty => apply Encodes.empty <;> mc
  case single => apply Encodes.single <;> mc
  case singleZero => apply Encodes.singleZero <;> mc
  case singleIf => apply Encodes.singleIf <;> mc
  case singleLet => apply Encodes.singleLet <;> mc
  case snoc => apply Encodes.snoc <;> mc
  case add => apply Encodes.add <;> mc
  case union => apply Encodes.union <;> mc
  case difference => apply Encodes.difference <;> mc
  case intersection => apply Encodes.intersection <;> mc
  case mult => apply Encodes.mult <;> mc
  case tupleNil => apply Encodes.tupleNil <;> mc
  case tupleCons => apply Encodes.tupleCons <;> mc
  case tupleSelect => apply Encodes.tupleSelect <;> mc
  case adt => apply Encodes.adt <;> mc
  case sel => apply Encodes.sel <;> mc
  case isCtor => apply Encodes.isCtor <;> mc
  case adtApp => apply Encodes.adtApp <;> mc
  case selApp => apply Encodes.selApp <;> mc
  case isCtorApp => apply Encodes.isCtorApp <;> mc
  case callPoly => apply Encodes.callPoly <;> mc
  case callAt => apply Encodes.callAt <;> mc
  case mapMerge => apply Encodes.mapMerge <;> mc
  case mapMergeOp => apply Encodes.mapMergeOp <;> mc
  case drop => apply Encodes.drop <;> mc
  case rebuild => apply Encodes.rebuild <;> mc
  case app => apply Encodes.app <;> mc
  case forall_ => apply Encodes.forall_ <;> mc
  case forallUnused => apply Encodes.forallUnused <;> mc
  case propNot => apply Encodes.propNot <;> mc
  case propImplies => apply Encodes.propImplies <;> mc
  case propEquals => apply Encodes.propEquals <;> mc
  case propIf => apply Encodes.propIf <;> mc
  case propAndNil => apply Encodes.propAndNil <;> mc
  case propAndCons => apply Encodes.propAndCons <;> mc
  case propOrNil => apply Encodes.propOrNil <;> mc
  case propOrCons => apply Encodes.propOrCons <;> mc
  case propAssume => apply Encodes.propAssume <;> mc
  case uninterp => apply Encodes.uninterp <;> mc
  case error => apply Encodes.error <;> mc
  case frac => apply Encodes.frac <;> mc
  case bvLit => apply Encodes.bvLit <;> mc
  case div => apply Encodes.div <;> mc
  case toSigned => apply Encodes.toSigned <;> mc
  case strLit => apply Encodes.strLit <;> mc
  case strConcat => apply Encodes.strConcat <;> mc
  case strLen => apply Encodes.strLen <;> mc
  case substr => apply Encodes.substr <;> mc
  case toUnsigned => apply Encodes.toUnsigned <;> mc
  case primOp => apply Encodes.primOp <;> mc
  case mapEmpty => apply Encodes.mapEmpty <;> mc
  case mapLit => apply Encodes.mapLit <;> mc
  case mapApply => apply Encodes.mapApply <;> mc
  case mapUpdated => apply Encodes.mapUpdated <;> mc
  case setEmpty => apply Encodes.setEmpty <;> mc
  case setLit => apply Encodes.setLit <;> mc
  case setAdd => apply Encodes.setAdd <;> mc
  case member => apply Encodes.member <;> mc
  case subset => apply Encodes.subset <;> mc
  case setUnion => apply Encodes.setUnion <;> mc
  case setInter => apply Encodes.setInter <;> mc
  case setDiff => apply Encodes.setDiff <;> mc
  case extEquals => apply Encodes.extEquals <;> mc
  case extMember => apply Encodes.extMember <;> mc
  case extSubset => apply Encodes.extSubset <;> mc

/-- The kinds of the variables after binding `xs` to values of the kinds `ks`, one at a time. -/
def ovr : List Id → List Kind → (Id → Option Kind) → Id → Option Kind
  | x :: xs, k :: ks, Γ => ovr xs ks (bindKind Γ x k)
  | _, _, Γ => Γ

/-- Bindings of variables to others encode alike. -/
theorem encodes_letVars {cl u : Bool} {e e' : Expr} {k : Kind} :
    ∀ {xs zs : List Id} {ks : List Kind} {Γ : Id → Option Kind}, xs.length = zs.length →
      zs.map Γ = ks.map some → (∀ x ∈ xs, x ∉ zs) → Encodes N S Te cl (ovr xs ks Γ) e e' k u →
      Encodes N S Te cl Γ (letVars xs zs e) (letVars xs zs e') k u
  | [], [], _, _, _, _, _, h => by simpa [letVars, ovr] using h
  | x :: xs, z :: zs, [], _, _, hk, _, _ => by simp at hk
  | x :: xs, z :: zs, kz :: ks, Γ, hl, hk, hd, h => by
    simp only [List.map_cons, List.cons.injEq] at hk
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hd' : ∀ x' ∈ xs, x' ∉ zs := fun x' hx hm =>
      hd x' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm)
    have hk' : zs.map (bindKind Γ x kz) = ks.map some := by
      rw [← hk.2]
      refine List.map_congr_left fun z' hm => ?_
      have : z' ≠ x := fun e => hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hm)
      simp [bindKind, this]
    exact .let_ x (.var z kz hk.1) (encodes_letVars hl hk' hd' h)
  | [], _ :: _, _, _, hl, _, _, _ | _ :: _, [], _, _, hl, _, _, _ => by simp at hl


theorem ovr_not_mem {z : Id} : ∀ {xs : List Id} {ks : List Kind} {Γ : Id → Option Kind}, z ∉ xs →
    ovr xs ks Γ z = Γ z
  | [], _, _, _ => by simp [ovr]
  | _ :: _, [], _, _ => by simp [ovr]
  | x :: xs, k :: ks, Γ, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [ovr]
    rw [ovr_not_mem h.2]
    simp [bindKind, h.1]

/-- The body that checks the refinement of the result encodes alike, where the refinement does. -/
theorem encodes_guardWrap {cl u : Bool} {Γ : Id → Option Kind} {ps qs xs : List Id} {ks : List Kind}
    {y y0 : Id} {b b' p p' : Expr} {kr : Kind}
    (hps : ps.length = qs.length) (hxs : xs.length = qs.length) (hk : qs.map Γ = ks.map some)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hb : Encodes N S Te cl (ovr ps.reverse ks.reverse Γ) b b' kr u)
    (hp : Encodes N S Te cl (bindKind (ovr xs.reverse ks.reverse (bindKind Γ y0 kr)) y kr) p p' .bool u) :
    Encodes N S Te cl Γ (guardWrap ps qs xs y y0 b p) (guardWrap ps qs xs y y0 b' p') kr u := by
  have hkr : qs.reverse.map Γ = ks.reverse.map some := by rw [List.map_reverse, hk, List.map_reverse]
  have hk0 : qs.reverse.map (bindKind Γ y0 kr) = ks.reverse.map some := by
    rw [← hkr]
    refine List.map_congr_left fun z hz => ?_
    have : z ≠ y0 := fun e => hy0 (e ▸ List.mem_reverse.1 hz)
    simp [bindKind, this]
  refine .let_ y0 (encodes_letVars (by simp [hps]) hkr
    (fun x hx hm => hpq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hb)
    (encodes_letVars (by simp [hxs]) hk0
      (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) ?_)
  refine .let_ y (.var y0 kr ?_) (.ite hp (.var y kr (by simp)) (.error kr))
  rw [ovr_not_mem (fun h => hy0x (List.mem_reverse.1 h))]
  simp

theorem encodes_let_inv {cl u : Bool} {Γ : Id → Option Kind} {x : Id} {a a' b b' : Expr} {k : Kind}
    (h : Encodes N S Te cl Γ (.Let x a b) (.Let x a' b') k u) :
    ∃ kx, Encodes N S Te cl Γ a a' kx u ∧ Encodes N S Te cl (bindKind Γ x kx) b b' k u := by
  cases h with
  | let_ _ ha hb => exact ⟨_, ha, hb⟩
  | primOp hp => cases hp

/-- An encoding of bindings of variables to others is one of the body. -/
theorem encodes_letVars_inv {cl u : Bool} {e e' : Expr} {k : Kind} :
    ∀ {xs zs : List Id} {ks : List Kind} {Γ : Id → Option Kind}, xs.length = zs.length →
      zs.map Γ = ks.map some → (∀ x ∈ xs, x ∉ zs) →
      Encodes N S Te cl Γ (letVars xs zs e) (letVars xs zs e') k u →
      Encodes N S Te cl (ovr xs ks Γ) e e' k u
  | [], [], _, _, _, _, _, h => by simpa [letVars, ovr] using h
  | x :: xs, z :: zs, [], _, _, hk, _, _ => by simp at hk
  | x :: xs, z :: zs, kz :: ks, Γ, hl, hk, hd, h => by
    simp only [List.map_cons, List.cons.injEq] at hk
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hd' : ∀ x' ∈ xs, x' ∉ zs := fun x' hx hm =>
      hd x' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm)
    have hk' : zs.map (bindKind Γ x kz) = ks.map some := by
      rw [← hk.2]
      refine List.map_congr_left fun z' hm => ?_
      have : z' ≠ x := fun e => hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hm)
      simp [bindKind, this]
    obtain ⟨kx, ha, hb⟩ := encodes_let_inv h
    cases ha with
    | var _ _ hz =>
      rw [hk.1] at hz
      cases hz
      simp only [ovr]
      exact encodes_letVars_inv (xs := xs) (zs := zs) hl hk' hd' hb
    | primOp hp => cases hp
  | [], _ :: _, _, _, hl, _, _, _ | _ :: _, [], _, _, hl, _, _, _ => by simp at hl

/-- **The encoding of a guarded body by a guarded body** encodes the body and the guard. -/
theorem encodes_guardWrap_inv {cl u : Bool} {Γ : Id → Option Kind} {ps qs xs : List Id} {ks : List Kind}
    {y y0 : Id} {b b' p p' : Expr} {kr : Kind}
    (hps : ps.length = qs.length) (hxs : xs.length = qs.length) (hk : qs.map Γ = ks.map some)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (h : Encodes N S Te cl Γ (guardWrap ps qs xs y y0 b p) (guardWrap ps qs xs y y0 b' p') kr u) :
    Encodes N S Te cl (ovr ps.reverse ks.reverse Γ) b b' kr u ∧
      Encodes N S Te cl (bindKind (ovr xs.reverse ks.reverse (bindKind Γ y0 kr)) y kr) p p' .bool u := by
  have hkr : qs.reverse.map Γ = ks.reverse.map some := by rw [List.map_reverse, hk, List.map_reverse]
  have hk0 : ∀ kx, qs.reverse.map (bindKind Γ y0 kx) = ks.reverse.map some := fun kx => by
    rw [← hkr]
    refine List.map_congr_left fun z hz => ?_
    have : z ≠ y0 := fun e => hy0 (e ▸ List.mem_reverse.1 hz)
    simp [bindKind, this]
  obtain ⟨kx, hb, hr⟩ := encodes_let_inv h
  have hb := encodes_letVars_inv (by simp [hps]) hkr
    (fun x hx hm => hpq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hb
  have hr := encodes_letVars_inv (by simp [hxs]) (hk0 kx)
    (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hr
  obtain ⟨ky, hv, hi⟩ := encodes_let_inv hr
  have hy0k : ovr xs.reverse ks.reverse (bindKind Γ y0 kx) y0 = some kx := by
    rw [ovr_not_mem (fun h => hy0x (List.mem_reverse.1 h))]; simp [bindKind]
  cases hv with
  | var _ _ hz =>
    rw [hy0k] at hz; cases hz
    cases hi with
    | ite hc ht _ =>
      cases ht with
      | var _ _ hz' =>
        simp [bindKind] at hz'; subst hz'
        exact ⟨hb, hc⟩
      | primOp hp => cases hp
    | primOp hp => cases hp
  | primOp hp => cases hp

theorem ovr_append {l2 : List Id} {m2 : List Kind} : ∀ {l1 : List Id} {m1 : List Kind} {Γ : Id → Option Kind},
    l1.length = m1.length → ovr (l1 ++ l2) (m1 ++ m2) Γ = ovr l2 m2 (ovr l1 m1 Γ)
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, ovr]
    exact ovr_append h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- The kinds that bindings of the variables `xs` in turn, from the last one, give them: those of the
first occurrences. -/
theorem ovr_rev_lookup {z : Id} {k' : Kind} : ∀ {xs : List Id} {ks : List Kind} {Γ : Id → Option Kind},
    xs.length = ks.length → (xs.zip ks).lookup z = some k' → ovr xs.reverse ks.reverse Γ z = some k'
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | x :: xs, k :: ks, Γ, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.reverse_cons]
    rw [ovr_append (by simp [hl])]
    simp only [ovr, bindKind]
    by_cases e : z = x
    · subst e; simp at h ⊢; exact h
    · simp only [List.zip_cons_cons, List.lookup_cons, e, ite_false] at h ⊢
      have : (z == x) = false := by simpa using e
      rw [this] at h
      exact ovr_rev_lookup hl h

/-- The kinds that a list of the distinct variables `qs` and their kinds gives them. -/
theorem map_lookup_zip : ∀ {qs : List Id} {ks : List Kind}, qs.Nodup → ks.length = qs.length →
    qs.map (fun x => (qs.zip ks).lookup x) = ks.map some
  | [], [], _, _ => rfl
  | q :: qs, k1 :: ks, hq, hks => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hks
    have hn := List.nodup_cons.1 hq
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, List.cons.injEq, true_and]
    rw [← map_lookup_zip hn.2 hks]
    refine List.map_congr_left fun z hz => ?_
    have : (z == q) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hn.1 hz
    simp [this]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- **The encoding of a guarded body with another guard**: where the guard `p` encodes as `p''` in the
context of the result `y` and of the variables `xs` that bind the parameters `qs`, of the kinds `ks`, the
guarded body encodes as its encoding with `p''` in place of the encoding of `p`. -/
theorem encodes_guardSwap {cl u : Bool} {Γ : Id → Option Kind} {ps qs xs : List Id} {ks : List Kind}
    {y y0 : Id} {b b' p pe p'' : Expr} {k : Kind}
    (hps : ps.length = qs.length) (hxs : xs.length = qs.length) (hk : qs.map Γ = ks.map some)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (h : Encodes N S Te cl Γ (guardWrap ps qs xs y y0 b p) (guardWrap ps qs xs y y0 b' pe) k u)
    (hp : Encodes N S Te true (fun x => ((y, k) :: xs.zip ks).lookup x) p p'' .bool false) :
    Encodes N S Te cl Γ (guardWrap ps qs xs y y0 b p) (guardWrap ps qs xs y y0 b' p'') k false := by
  obtain ⟨hb, -⟩ := encodes_guardWrap_inv hps hxs hk hpq hxq hy0 hy0x h
  have hxk : xs.length = ks.length := by
    rw [hxs]; have := congrArg List.length hk; simpa using this
  have hp' : Encodes N S Te cl (bindKind (ovr xs.reverse ks.reverse (bindKind Γ y0 k)) y k) p p'' .bool false :=
    (hp.mono_cl fun _ => rfl).mono_ctx fun z kz hz => by
      simp only [List.lookup_cons] at hz
      by_cases e : z = y
      · subst e; simp at hz; simp [bindKind, hz]
      · have : (z == y) = false := by simpa using e
        rw [this] at hz
        simp only [bindKind, e, ite_false]
        exact ovr_rev_lookup hxk hz
  exact encodes_guardWrap hps hxs hk hpq hxq hy0 hy0x hb.unflat hp'

/-- **The encoding of the lambda of a guarded body with another guard**: where the guard `p` encodes as
`p''` in the context of the result `y` and of the variables `xs` that bind the parameters, the lambda
of the guarded body encodes as the lambda of its encoding with `p''` in place of the encoding of `p`. -/
theorem encodes_lambda_guardSwap (hfl : S.flatFns = false) {cl : Bool} {Γ : Id → Option Kind}
    (hΓ : ∀ x, Γ x = none) {cps cps' : List Param} {ps qs xs : List Id} {y y0 : Id} {b b' p pe p'' : Expr}
    {ks : List Kind} {k : Kind}
    (h : Encodes N S Te cl Γ (.Lambda cps (guardWrap ps qs xs y y0 b p))
      (.Lambda cps' (guardWrap ps qs xs y y0 b' pe)) (.fn ks k) false)
    (hqs : param_ids cps = qs) (hq : qs.Nodup) (hks : ks.length = qs.length)
    (hps : ps.length = qs.length) (hxs : xs.length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hp : Encodes N S Te true (fun x => ((y, k) :: xs.zip ks).lookup x) p p'' .bool false) :
    Encodes N S Te cl Γ (.Lambda cps (guardWrap ps qs xs y y0 b p))
      (.Lambda cps' (guardWrap ps qs xs y y0 b' p'')) (.fn ks k) false := by
  cases h with
  | primOp hp => cases hp
  | @lambda _ _ _ cb ub hub hcb Γ0 _ _ _ _ _ _ hΓ0 hfree hfree' hpp hbody hcps hnb hty hlt =>
    cases Γ0 with
    | cons q _ => have := hΓ0 q List.mem_cons_self; rw [hΓ] at this; cases this
    | nil =>
    simp only [List.append_nil] at hbody
    have hk : qs.map (fun x => ((param_ids cps).zip ks).lookup x) = ks.map some := by
      rw [hqs]; exact map_lookup_zip hq hks
    obtain ⟨hb, -⟩ := encodes_guardWrap_inv hps hxs hk hpq hxq hy0 hy0x hbody
    have hxk : xs.length = ks.length := hxs.trans hks.symm
    have hp' : Encodes N S Te cb (bindKind (ovr xs.reverse ks.reverse
        (bindKind (fun x => ((param_ids cps).zip ks).lookup x) y0 k)) y k) p p'' .bool false :=
      (hp.mono_cl fun _ => rfl).mono_ctx fun z kz hz => by
        simp only [List.lookup_cons] at hz
        by_cases e : z = y
        · subst e; simp at hz; simp [bindKind, hz]
        · have : (z == y) = false := by simpa using e
          rw [this] at hz
          simp only [bindKind, e, ite_false]
          exact ovr_rev_lookup hxk hz
    exact .lambda (ub := false) (fun h => by rcases h with h | h; exact hfl ▸ h; cases h) (fun h => hcb h) [] (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) hpp
      (by simpa using encodes_guardWrap hps hxs hk hpq hxq hy0 hy0x hb.unflat hp') hcps hnb hty hlt

end Inox.Encoded
