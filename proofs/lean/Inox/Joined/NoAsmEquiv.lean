/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QEquiv
public import Inox.CapRank
public import Inox.Joined.NoAsm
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
# Equivalent values are alike in `noAsmV`

Matching expressions (`pair_expr`) have the same constructors, so they are alike in `noAsm`
(`noAsm_pair`). Equivalent closures have matching bodies, and capture equivalent values of the
variables free in them (`cv_expr`), so equivalent values are alike in `noAsmV` (`noAsmV_ev`).
-/

namespace Inox.NoAsmEquiv

open Inox.Semantics Inox.Equivalent Inox.CapRank Inox.QEquiv

variable {S : Safe}

/-- The parts of an expression that matches, from the match `h`. -/
local macro "match_inv " h:ident : tactic => `(tactic| (
  unfold pair_expr at $h:ident
  split at $h:ident
  all_goals try (cases $h:ident; done)
  all_goals try simp only [join_iff, pairs_if_iff, decide_eq_true_eq] at $h:ident
  all_goals (try casesm* ∃ _, _, _ ∧ _)
  all_goals subst_vars))

/-- Types that match are as many. -/
theorem pair_types_len {ta tb : List TypeBinding} {rho : List IdPair} : ∀ {ts us : List Ty}
    {ps : List IdPair}, pair_types ta tb rho ts us = some ps → ts.length = us.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [pair_types] at h
  | _ :: _, [], _, h => by simp [pair_types] at h
  | _ :: ts, _ :: us, _, h => by
    simp only [pair_types] at h
    obtain ⟨_, _, -, h2, -⟩ := join_some h
    simp only [List.length_cons, pair_types_len h2]

theorem noAsmL_of {ta tb : List TypeBinding} {rho ps : List IdPair} : ∀ {es fs : List Expr},
    (∀ e ∈ es, ∀ f qs, pair_expr ta tb rho e f = some qs → noAsm S e = noAsm S f) →
    pair_exprs ta tb rho es fs = some ps → noAsmL S es = noAsmL S fs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [pair_exprs] at h
  | _ :: _, [], _, h => by simp [pair_exprs] at h
  | a :: es, b :: fs, H, h => by
    simp only [pair_exprs] at h
    obtain ⟨_, _, h1, h2, -⟩ := join_some h
    simp only [noAsmL, H a (by simp) b _ h1,
      noAsmL_of (fun e he f _ h => H e (by simp [he]) f _ h) h2]

theorem noAsmE_of {ta tb : List TypeBinding} {rho ps : List IdPair} : ∀ {es fs : List ExprPair},
    (∀ a b, ExprPair.ExprPair a b ∈ es → ∀ c d qs1 qs2, pair_expr ta tb rho a c = some qs1 →
      pair_expr ta tb rho b d = some qs2 → noAsm S a = noAsm S c ∧ noAsm S b = noAsm S d) →
    pair_entries ta tb rho es fs = some ps → noAsmE S es = noAsmE S fs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [pair_entries] at h
  | .ExprPair _ _ :: _, [], _, h => by simp [pair_entries] at h
  | .ExprPair a b :: es, .ExprPair c d :: fs, H, h => by
    simp only [pair_entries] at h
    obtain ⟨_, _, h1, h2, -⟩ := join_some h
    obtain ⟨_, _, h3, h4, -⟩ := join_some h1
    have H1 := H a b (by simp) c d _ _ h3 h4
    simp only [noAsmE, H1.1, H1.2,
      noAsmE_of (fun a b he c d _ _ h h' => H a b (by simp [he]) c d _ _ h h') h2]

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- Rewrites `noAsm` of the subterms that the hypotheses match, by `ih` and the size `hs`. -/
local elab "noasm_rw" : tactic => withMainContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, _) := ty.eq? | continue
    let fv ← Term.exprToSyntax (mkFVar ldecl.fvarId)
    if lhs.isAppOfArity ``Inox.Semantics.pair_expr 5 then
      try evalTactic (← `(tactic| rw [ih _ _ (by simp at hs; omega) $fv])) catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.pair_exprs 5 then
      try evalTactic (← `(tactic| rw [noAsmL_of (fun e he f _ h => ih e f (by
        have := List.sizeOf_lt_of_mem he; simp at hs; omega) h) $fv])) catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.pair_types 5 then
      try evalTactic (← `(tactic| rw [pair_types_len $fv])) catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.pair_entries 5 then
      try evalTactic (← `(tactic| rw [noAsmE_of (fun a b he c d _ _ h h' =>
        have := List.sizeOf_lt_of_mem he
        ⟨ih a c (by simp at hs this; omega) h, ih b d (by simp at hs this; omega) h'⟩) $fv]))
      catch _ => pure ()

theorem noAsm_pair_k : ∀ n {ta tb : List TypeBinding} {rho ps : List IdPair} (e f : Expr),
    sizeOf e < n → pair_expr ta tb rho e f = some ps → noAsm S e = noAsm S f
  | 0, _, _, _, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, _, _, _, _, e, f, hs, h => by
    have ih := @noAsm_pair_k n
    cases e <;> match_inv h <;> simp only [noAsm] <;> noasm_rw

/-- Matching expressions are alike in `noAsm`. -/
theorem noAsm_pair {ta tb : List TypeBinding} {rho ps : List IdPair} {e f : Expr}
    (h : pair_expr ta tb rho e f = some ps) : noAsm S e = noAsm S f :=
  noAsm_pair_k _ e f (Nat.lt_succ_self _) h

theorem mem_id_eq (x : Id) : ∀ s : List Id, mem_id x s = decide (x ∈ s)
  | [] => by simp [mem_id]
  | y :: s => by rw [mem_id, mem_id_eq x s]; simp

/-- `noAsmFree e seen bs`: the values that `bs` gives the variables free in `e`, other than those
of `seen`, are of `noAsmV`. -/
theorem noAsmFree_iff (e : Expr) : ∀ (seen : List Id) (bs : List Binding),
    noAsmFree S e seen bs = true ↔ ∀ y w, occurs_free y e = true → y ∉ seen →
      lookup_var bs y = .Ok w → noAsmV S w = true
  | seen, [] => by simp [noAsmFree, lookup_var]
  | seen, .Binding z v :: bs => by
    rw [noAsmFree, Bool.and_eq_true, noAsmFree_iff e (z :: seen) bs, mem_id_eq]
    constructor
    · rintro ⟨h1, h2⟩ y w hy hs hl
      simp only [lookup_var] at hl
      by_cases hz : y = z
      · subst hz
        simp only [dite_true, Result.Ok.injEq] at hl
        subst hl
        simpa [hy, hs] using h1
      · simp only [hz, dite_false] at hl
        exact h2 y w hy (by simp [hz, hs]) hl
    · intro H
      refine ⟨?_, fun y w hy hs hl => ?_⟩
      · split
        · rename_i hc
          exact H z v hc.1 (by simpa using hc.2) (by simp [lookup_var])
        · rfl
      · simp only [List.mem_cons, not_or] at hs
        exact H y w hy hs.2 (by simp [lookup_var, hs.1, hl])

section
variable {ps qs : List Param} {b c : Expr} {ta tb : List TypeBinding} {vars vars2 : List Binding}
  {xs ys : List IdPair}

/-- What a closure captures, an equivalent one captures in equivalent values. -/
theorem free_fwd (hxs : pair_params ta tb [] ps qs = some xs)
    (hys : pair_expr ta tb (bind_pairs ps qs []) b c = some ys)
    (hcap : equiv_captures (xs ++ ys) vars vars2 = true)
    (IH : ∀ w w', sizeOf w < sizeOf vars → sizeOf w' < sizeOf vars2 → EV w w' →
      noAsmV S w = noAsmV S w')
    (h : noAsmFree S b (param_ids ps) vars = true) : noAsmFree S c (param_ids qs) vars2 = true := by
  have hlen := pair_params_len hxs
  rw [noAsmFree_iff] at h ⊢
  intro y w' hy hq hl
  obtain ⟨x, qs', hp, hm, hx⟩ := (cv_expr hys).2 y hy
  have hr : RFree (bind_pairs ps qs []) y := fun a b hm e => hq (e ▸ (bind_pairs_mem hm).2)
  obtain ⟨rfl, hlx⟩ := var_bwd hr hp
  have hxp : x ∉ param_ids ps := fun hp' => by
    obtain ⟨b', hb⟩ := bind_pairs_left hlen hp'
    exact hlx x b' hb rfl
  have h1 := (captures_iff _ _ _).1 hcap x y (List.mem_append_right _ (hm _ (by simp)))
  rw [lookup_eq, hl] at h1
  obtain ⟨w, h2, h3⟩ := lk_ok_r h1
  rw [← IH w w' (Equivalent.lookup_size h2) (Equivalent.lookup_size hl) h3]
  exact h x w hx hxp h2

/-- What a closure captures, one equivalent to it captures in equivalent values. -/
theorem free_bwd (hxs : pair_params ta tb [] ps qs = some xs)
    (hys : pair_expr ta tb (bind_pairs ps qs []) b c = some ys)
    (hcap : equiv_captures (xs ++ ys) vars vars2 = true)
    (IH : ∀ w w', sizeOf w < sizeOf vars → sizeOf w' < sizeOf vars2 → EV w w' →
      noAsmV S w = noAsmV S w')
    (h : noAsmFree S c (param_ids qs) vars2 = true) : noAsmFree S b (param_ids ps) vars = true := by
  have hlen := pair_params_len hxs
  rw [noAsmFree_iff] at h ⊢
  intro x w hx hp' hl
  obtain ⟨y, qs', hp, hm, hy⟩ := (cv_expr hys).1 x hx
  have hlf : LFree (bind_pairs ps qs []) x := fun a b hm e => hp' (e ▸ (bind_pairs_mem hm).1)
  obtain ⟨rfl, hry⟩ := var_fwd hlf hp
  have hyq : y ∉ param_ids qs := fun hq => by
    obtain ⟨a, ha⟩ := bind_pairs_right hlen hq
    exact hry a y ha rfl
  have h1 := (captures_iff _ _ _).1 hcap x y (List.mem_append_right _ (hm _ (by simp)))
  rw [lookup_eq, hl] at h1
  obtain ⟨w', h2, h3⟩ := lk_ok_l h1
  rw [IH w w' (Equivalent.lookup_size hl) (Equivalent.lookup_size h2) h3]
  exact h y w' hy hyq h2
end

theorem noAsmVs_ev : ∀ {xs ys : List Value}, EVs xs ys →
    (∀ x ∈ xs, ∀ y ∈ ys, EV x y → noAsmV S x = noAsmV S y) → noAsmVs S xs = noAsmVs S ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [EVs] at h
  | _ :: _, [], h, _ => by simp [EVs] at h
  | x :: xs, y :: ys, h, H => by
    simp only [EVs, equiv_values, Bool.and_eq_true] at h
    simp only [noAsmVs, H x (by simp) y (by simp) h.1,
      noAsmVs_ev h.2 (fun a ha b hb => H a (by simp [ha]) b (by simp [hb]))]

theorem noAsmBag_ev : ∀ {xs ys : List BagEntry}, EB xs ys →
    (∀ x n, BagEntry.BagEntry x n ∈ xs → ∀ y m, BagEntry.BagEntry y m ∈ ys → EV x y →
      noAsmV S x = noAsmV S y) → noAsmBag S xs = noAsmBag S ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [EB] at h
  | _ :: _, [], h, _ => by simp [EB] at h
  | .BagEntry x n :: xs, .BagEntry y m :: ys, h, H => by
    simp only [EB, equiv_bag, Bool.and_eq_true] at h
    simp only [noAsmBag, H x n (by simp) y m (by simp) h.1.2,
      noAsmBag_ev h.2 (fun a k ha b l hb => H a k (by simp [ha]) b l (by simp [hb]))]

theorem noAsmMap_ev : ∀ {xs ys : List MapEntry}, EM xs ys →
    (∀ k v, MapEntry.MapEntry k v ∈ xs → ∀ l w, MapEntry.MapEntry l w ∈ ys →
      (EV k l → noAsmV S k = noAsmV S l) ∧ (EV v w → noAsmV S v = noAsmV S w)) →
    noAsmMap S xs = noAsmMap S ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [EM] at h
  | _ :: _, [], h, _ => by simp [EM] at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, h, H => by
    simp only [EM, equiv_map, Bool.and_eq_true] at h
    have H1 := H k v (by simp) l w (by simp)
    simp only [noAsmMap, H1.1 h.1.1, H1.2 h.1.2,
      noAsmMap_ev h.2 (fun a c ha b d hb => H a c (by simp [ha]) b d (by simp [hb]))]

theorem noAsmV_ev_k : ∀ n (v w : Value), sizeOf v + sizeOf w < n → EV v w → noAsmV S v = noAsmV S w
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, w, hs, h => by
    revert hs
    apply eqv_elim (motive := fun v w => sizeOf v + sizeOf w < n + 1 → noAsmV S v = noAsmV S w) v w h
    · intro _ _ _; rfl
    · intro xs ys he hs
      simp only [noAsmV]
      refine noAsmVs_ev he fun x hx y hy hxy => noAsmV_ev_k n x y ?_ hxy
      have := List.sizeOf_lt_of_mem hx
      have := List.sizeOf_lt_of_mem hy
      simp at hs; omega
    · intro ps b ta vars qs c tb vars2 pairs hj hcap hs
      obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
      simp only [noAsmV]
      rw [inert_expr_of_pair (by rw [hys]; simp), noAsm_pair hys]
      have IH : ∀ w w', sizeOf w < sizeOf vars → sizeOf w' < sizeOf vars2 → EV w w' →
          noAsmV S w = noAsmV S w' := fun w w' h1 h2 h3 =>
        noAsmV_ev_k n w w' (by simp at hs; omega) h3
      congr 1; congr 1
      exact Bool.eq_iff_iff.2 ⟨free_fwd hxs hys hcap IH, free_bwd hxs hys hcap IH⟩
    · intro t u xs ys _ he hs
      simp only [noAsmV]
      refine noAsmVs_ev he fun x hx y hy hxy => noAsmV_ev_k n x y ?_ hxy
      have := List.sizeOf_lt_of_mem hx
      have := List.sizeOf_lt_of_mem hy
      simp at hs; omega
    · intro t u xs ys _ he hs
      simp only [noAsmV]
      refine noAsmBag_ev he fun x k hx y l hy hxy => noAsmV_ev_k n x y ?_ hxy
      have h1 := List.sizeOf_lt_of_mem hx
      have h2 := List.sizeOf_lt_of_mem hy
      simp at hs h1 h2; omega
    · intro k t k2 t2 xs ys d e _ _ he hd hs
      simp only [noAsmV]
      rw [noAsmV_ev_k n d e (by simp at hs; omega) hd]
      congr 1
      refine noAsmMap_ev he fun a c ha b f hb => ?_
      have h1 := List.sizeOf_lt_of_mem ha
      have h2 := List.sizeOf_lt_of_mem hb
      simp at hs h1 h2
      exact ⟨noAsmV_ev_k n a b (by omega), noAsmV_ev_k n c f (by omega)⟩
    · intro c tps vs ws he hs
      simp only [noAsmV]
      refine noAsmVs_ev he fun x hx y hy hxy => noAsmV_ev_k n x y ?_ hxy
      have := List.sizeOf_lt_of_mem hx
      have := List.sizeOf_lt_of_mem hy
      simp at hs; omega
    · intro _ _ _ _ _ _ _ _ _ _; simp [noAsmV]

/-- Equivalent values are alike in `noAsmV`. -/
theorem noAsmV_ev {v w : Value} (h : EV v w) : noAsmV S v = noAsmV S w :=
  noAsmV_ev_k _ v w (Nat.lt_succ_self _) h

end Inox.NoAsmEquiv
