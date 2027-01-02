/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardedTransfer
public import Inox.Joined.CollsNA
public import Inox.Joined.EqAlikeOf
public import Inox.BagInput.GuardedSoundNA
import all Inox.Semantics

@[expose] public section

/-!
# The guarded interpretations agree with the interpretations, one fuel at a time

The calls of the guarded interpretations (`guardInterps`) eventually have the results that the calls of the
interpretations have, and the other way around, at each fuel where evaluation agrees below it
(`interpsAgreeAt_guard`, `interpsAgreeAt_guard_back`): the interpretations that `guardCheck` doesn't accept are
the same, and a guarded body has the result of the body that it guards where the guard holds of it, which it does
of the results of the original body (`GuardHolds`). These are the hypotheses `hI` and `hI'` of `interpHyps_of` and
`hq_of_parts`, and of the agreement of evaluation (`evAgree_steps_k`), at any `Ask`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ## The evaluation of a guarded body -/

section
variable {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
  {ps qs xs : List Id} {y y0 : Id} {b p : Expr} {vs : List Value} {vars : List Binding}

/-- The guarded body evaluates its body first, in the environment of the parameters `ps`, and has no result where it
has none. -/
theorem eval_guardWrap_of_body (hq : qs.Nodup) (hl : qs.length = vs.length) (hps : ps.length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) {res : Result Value}
    (hb : eval O P g n (.Env tys (bindsOf ps vs ++ bindsOf qs vs ++ vars)) b = res) (hres : ∀ v, res ≠ .Ok v) :
    eval O P g n (.Env tys (bindsOf qs vs ++ vars)) (guardWrap ps qs xs y y0 b p) = res := by
  have hlk := lookups_bindsOf vars hq hl
  have hr1 : qs.reverse.map (lookup_var (bindsOf qs vs ++ vars)) = vs.reverse.map .Ok := by
    rw [List.map_reverse, hlk, List.map_reverse]
  rw [guardWrap, eval, eval_letVars (by simp [hps]) (fun x hx hm => hpq x (List.mem_reverse.1 hx)
    (List.mem_reverse.1 hm)) hr1, bindsOf_reverse (hps.trans hl)]
  rw [List.append_assoc] at hb
  rw [hb]
  cases res with
  | Ok v => exact absurd rfl (hres v)
  | Stuck => rfl
  | OutOfFuel => rfl

/-- Where the body has the result `v` and the guarded body has a result other than running out of fuel, the guard
doesn't run out of fuel either. -/
theorem guard_ne_oof_of_guardWrap (hq : qs.Nodup) (hl : qs.length = vs.length) (hps : ps.length = qs.length)
    (hxs : xs.length = qs.length) (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs)
    (hy0x : y0 ∉ xs) {v : Value}
    (hb : eval O P g n (.Env tys (bindsOf ps vs ++ bindsOf qs vs ++ vars)) b = .Ok v)
    (h : eval O P g n (.Env tys (bindsOf qs vs ++ vars)) (guardWrap ps qs xs y y0 b p) ≠ .OutOfFuel) :
    eval O P g n (.Env tys (.Binding y v :: bindsOf xs vs ++ .Binding y0 v :: bindsOf qs vs ++ vars)) p ≠
      .OutOfFuel := by
  have hlk := lookups_bindsOf vars hq hl
  have hr1 : qs.reverse.map (lookup_var (bindsOf qs vs ++ vars)) = vs.reverse.map .Ok := by
    rw [List.map_reverse, hlk, List.map_reverse]
  rw [guardWrap, eval, eval_letVars (by simp [hps]) (fun x hx hm => hpq x (List.mem_reverse.1 hx)
    (List.mem_reverse.1 hm)) hr1, bindsOf_reverse (hps.trans hl)] at h
  rw [List.append_assoc] at hb
  rw [hb] at h
  simp only [env_bind] at h
  have hr2 : qs.reverse.map (lookup_var (.Binding y0 v :: (bindsOf qs vs ++ vars))) = vs.reverse.map .Ok := by
    rw [← hr1]
    exact List.map_congr_left fun z hz => lookup_not_key (fun e => hy0 (e ▸ List.mem_reverse.1 hz))
  rw [eval_letVars (by simp [hxs]) (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hr2,
    bindsOf_reverse (hxs.trans hl)] at h
  have hv : eval O P g n (.Env tys (bindsOf xs vs ++ .Binding y0 v :: (bindsOf qs vs ++ vars)))
      (.Variable y0) = .Ok v := by
    rw [eval]; simp only [env_vars]
    rw [lookup_bindsOf_not hy0x]; simp [lookup_var]
  rw [guardBody, eval, hv] at h
  simp only [env_bind] at h
  rw [eval, eval_bool] at h
  intro hp
  apply h
  simp only [List.cons_append, List.append_assoc] at hp ⊢
  rw [hp]

end

/-! ## Lookups of the guarded interpretations -/

theorem lookup_interpretation_map_stuck {g : Interpretation → Interpretation}
    (hg : ∀ i, interpKey (g i) = interpKey i) {f : Id} {tps : List Ty} :
    ∀ {is : List Interpretation}, lookup_interpretation is f tps = .Stuck →
      lookup_interpretation (is.map g) f tps = .Stuck
  | [], _ => rfl
  | i0 :: is, h => by
    obtain ⟨f', tps', qs, pts, r, c⟩ := i0
    have hk := hg (.Interpretation f' tps' qs pts r c)
    generalize e : g (.Interpretation f' tps' qs pts r c) = gi at hk
    obtain ⟨f'', tps'', qs'', pts'', r'', c''⟩ := gi
    simp only [interpKey, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [List.map_cons, e]
    simp only [lookup_interpretation] at h ⊢
    by_cases hc : f = f'' ∧ tps = tps''
    · simp only [hc, and_self, dite_true] at h; cases h
    · simp only [hc, dite_false] at h ⊢
      exact lookup_interpretation_map_stuck hg h

theorem lookup_interpretation_ne_oof {f : Id} {tps : List Ty} :
    ∀ {is : List Interpretation}, lookup_interpretation is f tps ≠ .OutOfFuel
  | [], h => by simp [lookup_interpretation] at h
  | i0 :: is, h => by
    obtain ⟨f', tps', qs, pts, r, c⟩ := i0
    simp only [lookup_interpretation] at h
    split at h
    · cases h
    · exact lookup_interpretation_ne_oof h

theorem lookup_interpretation_map_inv {g : Interpretation → Interpretation}
    (hg : ∀ i, interpKey (g i) = interpKey i) {f : Id} {tps : List Ty} {is : List Interpretation}
    {i' : Interpretation} (h : lookup_interpretation (is.map g) f tps = .Ok i') :
    ∃ i, lookup_interpretation is f tps = .Ok i ∧ g i = i' := by
  cases hl : lookup_interpretation is f tps with
  | Ok i => rw [lookup_interpretation_map_of hg hl] at h; cases h; exact ⟨i, rfl, rfl⟩
  | Stuck => rw [lookup_interpretation_map_stuck hg hl] at h; cases h
  | OutOfFuel => exact absurd hl lookup_interpretation_ne_oof

theorem bind_all_stuck_of_length {xs xs' : List Id} {vs : List Value} (hl : xs.length = xs'.length)
    (h : bind_all xs vs = .Stuck) : bind_all xs' vs = .Stuck := by
  cases h' : bind_all xs' vs with
  | Ok bs =>
    obtain ⟨-, hl'⟩ := bind_all_bindsOf h'
    rw [bind_all_eq_bindsOf (hl.trans hl')] at h; cases h
  | Stuck => rfl
  | OutOfFuel =>
    exfalso
    have : ∀ {xs : List Id} {vs : List Value}, bind_all xs vs ≠ .OutOfFuel := by
      intro xs
      induction xs with
      | nil => intro vs; cases vs <;> simp [bind_all]
      | cons x xs ih =>
        intro vs; cases vs with
        | nil => simp [bind_all]
        | cons v vs =>
          simp only [bind_all]
          cases hb : bind_all xs vs with
          | Ok => simp
          | Stuck => simp
          | OutOfFuel => exact absurd hb ih
    exact this h'

/-! ## The calls of interpretations, one fuel at a time -/

theorem callInterp_pos {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {g : Bool} {m : Int} (hm : 0 < m)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (xs : List Value) :
    callInterp O (.Program fs cs ss is eq ft) g m f tps tenv xs =
      match lookup_interpretation is f (erase_all (O.resolve_all tenv tps)) with
      | .Ok (.Interpretation _ _ params _ _ body) =>
        match bind_all params xs with
        | .Ok bs => eval O (.Program fs cs ss is eq ft) g (m - 1) (.Env [] bs) body
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  rw [callInterp]
  split
  · omega
  · rfl

theorem evIs_pred {α : Type} {g : Int → Result α} {r : Result α} (h : EvIs g r) : EvIs (fun m => g (m - 1)) r := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N + 1, fun m hm => hN (m - 1) (by omega)⟩

theorem evIs_const {α : Type} {g : Int → Result α} {r : Result α} (h : ∀ m, 0 < m → g m = r) : EvIs g r :=
  ⟨1, fun m hm => h m (by omega)⟩

section
variable {A : Ask} {P0 : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle} {P₁ P₂ : Program} {k : Int}

/-- **The body of an interpretation evaluates alike** in two programs where evaluation agrees, at arguments of the
types of the instance, where it type checks in the context of its parameters, with closures as `A` asks. -/
theorem body_evIs (hEv : EvAgree A P0 Q O₁ P₁ O₂ P₂ k) {GT' : List (Callee × List Ty × List Ty × Ty)}
    (hGT' : GTOk P0 GT') {qs : List Id} {Ts : List Ty} {U : Ty} {c : Expr} (hlen : qs.length = Ts.length)
    (hok : tcE (pCs P0) (pSs P0) GT' [] (qs.zip (erase_all Ts)) c = some (erase U))
    (hL : LamsOk A P0 GT' [] (qs.zip (erase_all Ts)) c) {xs : List Value} (hx : TCVLA A P0 (erase_all Ts) xs)
    {bs : List Binding} (hbs : bind_all qs xs = .Ok bs) (hQ : AsmsOk Q c)
    (hne : eval O₁ P₁ true k (.Env [] bs) c ≠ .OutOfFuel) :
    EvIs (fun m => eval O₂ P₂ true m (.Env [] bs) c) (eval O₁ P₁ true k (.Env [] bs) c) := by
  have hE := ctxV_bind (Ts := erase_all Ts) (ctxV_nil (A := A) (P := P0) (vs := [])) (by rwa [erase_all_erase_all]) hbs
  have hBd := CtxBound.bind (Γ := []) (vs := []) (b := c) (Ts := erase_all Ts)
    (by rw [erase_all_len]; exact hlen) hbs fun x _ _ => by simp [ibVarTy, lookup_var]
  simp only [append_env_nil, List.append_nil] at hE hBd
  exact hEv GT' hGT' [] _ c (erase U) [] bs [] bs hok (hL.root (.inr tysOk_nil)) rooted_self hE hBd tyAgree_nil
    hQ hne

end

/-! ## The guarded interpretations agree with the interpretations -/

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {is : List Interpretation} {A : Ask} {P0 Pu : Program}
  {Q : Expr → Prop} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {eq : FunctionEquality}
  {ft : FunctionTypes}

/-- The bodies of the interpretations type check in `P0`, at the types of each instance of a table that `P0` accepts,
with closures as `A` asks: as `interpsTypedAt_of_bodies` asks. -/
def BodiesTyped (A : Ask) (P0 : Program) (is : List Interpretation) : Prop :=
  ∀ GT, GTOk P0 GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
    ∀ f' us ps pts r body, lookup_interpretation is f tps = .Ok (.Interpretation f' us ps pts r body) →
    ∃ GT', GTOk P0 GT' ∧ ps.length = Ts.length ∧
      tcE (pCs P0) (pSs P0) GT' [] (ps.zip (erase_all Ts)) body = some (erase U) ∧
      LamsOk A P0 GT' [] (ps.zip (erase_all Ts)) body

/-- The guard of each guarded interpretation holds of the results of its original body, at the arguments of the
types of an instance of a table that `P0` accepts: in the program `G` of the guarded interpretations, with any
answers, it eventually evaluates to `true` where the body has the result in the program `P` of the
interpretations, with any answers. -/
def GuardHolds (O : Oracle) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) (A : Ask) (P0 P G : Program) :
    Prop :=
  ∀ (qa qb : Question → Bool) GT f Ts U qs pts r c T' y B q xs v, GTOk P0 GT → findInterp GT f [] = some (Ts, U) →
    TCVLA A P0 (erase_all Ts) xs → lookup_interpretation is f [] = .Ok (.Interpretation f [] qs pts r c) →
    guardCheck C R0 Re f = true → unintTyOf Re f = some T' → resTyOf T' = .RefinementType y B q →
    qs.length = (refParams T').length →
    (∃ k, eval (O.withAnswers qa) P true k (.Env [] (bindsOf qs xs)) c = .Ok v) →
      EvIs (fun m => eval (O.withAnswers qb) G true m (.Env [] (.Binding y v :: bindsOf (refParams T') xs))
        (resGuard R0 f)) (.Ok (.BoolV true))

/-- The names of a guarded body. -/
theorem guardNames {qs : List Id} {T' : Ty} {y : Id} {c p : Expr}
    (hlq : qs.length = (refParams T').length) (hfp : ∀ z ∈ fvE p, z = y ∨ z ∈ refParams T') :
    let qs' := freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length
    let y0 := freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length
    qs'.Nodup ∧ qs.length = qs'.length ∧ (refParams T').length = qs'.length ∧ (∀ x ∈ qs, x ∉ qs') ∧
      (∀ x ∈ refParams T', x ∉ qs') ∧ y0 ∉ qs' ∧ y0 ∉ refParams T' ∧ (∀ x ∈ qs', occurs_free x c = false) ∧
      (∀ z, occurs_free z p = true → z = y ∨ z ∈ refParams T') := by
  intro qs' y0
  have hlen := (freshNames_length (qs ++ refParams T' ++ [y] ++ fvE c) qs.length).symm
  refine ⟨freshNames_nodup _ _, hlen, by rw [← hlq]; exact hlen, fun x hx hx' => ?_, fun x hx hx' => ?_,
    freshAfter_not_mem_names _ _, fun h => ?_, fun x hx => ?_, fun z hz => hfp z (fvE_sound _ hz)⟩
  · exact freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  · exact freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  · exact freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  · cases h : occurs_free x c
    · rfl
    · exact absurd (List.mem_append_right _ (fvE_sound _ h)) (freshNames_not_mem hx)

end

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {is : List Interpretation} {A : Ask} {P0 Pu : Program}
  {Q : Expr → Prop} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {eq : FunctionEquality}
  {ft : FunctionTypes}

/-- The facts of `guardCheck` that the guarded bodies need: the free variables of the guard are the result and the
parameters of the refinement. -/
theorem guard_fv {f : Id} (hk : guardCheck C R0 Re f = true) {T' : Ty} {y : Id} {B : Ty} {q : Expr}
    (hT' : unintTyOf Re f = some T') (hr : resTyOf T' = .RefinementType y B q) :
    ∀ z ∈ fvE (resGuard R0 f), z = y ∨ z ∈ refParams T' := by
  obtain ⟨-, -, -, T1, T1', y1, B1, B1', p1, p1', -, -, hT1, hT1', hr1, hr1', -, -, -, hrp, -, -, -, -, -, hfp1, -⟩ :=
    guardCheck_spec hk
  rw [hT', Option.some.injEq] at hT1'
  subst hT1'
  rw [hr, Ty.RefinementType.injEq] at hr1'
  obtain ⟨rfl, -, -⟩ := hr1'
  rw [resGuard_eq hT1 hr1, hrp]
  exact hfp1

/-- **The calls of the guarded interpretations eventually have the results of the calls of the interpretations**, at
the fuel `n`, where evaluation agrees below it: the bodies that aren't guarded are the same, and a guarded body has
the result of the body that it guards, of which the guard holds (`GuardHolds`). -/
theorem interpsAgreeAt_guard (hB : BodiesTyped A P0 is)
    (hAQ : ∀ f us ps pts r c, Interpretation.Interpretation f us ps pts r c ∈ is → AsmsOk Q c)
    (hGd : GuardHolds O C R0 Re is A P0 (.Program fs cs ss is eq ft)
      (.Program fs cs ss (guardInterps C R0 Re is) eq ft))
    (qa qa' : Question → Bool) (n : Int)
    (hEv : EvAgreeBelow A P0 Pu Q (O.withAnswers qa) (.Program fs cs ss is eq ft) (O.withAnswers qa')
      (.Program fs cs ss (guardInterps C R0 Re is) eq ft) n) :
    InterpsAgreeAt A P0 (O.withAnswers qa) (.Program fs cs ss is eq ft) (O.withAnswers qa')
      (.Program fs cs ss (guardInterps C R0 Re is) eq ft) n := by
  intro GT hGT f tps Ts U hf tps0 tenv xs ht hx hne
  have hn' : 0 < n := by
    by_contra hn
    apply hne
    rw [callInterp]
    split
    · rfl
    · omega
  have hEv := (hEv hn').1
  have ht' : erase_all ((O.withAnswers qa').resolve_all tenv tps0) = tps := ht
  rw [callInterp_pos hn', ht] at hne ⊢
  cases hl : lookup_interpretation is f tps with
  | OutOfFuel => exact absurd hl lookup_interpretation_ne_oof
  | Stuck =>
    simp only [hl] at hne ⊢
    refine evIs_const fun m hm => ?_
    have hlGs : lookup_interpretation (guardInterps C R0 Re is) f tps = .Stuck :=
      lookup_interpretation_map_stuck (interpKey_guardInterp C R0 Re) hl
    rw [callInterp_pos hm, ht', hlGs]
  | Ok i =>
    obtain ⟨f', us, qs, pts, r, c⟩ := i
    simp only [hl] at hne ⊢
    have hlG : lookup_interpretation (guardInterps C R0 Re is) f tps =
        .Ok (guardInterp C R0 Re (.Interpretation f' us qs pts r c)) :=
      lookup_interpretation_map_of (interpKey_guardInterp C R0 Re) hl
    obtain ⟨GT', hGT', hlen, hok, hL⟩ := hB GT hGT f tps Ts U hf _ _ _ _ _ _ hl
    obtain ⟨rfl, rfl, hmem⟩ := lookup_interpretation_spec hl
    have hQc := hAQ _ _ _ _ _ _ hmem
    rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f' us qs pts r c with
      hg | ⟨T', y, B, q, hT', hr, hu, hk, hlq, hg⟩
    · rw [hg] at hlG
      cases hbs : bind_all qs xs with
      | OutOfFuel => simp [hbs] at hne
      | Stuck =>
        refine evIs_const fun m hm => ?_
        rw [callInterp_pos hm, ht', hlG]
        simp only [hbs]
      | Ok bs =>
        simp only [hbs] at hne ⊢
        obtain ⟨N, hN⟩ := body_evIs hEv hGT' hlen hok hL hx hbs hQc hne
        refine ⟨max N 0 + 1, fun m hm => ?_⟩
        dsimp only
        rw [callInterp_pos (by omega), ht', hlG]
        simp only [hbs]
        exact hN (m - 1) (by omega)
    · subst hu
      rw [hg] at hlG
      obtain ⟨hnd, hl1, hl2, hpq, hxq, hy0, hy0x, hfc, hfp⟩ :=
        guardNames (c := c) (p := resGuard R0 f') hlq (guard_fv hk hT' hr)
      cases hbs : bind_all qs xs with
      | OutOfFuel => simp [hbs] at hne
      | Stuck =>
        refine evIs_const fun m hm => ?_
        rw [callInterp_pos hm, ht', hlG]
        simp only [bind_all_stuck_of_length hl1 hbs]
      | Ok bs =>
        obtain ⟨rfl, hlx⟩ := bind_all_bindsOf hbs
        have hbs' := bind_all_eq_bindsOf (hl1.symm.trans hlx)
        simp only [hbs] at hne ⊢
        have hc := body_evIs hEv hGT' hlen hok hL hx hbs hQc hne
        have hloc : ∀ m, eval (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft) true m
            (.Env [] (bindsOf qs xs ++ bindsOf (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) xs ++ []))
            c = eval (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft) true m
            (.Env [] (bindsOf qs xs)) c := fun m => by
          rw [List.append_nil]; exact Inox.Local.eval_local (agree_bindsOf_append hfc hlx) m
        cases hR : eval (O.withAnswers qa) (.Program fs cs ss is eq ft) true (n - 1) (.Env [] (bindsOf qs xs)) c with
        | OutOfFuel => exact absurd hR hne
        | Stuck =>
          rw [hR] at hc
          obtain ⟨N, hN⟩ := hc
          refine ⟨max N 0 + 1, fun m hm => ?_⟩
          dsimp only
          rw [callInterp_pos (by omega), ht', hlG]
          simp only [hbs']
          rw [← List.append_nil (bindsOf _ xs)]
          exact eval_guardWrap_of_body hnd (hl1.symm.trans hlx) hl1 hpq
            (by rw [hloc]; exact hN (m - 1) (by omega)) fun v h => by cases h
        | Ok v =>
          rw [hR] at hc
          obtain ⟨N1, hN1⟩ := hc
          obtain ⟨N2, hN2⟩ := hGd qa qa' GT f' Ts U qs pts r c T' y B q xs v hGT hf hx hl hk hT' hr hlq
            ⟨_, hR⟩
          refine ⟨max (max N1 N2) 0 + 1, fun m hm => ?_⟩
          have := le_max_left N1 N2
          have := le_max_right N1 N2
          have := le_max_left (max N1 N2) 0
          have := le_max_right (max N1 N2) 0
          dsimp only
          rw [callInterp_pos (by omega), ht', hlG]
          simp only [hbs']
          rw [← List.append_nil (bindsOf _ xs)]
          refine (eval_guardWrap hnd (hl1.symm.trans hlx) hl1 hl2 hpq hxq hy0 hy0x).2
            ⟨by rw [hloc]; exact hN1 (m - 1) (by omega), ?_⟩
          have hag := agree_bindsOf (p := resGuard R0 f') (y := y) (r := v)
            (.Binding (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) v ::
              bindsOf (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) xs) [] hfp
            (hl2.trans (hl1.symm.trans hlx))
          rw [List.append_nil] at hag
          have := Inox.Local.eval_local (O := O.withAnswers qa')
            (P := .Program fs cs ss (guardInterps C R0 Re is) eq ft) (tys := []) hag (m - 1)
          simp only [List.cons_append, List.append_assoc, List.append_nil] at this ⊢
          rw [this]
          exact hN2 (m - 1) (by omega)

end

/-- An evaluation that has a result other than running out of fuel has the result that more fuel eventually gives. -/
theorem eval_settled {O : Oracle} (hO : O.Sound) {qa : Question → Bool} {P : Program} {env : Env} {e : Expr}
    {r : Result Value} (hev : EvIs (fun m => eval (O.withAnswers qa) P true m env e) r) {k : Int}
    (hk : eval (O.withAnswers qa) P true k env e ≠ .OutOfFuel) : eval (O.withAnswers qa) P true k env e = r := by
  obtain ⟨N, hN⟩ := hev
  have hle := Inox.BridgeWith.eval_mono_all (O := O) (qa := qa) (P := P) (g := true) hO (le_max_left k N) e env
  rw [Inox.QEquiv.eval_with_eq] at hle
  rcases hle with h | h
  · exact absurd h hk
  · rw [← h]; exact hN _ (le_max_right _ _)

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {is : List Interpretation} {A : Ask} {P0 Pu : Program}
  {Q : Expr → Prop} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {eq : FunctionEquality}
  {ft : FunctionTypes}

/-- **The calls of the interpretations eventually have the results of the calls of the guarded interpretations**, at
the fuel `n`, where evaluation agrees below it: where a guarded body has a result other than running out of fuel,
its body has one, which the original body eventually has, and of which the guard holds, so that it has no other. -/
theorem interpsAgreeAt_guard_back (hO : O.Sound) (hB : BodiesTyped A P0 is)
    (hAQ : ∀ f us ps pts r c, Interpretation.Interpretation f us ps pts r c ∈ is → AsmsOk Q c)
    (hGd : GuardHolds O C R0 Re is A P0 (.Program fs cs ss is eq ft)
      (.Program fs cs ss (guardInterps C R0 Re is) eq ft))
    (qa qa' : Question → Bool) (n : Int)
    (hEv : EvAgreeBelow A P0 Pu Q (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft)
      (O.withAnswers qa) (.Program fs cs ss is eq ft) n) :
    InterpsAgreeAt A P0 (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft)
      (O.withAnswers qa) (.Program fs cs ss is eq ft) n := by
  intro GT hGT f tps Ts U hf tps0 tenv xs ht hx hne
  have hn' : 0 < n := by
    by_contra hn
    apply hne
    rw [callInterp]
    split
    · rfl
    · omega
  have hEv := (hEv hn').1
  have ht' : erase_all ((O.withAnswers qa).resolve_all tenv tps0) = tps := ht
  rw [callInterp_pos hn', ht] at hne ⊢
  cases hl : lookup_interpretation is f tps with
  | OutOfFuel => exact absurd hl lookup_interpretation_ne_oof
  | Stuck =>
    have hlGs : lookup_interpretation (guardInterps C R0 Re is) f tps = .Stuck :=
      lookup_interpretation_map_stuck (interpKey_guardInterp C R0 Re) hl
    rw [hlGs]
    refine evIs_const fun m hm => ?_
    rw [callInterp_pos hm, ht', hl]
  | Ok i =>
    obtain ⟨f', us, qs, pts, r, c⟩ := i
    have hlG : lookup_interpretation (guardInterps C R0 Re is) f tps =
        .Ok (guardInterp C R0 Re (.Interpretation f' us qs pts r c)) :=
      lookup_interpretation_map_of (interpKey_guardInterp C R0 Re) hl
    obtain ⟨GT', hGT', hlen, hok, hL⟩ := hB GT hGT f tps Ts U hf _ _ _ _ _ _ hl
    obtain ⟨rfl, rfl, hmem⟩ := lookup_interpretation_spec hl
    have hQc := hAQ _ _ _ _ _ _ hmem
    rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f' us qs pts r c with
      hg | ⟨T', y, B, q, hT', hr, hu, hk, hlq, hg⟩
    · rw [hg] at hlG
      rw [hlG] at hne ⊢
      simp only at hne ⊢
      cases hbs : bind_all qs xs with
      | OutOfFuel => simp [hbs] at hne
      | Stuck =>
        refine evIs_const fun m hm => ?_
        dsimp only
        rw [callInterp_pos hm, ht', hl]
        simp only [hbs]
      | Ok bs =>
        simp only [hbs] at hne ⊢
        obtain ⟨N, hN⟩ := body_evIs hEv hGT' hlen hok hL hx hbs hQc hne
        refine ⟨max N 0 + 1, fun m hm => ?_⟩
        dsimp only
        rw [callInterp_pos (by omega), ht', hl]
        simp only [hbs]
        exact hN (m - 1) (by omega)
    · subst hu
      rw [hg] at hlG
      rw [hlG] at hne ⊢
      simp only at hne ⊢
      obtain ⟨hnd, hl1, hl2, hpq, hxq, hy0, hy0x, hfc, hfp⟩ :=
        guardNames (c := c) (p := resGuard R0 f') hlq (guard_fv hk hT' hr)
      cases hbs : bind_all qs xs with
      | OutOfFuel =>
        exfalso
        have : ∀ {xs : List Id} {vs : List Value}, bind_all xs vs ≠ .OutOfFuel := by
          intro xs
          induction xs with
          | nil => intro vs; cases vs <;> simp [bind_all]
          | cons x xs ih =>
            intro vs; cases vs with
            | nil => simp [bind_all]
            | cons v vs =>
              simp only [bind_all]
              cases hb : bind_all xs vs with
              | Ok => simp
              | Stuck => simp
              | OutOfFuel => exact absurd hb ih
        exact this hbs
      | Stuck =>
        rw [bind_all_stuck_of_length hl1 hbs]
        refine evIs_const fun m hm => ?_
        dsimp only
        rw [callInterp_pos hm, ht', hl]
        simp only [hbs]
      | Ok bs =>
        obtain ⟨rfl, hlx⟩ := bind_all_bindsOf hbs
        have hbs' := bind_all_eq_bindsOf (hl1.symm.trans hlx)
        rw [hbs'] at hne ⊢
        simp only at hne ⊢
        have hloc : eval (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft) true (n - 1)
            (.Env [] (bindsOf qs xs ++ bindsOf (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) xs ++ []))
            c = eval (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft) true (n - 1)
            (.Env [] (bindsOf qs xs)) c := by
          rw [List.append_nil]; exact Inox.Local.eval_local (agree_bindsOf_append hfc hlx) _
        -- the body of the interpretation, in `P`
        have hP : ∀ res, eval (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft) true (n - 1)
            (.Env [] (bindsOf qs xs)) c = res → res ≠ .OutOfFuel →
            EvIs (fun m => callInterp (O.withAnswers qa) (.Program fs cs ss is eq ft) true m f' tps0 tenv xs) res := by
          intro res hres hne'
          obtain ⟨N, hN⟩ := body_evIs hEv hGT' hlen hok hL hx hbs hQc (by rw [hres]; exact hne')
          refine ⟨max N 0 + 1, fun m hm => ?_⟩
          dsimp only
          rw [callInterp_pos (by omega), ht', hl]
          simp only [hbs]
          exact (hN (m - 1) (by omega)).trans hres
        rw [← List.append_nil (bindsOf _ xs)] at hne ⊢
        cases hR : eval (O.withAnswers qa') (.Program fs cs ss (guardInterps C R0 Re is) eq ft) true (n - 1)
            (.Env [] (bindsOf qs xs)) c with
        | OutOfFuel =>
          exact absurd (eval_guardWrap_of_body hnd (hl1.symm.trans hlx) hl1 hpq (hloc.trans hR)
            fun v h => by cases h) hne
        | Stuck =>
          rw [eval_guardWrap_of_body hnd (hl1.symm.trans hlx) hl1 hpq (hloc.trans hR) fun v h => by cases h]
          exact hP _ hR (by simp)
        | Ok v =>
          -- the body has the result `v` in `P` too, of which the guard holds
          have hPv := hP _ hR (by simp)
          obtain ⟨N, hN⟩ := hPv
          have hcP : ∃ k, eval (O.withAnswers qa) (.Program fs cs ss is eq ft) true k (.Env [] (bindsOf qs xs)) c =
              .Ok v := by
            have := hN (max N 0 + 1) (by have := le_max_left N 0; omega)
            dsimp only at this
            rw [callInterp_pos (by have := le_max_right N 0; omega), ht', hl] at this
            simp only [hbs] at this
            exact ⟨_, this⟩
          have hgd := hGd qa qa' GT f' Ts U qs pts r c T' y B q xs v hGT hf hx hl hk hT' hr hlq hcP
          have hgne := guard_ne_oof_of_guardWrap (p := resGuard R0 f') hnd (hl1.symm.trans hlx) hl1 hl2 hpq hxq hy0
            hy0x (hloc.trans hR) hne
          have hag := agree_bindsOf (p := resGuard R0 f') (y := y) (r := v)
            (.Binding (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) v ::
              bindsOf (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) xs) [] hfp
            (hl2.trans (hl1.symm.trans hlx))
          rw [List.append_nil] at hag
          have hloc' := Inox.Local.eval_local (O := O.withAnswers qa')
            (P := .Program fs cs ss (guardInterps C R0 Re is) eq ft) (tys := []) hag (n - 1)
          simp only [List.cons_append, List.append_assoc, List.append_nil] at hloc' hgne
          rw [hloc'] at hgne
          have hgt := eval_settled hO hgd hgne
          rw [(eval_guardWrap hnd (hl1.symm.trans hlx) hl1 hl2 hpq hxq hy0 hy0x).2
            ⟨hloc.trans hR, by simp only [List.cons_append, List.append_assoc, List.append_nil]; rw [hloc']; exact hgt⟩]
          exact ⟨N, hN⟩

end

/-! ## Evaluation without interpretations -/

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {eq : FunctionEquality}
  {ft : FunctionTypes}

/-- A program without interpretations accepts no table with an instance of an uninterpreted function, so the
interpretations agree vacuously. -/
theorem interpsAgreeAt_noInterps {A : Ask} {O₁ O₂ : Oracle} {P₁ P₂ : Program} (n : Int) :
    InterpsAgreeAt A (.Program fs cs ss [] eq ft) O₁ P₁ O₂ P₂ n := by
  intro GT hGT f tps Ts U hf
  obtain ⟨_, _, _, _, _, _, hl, -⟩ := findInterp_sig hGT hf
  simp [pIs, lookup_interpretation] at hl

/-- **Evaluation agrees in two programs that differ only in their interpretations**, with any answers and at every
fuel, for the expressions that type check in the program without interpretations, so that they call no
interpretation, with values without closures: where the functions come to no assumption and no sort has an
equality of its own. -/
theorem evAgree_noInterps (hO : O.Sound) (hF : FunsNA (.Program fs cs ss [] eq ft)) (hs : noEqs ss = true)
    (is is' : List Interpretation) (qa qb : Question → Bool) (n : Int) :
    EvAgree (Ask.collsNA O (.Program fs cs ss [] eq ft)) (.Program fs cs ss [] eq ft) (fun _ => False)
      (O.withAnswers qa) (.Program fs cs ss is eq ft) (O.withAnswers qb) (.Program fs cs ss is' eq ft) n := by
  have hIN : InterpsNA (.Program fs cs ss [] eq ft) := fun _ _ _ _ _ _ _ _ hl => by
    simp [pIs, lookup_interpretation] at hl
  have : EvalAdmits (Ask.collsNA O (.Program fs cs ss [] eq ft)) (.Program fs cs ss [] eq ft) :=
    evalAdmits_collsNA hF hIN
  have hEq : EqAlike O (.Program fs cs ss [] eq ft) (.Program fs cs ss is eq ft) :=
    eqAlike_of_noEqs hO.toSoundRest rfl rfl hs
  have : CollsIn (Ask.collsNA O (.Program fs cs ss [] eq ft)) (O.withAnswers qa) (.Program fs cs ss [] eq ft)
      (.Program fs cs ss is eq ft) := collsIn_collsNA_with hO hEq qa
  have : CollsIn (Ask.collsNA O (.Program fs cs ss [] eq ft)) (O.withAnswers qa).unguarded
      (.Program fs cs ss [] eq ft) (.Program fs cs ss is eq ft) :=
    collsIn_collsNA hO (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded hEq
  have hAl : ∀ js, AlikeBut (.Program fs cs ss [] eq ft) (.Program fs cs ss js eq ft) := fun _ => rfl
  have H := agreeSteps_withAnswers (A := Ask.collsNA O (.Program fs cs ss [] eq ft))
    (P := .Program fs cs ss [] eq ft) (Pu := .Program fs cs ss [] eq ft) (P₁ := .Program fs cs ss is eq ft)
    (P₂ := .Program fs cs ss is' eq ft) hO.toSoundRest qa qb (hAl is) (hAl is)
    (hAl is') (EqTyIn.of_all fun _ _ h => h) (fun n _ => interpsAgreeAt_noInterps n)
    (fun n _ => interpsAgreeAt_noInterps n)
  exact (evAgree_steps (Oracle.soundRest_withAnswers hO.toSoundRest qa) (hAl is) (hAl is') (hAl is)
    (hAl is') H (asmsIn_collsNA hF)
    (typedBy_in (Oracle.soundRest_withAnswers hO.toSoundRest qa) (hAl is) fun n => interpsTypedAt_nil rfl n)
    (typedBy_in (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded (hAl is)
      fun n => interpsTypedAt_nil rfl n) n).1

end


/-! ## The guards evaluate alike in the programs of the interpretations and of the guarded ones -/

/-- A table of instances of defined functions that a program accepts is one that any program of the same functions,
constructors and sorts accepts. -/
theorem gtOk_defined {P P' : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (h : GTOk P GT)
    (hd : ∀ q ∈ GT, ∃ g, q.1 = .DefinedFun g) (hf : Joined.progFuns P = Joined.progFuns P') (hc : pCs P = pCs P')
    (hs : pSs P = pSs P') : GTOk P' GT := by
  intro q hq
  obtain ⟨g, hg⟩ := hd q hq
  obtain ⟨k, tps, Ts, U⟩ := q
  dsimp only at hg
  subst hg
  have := h _ hq
  simp only [InstOk] at this ⊢
  rw [← hf, ← hc, ← hs]
  exact this

theorem instL_defined {gt : List Inst} (h : gt.all isInstance = true) :
    ∀ q ∈ instL gt, ∃ g, q.1 = .DefinedFun g := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
  have := List.all_eq_true.1 h i hi
  cases i with
  | Instance g tps ts u => exact ⟨g, rfl⟩
  | Interp | Assumption => simp [isInstance] at this

/-- **A guard evaluates alike in two programs of the input that differ only in their interpretations**, with any
answers: where it has a result in the first, the second eventually has it, at values without closures of the
types of its variables. The guard type checks with instances of defined functions only (`guardTyped`), so it calls
no interpretation (`evAgree_noInterps`). -/
theorem guard_evIs {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hF : FunsNA ({ R with interps := [] } : InputRead).program) (hs : noEqs R.sorts = true)
    {y : Id} {U : Ty} {xs : List Id} {ts : List Ty} {p : Expr} (hg : guardTyped R y U xs ts p = true)
    (hlt : xs.length = ts.length) {v : Value} {ws : List Value} (hlw : xs.length = ws.length)
    (hvs : TCVLA (Ask.collsNA O ({ R with interps := [] } : InputRead).program)
      ({ R with interps := [] } : InputRead).program (erase_all (erase U :: ts)) (v :: ws))
    (is is' : List Interpretation) (qa qb : Question → Bool) {k : Int} {w : Value}
    (h : eval (O.withAnswers qa) ({ R with interps := is } : InputRead).program true k
      (.Env [] (.Binding y v :: bindsOf xs ws)) p = .Ok w) :
    EvIs (fun m => eval (O.withAnswers qb) ({ R with interps := is' } : InputRead).program true m
      (.Env [] (.Binding y v :: bindsOf xs ws)) p) (.Ok w) := by
  obtain ⟨hpp, hai, hio, hty⟩ := guardTyped_spec hg
  have hbs : bind_all (y :: xs) (v :: ws) = .Ok (.Binding y v :: bindsOf xs ws) := by
    rw [bind_all_eq_bindsOf (by simp [hlw])]; rfl
  have hE := ctxV_bind (Ts := erase U :: ts) (ctxV_nil (A := Ask.collsNA O ({ R with interps := [] } : InputRead).program)
    (P := ({ R with interps := [] } : InputRead).program) (vs := [])) hvs hbs
  have hBd := CtxBound.bind (Γ := []) (vs := []) (b := p) (Ts := erase U :: ts)
    (by simp [hlt]) hbs fun x _ _ => by simp [ibVarTy, lookup_var]
  simp only [append_env_nil, List.append_nil] at hE hBd
  have hGT : GTOk ({ R with interps := [] } : InputRead).program (instL (guardInsts R p)) :=
    gtOk_defined (gtOk_of_instances_ok hio) (instL_defined hai) rfl rfl rfl
  have hok : tcE (pCs ({ R with interps := [] } : InputRead).program) (pSs ({ R with interps := [] } : InputRead).program)
      (instL (guardInsts R p)) [] ((y :: xs).zip (erase U :: ts)) p = some .BooleanType := by
    have hty := (type_of_eq R.funs R.ctors R.sorts R.interps _ _ (guardInsts R p) (sizeOf p + 1) p (by omega) [] _).symm.trans hty
    have e : ctxL (.Param y (erase U) :: zip_params xs ts) = (y :: xs).zip (erase U :: ts) := by
      rw [List.zip_cons_cons, ← ctxL_zip]; rfl
    rw [e] at hty
    simpa [optTyIs, InputRead.program, pCs, pSs] using hty
  have hA : AsmsOk (fun _ => False) p := asmsOk_of_pure _ p (Nat.lt_succ_self _) hpp
  have hne : eval (O.withAnswers qa) ({ R with interps := is } : InputRead).program true k
      (.Env [] (.Binding y v :: bindsOf xs ws)) p ≠ .OutOfFuel := by rw [h]; simp
  have := evAgree_noInterps hO hF hs is is' qa qb k _ hGT [] _ p _ [] _ [] _ hok (lamsAt_collsNA hA) rooted_self hE
    hBd tyAgree_nil hA hne
  change EvIs (fun m => eval (O.withAnswers qb) ({ R with interps := is' } : InputRead).program true m
    (.Env [] (.Binding y v :: bindsOf xs ws)) p) (eval (O.withAnswers qa) ({ R with interps := is } : InputRead).program
      true k (.Env [] (.Binding y v :: bindsOf xs ws)) p) at this
  rwa [h] at this

end Inox.BagInput
