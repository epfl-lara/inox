/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardedTransfer
public import Inox.BagInput.GuardedObligations
public import Inox.BagInput.GenericCopies
public import Inox.Joined.GTMonoSpec
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.KeepsOf
public import Inox.Joined.KeptAdmitted
public import Inox.Joined.InstComplete
import all Inox.Semantics

@[expose] public section

/-!
# The guarded program admits the values of the program

`guardInterps` keeps the function, the type arguments, the types of the parameters and the result of each
interpretation, and only the bodies of the interpretations differ between the program `P` with the interpretations and
the program `G` with the guarded ones. Nothing that types a value reads the bodies of the interpretations but
`instances_ok`, and the guarded body of an interpretation types as its original body does (`tcE_guardWrap_inv`): so
the type check of the guarded program accepts the tables that the guarded program does (`gtOk_of_guarded`), and the
values that the guarded program admits, the program admits (`admitted_of_guarded`, `Ask.admitted_of_guarded`). The
lambdas of the two programs are the same where the interpretations of the guarded functions are pure
(`genSig_guardInterps`, `listedLams_guardInterps`): the others, which may have quantifiers, are kept. So evaluation keeps what the
semantics admits in the guarded program where it does in the program (`keepsAdmitted_guarded`).

* `tcE_ctxErased`: the type of a pure expression depends on the types of its variables only up to erasure;
* `tcE_letVars`: the type of a body under `letVars`;
* `value_checks_interps`: `value-checks` doesn't read the bodies of the interpretations, but in the instances.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ## Types of pure expressions in contexts that agree up to erasure -/

/-- The contexts `Γ` and `Γ'` give their variables the same types, up to erasure. -/
def CtxErased (Γ Γ' : List (Id × Ty)) : Prop :=
  ∀ x, (ibVarTy Γ x).map erase = (ibVarTy Γ' x).map erase

theorem ibVarTy_append {Γ Δ : List (Id × Ty)} {x : Id} :
    ibVarTy (Γ ++ Δ) x = (ibVarTy Γ x).or (ibVarTy Δ x) := by
  induction Γ with
  | nil => simp [ibVarTy]
  | cons p Γ ih =>
    obtain ⟨y, T⟩ := p
    simp only [List.cons_append, ibVarTy]
    split
    · simp
    · exact ih

/-- The variables that an expression reads are bound alike in such contexts. -/
theorem CtxErased.ctxVars {Γ Γ' : List (Id × Ty)} (h : CtxErased Γ Γ') (e : Expr) :
    ctxVars Γ e = ctxVars Γ' e := by
  unfold Joined.ctxVars
  refine List.all_congr rfl fun x => ?_
  have := congrArg Option.isSome (h x)
  simpa only [Option.isSome_map] using this

/-- Lambdas capture variables of declared types alike in such contexts. -/
theorem CtxErased.declared {Γ Γ' : List (Id × Ty)} (h : CtxErased Γ Γ') {ss : List ADTSort} (e : Expr) :
    declared_params ss (freeTc e Γ Γ) = declared_params ss (freeTc e Γ' Γ') := by
  have key : ∀ {Γ Γ' : List (Id × Ty)}, CtxErased Γ Γ' → declared_params ss (freeTc e Γ Γ) = true →
      declared_params ss (freeTc e Γ' Γ') = true := fun h hd => by
    rw [declared_freeTc_self] at hd ⊢
    intro x T hx hf
    have hx' := h x
    rw [hx, Option.map_some, Option.map_eq_some_iff] at hx'
    obtain ⟨U, hU, he⟩ := hx'
    exact he ▸ hd x U hU hf
  exact Bool.eq_iff_iff.mpr ⟨key h, key fun x => (h x).symm⟩

theorem CtxErased.cons {Γ Γ' : List (Id × Ty)} (h : CtxErased Γ Γ') (y : Id) (T : Ty) :
    CtxErased ((y, T) :: Γ) ((y, T) :: Γ') := fun x => by
  simp only [ibVarTy]
  split
  · rfl
  · exact h x

theorem CtxErased.append {Γ Γ' : List (Id × Ty)} (h : CtxErased Γ Γ') (Δ : List (Id × Ty)) :
    CtxErased (Δ ++ Γ) (Δ ++ Γ') := fun x => by
  rw [ibVarTy_append, ibVarTy_append]
  cases ibVarTy Δ x <;> simp [h x]

variable {ss' : List ADTSort}

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
  {σ : List (Id × Ty)}

set_option maxHeartbeats 4000000 in
/-- **The type of a pure expression depends on the types of its variables only up to erasure**: a pure expression
has no assumption of propositions, which read the types of the variables that they capture. -/
theorem tcE_ctxErased : ∀ s, ∀ e : Expr, sizeOf e < s → pure_expr ss' e = true → ∀ Γ Γ', CtxErased Γ Γ' →
    tcE cs ss GT σ Γ e = tcE cs ss GT σ Γ' e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs hp Γ Γ' hR
    have E : ∀ a, sizeOf a < s → pure_expr ss' a = true → tcE cs ss GT σ Γ a = tcE cs ss GT σ Γ' a :=
      fun a ha hpa => ih a ha hpa Γ Γ' hR
    have EL : ∀ es : List Expr, sizeOf es < s → pure_exprs ss' es = true →
        tcL cs ss GT σ Γ es = tcL cs ss GT σ Γ' es := by
      intro es
      induction es with
      | nil => intro _ _; rfl
      | cons a rest ih2 =>
        intro hes hpe
        simp only [pure_exprs, Bool.and_eq_true] at hpe
        simp only [List.cons.sizeOf_spec] at hes
        simp only [tcL]
        rw [E a (by omega) hpe.1, ih2 (by omega) hpe.2]
    have EP : ∀ (es : List ExprPair) K V, sizeOf es < s → pure_entries ss' es = true →
        tcP cs ss GT σ Γ K V es = tcP cs ss GT σ Γ' K V es := by
      intro es
      induction es with
      | nil => intro _ _ _ _; rfl
      | cons p rest ih2 =>
        intro K V hes hpe
        obtain ⟨a, b⟩ := p
        simp only [pure_entries, Bool.and_eq_true] at hpe
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hes
        simp only [tcP]
        rw [E a (by omega) hpe.1.1, E b (by omega) hpe.1.2, ih2 K V (by omega) hpe.2]
    cases e <;> simp at hs <;> simp only [pure_expr, Bool.and_eq_true, Bool.false_eq_true] at hp
    case Variable x =>
      simp only [tcE]; exact hR x
    case Let y v b =>
      simp only [tcE]
      rw [E v (by omega) hp.1]
      cases tcE cs ss GT σ Γ' v with
      | none => rfl
      | some T => exact ih b (by omega) hp.2 _ _ (hR.cons y T)
    case Lambda ps b =>
      simp only [tcE]
      rw [ih b (by omega) hp.2 _ _ (hR.append _), hR.ctxVars, hR.declared]
    all_goals (try (casesm* _ ∧ _))
    all_goals simp (disch := first | omega | assumption) only [tcE, E, EL, EP]

end

/-! ## The types of guarded bodies -/

theorem ibVarTy_zip_map (f : Ty → Ty) {x : Id} : ∀ {ps : List Id} {Ts : List Ty},
    ibVarTy (ps.zip (Ts.map f)) x = (ibVarTy (ps.zip Ts) x).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, T :: Ts => by
    simp only [List.map_cons, List.zip_cons_cons, ibVarTy]
    split
    · rfl
    · exact ibVarTy_zip_map f

theorem ibVarTy_zip_none {x : Id} : ∀ {ps : List Id} {Ts : List Ty}, x ∉ ps → ibVarTy (ps.zip Ts) x = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, T :: Ts, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, ibVarTy, h.1, ite_false]
    exact ibVarTy_zip_none h.2

/-- The parameters with erased types give the types of the parameters, up to erasure. -/
theorem ctxErased_zip_erase (ps : List Id) (Ts : List Ty) : CtxErased (ps.zip (Ts.map erase)) (ps.zip Ts) := fun x => by
  rw [ibVarTy_zip_map, Option.map_map]
  cases ibVarTy (ps.zip Ts) x <;> simp [erase_erase]

theorem ibVarTy_zip_self : ∀ {qs : List Id} {Ts : List Ty}, qs.Nodup → qs.length = Ts.length →
    qs.map (ibVarTy (qs.zip Ts)) = Ts.map some
  | [], [], _, _ => rfl
  | q :: qs, T :: Ts, hn, hl => by
    simp only [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.map_cons, List.zip_cons_cons, ibVarTy, ite_true, List.cons.injEq, true_and]
    rw [← ibVarTy_zip_self hn.2 hl]
    exact List.map_congr_left fun z hz => by
      have : z ≠ q := fun e => hn.1 (e ▸ hz)
      simp [this]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem reverse_zip_reverse {α β : Type} : ∀ {l : List α} {l' : List β}, l.length = l'.length →
    (l.reverse.zip l'.reverse).reverse = l.zip l' := fun h => by
  rw [List.zip_eq_zipWith, ← List.reverse_zipWith h, List.reverse_reverse, List.zip_eq_zipWith]

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
  {σ : List (Id × Ty)}

/-- The type of a body under `letVars`, where the variables that it binds are apart from those that it reads, which the
context gives the types `Us`. -/
theorem tcE_letVars {e : Expr} : ∀ {xs zs : List Id} {Us : List Ty} {Γ : List (Id × Ty)},
    (∀ x ∈ xs, x ∉ zs) → zs.map (ibVarTy Γ) = Us.map some → xs.length = zs.length →
    tcE cs ss GT σ Γ (letVars xs zs e) = tcE cs ss GT σ ((xs.zip (Us.map erase)).reverse ++ Γ) e
  | [], [], [], Γ, _, _, _ => by simp [letVars]
  | x :: xs, z :: zs, U :: Us, Γ, hd, hz, hl => by
    simp only [List.map_cons, List.cons.injEq] at hz
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hd' : ∀ x' ∈ xs, x' ∉ zs := fun x' hx hm => hd x' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hm)
    have hz' : zs.map (ibVarTy ((x, erase U) :: Γ)) = Us.map some := by
      rw [← hz.2]
      exact List.map_congr_left fun z' hm => by
        have : z' ≠ x := fun e => hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hm)
        simp [ibVarTy, this]
    simp only [letVars, tcE, hz.1, Option.map_some]
    rw [tcE_letVars hd' hz' hl]
    simp [List.zip_cons_cons, List.reverse_cons, List.append_assoc]
  | [], _ :: _, _, _, _, _, hl | _ :: _, [], _, _, _, _, hl => by simp at hl
  | _ :: _, _ :: _, [], _, _, hz, _ => by simp at hz
  | [], [], _ :: _, _, _, hz, _ => by simp at hz

/-- A body under `letVars` that type checks does so in a context that gives the variables that are not bound the types
of the context. -/
theorem tcE_letVars_some {e : Expr} {T : Ty} : ∀ {xs zs : List Id} {Γ : List (Id × Ty)},
    tcE cs ss GT σ Γ (letVars xs zs e) = some T →
      ∃ Δ, (∀ w, w ∉ xs → ibVarTy (Δ ++ Γ) w = ibVarTy Γ w) ∧ tcE cs ss GT σ (Δ ++ Γ) e = some T
  | x :: xs, z :: zs, Γ, h => by
    simp only [letVars, tcE] at h
    cases hz : (ibVarTy Γ z).map erase with
    | none => rw [hz] at h; cases h
    | some U =>
      rw [hz] at h
      obtain ⟨Δ, hΔ, h⟩ := tcE_letVars_some (Γ := (x, U) :: Γ) h
      refine ⟨Δ ++ [(x, U)], fun w hw => ?_, by simpa using h⟩
      simp only [List.mem_cons, not_or] at hw
      rw [List.append_assoc, List.singleton_append, hΔ w hw.2]
      simp [ibVarTy, hw.1]
  | [], _, Γ, h => ⟨[], fun _ _ => rfl, by simpa [letVars] using h⟩
  | _ :: _, [], Γ, h => ⟨[], fun _ _ => rfl, by simpa [letVars] using h⟩

/-- **The guarded body of an interpretation types as its body**: where `guardWrap` binds the parameters `ps` of a pure
body `c` to fresh parameters `qs`, apart from the free variables of `c`, of the types `Ts`, and the result `y0` apart
from the parameters `xs` of the refinement, the type of the guarded body in the context of `qs` is that of
`c` in the context of `ps`. -/
theorem tcE_guardWrap_inv {O : Oracle} (hO : O.SoundRest) {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {ps qs xs : List Id} {y y0 : Id} {c p : Expr} {Ts : List Ty} {T : Ty}
    (hc : pure_expr ss' c = true) (hq : qs.Nodup) (hps : ps.length = qs.length) (hTs : qs.length = Ts.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hfv : ∀ x ∈ fvE c, x ∉ qs) (hy0x : y0 ∉ xs)
    (h : tcE (pCs P) (pSs P) GT σ (qs.zip Ts) (guardWrap ps qs xs y y0 c p) = some T) :
    tcE (pCs P) (pSs P) GT σ (ps.zip Ts) c = some T := by
  have hz : qs.reverse.map (ibVarTy (qs.zip Ts)) = Ts.reverse.map some := by
    rw [List.map_reverse, ibVarTy_zip_self hq hTs, List.map_reverse]
  simp only [guardWrap, tcE] at h
  rw [tcE_letVars (fun x hx hm => hpq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hz (by simp [hps]),
    List.map_reverse, reverse_zip_reverse (by simp [hps, hTs])] at h
  cases hA : tcE (pCs P) (pSs P) GT σ (ps.zip (Ts.map erase) ++ qs.zip Ts) c with
  | none => rw [hA] at h; cases h
  | some T0 =>
    rw [hA] at h
    obtain ⟨Δ, hΔ, h⟩ := tcE_letVars_some h
    have hy : ibVarTy (Δ ++ (y0, T0) :: qs.zip Ts) y0 = some T0 := by
      rw [hΔ y0 (fun hm => hy0x (List.mem_reverse.1 hm))]; simp [ibVarTy]
    simp only [guardBody, tcE, hy, Option.map_some, isError, Bool.false_eq_true, ite_false, ite_true] at h
    split at h
    · simp only [ibVarTy, ite_true, Option.map_some, Option.some.injEq] at h
      subst h
      rw [erase_erase, tcE_erased' hA,
        ← tcE_ctxErased _ c (Nat.lt_succ_self _) hc _ _ (ctxErased_zip_erase ps Ts), ← hA]
      refine (tcE_free_congr hO fun x hx => ?_).symm
      rw [ibVarTy_append, ibVarTy_zip_none (hfv x (fvE_sound c hx))]
      cases ibVarTy (ps.zip (Ts.map erase)) x <;> rfl
    · cases h

end

/-! ## The tables that the guarded program accepts -/

section
variable {C : Coverage} {R0 Re : InputRead}

theorem pIs_program (R : InputRead) : pIs R.program = R.interps := by
  unfold InputRead.program; rfl

/-- **The program accepts the tables that the guarded program accepts**, where the interpretations of the guarded functions are pure: an instance
of an uninterpreted function finds, in the program, the interpretation that the guarded one guards, of the same
signature, whose body types as the guarded body does (`tcE_guardWrap_inv`). This is `guardTransfer_parts`'s `hGT'`. -/
theorem gtOk_of_guarded {O : Oracle} (hO : O.SoundRest) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT) :
    GTOk ({ R0 with interps := is } : InputRead).program GT := by
  intro q hq
  obtain ⟨k, tps, Ts, U⟩ := q
  cases k with
  | DefinedFun g => exact h _ hq
  | Assumption => exact h _ hq
  | UninterpretedFun f =>
    obtain ⟨hd, f', us, ps, pts, r, body, hl, hlen, hTU, htc⟩ := h.unint hq rfl
    rw [pIs_program] at hl
    obtain ⟨i, hi, e⟩ := lookup_interpretation_map (interpKey_guardInterp C R0 Re) hl
    obtain ⟨f0, tps0, qs0, pts0, r0, c0⟩ := i
    have hm := (lookup_interpretation_spec hi).2.2
    have hpure := fun hgc => hok.guardedPure _ _ _ _ _ _ hm hgc
    have hl' : lookup_interpretation (pIs ({ R0 with interps := is } : InputRead).program) f (erase_all tps) =
        .Ok (.Interpretation f0 tps0 qs0 pts0 r0 c0) := by rw [pIs_program]; exact hi
    rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f0 tps0 qs0 pts0 r0 c0 with hg | ⟨T', y, B, p, -, -, -, hgc, hl0, hg⟩
    · rw [hg] at e
      injection e with e1 e2 e3 e4 e5 e6
      subst e1 e2 e3 e4 e5 e6
      exact ⟨hd, f', us, ps, pts, r, body, hl', hlen, hTU, htc⟩
    · rw [hg] at e
      injection e with e1 e2 e3 e4 e5 e6
      subst e1 e2 e4 e5
      subst e3 e6
      have hc := tcE_guardWrap_inv hO (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
        (hpure hgc) (freshNames_nodup _ _) (freshNames_length _ _).symm (by rw [← hlen])
        (fun x hx hx' => freshNames_not_mem hx'
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
        (fun x hx hx' => freshNames_not_mem hx' (List.mem_append_right _ hx))
        (fun hx => freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hx)))) htc
      exact ⟨hd, f', us, qs0, pts, r, c0, hl', by rw [← hlen, freshNames_length], hTU, hc⟩

end

/-! ## The signatures and the lambdas of the guarded program -/

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is js : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {S : USig}

/-- The lambdas that evaluation comes to don't depend on the interpretations of the program. -/
theorem lamsOf_interps : ∀ n Γ e, lamsOf (.Program fs cs ss is eqv ft) S n Γ e = lamsOf (.Program fs cs ss js eqv ft) S n Γ e
  | 0, _, _ => rfl
  | n + 1, Γ, e => by
    have hs : someTy (.Program fs cs ss is eqv ft) S = someTy (.Program fs cs ss js eqv ft) S := rfl
    have hl : lamsOf (.Program fs cs ss is eqv ft) S n = lamsOf (.Program fs cs ss js eqv ft) S n :=
      funext fun Γ => funext fun e => lamsOf_interps n Γ e
    cases e <;> simp only [lamsOf, hl, hs]

theorem funLamsWith_progs :
    funLamsWith (.Program fs cs ss is eqv ft) S = funLamsWith (.Program fs cs ss js eqv ft) S := by
  have h : lamsOf (.Program fs cs ss is eqv ft) S = lamsOf (.Program fs cs ss js eqv ft) S :=
    funext fun n => funext fun Γ => funext fun e => lamsOf_interps n Γ e
  unfold funLamsWith genLams lamsAll
  rw [h]
  rfl

theorem genLams_progs :
    genLams (.Program fs cs ss is eqv ft) S = genLams (.Program fs cs ss js eqv ft) S := by
  have h : lamsOf (.Program fs cs ss is eqv ft) S = lamsOf (.Program fs cs ss js eqv ft) S :=
    funext fun n => funext fun Γ => funext fun e => lamsOf_interps n Γ e
  funext Γ e
  unfold genLams lamsAll
  rw [h]
  rfl

end

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

section
variable {C : Coverage} {R0 Re : InputRead}

/-- The lambdas that the oracle lists are those of the bodies of the functions where the interpretations are pure,
which the interpretations don't change. -/
theorem listedLams_interps {is js : List Interpretation} (hi : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hj : InterpsPure ({ R0 with interps := js } : InputRead).program) (S : USig) :
    listedLams ({ R0 with interps := is } : InputRead).program S = listedLams ({ R0 with interps := js } : InputRead).program S := by
  rw [listedLams_pure hi, listedLams_pure hj]
  unfold InputRead.program
  exact funLamsWith_progs

/-- **The guarded interpretations list the lambdas of the interpretations**, where those of the guarded functions are
pure: the guarded bodies of these are pure, so neither is listed, and the others are kept. -/
theorem interpLamsWith_guardInterps {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) (S : USig) :
    interpLamsWith ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program S =
      interpLamsWith ({ R0 with interps := is } : InputRead).program S := by
  unfold interpLamsWith
  rw [pIs_program, pIs_program, guardInterps, List.flatMap_map]
  refine flatMap_congr_mem fun i hi => ?_
  obtain ⟨f, tps, qs, pts, r, c⟩ := i
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f tps qs pts r c with hg | ⟨T', y, B, q, -, -, -, hk, -, hg⟩
  · rw [hg]
    unfold InputRead.program
    dsimp only
    rw [genLams_progs (js := is)]
    rfl
  · rw [hg]
    have hp := hok.guardedPure _ _ _ _ _ _ hi hk
    have hp' := pure_guarded (C := C) (R0 := R0) (Re := Re) (T' := T') (y := y) (qs := qs) hk hp
    dsimp only
    exact (ite_eq_left hp').trans (ite_eq_left hp).symm

/-- **The guarded program lists the lambdas of the program**, where the interpretations of the guarded functions are
pure: the lambdas of the functions don't depend on the interpretations (`funLamsWith_progs`), and those of the
interpretations are kept (`interpLamsWith_guardInterps`). -/
theorem listedLams_guardInterps {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) (S : USig) :
    listedLams ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program S =
      listedLams ({ R0 with interps := is } : InputRead).program S := by
  unfold listedLams
  rw [interpLamsWith_guardInterps hok]
  congr 1
  unfold InputRead.program
  exact funLamsWith_progs

theorem closedTC_interps (is js : List Interpretation) :
    closedTC ({ R0 with interps := is } : InputRead).program = closedTC ({ R0 with interps := js } : InputRead).program :=
  rfl

/-- A guarded interpretation is of the function, type arguments, types of the parameters and result of the
interpretation. -/
theorem guardInterp_sig (f : Id) (us : List Ty) (qs : List Id) (pts : List Ty) (r : Ty) (c : Expr) :
    ∃ qs' c', guardInterp C R0 Re (.Interpretation f us qs pts r c) = .Interpretation f us qs' pts r c' := by
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f us qs pts r c with hg | ⟨T', y, B, q, -, -, -, -, -, hg'⟩
  · exact ⟨qs, c, hg⟩
  · exact ⟨_, _, hg'⟩

/-- The guarded interpretations fit the signatures that the interpretations fit, and conversely. -/
theorem sigsOk_guardInterps (is : List Interpretation) (S : USig) :
    SigsOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program S ↔
      SigsOk ({ R0 with interps := is } : InputRead).program S := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f us qs pts r body hm => ?_⟩
    rw [pIs_program] at hm
    obtain ⟨qs', c', e⟩ := guardInterp_sig (C := C) (R0 := R0) (Re := Re) f us qs pts r body
    exact h2 f us qs' pts r c' (by rw [pIs_program, ← e]; exact List.mem_map_of_mem hm)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f us qs' pts r c' hm => ?_⟩
    rw [pIs_program] at hm
    obtain ⟨qs, c, hi, -, -⟩ := mem_guardInterps hm
    exact h2 f us qs pts r c (by rw [pIs_program]; exact hi)

/-- The guarded program types its bodies generically with the types that the program does, and conversely, where the
interpretations of the guarded functions are pure. -/
theorem genericWith_guardInterps {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) (S : USig) :
    GenericWith ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program S ↔
      GenericWith ({ R0 with interps := is } : InputRead).program S := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(sigsOk_guardInterps is S).1 h1, fun g nm tparams ids pts r body hg ⟨GT, σ, Γ, Δ, ps, b, hl⟩ =>
      h2 g nm tparams ids pts r body hg ⟨GT, σ, Γ, Δ, ps, b,
        lamIn_congr (P := ({ R0 with interps := is } : InputRead).program)
          (P' := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) rfl rfl hl⟩,
      fun t ht =>
        let ⟨hd, ho⟩ := h3 t ((listedLams_guardInterps hok S).symm ▸ ht)
        ⟨hd, fun ⟨GT, σ, Γ, Δ, ps, b, hl⟩ => ho ⟨GT, σ, Γ, Δ, ps, b,
          lamIn_congr (P := ({ R0 with interps := is } : InputRead).program)
            (P' := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) rfl rfl hl⟩⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(sigsOk_guardInterps is S).2 h1, fun g nm tparams ids pts r body hg ⟨GT, σ, Γ, Δ, ps, b, hl⟩ =>
      h2 g nm tparams ids pts r body hg ⟨GT, σ, Γ, Δ, ps, b,
        lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
          (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl hl⟩,
      fun t ht =>
        let ⟨hd, ho⟩ := h3 t ((listedLams_guardInterps hok S) ▸ ht)
        ⟨hd, fun ⟨GT, σ, Γ, Δ, ps, b, hl⟩ => ho ⟨GT, σ, Γ, Δ, ps, b,
          lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
            (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl hl⟩⟩⟩

theorem genericBodies_guardInterps {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) :
    GenericBodies ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program ↔
      GenericBodies ({ R0 with interps := is } : InputRead).program :=
  exists_congr fun S => genericWith_guardInterps hok S

/-- **The guarded program has the signatures of the program.** -/
theorem genSig_guardInterps {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) :
    genSig ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program =
      genSig ({ R0 with interps := is } : InputRead).program := by
  have h : GenericWith ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program =
      GenericWith ({ R0 with interps := is } : InputRead).program :=
    funext fun S => propext (genericWith_guardInterps hok S)
  unfold genSig GenericBodies
  rw [h]

/-- **The guarded program lists the lambdas of the program.** -/
theorem progLams_guardInterps {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) :
    progLams ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program =
      progLams ({ R0 with interps := is } : InputRead).program := by
  unfold progLams
  rw [genSig_guardInterps hok]
  exact listedLams_guardInterps hok _

/-- **The guarded interpretations are as the guarded program asks of interpretations**, where the interpretations are:
they list the same lambdas (`interpLamsWith_guardInterps`), which declare their types alike. -/
theorem guardedOk_guarded {is : List Interpretation} (hok : GuardedInterpsOk C R0 Re is) :
    GuardedInterpsOk C R0 Re (guardInterps C R0 Re is) :=
  guardedOk_guardInterps hok fun S hS t ht => by
    rw [interpLamsWith_guardInterps hok] at ht
    obtain ⟨hd, ho⟩ := hok.wf.lams S ((sigsOk_guardInterps is S).1 hS) t ht
    exact ⟨hd, fun ⟨GT, σ, Γ, Δ, ps, b, hl⟩ => ho ⟨GT, σ, Γ, Δ, ps, b,
      lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
        (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl hl⟩⟩

/-- **Evaluation keeps what the semantics admits in the guarded program**, for an oracle that lists the lambdas of the
programs and admits every closure, where the program types its bodies generically, is closed and interprets
the guarded functions by pure bodies: as `keepsAdmitted_of_lists` gets it for the program. -/
theorem keepsAdmitted_guarded {O : Oracle} (hO : O.Sound) (hTA : O.Answered) (hAll : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hGB : GenericBodies ({ R0 with interps := is } : InputRead).program)
    (hcl : closedTC ({ R0 with interps := is } : InputRead).program = true)
    (hok : GuardedInterpsOk C R0 Re is)
    (hAs : AsmsAlike O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) :
    KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := by
  have hAC := (hAll ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program).listed.checked
    hO.toSoundRest (hLL _) fun _ _ h => h
  exact keepsAdmitted_lamsListed hO hTA hAC.joined.orOpaque hAC.joined.ev (hAll _).noOpaque.ev (hLL _)
    (genSig_spec ((genericBodies_guardInterps hok).2 hGB)) hcl (guardedOk_guarded hok).wf hAs

end

/-! ## The checks of values don't read the bodies of the interpretations -/

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is js : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst} {L L' : List LambdaEntry}

theorem captured_typed_interps_of {c : List Param} : ∀ {bs : List Binding} {seen : List Id},
    (∀ y a, Binding.Binding y a ∈ bs → ∀ t, value_checks O (.Program fs cs ss is eqv ft) gt L t a =
      value_checks O (.Program fs cs ss js eqv ft) gt L' t a) →
    captured_typed O (.Program fs cs ss is eqv ft) gt L c seen bs =
      captured_typed O (.Program fs cs ss js eqv ft) gt L' c seen bs
  | [], _, _ => by simp [captured_typed]
  | .Binding y w :: rest, seen, ih => by
    have ih' := fun z a (hm : Binding.Binding z a ∈ rest) => ih z a (.tail _ hm)
    simp only [captured_typed]
    by_cases hy : mem_id y seen = true
    · simp only [hy, ↓reduceDIte]
      exact captured_typed_interps_of ih'
    · simp only [hy, ↓reduceDIte, Bool.false_eq_true]
      rw [captured_typed_interps_of ih']
      cases ctx_type c y with
      | none => rfl
      | some t => simp only [ih y w (.head _)]

theorem values_check_interps_of : ∀ {ts : List Ty} {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O (.Program fs cs ss is eqv ft) gt L t a =
      value_checks O (.Program fs cs ss js eqv ft) gt L' t a) →
    values_check O (.Program fs cs ss is eqv ft) gt L ts xs = values_check O (.Program fs cs ss js eqv ft) gt L' ts xs
  | [], [], _ => by simp [values_check]
  | [], _ :: _, _ => by simp [values_check]
  | _ :: _, [], _ => by simp [values_check]
  | t :: ts, a :: xs, ih => by
    simp only [values_check, ih a (.head _) t, values_check_interps_of (fun b hb => ih b (.tail _ hb))]

theorem all_check_interps_of {t : Ty} : ∀ {xs : List Value},
    (∀ a ∈ xs, value_checks O (.Program fs cs ss is eqv ft) gt L t a =
      value_checks O (.Program fs cs ss js eqv ft) gt L' t a) →
    all_check O (.Program fs cs ss is eqv ft) gt L t xs = all_check O (.Program fs cs ss js eqv ft) gt L' t xs
  | [], _ => by simp [all_check]
  | a :: xs, ih => by
    simp only [all_check, ih a (.head _), all_check_interps_of (fun b hb => ih b (.tail _ hb))]

theorem bag_check_interps_of {t : Ty} : ∀ {xs : List BagEntry},
    (∀ a k, BagEntry.BagEntry a k ∈ xs → value_checks O (.Program fs cs ss is eqv ft) gt L t a =
      value_checks O (.Program fs cs ss js eqv ft) gt L' t a) →
    bag_check O (.Program fs cs ss is eqv ft) gt L t xs = bag_check O (.Program fs cs ss js eqv ft) gt L' t xs
  | [], _ => by simp [Semantics.bag_check]
  | .BagEntry a k :: xs, ih => by
    simp only [Semantics.bag_check, ih a k (.head _), bag_check_interps_of (fun b j hb => ih b j (.tail _ hb))]

theorem map_check_interps_of {k w : Ty} : ∀ {xs : List MapEntry},
    (∀ a c, MapEntry.MapEntry a c ∈ xs → ∀ t, value_checks O (.Program fs cs ss is eqv ft) gt L t a =
      value_checks O (.Program fs cs ss js eqv ft) gt L' t a ∧ value_checks O (.Program fs cs ss is eqv ft) gt L t c =
      value_checks O (.Program fs cs ss js eqv ft) gt L' t c) →
    map_check O (.Program fs cs ss is eqv ft) gt L k w xs = map_check O (.Program fs cs ss js eqv ft) gt L' k w xs
  | [], _ => by simp [map_check]
  | .MapEntry a c :: xs, ih => by
    simp only [map_check, (ih a c (.head _) k).1, (ih a c (.head _) w).2,
      map_check_interps_of (fun b d hb => ih b d (.tail _ hb))]

open Classical in
/-- **`value-checks` doesn't read the bodies of the interpretations**: it accepts the same values in two programs that
differ only in their interpretations, where their distinct values agree, with lists of lambdas that have the same
members. -/
theorem value_checks_interps
    (hD : ∀ n xs, distinct_values O (.Program fs cs ss is eqv ft) n xs = distinct_values O (.Program fs cs ss js eqv ft) n xs)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx L = mem_lambda ps b ctx L') :
    ∀ n (v : Value), sizeOf v < n → ∀ t, value_checks O (.Program fs cs ss is eqv ft) gt L t v =
      value_checks O (.Program fs cs ss js eqv ft) gt L' t v := by
  have hT : ∀ sub ctx e, type_of (.Program fs cs ss is eqv ft) gt sub ctx e = type_of (.Program fs cs ss js eqv ft) gt sub ctx e :=
    fun _ ctx e => type_of_interps ctx e
  have hDf : distinct_values O (.Program fs cs ss is eqv ft) = distinct_values O (.Program fs cs ss js eqv ft) :=
    funext fun n => funext fun xs => hD n xs
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    have IHv : ∀ a, sizeOf a < sizeOf v → ∀ t, value_checks O (.Program fs cs ss is eqv ft) gt L t a =
        value_checks O (.Program fs cs ss js eqv ft) gt L' t a := fun a ha t => ihn a (by omega) t
    suffices H : ∀ m, ∀ t, sizeOf t < m → value_checks O (.Program fs cs ss is eqv ft) gt L t v =
        value_checks O (.Program fs cs ss js eqv ft) gt L' t v from fun t => H _ t (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ihm =>
      intro t ht
      cases t with
      | TupleType ts =>
        cases v with
        | TupleV xs =>
          simp only [value_checks]
          exact values_check_interps_of (fun a ha t => IHv a (by have := List.sizeOf_lt_of_mem ha; simp; omega) t)
        | _ => simp [value_checks]
      | ADTType s tps =>
        cases v with
        | ADTV c tps' xs =>
          simp only [value_checks]
          cases field_types cs ss s tps c with
          | none => rfl
          | some Fs =>
            simp only
            rw [values_check_interps_of (fun a ha t => IHv a (by have := List.sizeOf_lt_of_mem ha; simp; omega) t)]
        | _ => simp [value_checks]
      | PropType =>
        cases v with
        | PropV e env =>
          cases env with
          | Env tys vars =>
          have hcap : ∀ c, captured_typed O (.Program fs cs ss is eqv ft) gt L c [] vars =
              captured_typed O (.Program fs cs ss js eqv ft) gt L' c [] vars := fun c =>
            captured_typed_interps_of (fun y a hm t => IHv a (by have := sizeOf_binding_lt hm; simp; omega) t)
          simp only [value_checks, decide_eq_decide]
          exact exists_congr fun c => by rw [hcap c]
        | _ => simp [value_checks]
      | SetType u =>
        cases v with
        | SetV t' xs =>
          simp only [value_checks]
          rw [hDf, all_check_interps_of (fun a ha => IHv a (by have := List.sizeOf_lt_of_mem ha; simp; omega) u)]
        | _ => simp [value_checks]
      | BagType u =>
        cases v with
        | BagV t' xs =>
          simp only [value_checks]
          rw [hDf, bag_check_interps_of (fun a k ha => IHv a (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) u)]
          rfl
        | _ => simp [value_checks]
      | MapType k w =>
        cases v with
        | MapV k' t' xs d =>
          simp only [value_checks]
          rw [hDf, map_check_interps_of (fun a c ha t => ⟨IHv a (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t,
            IHv c (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t⟩), IHv d (by simp) w]
        | _ => simp [value_checks]
      | RefinementType y u p =>
        simp only [value_checks]
        exact ihm u (by simp at ht; omega)
      | FunctionType ts u =>
        cases v with
        | ClosureV ps b env =>
          cases env with
          | Env tys vars =>
          have hcap : ∀ c, captured_typed O (.Program fs cs ss is eqv ft) gt L c [] vars =
              captured_typed O (.Program fs cs ss js eqv ft) gt L' c [] vars := fun c =>
            captured_typed_interps_of (fun y a hm t => IHv a (by have := sizeOf_binding_lt hm; simp; omega) t)
          apply Bool.eq_iff_iff.2
          simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hcap, hL, hT, program_sorts]
        | _ => simp [value_checks]
      | _ => simp only [value_checks]

end

/-! ## The guarded program admits the values of the program -/

theorem ids_fit_exactly_congr {ts : List Ty} : ∀ {xs ys : List Id}, xs.length = ys.length →
    ids_fit_exactly xs ts = ids_fit_exactly ys ts
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [ids_fit_exactly]
      exact ids_fit_exactly_congr (ts := ts) h
  | [], _ :: _, h | _ :: _, [], h => by simp at h

section
variable {C : Coverage} {R0 Re : InputRead}

/-- The guarded program lists, as a membership test, the lambdas that the program lists, for an oracle that lists the
lambdas of the programs. -/
theorem mem_lambdas_guarded {O : Oracle} (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) (ps : List Param) (b : Expr) (ctx : List Param) :
    mem_lambda ps b ctx (O.lambdas ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) =
      mem_lambda ps b ctx (O.lambdas ({ R0 with interps := is } : InputRead).program) := by
  apply Bool.eq_iff_iff.2
  rw [hLL _ ps b ctx, hLL _ ps b ctx, genSig_guardInterps hok, listedLams_guardInterps hok]

/-- **The oracle's lambdas of the guarded program are pure where those of the program are**, for an oracle that lists
the lambdas of the programs. -/
theorem lamsPure_guarded {O : Oracle} (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (h : O.LamsPure { R0 with interps := is }) : O.LamsPure { R0 with interps := guardInterps C R0 Re is } :=
  fun ps b ctx hm => h ps b ctx (by rw [← mem_lambdas_guarded hLL hok]; exact hm)

/-- **The oracle's lambdas of the guarded program come to no assumption where those of the program do**, for an oracle
that lists the lambdas of the programs. -/
theorem lamsNA_guarded {O : Oracle} (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (h : O.LamsNA { R0 with interps := is }) : O.LamsNA { R0 with interps := guardInterps C R0 Re is } :=
  fun ps b ctx hm => h ps b ctx (by rw [← mem_lambdas_guarded hLL hok]; exact hm)

/-- **The instances that the guarded program accepts, the program accepts**, where the interpretations of the guarded
functions are pure: the body of an interpretation types as its guarded body does (`tcE_guardWrap_inv`). -/
theorem instances_ok_of_guarded {O : Oracle} (hO : O.SoundRest) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) {gt : List Inst} :
    ∀ insts : List Inst, instances_ok ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program gt insts = true →
      instances_ok ({ R0 with interps := is } : InputRead).program gt insts = true := by
  unfold InputRead.program
  intro insts
  induction insts with
  | nil => intro _; rfl
  | cons i rest ih =>
    intro h
    cases i with
    | Instance g tps ts u =>
      simp only [instances_ok, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih h.2⟩
      have h1 := h.1
      revert h1
      cases lookup_fun R0.funs g with
      | Ok fd =>
        obtain ⟨_, tparams, ids, pts, r, body⟩ := fd
        simp only
        rw [type_of_interps (js := is)]
        exact id
      | _ => exact id
    | Assumption p sub ctx =>
      simp only [instances_ok, Bool.and_eq_true] at h ⊢
      exact ⟨some_assumption_ok_imp (fun _ _ _ hp => by
        rwa [← prop_checks_interps (is := guardInterps C R0 Re is)]) h.1, ih h.2⟩
    | Interp f tps ts u =>
      simp only [instances_ok, Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, ih h.2⟩
      have h1 := h.1.2
      revert h1
      cases hj : lookup_interpretation (guardInterps C R0 Re is) f (erase_all tps) with
      | Ok j =>
        obtain ⟨i, hi, rfl⟩ := lookup_interpretation_map (interpKey_guardInterp C R0 Re) hj
        obtain ⟨f0, tps0, qs0, pts0, r0, c0⟩ := i
        rw [hi]
        have hm := (lookup_interpretation_spec hi).2.2
        rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f0 tps0 qs0 pts0 r0 c0 with hg | ⟨T', y, B, p, -, -, -, hgc, hl0, hg⟩
        · rw [hg]
          simp only
          rw [type_of_interps (js := is)]
          exact id
        · rw [hg]
          simp only [Bool.and_eq_true]
          rintro ⟨⟨hids, hts⟩, hty⟩
          have hlen := Inox.Joined.ids_fit_exactly_length hids
          rw [freshNames_length] at hlen
          refine ⟨⟨by rw [ids_fit_exactly_congr (ys := freshNames (qs0 ++ refParams T' ++ [y] ++ fvE c0) qs0.length)
            (by rw [freshNames_length])]; exact hids, hts⟩, ?_⟩
          rw [type_of_eq _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self _), ctxL_zip_params] at hty ⊢
          cases hX : tcE R0.ctors R0.sorts (instL gt) (ctxL []) ((freshNames (qs0 ++ refParams T' ++ [y] ++ fvE c0) qs0.length).zip ts)
              (guardWrap qs0 (freshNames (qs0 ++ refParams T' ++ [y] ++ fvE c0) qs0.length) (refParams T') y
                (freshAfter (qs0 ++ refParams T' ++ [y] ++ fvE c0) qs0.length) c0 (resGuard R0 f0)) with
          | none => rw [hX] at hty; simp [is_type] at hty
          | some X =>
            rw [hX] at hty
            have hc := tcE_guardWrap_inv hO (P := .Program R0.funs R0.ctors R0.sorts is
                (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
                (if R0.total then .TotalFunctions else .PartialFunctions))
              (hok.guardedPure _ _ _ _ _ _ hm hgc) (freshNames_nodup _ _) (freshNames_length _ _).symm (by rw [freshNames_length, hlen])
              (fun x hx hx' => freshNames_not_mem hx'
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
              (fun x hx hx' => freshNames_not_mem hx' (List.mem_append_right _ hx))
              (fun hx => freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ hx)))) hX
            rw [show tcE R0.ctors R0.sorts (instL gt) (ctxL []) (qs0.zip ts) c0 = some X from hc]
            exact hty
      | _ => simp

end

section
variable {C : Coverage} {R0 Re : InputRead}

open Classical in
/-- **The closures that the guarded program admits as admissible, the program does**, with lists of lambdas that have
the same members, where the distinct values of the two programs agree and the interpretations of the guarded
functions are pure. -/
theorem admissible_of_guarded {O : Oracle} (hO : O.SoundRest) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hD : ∀ n xs, distinct_values O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n xs =
      distinct_values O ({ R0 with interps := is } : InputRead).program n xs)
    {L L' : List LambdaEntry} (hL : ∀ ps b ctx, mem_lambda ps b ctx L = mem_lambda ps b ctx L') {t : Ty} {v : Value}
    (h : admissible O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program L t v = true) :
    admissible O ({ R0 with interps := is } : InputRead).program L' t v = true := by
  unfold admissible at h ⊢
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h ⊢
  obtain ⟨w, gt, he, hi, hc⟩ := h
  refine ⟨w, gt, he, instances_ok_of_guarded hO hok gt hi, ?_⟩
  unfold InputRead.program at hD hc ⊢
  rw [← value_checks_interps hD hL _ w (Nat.lt_succ_self _)]
  exact hc

/-- **The closures that the guarded program admits, the program admits**, for an oracle that admits every closure and
lists the lambdas of the programs, where the distinct values of the two programs agree and the interpretations of the
guarded functions are pure. -/
theorem admitted_of_guarded {O : Oracle} (hO : O.SoundRest) (hAll : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hD : ∀ n xs, distinct_values O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n xs =
      distinct_values O ({ R0 with interps := is } : InputRead).program n xs) {t : Ty} {v : Value}
    (h : admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v = true) :
    admitted O ({ R0 with interps := is } : InputRead).program t v = true := by
  simp only [admitted, Bool.and_eq_true] at h ⊢
  refine ⟨admissible_of_guarded hO hok hD (mem_lambdas_guarded hLL hok) h.1, ?_⟩
  cases v with
  | ClosureV ps b env => simp [hAll _ _ _]
  | _ => exact h.2

/-- **What `Ask.admitted` asks in the guarded program, it asks in the program**, for an oracle that admits every
closure and lists the lambdas of the programs, where the equalities of values of the two programs agree and the
interpretations of the guarded functions are pure. This is `guardTransfer_parts`'s `hA'`. -/
theorem Ask.admitted_of_guarded {O : Oracle} (hO : O.SoundRest) (hAll : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hEq : EqAlike O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      ({ R0 with interps := is } : InputRead).program) (T : Ty) (v : Value)
    (h : Ask.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program T v) :
    Ask.admitted O ({ R0 with interps := is } : InputRead).program T v := by
  have hD := distinct_values_of_alike hO hEq
  cases T
  case FunctionType Ts U => exact BagInput.admitted_of_guarded hO hAll hLL hok hD h
  case «PiType» ps U =>
    intro Ts e
    have := (h Ts e).2.2
    rw [hAll _ _ _] at this
    cases this
  case SetType T =>
    cases v
    case SetV t xs =>
      obtain ⟨n, h⟩ := h
      exact ⟨n, by rw [← hD]; exact h⟩
    all_goals trivial
  case BagType T =>
    cases v
    case BagV t xs =>
      obtain ⟨he, hk, n, h⟩ := h
      exact ⟨he, hk, n, by rw [← hD]; exact h⟩
    all_goals trivial
  case MapType K V =>
    cases v
    case MapV kt vt xs d =>
      obtain ⟨n, h⟩ := h
      exact ⟨n, by rw [← hD]; exact h⟩
    all_goals trivial
  all_goals trivial

/-- `Ask.admitted_of_guarded`, where no sort of the input has an equality of its own (`sortsNoEq`, which `guardNoFn`
asks). -/
theorem Ask.admitted_of_guarded_noEq {O : Oracle} (hO : O.SoundRest) (hAll : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ Q, LamsListed O Q (genSig Q)) (hN : sortsNoEq R0 = true) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is) (T : Ty) (v : Value)
    (h : Ask.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program T v) :
    Ask.admitted O ({ R0 with interps := is } : InputRead).program T v :=
  Ask.admitted_of_guarded hO hAll hLL hok
    (eqAlike_inputs hO (R := { R0 with interps := is }) hN (pCs_program _) (pSs_program _) (pCs_program _)
      (pSs_program _)) T v h

end

/-- **The facts of the guarded program that `GuardRest` asks for**: evaluation keeps what it admits
(`keepsAdmitted_guarded`), the program accepts its tables (`gtOk_of_guarded`), the program admits what it admits
(`Ask.admitted_of_guarded_noEq`) and its lambdas come to no assumption (`lamsNA_guarded`), for an oracle that admits every closure
and lists the lambdas of the programs, where no sort has an equality of its own, and the program types its bodies
generically, is closed and interprets the guarded functions by pure bodies. -/
theorem guardedProgram_facts {C : Coverage} {R0 Re : InputRead} {O : Oracle} (hO : O.Sound) (hTA : O.Answered)
    (hAll : ∀ Q, O.AdmitsAll Q) (hLL : ∀ Q, LamsListed O Q (genSig Q)) (hN : sortsNoEq R0 = true)
    {is : List Interpretation} (hGB : GenericBodies ({ R0 with interps := is } : InputRead).program)
    (hcl : closedTC ({ R0 with interps := is } : InputRead).program = true)
    (hok : GuardedInterpsOk C R0 Re is) (hL : O.LamsNA { R0 with interps := is })
    (hAs : AsmsAlike O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) :
    KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program ∧
      (∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT →
        GTOk ({ R0 with interps := is } : InputRead).program GT) ∧
      (∀ T v, Ask.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program T v →
        Ask.admitted O ({ R0 with interps := is } : InputRead).program T v) ∧
      O.LamsNA { R0 with interps := guardInterps C R0 Re is } :=
  ⟨keepsAdmitted_guarded hO hTA hAll hLL hGB hcl hok hAs, fun _ => gtOk_of_guarded hO.toSoundRest hok,
    Ask.admitted_of_guarded_noEq hO.toSoundRest hAll hLL hN hok, lamsNA_guarded hLL hok hL⟩

/-! ## The guarded program accepts the tables of the program, with the instances of the guards -/

theorem CtxErased.cons' {Γ Γ' : List (Id × Ty)} (h : CtxErased Γ Γ') (y : Id) {T T' : Ty} (hT : erase T = erase T') :
    CtxErased ((y, T) :: Γ) ((y, T') :: Γ') := fun x => by
  simp only [ibVarTy]
  split
  · simp [hT]
  · exact h x

theorem ctxErased_zip (xs : List Id) {A B : List Ty} (h : A.map erase = B.map erase) :
    CtxErased (xs.zip A) (xs.zip B) := fun x => by
  rw [← ibVarTy_zip_map, ← ibVarTy_zip_map, h]

/-- **The guarded body of an interpretation types as its body**, where the guard types as a Boolean with the result
bound to `y` and the parameters `xs` of the refinement bound to the arguments: the converse of `tcE_guardWrap_inv`. -/
theorem tcE_guardWrap {O : Oracle} (hO : O.SoundRest) {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {ps qs xs : List Id} {y y0 : Id} {c p : Expr} {Ts : List Ty} {T : Ty}
    (hc : pure_expr ss' c = true) (hq : qs.Nodup) (hps : ps.length = qs.length) (hTs : qs.length = Ts.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hxs : xs.length = qs.length) (hfv : ∀ x ∈ fvE c, x ∉ qs)
    (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hcT : tcE (pCs P) (pSs P) GT σ (ps.zip Ts) c = some T)
    (hp : isTy .BooleanType (tcE (pCs P) (pSs P) GT σ
      ((y, erase T) :: (xs.zip (Ts.map erase) ++ (y0, T) :: qs.zip Ts)) p) = true) :
    tcE (pCs P) (pSs P) GT σ (qs.zip Ts) (guardWrap ps qs xs y y0 c p) = some T := by
  have hz : qs.reverse.map (ibVarTy (qs.zip Ts)) = Ts.reverse.map some := by
    rw [List.map_reverse, ibVarTy_zip_self hq hTs, List.map_reverse]
  have hA : tcE (pCs P) (pSs P) GT σ (ps.zip (Ts.map erase) ++ qs.zip Ts) c = some T := by
    rw [tcE_free_congr hO (Γ' := ps.zip (Ts.map erase)) fun x hx => ?_,
      tcE_ctxErased _ c (Nat.lt_succ_self _) hc _ _ (ctxErased_zip_erase ps Ts), hcT]
    rw [ibVarTy_append, ibVarTy_zip_none (hfv x (fvE_sound c hx))]
    cases ibVarTy (ps.zip (Ts.map erase)) x <;> rfl
  have hz' : qs.reverse.map (ibVarTy ((y0, T) :: qs.zip Ts)) = Ts.reverse.map some := by
    rw [← hz]
    exact List.map_congr_left fun z hm => by
      have : z ≠ y0 := fun e => hy0 (e ▸ List.mem_reverse.1 hm)
      simp [ibVarTy, this]
  have hy : ibVarTy (xs.zip (Ts.map erase) ++ (y0, T) :: qs.zip Ts) y0 = some T := by
    rw [ibVarTy_append, ibVarTy_zip_none hy0x]; simp [ibVarTy]
  simp only [guardWrap, tcE]
  rw [tcE_letVars (fun x hx hm => hpq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hz (by simp [hps]),
    List.map_reverse, reverse_zip_reverse (by simp [hps, hTs]), hA]
  simp only
  rw [tcE_letVars (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hz' (by simp [hxs]),
    List.map_reverse, reverse_zip_reverse (by simp [hxs, hTs])]
  rw [tcE_erased' hcT] at hp
  simp only [guardBody, tcE, hy, Option.map_some, tcE_erased' hcT, hp, isError, Bool.false_eq_true, ite_false,
    ite_true, ibVarTy]

/-- The instances of functions of the program in `GT` are at the types that the functions declare, up to erasure, at
their type arguments. -/
def FnsDecl (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ GT, ∀ g, q.1 = .DefinedFun g → ∃ nm tparams ids pts r body,
    lookup_fun (Joined.progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) ∧
      erase_all q.2.2.1 = erase_all (pts.map (esubst fun x => (tparams.zip q.2.1).lookup x)) ∧
      erase q.2.2.2 = erase (esubst (fun x => (tparams.zip q.2.1).lookup x) r)

theorem GTOk.fnsDecl {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (h : GTOk P GT) : FnsDecl P GT :=
  fun q hq g hg => by
    obtain ⟨nm, tparams, ids, pts, r, body, hl, -, ⟨h1, h2, -⟩, -⟩ := h.fn hq hg
    exact ⟨nm, tparams, ids, pts, r, body, hl, h1, h2⟩

theorem FnsDecl.append {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)} (h : FnsDecl P GT)
    (h' : FnsDecl P GT') : FnsDecl P (GT ++ GT') := fun q hq => by
  rcases List.mem_append.1 hq with hq | hq
  · exact h q hq
  · exact h' q hq

/-- **Instances of functions of the program at their declared types agree with the others of a table whose instances of
functions are at their declared types**, where the table has them. -/
theorem instAgree_of_decl {P : Program} {GT1 GT2 : List (Callee × List Ty × List Ty × Ty)} (h1 : FnsDecl P GT1)
    (h2 : FnsDecl P GT2) (hd : ∀ q ∈ GT1, ∃ g, q.1 = .DefinedFun g) (hsub : ∀ q ∈ GT1, q ∈ GT2) :
    InstAgree GT1 GT2 := by
  intro k tps Ts U h
  obtain ⟨q1, hq1, hk1, hK1, hr1⟩ := findK_spec h
  obtain ⟨r2, hf2⟩ := findK_isSome (hsub q1 hq1)
  rw [hk1, hK1] at hf2
  obtain ⟨Ts', U'⟩ := r2
  refine ⟨Ts', U', hf2, ?_⟩
  obtain ⟨q2, hq2, hk2, hK2, hr2⟩ := findK_spec hf2
  obtain ⟨g, hg⟩ := hd q1 hq1
  obtain ⟨nm, tparams, ids, pts, r, body, hl1, e1, e2⟩ := h1 q1 hq1 g hg
  obtain ⟨nm', tparams', ids', pts', r', body', hl2, e3, e4⟩ := h2 q2 hq2 g (hk2.trans (hk1.symm.trans hg))
  rw [hl1] at hl2
  simp only [Result.Ok.injEq, FunDef.FunDef.injEq] at hl2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl2
  rw [hr1] at e1 e2
  rw [hr2] at e3 e4
  refine ⟨?_, ?_⟩
  · rw [e3, e1, erases_esubst_zip, hK2, ← hK1, ← erases_esubst_zip]
  · rw [e4, e2, erase_esubst_zip', hK2, ← hK1, ← erase_esubst_zip']

theorem ibVarTy_zip_some {x : Id} : ∀ {ps : List Id} {Ts : List Ty}, x ∈ ps → ps.length ≤ Ts.length →
    ∃ t, ibVarTy (ps.zip Ts) x = some t
  | [], _, h, _ => by cases h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, T :: Ts, h, hl => by
    simp only [List.zip_cons_cons, ibVarTy]
    by_cases e : x = p
    · exact ⟨T, by simp [e]⟩
    · simp only [e, ite_false]
      exact ibVarTy_zip_some ((List.mem_cons.1 h).resolve_left e) (by simp at hl; omega)

section
variable {C : Coverage} {R0 Re : InputRead}

/-- The instances of the guards of the interpretations of `is` that `guardInterps` guards. -/
def guardGT (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : List Inst :=
  is.flatMap fun
    | .Interpretation f _ _ _ _ _ => if guardCheck C R0 Re f then guardInsts R0 (resGuard R0 f) else []

theorem mem_guardGT {is : List Interpretation} {i : Inst} (h : i ∈ guardGT C R0 Re is) :
    ∃ f tps qs pts r c, Interpretation.Interpretation f tps qs pts r c ∈ is ∧ guardCheck C R0 Re f = true ∧
      i ∈ guardInsts R0 (resGuard R0 f) := by
  obtain ⟨j, hm, hj⟩ := List.mem_flatMap.1 h
  obtain ⟨f, tps, qs, pts, r, c⟩ := j
  by_cases hg : guardCheck C R0 Re f = true
  · simp only [hg, ite_true] at hj; exact ⟨f, tps, qs, pts, r, c, hm, hg, hj⟩
  · simp [hg] at hj

theorem guardInsts_sub {is : List Interpretation} {f : Id} {tps : List Ty} {qs : List Id} {pts : List Ty} {r : Ty}
    {c : Expr} (hm : Interpretation.Interpretation f tps qs pts r c ∈ is) (hg : guardCheck C R0 Re f = true) :
    ∀ i ∈ guardInsts R0 (resGuard R0 f), i ∈ guardGT C R0 Re is := fun i hi =>
  List.mem_flatMap.2 ⟨_, hm, by simp only [hg, ite_true]; exact hi⟩

/-- The table of the guard of a function that `guardCheck` accepts has instances of functions alone, which the
program accepts. -/
theorem guardInsts_ok {f : Id} (hg : guardCheck C R0 Re f = true) :
    (guardInsts R0 (resGuard R0 f)).all isInstance = true ∧
      instances_ok R0.program (guardInsts R0 (resGuard R0 f)) (guardInsts R0 (resGuard R0 f)) = true := by
  obtain ⟨-, -, -, T, T', y, B, B', p, p', ks, k, hT, -, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ :=
    guardCheck_spec hg
  rw [resGuard_eq hT hr]
  obtain ⟨-, h1, h2, -⟩ := guardTyped_spec h0
  exact ⟨h1, h2⟩

theorem instL_defined {gt : List Inst} (h : gt.all isInstance = true) :
    ∀ q ∈ instL gt, ∃ g, q.1 = .DefinedFun g := fun q hq => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
  have := List.all_eq_true.1 h i hi
  cases i with
  | Instance g _ _ _ => exact ⟨g, rfl⟩
  | Interp | Assumption => cases this

/-- **The guarded program accepts the tables that the program accepts, with the instances of the guards**: an
instance of an uninterpreted function finds the guarded interpretation of the one that the program finds, whose
body types as the body (`tcE_guardWrap`), as its guard types in the context of the result and of the parameters of the
refinement (`guardTyped_spec`), at the types that the function declares (`InterpsDeclared`) up to erasure. This is
the converse of `gtOk_of_guarded`. -/
theorem gtOk_guarded {O : Oracle} (hO : O.SoundRest) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hid : InterpsDeclared ({ R0 with interps := is } : InputRead))
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    {GT : List (Callee × List Ty × List Ty × Ty)} (h : GTOk ({ R0 with interps := is } : InputRead).program GT) :
    GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      (GT ++ instL (guardGT C R0 Re is)) := by
  have hGGd : ∀ q ∈ instL (guardGT C R0 Re is), ∃ f tps qs pts r c,
      Interpretation.Interpretation f tps qs pts r c ∈ is ∧ guardCheck C R0 Re f = true ∧
      q ∈ instL (guardInsts R0 (resGuard R0 f)) := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    obtain ⟨f, tps, qs, pts, r, c, hm, hg, hi'⟩ := mem_guardGT hi
    exact ⟨f, tps, qs, pts, r, c, hm, hg, List.mem_map_of_mem hi'⟩
  have hFG : FnsDecl ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      (instL (guardGT C R0 Re is)) := fun q hq => by
    obtain ⟨f, -, -, -, -, -, -, hg, hq'⟩ := hGGd q hq
    exact GTOk.fnsDecl (gtOk_of_instances_ok (guardInsts_ok hg).2) q hq'
  have hFD : FnsDecl ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      (GT ++ instL (guardGT C R0 Re is)) := FnsDecl.append (fun q hq => GTOk.fnsDecl h q hq) hFG
  have hAgi : ∀ f tps qs pts r c, Interpretation.Interpretation f tps qs pts r c ∈ is → guardCheck C R0 Re f = true →
      InstAgree (instL (guardInsts R0 (resGuard R0 f))) (GT ++ instL (guardGT C R0 Re is)) :=
    fun f tps qs pts r c hm hg => instAgree_of_decl (GTOk.fnsDecl (gtOk_of_instances_ok (guardInsts_ok hg).2)) hFD
      (instL_defined (guardInsts_ok hg).1) fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
        exact List.mem_append_right _ (List.mem_map_of_mem (guardInsts_sub hm hg i hi))
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨k, tps, Ts, U⟩ := q
    cases k with
    | DefinedFun g =>
      obtain ⟨nm, tparams, ids, pts, r, body, hl, hlen, hty, htc⟩ := h.fn hq rfl
      exact ⟨nm, tparams, ids, pts, r, body, hl, hlen, hty, tcE_mono (instAgree_append _ _) _ _ _ htc⟩
    | Assumption =>
      obtain ⟨h0, h1⟩ := h _ hq
      exact ⟨h0, h1.imp fun _ _ _ => propTc_mono (instAgree_append _ _)⟩
    | UninterpretedFun f =>
      obtain ⟨hd, f', us, ps, pts, r, body, hl, hlen, hTU, htc⟩ := h.unint hq rfl
      rw [pIs_program] at hl
      have hl' := lookup_interpretation_map_of (interpKey_guardInterp C R0 Re) hl
      obtain ⟨-, -, hm⟩ := lookup_interpretation_spec hl
      have hpure := fun hgc => hok.guardedPure _ _ _ _ _ _ hm hgc
      have hcT := tcE_mono (instAgree_append GT (instL (guardGT C R0 Re is))) _ _ _ htc
      rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f' us ps pts r body with hg |
        ⟨T', y, B, p0, hT', hr', hus, hgc, hl0, hg⟩
      · rw [hg] at hl'
        exact ⟨hd, f', us, ps, pts, r, body, by rw [pIs_program]; exact hl', hlen, hTU, hcT⟩
      · rw [hg] at hl'
        refine ⟨hd, f', us, _, pts, r, _, by rw [pIs_program]; exact hl', by rw [freshNames_length, hlen], hTU, ?_⟩
        obtain ⟨-, -, -, T, T'', y', B1, B', p, p', ks, k, hT, hT'', hr, hr'', -, -, -, hrp, hlenT, -, -, -, -, hfvp, -, -,
          -, -, -, h0, -⟩ := guardCheck_spec hgc
        rw [hT'] at hT''
        cases hT''
        rw [hr'] at hr''
        injection hr'' with ey
        subst ey
        rw [resGuard_eq hT hr]
        obtain ⟨hpp, -, -, hty⟩ := guardTyped_spec h0
        -- the declared types
        obtain ⟨tparams, T0, hT0, htl, hpts, hrr⟩ := hid _ _ _ _ _ _ hm
        subst hus
        have htp : tparams = [] := List.eq_nil_of_length_eq_zero htl
        subst htp
        have hTT : T0 = T := by
          have h1 := hU f' T0 hT0; rw [hT] at h1; exact (Option.some.inj h1).symm
        subst hTT
        rw [List.zip_nil_left, tyAt_nil] at hpts hrr
        have hTs : erase_all Ts = erase_all (paramTysOf T0) := hTU.1.trans hpts
        have hUe : erase U = erase (resTyOf T0) := hTU.2.trans hrr
        have hlTs : (refParams T0).length = Ts.length := by
          have := congrArg List.length hTs; simp only [erase_all_len] at this; omega
        -- the guard in the context of the refinement
        have hty' := (type_of_eq _ _ _ _ _ _ _ _ p (Nat.lt_succ_self _) _ _).symm.trans hty
        have ec : ctxL (.Param y (erase (erase (resTyOf T0))) :: zip_params (refParams T0) (erase_all (paramTysOf T0))) =
            (y, erase (erase (resTyOf T0))) :: (refParams T0).zip (erase_all (paramTysOf T0)) := by
          rw [← ctxL_zip_params]; rfl
        rw [ec] at hty'
        have hA := hAgi _ _ _ _ _ _ hm hgc
        rw [resGuard_eq hT hr] at hA
        have hty2 := tcE_mono hA p _ _ hty'
        have hz : tcE (pCs ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
            (pSs ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
            (GT ++ instL (guardGT C R0 Re is)) [] ((y, erase (erase U)) :: (refParams T0).zip (Ts.map erase)) p =
            some .BooleanType := by
          rw [tcE_ctxErased _ p (Nat.lt_succ_self _) hpp _ ((y, erase (erase (resTyOf T0))) ::
            (refParams T0).zip (erase_all (paramTysOf T0)))
            (CtxErased.cons' (ctxErased_zip _ (by
              simp only [← erase_all_eq_map_erase, erase_all_erase_all, hTs])) y (by
              simp only [erase_erase, hUe]))]
          exact hty2
        have hfr := tcE_free_congr hO (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
          (GT := GT ++ instL (guardGT C R0 Re is)) (σ := [])
          (Γ := (y, erase (erase U)) :: ((refParams T0).zip (Ts.map erase) ++
            (freshAfter (ps ++ refParams T0 ++ [y] ++ fvE body) ps.length, erase U) ::
              (freshNames (ps ++ refParams T0 ++ [y] ++ fvE body) ps.length).zip Ts))
          (Γ' := (y, erase (erase U)) :: (refParams T0).zip (Ts.map erase)) (e := p) fun x hx => by
            rcases hfvp x (fvE_sound p hx) with e | e
            · subst e; simp [ibVarTy]
            · by_cases exy : x = y
              · subst exy; simp [ibVarTy]
              · simp only [ibVarTy, exy, ite_false]
                rw [ibVarTy_append]
                obtain ⟨t, ht⟩ := ibVarTy_zip_some (Ts := Ts.map erase) e (by simp [hlTs])
                rw [ht]; rfl
        rw [hrp] at hl0 ⊢
        refine tcE_guardWrap hO (hpure hgc) (freshNames_nodup _ _) (freshNames_length _ _).symm
          (by rw [freshNames_length, hlen])
          (fun x hx hx' => freshNames_not_mem hx'
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
          (fun x hx hx' => freshNames_not_mem hx'
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
          (by rw [freshNames_length, hl0])
          (fun x hx hx' => freshNames_not_mem hx' (List.mem_append_right _ hx))
          (freshAfter_not_mem_names _ _)
          (fun hx => freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ hx)))) hcT ?_
        rw [hfr, hz]; rfl
  · obtain ⟨f, tps0, qs0, pts0, r0, c0, hm, hg, hq'⟩ := hGGd q hq
    have hA := hAgi _ _ _ _ _ _ hm hg
    have hok := gtOk_of_instances_ok (guardInsts_ok hg).2 q hq'
    obtain ⟨g, hgq⟩ := instL_defined (guardInsts_ok hg).1 q hq'
    obtain ⟨k, tps, Ts, U⟩ := q
    simp only at hgq
    subst hgq
    obtain ⟨nm, tparams, ids, pts, r, body, hl, hlen, hty, htc⟩ := hok
    exact ⟨nm, tparams, ids, pts, r, body, hl, hlen, hty, tcE_mono hA _ _ _ htc⟩

/-- `gtOk_guarded` as `guardTransfer_parts`'s `hGT` asks it: a table that the program accepts agrees with one that the
guarded program accepts. -/
theorem gtOk_guarded_agree {O : Oracle} (hO : O.SoundRest) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hid : InterpsDeclared ({ R0 with interps := is } : InputRead))
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T) (GT : List (Callee × List Ty × List Ty × Ty))
    (h : GTOk ({ R0 with interps := is } : InputRead).program GT) :
    ∃ GT', InstAgree GT GT' ∧ GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT' :=
  ⟨_, instAgree_append _ _, gtOk_guarded hO hok hid hU h⟩

/-- **The guarded program accepts the instances that the program accepts, with the instances of the guards.** -/
theorem instances_ok_guarded {O : Oracle} (hO : O.SoundRest) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hid : InterpsDeclared ({ R0 with interps := is } : InputRead))
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T) {gt : List Inst}
    (h : instances_ok ({ R0 with interps := is } : InputRead).program gt gt = true) :
    instances_ok ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (gt ++ guardGT C R0 Re is)
      (gt ++ guardGT C R0 Re is) = true := by
  have hG := gtOk_guarded (C := C) (Re := Re) hO hok hid hU (gtOk_of_instances_ok h)
  rw [← instL_append] at hG
  exact instances_ok_of_gtOk hG

open Classical in
/-- **The closures that the program admits as admissible, the guarded program does**, with lists of lambdas that have
the same members, where the distinct values of the two programs agree, the interpretations of the guarded functions are pure and at the types
that the input declares: the values check under the instances with those of the guards. The converse of
`admissible_of_guarded`. -/
theorem admissible_guarded {O : Oracle} (hO : O.SoundRest) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hid : InterpsDeclared ({ R0 with interps := is } : InputRead))
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hD : ∀ n xs, distinct_values O ({ R0 with interps := is } : InputRead).program n xs =
      distinct_values O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n xs)
    {L L' : List LambdaEntry} (hL : ∀ ps b ctx, mem_lambda ps b ctx L = mem_lambda ps b ctx L') {t : Ty} {v : Value}
    (h : admissible O ({ R0 with interps := is } : InputRead).program L t v = true) :
    admissible O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program L' t v = true := by
  unfold admissible at h ⊢
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h ⊢
  obtain ⟨w, gt, he, hi, hc⟩ := h
  refine ⟨w, gt ++ guardGT C R0 Re is, he, instances_ok_guarded hO hok hid hU hi, ?_⟩
  have hc' := value_checks_mono (gt' := gt ++ guardGT C R0 Re is)
    (by rw [instL_append]; exact instAgree_append _ _) _ w (Nat.lt_succ_self _) _ hc
  unfold InputRead.program at hD hc' ⊢
  rw [← value_checks_interps hD hL _ w (Nat.lt_succ_self _)]
  exact hc'

/-- **The closures that the program admits, the guarded program admits**, for an oracle that admits every closure and
lists the lambdas of the programs. -/
theorem admitted_guarded {O : Oracle} (hO : O.SoundRest) (hAll : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hid : InterpsDeclared ({ R0 with interps := is } : InputRead))
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hD : ∀ n xs, distinct_values O ({ R0 with interps := is } : InputRead).program n xs =
      distinct_values O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n xs) {t : Ty} {v : Value}
    (h : admitted O ({ R0 with interps := is } : InputRead).program t v = true) :
    admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v = true := by
  simp only [admitted, Bool.and_eq_true] at h ⊢
  refine ⟨admissible_guarded hO hok hid hU hD (fun ps b ctx => (mem_lambdas_guarded hLL hok ps b ctx).symm) h.1, ?_⟩
  cases v with
  | ClosureV ps b env => simp [hAll _ _ _]
  | _ => exact h.2

/-- **The program and the guarded program admit the same values**, for an oracle that admits every closure and lists the
lambdas of the programs, where the distinct values of the two programs agree, and the interpretations of the guarded functions are pure
and at the types that the input declares. -/
theorem admitted_guarded_eq {O : Oracle} (hO : O.SoundRest) (hAll : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hid : InterpsDeclared ({ R0 with interps := is } : InputRead))
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hD : ∀ n xs, distinct_values O ({ R0 with interps := is } : InputRead).program n xs =
      distinct_values O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n xs) (t : Ty) (v : Value) :
    admitted O ({ R0 with interps := is } : InputRead).program t v =
      admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v :=
  Bool.eq_iff_iff.2 ⟨admitted_guarded hO hAll hLL hok hid hU hD,
    admitted_of_guarded hO hAll hLL hok fun n xs => (hD n xs).symm⟩

/-- **What `Ask.admitted` asks in the program, it asks in the guarded program**, where the equalities of values of the
two programs agree. -/
theorem Ask.admitted_guarded {O : Oracle} (hO : O.SoundRest) (hAll : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ Q, LamsListed O Q (genSig Q)) {is : List Interpretation}
    (hok : GuardedInterpsOk C R0 Re is)
    (hid : InterpsDeclared ({ R0 with interps := is } : InputRead))
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hEq : EqAlike O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      ({ R0 with interps := is } : InputRead).program) (T : Ty) (v : Value)
    (h : Ask.admitted O ({ R0 with interps := is } : InputRead).program T v) :
    Ask.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program T v := by
  have hD := distinct_values_of_alike hO hEq
  cases T
  case FunctionType Ts U => exact BagInput.admitted_guarded hO hAll hLL hok hid hU (fun n xs => (hD n xs).symm) h
  case «PiType» ps U =>
    intro Ts e
    have := (h Ts e).2.2
    rw [hAll _ _ _] at this
    cases this
  case SetType T =>
    cases v
    case SetV t xs =>
      obtain ⟨n, h⟩ := h
      exact ⟨n, by rw [hD]; exact h⟩
    all_goals trivial
  case BagType T =>
    cases v
    case BagV t xs =>
      obtain ⟨he, hk, n, h⟩ := h
      exact ⟨he, hk, n, by rw [hD]; exact h⟩
    all_goals trivial
  case MapType K V =>
    cases v
    case MapV kt vt xs d =>
      obtain ⟨n, h⟩ := h
      exact ⟨n, by rw [hD]; exact h⟩
    all_goals trivial
  all_goals trivial

end

end Inox.BagInput
