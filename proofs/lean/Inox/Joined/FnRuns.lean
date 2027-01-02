/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTyped
public import Inox.Joined.LamResults
public import Inox.Joined.SameMix
import all Inox.Semantics

@[expose] public section

/-!
# Lambdas whose bodies have values of their types

A closure is of a type of functions where it has values of the type of its results at all arguments, and gives equal
results at equal arguments (`has_type`). `typedClo` computes the first of a lambda, and `typedClo_runs` proves it,
whatever the types of its parameters are: that the closure is congruent may follow from elsewhere, as it does in
an input whose bags are encoded.
-/

namespace Inox.Joined
open Inox.Semantics

/-- The closure `f` has values at the arguments of the types `Ts`, which are of the type `U`, and is of the type of
functions between these where it is congruent. -/
structure FnRuns (O : Oracle) (P : Program) (Ts : List Ty) (U : Ty) (f : Value) : Prop where
  args : ∀ vs, O.have_types P (.Env [] []) vs Ts = true → TCVL O P Ts vs
  typed : O.function_has_type P (.Env [] []) f Ts U = true
  ends : O.function_terminates P (.Env [] []) f Ts = true
  hasType : O.congruent P f = true → TypedV O P (.FunctionType Ts U) f
  /-- arguments that are one value, or the same at types of `congTy`, give the same results -/
  mix : outcomeTy (pCs P) (pSs P) U = true → ∀ vs ws, O.have_types P (.Env [] []) vs Ts = true →
    O.have_types P (.Env [] []) ws Ts = true →
    SameMix (fun T => congTy (pCs P) (pSs P) T = true) (fun v w => ∀ n, same_upto O P n v w = true)
      (.TupleType Ts) (.TupleV vs) (.TupleV ws) →
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, same_upto O P n x y = true

/-- The results of a closure that type checks are of the type of its results as Inox types it, where those of its
applications to values of its types are. -/
theorem fht_of_tcv {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty}
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts) (hE2 : erase U = U)
    {ps : List Param} {b : Expr} {e : Env}
    (hr : ∀ qa, O.ConsistentC qa → ∀ E vs, TCVL O P Ts vs → (∀ x ∈ vs, O.AdmitNeed P x) →
      openAns O (.have_types P (.Env [] E) vs Ts) = true → ∀ fuel r,
      apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r →
        O.DetC QEquiv.SQ (.has_type P (.Env [] E) r U) true) (E : List Binding) :
    O.DetC QEquiv.SQ (.function_has_type P (.Env [] E) (.ClosureV ps b e) Ts U) true := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have hmem : ∀ T ∈ Ts, tcvTy ss (tcvSorts cs ss)
      (erase (Intended.resolveT [] T)) = true := fun T hm => by
    rw [QEquiv.resolveT_nil, erased_mem hE1 hm]; exact tcvTys_all.mp hTs T hm
  have hE' : erase_all (Intended.resolveA [] Ts) = Ts := by rw [QEquiv.resolveA_nil, hE1]
  have hV : ∀ E vs, openAns O (.have_types _ (.Env [] E) vs Ts) = true →
      TCVL O (.Program fs cs ss is eqs ft) Ts vs := fun E vs hv => by
    have := tcvl_of_types (A := .admitted O (.Program fs cs ss is eqs ft)) hTW.toAnswered
      (tenv := []) (fun x _ T hm hs => tcv_of_typed (A := .admitted O (.Program fs cs ss is eqs ft))
        (fs := fs) (is := is) (eqs := eqs) (ft := ft) hO hTW.toAnswered x [] T E (hmem T hm)
        (open_type hTW hs)) hv
    rwa [hE'] at this
  have htd : ∀ E, O.DetC QEquiv.SQ (.function_has_type (.Program fs cs ss is eqs ft) (.Env [] E)
      (.ClosureV ps b e) Ts U) true := fun E => hTW.step fun qa hqa => by
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
      Inox.Bridge.resolve_empty hO, hE1, hE2]
    by_cases ha : apply_with O qa (.Program fs cs ss is eqs ft) true fuel (.ClosureV ps b e) vs
        = .Ok r
    · have h1 : (!qa (.have_types (.Program fs cs ss is eqs ft) (.Env [] E) vs Ts) ||
          qa (.has_type (.Program fs cs ss is eqs ft) (.Env [] E) r U)) = true := by
        cases hv : qa (.have_types (.Program fs cs ss is eqs ft) (.Env [] E) vs Ts)
        · rfl
        · simp [hqa.2 _ _ (hr qa hqa E vs (hV E vs (openAns_of hqa hv))
          (admitNeed_of_types hO hTW (fun T hm => by
            have := hmem T hm
            rwa [QEquiv.resolveT_nil] at this)
            (openAns_of hqa hv)) (openAns_of hqa hv) fuel r ha)]
      simp only [h1, Bool.and_self, Bool.or_true]
    · simp [ha]
  exact htd E

/-- `typed_lam_res` without congruence. -/
theorem runs_lam {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) (hN : O.NoOpaque P ∨ AdmitsTypedAt O P Ts U (.ClosureV ps b e))
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts) (hE2 : erase U = U)
    (hval : ∀ qa, O.ConsistentC qa → ∀ E vs, TCVL O P Ts vs → (∀ x ∈ vs, O.AdmitNeed P x) →
      openAns O (.have_types P (.Env [] E) vs Ts) = true →
      ∃ (n : Int) (r : Value), apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r ∧ TypedV O P U r) :
    FnRuns O P Ts U (.ClosureV ps b e) := by
  have hV : ∀ E vs, openAns O (.have_types P (.Env [] E) vs Ts) = true → TCVL O P Ts vs :=
    fun _ _ hv => hE1 ▸ tcvl_of_open hO hTW (hE1.symm ▸ hTs) hv
  have hV' : ∀ E vs, openAns O (.have_types P (.Env [] E) vs Ts) = true → ∀ x ∈ vs, O.AdmitNeed P x :=
    fun _ _ hv => admitNeed_of_types hO hTW (fun T hT => by
      rw [erased_mem hE1 hT]; exact tcvTys_all.mp hTs T hT) hv
  have hres : ∀ qa, O.ConsistentC qa → ∀ E vs, TCVL O P Ts vs → (∀ x ∈ vs, O.AdmitNeed P x) →
      openAns O (.have_types P (.Env [] E) vs Ts) = true → ∀ fuel r,
      apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r →
        O.DetC QEquiv.SQ (.has_type P (.Env [] E) r U) true := fun qa hqa E vs hvs hvN ho n r hr => by
    obtain ⟨m, r', hr', ht⟩ := hval qa hqa E vs hvs hvN ho
    have h1 := (Inox.BridgeWith.apply_mono_all hO (le_max_left n m) _ _).ok hr
    have h2 := (Inox.BridgeWith.apply_mono_all hO (le_max_right n m) _ _).ok hr'
    rw [h1] at h2
    cases h2
    exact ht E
  have hterm : ∀ E, O.DetC QEquiv.SQ (.function_terminates P (.Env [] E) (.ClosureV ps b e) Ts) true := fun E => by
    refine hTW.step fun qa hqa => ?_
    have key : ∀ vs, qa (.have_types P (.Env [] E) vs Ts) = false ∨
        ∃ (fuel : Int) (r : Value), apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r := fun vs => by
      cases hv : qa (.have_types P (.Env [] E) vs Ts)
      · exact .inl rfl
      · obtain ⟨m, r, hr, -⟩ := hval qa hqa E vs (hV E vs (openAns_of hqa hv))
          (hV' E vs (openAns_of hqa hv)) (openAns_of hqa hv)
        exact .inr ⟨m, r, hr⟩
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    cases ft with
    | PartialFunctions => simp only [Oracle.rhsWith]
    | TotalFunctions =>
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      exact key
  exact ⟨fun vs hv => hV [] vs (openAns_of hTW.consistentC hv), hTW.detC _ _ (fht_of_tcv hO hTW hTs hE1 hE2 hres []), hTW.detC _ _ (hterm []),
    fun hcg E => typed_of_tcv_res hO hTW hTs hE1 hE2 E h hN hres hterm hcg,
    fun hU vs ws hv hw hm => same_results_congTy hO hTW h hTs hE1 hU hv hw hm⟩

/-- `typedAs` of the closure of a lambda, whatever the types of its parameters and of its results are. -/
def typedClo (W : List (Callee × List Ty × List Ty)) (V : List (Callee × List Ty × List Ty × Ty))
    (TF : Ty → Option (List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (A : RichOn) (AL : Option (List (List Param × Expr × List Param)))
    (n : Nat) (q : Bool) (σ : List (Id × Ty)) (F : Known) (Γ D : List (Id × Ty)) (ps : List Param) (b : Expr)
    (Ts : List Ty) (U : Ty) : Bool :=
  (tcvTys ss (tcvSorts cs ss) Ts && (param_ids ps).length == Ts.length &&
    lamsPure cs ss GT σ ((param_ids ps).zip Ts ++ Γ) b) &&
  (valuedIn W fs cs ss GT A 200 (q && Ts.all (foArg cs ss)) σ
    ((F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)).pars TF (param_ids ps) Ts)
    ((param_ids ps).zip Ts ++ Γ) b ||
  !F.calls.isEmpty && valuedS fs cs ss GT 1000 σ (semVars ((param_ids ps).zip Ts ++ Γ)
    (parTyped fs cs ss (param_ids ps) Ts ++ D.filter fun p => !mem_id p.1 (param_ids ps)) b)
    ((F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)).pars TF (param_ids ps) Ts)
    ((param_ids ps).zip Ts ++ Γ) b) &&
  typedAs W V TF fs cs ss GT A AL n (q && Ts.all (foArg cs ss)) σ
    ((F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)).pars TF (param_ids ps) Ts)
    ((param_ids ps).zip Ts ++ Γ) (parTyped fs cs ss (param_ids ps) Ts ++ D.filter fun p => !mem_id p.1 (param_ids ps)) b U &&
  lamAdm AL cs ss GT σ Γ (boundTysOf Γ D) ps b U

/-- **The closure of a lambda that `typedClo` accepts has values of its type**, and is of it where it is congruent. -/
theorem typedClo_runs {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    {W : List (Callee × List Ty × List Ty)} {R : Ty → Value → Prop} (hW : CallsV O P R W)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {A : RichOn}
    {E : List (Id × Ty) → List Binding → Prop} {N : Prop} (hA : Rich O P GT A R E N)
    (hR : ∀ Ts U v, R (.FunctionType Ts U) v → TypedV O P (.FunctionType Ts U) v)
    {AL : Option (List (List Param × Expr × List Param))} (hAL : AdmLamsOk O P AL)
    {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O P V)
    {TF : Ty → Option (List Ty)} (hTF : ParsOk O P TF) (n : Nat) {q : Bool}
    {σ : List (Id × Ty)} (hag : TyAgree σ []) {F : Known}
    {Γ D : List (Id × Ty)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding}
    (h : typedClo W V TF (pFs P) (pCs P) (pSs P) GT A AL n q σ F Γ D ps b Ts U = true)
    (hU : erase (.FunctionType Ts U) = .FunctionType Ts U) (hΓ : CtxV O P Γ vs)
    (hB : CtxBound Γ vs (.Lambda ps b)) (hF : KnownV (.admitted O P) O P [] F vs) (hE : q = true → E Γ vs) (hD : VarsT O P D vs)
    (hC : F.calls ≠ [] → TotalFns P) (ht : TCV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)))
    (hN : O.AdmitNeed P (.ClosureV ps b (.Env [] vs))) :
    FnRuns O P Ts U (.ClosureV ps b (.Env [] vs)) := by
  simp only [typedClo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h4⟩, hL⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [erase, Ty.FunctionType.injEq] at hU
  refine runs_lam hO hTW ht (lamAdm_env hO hTW hAL hGT hΓ hB hD h7 hU.1 hU.2 ht) h1 hU.1 hU.2
    (fun qa hqa E vs' hvs hvN ho => ?_)
  obtain ⟨bs, m, r, hbs, g1, g2, g3, g4, hm⟩ :=
    lam_body_valueS hO hTW hW hGT hA hU.1 hag hΓ hB (fun vs' bs hpv hbs => knownV_pars hpv hbs <| knownV_keep hF fun x hx => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        exact Inox.Bridge.lookup_bind_not _ hbs fun hm => by simp [Inox.Canon.mem_id_iff.mpr hm] at hx)
      hE h4 (fun _ bs hbs => varsT_bind hD hbs (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
        simp [Inox.Canon.mem_id_iff.mpr hm] at hf))
      (h5.imp_right fun h => by
        rw [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
        exact ⟨hC h.1, h.2⟩) hL hvs (parsV_of_open hTW hTF hvs ho) ho
  have hr := Inox.Truth.feval_sound_guarded_with hO hTW hqa
    (Inox.Complete.feval_of_eval hO hRsp hTW
      (eval_up (evalOk_of_sound hO) (le_max_left m 0) hm))
  have ha : apply_with O qa P true (max m 0 + 1) (.ClosureV ps b (.Env [] vs)) vs' = .Ok r := by
    have h1 : ¬ max m 0 + 1 ≤ 0 := by omega
    rw [apply_with]
    simp only [h1, dite_false, hbs, Int.add_sub_cancel]
    simpa using hr
  exact ⟨_, r, ha, typedAs_sound hO hRsp hTW hW hGT hA hR hAL hV hTF n _ hag _ _ _ b U _ h6 hU.2
    g1 g2 g3 g4 (varsT_append (parTyped_ok hO hTW.toAnswered ho hbs) <| varsT_bind hD hbs (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
      simp [Inox.Canon.mem_id_iff.mpr hm] at hf)) hC m r hm (resAll_tcv hO ht hvs qa hqa _ r ha)
    (admitNeed_apply hO.toSoundRest hN hvN ha)⟩

end Inox.Joined
