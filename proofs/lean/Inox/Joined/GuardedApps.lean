/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.Joined.ClosureSwap
public import Inox.Joined.GuardedResults
public import Inox.Joined.GuardedChecks
public import Inox.Joined.AdmissibleIff
public import Inox.Joined.TypedOfTy
public import Inox.BagInput.ClosedChecks
public import Inox.MonoWith
public import Inox.Equivalent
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
# The applications of closures that check the refinements of their results

The closure of `guardWrap qs qs' xs y y0 c p`, of the parameters `qs'`, has a result at some
arguments exactly where the closure of `c`, of the parameters `qs`, has one of which the guard `p`
evaluates to `true` (`apply_guardWrap_iff`), when the free variables of `c` are among `qs` and
those of `p` among `y` and `xs`. Where the results of the closure of `c` are refined
(`ResultsRefined`), the guard passes, so both closures have the same results, with any answers and
in two programs where the closure of `c` and that of the guard `p` have the same results
(`appAgree_guardWrap`, `appAgree_guardWrap_interp`).

The closure of the guarded body is admitted where the closure of `c` is admissible and the guard
is a pure predicate that type checks with instances of the program (`admitted_guardWrap`,
`admitted_guardWrap_interp`).
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## The applications of closures without an environment -/

theorem bind_all_eq_bindsOf : ∀ {xs : List Id} {vs : List Value}, xs.length = vs.length →
    bind_all xs vs = .Ok (bindsOf xs vs)
  | [], [], _ => by simp [bind_all, bindsOf]
  | x :: xs, v :: vs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [bind_all, bind_all_eq_bindsOf h, bindsOf]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- The application of a closure without an environment evaluates its body where its parameters are
the arguments. -/
theorem apply_with_closed_iff {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}
    {cps : List Param} {b : Expr} {vs : List Value} {r : Value} :
    apply_with O qa P true n (.ClosureV cps b (.Env [] [])) vs = .Ok r ↔
      0 < n ∧ (param_ids cps).length = vs.length ∧
        eval_with O qa P true (n - 1) (.Env [] (bindsOf (param_ids cps) vs)) b = .Ok r := by
  rw [apply_with]
  split
  · constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; omega
  · next hn =>
    constructor
    · intro h
      split at h
      · next bs hbs =>
        obtain ⟨rfl, hl⟩ := bind_all_bindsOf hbs
        rw [append_env_eq', List.append_nil] at h
        exact ⟨by omega, hl, h⟩
      · cases h
      · cases h
    · rintro ⟨-, hl, h⟩
      rw [bind_all_eq_bindsOf hl]
      simp only
      rw [append_env_eq', List.append_nil]
      exact h

theorem agree_bindsOf_append {e : Expr} {qs qs' : List Id} {vs ws : List Value}
    (hfv : ∀ x ∈ qs', occurs_free x e = false) (hl : qs.length = vs.length) :
    Inox.Local.Agree e (bindsOf qs vs ++ bindsOf qs' ws) (bindsOf qs vs) := by
  intro z hz
  by_cases hq : z ∈ qs
  · have := lookup_bindsOf_mem (z := z) (bindsOf qs' ws) [] hl hq
    rwa [List.append_nil] at this
  · have hz' : z ∉ qs' := fun h => by rw [hfv z h] at hz; cases hz
    have h1 := lookup_bindsOf_not (vs := vs) (vars := bindsOf qs' ws) hq
    have h2 := lookup_bindsOf_not (vs := vs) (vars := []) hq
    have h3 := lookup_bindsOf_not (vs := ws) (vars := []) hz'
    rw [List.append_nil] at h2 h3
    rw [h1, h2, h3]

/-- **The application of the closure of a guarded body** has a result exactly where the body that it
guards has one, with the parameters `ps` bound to the arguments, of which the guard evaluates to
`true`, with the parameters `xs` bound to the arguments. Where no name of `qs` is free in the body and the free variables of the guard among `y` and `xs`, the other bindings don't count. -/
theorem apply_with_guardWrap_iff {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}
    {cps' : List Param} {ps qs xs : List Id} {y y0 : Id} {c p : Expr} {vs : List Value} {r : Value}
    (hcq : param_ids cps' = qs) (hq : qs.Nodup) (hps : ps.length = qs.length)
    (hxs : xs.length = qs.length) (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs)
    (hy0x : y0 ∉ xs) (hfc : ∀ x ∈ qs, occurs_free x c = false)
    (hfp : ∀ z, occurs_free z p = true → z = y ∨ z ∈ xs) :
    apply_with O qa P true n (.ClosureV cps' (guardWrap ps qs xs y y0 c p) (.Env [] [])) vs = .Ok r ↔
      0 < n ∧ qs.length = vs.length ∧
        eval_with O qa P true (n - 1) (.Env [] (bindsOf ps vs)) c = .Ok r ∧
        eval_with O qa P true (n - 1) (.Env [] (.Binding y r :: bindsOf xs vs)) p = .Ok (.BoolV true) := by
  rw [apply_with_closed_iff, hcq]
  constructor
  · rintro ⟨hn, hl, h⟩
    have h' : eval (O.withAnswers qa) P true (n - 1) (.Env [] (bindsOf qs vs ++ []))
        (guardWrap ps qs xs y y0 c p) = .Ok r := by
      rw [List.append_nil, ← Inox.QEquiv.eval_with_eq]; exact h
    obtain ⟨h1, h2⟩ := (eval_guardWrap hq hl hps hxs hpq hxq hy0 hy0x).1 h'
    rw [← Inox.QEquiv.eval_with_eq, List.append_assoc, List.append_nil] at h1
    rw [← Inox.QEquiv.eval_with_eq, List.append_nil] at h2
    refine ⟨hn, hl, ?_, ?_⟩
    · rw [← Inox.Local.eval_with_local (agree_bindsOf_append hfc (hps.trans hl))]; exact h1
    · have hag := agree_bindsOf (p := p) (y := y) (r := r) (.Binding y0 r :: bindsOf qs vs) [] hfp (hxs.trans hl)
      rw [List.append_nil] at hag
      rw [← Inox.Local.eval_with_local hag]; exact h2
  · rintro ⟨hn, hl, h1, h2⟩
    refine ⟨hn, hl, ?_⟩
    have h' := (eval_guardWrap (O := O.withAnswers qa) (P := P) (g := true) (n := n - 1) (tys := [])
      (y := y) (b := c) (p := p) (r := r) (vars := []) hq hl hps hxs hpq hxq hy0 hy0x).2 ⟨?_, ?_⟩
    · rw [List.append_nil, ← Inox.QEquiv.eval_with_eq] at h'; exact h'
    · rw [← Inox.QEquiv.eval_with_eq, List.append_assoc, List.append_nil,
        Inox.Local.eval_with_local (agree_bindsOf_append hfc (hps.trans hl))]
      exact h1
    · rw [← Inox.QEquiv.eval_with_eq, List.append_nil]
      have := Inox.Local.eval_with_local (O := O) (qa := qa) (P := P)
        (agree_bindsOf (p := p) (y := y) (r := r) (l1 := .Binding y0 r :: bindsOf qs vs) (l2 := []) hfp
          (hxs.trans hl)) (tys := []) (n - 1)
      rw [List.append_nil] at this
      simpa only [List.cons_append] using this.trans h2

/-! ## The guarded closure agrees with the closure that it guards -/

section
variable {O : Oracle} {A : Ask} {P P' : Program} {R : InputRead} {T B U : Ty}
  {cps cps' gps : List Param} {qs qs' : List Id} {y y0 : Id} {c p : Expr}

/-- What the results of a closure at arguments of `TCVLA` at the erased types of the parameters of
its type are, where its results are refined: the guard on the result and the parameters `xs` of a
dependent type, in the environment that the refinement of the result reads. -/
theorem guard_of_resultsRefined (hO : O.Sound) (hTW : O.Answered) (hRP : R.program = P)
    (hT : isArrow T = true)
    (hA : ∀ {vs}, TCVLA A P (erase_all (paramTys T)) vs → TCVLA (.admitted O P) P (erase_all (paramTys T)) vs)
    (hres : fnResultTy T = .RefinementType y B p)
    {f : Value} (hRR : ResultsRefined O R T f) {vs : List Value} (hvs : TCVLA A P (erase_all (paramTys T)) vs)
    {n : Int} {r : Value} (hr : apply O P true n f vs = .Ok r) :
    ∃ fuel w, eval O P true fuel (.Env [] (.Binding y r :: bindsOf (refParams T) vs)) p = .Ok w ∧
      value_holds O P w = true := by
  subst hRP
  have hargs : List.Forall₂ (ArgOf O R) vs (paramTys T) := by
    have key : ∀ {Ts : List Ty} {vs : List Value}, TCVLA (.admitted O R.program) R.program (erase_all Ts) vs →
        List.Forall₂ (ArgOf O R) vs Ts := by
      intro Ts
      induction Ts with
      | nil => intro vs h; cases h; exact .nil
      | cons t Ts ih =>
        intro vs h
        cases h with
        | cons h1 h2 => exact .cons ⟨ofTy_of_tcv h1, h1⟩ (ih h2)
    exact key (hA hvs)
  have hRA := hRR vs hargs n r hr
  -- the refinement of the result, in the environment of the arguments
  have href : ∀ E, O.has_type R.program E r (.RefinementType y B p) = true →
      ∃ fuel w, eval O R.program true fuel (env_bind E y r) p = .Ok w ∧ value_holds O R.program w = true := by
    intro E ht
    have hwfT := hTW.wf (q := .has_type R.program E r (.RefinementType y B p)) ht
    rw [(hTW.so hO).has_type _ _ _ _ hwfT] at ht
    simp only [Bool.and_eq_true] at ht
    have hholds : O.holds R.program (env_bind E y r) p = true := ht.2
    have hwfH := hTW.wf (q := .holds R.program (env_bind E y r) p) hholds
    rw [(hTW.so hO).holds _ _ _ hwfH] at hholds
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hholds
    obtain ⟨fuel, w, hw, hvh⟩ := hholds
    exact ⟨fuel, w, hw, hvh⟩
  obtain ⟨Ts, U1, rfl⟩ | ⟨ps, U1, rfl⟩ : (∃ Ts U1, T = .FunctionType Ts U1) ∨ (∃ ps U1, T = .PiType ps U1) := by
    cases T <;> simp_all [isArrow]
  · simp only [fnResultTy] at hres
    subst hres
    obtain ⟨fuel, w, hw, hv⟩ := href _ hRA
    exact ⟨fuel, w, by simpa [env_bind, refParams, bindsOf] using hw, hv⟩
  · simp only [fnResultTy] at hres
    subst hres
    have hl : (param_ids ps).length = vs.length := by
      have := hargs.length_eq
      simp only [paramTys] at this
      rw [length_param_ids_types]; exact this.symm
    obtain ⟨fuel, w, hw, hv⟩ := href _ (hRA _ (bind_all_eq_bindsOf hl))
    exact ⟨fuel, w, by simpa [env_bind, refParams, append_env_eq'] using hw, hv⟩

theorem tcva_bool {A : Ask} {P : Program} {w : Value} (h : TCVA A P .BooleanType w) : ∃ b, w = .BoolV b := by
  cases h with
  | base h => cases w <;> simp [baseV] at h; exact ⟨_, rfl⟩

/-- **The guard passes at the results of the closure that it guards**, with any answers, in a program `P'` where the
closures of the body and of the guard have the results that they have in `P`: the results of the closure of the body
are refined (`ResultsRefined`) and of `TCVA` at `U`, and the guard gives `TCVA` Booleans. -/
theorem guard_passes (hO : O.Sound) (hTW : O.Answered) (hRP : R.program = P)
    (hT : isArrow T = true)
    (hA : ∀ {vs}, TCVLA A P (erase_all (paramTys T)) vs → TCVLA (.admitted O P) P (erase_all (paramTys T)) vs)
    (hres : fnResultTy T = .RefinementType y B p)
    (hRR : ResultsRefined O R T (.ClosureV cps c (.Env [] [])))
    (hself : AppAgree O A P P' (erase_all (paramTys T)) (.ClosureV cps c (.Env [] []))
      (.ClosureV cps c (.Env [] [])))
    (hft : AppTyped O A P (erase_all (paramTys T)) U (.ClosureV cps c (.Env [] [])))
    (hgself : AppAgree O A P P' (U :: erase_all (paramTys T)) (.ClosureV gps p (.Env [] []))
      (.ClosureV gps p (.Env [] [])))
    (hgt : AppTyped O A P (U :: erase_all (paramTys T)) .BooleanType (.ClosureV gps p (.Env [] [])))
    (hgq : param_ids gps = y :: refParams T) (hxs : (refParams T).length = (param_ids cps).length)
    (qa qa' : Question → Bool) {vs : List Value} {r : Value} (hvs : TCVLA A P (erase_all (paramTys T)) vs)
    (h : ∃ n, apply_with O qa P true n (.ClosureV cps c (.Env [] [])) vs = .Ok r) :
    ∃ m, eval_with O qa' P' true m (.Env [] (.Binding y r :: bindsOf (refParams T) vs)) p = .Ok (.BoolV true) := by
  -- with the answers of the oracle, in `P`
  obtain ⟨n0, h0⟩ := (hself O.answer qa vs r hvs).2 ((hself qa qa vs r hvs).1 h)
  have hl1 : (param_ids cps).length = vs.length := ((apply_with_closed_iff).1 h0).2.1
  rw [apply_with_answer'] at h0
  have hrU := hft O.answer vs n0 r hvs (by rw [apply_with_answer']; exact h0)
  obtain ⟨fuel, w, hw, hwv⟩ := guard_of_resultsRefined hO hTW hRP hT hA hres hRR hvs h0
  have hl : (param_ids gps).length = (r :: vs).length := by
    rw [hgq, List.length_cons, List.length_cons, hxs, hl1]
  have hw' : eval_with O O.answer P true (max fuel 0) (.Env [] (.Binding y r :: bindsOf (refParams T) vs)) p =
      .Ok w :=
    Inox.Bridge.Le.ok (Inox.BridgeWith.eval_mono_all hO (le_max_left _ _) _ _) (by rw [eval_with_answer]; exact hw)
  have hg0 : apply_with O O.answer P true (max fuel 0 + 1) (.ClosureV gps p (.Env [] [])) (r :: vs) = .Ok w := by
    rw [apply_with_closed_iff]
    refine ⟨by omega, hl, ?_⟩
    rw [hgq]
    simpa [bindsOf] using hw'
  have hgv : TCVLA A P (U :: erase_all (paramTys T)) (r :: vs) := .cons hrU hvs
  obtain ⟨b, rfl⟩ := tcva_bool (hgt O.answer (r :: vs) _ w hgv hg0)
  have hb : b = true := by simpa [value_holds] using hwv
  subst hb
  obtain ⟨n2, h2⟩ := (hgself O.answer qa' (r :: vs) _ hgv).1 ⟨_, hg0⟩
  rw [apply_with_closed_iff] at h2
  obtain ⟨-, -, h2⟩ := h2
  rw [hgq] at h2
  exact ⟨n2 - 1, by simpa [bindsOf] using h2⟩

/-- **The closure of a guarded body has the results of the closure that it guards**, with any
answers, in programs where the closure of the body (`cps`, `c`) and that of the guard (`gps`, `p`)
have the same results, the results of the closure of the body are refined (`ResultsRefined`) and
of `TCVA` at `U`, and the guard gives `TCVA` Booleans: where the closure of the body has a result,
the guard passes. -/
theorem appAgree_guardWrap (hO : O.Sound) (hTW : O.Answered) (hRP : R.program = P)
    (hT : isArrow T = true)
    (hA : ∀ {vs}, TCVLA A P (erase_all (paramTys T)) vs → TCVLA (.admitted O P) P (erase_all (paramTys T)) vs)
    (hres : fnResultTy T = .RefinementType y B p)
    (hRR : ResultsRefined O R T (.ClosureV cps c (.Env [] [])))
    (hself : AppAgree O A P P' (erase_all (paramTys T)) (.ClosureV cps c (.Env [] []))
      (.ClosureV cps c (.Env [] [])))
    (hft : AppTyped O A P (erase_all (paramTys T)) U (.ClosureV cps c (.Env [] [])))
    (hgself : AppAgree O A P P' (U :: erase_all (paramTys T)) (.ClosureV gps p (.Env [] []))
      (.ClosureV gps p (.Env [] [])))
    (hgt : AppTyped O A P (U :: erase_all (paramTys T)) .BooleanType (.ClosureV gps p (.Env [] [])))
    (hgq : param_ids gps = y :: refParams T)
    (hcq : param_ids cps = qs) (hcq' : param_ids cps' = qs') (hq : qs'.Nodup)
    (hps : qs.length = qs'.length) (hxs : (refParams T).length = qs'.length)
    (hpq : ∀ x ∈ qs, x ∉ qs') (hxq : ∀ x ∈ refParams T, x ∉ qs') (hy0 : y0 ∉ qs')
    (hy0x : y0 ∉ refParams T) (hfc : ∀ x ∈ qs', occurs_free x c = false)
    (hfp : ∀ z, occurs_free z p = true → z = y ∨ z ∈ refParams T) :
    AppAgree O A P P' (erase_all (paramTys T)) (.ClosureV cps c (.Env [] []))
      (.ClosureV cps' (guardWrap qs qs' (refParams T) y y0 c p) (.Env [] [])) := by
  intro qa qa' vs r hvs
  have hgw := fun {n : Int} => apply_with_guardWrap_iff (O := O) (qa := qa') (P := P') (n := n) (vs := vs)
    (r := r) hcq' hq hps hxs hpq hxq hy0 hy0x hfc hfp
  constructor
  · rintro ⟨n, hn⟩
    -- the closure of the body, in `P'`
    obtain ⟨n1, h1⟩ := (hself qa qa' vs r hvs).1 ⟨n, hn⟩
    -- with the answers of the oracle, in `P`
    obtain ⟨n0, h0⟩ := (hself O.answer qa' vs r hvs).2 ⟨n1, h1⟩
    rw [apply_with_answer'] at h0
    have hrU := hft O.answer vs n0 r hvs (by rw [apply_with_answer']; exact h0)
    obtain ⟨fuel, w, hw, hwv⟩ := guard_of_resultsRefined hO hTW hRP hT hA hres hRR hvs h0
    rw [apply_with_closed_iff] at h1
    obtain ⟨hn1, hl1, h1⟩ := h1
    have hl : (param_ids gps).length = (r :: vs).length := by
      rw [hgq, List.length_cons, List.length_cons, hxs, ← hps, ← hcq, hl1]
    -- the guard, as the application of its closure
    have hw' : eval_with O O.answer P true (max fuel 0) (.Env [] (.Binding y r :: bindsOf (refParams T) vs)) p =
        .Ok w :=
      Inox.Bridge.Le.ok (Inox.BridgeWith.eval_mono_all hO (le_max_left _ _) _ _) (by rw [eval_with_answer]; exact hw)
    have hg0 : apply_with O O.answer P true (max fuel 0 + 1) (.ClosureV gps p (.Env [] [])) (r :: vs) = .Ok w := by
      rw [apply_with_closed_iff]
      refine ⟨by omega, hl, ?_⟩
      rw [hgq]
      simpa [bindsOf] using hw'
    have hgv : TCVLA A P (U :: erase_all (paramTys T)) (r :: vs) := .cons hrU hvs
    obtain ⟨b, rfl⟩ := tcva_bool (hgt O.answer (r :: vs) _ w hgv hg0)
    have hb : b = true := by simpa [value_holds] using hwv
    subst hb
    obtain ⟨n2, h2⟩ := (hgself O.answer qa' (r :: vs) _ hgv).1 ⟨_, hg0⟩
    rw [apply_with_closed_iff] at h2
    obtain ⟨hn2, -, h2⟩ := h2
    rw [hgq] at h2
    -- both at the same fuel
    refine ⟨max n1 n2, (hgw).2 ⟨by have := le_max_left n1 n2; omega, by rw [← hps, ← hcq, hl1], ?_, ?_⟩⟩
    · rw [hcq] at h1
      exact Inox.Bridge.Le.ok (Inox.BridgeWith.eval_mono_all hO (by have := le_max_left n1 n2; omega) _ _) h1
    · exact Inox.Bridge.Le.ok (Inox.BridgeWith.eval_mono_all (n := n2 - 1) hO
        (by have := le_max_right n1 n2; omega) _ _) (by simpa [bindsOf] using h2)
  · rintro ⟨n, hn⟩
    obtain ⟨hn0, hl, h1, -⟩ := (hgw).1 hn
    refine (hself qa qa' vs r hvs).2 ⟨n, ?_⟩
    rw [apply_with_closed_iff, hcq]
    exact ⟨hn0, by rw [hps]; exact hl, h1⟩

end

/-! ## The guarded closure is admitted -/

section
variable {O : Oracle} {P : Program}

/-- The check of a closure without an environment, from the type of its body. -/
theorem value_checks_closed {g : List Inst} {L : List LambdaEntry} {ts : List Ty} {U : Ty}
    {cps : List Param} {b : Expr} (hts : erase_all (param_types cps) = ts)
    (hpb : pure_expr (program_sorts P) b = true)
    (hd : ∀ t ∈ param_types cps, declared_type (program_sorts P) t = true)
    (hty : type_of P g [] (zip_params (param_ids cps) ts) b = some (erase U)) :
    value_checks O P g L (.FunctionType ts U) (.ClosureV cps b (.Env [] [])) = true := by
  have hpts : erase_all (subst_types [] (param_types cps)) = ts := by
    rw [BagInput.subst_nils, erase_all_erase_all, hts]
  rw [value_checks]
  simp only [env_subst, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨tdec ?_, .inl ⟨⟨⟨hpb, reads_declared_of hd⟩, rfl⟩, tdec ⟨[], ?_⟩⟩⟩
  · rw [hpts, ← hts, erase_all_erase_all]
  · show (ctx_bound [] [] && ctx_covers [] [] _ && declared_params _ [] && captured_typed O P g L [] [] [] &&
      is_type (erase U) (type_of P g [] (append_params (zip_params (param_ids cps)
        (erase_all (subst_types [] (param_types cps)))) []) b)) = true
    rw [hpts, append_params_eq, List.append_nil, hty]
    simp [ctx_bound, ctx_covers, declared_params, captured_typed, is_type]

/-- **The closure of a guarded body is admitted** where the closure of the body is admissible, at a
type of functions, the guard is a pure predicate on the result and the parameters `xs` that type
checks with instances that the program accepts, and the oracle admits the closures of the program.
No name of `qs` is free in the body, and the free variables of the guard among `y` and
`xs`. -/
theorem admitted_guardWrap (hO : O.SoundRest) (hTW : AdmitsChecked O P)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → pure_expr (program_sorts P) b = true)
    {t : Ty} {ts : List Ty} {U : Ty} (ht : erase t = .FunctionType ts U)
    {cps0 cps : List Param} {ps qs xs : List Id} {y y0 : Id} {c p : Expr}
    (ha : admissible O P (O.lambdas P) t (.ClosureV cps0 c (.Env [] [])) = true)
    (hd : ∀ t ∈ param_types cps0, declared_type (program_sorts P) t = true)
    (hts : param_types cps = param_types cps0) {g0 : List Inst} (hg0 : instances_ok P g0 g0 = true)
    (hp : type_of P g0 [] (.Param y (erase U) :: zip_params xs ts) p = some .BooleanType)
    (hpp : pure_expr (program_sorts P) p = true)
    (hps : param_ids cps0 = ps) (hqs : param_ids cps = qs) (hq : qs.Nodup) (hpl : ps.length = qs.length)
    (hxl : xs.length = qs.length) (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs)
    (hy0x : y0 ∉ xs) (hfc : ∀ x ∈ qs, occurs_free x c = false)
    (hfv : ∀ z, occurs_free z p = true → z = y ∨ z ∈ xs) :
    admitted O P t (.ClosureV cps (guardWrap ps qs xs y y0 c p) (.Env [] [])) = true := by
  obtain ⟨g, hg, hts0, hpc, hty⟩ := Inox.QEquiv.closed_checks hO hL ht ha
  have hU : erase U = U := by
    have := erase_erase t
    rw [ht] at this
    simp only [erase, Ty.FunctionType.injEq] at this
    exact this.2
  have hc : value_checks O P g (O.lambdas P) (.FunctionType ts U) (.ClosureV cps0 c (.Env [] [])) = true :=
    value_checks_closed hts0 hpc hd (by rw [hU]; exact hty)
  have hf := funsOk_of_ok hg
  have hts' : erase_all (subst_types [] (param_types cps)) = ts := by
    rw [BagInput.subst_nils, erase_all_erase_all, hts, hts0]
  have hvc := value_checks_guardWrap hO hc hg hf hg0 hps hqs hts hq hpl hxl hpq hxq hy0 hy0x
    hfc
    (by rw [hts', hp]; simp [is_type]) hfv hpc hpp (by rw [hts]; exact hd)
  refine hTW _ _ _ _ ?_
  unfold admissible
  refine tdec ⟨.ClosureV cps (guardWrap ps qs xs y y0 c p) (.Env [] []), g ++ g0, ?_⟩
  rw [ht]
  simp only [Inox.Equivalent.eqv_refl, instances_ok_append hg hg0 hf, hvc, Bool.and_self]

end

theorem param_types_interpParams_eq : ∀ {qs qs' : List Id} (Ts : List Ty), qs.length = qs'.length →
    param_types (interpParams qs Ts) = param_types (interpParams qs' Ts)
  | [], [], _, _ => rfl
  | _ :: qs, _ :: qs', [], h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [interpParams, param_types, param_types_interpParams_eq [] h]
  | _ :: qs, _ :: qs', _ :: Ts, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [interpParams, param_types, param_types_interpParams_eq Ts h]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-! ## The guarded interpretations -/

theorem interpClosure_eq (T : Ty) (qs : List Id) (b : Expr) :
    interpClosure T qs b = .ClosureV (interpParams qs (erase_all (paramTys T))) b (.Env [] []) := by
  cases T <;> rfl

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {A : Ask}

/-- The closure of a guard that type checks is admitted, where the oracle admits the closures of the
program. -/
theorem admitted_guard {P : Program} (hTW : AdmitsChecked O P) {t : Ty} {ts : List Ty} {U : Ty}
    (ht : erase t = .FunctionType ts U) {gps : List Param} {p : Expr}
    (hts : erase_all (param_types gps) = ts) (hpp : pure_expr (program_sorts P) p = true)
    (hd : ∀ t ∈ param_types gps, declared_type (program_sorts P) t = true) {g0 : List Inst}
    (hg0 : instances_ok P g0 g0 = true)
    (hp : type_of P g0 [] (zip_params (param_ids gps) ts) p = some (erase U)) :
    admitted O P t (.ClosureV gps p (.Env [] [])) = true := by
  refine hTW _ _ _ _ ?_
  unfold admissible
  refine tdec ⟨.ClosureV gps p (.Env [] []), g0, ?_⟩
  rw [ht]
  simp only [Inox.Equivalent.eqv_refl, hg0, value_checks_closed (O := O) (L := O.lambdas P) hts hpp hd hp,
    Bool.and_self]

variable (hH : InterpsHyps O fs cs ss is is' eq ft A) [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
include hH

/-- What the agreement across interpretations gives of an admitted closure. -/
theorem appAgree_of_admitted {t : Ty} {Ts : List Ty} {U : Ty} (ht : erase t = .FunctionType Ts U)
    {f : Value} (h : admitted O (.Program fs cs ss is eq ft) t f = true) :
    AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) Ts f f ∧
      AppTyped O A (.Program fs cs ss is eq ft) Ts U f := by
  have htc := AdmitsCaptured.tcv (A := A) hH.sound.toSoundRest h
  rw [ht] at htc
  exact ⟨fun qa qa' xs r hxs => hH.apply qa qa' _ _ _ xs r htc hxs,
    fun qa xs n r hxs hr => hH.apply_typed qa _ _ _ xs n r htc hxs hr⟩

/-- **The guarded interpretation has the results of the interpretation that it guards**, across
interpretations and with any answers: where the interpretation, of the type `T` whose result is
refined by `p`, has the same results in `P` and `P'` and of type `U` (`appAgree_of_has_type_fn`,
`appAgree_of_has_type_pi`), its results are refined in `P` (`ResultsRefined`), and the closure of the
guard on the result and the parameters `refParams T` of a dependent type is admitted in `P`
(`admitted_guard`). -/
theorem appAgree_guardWrap_interp (hTW : O.Answered) {R : InputRead}
    (hRP : R.program = .Program fs cs ss is eq ft)
    {T B U : Ty} {y y0 : Id} {qs qs' : List Id} {c p : Expr} (hT : isArrow T = true)
    (hA : ∀ {vs}, TCVLA A (.Program fs cs ss is eq ft) (erase_all (paramTys T)) vs →
      TCVLA (.admitted O (.Program fs cs ss is eq ft)) (.Program fs cs ss is eq ft) (erase_all (paramTys T)) vs)
    (hres : fnResultTy T = .RefinementType y B p) (hRR : ResultsRefined O R T (interpClosure T qs c))
    (hself : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) (erase_all (paramTys T))
      (interpClosure T qs c) (interpClosure T qs c))
    (hft : AppTyped O A (.Program fs cs ss is eq ft) (erase_all (paramTys T)) U (interpClosure T qs c))
    {tg : Ty} (htg : erase tg = .FunctionType (U :: erase_all (paramTys T)) .BooleanType) {gps : List Param}
    (hg : admitted O (.Program fs cs ss is eq ft) tg (.ClosureV gps p (.Env [] [])) = true)
    (hgq : param_ids gps = y :: refParams T) (hq : qs'.Nodup)
    (hps : qs.length = qs'.length) (hxs : (refParams T).length = qs'.length)
    (hpq : ∀ x ∈ qs, x ∉ qs') (hxq : ∀ x ∈ refParams T, x ∉ qs') (hy0 : y0 ∉ qs')
    (hy0x : y0 ∉ refParams T) (hfc : ∀ x ∈ qs', occurs_free x c = false)
    (hfp : ∀ z, occurs_free z p = true → z = y ∨ z ∈ refParams T) :
    AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) (erase_all (paramTys T))
      (interpClosure T qs c) (interpClosure T qs' (guardWrap qs qs' (refParams T) y y0 c p)) := by
  obtain ⟨hgself, hgt⟩ := appAgree_of_admitted hH htg hg
  rw [interpClosure_eq] at hRR hself hft ⊢
  rw [interpClosure_eq]
  exact appAgree_guardWrap hH.sound hTW hRP hT hA hres hRR hself hft hgself hgt hgq
    (param_ids_interpParams _ _) (param_ids_interpParams _ _) hq hps hxs hpq hxq hy0 hy0x hfc hfp

omit [AdmitsCaptured A O (.Program fs cs ss is eq ft)] in
/-- **The guarded interpretation is admitted in the program of the guarded interpretations**, where
the interpretation that it guards is admissible in `P` at a type of functions, the guard is a pure
predicate on the result and the parameters `xs` that type checks with instances that `P` accepts,
and the oracle admits the closures of `P`, whose lambdas are pure. -/
theorem admitted_guardWrap_interp (hTW : AdmitsChecked O (.Program fs cs ss is eq ft))
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas (.Program fs cs ss is eq ft)) = true →
      pure_expr ss b = true)
    {T t : Ty} {ts : List Ty} {U : Ty} (ht : erase t = .FunctionType ts U) {qs qs' xs : List Id}
    {y y0 : Id} {c p : Expr}
    (ha : admissible O (.Program fs cs ss is eq ft) (O.lambdas (.Program fs cs ss is eq ft)) t
      (interpClosure T qs c) = true)
    (hd : ∀ t ∈ param_types (interpParams qs (erase_all (paramTys T))), declared_type ss t = true)
    {g0 : List Inst} (hg0 : instances_ok (.Program fs cs ss is eq ft) g0 g0 = true)
    (hp : type_of (.Program fs cs ss is eq ft) g0 [] (.Param y (erase U) :: zip_params xs ts) p = some .BooleanType)
    (hpp : pure_expr ss p = true) (hq : qs'.Nodup) (hpl : qs.length = qs'.length)
    (hxl : xs.length = qs'.length) (hpq : ∀ x ∈ qs, x ∉ qs') (hxq : ∀ x ∈ xs, x ∉ qs') (hy0 : y0 ∉ qs')
    (hy0x : y0 ∉ xs) (hfc : ∀ x ∈ qs', occurs_free x c = false)
    (hfv : ∀ z, occurs_free z p = true → z = y ∨ z ∈ xs) :
    admitted O (.Program fs cs ss is' eq ft) t (interpClosure T qs' (guardWrap qs qs' xs y y0 c p)) = true := by
  rw [← hH.admitted, interpClosure_eq]
  rw [interpClosure_eq] at ha
  exact admitted_guardWrap hH.sound.toSoundRest hTW hL ht ha hd (param_types_interpParams_eq _ hpl.symm) hg0 hp
    hpp (param_ids_interpParams _ _) (param_ids_interpParams _ _) hq hpl hxl hpq hxq hy0 hy0x hfc hfv

end

end Inox.Joined
