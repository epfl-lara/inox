/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Quantifiers of the input whose instances never get stuck

The quantifiers of `nsQ` have no instance that gets stuck, at values that Inox gives the types of
their parameters, wherever the variables of the input have the values of a solution (`nsQ_ok`):
the instances are evaluated as the semantics does (`feval_eq_asmC`), with some answers of the
oracle, and their bodies are of `noStuck` (`noStuck_sound`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle}

/-- A value whose typing isn't determined to be false is of type-checked closures (as
`NestedGuards.tcv_of_open`, which this file doesn't import for its names). -/
private theorem tcv_of_open' (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {T : Ty}
    {E : List Binding} {v : Value}
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : openAns O (.has_type P (.Env [] E) v T) = true) : TCW O P (erase T) v := by
  have h := open_type hTW h
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_typed (A := .none O) (fs := fs) (is := is) (eqs := eqs) (ft := ft) hO hTW.toAnswered v [] T E (by rw [QEquiv.resolveT_nil]; exact hT) h
  rwa [QEquiv.resolveT_nil] at this

private theorem tcvl_of_openP' (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {ps : List Param} {E : List Binding} {vs : List Value},
    tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_params ps) = true →
      openAns O (.params_have_types P (.Env [] E) vs ps) = true → TCWL O P (erase_params ps) vs
  | [], E, vs, _, h => by
    have h := open_params hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [erase_params]; exact .nil
  | .Param x T :: ps, E, vs, hT, h => by
    simp only [erase_params, tcvTys, tcvTysC, Bool.and_eq_true] at hT
    have h := open_params hTW h
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h
      simp only [erase_params]
      exact .cons (tcv_of_open' hO hTW hT.1 h.1) (tcvl_of_openP' hO hTW hT.2 h.2)

theorem param_ids_length_erase : ∀ ps : List Param, (param_ids ps).length = (erase_params ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, erase_params, param_ids_length_erase ps]

/-- The values that the oracle gives the types of parameters are of type-checked closures, at
types whose values Inox types so. -/
theorem tcvl_of_params_true (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {ps : List Param}
    {E : List Binding} {vs : List Value}
    (hT : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_params ps) = true)
    (h : O.params_have_types P (.Env [] E) vs ps = true) : TCWL O P (erase_params ps) vs := by
  have hd := hTW.true_detC (.params_have_types P (.Env [] E) vs ps) (by simp [Question.IsExt]) h
  have ho : openAns O (.params_have_types P (.Env [] E) vs ps) = true := by
    simp only [openAns, decide_eq_true_eq]
    intro hf
    cases hTW.detC_functional hd hf
  exact tcvl_of_openP' hO hTW hT ho

/-- The instances of a quantifier of `nsQ` never get stuck, wherever the variables of the input
have the values of a solution. -/
theorem nsQ_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hNF : R.exact = false → O.NoOpaque R.program)
    (hSE : selfEqOk R = true → SelfEqs O R.program) {vs : List Value}
    (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    NoStuckAt (nsQ R) noGraph O R.program (.Env [] bs) := by
  refine ⟨?_, fun h => hNF (by simpa [nsQ] using h), fun h => hSE (by simpa [nsQ] using h)⟩
  rintro ps b ws hq hp ⟨m, hm⟩
  simp only [nsQ, Bool.or_eq_true] at hq
  rcases hq with hq | hq
  swap
  · exact decided_inst hO hRsp hTW h hbs hq hp m hm
  simp only [nsOk, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨hsv, htc⟩, hns⟩, hbod⟩ := hq
  obtain ⟨hCV, hCB⟩ := sideCtx_ok hO hTW h hbs hsv
  have hx : TCWL O R.program (erase_params ps) ws := by
    simp only [capture] at hp
    exact tcvl_of_params_true hO hTW htc hp
  have hlen : (param_ids ps).length = ws.length := by
    rw [← tcvl_length hx]; exact param_ids_length_erase ps
  obtain ⟨bs', hbs'⟩ := Inox.Lowered.bind_all_ok' hlen
  simp only [finstanceA, hbs'] at hm
  rw [Inox.FMono.feval_eq_asmC, Inox.QEquiv.eval_with_eq] at hm
  let qa := Inox.FMono.qaOf (asmC noGraph O R.program)
  have hV : CtxW (O.withAnswers qa) R.program (nsCtx R ps b) (append_env bs' bs) := by
    have hCV' : CtxW (O.withAnswers qa) R.program (sideCtx R (.Forall ps b)) bs :=
      fun x T a hx ha => (hCV x T a hx ha).weak
    have := ctxV_bind hCV' (ids := param_ids ps) (Ts := erase_params ps)
      (by rw [erase_params_types, erase_all_erase_all, ← erase_params_types]; exact tcvl_oracle hx)
      hbs'
    exact this
  have hB : CtxBound (nsCtx R ps b) (append_env bs' bs) b := by
    refine CtxBound.bind (param_ids_length_erase ps) hbs' ?_
    intro x hmem hx
    exact hCB x (by simp [occurs_free, hmem, hx])
  exact noStuck_sound (Oracle.soundRest_withAnswers hO.toSoundRest qa) (callMono_withAnswers hO qa)
    (gtOk_of_instances_ok (lamGt_ok R b)) nsLeafOk_false (okBodies_of hbod) hns hV hB kOk_nil m hm

/-! ## Equalities of variables with themselves -/

/-- A typed value is of type-checked closures, at a type whose values Inox types so. -/
theorem tcv_of_typedP (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {T : Ty}
    {E : List Binding} {v : Value}
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : O.has_type P (.Env [] E) v T = true) : TCW O P (erase T) v := by
  have hd := hTW.true_detC (.has_type P (.Env [] E) v T) (by simp [Question.IsExt]) h
  have ho : openAns O (.has_type P (.Env [] E) v T) = true := by
    simp only [openAns, decide_eq_true_eq]
    intro hf
    cases hTW.detC_functional hd hf
  exact tcv_of_open' hO hTW hT ho

/-- What a relation says, position by position, of the values `g y` of the variables of `Γs`
and their types, it says of a variable and its type. -/
theorem forall2_lookup {Q : Value → Ty → Prop} {g : Id → Value} :
    ∀ {Γs : List (Id × Ty)}, List.Forall₂ Q ((Γs.map Prod.fst).map g) (Γs.map Prod.snd) →
      ∀ {x : Id} {T : Ty}, Γs.lookup x = some T → Q (g x) T
  | [], _, _, _, h => by simp at h
  | (y, U) :: Γs, .cons h1 h2, x, T, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact h1
    · have hne : (x == y) = false := by simpa using hxy
      simp only [List.lookup, hne] at h
      exact forall2_lookup h2 h

/-- **The equalities of `reflGuard` hold**: where the variables of `Γs` have values of their types in
`P`, the equality of one with itself is true, at any fuel. -/
theorem reflGuard_true (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {G : Graph}
    {Γs : List (Id × Ty)} {bs : List Binding} {g : Id → Value} {C : Prop}
    (hl : ∀ y ∈ Γs.map Prod.fst, lookup_var bs y = .Ok (g y))
    (hT : List.Forall₂ (fun v T => (C ∨ ∀ As B, T ≠ .FunctionType As B) →
      O.has_type P (.Env [] []) v T = true) ((Γs.map Prod.fst).map g) (Γs.map Prod.snd))
    {e : Expr} (h : reflGuard P Γs e = true) (m : Int) :
    feval G O P m (.Env [] bs) e = .Ok (.BoolV true) := by
  unfold reflGuard at h
  split at h
  · next x y =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next T hx =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hfo, hfk⟩, htc⟩ := h
      have hfn : ∀ As B, T ≠ .FunctionType As B := by
        rintro As B rfl; simp [erase, foTy] at hfo
      have hty := forall2_lookup hT hx (.inr hfn)
      have hv := tr_valTy (tcv_tr (Ws := (· = O)) (l := none) (tcv_of_typedP hO hTW htc hty))
      have hmem : x ∈ Γs.map Prod.fst :=
        List.mem_map_of_mem (f := Prod.fst) (Inox.Input.mem_of_lookup hx)
      rw [fevalA, fevalA]
      simp only [env_vars, hl x hmem]
      rw [value_eq_canonD (n := m) hO.toSoundRest hfo (FoKeys.of_foKeys hfk) hv hv]
      simp
    · cases h
  · cases h

end Inox.Joined
