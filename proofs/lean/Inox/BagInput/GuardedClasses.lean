/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardQuery
public import Inox.BagInput.UnintTypes
import all Inox.Semantics

@[expose] public section

/-!
# The classes of the types of the guarded functions and of the variables

`guardTransfer_parts` asks that the types of the uninterpreted functions and of their results be of the class of
`TyC` (`hcl`), and those of the variables too, at the bindings of the solutions (`hty`). Both follow from
`tyClassCheck` (`tyC_of_check`), where evaluation agrees across the interpretations (`InterpHyps`): the types of
the uninterpreted functions are closed, as they have no type parameters (`unintDeclCheck`), and the results of a
dependent one are read in the bindings of its parameters at arguments of their types (`ResVars`), and the
bindings of a solution are of the types of the variables (`ctxVA_input`). `unintClassOk` and `varsClassOk` are
these checks.

It also asks that the contracts hold with the guarded interpretations (`hC'`), which follows from those with the
interpretations where the contracts have no type parameters and their bodies, of no lambdas or assumptions, evaluate
alike (`body_agree`), the types of their results are of the class (`contractsHold_guard_of_check`), and the values
of the types of their parameters in the guarded program are of them in the program of the interpretations
(`hpt_of_back`). `contractsClassOk` is the check.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined
open Inox.Lowered (ParamsTyped)

/-! ### The checks -/

/-- The types of the uninterpreted functions of `R` are of the class of `TyC` (`tyClassCheck`), and the erasures of
the types of their results of `tcvTy`. -/
def unintClassOk (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) : Bool :=
  R.unintTys.all fun (_, _, T) => tyClassCheck R.ctors R.sorts GT [] T &&
    tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] (fnResultTy T)))

/-- The types of the variables of `R` are of the class of `TyC` in the context of the variables (`tyClassCheck`),
and their erasures of `tcvTy`. -/
def varsClassOk (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) : Bool :=
  (queryCtx R).all fun p => tyClassCheck R.ctors R.sorts GT (queryCtx R) p.2 &&
    tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] p.2))

/-! ### The types of the uninterpreted functions -/

section
variable {A : Ask} {O : Oracle} {P0 Pu : Program} {GT : List (Callee × List Ty × List Ty × Ty)}

theorem ibVarTy_nil_bound (x : Id) :
    (ibVarTy [] x).isSome = true ↔ ∃ a, lookup_var ([] : List Binding) x = .Ok a := by
  simp [ibVarTy, lookup_var]

/-- **`guardTransfer_parts`'s `hcl` from the checks**: the types of the uninterpreted functions are of the class, and
those of their results at the bindings of the parameters at the arguments of their types, where evaluation agrees
from the interpretations to the guarded ones (`InterpHyps`), what the oracle admits in the program of the
interpretations is of `A`, and the uninterpreted functions have no type parameters (`unintDeclCheck`). -/
theorem hcl_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] {C : Coverage} {R0 Re : InputRead}
    {is : List Interpretation}
    (H : InterpHyps A O P0 Pu ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT)
    (hmono : ∀ T v, Ask.admitted O ({ R0 with interps := is } : InputRead).program T v → A T v)
    (hD : unintDeclCheck C R0 = true) (hck : unintClassOk R0 GT = true) :
    ∀ f tparams T tps qs pts r c, (f, tparams, T) ∈ R0.unintTys →
      Interpretation.Interpretation f tps qs pts r c ∈ is → tparams.length = tps.length →
        TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] []) (tyAt (tparams.zip tps) T) ∧
        ∀ xs, List.Forall₂ (ArgOf O { R0 with interps := is }) xs (paramTys (tyAt (tparams.zip tps) T)) →
          ∀ vars, ResVars (tyAt (tparams.zip tps) T) xs vars →
          TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] vars) (fnResultTy (tyAt (tparams.zip tps) T)) ∧
          tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts)
            (erase (Intended.resolveT [] (fnResultTy (tyAt (tparams.zip tps) T)))) = true := by
  intro f tparams T tps qs pts r c hf _ hl
  obtain ⟨rfl, hA, -⟩ := unintDeclCheck_spec hD hf
  obtain rfl : tps = [] := List.eq_nil_of_length_eq_zero hl.symm
  simp only [List.zip_nil_left, tyAt_nil]
  have hc := List.all_eq_true.1 hck _ hf
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hc, hr⟩ := hc
  refine ⟨tyC_of_check H T [] [] hc ctxV_nil fun x _ => ibVarTy_nil_bound x, fun xs hxs vars hv => ⟨?_, hr⟩⟩
  cases T with
  | FunctionType ts U =>
    cases hv
    simp only [tyClassCheck, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨-, hU⟩, -⟩, -⟩, -⟩ := hc
    exact tyC_of_check H U [] [] hU ctxV_nil fun x _ => ibVarTy_nil_bound x
  | «PiType» ps U =>
    obtain ⟨bs, hbs, rfl⟩ := hv
    simp only [tyClassCheck, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨-, hU⟩, -⟩, -⟩, -⟩ := hc
    have hvs := tcvla_of_tcva H.tcva (tcvla_mono hmono (args_tcv hxs))
    exact tyC_of_check H U _ _ hU (ctxV_bind ctxV_nil hvs hbs)
      (tyBound_bind (by simp [Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]) hbs
        fun y _ _ => ibVarTy_nil_bound y)
  | _ => simp [isArrow] at hA

/-! ### The types of the variables -/

/-- **`guardTransfer_parts`'s `hty` from the checks**: the types of the variables are of the class at the bindings of
every solution, where evaluation agrees from the interpretations to others (`InterpHyps`), and the values of the
types of the variables are of `A` (`hok` and `hAd`, as in `hq_of_parts`). -/
theorem hty_of_check (hO : O.Sound) [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] {R0 : InputRead}
    {is is' : List Interpretation} [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (H : InterpHyps A O P0 Pu ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := is' } : InputRead).program GT)
    (hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program)
    (hok : ∀ p ∈ R0.vars, (hasTyFieldsB ({ R0 with interps := is } : InputRead).program &&
      HasTyOk (pSs ({ R0 with interps := is } : InputRead).program) (({ R0 with interps := is } : InputRead).tyOf p.1 p.2) &&
      eqCovB ({ R0 with interps := is } : InputRead).program (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2))) = true)
    (hAd : ∀ p ∈ R0.vars, ∀ v, TCV O ({ R0 with interps := is } : InputRead).program
      (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2)) v →
        TCVA A ({ R0 with interps := is } : InputRead).program
          (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2)) v)
    (hck : varsClassOk R0 GT = true) :
    ∀ vs, InputSolution O { R0 with interps := is } vs →
      ∀ T ∈ R0.vars.map (fun p => ({ R0 with interps := is } : InputRead).tyOf p.1 p.2),
        TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := is' } : InputRead).program A
            (.Env [] (({ R0 with interps := is } : InputRead).bindsOf vs)) T ∧
          tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts) (erase (Intended.resolveT [] T)) = true := by
  intro vs hs T hT
  obtain ⟨-, bs, hbs, -⟩ := id hs
  obtain ⟨hE, hB⟩ := ctxVA_input (A := A) (P0 := P0) hO hTWF hok (fun p hp v h => H.tcva _ _ (hAd p hp v h)) hs hbs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hT
  have hm : (p.1, R0.tyOf p.1 p.2) ∈ queryCtx R0 := List.mem_map.2 ⟨p, hp, rfl⟩
  have hc := List.all_eq_true.1 hck _ hm
  simp only [Bool.and_eq_true] at hc
  rw [bindsOf_eq hbs]
  exact ⟨tyC_of_check H _ (queryCtx R0) bs hc.1 hE fun x _ => hB (.Variable x) x (by simp [occurs_free]), hc.2⟩

/-! ### The contracts -/

/-- `e` is typed in the context `Γ`, without lambdas or assumptions. -/
def bodyOk (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (tcE cs ss GT [] Γ e).isSome && !hasLam 1000000 e && noAsm e

/-- **An expression typed without lambdas or assumptions evaluates alike** in `P` and `P'`, where evaluation agrees
across them (`InterpHyps`), at bindings of the types of its context. -/
theorem body_agree [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] {P P' : Program}
    (H : InterpHyps A O P0 Pu P P' GT) {Γ : List (Id × Ty)} {vars : List Binding} {e : Expr}
    (hk : bodyOk (pCs P) (pSs P) GT Γ e = true) (hE : CtxVA A P0 Γ vars) (hB : CtxBound Γ vars e) (r : Value) :
    (∃ n, eval O P true n (.Env [] vars) e = .Ok r) ↔ ∃ n, eval O P' true n (.Env [] vars) e = .Ok r := by
  have hcs : pCs P = pCs P0 ∧ pSs P = pSs P0 := by
    obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := alikeBut_cases H.alike; exact ⟨rfl, rfl⟩
  rw [hcs.1, hcs.2] at hk
  simp only [bodyOk, Bool.and_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  obtain ⟨T, hok⟩ := Option.isSome_iff_exists.1 h1
  have hL := lamsAt_of_hasLam (A := A) (P := P0) (GT := GT) (σ := []) (Γ0 := []) (tys := [])
    (vs0 := vars) (Γ := Γ) h2 (noAsm_sound _ e (Nat.lt_succ_self _) h3)
  have he := noAsm_sound _ e (Nat.lt_succ_self _) h3
  have hS := Oracle.soundRest_withAnswers H.sound.toSoundRest O.answer
  have := H.colls O.answer
  have := H.collsU O.answer
  have hw : ∀ Q n, eval O Q true n (.Env [] vars) e = eval (O.withAnswers O.answer) Q true n (.Env [] vars) e :=
    fun Q n => by rw [← Inox.QEquiv.eval_with_eq, eval_with_answer]
  simp only [hw]
  exact eval_interps_iff_steps hS hS H.alike H.alike' H.alikeU H.alikeU' (H.interpTy O.answer)
    (H.interpTyU O.answer) (H.steps O.answer O.answer) (H.steps' O.answer O.answer) H.asms H.gt hok hL rooted_self
    hE hB tyAgree_nil he (.Ok r) (by simp)

/-- The values that a program types at the types of parameters, of erasures of `tcvTy`, are of `TCVA` at the erased
types, where the asks admit the closures that the program admits. -/
theorem tcvla_of_paramsTyped {P : Program} [AdmitsCaptured A O P] (hO : O.Sound) (hTW : O.Answered) :
    ∀ {ps : List Param} {vs : List Value} {vars : List Binding},
      (∀ T ∈ param_types ps, tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true) →
      ParamsTyped O P (.Env [] vars) vs ps → TCVLA A P (erase_all (param_types ps)) vs
  | [], [], _, _, _ => by simp only [param_types, erase_all]; exact .nil
  | .Param x t :: ps, v :: vs, vars, hT, h => by
    simp only [param_types, erase_all]
    have ht : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase (Intended.resolveT [] t)) = true := by
      rw [Inox.QEquiv.resolveT_nil]; exact hT t (by simp [param_types])
    have h1 := tcva_of_true (A := A) hO hTW (tcvTy_parts P) ht h.1
    rw [Inox.QEquiv.resolveT_nil] at h1
    exact .cons h1 (tcvla_of_paramsTyped hO hTW (fun T hm => hT T (by simp [param_types, hm])) h.2)
  | [], _ :: _, _, _, h => by simp [ParamsTyped] at h
  | _ :: _, [], _, _, h => by simp [ParamsTyped] at h

/-- **Typings of parameters across interpretations.** Values that `P` types at parameters of the class, whose types
have erasures of `tcvTy`, are typed at them in `P'`, where evaluation agrees from `P` to `P'` (`InterpHyps`) and the
hypotheses of `has_type_interps` hold. -/
theorem paramsTyped_interps {A' : Ask} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
    [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    [AdmitsCaptured A O (.Program fs cs ss is eq ft)] [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)]
    (hO : O.Sound) (hTW : O.Answered)
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (hH : InterpsHyps O fs cs ss is is' eq ft A)
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT → ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is eq ft) GT')
    (hA' : ∀ T v, A' T v → A T v) :
    ∀ (ps : List Param) (Γ : List (Id × Ty)) (vars : List Binding) (vs : List Value),
      paramsClassCheck cs ss GT Γ ps = true → (∀ T ∈ param_types ps, tcvTy ss (tcvSorts cs ss) (erase T) = true) →
      CtxVA A P0 Γ vars → PsBound Γ vars ps →
      ParamsTyped O (.Program fs cs ss is eq ft) (.Env [] vars) vs ps →
        ParamsTyped O (.Program fs cs ss is' eq ft) (.Env [] vars) vs ps
  | [], _, _, [], _, _, _, _, _ => trivial
  | .Param x t :: ps, Γ, vars, v :: vs, hc, hT, hE, hB, h => by
    simp only [paramsClassCheck, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := h
    have ht := tyC_of_check H t Γ vars hc.1 hE fun y hy => hB y (by simp [occurs_free_params, hy])
    have htv : tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT [] t)) = true := by
      rw [Inox.QEquiv.resolveT_nil]; exact hT t (by simp [param_types])
    refine ⟨has_type_interps_agree (A' := A') hH hTW hGT' hA' ht htv h1, ?_⟩
    have hv : TCVA A P0 (erase t) v := by
      have := tcva_of_true (A := A) hO hTW (tcvTy_parts (.Program fs cs ss is eq ft)) htv h1
      rw [Inox.QEquiv.resolveT_nil] at this
      exact H.tcva _ _ this
    exact paramsTyped_interps hO hTW H hH hGT' hA' ps ((x, t) :: Γ) (.Binding x v :: vars) vs hc.2
      (fun T hm => hT T (by simp [param_types, hm])) (ctxV_cons hE x hv)
      (fun y hy => bound_cons fun hyx => hB y (by simp [occurs_free_params, hy, hyx])) h2
  | [], _, _, _ :: _, _, _, _, _, h => by simp [ParamsTyped] at h
  | _ :: _, _, _, [], _, _, _, _, h => by simp [ParamsTyped] at h

/-- The contracts of `R` have no type parameters, their parameters are of the class (`paramsClassCheck`), their bodies
are typed without lambdas or assumptions in the context of their parameters (`bodyOk`), the types of their results
are of the class there (`tyClassCheck`), and the erasures of the types of their parameters and results are of
`tcvTy`. -/
def contractsClassOk (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) : Bool :=
  R.contracts.all fun c => c.tparams.isEmpty && paramsClassCheck R.ctors R.sorts GT [] c.ps &&
    bodyOk R.ctors R.sorts GT ((param_ids c.ps).zip (param_types c.ps)) c.body &&
    tyClassCheck R.ctors R.sorts GT ((param_ids c.ps).zip (param_types c.ps)) c.U &&
    tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] c.U)) &&
    (param_types c.ps).all fun T => tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T)

theorem contractsClassOk_spec {R : InputRead} {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : contractsClassOk R GT = true) {c : Contract} (hc : c ∈ R.contracts) :
    c.tparams = [] ∧ paramsClassCheck R.ctors R.sorts GT [] c.ps = true ∧
      bodyOk R.ctors R.sorts GT ((param_ids c.ps).zip (param_types c.ps)) c.body = true ∧
      tyClassCheck R.ctors R.sorts GT ((param_ids c.ps).zip (param_types c.ps)) c.U = true ∧
      tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] c.U)) = true ∧
      ∀ T ∈ param_types c.ps, tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) = true := by
  have h := List.all_eq_true.1 h c hc
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem param_ids_types_length (ps : List Param) : (param_ids ps).length = (param_types ps).length := by
  simp [Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]

/-- **`guardTransfer_parts`'s `hC'` from the checks**: the contracts hold with the guarded interpretations where they
hold with the interpretations (`hC`), evaluation agrees from the interpretations to the guarded ones (`InterpHyps`),
the hypotheses of `has_type_interps` hold, and the values that the guarded program types at the parameters of a
contract the program of the interpretations types too (`hpt`, from `hpt_of_back`). -/
theorem contractsHold_guard_of_check (hO : O.Sound) (hTW : O.Answered) [EvalAdmits A P0] [EvalAdmits A Pu]
    [DataFree A] {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}
    [hc : AdmitsCaptured A O ({ R0 with interps := is } : InputRead).program]
    [hc' : AdmitsCaptured A O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (H : InterpHyps A O P0 Pu ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT)
    (hH : InterpsHyps O R0.funs R0.ctors R0.sorts is (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) A)
    (hGT' : ∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT →
      GTOk ({ R0 with interps := is } : InputRead).program GT)
    (hck : contractsClassOk R0 GT = true)
    (hpt : ∀ c ∈ R0.contracts, ∀ vs,
      ParamsTyped O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (.Env [] []) vs c.ps →
        ParamsTyped O ({ R0 with interps := is } : InputRead).program (.Env [] []) vs c.ps)
    (hC : InputRead.ContractsHold O { R0 with interps := is }) :
    InputRead.ContractsHold O { R0 with interps := guardInterps C R0 Re is } := by
  have : AdmitsCaptured A O (.Program R0.funs R0.ctors R0.sorts is
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions)) := hc
  have : AdmitsCaptured A O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions)) := hc'
  intro c hcm θ hl hθ vs bs hvs hbs
  obtain ⟨h0, -, hb, hU, hUt, hps⟩ := contractsClassOk_spec hck hcm
  rw [h0] at hl hvs ⊢
  obtain rfl : θ = [] := List.eq_nil_of_length_eq_zero hl.symm
  simp only [bind_types] at hvs ⊢
  have hvP := hpt c hcm vs hvs
  have hcP := hC c hcm [] (by simp [h0]) hθ vs bs (by rw [h0]; exact hvP) hbs
  rw [h0] at hcP
  simp only [bind_types] at hcP
  have hvsA := tcvla_of_paramsTyped (A := A) hO hTW hps hvP
  have hE : CtxVA A P0 ((param_ids c.ps).zip (param_types c.ps)) bs := by
    have := ctxV_bind (ctxV_nil (vs := [])) (tcvla_of_tcva H.tcva hvsA) hbs
    simpa [append_env_nil] using this
  have hBb : CtxBound ((param_ids c.ps).zip (param_types c.ps)) bs c.body := by
    have := CtxBound.bind (Γ := []) (vs := []) (b := c.body) (param_ids_types_length c.ps) hbs
      fun x _ _ => ibVarTy_nil_bound x
    simpa [append_env_nil] using this
  have hTB : TyBound ((param_ids c.ps).zip (param_types c.ps)) bs c.U := by
    have := tyBound_bind (Γ := []) (vars := []) (T := c.U) (param_ids_types_length c.ps) hbs
      fun y _ _ => ibVarTy_nil_bound y
    simpa [append_env_nil] using this
  have hty := tyC_of_check H c.U _ bs hU hE hTB
  refine ⟨fun n r hr => ?_, fun htot => ?_⟩
  · obtain ⟨m, hm⟩ := (body_agree H hb hE hBb r).2 ⟨n, hr⟩
    exact has_type_interps (A' := A) hH hTW hGT' (fun _ _ h => h) hty hUt (hcP.1 m r hm)
  · obtain ⟨n, r, hr⟩ := hcP.2 htot
    obtain ⟨m, hm⟩ := (body_agree H hb hE hBb r).1 ⟨n, hr⟩
    exact ⟨m, r, hm⟩

/-- **`contractsHold_guard_of_check`'s `hpt` from the agreement back**: the values that the guarded program types at
the parameters of a contract, of the class, the program of the interpretations types too, where evaluation agrees
from the guarded interpretations to the interpretations (`InterpHyps`) and the hypotheses of `has_type_interps` hold
that way. -/
theorem hpt_of_back {A' : Ask} (hO : O.Sound) (hTW : O.Answered) [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}
    [hc : AdmitsCaptured A O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    [hc' : AdmitsCaptured A' O ({ R0 with interps := is } : InputRead).program]
    (H : InterpHyps A O P0 Pu ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      ({ R0 with interps := is } : InputRead).program GT)
    (hH : InterpsHyps O R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) is
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) A)
    (hGT : ∀ GT, GTOk ({ R0 with interps := is } : InputRead).program GT →
      ∃ GT', InstAgree GT GT' ∧ GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT')
    (hA' : ∀ T v, A' T v → A T v) (hck : contractsClassOk R0 GT = true) :
    ∀ c ∈ R0.contracts, ∀ vs,
      ParamsTyped O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (.Env [] []) vs c.ps →
        ParamsTyped O ({ R0 with interps := is } : InputRead).program (.Env [] []) vs c.ps := by
  have : AdmitsCaptured A O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions)) := hc
  have : AdmitsCaptured A' O (.Program R0.funs R0.ctors R0.sorts is
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions)) := hc'
  intro c hcm vs h
  obtain ⟨-, hp, -, -, -, hps⟩ := contractsClassOk_spec hck hcm
  exact paramsTyped_interps hO hTW H hH hGT hA' c.ps [] [] vs hp hps ctxV_nil
    (fun x _ => ibVarTy_nil_bound x) h

end

end Inox.BagInput
