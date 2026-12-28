/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Quant
public import Inox.ExprEqRefl
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps that drop some parameters of a quantifier

Inox's simplifier drops the parameters of a quantifier that its body doesn't read and whose types
have values, as the rule `drop-variables` or `unused`: `Drop.dropCheck` takes the steps that drop
them all, and `dropSome` those that keep some, one parameter at a time (`drop1_sound`). The
parameters are of any types, where the types of the parameters after the dropped one don't read it,
so an instance of the result is one of the source where the dropped parameter has any value of its
type where the parameters before it have their values, and the body has the same value there, as
it doesn't read it: it is of the fragment of `Drop.avoids`, or of any form where the parameter is
not free in it (`Drop.ftruth_off_mid`), or shadowed by an earlier parameter (`ftruth_shadow_mid`).

`inhabTyExt` extends `Drop.inhabTy` with `PropType`, trivial refinements
(`RefinementType _ u (.BooleanLiteral true)`), functions and dependent functions (`FunctionType`,
`PiType`) returning any `inertWit` type (`Int`, `Bool`, `Unit`, and trivial refinements thereof),
and `MapType`/`TupleType`/`SigmaType` built recursively over `inhabTyExt`. Arbitrary `ADTType`
cannot be checked inhabited without the program's constructors and invariants, which
`TruthCheck.check` does not receive.

A quantifier of the body `true` is `true` (`trueBody`), whatever its parameters, and a quantifier
of the body `false` over `inhabExt` parameters is `false` even under partial functions
(`dropFalse_sound`).
-/

namespace Inox.Steps.DropPart

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged Inox.Steps.Quant

variable {Gs : Graph}

/-- A type whose witness is an `inert_expr` literal (`IntegerLiteral 0`, `BooleanLiteral true`,
`UnitLiteral`), extended through trivial refinements. -/
def inertWit : Ty → Option Expr
  | .IntegerType => some (.IntegerLiteral 0)
  | .BooleanType => some (.BooleanLiteral true)
  | .UnitType => some .UnitLiteral
  | .RefinementType _ u (.BooleanLiteral true) => inertWit u
  | _ => none

theorem inertWit_mem {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    (wu = .IntegerLiteral 0 ∧ erase U = .IntegerType) ∨
    (wu = .BooleanLiteral true ∧ erase U = .BooleanType) ∨
    (wu = .UnitLiteral ∧ erase U = .UnitType) := by
  cases hU : U with
  | IntegerType => rw [hU] at h; cases h; exact .inl ⟨rfl, rfl⟩
  | BooleanType => rw [hU] at h; cases h; exact .inr (.inl ⟨rfl, rfl⟩)
  | UnitType => rw [hU] at h; cases h; exact .inr (.inr ⟨rfl, rfl⟩)
  | RefinementType x u p =>
    rw [hU] at h
    cases p with
    | BooleanLiteral b =>
      cases b with
      | true =>
        simp only [inertWit] at h
        exact inertWit_mem (U := u) h
      | false => simp [inertWit] at h
    | _ => simp [inertWit] at h
  | _ => rw [hU] at h; simp [inertWit] at h
termination_by sizeOf U
decreasing_by rw [hU]; simp_wf; omega

theorem inertWit_inert {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    inert_expr wu = true := by
  rcases inertWit_mem h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem inertWit_pure {U : Ty} {wu : Expr} (h : inertWit U = some wu) (ss : List ADTSort) :
    pure_expr ss wu = true := by
  rcases inertWit_mem h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem inertWit_closed {U : Ty} {wu : Expr} (h : inertWit U = some wu) (x : Id) :
    occurs_free x wu = false := by
  rcases inertWit_mem h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem inertWit_type_of {U : Ty} {wu : Expr} (h : inertWit U = some wu)
    (P : Program) (sub ctx : List Param) :
    type_of P [] sub ctx wu = some (erase U) := by
  cases P
  rcases inertWit_mem h with ⟨rfl, hU⟩ | ⟨rfl, hU⟩ | ⟨rfl, hU⟩ <;>
    (rw [hU]; unfold type_of; rfl)

theorem is_type_erase_inert {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    is_type (erase U) (some (erase U)) = true := by
  rcases inertWit_mem h with ⟨_, hU⟩ | ⟨_, hU⟩ | ⟨_, hU⟩ <;>
    (rw [hU]; simp [is_type])

mutual
/-- Extended inhabitedness check for a single type: includes `Drop.inhabTy`, `PropType`, trivial
refinements (`RefinementType _ u (.BooleanLiteral true)`), functions and dependent functions
(`FunctionType`/`PiType`) returning any `inertWit` type, and `MapType`/`TupleType`/`SigmaType`
built recursively over `inhabTyExt`. -/
def inhabTyExt : Ty → Bool
  | .PropType => true
  | .RefinementType _ u (.BooleanLiteral true) => inhabTyExt u
  | .FunctionType _ u => (inertWit u).isSome
  | .PiType _ u => (inertWit u).isSome
  | .MapType _ w => inhabTyExt w
  | .TupleType ts => inhabTysExt ts
  | .SigmaType ps tb => inhabExt ps && inhabTyExt tb
  | T => inhabTy T

def inhabTysExt : List Ty → Bool
  | [] => true
  | t :: ts => inhabTyExt t && inhabTysExt ts

/-- Extended inhabitedness check for a list of parameters. -/
def inhabExt : List Param → Bool
  | [] => true
  | .Param _ T :: ps => inhabTyExt T && inhabExt ps
end

section
variable {O : Oracle} {P : Program}

theorem holds_true_det (hO : O.Sound) (env : Env) :
    O.Det (.holds P env (.BooleanLiteral true)) true :=
  have _ := hO
  Oracle.Det.step fun _ _ => by
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    exact ⟨0, .BoolV true, by simp [eval_with, value_holds_with]⟩

theorem inertWit_typed (hO : O.Sound) {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    ∃ v, (∀ fuel env, eval O P true fuel env wu = .Ok v) ∧
         (∀ qa fuel env, eval_with O qa P true fuel env wu = .Ok v) ∧
         (∀ env', O.Det (.has_type P env' v U) true) ∧
         (∀ env', O.Det (.has_type P env' v (erase U)) true) := by
  cases hU : U with
  | IntegerType =>
    rw [hU] at h; cases h
    exact ⟨.IntV 0, fun _ _ => by simp only [eval], fun _ _ _ => by simp only [eval_with],
      fun _ => Oracle.Det.leaf fun _ _ => rfl, fun _ => Oracle.Det.leaf fun _ _ => rfl⟩
  | BooleanType =>
    rw [hU] at h; cases h
    exact ⟨.BoolV true, fun _ _ => by simp only [eval], fun _ _ _ => by simp only [eval_with],
      fun _ => Oracle.Det.leaf fun _ _ => rfl, fun _ => Oracle.Det.leaf fun _ _ => rfl⟩
  | UnitType =>
    rw [hU] at h; cases h
    exact ⟨.UnitV, fun _ _ => by simp only [eval], fun _ _ _ => by simp only [eval_with],
      fun _ => Oracle.Det.leaf fun _ _ => rfl, fun _ => Oracle.Det.leaf fun _ _ => rfl⟩
  | RefinementType x u p =>
    rw [hU] at h
    cases p with
    | BooleanLiteral b =>
      cases b with
      | true =>
        simp only [inertWit] at h
        obtain ⟨v, hev, hevw, ht, hte⟩ := inertWit_typed hO (U := u) h
        exact ⟨v, hev, hevw, fun env' => Oracle.Det.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa _ _ (ht env'), hqa _ _ (holds_true_det hO _),
            Bool.and_self], hte⟩
      | false => simp [inertWit] at h
    | _ => simp [inertWit] at h
  | _ => rw [hU] at h; simp [inertWit] at h
termination_by sizeOf U
decreasing_by rw [hU]; simp_wf; omega

theorem inertWit_resolve (hO : O.Sound) {U : Ty} {wu : Expr} (h : inertWit U = some wu)
    (tys : List TypeBinding) : erase (O.resolve tys U) = erase U := by
  cases hU : U with
  | IntegerType => rw [hO.resolve]
  | BooleanType => rw [hO.resolve]
  | UnitType => rw [hO.resolve]
  | RefinementType x u p =>
    rw [hU] at h
    cases p with
    | BooleanLiteral b =>
      cases b with
      | true =>
        rw [← Inox.Semantics.erase_subst_resolve hO tys, subst_type,
          Inox.Semantics.erase_subst_resolve hO tys]
        simp only [inertWit] at h
        exact inertWit_resolve hO (U := u) h tys
      | false => simp [inertWit] at h
    | _ => simp [inertWit] at h
  | _ => rw [hU] at h; simp [inertWit] at h
termination_by sizeOf U
decreasing_by rw [hU]; simp_wf; omega

theorem resolve_params_length (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ps : List Param, (O.resolve_params tys ps).length = ps.length
  | [] => by rw [hO.resolve_params]
  | .Param _ _ :: ps => by rw [hO.resolve_params]; simp [resolve_params_length hO tys ps]

theorem erase_params_length : ∀ ps : List Param, (erase_params ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [erase_params, erase_params_length ps]

open Classical in
theorem inertClosure_admitted (hO : O.Sound) {U : Ty} {wu : Expr} (hu : inertWit U = some wu)
    {Ts' : List Ty} {t : Ty} (heq : erase t = .FunctionType Ts' (erase U)) :
    admitted O P t (.ClosureV (witParams Ts') wu (.Env [] [])) = true := by
  have hadm0 : admissible O P (O.lambdas P) t (.ClosureV (witParams Ts') wu (.Env [] [])) = true := by
    unfold admissible
    refine decide_eq_true ⟨.ClosureV (witParams Ts') wu (.Env [] []), [], ?_⟩
    rw [Inox.Equivalent.eqv_refl, Bool.true_and, heq]
    have hwt : ∀ sub ctx, type_of P [] sub ctx wu = some (erase U) :=
      fun sub ctx => inertWit_type_of hu P sub ctx
    have hpu : ∀ ss, pure_expr ss wu = true := fun ss => inertWit_pure hu ss
    have hrd : ∀ ss, reads_declared ss (witParams Ts') wu = true := fun ss =>
      reads_declared_of_closed (inertWit_closed hu) _
    simp only [instances_ok, value_checks, no_type_bindings, param_types_wit, hpu, hrd,
      Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [Inox.Semantics.erase_subst_resolve_all hO [] Ts', Inox.Bridge.resolve_all_empty hO]
    exact ⟨rfl, .inl ⟨[], by simp [ctx_bound, ctx_covers, captured_typed, declared_params, hwt,
      Inox.Semantics.erase_erase, is_type]⟩⟩
  exact admitted_of_inert hadm0 (inertWit_inert hu)

open Classical in
theorem fn_inertWit_det (hO : O.Sound) (Ts : List Ty) {U : Ty} {wu : Expr}
    (hu : inertWit U = some wu) (env : Env) :
    ∃ v, O.Det (.has_type P env v (.FunctionType Ts U)) true := by
  cases env with
  | Env tys vars =>
  obtain ⟨r', _, hevw, hrt, hrte⟩ := inertWit_typed (P := P) hO hu
  let Ts' := erase_all (O.resolve_all tys Ts)
  have hlen : Ts'.length = Ts.length := by
    have h1 : ∀ ts : List Ty, (erase_all ts).length = ts.length := fun ts => by
      induction ts with
      | nil => rfl
      | cons _ ts ih => simp [erase_all, ih]
    have h2 : ∀ ts : List Ty, (O.resolve_all tys ts).length = ts.length := fun ts => by
      induction ts with
      | nil => rw [hO.resolve_all]
      | cons _ ts ih => rw [hO.resolve_all]; simp [ih]
    simp only [Ts', h1, h2]
  refine ⟨.ClosureV (witParams Ts') wu (.Env [] []), ?_⟩
  have hft : O.Det (.function_terminates P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) Ts) true :=
    Inox.Typing.function_terminates_of_body_det ((witParams_length Ts').trans hlen) fun qa env'' =>
      ⟨0, Int.le_refl 0, r', hevw qa 0 env''⟩
  have hU : erase (O.resolve tys U) = erase U := inertWit_resolve hO hu tys
  have hfh : O.Det (.function_has_type P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) Ts U) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    refine decide_eq_true (fun vs fuel' r => ?_)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases ha : apply_with O qa P true fuel' (.ClosureV (witParams Ts') wu (.Env [] [])) vs = .Ok r
    · right
      simp only [apply_with, hevw] at ha
      split at ha
      · cases ha
      · split at ha
        · cases ha
          simp only [env_types, env_vars, hU]
          exact ⟨.inr (hqa _ _ (hrte (.Env [] vars))), .inr (hqa _ _ (hrt (.Env tys vars)))⟩
        · cases ha
        · cases ha
    · left; exact ha
  apply Oracle.Det.step; intro qa hqa
  have hP : erase_all (O.resolve_all [] (param_types (witParams Ts'))) =
      erase_all (O.resolve_all tys Ts) := by
    simp only [param_types_wit, Inox.Bridge.resolve_all_empty hO, Ts',
      Inox.Semantics.erase_all_erase_all]
  have heq : erase (O.resolve tys (.FunctionType Ts U)) = .FunctionType Ts' (erase U) := by
    rw [← Inox.Semantics.erase_subst_resolve hO tys, subst_type]
    simp only [erase, Inox.Semantics.erase_subst_resolve_all hO tys Ts,
      Inox.Semantics.erase_subst_resolve hO tys U, hU, Ts']
  have hadm := inertClosure_admitted (P := P) hO hu heq
  have hcg := hqa _ _ (Inox.Typing.congruent_of_inert_det hO (P := P) (ps := witParams Ts')
    (body := wu) (cenv := .Env [] []) (inertWit_inert hu))
  simp only [Oracle.rhsWith, env_types, hP, decide_true, Bool.true_and,
    hqa _ _ hfh, hqa _ _ hft, hcg, hadm]

open Classical in
theorem pi_inertWit_det (hO : O.Sound) (ps : List Param) {U : Ty} {wu : Expr}
    (hu : inertWit U = some wu) (env : Env) :
    ∃ v, O.Det (.has_type P env v (.PiType ps U)) true := by
  cases env with
  | Env tys vars =>
  obtain ⟨r', _, hevw, hrt, hrte⟩ := inertWit_typed (P := P) hO hu
  let Ts' := erase_params (O.resolve_params tys ps)
  have hlen : Ts'.length = ps.length := by
    simp only [Ts', erase_params_length, resolve_params_length hO tys ps]
  refine ⟨.ClosureV (witParams Ts') wu (.Env [] []), ?_⟩
  have hpt : O.Det (.pi_terminates P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) ps) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    split
    · rfl
    · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      by_cases hl : vs.length = ps.length
      · obtain ⟨fuel, r, h⟩ := Inox.Typing.apply_ok_of_body (ps := witParams Ts') (cenv := .Env [] [])
          (fun qa env'' => ⟨0, Int.le_refl 0, r', hevw qa 0 env''⟩) qa (vs := vs)
          (by rw [hl, ← hlen, witParams_length])
        exact .inr ⟨fuel, r, by simpa using h⟩
      · exact .inl (hqa _ _ (Inox.Typing.params_have_types_len_det vs ps hl))
  have hU : erase (O.resolve tys U) = erase U := inertWit_resolve hO hu tys
  have hph : O.Det (.pi_has_type P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) ps U) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    refine decide_eq_true (fun vs fuel' r bs => ?_)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    by_cases ha : bind_all (param_ids ps) vs = .Ok bs ∧
        apply_with O qa P true fuel' (.ClosureV (witParams Ts') wu (.Env [] [])) vs = .Ok r
    · right
      have h2 := ha.2
      simp only [apply_with, hevw] at h2
      split at h2
      · cases h2
      · split at h2
        · cases h2
          simp only [env_types, env_vars, hU]
          exact ⟨.inr (hqa _ _ (hrte (.Env [] vars))),
            .inr (hqa _ _ (hrt (.Env tys (append_env bs vars))))⟩
        · cases h2
        · cases h2
    · left
      by_cases hb : bind_all (param_ids ps) vs = .Ok bs
      · have hne : apply_with O qa P true fuel' (.ClosureV (witParams Ts') wu (.Env [] [])) vs ≠ .Ok r :=
          fun hf => ha ⟨hb, hf⟩
        simp [hb, hne]
      · simp [hb]
  apply Oracle.Det.step; intro qa hqa
  have hP : erase_all (O.resolve_all [] (param_types (witParams Ts'))) =
      erase_params (O.resolve_params tys ps) := by
    simp only [param_types_wit, Inox.Bridge.resolve_all_empty hO, Ts',
      Inox.Semantics.erase_all_erase_params]
  have heq : erase (O.resolve tys (.PiType ps U)) = .FunctionType Ts' (erase U) := by
    rw [← Inox.Semantics.erase_subst_resolve hO tys, subst_type]
    simp only [erase, Inox.Semantics.erase_subst_resolve_params hO tys ps,
      Inox.Semantics.erase_subst_resolve hO tys U, hU, Ts']
  have hadm := inertClosure_admitted (P := P) hO hu heq
  have hcg := hqa _ _ (Inox.Typing.congruent_of_inert_det hO (P := P) (ps := witParams Ts')
    (body := wu) (cenv := .Env [] []) (inertWit_inert hu))
  simp only [Oracle.rhsWith, env_types, hP, decide_true, Bool.true_and,
    hqa _ _ hph, hqa _ _ hpt, hcg, hadm]

mutual
theorem inhabTyExt_det (hO : O.Sound) : ∀ (T : Ty), inhabTyExt T = true →
    ∀ env, ∃ v, O.Det (.has_type P env v T) true
  | .PropType, _, _ => ⟨.BoolV true, Oracle.Det.leaf fun _ _ => rfl⟩
  | .RefinementType x u p, h, env => by
    cases p with
    | BooleanLiteral b =>
      cases b with
      | true =>
        simp only [inhabTyExt] at h
        obtain ⟨v, hv⟩ := inhabTyExt_det hO u h env
        exact ⟨v, Oracle.Det.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ (holds_true_det hO _), Bool.and_self]⟩
      | false => exact inhabTy_det hO _ h env
    | _ => exact inhabTy_det hO _ h env
  | .FunctionType Ts U, h, env => by
    simp only [inhabTyExt, Option.isSome_iff_exists] at h
    obtain ⟨wu, hwu⟩ := h
    exact fn_inertWit_det hO Ts hwu env
  | .PiType ps U, h, env => by
    simp only [inhabTyExt, Option.isSome_iff_exists] at h
    obtain ⟨wu, hwu⟩ := h
    exact pi_inertWit_det hO ps hwu env
  | .MapType u w, h, env => by
    simp only [inhabTyExt] at h
    obtain ⟨d, hd⟩ := inhabTyExt_det hO w h env
    exact ⟨_, map_typed hO u w d env hd⟩
  | .TupleType ts, h, env => by
    simp only [inhabTyExt] at h
    obtain ⟨vs, hvs⟩ := inhabTysExt_det hO ts h env
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | .SigmaType ps tb, h, env => by
    simp only [inhabTyExt, Bool.and_eq_true] at h
    obtain ⟨vs, hvs⟩ := inhabSigmaExt_det hO ps tb h.1 h.2 env
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | .IntegerType, h, env | .BooleanType, h, env | .UnitType, h, env | .CharType, h, env
  | .RealType, h, env | .StringType, h, env | .RoundingModeType, h, env | .BVType _ _, h, env
  | .FPType _ _, h, env | .SetType _, h, env | .BagType _, h, env | .TypeParameter _, h, env
  | .ADTType _ _, h, env =>
    inhabTy_det hO _ h env
termination_by T _ _ => sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem inhabTysExt_det (hO : O.Sound) : ∀ (ts : List Ty), inhabTysExt ts = true →
    ∀ env, ∃ vs, O.Det (.have_types P env vs ts) true
  | [], _, _ => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | t :: ts, h, env => by
    simp only [inhabTysExt, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTyExt_det hO t h.1 env
    obtain ⟨vs, hvs⟩ := inhabTysExt_det hO ts h.2 env
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by ts _ _ => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem inhabSigmaExt_det (hO : O.Sound) : ∀ (ps : List Param) (tb : Ty),
    inhabExt ps = true → inhabTyExt tb = true → ∀ env,
    ∃ vs, O.Det (.sigma_has_type P env vs ps tb) true
  | [], tb, _, hto, env => by
    obtain ⟨v, hv⟩ := inhabTyExt_det hO tb hto env
    exact ⟨[v], Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hv]⟩
  | .Param x T :: ps, tb, hps, hto, env => by
    simp only [inhabExt, Bool.and_eq_true] at hps
    obtain ⟨v, hv⟩ := inhabTyExt_det hO T hps.1 env
    obtain ⟨vs, hvs⟩ := inhabSigmaExt_det hO ps tb hps.2 hto (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by ps tb _ _ _ => sizeOf ps + sizeOf tb
decreasing_by
  all_goals simp_wf
  all_goals omega
end

theorem inhabExt_vals_det (hO : O.Sound) : ∀ (ps : List Param), inhabExt ps = true →
    ∀ env, ∃ vs, O.Det (.params_have_types P env vs ps) true
  | [], _, _ => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | .Param x T :: ps, h, env => by
    simp only [inhabExt, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTyExt_det (P := P) hO T h.1 env
    obtain ⟨vs, hvs⟩ := inhabExt_vals_det hO ps h.2 (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩

theorem inhabExt_vals (hO : O.Sound) (ps : List Param) (h : inhabExt ps = true) (env : Env) :
    ∃ vs, O.params_have_types P env vs ps = true :=
  let ⟨vs, hvs⟩ := inhabExt_vals_det (P := P) hO ps h env; ⟨vs, hO.det hvs⟩

end

/-! ## Shadowed bindings in the middle of an environment -/

theorem tr_shadow_mid {p : Id → Bool} {z : Id} {w : Value} :
    ∀ (B1 : List Binding) (s : List Id) (l : List Binding),
      z ∈ Inox.Scoped.bkeys B1 ∨ mem_id z s = true →
      Inox.Local.tr p s (B1 ++ .Binding z w :: l) = Inox.Local.tr p s (B1 ++ l)
  | [], s, l, h => by
    rcases h with h | h
    · simp [Inox.Scoped.bkeys] at h
    · simp only [List.nil_append, Inox.Local.tr, h, not_true_eq_false, and_false, ite_false]
      exact Inox.Local.tr_seen l fun u _ => by
        rw [Inox.Local.mem_id_cons]
        by_cases huz : u = z
        · subst huz; simp [h]
        · simp [huz]
  | .Binding y v :: B1, s, l, h => by
    have h' : z ∈ Inox.Scoped.bkeys B1 ∨ mem_id z (y :: s) = true := by
      rcases h with h | h
      · simp only [Inox.Scoped.bkeys, List.mem_cons] at h
        rcases h with rfl | h
        · right; rw [Inox.Local.mem_id_cons]; simp
        · left; exact h
      · right; rw [Inox.Local.mem_id_cons]; simp [h]
    simp only [List.cons_append, Inox.Local.tr, tr_shadow_mid B1 (y :: s) l h']

theorem feval_shadow_mid {O : Oracle} {P : Program} {z : Id} {e : Expr} {tys : List TypeBinding}
    (B1 l : List Binding) (w : Value) (n : Int) (hz : z ∈ Inox.Scoped.bkeys B1) :
    feval Gs O P n (.Env tys (append_env B1 (.Binding z w :: l))) e =
      feval Gs O P n (.Env tys (append_env B1 l)) e := by
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq, Inox.FLocal.append_env_eq]
  exact tr_shadow_mid B1 [] l (.inl hz)

theorem ftruth_shadow_mid {O : Oracle} {P : Program} {z : Id} {e : Expr} {tys : List TypeBinding}
    (B1 l : List Binding) (w : Value) (n : Int) (hz : z ∈ Inox.Scoped.bkeys B1) :
    ftruth Gs O P n (.Env tys (append_env B1 (.Binding z w :: l))) e =
      ftruth Gs O P n (.Env tys (append_env B1 l)) e := by
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq, Inox.FLocal.append_env_eq]
  exact tr_shadow_mid B1 [] l (.inl hz)

theorem lookup_append_shadow {z : Id} {w : Value} : ∀ (B1 l : List Binding) (y : Id),
    z ∈ Inox.Scoped.bkeys B1 →
    lookup_var (append_env B1 (.Binding z w :: l)) y = lookup_var (append_env B1 l) y
  | [], _, _, h => by simp [Inox.Scoped.bkeys] at h
  | .Binding x v :: B1, l, y, h => by
    simp only [Inox.Scoped.bkeys, List.mem_cons] at h
    simp only [append_env, lookup_var]
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx]
      rcases h with rfl | h
      · exact lookup_append_skip y z w l hyx B1
      · exact lookup_append_shadow B1 l y h

/-- `ps` without its first parameter named `z`: the parameters before it, its type and those
after it. -/
def split1 : List Param → Id → Option (List Param × Ty × List Param)
  | [], _ => none
  | .Param y U :: ps, z =>
    if y = z then some ([], U, ps)
    else (split1 ps z).map fun r => (.Param y U :: r.1, r.2.1, r.2.2)

theorem split1_eq : ∀ {ps : List Param} {z : Id} {pre : List Param} {U : Ty} {post : List Param},
    split1 ps z = some (pre, U, post) → ps = pre ++ .Param z U :: post
  | [], _, _, _, _, h => by simp [split1] at h
  | .Param y U' :: ps, z, pre, U, post, h => by
    unfold split1 at h
    split at h
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst hy
      rfl
    · cases hs : split1 ps z with
      | none => simp [hs] at h
      | some r =>
        obtain ⟨pre', U'', post'⟩ := r
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [split1_eq hs]
        rfl

/-- Parameters `ps` without those named in `zs`, one at a time, where each dropped parameter has
values and isn't read by `b` or by the types of the parameters after it. -/
def dropNames (b : Expr) : List Id → List Param → Option (List Param)
  | [], ps => some ps
  | z :: zs, ps =>
    match split1 ps z with
    | some (pre, U, post) =>
      if !occurs_free_params z post && inhab [.Param z U] && (avoids [z] b || offX [z] b) then
        dropNames b zs (pre ++ post)
      else none
    | none => none

/-- Drops a subsequence of `ps` left-to-right with already-kept parameters `pre`, allowing any
`inhabTyExt` parameter that later parameter types don't read and that is either shadowed by `pre`
or not read by `b`. -/
def dropSubseq (b : Expr) : List Param → List Param → List Param → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | pre, .Param z U :: ps, [] =>
    !occurs_free_params z ps && inhabTyExt U &&
      ((param_ids pre).contains z || avoids [z] b || offX [z] b) &&
    dropSubseq b pre ps []
  | pre, .Param z U :: ps, .Param y V :: ps' =>
    (!occurs_free_params z ps && inhabTyExt U &&
      ((param_ids pre).contains z || avoids [z] b || offX [z] b) &&
      dropSubseq b pre ps (.Param y V :: ps')) ||
    (decide (z = y) && Inox.tyBeq U V && dropSubseq b (pre ++ [.Param z U]) ps ps')

/-- Drops the parameters of the quantifier `t` that `t'` doesn't have (including `inhabTyExt`
types, shadowed duplicates via `dropSubseq`, and `Forall ps false → false` over `inhabExt`
parameters). -/
def dropSome (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps b, .Forall ps' b' =>
    exprEq 1000 b b' &&
      (((dropNames b ((param_ids ps).filter fun y => !(param_ids ps').contains y) ps).any
        fun qs => exprEq 1000 (.Forall qs b) t') ||
       dropSubseq b [] ps ps')
  | .Forall ps (.BooleanLiteral false), .BooleanLiteral false => inhabExt ps
  | _, _ => false

/-- `trueBody`: a quantifier of the body `true` is `true`. -/
def trueBody (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall _ (.BooleanLiteral true) => exprEq 1000 (.BooleanLiteral true) t'
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The quantifier without a parameter that its body doesn't read, of a type with values, and that
the types of the parameters after it don't read. -/
theorem drop1_sound (hO : O.Sound) (hTW : O.Answered) {pre post : List Param} {z : Id} {U : Ty} {b : Expr}
    (hz : occurs_free_params z post = false) (hin : inhab [.Param z U] = true)
    (hav : (avoids [z] b || offX [z] b) = true) {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth Gs O P fuel env (.Forall (pre ++ .Param z U :: post) b) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.Forall (pre ++ post) b) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hcase := Inox.FLocal.asmC_inv hO ht
  -- the typing of the parameters after `z` doesn't read it
  have hsqz : ∀ (V : List Binding) (w : Value) (us2 : List Value),
      QEquiv.SQ (.params_have_types P (.Env tys (.Binding z w :: V)) us2 post)
        (.params_have_types P (.Env tys V) us2 post) := fun V w us2 =>
    Inox.Local.sq_pht_agree fun y hy => by
      have hyz : y ≠ z := fun e => by subst e; rw [hz] at hy; cases hy
      simp [lookup_var, hyz]
  -- the instances, where `b` doesn't read `z`
  have hinst : ∀ us1 w us2 m c, us1.length = pre.length → us2.length = post.length →
      ftinstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        .Ok c →
      ftinstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b = .Ok c := by
    intro us1 w us2 m c hl1 hl2 hi
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hz : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hz
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    simp only [ftinstanceA, hs1] at hi
    simp only [ftinstanceA, hs2]
    rw [append_env_append] at hi ⊢
    have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
        lookup_var (append_env B1 (append_env B2 vars)) y := by
      intro y hy
      have hyz : y ≠ z := by simpa using hy
      exact lookup_append_skip y z w _ hyz B1
    rcases Bool.or_eq_true_iff.mp hav with hav | hav
    · rw [ftruth_avoids hag hav] at hi
      exact hi
    · have hz : occurs_free z b = false := by simpa [offX] using hav
      simp only [append_env] at hi
      rw [ftruth_off_mid hz] at hi
      exact hi
  have hinstF : ∀ us1 w us2 m, us1.length = pre.length → us2.length = post.length →
      finstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        finstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b ∧
      ∃ bs, bind_all (param_ids (pre ++ post)) (us1 ++ us2) = .Ok bs := by
    intro us1 w us2 m hl1 hl2
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hz : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hz
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    refine ⟨?_, _, hs2⟩
    simp only [finstanceA, hs1, hs2]
    rw [append_env_append, append_env_append]
    have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
        lookup_var (append_env B1 (append_env B2 vars)) y := by
      intro y hy
      have hyz : y ≠ z := by simpa using hy
      exact lookup_append_skip y z w _ hyz B1
    rcases Bool.or_eq_true_iff.mp hav with hav | hav
    · exact feval_avoids hag _ hav
    · have hz : occurs_free z b = false := by simpa [offX] using hav
      simp only [append_env]
      exact feval_off_mid hz _ _ _ _
  rcases hcase with ⟨rfl, us, -, hus, m, hm⟩ | ⟨rfl, hall⟩
  · rw [pht_capture hO hTW] at hus
    have hl := params_length hO hus
    simp only [List.length_append, List.length_cons] at hl
    rw [← List.take_append_drop pre.length us] at hus hm
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    cases hd : us.drop pre.length with
    | nil =>
      have := congrArg List.length hd
      rw [List.length_drop] at this
      simp at this; omega
    | cons w us2 =>
      rw [hd] at hus hm
      have hl2 : us2.length = post.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this; omega
      obtain ⟨h1, h2⟩ := pht_true_split hO hTW hl1 hus
      rw [pht_cons_true_iff hO hTW] at h2
      have hall := pht_true_mid hO hTW h1 ((answer_sq hTW (hsqz _ w us2)).symm.trans h2.2)
      rw [← pht_capture hO hTW] at hall
      exact (Inox.FLocal.asmC_false_iff hO).2 ⟨_, hTW.wf (q := .params_have_types _ _ _ _) hall,
        hall, m, hinst _ _ _ m false hl1 hl2 hm⟩
  · refine (Inox.FLocal.asmC_true_iff hO).2 fun us hus hns => ?_
    have hl := hTW.length_of_open hus
    have hus := (openVals_iff hTW).1 hus
    simp only [List.length_append] at hl
    rw [← List.take_append_drop pre.length us] at hus hns ⊢
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    have hl2 : (us.drop pre.length).length = post.length := by rw [List.length_drop]; omega
    -- a value of the type of `z` where the parameters before it have their values
    obtain ⟨ws, hws⟩ := inhab_vals (P := P) hO [.Param z U] hin
      (.Env tys (bindSeq vars pre (us.take pre.length)))
    have hlw := params_length hO hws
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hlw
    rw [pht_cons_true_iff hO hTW] at hws
    have hsrc : Open O P (.Env tys vars) (us.take pre.length ++ w :: us.drop pre.length)
        (pre ++ .Param z U :: post) := by
      intro hf
      rcases pht_false_split hTW hl1 hf with hf | hf
      · exact hus (pht_false_left hO hTW hl1 hf)
      · rcases (pht_cons_false_iff hTW).1 hf with hf | hf
        · exact Bool.noConfusion (hTW.detC_functional
            (hTW.true_detC (.has_type _ _ _ _) (by simp [Question.IsExt]) hws.1) hf)
        · exact hus (pht_false_mid hTW hl1 (hf.inv hTW.rhs_sq (hsqz _ w _)))
    obtain ⟨m, hm⟩ := hall _ ((openVals_iff hTW).2 hsrc)
      fun hp _ ⟨k, hk⟩ => hns hp (hinstF _ w _ k hl1 hl2).2 ⟨k, (hinstF _ w _ k hl1 hl2).1 ▸ hk⟩
    exact ⟨m, hinst _ _ _ m true hl1 hl2 hm⟩

/-- Generalized single-parameter drop using `inhabTyExt`, allowing either `b` not to read `z` or
`z` to be shadowed by an earlier parameter in `pre`. -/
theorem drop1_ext_sound (hO : O.Sound) (hTW : O.Answered) {pre post : List Param} {z : Id} {U : Ty}
    {b : Expr} (hz : occurs_free_params z post = false) (hin : inhabTyExt U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true)
    {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth Gs O P fuel env (.Forall (pre ++ .Param z U :: post) b) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.Forall (pre ++ post) b) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hcase := Inox.FLocal.asmC_inv hO ht
  have hsqz : ∀ (V : List Binding) (w : Value) (us2 : List Value),
      QEquiv.SQ (.params_have_types P (.Env tys (.Binding z w :: V)) us2 post)
        (.params_have_types P (.Env tys V) us2 post) := fun V w us2 =>
    Inox.Local.sq_pht_agree fun y hy => by
      have hyz : y ≠ z := fun e => by subst e; rw [hz] at hy; cases hy
      simp [lookup_var, hyz]
  have hinst : ∀ us1 w us2 m c, us1.length = pre.length → us2.length = post.length →
      ftinstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        .Ok c →
      ftinstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b = .Ok c := by
    intro us1 w us2 m c hl1 hl2 hi
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hzb : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hzb
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    simp only [ftinstanceA, hs1] at hi
    simp only [ftinstanceA, hs2]
    rw [append_env_append] at hi ⊢
    rcases Bool.or_eq_true_iff.mp hav with hav1 | hav2
    · rcases Bool.or_eq_true_iff.mp hav1 with hsh | havb
      · have hzm : z ∈ Inox.Scoped.bkeys B1 := by
          rw [Inox.Scoped.bind_all_keys hB1]
          simpa [List.contains_eq_mem] using hsh
        simp only [append_env] at hi
        rw [ftruth_shadow_mid B1 _ w m hzm] at hi
        exact hi
      · have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
            lookup_var (append_env B1 (append_env B2 vars)) y := by
          intro y hy
          have hyz : y ≠ z := by simpa using hy
          exact lookup_append_skip y z w _ hyz B1
        rw [ftruth_avoids hag havb] at hi
        exact hi
    · have hz0 : occurs_free z b = false := by simpa [offX] using hav2
      simp only [append_env] at hi
      rw [ftruth_off_mid hz0] at hi
      exact hi
  have hinstF : ∀ us1 w us2 m, us1.length = pre.length → us2.length = post.length →
      finstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        finstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b ∧
      ∃ bs, bind_all (param_ids (pre ++ post)) (us1 ++ us2) = .Ok bs := by
    intro us1 w us2 m hl1 hl2
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hzb : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hzb
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    refine ⟨?_, _, hs2⟩
    simp only [finstanceA, hs1, hs2]
    rw [append_env_append, append_env_append]
    rcases Bool.or_eq_true_iff.mp hav with hav1 | hav2
    · rcases Bool.or_eq_true_iff.mp hav1 with hsh | havb
      · have hzm : z ∈ Inox.Scoped.bkeys B1 := by
          rw [Inox.Scoped.bind_all_keys hB1]
          simpa [List.contains_eq_mem] using hsh
        exact feval_shadow_mid B1 _ w m hzm
      · have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
            lookup_var (append_env B1 (append_env B2 vars)) y := by
          intro y hy
          have hyz : y ≠ z := by simpa using hy
          exact lookup_append_skip y z w _ hyz B1
        exact feval_avoids hag _ havb
    · have hz0 : occurs_free z b = false := by simpa [offX] using hav2
      simp only [append_env]
      exact feval_off_mid hz0 _ _ _ _
  rcases hcase with ⟨rfl, us, -, hus, m, hm⟩ | ⟨rfl, hall⟩
  · rw [pht_capture hO hTW] at hus
    have hl := params_length hO hus
    simp only [List.length_append, List.length_cons] at hl
    rw [← List.take_append_drop pre.length us] at hus hm
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    cases hd : us.drop pre.length with
    | nil =>
      have := congrArg List.length hd
      rw [List.length_drop] at this
      simp at this; omega
    | cons w us2 =>
      rw [hd] at hus hm
      have hl2 : us2.length = post.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this; omega
      obtain ⟨h1, h2⟩ := pht_true_split hO hTW hl1 hus
      rw [pht_cons_true_iff hO hTW] at h2
      have hall := pht_true_mid hO hTW h1 ((answer_sq hTW (hsqz _ w us2)).symm.trans h2.2)
      rw [← pht_capture hO hTW] at hall
      exact (Inox.FLocal.asmC_false_iff hO).2 ⟨_, hTW.wf (q := .params_have_types _ _ _ _) hall,
        hall, m, hinst _ _ _ m false hl1 hl2 hm⟩
  · refine (Inox.FLocal.asmC_true_iff hO).2 fun us hus hns => ?_
    have hl := hTW.length_of_open hus
    have hus := (openVals_iff hTW).1 hus
    simp only [List.length_append] at hl
    rw [← List.take_append_drop pre.length us] at hus hns ⊢
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    have hl2 : (us.drop pre.length).length = post.length := by rw [List.length_drop]; omega
    obtain ⟨ws, hws⟩ := inhabExt_vals (P := P) hO [.Param z U] (by simp [inhabExt, hin])
      (.Env tys (bindSeq vars pre (us.take pre.length)))
    have hlw := params_length hO hws
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hlw
    rw [pht_cons_true_iff hO hTW] at hws
    have hsrc : Open O P (.Env tys vars) (us.take pre.length ++ w :: us.drop pre.length)
        (pre ++ .Param z U :: post) := by
      intro hf
      rcases pht_false_split hTW hl1 hf with hf | hf
      · exact hus (pht_false_left hO hTW hl1 hf)
      · rcases (pht_cons_false_iff hTW).1 hf with hf | hf
        · exact Bool.noConfusion (hTW.detC_functional
            (hTW.true_detC (.has_type _ _ _ _) (by simp [Question.IsExt]) hws.1) hf)
        · exact hus (pht_false_mid hTW hl1 (hf.inv hTW.rhs_sq (hsqz _ w _)))
    obtain ⟨m, hm⟩ := hall _ ((openVals_iff hTW).2 hsrc)
      fun hp _ ⟨k, hk⟩ => hns hp (hinstF _ w _ k hl1 hl2).2 ⟨k, (hinstF _ w _ k hl1 hl2).1 ▸ hk⟩
    exact ⟨m, hinst _ _ _ m true hl1 hl2 hm⟩

theorem dropSubseq_sound (hO : O.Sound) (hTW : O.Answered) {b : Expr} :
    ∀ (ps ps' pre : List Param), dropSubseq b pre ps ps' = true →
      ∀ (fuel : Int) (env : Env) (r : Bool),
        ftruth Gs O P fuel env (.Forall (pre ++ ps) b) = .Ok r →
        ∃ m, ftruth Gs O P m env (.Forall (pre ++ ps') b) = .Ok r
  | [], [], _, _, fuel, _, _, ht => ⟨fuel, ht⟩
  | [], _ :: _, _, h, _, _, _, _ => by simp [dropSubseq] at h
  | .Param z U :: ps, [], pre, h, fuel, env, r, ht => by
    simp only [dropSubseq, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hz, hin⟩, hav⟩, hrest⟩ := h
    obtain ⟨m, hm⟩ := drop1_ext_sound hO hTW hz hin hav ht
    exact dropSubseq_sound hO hTW ps [] pre hrest m env r hm
  | .Param z U :: ps, .Param y V :: ps', pre, h, fuel, env, r, ht => by
    simp only [dropSubseq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hz, hin⟩, hav⟩, hrest⟩ | ⟨⟨rfl, hUV⟩, hrest⟩
    · obtain ⟨m, hm⟩ := drop1_ext_sound hO hTW hz hin (by simpa using hav) ht
      exact dropSubseq_sound hO hTW ps (.Param y V :: ps') pre hrest m env r hm
    · have hUVeq : U = V := Inox.tyBeq_eq U V hUV
      subst hUVeq
      rw [show pre ++ .Param z U :: ps = (pre ++ [.Param z U]) ++ ps by simp] at ht
      obtain ⟨m, hm⟩ := dropSubseq_sound hO hTW ps ps' (pre ++ [.Param z U]) hrest fuel env r ht
      exact ⟨m, by simpa [List.append_assoc] using hm⟩

/-- A quantifier whose body is `false` over `inhabExt` parameters is `false`, even under
partial functions. -/
theorem dropFalse_sound (hO : O.Sound) (hTW : O.Answered) {ps : List Param}
    (hin : inhabExt ps = true) {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth Gs O P fuel env (.Forall ps (.BooleanLiteral false)) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.BooleanLiteral false) = .Ok r := by
  rw [Inox.FMono.ftruth_forall] at ht
  rcases Inox.FLocal.asmC_inv hO ht with ⟨rfl, _, _, _, _, _⟩ | ⟨rfl, hall⟩
  · exact ⟨0, Inox.FMono.ftruth_of_bool (by simp [fevalA])⟩
  · cases env with
    | Env tys vars =>
    obtain ⟨vs, hvs⟩ := inhabExt_vals (P := P) hO ps hin (.Env tys vars)
    have hopen : Open O P (.Env tys vars) vs ps := fun hf =>
      Bool.noConfusion (hTW.detC_functional
        (hTW.true_detC (.params_have_types _ _ _ _) (by simp [Question.IsExt]) hvs) hf)
    obtain ⟨m, hm⟩ := hall vs ((openVals_iff hTW).2 hopen) fun _ _ ⟨k, hk⟩ => by
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      simp [finstanceA, hbs, fevalA] at hk
    obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
      (by rw [param_ids_length]; exact params_length hO hvs)
    simp only [ftinstanceA, hbs] at hm
    have h0 : ftruth Gs O P m (.Env tys (append_env bs vars)) (.BooleanLiteral false) =
        .Ok false := Inox.FMono.ftruth_of_bool (by simp [fevalA])
    rw [h0] at hm
    cases hm

theorem dropNames_sound (hO : O.Sound) (hTW : O.Answered) {b : Expr} : ∀ (zs : List Id) (ps qs : List Param),
    dropNames b zs ps = some qs → ∀ (fuel : Int) (env : Env) (r : Bool),
      ftruth Gs O P fuel env (.Forall ps b) = .Ok r →
        ∃ m, ftruth Gs O P m env (.Forall qs b) = .Ok r
  | [], ps, qs, h, fuel, _, _, ht => by
    simp only [dropNames, Option.some.injEq] at h
    subst h
    exact ⟨fuel, ht⟩
  | z :: zs, ps, qs, h, fuel, env, r, ht => by
    unfold dropNames at h
    split at h
    · next pre U post hsp =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hs, hin⟩, hav⟩ := hc
        have he := split1_eq hsp
        rw [he] at ht
        obtain ⟨m, hm⟩ := drop1_sound hO hTW (by simpa using hs) hin hav ht
        exact dropNames_sound hO hTW zs _ qs h m env r hm
      · cases h
    · cases h

end

theorem dropSome_sound {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.Answered) {Fs : List Fact}
    {t t' : Expr} (h : dropSome Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropSome at h
  split at h
  · next ps b ps' b' =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hbe, hd | hs⟩ := h
    · obtain ⟨qs, hqs, he⟩ := any_some hd
      obtain ⟨m, hm⟩ := dropNames_sound hO hTW _ ps qs hqs fuel env r ht
      exact ⟨m, by rw [← exprEq_eq _ _ _ he]; exact hm⟩
    · obtain ⟨m, hm⟩ := dropSubseq_sound hO hTW ps ps' [] hs fuel env r ht
      exact ⟨m, by rw [← exprEq_eq _ _ _ hbe]; exact hm⟩
  · next ps => exact dropFalse_sound hO hTW h ht
  · cases h

theorem trueBody_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : trueBody Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold trueBody at h
  split at h
  · next ps =>
    rw [← exprEq_eq _ _ _ h]
    rw [Inox.FMono.ftruth_forall] at ht
    rcases Inox.FLocal.asmC_inv hO ht with ⟨rfl, vs, _, _, m, hm⟩ | ⟨rfl, _⟩
    · cases env with
      | Env tys vars =>
      cases hb : bind_all (param_ids ps) vs with
      | Ok bs =>
        simp only [ftinstanceA, hb] at hm
        have h1 : ftruth Gs O P m (.Env tys (append_env bs vars)) (.BooleanLiteral true) =
            .Ok true := Inox.FMono.ftruth_of_bool (by simp [fevalA])
        rw [h1] at hm
        cases hm
      | Stuck => simp [ftinstanceA, hb] at hm
      | OutOfFuel => simp [ftinstanceA, hb] at hm
    · exact ⟨0, Inox.FMono.ftruth_of_bool (by simp [fevalA])⟩
  · cases h

end Inox.Steps.DropPart
