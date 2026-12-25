/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.FnTypes
public import Inox.Joined.FnTyErase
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
# Function values of types with refined parameters and results

A function value of a type of function values of integers and Booleans is of a type with refinements
of its parameters and of its result, dependent or not, where its results at the arguments of the types
of the parameters are of the type of the result (`has_type_refined`).
-/

namespace Inox.TypedTerms

open Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- The type of the integers or the Booleans of a kind, and that of propositions, which have no values
of the fragment, for the others. -/
def skTy : SK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .nil | .cons _ _ => .PropType

/-- The kind of the integers and the Booleans of a type of these, refined or not. -/
def skB : Ty → Option SK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RefinementType _ U _ => skB U
  | _ => none

theorem skB_prim : ∀ {T : Ty} {k : SK}, skB T = some k → k.prim = true := by
  intro T
  induction T using skB.induct with
  | case1 => intro k h; cases h; rfl
  | case2 => intro k h; cases h; rfl
  | case3 x U p ih => intro k h; rw [skB] at h; exact ih h
  | case4 T => intro k h; simp_all [skB]

theorem skB_prims : ∀ {Ts : List Ty} {ks : List SK}, Ts.map skB = ks.map some →
    ∀ k ∈ ks, k.prim = true
  | [], [], _, _, h => by cases h
  | T :: Ts, k :: ks, h, k', hk => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hk with rfl | hk
    · exact skB_prim h.1
    · exact skB_prims h.2 k' hk
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

section Sound
variable {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)

theorem skTy_erase (k : SK) : erase (skTy k) = skTy k := by cases k <;> rfl

theorem erase_all_skTys : ∀ ks : List SK, erase_all (ks.map skTy) = ks.map skTy
  | [] => rfl
  | k :: ks => by simp only [List.map_cons, erase_all, skTy_erase, erase_all_skTys ks]

include hO in
theorem resolve_skTy (tys : List TypeBinding) (k : SK) : O.resolve tys (skTy k) = skTy k := by
  cases k <;> (rw [skTy, hO.resolve])

include hO in
theorem resolve_all_skTys (tys : List TypeBinding) : ∀ ks : List SK,
    O.resolve_all tys (ks.map skTy) = ks.map skTy
  | [] => by rw [List.map_nil, hO.resolve_all]
  | k :: ks => by
    rw [List.map_cons, hO.resolve_all]
    simp only [resolve_skTy hO, resolve_all_skTys tys ks]

include hO in
theorem erase_resolve_skB (tys : List TypeBinding) : ∀ {T : Ty} {k : SK}, skB T = some k →
    erase (O.resolve tys T) = skTy k := by
  intro T
  induction T using skB.induct with
  | case1 => intro k h; cases h; rw [hO.resolve]; rfl
  | case2 => intro k h; cases h; rw [hO.resolve]; rfl
  | case3 x U p ih => intro k h; rw [skB] at h; rw [hO.resolve, erase]; exact ih h
  | case4 T => intro k h; simp_all [skB]

include hO in
theorem erase_resolve_all_skB (tys : List TypeBinding) : ∀ {Ts : List Ty} {ks : List SK},
    Ts.map skB = ks.map some → erase_all (O.resolve_all tys Ts) = ks.map skTy
  | [], [], _ => by rw [hO.resolve_all]; rfl
  | T :: Ts, k :: ks, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hO.resolve_all]
    simp only [erase_all, erase_resolve_skB hO tys h.1, erase_resolve_all_skB tys h.2, List.map_cons]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

include hO hTW in
/-- Values of refinements of the integers and the Booleans are of these types. -/
theorem has_type_skB {env : Env} {v : Value} : ∀ {T : Ty} {k : SK}, skB T = some k →
    O.has_type P env v T = true → ∀ env', O.has_type P env' v (skTy k) = true := by
  intro T
  induction T using skB.induct with
  | case1 =>
    intro k h hv env'; cases h
    exact (has_type_prim hO hTW (.inl rfl)).mpr ((has_type_prim hO hTW (.inl rfl)).mp hv)
  | case2 =>
    intro k h hv env'; cases h
    exact (has_type_prim hO hTW (.inr (.inl rfl))).mpr
      ((has_type_prim hO hTW (.inr (.inl rfl))).mp hv)
  | case3 x U p ih => intro k h hv; rw [skB] at h; exact ih h ((has_type_ref hO hTW).mp hv).1
  | case4 T => intro k h; simp_all [skB]

/-- What a value of the application of the function value `f` to `vs` is, whatever answers that agree
with determination say. -/
def AppVal (O : Oracle) (P : Program) (f : Value) (vs : List Value) (a : Value) : Prop :=
  ∀ qa, O.ConsistentC qa → ∃ n, apply_with O qa P true n f vs = .Ok a

include hTW in
/-- Answers that agree with determination say `true` of a determined question where the oracle does. -/
theorem answer_of_wfc {qa : Question → Bool} (hqa : O.ConsistentC qa) {q : Question} (h : O.WFC q)
    (hq : qa q = true) : O.answer q = true := by
  obtain ⟨β, hβ⟩ := h
  rw [hqa.2 _ _ hβ] at hq
  subst hq
  exact hTW.detC _ _ hβ

include hO hTW in
/-- A function value of integers and Booleans is of a type with refinements of its parameters and of
its result where its results at arguments of the types of the parameters are of the type of the
result. -/
theorem has_type_refined_fun {tenv : List TypeBinding} {bs : List Binding} {Ts : List Ty} {U : Ty}
    {ks : List SK} {k : SK} (hTs : Ts.map skB = ks.map some) (hU : skB U = some k) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f (.FunctionType (ks.map skTy) (skTy k)) = true)
    (hdec : ∀ vs, O.WFC (.have_types P (.Env tenv bs) vs Ts))
    (hr : ∀ vs, O.have_types P (.Env tenv bs) vs Ts = true →
      ∃ a, AppVal O P f vs a ∧ O.has_type P (.Env tenv bs) a U = true) :
    O.has_type P (.Env tenv bs) f (.FunctionType Ts U) = true := by
  have hE : erase (O.resolve tenv (.FunctionType Ts U)) =
      erase (O.resolve tenv (.FunctionType (ks.map skTy) (skTy k))) := by
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_all_skB hO tenv hTs, erase_resolve_skB hO tenv hU,
      resolve_all_skTys hO, resolve_skTy hO, erase_all_skTys, skTy_erase]
  (rw [(hTW.so hO).has_type] at hf <;> try twf)
  cases f with
  | ClosureV qs b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hps, hf⟩, ⟨hterm, hcg⟩, hadm⟩ := hf
    rw [resolve_all_skTys hO, erase_all_skTys] at hps
    have hd := hTW.det hO (q := .function_has_type P (.Env tenv bs) (.ClosureV qs b e)
      (ks.map skTy) (skTy k)) hf
    have hdt := hTW.det hO (q := .function_terminates P (.Env tenv bs) (.ClosureV qs b e)
      (ks.map skTy)) hterm
    have hprim : ∀ vs, O.have_types P (.Env tenv bs) vs Ts = true →
        O.have_types P (.Env tenv bs) vs (ks.map skTy) = true := fun vs hv => by
      rw [have_types_iff hO hTW] at hv ⊢
      clear hdec hd hdt hr hE hf hterm hadm hps
      induction hv generalizing ks with
      | nil => cases ks <;> simp at hTs ⊢
      | cons h _ ih =>
        cases ks with
        | nil => simp at hTs
        | cons k ks =>
          simp only [List.map_cons, List.cons.injEq] at hTs
          exact .cons (has_type_skB hO hTW hTs.1 h _) (ih hTs.2)
    have hf' : O.DetC QEquiv.SQ (.function_has_type P (.Env tenv bs) (.ClosureV qs b e) Ts U)
        true := by
      refine hTW.step fun qa hqa => ?_
      have hr1 := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr1 ⊢
      intro vs fuel r
      by_cases ha : apply_with O qa P true fuel (.ClosureV qs b e) vs = .Ok r
      · have := hr1 vs fuel r
        simp only [env_types, env_vars, resolve_all_skTys hO, resolve_skTy hO, erase_all_skTys,
          skTy_erase, erase_resolve_all_skB hO tenv hTs, erase_resolve_skB hO tenv hU] at this ⊢
        simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this ⊢
        refine ⟨this.1, ?_⟩
        cases hv : qa (.have_types P (.Env tenv bs) vs Ts)
        · rfl
        obtain ⟨a, hap, hT⟩ := hr vs (answer_of_wfc hTW hqa (hdec vs) hv)
        obtain ⟨n, hn⟩ := hap qa hqa
        obtain rfl := Inox.BridgeWith.apply_ok_unique hO ha hn
        simp [hqa.2 _ _ (hTW.det hO (q := .has_type P (.Env tenv bs) r U) hT)]
      · simp [ha]
    have ht' : O.DetC QEquiv.SQ (.function_terminates P (.Env tenv bs) (.ClosureV qs b e) Ts)
        true := by
      refine hTW.step fun qa hqa => ?_
      have hr1 := hdt.rhs hqa
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      cases ft with
      | PartialFunctions => simp only [Oracle.rhsWith]
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq] at hr1 ⊢
        intro vs
        cases hv : qa (.have_types _ (.Env tenv bs) vs Ts)
        · rfl
        have := hr1 vs
        rwa [hqa.2 _ _ (hTW.det hO (q := .have_types _ (.Env tenv bs) vs (ks.map skTy))
          (hprim vs (answer_of_wfc hTW hqa (hdec vs) hv)))] at this
    exact hTW.up_has_type hO fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hps.trans (erase_resolve_all_skB hO tenv hTs).symm, hqa _ (hTW.detC _ _ hf')⟩,
        ⟨hqa _ (hTW.detC _ _ ht'), hqa _ hcg⟩,
        (admitted_erase hE).trans hadm⟩
  | _ => simp at hf

include hO in
theorem erase_resolve_params_skB (tys : List TypeBinding) : ∀ {ps : List Param} {ks : List SK},
    (param_types ps).map skB = ks.map some → erase_params (O.resolve_params tys ps) = ks.map skTy
  | [], [], _ => by rw [hO.resolve_params]; rfl
  | .Param x T :: ps, k :: ks, h => by
    simp only [param_types, List.map_cons, List.cons.injEq] at h
    rw [hO.resolve_params]
    simp only [erase_params, erase_resolve_skB hO tys h.1, erase_resolve_params_skB tys h.2,
      List.map_cons]
  | [], _ :: _, h | .Param _ _ :: _, [], h => by simp [param_types] at h

include hO hTW in
/-- Values of the types of parameters are integers and Booleans. -/
theorem prims_of_params : ∀ {ps : List Param} {ks : List SK} {vs : List Value} {env env' : Env},
    (param_types ps).map skB = ks.map some → O.params_have_types P env vs ps = true →
      O.have_types P env' vs (ks.map skTy) = true
  | [], ks, vs, env, env', hks, h => by
    cases ks <;> simp [param_types] at hks
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    cases vs <;> simp at h
    exact (have_types_iff hO hTW).mpr .nil
  | .Param x T :: ps, ks, vs, env, env', hks, h => by
    cases ks with
    | nil => simp [param_types] at hks
    | cons k ks =>
      simp only [param_types, List.map_cons, List.cons.injEq] at hks
      (rw [(hTW.so hO).params_have_types] at h <;> try twf)
      cases vs with
      | nil => simp at h
      | cons v vs =>
        simp only [Bool.and_eq_true] at h
        exact (have_types_iff hO hTW).mpr (.cons (has_type_skB hO hTW hks.1 h.1 _)
          ((have_types_iff hO hTW).mp (prims_of_params hks.2 h.2)))

include hO hTW in
/-- A function value of integers and Booleans is of a dependent type with refinements of its parameters
and of its result where its results at arguments of the types of the parameters are of the type of the
result. -/
theorem has_type_refined_pi {tenv : List TypeBinding} {bs : List Binding} {ps : List Param}
    {U : Ty}
    {ks : List SK} {k : SK} (hTs : (param_types ps).map skB = ks.map some) (hU : skB U = some k) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f (.FunctionType (ks.map skTy) (skTy k)) = true)
    (hdec : ∀ vs, O.WFC (.params_have_types P (.Env tenv bs) vs ps))
    (hr : ∀ vs, O.params_have_types P (.Env tenv bs) vs ps = true →
      ∃ a, AppVal O P f vs a ∧ ∀ bs', bind_all (param_ids ps) vs = .Ok bs' →
        O.has_type P (.Env tenv (append_env bs' bs)) a U = true) :
    O.has_type P (.Env tenv bs) f (.PiType ps U) = true := by
  have hE : erase (O.resolve tenv (.PiType ps U)) =
      erase (O.resolve tenv (.FunctionType (ks.map skTy) (skTy k))) := by
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_params_skB hO tenv hTs, erase_resolve_skB hO tenv hU,
      resolve_all_skTys hO, resolve_skTy hO, erase_all_skTys, skTy_erase]
  (rw [(hTW.so hO).has_type] at hf <;> try twf)
  cases f with
  | ClosureV qs b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hps, hf⟩, ⟨hterm, hcg⟩, hadm⟩ := hf
    rw [resolve_all_skTys hO, erase_all_skTys] at hps
    have hd := hTW.det hO (q := .function_has_type P (.Env tenv bs) (.ClosureV qs b e)
      (ks.map skTy) (skTy k)) hf
    have hdt := hTW.det hO (q := .function_terminates P (.Env tenv bs) (.ClosureV qs b e)
      (ks.map skTy)) hterm
    have hprim : ∀ vs, O.params_have_types P (.Env tenv bs) vs ps = true →
        O.have_types P (.Env tenv bs) vs (ks.map skTy) = true := fun vs hv => by
      exact prims_of_params hO hTW hTs hv
    have hf' : O.DetC QEquiv.SQ (.pi_has_type P (.Env tenv bs) (.ClosureV qs b e) ps U)
        true := by
      refine hTW.step fun qa hqa => ?_
      have hr1 := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr1 ⊢
      intro vs fuel r bs'
      by_cases ha : apply_with O qa P true fuel (.ClosureV qs b e) vs = .Ok r ∧
          bind_all (param_ids ps) vs = .Ok bs'
      · obtain ⟨ha, hb⟩ := ha
        have := hr1 vs fuel r
        simp only [env_types, env_vars, resolve_all_skTys hO, resolve_skTy hO, erase_all_skTys,
          skTy_erase, erase_resolve_params_skB hO tenv hTs, erase_resolve_skB hO tenv hU] at this ⊢
        simp only [ha, hb, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this ⊢
        refine ⟨this.1, ?_⟩
        cases hv : qa (.params_have_types P (.Env tenv bs) vs ps)
        · rfl
        obtain ⟨a, hap, hT⟩ := hr vs (answer_of_wfc hTW hqa (hdec vs) hv)
        obtain ⟨n, hn⟩ := hap qa hqa
        obtain rfl := Inox.BridgeWith.apply_ok_unique hO ha hn
        simp [hqa.2 _ _ (hTW.det hO (q := .has_type P (.Env tenv (append_env bs' bs)) r U)
          (hT bs' hb))]
      · simp only [not_and] at ha
        by_cases ha' : apply_with O qa P true fuel (.ClosureV qs b e) vs = .Ok r
        · simp [ha' , ha ha']
        · simp [ha']
    have ht' : O.DetC QEquiv.SQ (.pi_terminates P (.Env tenv bs) (.ClosureV qs b e) ps)
        true := by
      refine hTW.step fun qa hqa => ?_
      have hr1 := hdt.rhs hqa
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      cases ft with
      | PartialFunctions => simp only [Oracle.rhsWith]
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq] at hr1 ⊢
        intro vs
        cases hv : qa (.params_have_types _ (.Env tenv bs) vs ps)
        · rfl
        have := hr1 vs
        rwa [hqa.2 _ _ (hTW.det hO (q := .have_types _ (.Env tenv bs) vs (ks.map skTy))
          (hprim vs (answer_of_wfc hTW hqa (hdec vs) hv)))] at this
    exact hTW.up_has_type hO fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hps.trans (erase_resolve_params_skB hO tenv hTs).symm, hqa _ (hTW.detC _ _ hf')⟩,
        ⟨hqa _ (hTW.detC _ _ ht'), hqa _ hcg⟩,
        (admitted_erase hE).trans hadm⟩
  | _ => simp at hf

end Sound

end Inox.TypedTerms
