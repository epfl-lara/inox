/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTypedBack
public import Inox.PiTyping
import all Inox.Semantics

@[expose] public section


/-!
# Functions of dependent types of the input are typed where their encodings are

The converse of `Inox/PiTyping.lean`, as `Inox/FnTypedBack.lean` is for types of functions: a function `f` of the
program `Ps` is of a dependent type of functions where a function `f'` of `P` that it relates to is of the type that
corresponds to it. The results are typed in environments that bind the parameters to arguments that relate.
-/

namespace Inox.FnTyping
open Inox.Semantics Inox.Joined

variable {O : Oracle} {Ps P : Program}

/-- Arguments of the parameters `ps` of `Ps` have arguments of the parameters `ps'` of `P` that they relate to. -/
structure ParamsFwd (O : Oracle) (Ps P : Program) (R : List Value → List Value → Prop) (env env' : Env)
    (ps ps' : List Param) : Prop where
  wf : ∀ vs, O.WFC (.params_have_types Ps env vs ps)
  fwd : ∀ vs, O.params_have_types Ps env vs ps = true → ∃ vs', O.params_have_types P env' vs' ps' = true ∧ R vs vs'

/-- What a dependent type of functions asks of its functions, back from a type of `P` to one of `Ps`. -/
structure PiTysBack (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (env env' : Env) (ps ps' : List Param) (u u' : Ty) : Prop where
  args0 : FwdAlike O Ps P RA (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase_params (O.resolve_params (env_types env) ps)) (erase_params (O.resolve_params (env_types env') ps'))
  res0 : PairBack O Ps P RR (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase (O.resolve (env_types env) u)) (erase (O.resolve (env_types env') u'))
  args : ParamsFwd O Ps P RA env env' ps ps'
  binds : ∀ vs vs' bs, RA vs vs' → bind_all (param_ids ps) vs = .Ok bs → ∃ bs', bind_all (param_ids ps') vs' = .Ok bs'
  res : ∀ vs vs' r r' bs bs', RA vs vs' → RR r r' → bind_all (param_ids ps) vs = .Ok bs →
    bind_all (param_ids ps') vs' = .Ok bs' →
      O.has_type P (.Env (env_types env') (append_env bs' (env_vars env'))) r' u' = true →
        O.has_type Ps (.Env (env_types env) (append_env bs (env_vars env))) r u = true

/-- The values of `f` are of the type of its results where those of `f'` are. -/
theorem pi_typed_back (hO : O.Sound) (hT : O.Answered)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ps ps' : List Param} {u u' : Ty} (hF : PiTysBack O Ps P RA RR env env' ps ps' u u') {f f' : Value}
    (ha : ApplyBack O Ps P RA RR f f') (h : O.pi_has_type P env' f' ps' u' = true) :
    O.DetC QEquiv.SQ (.pi_has_type Ps env f ps u) true := by
  have key : ∀ qa, O.ConsistentC qa → ∀ vs n r bs, bind_all (param_ids ps) vs = .Ok bs →
      apply_with O qa Ps true n f vs = .Ok r →
      (O.have_types Ps (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)) = true →
        O.has_type Ps (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) u)) = true) ∧
      (O.params_have_types Ps env vs ps = true →
        O.has_type Ps (.Env (env_types env) (append_env bs (env_vars env))) r u = true) := by
    intro qa hqa vs n r bs hb e
    have e := hqa.apply_hopeful e
    constructor
    · intro hv
      obtain ⟨vs', hv', hr⟩ := hF.args0.fwd vs hv
      obtain ⟨m, r', e', hR⟩ := ha.hope _ _ hr n r e
      obtain ⟨bs', hb'⟩ := hF.binds _ _ _ hr hb
      exact hF.res0 _ _ hR ((pht_with hO hT h hT.hopeful_consistentC hb' e').1 hv')
    · intro hv
      obtain ⟨vs', hv', hr⟩ := hF.args.fwd vs hv
      obtain ⟨m, r', e', hR⟩ := ha.hope _ _ hr n r e
      obtain ⟨bs', hb'⟩ := hF.binds _ _ _ hr hb
      exact hF.res _ _ _ _ _ _ hr hR hb hb' ((pht_with hO hT h hT.hopeful_consistentC hb' e').2 hv')
  refine hT.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs n r bs
  by_cases hb : bind_all (param_ids ps) vs = .Ok bs
  · by_cases happ : apply_with O qa Ps true n f vs = .Ok r
    · have k := key qa hqa vs n r bs hb happ
      simp only [hb, happ, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true']
      constructor
      · rw [consistent_of_wfc hT (hF.args0.wf vs) hqa]
        cases hv : O.answer (.have_types Ps (.Env [] (env_vars env)) vs
          (erase_params (O.resolve_params (env_types env) ps))) with
        | false => exact .inl rfl
        | true => exact .inr (hqa.2 _ _ (hT.det hO (k.1 hv)))
      · rw [consistent_of_wfc hT (hF.args.wf vs) hqa]
        cases hv : O.answer (.params_have_types Ps env vs ps) with
        | false => exact .inl rfl
        | true => exact .inr (hqa.2 _ _ (hT.det hO (k.2 hv)))
    · simp [happ]
  · simp [hb]

/-- `f` has values where `f'` has to have some, at the arguments of the parameters. -/
theorem pi_total_back (hO : O.Sound) (hT : O.Answered) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ps ps' : List Param} (hA : ParamsFwd O Ps P RA env env' ps ps') {f f' : Value}
    (ha : ApplyBack O Ps P RA RR f f') (h : O.pi_terminates P env' f' ps' = true) :
    O.DetC QEquiv.SQ (.pi_terminates Ps env f ps) true := by
  have hd : O.DetC QEquiv.SQ (.pi_terminates P env' f' ps') true := hT.det hO h
  refine hT.step fun qa hqa => ?_
  have h0 := hd.rhs hT.doubtful_consistentC
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  obtain ⟨_, _, _, _, _, ft'⟩ := P
  cases (hs : ft = ft')
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq] at h0 ⊢
    intro vs
    rw [consistent_of_wfc hT (hA.wf vs) hqa]
    cases hv : O.answer (.params_have_types _ env vs ps) with
    | false => rfl
    | true =>
      obtain ⟨vs', hvs, hr⟩ := hA.fwd vs hv
      have h1 := h0 vs'
      rw [hT.doubtful_consistentC.2 _ _ (hT.det hO (q := .params_have_types _ env' vs' ps') hvs)] at h1
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      obtain ⟨n, r, e⟩ := h1
      obtain ⟨m, r', e'⟩ := ha.doubt _ _ hr n r e
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact ⟨m, r', hqa.apply_doubtful e'⟩

/-- A function that `Ps` admits, with equal results at equal arguments, is of the dependent type that corresponds to one
of which a function of `P` that it relates to is. -/
theorem pi_fn_typed_back (hO : O.Sound) (hT : O.Answered) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ps ps' : List Param} {u u' : Ty} (hF : PiTysBack O Ps P RA RR env env' ps ps' u u') {f f' : Value}
    (ha : ApplyBack O Ps P RA RR f f')
    (hp : ParamsAre O (.Env [] []) (erase_params (O.resolve_params (env_types env) ps)) f)
    (hadm : admitted O Ps (O.resolve (env_types env) (.PiType ps u)) f = true)
    (h1 : O.pi_has_type P env' f' ps' u' = true) (h2 : O.pi_terminates P env' f' ps' = true)
    (hcg : O.congruent Ps f = true) : O.has_type Ps env f (.PiType ps u) = true := by
  cases f with
  | ClosureV ps0 b e =>
    have d1 := pi_typed_back hO hT hF ha h1
    have d2 := pi_total_back hO hT hs hF.args ha h2
    refine hT.detC (.has_type Ps env (.ClosureV ps0 b e) (.PiType ps u)) true (hT.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, hqa.2 _ _ d1, hqa.2 _ _ d2,
      hqa.2 _ _ (hT.det hO (q := .congruent Ps (.ClosureV ps0 b e)) hcg), hadm, Bool.and_true, decide_eq_true_eq]
    simpa only [ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_params] using hp
  | _ => exact hp.elim

end Inox.FnTyping
