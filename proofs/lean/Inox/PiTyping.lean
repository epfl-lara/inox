/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTyping
public import Inox.ClosedTyping
public import Inox.Typing
import all Inox.Semantics

@[expose] public section


/-!
# The typing of dependent functions that relate

The dependent types of functions `(x₁ : T₁, …, xₙ : Tₙ) → U`, whose result `U` may mention the parameters,
as `Inox.FnTyping` does for types of functions: where a function of `Ps` is of such a type, one of `P` that
does the same on arguments that relate is of the corresponding type (`pi_fn_typed`), where the values of
the parameters correspond and the results, in the environments that bind the parameters to arguments that
relate, do (`PiTys`).
-/

namespace Inox.FnTyping
open Inox.Semantics Inox.Joined

variable {O : Oracle} {Ps P : Program}

/-- What a dependent type of functions asks of its functions, of a type of `Ps` and one of `P`: the
values of the types of the parameters without their refinements correspond, and so do those of the
results; arguments of the parameters of `P` have arguments of those of `Ps` that relate to them; and the
results that relate are of the result types where those of `Ps` are, in the environments that bind the
parameters to the arguments. -/
structure PiTys (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (env env' : Env) (ps ps' : List Param) (u u' : Ty) : Prop where
  args0 : BackAlike O Ps P RA (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase_params (O.resolve_params (env_types env) ps)) (erase_params (O.resolve_params (env_types env') ps'))
  res0 : PairAlike O Ps P RR (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase (O.resolve (env_types env) u)) (erase (O.resolve (env_types env') u'))
  argsWf : ∀ vs', O.WFC (.params_have_types P env' vs' ps')
  argsBack : ∀ vs', O.params_have_types P env' vs' ps' = true →
    ∃ vs, O.params_have_types Ps env vs ps = true ∧ RA vs vs'
  res : ∀ vs vs' r r' bs', RA vs vs' → RR r r' → bind_all (param_ids ps') vs' = .Ok bs' →
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
      (O.has_type Ps (.Env (env_types env) (append_env bs (env_vars env))) r u = true →
        O.has_type P (.Env (env_types env') (append_env bs' (env_vars env'))) r' u' = true)

/-- The values of `f'` are of the dependent types that those of `f` are of. -/
theorem pi_typed (hO : O.Sound) (hT : O.Answered)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ps ps' : List Param} {u u' : Ty} (hF : PiTys O Ps P RA RR env env' ps ps' u u') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (h : O.pi_has_type Ps env f ps u = true) :
    O.DetC QEquiv.SQ (.pi_has_type P env' f' ps' u') true := by
  refine hT.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs' n r' bs'
  by_cases hb : bind_all (param_ids ps') vs' = .Ok bs'
  · by_cases happ : apply_with O qa P true n f' vs' = .Ok r'
    · have ans : ∀ {q : Question}, O.WFC q → qa q = O.answer q := fun ⟨β, h⟩ =>
        (hqa.2 _ _ h).trans (hT.detC _ _ h).symm
      simp only [hb, happ, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true']
      rw [ans (hF.args0.wf vs'), ans (hF.argsWf vs')]
      have key : ∀ {b c : Bool}, (b = true → c = true) → b = false ∨ c = true := by
        intro b c h
        cases b
        · exact .inl rfl
        · exact .inr (h rfl)
      refine ⟨key fun hv => ?_, key fun hv => ?_⟩
      · obtain ⟨vs, hvs, hr⟩ := hF.args0.back vs' hv
        obtain ⟨m, r, e, hR⟩ := ha.back _ _ hr qa hqa _ _ happ
        obtain ⟨bs, hbs, -⟩ := hF.res vs vs' r r' bs' hr hR hb
        exact hqa.2 _ _ <| hT.det hO <| hF.res0.pair _ _ hR
          ((pht_with hO hT h hT.hopeful_consistentC hbs e).1 hvs)
      · obtain ⟨vs, hvs, hr⟩ := hF.argsBack vs' hv
        obtain ⟨m, r, e, hR⟩ := ha.back _ _ hr qa hqa _ _ happ
        obtain ⟨bs, hbs, imp⟩ := hF.res vs vs' r r' bs' hr hR hb
        exact hqa.2 _ _ <| hT.det hO <| imp ((pht_with hO hT h hT.hopeful_consistentC hbs e).2 hvs)
    · simp [happ]
  · simp [hb]

/-- `f'` has values where `f` has to have some, at the arguments of the parameters. -/
theorem pi_total (hO : O.Sound) (hT : O.Answered)
    (hs : SameFns Ps P) {RA : List Value → List Value → Prop} {RR : Value → Value → Prop}
    {env env' : Env} {ps ps' : List Param}
    (hW : ∀ vs', O.WFC (.params_have_types P env' vs' ps'))
    (hB : ∀ vs', O.params_have_types P env' vs' ps' = true →
      ∃ vs, O.params_have_types Ps env vs ps = true ∧ RA vs vs') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (h : O.pi_terminates Ps env f ps = true) :
    O.DetC QEquiv.SQ (.pi_terminates P env' f' ps') true := by
  have hd : O.DetC QEquiv.SQ (.pi_terminates Ps env f ps) true := hT.det hO h
  refine hT.step fun qa hqa => ?_
  have h0 := hd.rhs hT.doubtful_consistentC
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  obtain ⟨fs, cs, ss, is, eq, ft'⟩ := P
  cases (hs : ft = ft')
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq] at h0 ⊢
    intro vs'
    cases hv : qa (.params_have_types (.Program fs cs ss is eq .TotalFunctions) env' vs' ps') with
    | false => rfl
    | true =>
      have hv : O.params_have_types (.Program fs cs ss is eq .TotalFunctions) env' vs' ps' = true := by
        obtain ⟨β, hβ⟩ := hW vs'
        have := hqa.2 _ _ hβ
        rw [hv] at this
        exact hT.detC _ _ (this ▸ hβ)
      obtain ⟨vs, hvs, hr⟩ := hB vs' hv
      have h1 := h0 vs
      rw [hT.doubtful_consistentC.2 _ _ (hT.det hO (q := .params_have_types _ env vs ps) hvs)] at h1
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      obtain ⟨n, r, e⟩ := h1
      obtain ⟨m, r', e', _⟩ := ha.fwd _ _ hr n r e qa hqa
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact ⟨m, r', e'⟩

/-- A function that has equal results at equal arguments (`hcg`) is of the dependent type that
corresponds to one of which a function that it relates to is. -/
theorem pi_fn_typed (hO : O.Sound) (hT : O.Answered) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ps ps' : List Param} {u u' : Ty} (hF : PiTys O Ps P RA RR env env' ps ps' u u') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f')
    (hp : ParamsAre O (.Env [] []) (erase_params (O.resolve_params (env_types env') ps')) f')
    (hcg : O.DetC QEquiv.SQ (.congruent P f') true)
    (hadm : admitted O P (O.resolve (env_types env') (.PiType ps' u')) f' = true)
    (h : O.has_type Ps env f (.PiType ps u) = true) :
    O.DetC QEquiv.SQ (.has_type P env' f' (.PiType ps' u')) true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases f with
  | ClosureV ps0 b e =>
    cases f' with
    | ClosureV ps1 b' e' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := pi_typed hO hT hF ha h.1.2
      have h2 := pi_total hO hT hs hF.argsWf hF.argsBack ha h.2.1.1
      refine hT.step fun qa hqa => ?_
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, hqa.2 _ _ hcg, hadm, Bool.and_true,
        decide_eq_true_eq]
      simpa only [ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_params] using hp
    | _ => exact hp.elim
  | _ => simp at h

/-- A function of a dependent type is one that the program admits, of parameters of the types without
their refinements, and congruent. -/
theorem pi_parts (hO : O.Sound) (hT : O.Answered) {Q : Program} {vars : List Binding} {f : Value}
    {ps : List Param} {u : Ty} (h : O.has_type Q (.Env [] vars) f (.PiType ps u) = true) :
    ParamsAre O (.Env [] []) (erase_params ps) f ∧ O.pi_has_type Q (.Env [] vars) f ps u = true ∧
      O.pi_terminates Q (.Env [] vars) f ps = true ∧ O.congruent Q f = true ∧
        admitted O Q (.PiType ps u) f = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases f with
  | ClosureV ps0 b e =>
    simp only [Bool.and_eq_true, env_types, Inox.Bridge.resolve_params_empty hO,
      Inox.Bridge.resolve_empty hO] at h
    refine ⟨?_, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩
    simp only [ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_params]
    have e := by classical exact of_decide_eq_true h.1.1
    simpa only [Inox.Bridge.resolve_params_empty hO] using e
  | _ => simp at h

end Inox.FnTyping
