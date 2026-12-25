/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Hopeful
public import Inox.ApplyTyping
import all Inox.Semantics

@[expose] public section


/-!
# The typing of functions that relate

Two programs `Ps` and `P`, such as an input and what the encoders make of it, may give functions
that do the same on arguments that relate (`ApplyAlike`). This module shows that where the
function of `Ps` is of a type of functions, that of `P` is of the type that corresponds to it
(`fn_typed`), and that the functions of both types correspond (`fn_alike`) where `P` admits only
functions that relate to a function of the type in `Ps`.

The typing of a type of `P` is determined for every value (`Alike.wf`), as a function that isn't
admitted is of no type. That of `Ps` need not be: its functions may assume propositions that
nothing determines, and then neither are nor aren't of a type. The function of `P` is of its type
only where that of `Ps` is determined to be.
-/

namespace Inox.FnTyping
open Inox.Semantics Inox.Joined

variable {O : Oracle} {Ps P : Program}

/-- The values of the type `t` of `Ps` in the environment `env` correspond to those of the type
`t'` of `P` in `env'`, by the relation `R`. -/
structure Alike (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) (env env' : Env)
    (t t' : Ty) : Prop where
  /-- The typing of `P` is determined. -/
  wf : ∀ v', O.WFC (.has_type P env' v' t')
  /-- A value has the type where one that it relates to has. -/
  pair : ∀ v v', R v v' → O.has_type Ps env v t = true → O.has_type P env' v' t' = true
  /-- A value of the type has an equivalent one that relates to some value. -/
  fwd : ∀ v, O.has_type Ps env v t = true → ∃ w v', equiv_value v w = true ∧ R w v'
  back : ∀ v', O.has_type P env' v' t' = true → ∃ v, O.has_type Ps env v t = true ∧ R v v'

/-- A value of `P` is of the type `t'` where a value of the type `t` of `Ps` relates to it. -/
structure PairAlike (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) (env env' : Env)
    (t t' : Ty) : Prop where
  pair : ∀ v v', R v v' → O.has_type Ps env v t = true → O.has_type P env' v' t' = true

/-- Values of the types `ts'` of `P` have values of the types `ts` of `Ps` that relate to them. -/
structure BackAlike (O : Oracle) (Ps P : Program) (R : List Value → List Value → Prop)
    (env env' : Env) (ts ts' : List Ty) : Prop where
  wf : ∀ vs', O.WFC (.have_types P env' vs' ts')
  back : ∀ vs', O.have_types P env' vs' ts' = true →
    ∃ vs, O.have_types Ps env vs ts = true ∧ R vs vs'

/-- The functions `f` of `Ps` and `f'` of `P` have values that relate by `RR` at arguments that
relate by `RA`. A value of `f'` under some answers is one of `f` under the most hopeful ones, as an
evaluation that gives a value only reads assumptions that hold. A value of `f` that doesn't depend
on the answers is one of `f'` under any. -/
structure ApplyAlike (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (f f' : Value) : Prop where
  fwd : ∀ vs vs', RA vs vs' → ∀ n r, apply_with O O.doubtful Ps true n f vs = .Ok r →
    ∀ qa, O.ConsistentC qa → ∃ m r', apply_with O qa P true m f' vs' = .Ok r' ∧ RR r r'
  back : ∀ vs vs', RA vs vs' → ∀ qa, O.ConsistentC qa → ∀ n r',
    apply_with O qa P true n f' vs' = .Ok r' →
      ∃ m r, apply_with O O.hopeful Ps true m f vs = .Ok r ∧ RR r r'

/-- Both programs have total functions, or both partial ones. -/
def SameFns : Program → Program → Prop
  | .Program _ _ _ _ _ ft, .Program _ _ _ _ _ ft' => ft = ft'

/-- What a type of functions asks of its functions, of a type of `Ps` and one of `P`: the values of
the types without their refinements, and those of the types themselves, correspond. -/
structure FnTys (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (env env' : Env) (ts ts' : List Ty) (u u' : Ty) : Prop where
  args0 : BackAlike O Ps P RA (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase_all (O.resolve_all (env_types env) ts)) (erase_all (O.resolve_all (env_types env') ts'))
  res0 : PairAlike O Ps P RR (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase (O.resolve (env_types env) u)) (erase (O.resolve (env_types env') u'))
  args : BackAlike O Ps P RA env env' ts ts'
  res : PairAlike O Ps P RR env env' u u'

/-- The values of `f'` are of the types that those of `f` are of. -/
theorem function_typed (hO : O.Sound) (hT : O.Answered)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTys O Ps P RA RR env env' ts ts' u u') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (h : O.function_has_type Ps env f ts u = true) :
    O.DetC QEquiv.SQ (.function_has_type P env' f' ts' u') true := by
  refine hT.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs' n r'
  by_cases happ : apply_with O qa P true n f' vs' = .Ok r'
  · have ans : ∀ {q : Question}, O.WFC q → qa q = O.answer q := fun ⟨β, h⟩ =>
      (hqa.2 _ _ h).trans (hT.detC _ _ h).symm
    simp only [happ, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    rw [ans (hF.args0.wf vs'), ans (hF.args.wf vs')]
    have key : ∀ {b c : Bool}, (b = true → c = true) → b = false ∨ c = true := by
      intro b c h
      cases b
      · exact .inl rfl
      · exact .inr (h rfl)
    refine ⟨key fun hv => ?_, key fun hv => ?_⟩
    · obtain ⟨vs, hvs, hr⟩ := hF.args0.back vs' hv
      obtain ⟨m, r, e, hR⟩ := ha.back _ _ hr qa hqa _ _ happ
      exact hqa.2 _ _ <| hT.det hO <| hF.res0.pair _ _ hR ((fht_with hO hT h hT.hopeful_consistentC e).1 hvs)
    · obtain ⟨vs, hvs, hr⟩ := hF.args.back vs' hv
      obtain ⟨m, r, e, hR⟩ := ha.back _ _ hr qa hqa _ _ happ
      exact hqa.2 _ _ <| hT.det hO <| hF.res.pair _ _ hR ((fht_with hO hT h hT.hopeful_consistentC e).2 hvs)
  · simp [happ]

/-- `f'` has values where `f` has to have some. -/
theorem function_total (hO : O.Sound) (hT : O.Answered)
    (hs : SameFns Ps P) {RA : List Value → List Value → Prop} {RR : Value → Value → Prop}
    {env env' : Env} {ts ts' : List Ty} (hA : BackAlike O Ps P RA env env' ts ts') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (h : O.function_terminates Ps env f ts = true) :
    O.DetC QEquiv.SQ (.function_terminates P env' f' ts') true := by
  have hd : O.DetC QEquiv.SQ (.function_terminates Ps env f ts) true := hT.det hO h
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
    cases hv : qa (.have_types (.Program fs cs ss is eq .TotalFunctions) env' vs' ts') with
    | false => rfl
    | true =>
      have hv : O.have_types (.Program fs cs ss is eq .TotalFunctions) env' vs' ts' = true := by
        obtain ⟨β, hβ⟩ := hA.wf vs'
        have := hqa.2 _ _ hβ
        rw [hv] at this
        exact hT.detC _ _ (this ▸ hβ)
      obtain ⟨vs, hvs, hr⟩ := hA.back vs' hv
      have h1 := h0 vs
      rw [hT.doubtful_consistentC.2 _ _ (hT.det_have_types hO hvs)] at h1
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      obtain ⟨n, r, e⟩ := h1
      obtain ⟨m, r', e', _⟩ := ha.fwd _ _ hr n r e qa hqa
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact ⟨m, r', e'⟩

/-- The types of the parameters of a closure are those of the arguments of a type of functions. -/
def ParamsAre (O : Oracle) (env : Env) (ts : List Ty) : Value → Prop
  | .ClosureV ps _ cenv => erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
      erase_all (O.resolve_all (env_types env) ts)
  | _ => False

/-- A function that has equal results at equal arguments (`hcg`) is of the type that corresponds to one of
which a function that it relates to is. -/
theorem fn_typed (hO : O.Sound) (hT : O.Answered) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTys O Ps P RA RR env env' ts ts' u u') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (hp : ParamsAre O env' ts' f')
    (hcg : O.DetC QEquiv.SQ (.congruent P f') true)
    (hadm : admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' = true)
    (h : O.has_type Ps env f (.FunctionType ts u) = true) :
    O.DetC QEquiv.SQ (.has_type P env' f' (.FunctionType ts' u')) true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases f with
  | ClosureV ps b e =>
    cases f' with
    | ClosureV ps' b' e' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := function_typed hO hT hF ha h.1.2
      have h2 := function_total hO hT hs hF.args ha h.2.1.1
      refine hT.step fun qa hqa => ?_
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, hqa.2 _ _ hcg, hadm, Bool.and_true,
        decide_eq_true_eq]
      exact hp
    | _ => exact hp.elim
  | _ => simp at h

/-- A function that is of a type of functions is admitted at it. -/
theorem typed_admitted (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env} {f : Value} {ts : List Ty} {u : Ty}
    (h : O.has_type Q env f (.FunctionType ts u) = true) :
    admitted O Q (O.resolve (env_types env) (.FunctionType ts u)) f = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases f with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true] at h
    exact h.2.2
  | _ => simp at h

/-- The functions of a type of `Ps` and of the type of `P` that corresponds to it correspond, where
`P` admits those that relate to a function of the type of `Ps`, and no others. -/
theorem fn_alike (hO : O.Sound) (hT : O.Answered) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR RF : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTys O Ps P RA RR env env' ts ts' u u')
    (ha : ∀ f f', RF f f' → O.has_type Ps env f (.FunctionType ts u) = true →
      ApplyAlike O Ps P RA RR f f' ∧ ParamsAre O env' ts' f' ∧ O.DetC QEquiv.SQ (.congruent P f') true)
    (hadm : ∀ f f', O.has_type Ps env f (.FunctionType ts u) = true → RF f f' →
      admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' = true)
    (hwf : ∀ f', admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' = true →
      (∃ f, O.has_type Ps env f (.FunctionType ts u) = true ∧ RF f f') ∨
        O.WFC (.has_type P env' f' (.FunctionType ts' u')))
    (hback : ∀ f', O.has_type P env' f' (.FunctionType ts' u') = true →
      ∃ f, O.has_type Ps env f (.FunctionType ts u) = true ∧ RF f f')
    (hfwd : ∀ f, O.has_type Ps env f (.FunctionType ts u) = true →
      ∃ w f', equiv_value f w = true ∧ RF w f') :
    Alike O Ps P RF env env' (.FunctionType ts u) (.FunctionType ts' u') := by
  have typed : ∀ f f', RF f f' → O.has_type Ps env f (.FunctionType ts u) = true →
      O.DetC QEquiv.SQ (.has_type P env' f' (.FunctionType ts' u')) true := fun f f' hr h =>
    fn_typed hO hT hs hF (ha f f' hr h).1 (ha f f' hr h).2.1 (ha f f' hr h).2.2 (hadm f f' h hr) h
  refine ⟨fun f' => ?_, fun f f' hr h => hT.detC _ _ (typed f f' hr h), hfwd, hback⟩
  cases h : admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' with
  | false =>
    exact ⟨_, hT.step fun qa _ => show O.rhsWith qa _ = false by
      cases f' <;> simp only [Oracle.rhsWith, h, Bool.and_false]⟩
  | true =>
    rcases hwf f' h with ⟨f, h1, h2⟩ | h
    · exact ⟨_, typed f f' h2 h1⟩
    · exact h

end Inox.FnTyping
