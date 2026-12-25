/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTyping
import all Inox.Semantics

@[expose] public section


/-!
# Functions of the input are typed where their encodings are

The converse of `Inox/FnTyping.lean`: a function `f` of the program `Ps` is of a type of functions
where a function `f'` of `P` that it relates to is of the type that corresponds to it. The proofs
type closures of the encoded program, which its oracle admits where they relate to functions of
the input that type check.

The functions correspond in both directions (`ApplyBack`): a value of `f` under the most hopeful
answers gives one of `f'` under those of `P`, and a value of `f'` under the most doubtful answers
gives one of `f` under those of `Ps`. That takes that assumptions are determined alike in both
programs (`Inox.AsmConverse.DetEnc`).
-/

namespace Inox.FnTyping
open Inox.Semantics Inox.Joined

variable {O : Oracle} {Ps P : Program}

/-- Values of the types `ts` of `Ps` have values of the types `ts'` of `P` that they relate to. -/
structure FwdAlike (O : Oracle) (Ps P : Program) (R : List Value → List Value → Prop)
    (env env' : Env) (ts ts' : List Ty) : Prop where
  wf : ∀ vs, O.WFC (.have_types Ps env vs ts)
  fwd : ∀ vs, O.have_types Ps env vs ts = true →
    ∃ vs', O.have_types P env' vs' ts' = true ∧ R vs vs'

/-- A value has the type `t` of `Ps` where one that it relates to has the type `t'` of `P`. -/
def PairBack (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) (env env' : Env)
    (t t' : Ty) : Prop :=
  ∀ v v', R v v' → O.has_type P env' v' t' = true → O.has_type Ps env v t = true

/-- The functions `f` of `Ps` and `f'` of `P` have values that relate by `RR` at arguments that
relate by `RA` under the most hopeful answers, and `f` has one under the most doubtful answers where
`f'` does. -/
structure ApplyBack (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (f f' : Value) : Prop where
  hope : ∀ vs vs', RA vs vs' → ∀ n r, apply_with O O.hopeful Ps true n f vs = .Ok r →
    ∃ m r', apply_with O O.hopeful P true m f' vs' = .Ok r' ∧ RR r r'
  doubt : ∀ vs vs', RA vs vs' → ∀ n r', apply_with O O.doubtful P true n f' vs' = .Ok r' →
    ∃ m r, apply_with O O.doubtful Ps true m f vs = .Ok r

/-- What a type of functions asks of its functions, back from a type of `P` to one of `Ps`. -/
structure FnTysBack (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (env env' : Env) (ts ts' : List Ty) (u u' : Ty) : Prop where
  args0 : FwdAlike O Ps P RA (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase_all (O.resolve_all (env_types env) ts)) (erase_all (O.resolve_all (env_types env') ts'))
  res0 : PairBack O Ps P RR (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase (O.resolve (env_types env) u)) (erase (O.resolve (env_types env') u'))
  args : FwdAlike O Ps P RA env env' ts ts'
  res : PairBack O Ps P RR env env' u u'

/-- A question that determination answers is answered `β` by consistent answers where the oracle
answers `β`. -/
theorem consistent_of_wfc (hT : O.Answered) {q : Question} (hw : O.WFC q) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) : qa q = O.answer q := by
  obtain ⟨β, hβ⟩ := hw
  rw [hqa.2 _ _ hβ, hT.detC _ _ hβ]

/-- The values of `f` are of the type of its results where those of `f'` are. -/
theorem function_typed_back (hO : O.Sound) (hT : O.Answered)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTysBack O Ps P RA RR env env' ts ts' u u') {f f' : Value}
    (ha : ApplyBack O Ps P RA RR f f') (h : O.function_has_type P env' f' ts' u' = true) :
    O.DetC QEquiv.SQ (.function_has_type Ps env f ts u) true := by
  have key : ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa Ps true n f vs = .Ok r →
      (O.have_types Ps (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) ts)) = true →
        O.has_type Ps (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) u)) = true) ∧
      (O.have_types Ps env vs ts = true → O.has_type Ps env r u = true) := by
    intro qa hqa vs n r e
    have e := hqa.apply_hopeful e
    constructor
    · intro hv
      obtain ⟨vs', hv', hr⟩ := hF.args0.fwd vs hv
      obtain ⟨m, r', e', hR⟩ := ha.hope _ _ hr n r e
      exact hF.res0 _ _ hR ((fht_with hO hT h hT.hopeful_consistentC e').1 hv')
    · intro hv
      obtain ⟨vs', hv', hr⟩ := hF.args.fwd vs hv
      obtain ⟨m, r', e', hR⟩ := ha.hope _ _ hr n r e
      exact hF.res _ _ hR ((fht_with hO hT h hT.hopeful_consistentC e').2 hv')
  refine hT.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs n r
  by_cases happ : apply_with O qa Ps true n f vs = .Ok r
  · have k := key qa hqa vs n r happ
    simp only [happ, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    constructor
    · rw [consistent_of_wfc hT (hF.args0.wf vs) hqa]
      cases hv : O.answer (.have_types Ps (.Env [] (env_vars env)) vs
        (erase_all (O.resolve_all (env_types env) ts))) with
      | false => exact .inl rfl
      | true => exact .inr (hqa.2 _ _ (hT.det hO (k.1 hv)))
    · rw [consistent_of_wfc hT (hF.args.wf vs) hqa]
      cases hv : O.answer (.have_types Ps env vs ts) with
      | false => exact .inl rfl
      | true => exact .inr (hqa.2 _ _ (hT.det hO (k.2 hv)))
  · simp [happ]

/-- `f` has values where `f'` has to have some. -/
theorem function_total_back (hO : O.Sound) (hT : O.Answered) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} (hA : FwdAlike O Ps P RA env env' ts ts') {f f' : Value}
    (ha : ApplyBack O Ps P RA RR f f') (h : O.function_terminates P env' f' ts' = true) :
    O.DetC QEquiv.SQ (.function_terminates Ps env f ts) true := by
  have hd : O.DetC QEquiv.SQ (.function_terminates P env' f' ts') true := hT.det hO h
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
    cases hv : O.answer (.have_types _ env vs ts) with
    | false => rfl
    | true =>
      obtain ⟨vs', hvs, hr⟩ := hA.fwd vs hv
      have h1 := h0 vs'
      rw [hT.doubtful_consistentC.2 _ _ (hT.det_have_types hO hvs)] at h1
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      obtain ⟨n, r, e⟩ := h1
      obtain ⟨m, r', e'⟩ := ha.doubt _ _ hr n r e
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact ⟨m, r', hqa.apply_doubtful e'⟩

/-- A function that `Ps` admits, with equal results at equal arguments, is of the type that corresponds to one of which a function of `P`
that it relates to is. -/
theorem fn_typed_back (hO : O.Sound) (hT : O.Answered) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTysBack O Ps P RA RR env env' ts ts' u u') {f f' : Value}
    (ha : ApplyBack O Ps P RA RR f f') (hp : ParamsAre O env ts f)
    (hadm : admitted O Ps (O.resolve (env_types env) (.FunctionType ts u)) f = true)
    (h1 : O.function_has_type P env' f' ts' u' = true)
    (h2 : O.function_terminates P env' f' ts' = true)
    (hcg : O.congruent Ps f = true) :
    O.has_type Ps env f (.FunctionType ts u) = true := by
  cases f with
  | ClosureV ps b e =>
    have d1 := function_typed_back hO hT hF ha h1
    have d2 := function_total_back hO hT hs hF.args ha h2
    refine hT.detC (.has_type Ps env (.ClosureV ps b e) (.FunctionType ts u)) true
      (hT.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, hqa.2 _ _ d1, hqa.2 _ _ d2, hqa.2 _ _ (hT.det hO (q := .congruent Ps (.ClosureV ps b e)) hcg), hadm, Bool.and_true,
      decide_eq_true_eq]
    exact hp
  | _ => exact hp.elim

end Inox.FnTyping
