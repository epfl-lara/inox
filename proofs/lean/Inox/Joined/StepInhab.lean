/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.InhabGen
public import Inox.Joined.Inhabited
import all Inox.Semantics

@[expose] public section

/-!
# The quantifier steps over parameters of function types

`Steps.InhabProg.truthCheckP` knows a value of a function type only where the function returns an
integer, a Boolean or the unit (`Steps.Drop.inertWit`), as the body of a closure of these needs no
admission. So it refuses to drop a parameter of type `Int => String`. Inox drops it, as the type has
values (`hasInstance`).

`ihA` passes the types of `inhabTyP` and those of `Inox.Joined.inhabited`, whose function values
are constant closures `λ xs. $c` that capture a value that assumes nothing. The oracle admits
these where it has no opaque closures (`Oracle.TypingWF.admitsConsts`). So `truthCheckA`, the
drop and prenex checks over `ihA` (`Steps.InhabGen.truthCheckG`), is sound under `O.TypingWF P`
and `O.NoOpaque P` in the environments that bind no types, those of the step contexts
(`CtxH`). Both `certify_sound` (through `Oracle.AdmitsAll.noOpaque`) and `certifyTotal_sound`
(through `Oracle.TypingFull`) give `NoOpaque`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.DropPart
open Inox.Steps.Quant Inox.Steps.Prenex Inox.Steps.InhabGen Inox.TypeSubst

/-- The types that the checks of the quantifier steps know to have values, at a depth of at most
`n`: those of `inhabTyP`, and those of `inhabited`, whose functions are constant. -/
def ihA (cs : List Constructor) (ss : List ADTSort) (n : Nat) (T : Ty) : Bool :=
  Inox.Steps.InhabProg.inhabTyP cs ss [] n T || inhabited false cs ss n T


theorem erase_params_all : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => rfl
  | .Param _ T :: ps => by simp [erase_params, param_types, erase_params_all ps]

theorem admitted_of_erase {O : Oracle} {P : Program} {t t' : Ty} (h : erase t = erase t') (v : Value) :
    admitted O P t v = admitted O P t' v := by
  unfold admitted admissible; rw [h]

theorem ptypes_len_inhab : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_types, ptypes_len_inhab ps]

section
variable {O : Oracle} {P : Program}

/-- A type of `ihA` has a value in every environment that binds no types. -/
theorem ihA_typed (hO : O.Sound) (hTW : O.TypingWF P) (hN : O.NoOpaque P) {n : Nat} {T : Ty}
    (h : ihA (pCs P) (pSs P) n T = true) (E : List Binding) :
    ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true := by
  simp only [ihA, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨v, hv⟩ := Inox.Steps.InhabProg.inhabTyP_det (P := P) hO (by cases P; rfl) (by cases P; rfl)
      n T h (.Env [] E)
    exact ⟨v, hTW.toAnswered.detC_of_det hv⟩
  · obtain ⟨v, -, hv⟩ := inhabited_typed hO hTW.toAnswered (hTW.admitsConsts hN) (pt := false)
      (fun h => by cases h) n T h
    exact ⟨v, hv E⟩

/-- Parameters of types that pass a test, each of which has a value in every environment that binds
no types, have values in these environments. -/
theorem ihVals_of_typed (hA : O.Answered) {ih : Ty → Bool}
    (hT : ∀ T, ih T = true → ∀ E, ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true) :
    IhVals O P [] ih := by
  have key : ∀ ps : List Param, ihPs ih ps = true → ∀ E,
      ∃ vs, O.DetC QEquiv.SQ (.params_have_types P (.Env [] E) vs ps) true := by
    intro ps
    induction ps with
    | nil => exact fun _ _ => ⟨[], hA.step fun _ _ => by simp only [Oracle.rhsWith]⟩
    | cons p ps ihp =>
      obtain ⟨x, T⟩ := p
      intro h E
      simp only [ihPs, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨v, h1⟩ := hT T h.1 E
      obtain ⟨vs, h2⟩ := ihp h.2 (.Binding x v :: E)
      exact ⟨v :: vs, hA.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]⟩
  intro ps h E hE
  obtain ⟨tys, vars⟩ := E
  simp only [env_types] at hE
  subst hE
  obtain ⟨vs, hv⟩ := key ps h vars
  exact ⟨vs, hA.detC _ _ hv⟩


open Classical in
/-- A constant function is of the dependent function types whose results are of a type without
refinements of which its constant is a value that is the same as itself. -/
theorem pi_constV (hO : O.Sound) (hTW : O.Answered) (hC : O.AdmitsConsts P) (ps : List Param)
    {U : Ty} {v : Value} (hU : erase U = U) (hd : declared_type (pSs P) U = true)
    (hv : InhabR O P true U v) (E : List Binding) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] E) (constV (param_types ps) v) (.PiType ps U)) true := by
  obtain ⟨⟨h1, h2⟩, hs, ha⟩ := hv
  set Ts := param_types ps
  have hcg := (constV_congruent hO hTW Ts (hs rfl)).1
  have hcg := hTW.true_detC (.congruent P (constV Ts v)) (by simp [Question.IsExt]) hcg
  have hR : DistinctEv O P := distinctEv_of_respecting hO.toSoundRest hTW.respecting
  have ht := tcad_constV hO hR hC (Ts := Ts) ha (by rw [hU]; exact hd) h1
  have hadmF : admitted O P (.FunctionType Ts U) (constV Ts v) = true :=
    hC.const _ _ _ ha (admissible_of_tcv (by simp only [erase]) ht)
  have hadm : admitted O P (.PiType ps U) (constV Ts v) = true := by
    rw [admitted_of_erase (t' := .FunctionType Ts U) (by simp [erase, erase_params_all, Ts])]
    exact hadmF
  have hf : O.DetC QEquiv.SQ (.pi_has_type P (.Env [] E) (constV Ts v) ps U) true :=
    hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs fuel r bs
      by_cases hap : apply_with O qa P true fuel (constV Ts v) vs = .Ok r
      · obtain rfl := apply_constV hap
        simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hU, hqa.2 _ _ (h2 _),
          Bool.or_true, Bool.and_self]
      · simp [hap]
  have hterm : O.DetC QEquiv.SQ (.pi_terminates P (.Env [] E) (constV Ts v) ps) true :=
    hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith]
      split
      · rfl
      · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        intro vs
        by_cases hl : vs.length = ps.length
        · obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids (constParams Ts)) vs
            (by rw [Inox.Typing.param_ids_length', constParams_length]; simp [Ts, hl, ptypes_len_inhab])
          refine .inr ⟨1, v, ?_⟩
          simp only [constV, apply_with, hbs]
          simp [eval_with, env_vars, bind_all_skip (const_id_free Ts) hbs]
        · exact .inl (hqa.2 _ _ (hTW.detC_of_det (Inox.Typing.params_have_types_len_det vs ps hl)))
  exact hTW.step fun qa hqa => by
    have h3 := hqa.2 _ _ hf
    have h4 := hqa.2 _ _ hterm
    have h5 := hqa.2 _ _ hcg
    simp only [constV] at h3 h4 h5 hadm ⊢
    simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, Inox.Bridge.resolve_params_empty hO,
      Inox.Bridge.resolve_all_empty hO, hadm, param_types_const, erase_params_all, h3, h4, h5,
      Bool.and_self, Ts, decide_true]


/-- Whether a value of the type is found at a depth of at most `n`: one of `ihA`, or tuples, maps,
dependent pairs and data values of sorts without invariants, with or without an equality of their
own, whose parts are, or a constant dependent function of a value of `inhabitedR`. -/
def ihC (cs : List Constructor) (ss : List ADTSort) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => ihA cs ss (n + 1) T || match T with
    | .TupleType Ts => Ts.all (ihC cs ss n)
    | .MapType _ V => ihC cs ss n V
    | .SigmaType ps U => (ps.all fun | .Param _ F => ihC cs ss n F) && ihC cs ss n U
    | .PiType _ U => Inox.Lowered.tyEq 0 (erase U) U && declared_type ss U &&
      inhabitedR true false cs ss noQe n [] true U
    | .ADTType s args => args.all (closedIn 1000 []) &&
      match lookup_sort ss s with
      | .Ok (.Sort _ tparams none _) => tparams.length == args.length &&
        cs.any fun | .Constructor c _ _ => match lookup_ctor cs c with
          | .Ok (.Constructor _ s' fs) => s' == s && fs.all fun
            | .Param _ F => ihC cs ss n (dsubst (bindS noS (bind_types tparams args [])) F)
          | _ => false
      | _ => false
    | _ => false

/-- Values of the types `Ts`, where each has one in every environment that binds no types. -/
theorem ihVals_list (hTW : O.Answered) {f : Ty → Bool}
    (ih : ∀ T, f T = true → ∀ E, ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true) :
    ∀ Ts : List Ty, Ts.all f = true → ∀ E, ∃ vs, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs Ts) true
  | [], _, _ => ⟨[], hTW.step fun _ _ => by simp only [Oracle.rhsWith]⟩
  | T :: Ts, h, E => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, h1⟩ := ih T h.1 E
    obtain ⟨vs, h2⟩ := ihVals_list hTW ih Ts h.2 E
    exact ⟨v :: vs, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]⟩

/-- Values of a dependent pair, where each type has one in every environment that binds no types. -/
theorem ihVals_sigma (hTW : O.Answered) {f : Ty → Bool}
    (ih : ∀ T, f T = true → ∀ E, ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true) (U : Ty)
    (hU : f U = true) : ∀ ps : List Param, (ps.all fun | .Param _ F => f F) = true →
      ∀ E, ∃ vs, O.DetC QEquiv.SQ (.sigma_has_type P (.Env [] E) vs ps U) true
  | [], _, E => by
    obtain ⟨v, h1⟩ := ih U hU E
    exact ⟨[v], hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1]⟩
  | .Param x F :: ps, h, E => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, h1⟩ := ih F h.1 E
    obtain ⟨vs, h2⟩ := ihVals_sigma hTW ih U hU ps h.2 (.Binding x v :: E)
    exact ⟨v :: vs, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]⟩

/-- Values of the fields `fs`, where `tys` binds their type parameters as `σ` does, and each of
their types under `σ` has one in every environment that binds no types. -/
theorem ihVals_fields (hTW : O.Answered) {f : Ty → Bool}
    (ih : ∀ T, f T = true → ∀ E, ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true)
    {σ : Id → Option Ty} {tys : List TypeBinding} (hE : ERc σ tys) :
    ∀ fs : List Param, (fs.all fun | .Param _ F => f (dsubst σ F)) = true →
      ∀ w, ∃ vs, O.DetC QEquiv.SQ (.params_have_types P (.Env tys w) vs fs) true
  | [], _, _ => ⟨[], hTW.step fun _ _ => by simp only [Oracle.rhsWith]⟩
  | .Param x F :: fs, h, w => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, h1⟩ := ih _ h.1 w
    obtain ⟨vs, h2⟩ := ihVals_fields hTW ih hE fs h.2 (.Binding x v :: w)
    have ht : O.DetC QEquiv.SQ (.has_type P (.Env tys w) v F) true :=
      hTW.true_detC _ (by simp [Question.IsExt])
        ((has_type_dsubst hTW hE w v F).trans (hTW.detC _ _ h1))
    exact ⟨v :: vs, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ ht, hqa.2 _ _ h2, Bool.and_self]⟩

open Classical in
/-- A type of `ihC` has a value in every environment that binds no types. -/
theorem ihC_typed (hO : O.Sound) (hTW : O.TypingWF P) (hN : O.NoOpaque P) :
    ∀ (n : Nat) (T : Ty), ihC (pCs P) (pSs P) n T = true → ∀ E,
      ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true
  | 0, _, h, _ => by simp [ihC] at h
  | n + 1, T, h, E => by
    have ih := ihC_typed hO hTW hN n
    have hA : O.Answered := hTW.toAnswered
    have hC : O.AdmitsConsts P := hTW.admitsConsts hN
    unfold ihC at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ihA_typed hO hTW hN h E
    cases T
    case TupleType Ts =>
      dsimp only at h
      obtain ⟨vs, hv⟩ := ihVals_list hA ih Ts h E
      exact ⟨.TupleV vs, hA.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hv]⟩
    case MapType K V =>
      dsimp only at h
      obtain ⟨d, h2⟩ := ih V h E
      refine ⟨.MapV K V [] d, ?_⟩
      have h0 : O.DetC QEquiv.SQ (.map_has_type P (.Env [] E) [] K V) true :=
        hA.step fun _ _ => by simp only [Oracle.rhsWith]
      have hdis : ∃ fuel : Int,
          decide (distinct_values O P fuel (map_keys []) = .Ok true) = true :=
        ⟨0, by simp [map_keys, distinct_values]⟩
      exact hA.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, hqa.2 _ _ h2,
          hqa.2 _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]
    case SigmaType ps U =>
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨vs, hv⟩ := ihVals_sigma hA ih U h.2 ps h.1 E
      exact ⟨.TupleV vs, hA.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hv]⟩
    case «PiType» ps U =>
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := inhabitedR_typed hO hA (fun _ => hC) (pt := false) (fun h => by cases h) noQe_ok n [] true U h.2
      exact ⟨_, pi_constV hO hA hC ps (Inox.Lowered.tyEq_eq _ _ _ h.1.1) h.1.2 hv E⟩
    case ADTType s args =>
      dsimp only at h
      obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, h⟩ := h
      split at h
      · next s0 tparams eq hs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hl, h⟩ := h
        obtain ⟨⟨c, s1, fs1⟩, -, hf⟩ := List.any_eq_true.mp h
        dsimp only at hf
        split at hf
        · next c' s' fs hk =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hf
          obtain ⟨rfl, hf⟩ := hf
          have hE := erc_bind_types erc_nil tparams args
            fun U hU => pair_closed (List.all_eq_true.mp hc U hU)
          obtain ⟨vs, hv⟩ := ihVals_fields hA ih hE fs hf []
          refine ⟨.ADTV c (erase_all args) vs, ?_⟩
          simp only [pCs, pSs] at hk hs
          exact hA.step fun qa hqa => by
            simp only [Oracle.rhsWith, hk, hs, env_types, Inox.Bridge.resolve_all_empty hO,
              hqa.2 _ _ hv, decide_true, Bool.and_self]
        · cases hf
      · cases h
    all_goals simp at h

end

/-- The drop and prenex checks over `ihC`. -/
def truthCheckA (cs : List Constructor) (ss : List ADTSort) (n : Nat) (tot : Bool) (rule : String)
    (Fs : List Simplified.Fact) (t t' : Expr) : Bool :=
  truthCheckG (ihC cs ss n) tot rule Fs t t'

section
variable {O : Oracle} {P : Program}

/-- `truthCheckA` refines in the environments that bind no types. -/
theorem truthCheckA_refines (hO : O.Sound) (hTW : O.TypingWF P) (hN : O.NoOpaque P) {n : Nat}
    {tot : Bool} (htot : tot = true → partialFns P = false) {rule : String}
    {Fs : List Simplified.Fact} {t t' : Expr}
    (h : truthCheckA (pCs P) (pSs P) n tot rule Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = [] →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r :=
  truthCheckG_refines hO (ihVals_of_typed hTW.toAnswered (ihC_typed hO hTW hN n)) htot hTW.toAnswered h

/-! ## What the checks accept -/

/-- `ihA` passes the types of `inhabTyP`. -/
theorem ihA_of_inhabTyP {cs : List Constructor} {ss : List ADTSort} {n : Nat} {T : Ty}
    (h : Inox.Steps.InhabProg.inhabTyP cs ss [] n T = true) : ihA cs ss n T = true := by
  simp [ihA, h]

/-- `ihA` passes a function type whose result has a value that is the same as itself, and has no
refinements: the constant functions of this value. -/
theorem ihA_function {cs : List Constructor} {ss : List ADTSort} {n : Nat} (Ts : List Ty) {U : Ty}
    (he : Inox.Lowered.tyEq 0 (erase U) U = true) (hd : declared_type ss U = true)
    (hU : inhabitedR true false cs ss noQe n [] true U = true) :
    ihA cs ss (n + 1) (.FunctionType Ts U) = true := by
  simp [ihA, inhabited, inhabitedR, he, hd, hU]

/-- The function type of the example of `hasInstance`, `Int => String`, passes `ihA`, where
`inhabTyP` refuses it. -/
example : ihA [] [] 2 (.FunctionType [.IntegerType] .StringType) = true := by
  simp [ihA, inhabited, inhabitedR, erase, declared_type, Inox.Lowered.tyEq, Inox.tyBeq_refl]

/-- `ihC` passes the types of `ihA`. -/
theorem ihC_of_ihA {cs : List Constructor} {ss : List ADTSort} {n : Nat} {T : Ty}
    (h : ihA cs ss (n + 1) T = true) : ihC cs ss (n + 1) T = true := by
  simp [ihC, h]

/-- `ihC` passes a dependent function type whose result has a value that is the same as itself,
and has no refinements. -/
theorem ihC_pi {cs : List Constructor} {ss : List ADTSort} {n : Nat} (ps : List Param) {U : Ty}
    (he : Inox.Lowered.tyEq 0 (erase U) U = true) (hd : declared_type ss U = true)
    (hU : inhabitedR true false cs ss noQe n [] true U = true) :
    ihC cs ss (n + 1) (.PiType ps U) = true := by
  simp [ihC, he, hd, hU]

/-- `ihC` passes a tuple whose parts pass it, as one of `Int => String` and a dependent function. -/
theorem ihC_tuple {cs : List Constructor} {ss : List ADTSort} {n : Nat} {Ts : List Ty}
    (h : Ts.all (ihC cs ss n) = true) : ihC cs ss (n + 1) (.TupleType Ts) = true := by
  simp only [ihC, h, Bool.or_true]

/-- The dependent function type `(x: Int) => String` passes `ihC`, where `inhabTyP` and
`inhabited` refuse it. -/
example : ihC [] [] 2 (.PiType [.Param "x" .IntegerType] .StringType) = true :=
  ihC_pi _ (by simp [erase, Inox.Lowered.tyEq, Inox.tyBeq_refl]) (by simp [declared_type])
    (by simp [inhabitedR])

/-- `truthCheckA` accepts the drop of a parameter of a type of `ihA` that the body doesn't read. -/
theorem truthCheckA_dropSome {cs : List Constructor} {ss : List ADTSort} {n : Nat} (tot : Bool)
    {rule : String} (hr : rule = "drop-variables" ∨ rule = "unused") (Fs : List Simplified.Fact)
    (pre : List Param) (z : Id) (U : Ty) (post : List Param) (b : Expr)
    (hz : occurs_free_params z post = false) (hU : ihC cs ss n U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true) :
    truthCheckA cs ss n tot rule Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b)
      = true := by
  have hrule : (rule == "drop-variables" || rule == "unused") = true := by
    rcases hr with rfl | rfl <;> rfl
  simp [truthCheckA, truthCheckG, hrule, dropSomeG_drop_one _ Fs pre z U post b hz hU hav]

/-- `truthCheckA` accepts the drop of all the parameters of a quantifier, of types of `ihA`, that
its body doesn't read, where functions are total. -/
theorem truthCheckA_drop {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {rule : String} (hr : rule = "drop-variables" ∨ rule = "unused") (Fs : List Simplified.Fact)
    (ps : List Param) (b : Expr) (hread : (avoids (param_ids ps) b || offX (param_ids ps) b) = true)
    (hin : ihPs (ihC cs ss n) ps = true) :
    truthCheckA cs ss n true rule Fs (.Forall ps b) b = true := by
  have hrule : (rule == "drop-variables" || rule == "unused") = true := by
    rcases hr with rfl | rfl <;> rfl
  simp [truthCheckA, truthCheckG, hrule, dropCheckG_accepts _ Fs ps b hread hin]

/-- `truthCheckA` accepts the lift of a quantifier of parameters of types of `ihA` out of a
conjunction under a quantifier, where functions are total. -/
theorem truthCheckA_prenexAnd {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    (Fs : List Simplified.Fact) (x : Id) (T : Ty) (xr : List Param) (pre post : List Expr)
    (zs : List Param) (ys : List Id) (b b' : Expr) (hpre : NoInhabForallG (ihC cs ss n) pre)
    (hin : ihPs (ihC cs ss n) zs = true) (hly : ys.length = zs.length)
    (hsb : Inox.Steps.Prenex.substBody zs ys b = some b')
    (hok : Inox.Steps.Prenex.liftOK x T xr zs ys b b' = true)
    (hpp : (pre ++ post).all (Inox.Steps.Quant.tav ys) = true) :
    truthCheckA cs ss n true "prenex" Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ Inox.Steps.Quant.rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
  simp [truthCheckA, truthCheckG,
    prenexAndG_accepts Fs x T xr pre post zs ys b b' hpre hin hly hsb hok hpp]

/-- `truthCheckA` accepts the lift of a quantifier of parameters of types of `ihA` out of a
conjunction, where functions are total. -/
theorem truthCheckA_prenexBareAnd {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    (Fs : List Simplified.Fact) (pre post : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hne : zs.isEmpty = false) (hpre : NoInhabForallG (ihC cs ss n) pre)
    (hin : ihPs (ihC cs ss n) zs = true) (hly : ys.length = zs.length)
    (hsb : Inox.Steps.Prenex.substBody zs ys b = some b')
    (hrt : Inox.Steps.Prenex.rnTys zs ys = true) (hren : Inox.Steps.Prenex.renStep zs ys b b' = true)
    (hpp : (pre ++ post).all (Inox.Steps.Quant.tav ys) = true) :
    truthCheckA cs ss n true "prenex" Fs (.PropAnd (pre ++ .Forall zs b :: post))
      (.Forall (Inox.Steps.Quant.rn zs ys) (.PropAnd (pre ++ b' :: post))) = true := by
  simp [truthCheckA, truthCheckG,
    prenexBareAndG_accepts Fs pre post zs ys b b' hne hpre hin hly hsb hrt hren hpp]

end

end Inox.Joined
