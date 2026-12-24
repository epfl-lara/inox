/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsmTyped
public import Inox.Joined.AdmissibleIff
public import Inox.Joined.KnownTy
public import Inox.Joined.SameData
public import Inox.Joined.TypedTy
public import Inox.Joined.KnownPartial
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
# Inox types the values of type-checked closures

Where the programs' functions are partial, or a type has no function values, Inox gives the values of type-checked closures (`TCV`) of
a type of `typedTy` that type, in every environment (`typed_of_tcv`). They are admissible
(`admissible_of_tcv`), whatever they capture, and the results of their applications are values of
type-checked closures again, of the type of the result. The parameters of the function values may be
of any types whose values the types tell: all but sets, bags and maps, whose types don't tell those
that they are stored with. Where functions are total, a closure has a type only if its applications
terminate.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Simplified (OfTy)

theorem typedTys_mem {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty}, typedTys cs ss Ts = true → ∀ {T : Ty}, T ∈ Ts → typedTy cs ss T = true
  | _ :: _, h, _, hm => by
    simp only [typedTys, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm => exact typedTys_mem h.2 hm

theorem noFuns_mem : ∀ {Ts : List Ty}, noFuns Ts = true → ∀ {T : Ty}, T ∈ Ts → noFun T = true
  | _ :: _, h, _, hm => by
    simp only [noFuns, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm => exact noFuns_mem h.2 hm

theorem erased_mem : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ {T : Ty}, T ∈ Ts → erase T = T
  | _ :: _, h, _, .head _ => by simp only [erase_all, List.cons.injEq] at h; exact h.1
  | _ :: _, h, _, .tail _ hm => by
    simp only [erase_all, List.cons.injEq] at h; exact erased_mem h.2 hm

theorem noFun_elem {T : Ty} (h : elemTy T = true) : noFun T = true := by
  cases T <;> simp_all [elemTy, noFun]

theorem typedTy_elem {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : elemTy T = true)
    (ha : argTyOk0 cs ss T = true) : typedTy cs ss T = true := by
  cases T <;> simp_all [elemTy, typedTy]

section
variable {O : Oracle} {P : Program}

theorem detC_types_of_tcvl (hTW : O.TypingWF P) {env : Env} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, ∀ x, TCV O P T x → O.DetC QEquiv.SQ (.has_type P env x T) true) →
    TCVL O P Ts xs → O.DetC QEquiv.SQ (.have_types P env xs Ts) true
  | [], _, _, h => by cases h; exact hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | T :: Ts, _, ih, h => by
    cases h with
    | cons h hs =>
      have h1 := ih T (.head _) _ h
      have h2 := detC_types_of_tcvl hTW (fun U hU => ih U (.tail _ hU)) hs
      exact hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]

/-- The value of a type-checked closure of a type of function values is of the type as Inox types it,
in every environment of variables, where its applications to values of the types of the parameters
terminate, their results are of the type of the result, and it is congruent and a closure that the
typings need (`Oracle.AdmitNeed`). -/
theorem typed_of_tcv_res (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty}
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts) (hE2 : erase U = U)
    (E : List Binding) {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) (hN : O.AdmitNeed P (.ClosureV ps b e))
    (hr : ∀ qa, O.ConsistentC qa → ∀ vs, TCVL O P Ts vs → (∀ x ∈ vs, O.AdmitNeed P x) → ∀ fuel r,
      apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r →
        O.DetC QEquiv.SQ (.has_type P (.Env [] E) r U) true)
    (hterm : O.DetC QEquiv.SQ (.function_terminates P (.Env [] E) (.ClosureV ps b e) Ts) true)
    (hcg : O.congruent P (.ClosureV ps b e) = true) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] E) (.ClosureV ps b e) (.FunctionType Ts U)) true := by
  have hE : erase (.FunctionType Ts U) = .FunctionType Ts U := by simp only [erase, hE1, hE2]
  have hadm : admissible O P (.FunctionType Ts U) (.ClosureV ps b e) = true :=
    admissible_of_tcv hO.toSoundRest (hE.symm ▸ h)
  have hpe := tcv_params hO.toSoundRest h
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have hmem : ∀ T ∈ Ts, tcvTy ss (tcvSorts cs ss)
      (erase (Intended.resolveT [] T)) = true := fun T hm => by
    rw [QEquiv.resolveT_nil, erased_mem hE1 hm]; exact tcvTys_all.mp hTs T hm
  have hE' : erase_all (Intended.resolveA [] Ts) = Ts := by rw [QEquiv.resolveA_nil, hE1]
  have hV : ∀ vs, openAns O (.have_types _ (.Env [] E) vs Ts) = true →
      TCVL O (.Program fs cs ss is eqs ft) Ts vs := fun vs hv => by
    have := tcvl_of_types hTW (tenv := []) (fun x _ T hm hs =>
      tcv_of_typed hO hTW x [] T E (hmem T hm) (open_type hTW hs)) hv
    rwa [hE'] at this
  have htd : O.DetC QEquiv.SQ (.function_has_type (.Program fs cs ss is eqs ft) (.Env [] E)
      (.ClosureV ps b e) Ts U) true := hTW.step fun qa hqa => by
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
      Inox.Bridge.resolve_empty hO, hE1, hE2]
    by_cases ha : apply_with O qa (.Program fs cs ss is eqs ft) true fuel (.ClosureV ps b e) vs
        = .Ok r
    · have h1 : (!qa (.have_types (.Program fs cs ss is eqs ft) (.Env [] E) vs Ts) ||
          qa (.has_type (.Program fs cs ss is eqs ft) (.Env [] E) r U)) = true := by
        cases hv : qa (.have_types (.Program fs cs ss is eqs ft) (.Env [] E) vs Ts)
        · rfl
        · simp [hqa.2 _ _ (hr qa hqa vs (hV vs (openAns_of hqa hv))
          (admitNeed_of_types hO hTW (fun T hm => by
            have := hmem T hm
            rwa [QEquiv.resolveT_nil] at this)
            (openAns_of hqa hv)) fuel r ha)]
      simp only [h1, Bool.and_self, Bool.or_true]
    · simp [ha]
  have hps : erase_all (O.resolve_all (env_types e) (param_types ps)) =
      erase_all (O.resolve_all [] Ts) := by
    rw [Inox.Bridge.resolve_all_empty hO, hpe, hE1]
  have henv : env_types (.Env [] E) = [] := rfl
  have hadm' : admissible O (.Program fs cs ss is eqs ft) (O.resolve [] (.FunctionType Ts U))
      (.ClosureV ps b e) = true := by rw [Inox.Bridge.resolve_empty hO]; exact hadm
  exact hTW.step fun qa hqa => by
    simp only [Oracle.rhsWith, hTW.admitted _ _ _ _ hN, henv, hadm', hps, hqa.2 _ _ htd,
      hqa.2 _ _ hterm, hqa.2 _ _ (hTW.true_detC (.congruent _ (.ClosureV ps b e))
        (by simp [Question.IsExt]) hcg), decide_true,
      Bool.and_self]

theorem detC_all_of_tcve (hTW : O.TypingWF P) {env : Env} {T : Ty}
    (ih : ∀ x, TCV O P T x → O.DetC QEquiv.SQ (.has_type P env x T) true) : ∀ {xs : List Value},
      TCVE O P T xs → O.DetC QEquiv.SQ (.all_have_type P env xs T) true
  | [], _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | _ :: _, h => by
    cases h with
    | cons h hs =>
      have h1 := ih _ h
      have h2 := detC_all_of_tcve hTW ih hs
      exact hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]

theorem detC_map_of_tcvm (hTW : O.TypingWF P) {env : Env} {K V : Ty}
    (ihK : ∀ x, TCV O P K x → O.DetC QEquiv.SQ (.has_type P env x K) true)
    (ihV : ∀ x, TCV O P V x → O.DetC QEquiv.SQ (.has_type P env x V) true) :
    ∀ {xs : List MapEntry}, TCVM O P K V xs →
      O.DetC QEquiv.SQ (.map_has_type P env xs K V) true
  | [], _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | _ :: _, h => by
    cases h with
    | cons h hv hs =>
      have h1 := ihK _ h
      have h2 := ihV _ hv
      have h3 := detC_map_of_tcvm hTW ihK ihV hs
      exact hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, hqa.2 _ _ h3, Bool.and_self]

/-- The values of type-checked closures of a type of `typedTy` are of the type as Inox types it,
in every environment of variables, where functions are partial or the type has no function
values. -/
theorem typed_of_tcv (hO : O.Sound) (hTW : O.TypingWF P) (T : Ty)
    (hP : Inox.Typing.PartialFns P ∨ noFun T = true)
    (hT : typedTy (pCs P) (pSs P) T = true) (hE : erase T = T) (E : List Binding)
    {v : Value} (h : TCV O P T v) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true := by
  have leaf : (argTyOk0 (pCs P) (pSs P) T || shTy (pSs P) (shSorts (pCs P) (pSs P)) true
      (fun _ => true) T) = true → O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true := fun h1 => by
    rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
    case inr =>
      exact hTW.true_detC _ (by simp [Question.IsExt])
        ((has_type_sh hO hTW hTW _ T v E (Nat.lt_succ_self _) h1).mpr (tcv_valTy h))
    have hv := ofTy_of_tcv (T := T) (hE.symm ▸ h)
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    exact hTW.detC_of_det (det_has_type_arg0 hO hv h1)
  cases T with
  | TupleType Ts =>
    simp only [typedTy] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    cases h with
    | base h => simp [baseV] at h
    | @tuple _ xs h =>
    have ht := detC_types_of_tcvl hTW (env := .Env [] E) (fun T hm x hx =>
      have := List.sizeOf_lt_of_mem hm
      (typed_of_tcv hO hTW T (hP.imp_right fun h => noFuns_mem (by simpa only [noFun] using h) hm)
        (typedTys_mem hT hm) (erased_mem hE hm) E hx)) h
    exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ ht]
  | FunctionType Ts U =>
    replace hP := hP.resolve_right (by simp [noFun])
    simp only [typedTy, Bool.and_eq_true, List.all_eq_true] at hT
    obtain ⟨⟨hTs, hU⟩, hUs⟩ := hT
    have hEr := hE
    simp only [erase, Ty.FunctionType.injEq] at hE
    have hkn : ∀ V, knD (pCs P) (pSs P) V = true → ToldTcv O P V := fun V hV =>
      ⟨has_type_knD hO hTW hP V hV [], open_knD hO hTW V hV⟩
    have hres : ∀ r, TCV O P U r → O.has_type P (.Env [] E) r U = true := by
      intro r hr
      rcases Bool.or_eq_true _ _ ▸ hU with hU | hU
      · exact hTW.detC _ _ (typed_of_tcv hO hTW U (.inl hP) hU hE.2 E hr)
      · cases U with
        | ADTType s tps =>
          simp only [typedData, Bool.and_eq_true, decide_eq_true_eq] at hU
          obtain ⟨⟨⟨hs, har⟩, he⟩, ht⟩ := hU
          refine typed_of_data hO hTW hP hs har he (fun T hT E v hv => ?_) hr E
          have : sizeOf T < sizeOf (Ty.FunctionType Ts (.ADTType s tps)) := by
            have := List.sizeOf_lt_of_mem hT
            simp only [Ty.FunctionType.sizeOf_spec, Ty.ADTType.sizeOf_spec]
            omega
          exact hTW.detC _ _ (typed_of_tcv hO hTW T (.inl hP) (typedTys_mem ht hT)
            (erase_of_erasedB (erasedBs_iff.1 he T hT)) E hv)
        | _ => simp [typedData] at hU
    refine hTW.true_detC _ (by simp [Question.IsExt]) (has_type_fn_of_tcv hO hTW hP h
      (fun qa hqa T hm => sameTy_of hO hTW hqa hkn (hTs T hm).2)
      (fun qa hqa => sameTy_of hO hTW hqa hkn hUs)
      (fun E xs hx => tcvl_of_openTcv hTW (fun T hm => ?_) (fun _ h => h) hx)
      hres hEr)
    rcases Bool.or_eq_true _ _ ▸ (hTs T hm).1 with h1 | h1
    · exact openTcv_tcvTy hO hTW h1 (erased_mem hE.1 hm)
    · exact open_knD hO hTW T h1
  | SetType T =>
    simp only [typedTy, Bool.and_eq_true] at hT
    simp only [erase, Ty.SetType.injEq] at hE
    cases h with
    | base h => simp [baseV] at h
    | @set _ t xs h hok =>
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have ht := detC_all_of_tcve hTW (env := .Env [] E) (fun x hx =>
      typed_of_tcv hO hTW T (.inr (noFun_elem hT.1)) (typedTy_elem hT.1 hT.2) hE E hx) h
    exact hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ ht, env_types, Inox.Bridge.resolve_empty hO, hok.1]
      simpa using ⟨0, distinct_of_prims hO hT.1 _ _ h hok.2⟩
  | MapType K V =>
    simp only [typedTy, Bool.and_eq_true] at hT
    simp only [erase, Ty.MapType.injEq] at hE
    cases h with
    | base h => simp [baseV] at h
    | @map _ _ k t xs d h hd hok =>
    obtain ⟨hok, ht⟩ := hok
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have ihV := fun x (hx : TCV O P V x) => typed_of_tcv hO hTW V
      (hP.imp_right fun h => by simpa only [noFun] using h) hT.2 hE.2 E hx
    have hd' := ihV d hd
    have hm := detC_map_of_tcvm hTW (env := .Env [] E) (fun x hx =>
      typed_of_tcv hO hTW K (.inr (noFun_elem hT.1.1)) (typedTy_elem hT.1.1 hT.1.2) hE.1 E hx) ihV h
    exact hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ hm, hqa.2 _ _ hd', env_types,
        Inox.Bridge.resolve_empty hO, hok.1, ht]
      simpa using ⟨0, distinct_of_prims hO hT.1.1 _ _ (tcve_keys h) hok.2⟩
  | _ =>
    simp only [typedTy] at hT
    exact leaf hT
termination_by sizeOf T

end

/-- The values of type-checked closures of a type of `typedPart` are of the type as Inox types it, in every
environment of variables, where functions are partial. -/
theorem typed_of_typedPart {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    (hP : Inox.Typing.PartialFns P) {T : Ty} (hT : typedPart (pCs P) (pSs P) T = true) (hE : erase T = T)
    (E : List Binding) {v : Value} (h : TCV O P T v) : O.has_type P (.Env [] E) v T = true := by
  rcases Bool.or_eq_true _ _ ▸ hT with hT | hT
  · exact hTW.detC _ _ (typed_of_tcv hO hTW T (.inl hP) hT hE E h)
  · exact (has_type_knR hO hTW hP T hT E v).mpr h

/-- The function values of a type whose erasure is of `typedPart` are of the erasure, as Inox types
them, in every environment, where the functions of the input are partial. -/
theorem has_type_of_funPlain {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {T : Ty} {x : Value} (hP : R.total = false)
    (hT : typedPart R.ctors R.sorts (erase T) = true) (h : FunPlain O R T x) (E : List Binding) :
    O.has_type R.program (.Env [] E) x (erase T) = true :=
  typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hP]) hT
    (erase_erase T) E h.2

end Inox.Joined
