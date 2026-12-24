/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Steps
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The typed terms of constructors without fields

A term of the script whose value every model gives it (`litVal`), a constructor of no fields that
lowers one of a sort of the input without type parameters and without invariant (`nullaryOf`),
holds a value of that sort: `nullaryRefs` gives these terms, and `nullaryRefs_hold` proves it.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

/-- The application of the value `x` of an application of a constructor to the value `y`. -/
def appVal : Option SmtValue → Option SmtValue → Option SmtValue
  | some (.DtCons s d i), some va => match va with
    | .NotValue => none
    | _ => some (.Apply (.DtCons s d i) va)
  | some (.Apply g w), some va => match va with
    | .NotValue => none
    | _ => some (.Apply (.Apply g w) va)
  | _, _ => none

theorem appVal_eval (M : SmtModel) {x y : Option SmtValue} {v : SmtValue}
    (h : appVal x y = some v) :
    ∃ vf va, x = some vf ∧ y = some va ∧ __smtx_model_eval_apply M vf va = v := by
  rcases x with _ | vf <;> rcases y with _ | va
  · simp [appVal] at h
  · simp [appVal] at h
  · cases vf <;> simp [appVal] at h
  · refine ⟨vf, va, rfl, rfl, ?_⟩
    cases vf <;> simp only [appVal, reduceCtorEq] at h <;>
      (cases va <;> simp_all [__smtx_model_eval_apply])

/-- The value of `t`, a term of literals, applications of constructors and selections of fields
of those, which every model gives it. -/
def litVal : SmtTerm → Option SmtValue
  | .Numeral i => some (.Numeral i)
  | .Boolean b => some (.Boolean b)
  | .DtCons s d i => some (.DtCons s d i)
  | .Apply (.DtSel s d i j) t => match litVal t with
    | some v => match __smtx_apply_head_value v with
      | .DtCons s' d' i' =>
        if decide (SmtTerm.DtCons s' d' i' = .DtCons s d i) then
          some (__smtx_apply_arg_nth_value v j (__smtx_dt_num_sels (__smtx_dd_lookup s d) i))
        else none
      | _ => none
    | none => none
  | .Apply f a => appVal (litVal f) (litVal a)
  | _ => none

/-- The value that `litVal` gives is the value of the term in every model. -/
theorem litVal_eval (M : SmtModel) (t : SmtTerm) {v : SmtValue} (h : litVal t = some v) :
    __smtx_model_eval M t = v := by
  unfold litVal at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · next s d i j t0 =>
    split at h
    · next w hw =>
      split at h
      · next s' d' i' hh =>
        split at h
        · next he =>
          cases h
          simp only [decide_eq_true_eq, SmtTerm.DtCons.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          simp only [__smtx_model_eval, litVal_eval M t0 hw, __smtx_model_eval_dt_sel, hh,
            native_veq, native_ite, decide_true, ↓reduceIte]
        · cases h
      · cases h
    · cases h
  · next f a _ =>
    obtain ⟨vf, va, hf, ha, he⟩ := appVal_eval M h
    have hp : Inox.Fresh.plainHead f = true := by
      cases f <;> first | rfl | simp [litVal] at hf
    rw [Inox.Fresh.eval_apply_plain M hp a, litVal_eval M f hf, litVal_eval M a ha, he]
  · cases h
termination_by sizeOf t

/-- The constructor `c'` of Logos lowers a constructor of the sort `sI` of the input of no fields,
the first of its name, and `sI` has no type parameters and no invariant. -/
def nullaryOf (cs : List Constructor) (ss : List ADTSort) (K : CMap) (sI c' : Id) :
    Bool :=
  match (cs.filter fun ct => match ct with
      | .Constructor c s _ => K c [] == some c' && s == sI).head? with
  | some (.Constructor c _ _) => match lookup_ctor cs c, lookup_sort ss sI with
    | .Ok (.Constructor _cn s []), .Ok (.Sort _s0 [] none _eqo) => s == sI
    | _, _ => false
  | none => false

/-- The terms among `ts` that are constructors of no fields, with the sorts of the input that they
are of. -/
def nullaryRefs (D : List Data) (cs : List Constructor) (ss : List ADTSort) (K : CMap)
    (ts : List SmtTerm) : List TRef :=
  ts.flatMap fun t => match litVal t with
    | some (.DtCons s dd i) => match (dataOfSort D s dd).bind fun d => d.ctors[i]? with
      | some (c', _) => match findCtor D c' with
        | some (d', i', fs) =>
          if decide (nm d'.name = s ∧ d'.decl = dd ∧ i' = i) && fs.isEmpty then
            ss.filterMap fun
              | .Sort sI _ _ _ => if nullaryOf cs ss K sI c' then
                  some ⟨[], [], t, .any, .ADTType sI [], .ADTType d'.name []⟩ else none
          else []
        | none => []
      | none => []
    | _ => []

variable [FunTyping] [FunCodes] {O : Oracle}

/-- A constructor that `nullaryOf` accepts lowers a value of the sort, of no fields. -/
theorem typingOf_nullary (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {K : CMap} {C : Codes} {sI c' : Id}
    (hr0 : ∀ c, C.rep c [] [] = []) (h : nullaryOf cs ss K sI c' = true) :
    ∃ c, K c [] = some c' ∧ LTyped O (.Program fns cs ss is fe ft) K C (.Env [] []) .any
      (.ADTType sI []) (.ADTV c [] []) (.ADTV c' [] []) := by
  unfold nullaryOf at h
  split at h
  · next c s0 fs0 hhd =>
    have hmem := List.mem_of_mem_head? hhd
    obtain ⟨-, hK⟩ := List.mem_filter.mp hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hK
    split at h
    · next cn s1 s0 eqo hc hs =>
      simp only [beq_iff_eq] at h
      subst h
      refine ⟨c, hK.1, (has_type_adt hO hTW).mpr ⟨c, [], [], cn, [], s0, [], none, eqo, rfl, hc, hs,
        ?_, trivial, fun f hf => by cases hf⟩, ?_⟩
      · rw [hO.resolve_all]; rfl
      · exact vk_any.mpr (.adt hK.1 (by rw [hr0]; exact .nil))
    · cases h
  · cases h

/-- The terms that `nullaryRefs` gives hold values of the sorts that it gives them. -/
theorem nullaryRefs_hold {D : List Data} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    {ts : List SmtTerm}
    (hr0 : ∀ c, C.rep c [] [] = []) :
    ∀ r ∈ nullaryRefs D cs ss K ts, RefHold D O (.Program fns cs ss is fe ft) K C CT M r := by
  intro r hr
  obtain ⟨t, -, hr⟩ := List.mem_flatMap.mp hr
  split at hr
  · next s dd i hlit =>
    split at hr
    · next c' fs0 hc =>
      split at hr
      · next d' i' fs hfc =>
        split at hr
        · next hok =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
          obtain ⟨⟨hn, hdd, hii⟩, rfl⟩ := hok
          obtain ⟨⟨sI, _, _, _⟩, -, hr⟩ := List.mem_filterMap.mp hr
          simp only at hr
          split at hr
          · next hnul =>
            cases hr
            obtain ⟨cI, hcI, hv⟩ := typingOf_nullary hO hTW (fns := fns) (is := is)
              (fe := fe) (ft := ft) (C := C) hr0 hnul
            refine ⟨[], trivial, .ADTV cI [] [], .ADTV c' [] [], ?_, hasV_adt hfc (by simp), hv,
              vk_any.mpr (.adt hcI (by rw [hr0]; exact .nil))⟩
            show __smtx_model_eval M t = _
            rw [litVal_eval M _ hlit]
            simp only [trV, hfc, trVs]
            rw [hn, hdd, hii]
          · cases hr
        · cases hr
      · cases hr
    · cases hr
  · cases hr

end Inox.TypedTerms
