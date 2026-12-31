/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Checks
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.FnResults
public import Inox.Joined.LowTyped
public import Inox.Joined.RichGuard
public import Inox.Joined.ArgLow
public import Inox.Joined.EraseKinds
public import Inox.Bridge.Complete
public import Inox.Joined.ChainLower
public import Inox.Joined.ClassLower
public import Inox.Joined.SameTrV
public import Inox.Joined.ClassClo
public import Inox.Joined.LamTREval
public import Inox.Joined.Read
public import Inox.Joined.DiffInput
public import Inox.Joined.Down
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.InstTyping
public import Inox.Joined.LetVals
public import Inox.Joined.ScopedTyping
public import Inox.Joined.Admissible
public import Inox.Joined.LamInstances
public import Inox.Joined.LamHasType
public import Inox.Joined.FnArgs
public import Inox.Joined.FnTyErase
public import Inox.Joined.FnSorts
public import Inox.Joined.FnClo
public import Inox.Joined.PropCodes
public import Inox.Joined.CollParams
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardFn
public import Inox.Joined.GuardLink
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.QueryGuards
public import Inox.Joined.ForallTyped
public import Inox.Joined.ForallProps
public import Inox.Joined.SetGuard
public import Inox.Joined.ElemGuard
public import Inox.Joined.TupleGuard
public import Inox.Reached.Sound
public import Inox.Rules.TypingFacts
public import Inox.TypedTerms.Linked
public import Inox.TypedTerms.Witnessed
public import Inox.TypedTerms.Compared
public import Inox.TypedTerms.PredLinked
public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Values
public import Inox.TypedTerms.Witness
public import Inox.Joined.FalseSound
public import Inox.Joined.WitVals
public import Inox.Joined.TruthVals
public import Inox.Joined.PiDepSound
public import Inox.Joined.WitFns
public import Inox.Joined.TupleSel
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.ExtKinds
public import Inox.Joined.WitLink
public import Inox.Joined.KindClasses
public import Inox.Joined.LamSim
public import Inox.Joined.LinkCodes
public import Inox.Joined.ParamSyms
import all Inox.FEval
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

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}
variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {K : CMap}
  {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation}
  {extra : List FunDef} {I : Id → Option Id}

mutual
/-- A value of the input of a type of tuples, where the type is lowered to a type of tuples of
Logos, is lowered to a value of that type in the program of Logos, with the representatives `rep` of
its quotients. -/
theorem lower_tup_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M) {rep : Id → List Ty → List Value → List Value}
    (hRs : RepsSmaller rep) (hRT : RepsTyped O (.Program fns cs ss is eqm ft) M rep)
    (hI : InvLowR rep cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ {E' : Env} {T : Ty} {v : Value} {T' : Ty} {w : Value} {u : Value}, OfTy cs ss T v →
      HasNA O (.Program fns cs ss is eqm ft) T u → RepV rep u v →
      tupTyOk D M T T' = true → LowOf cd K v w →
      O.has_type (programWithR D Rf eqs extra fe) E' w T' = true
  | _, _, _, _, w, u, @OfTy.tuple _ _ Ts vs hvs, h, hu, hT, hw => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = Value.TupleV ws ∧ LowOfs cd K vs ws := by
      cases hw with
      | tuple hws => exact ⟨_, rfl, hws⟩
      | other _ ht => exact absurd rfl (ht _)
    obtain ⟨us, rfl, hus⟩ : ∃ us, u = Value.TupleV us ∧ RepVs rep us vs := by
      cases hu with
      | tuple hus => exact ⟨_, rfl, hus⟩
      | leaf h => simp [isLeaf] at h
    up_typing
    simp only [HasNA] at h
    rw [← map_paramTy Ts] at hts h
    exact lower_tups_typed hO hTW hTQ hM hRC hRs hRT hI hvs h hus hts hws
  | _, _, _, _, _, _, .int .., _, _, hT, _ | _, _, _, _, _, _, .bool .., _, _, hT, _ | _, _, _, _, _, _, .real .., _, _, hT, _
  | _, _, _, _, _, _, .bv .., _, _, hT, _ | _, _, _, _, _, _, .tparam .., _, _, hT, _ | _, _, _, _, _, _, .refine .., _, _, hT, _
  | _, _, _, _, _, _, .fn .., _, _, hT, _ | _, _, _, _, _, _, .pi .., _, _, hT, _ | _, _, _, _, _, _, .sigma .., _, _, hT, _ | _, _, _, _, _, _, .set .., _, _, hT, _ | _, _, _, _, _, _, .map .., _, _, hT, _
  | _, _, _, _, _, _, .adt .., _, _, hT, _ | _, _, _, _, _, _, .char .., _, _, hT, _ | _, _, _, _, _, _, .unit, _, _, hT, _ => by
    simp [tupTyOk] at hT
/-- `lower_tup_typed` of each component. -/
theorem lower_tups_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M) {rep : Id → List Ty → List Value → List Value}
    (hRs : RepsSmaller rep) (hRT : RepsTyped O (.Program fns cs ss is eqm ft) M rep)
    (hI : InvLowR rep cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ {E' : Env} {fs : List Param} {vs : List Value} {Ts' : List Ty} {ws : List Value} {us : List Value},
      OfTys cs ss fs vs → HasNAs O (.Program fns cs ss is eqm ft) (fs.map paramTy) us → RepVs rep us vs →
      tupTysOk D M (fs.map paramTy) Ts' = true → LowOfs cd K vs ws →
      O.have_types (programWithR D Rf eqs extra fe) E' ws Ts' = true
  | _, _, _, [], _, _, .nil, _, _, _, .nil => by
    rw [(hTW.so hO).have_types]; twf
  | _, _, _, _ :: _, _, _, .nil, _, _, h, _ => by simp [tupTysOk] at h
  | _, _, _, [], _, _, .cons _ _, _, _, h, _ => by simp [tupTysOk] at h
  | _, _, _, T' :: Ts', _, u :: _, @OfTys.cons _ _ f T _ v _ hv hr, ht, .cons hu hus, h, .cons hw hws => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    up_typing
    simp only [List.map_cons, paramTy, HasNAs] at ht
    simp only [Bool.and_eq_true]
    refine ⟨?_, lower_tups_typed hO hTW hTQ hM hRC hRs hRT hI hr ht.2 hus h.2 hws⟩
    rcases h.1 with (h1 | h1) | ⟨h1a, h1b⟩
    · exact lower_typedR hO hTW hTQ hM hRC hRs hRT hI (sizeOf u + 1) u (by omega)
        (sizeOf (env_types (Env.Env [] [])) + sizeOf T + 1) T T' (.Env [] []) _
        (by omega)
        (hasNA_has (fun Ts hT => by subst hT; simp [fieldTyOk] at h1)
          (by cases T <;> simp [fieldTyOk, isArrow] at h1 ⊢) ht.1)
        (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact h1) _ hu _ hw
    · exact lower_tup_typed hO hTW hTQ hM hRC hRs hRT hI hv ht.1 hu h1 hw
    · obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hv h1a
      obtain rfl := intTy_of h1b
      cases hw with
      | clo U => up_typing; rfl
      | other h => exact absurd rfl (h ps b e)

end

/-- `conv_hasV` in the refined program of Logos. -/
theorem conv_typed {cd : Value → Int} (hO : O.Sound) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (_hM : dataMapOk cs ss K D M = true)
    (_hRC : RefCtors fns cs ss K D Rf I M) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) :
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV cd K v) T' = true := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hc
  · obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup h
    cases he
    cases Ts' <;> simp [tupTysOk] at hts
    up_typing
    simp only [lowerV]
    up_typing
  · next e s x hx _ _ =>
    cases T' <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, hw⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hx
  · next m =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    cases m <;> decide

theorem params_of_have_types (hO : O.Sound) (hTW : O.Answered) :
    ∀ (fs : List (Id × Ty)) (ws : List Value) (E : Env),
      (∀ E, O.have_types P E ws (fs.map Prod.snd) = true) →
      O.params_have_types P E ws (fs.map fun f => .Param f.1 f.2) = true
  | [], [], _, _ => by (rw [(hTW.so hO).params_have_types] <;> (first | twf | rfl))
  | [], _ :: _, E, h => by
    have h := h E
    (rw [(hTW.so hO).have_types] at h <;> try twf); simp at h
  | _ :: _, [], E, h => by
    have h := h E
    (rw [(hTW.so hO).have_types] at h <;> try twf); simp at h
  | (x, t) :: fs, w :: ws, E, h => by
    have h1 := h E
    (rw [(hTW.so hO).have_types] at h1 <;> try twf)
    simp only [List.map_cons, Bool.and_eq_true] at h1
    have hr := params_of_have_types hO hTW fs ws (env_bind E x w) fun E' => by
      have h2 := h E'
      (rw [(hTW.so hO).have_types] at h2 <;> try twf)
      simp only [List.map_cons, Bool.and_eq_true] at h2
      exact h2.2
    have hw' : O.WFC (.params_have_types P E (w :: ws) (.Param x t :: fs.map fun f => .Param f.1 f.2)) :=
      hTW.wfc_params_cons (hTW.wf (q := .has_type P E w t) h1.1)
        (hTW.wf (q := .params_have_types P (env_bind E x w) ws _) hr)
    rw [List.map_cons, (hTW.so hO).params_have_types _ _ _ _ hw']
    simp only [Bool.and_eq_true]
    exact ⟨h1.1, hr⟩

/-- A construction of `c`, whose fields have no refinements, of values of the types of its fields is
typed in the program of Logos. -/
theorem td_has_type (hO : O.Sound) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) {c : Id}
    {d : Data} {i : Nat} {fs' : List (Id × Ty)} (hfc : findCtor D c = some (d, i, fs'))
    (hR : Rf.all (·.1 != c) = true) {ws : List Value}
    (hvt : ∀ E', O.have_types (programWithR D Rf eqs extra fe) E' ws (fs'.map Prod.snd) = true)
    (E : Env) : O.has_type (programWithR D Rf eqs extra fe) E (.ADTV c [] ws) (.ADTType d.name []) =
      true := by
  have hrp : refineParams Rf c fs' = fs'.map fun f => .Param f.1 f.2 := refineParams_plain hR fs'
  refine hTQ.up_has_type hO fun qa hqa => ?_
  simp only [Oracle.rhsWith, programWithR]
  rw [lookup_ctor_ofR Rf hfc]
  simp only
  rw [lookup_sort_of (findCtor_spec hfc).1]
  simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all, bind_types]
  refine hqa (.params_have_types _ _ _ _) ?_
  show O.params_have_types _ _ _ _ = true
  rw [hrp]
  exact params_of_have_types hO hTQ fs' _ _ hvt

/-- A tuple of the input whose type is lowered to the tuple datatype of the constructor `c` is
typed, wrapped by `c`, at that datatype in the program of Logos. -/
theorem td_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M) {rep : Id → List Ty → List Value → List Value}
    (hRs : RepsSmaller rep) (hRT : RepsTyped O (.Program fns cs ss is eqm ft) M rep)
    (hI : InvLowR rep cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    {c : Id} {fs : List Id} {T : Ty} {v u : Value} {T' : Ty} {w : Value} (hv : OfTy cs ss T v)
    (hna : HasNA O (.Program fns cs ss is eqm ft) T u) (hu : RepV rep u v) (hT : tdTyOk D M c T T' = true)
    (hR : Rf.all (·.1 != c) = true) (hw : LowOf cd K v w) (E : Env) :
    O.has_type (programWithR D Rf eqs extra fe) E (tdWrap (some (c, fs)) T w) T' = true := by
  obtain ⟨Ts, s, d, i, fs', rfl, rfl, hfc, hdn, hts⟩ := tdTyOk_spec hT
  cases hv with
  | tuple hvs =>
    obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = Value.TupleV ws ∧ LowOfs cd K _ ws := by
      cases hw with
      | tuple hws => exact ⟨_, rfl, hws⟩
      | other _ ht => exact absurd rfl (ht _)
    obtain ⟨us, rfl, hus⟩ : ∃ us, u = Value.TupleV us ∧ RepVs rep us _ := by
      cases hu with
      | tuple hus => exact ⟨_, rfl, hus⟩
      | leaf h => simp [isLeaf] at h
    simp only [HasNA] at hna
    rw [← map_paramTy Ts] at hts hna
    have hvt := fun E' => lower_tups_typed (E' := E') hO hTW hTQ hM hRC hRs hRT hI hvs hna hus hts hws
    simp only [tdWrap]
    rw [← hdn]
    exact td_has_type hO hTQ hfc hR hvt E
end

/-- A primitive value of the input is lowered to a value of its type in any program. -/
theorem prim_has_type {O : Oracle} (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {P : Program} {E : Env} {T' T : Ty} {v : Value} (h : primEq T' T = true)
    (hv : OfTy cs ss T' v) : O.has_type P E (unsignedOf v) T = true := by
  cases T' <;> cases T <;> simp [primEq] at h
  all_goals cases hv
  all_goals (rw [hO.has_type] <;> try (first | twf | rfl))
  all_goals simp_all [unsignedOf]
  · next n d hq =>
    obtain ⟨q, rfl, rfl⟩ := hq
    refine ⟨by exact_mod_cast q.den_pos, ?_⟩
    have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    rw [ha, gcd_nat]
    exact_mod_cast q.reduced
  · next xs hw => exact Inox.TypedTerms.valid_chars_of hw
  · next w x hw =>
    rw [pow2_eq (by omega)]
    exact hw.2.2

/-- A wrapper of an integer is of its datatype in a program of Logos where it has no
refinements. -/
theorem wrap_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {c s : Id}
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hw : wrapOk D c s = true)
    (hR : Rf.all (·.1 != c) = true) (i : Int) (E : Env) :
    O.has_type (programWithR D Rf eqs extra fe) E (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
  unfold wrapOk at hw
  split at hw
  · next d k f hf =>
    simp only [beq_iff_eq] at hw
    subst hw
    have hn : Rf.find? (fun r => r.1 == c && r.2.1 == f) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp hR x hx
      simp_all
    up_typing
    simp only [programWithR]
    rw [lookup_ctor_ofR Rf hf, lookup_sort_of (findCtor_spec hf).1]
    simp only [refineParams, refineTy, hn, List.map_cons, List.map_nil]
    rw [hTQ.params_cons_up hO hO.int_typed (Oracle.Answered.params_up hTQ hO rfl)]
    simp [hO.resolve_all]
  · cases hw

theorem all_have_type_of {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.has_type P E x t = true) → O.all_have_type P E xs t = true
  | [], _ => by rw [(hTW.so hO).all_have_type]; twf
  | x :: xs, h => by
    up_typing
    simp only [h x (.head _), all_have_type_of hO hTW (fun y hy => h y (.tail _ hy)), Bool.and_self]

theorem map_has_type_of {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es →
      O.has_type P E a t = true ∧ O.has_type P E b u = true) → O.map_has_type P E es t u = true
  | [], _ => by rw [(hTW.so hO).map_has_type]; twf
  | .MapEntry a b :: es, h => by
    up_typing
    simp only [(h a b (.head _)).1, (h a b (.head _)).2,
      map_has_type_of hO hTW (fun a' b' hm => h a' b' (.tail _ hm)), Bool.and_self]

theorem all_have_type_mem {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P E xs t = true → ∀ x ∈ xs, O.has_type P E x t = true
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    (rw [(hTW.so hO).all_have_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_mem hO hTW h.2 x hx

theorem map_has_type_mem {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, O.map_has_type P E es t u = true → ∀ a b,
      MapEntry.MapEntry a b ∈ es → O.has_type P E a t = true ∧ O.has_type P E b u = true
  | [], _, _, _, hm => by cases hm
  | .MapEntry a' b' :: es, h, a, b, hm => by
    (rw [(hTW.so hO).map_has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [MapEntry.MapEntry.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h.1.1, h.1.2⟩
    · exact map_has_type_mem hO hTW h.2 a b hm

/-- Values that `f` takes to values related to them, by a relation that the equality of the
semantics follows, are distinct where these are. -/
theorem distinct_map {O : Oracle} (hO : O.Sound) {Ps P : Program} {Rr : Value → Value → Prop}
    (hq : ElRel O Ps P Rr) (hn : Inox.Lowered.NoClo Rr) (f : Value → Value) {fuel : Int} :
    ∀ {xs : List Value}, (∀ x ∈ xs, Rr x (f x)) → distinct_values O Ps fuel xs = .Ok true →
      distinct_values O P fuel (xs.map f) = .Ok true
  | [], _, _ => by simp only [distinct_values, List.map_nil]
  | x :: xs, h, hd => by
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, Rr y (f y) := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, distinct_values, (hn hx).1, (hn hx).2, Bool.false_eq_true,
      dite_false] at hd ⊢
    rw [without_functions_eq fun y hy => (hn (hr y hy)).1] at hd
    rw [without_functions_eq (xs := xs.map f) fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact (hn (hr z hz)).2]
    split at hd
    · next b hb =>
      rw [hq.contains hO hx (xs := xs) (xs' := xs.map f)
        ⟨fun y hy => ⟨f y, List.mem_map_of_mem hy, hr y hy⟩, fun y hy => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact ⟨z, hz, hr z hz⟩⟩ hb]
      cases b
      · simp only [Bool.false_eq_true, dite_false] at hd ⊢
        exact distinct_map hO hq hn f hr hd
      · simp at hd
    all_goals cases hd

theorem map_keys_map (f g : Value → Value) : ∀ es : List MapEntry,
    map_keys (es.map fun e => .MapEntry (f (entryKey e)) (g (entryVal e))) = (map_keys es).map f
  | [] => rfl
  | .MapEntry a b :: es => by
    simp only [List.map_cons, map_keys]
    rw [map_keys_map f g es]
    rfl

theorem mem_map_keys {x : Value} : ∀ {es : List MapEntry}, x ∈ map_keys es →
    ∃ b, MapEntry.MapEntry x b ∈ es
  | [], h => by simp [map_keys] at h
  | .MapEntry a b :: es, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, .head _⟩
    · obtain ⟨b', hb⟩ := mem_map_keys h
      exact ⟨b', .tail _ hb⟩

section
variable {cd : Ty → Value → Int} {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
  {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds : Insts} {E : Id → Bool}
  {M : List (Ty × Id)} {K : CMap} {P : Program} (hTW : O.TypingWF P)
  (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) {cs : List Constructor} {ss : List ADTSort}
  {fns : List FunDef} {I : Id → Option Id} {Cd : Vals} {C : Codes} {CT : DCodes}
  (hM : dataMapOk cs ss K D M = true) (hRC : RefCtors fns cs ss K D Rf I M)
  (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true)
  (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
  [LowKeys K τs M] (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hDt : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ekTyOk D τ τs M (.ADTType s Us) = true →
    ∀ vars x, OfTy cs ss (.ADTType s Us) x → O.has_type P (.Env [] vars) x (.ADTType s Us) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] [])
        (lowC cs ss cd K τ τs M (.ADTType s Us) x) (lowTy τs M (.ADTType s Us)) = true)
  (hrp : C.Plain)
  (hQ : ∀ {e : LK}, elK E e = true →
    ElRel O P (programWithR D Rf eqs extra fe) fun a b => VH K.kinds Cd K C e a b CT)
  (hNC : ∀ {e : LK}, elK E e = true → Inox.Lowered.NoClo fun a b => VH K.kinds Cd K C e a b CT)
  (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
  (hHC : ∀ {vars : List Binding} {A : Ty} {e : LK} {x : Value}, ekOf τ ds A = some e → OfTy cs ss A x →
    O.has_type P (.Env [] vars) x A = true → HasColls Cd.coll x)
include hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE hHC

mutual
/-- An element of the input of a kind of `ekOf` is of the type of its lowering in the program of
Logos: the elements of a set and the keys of a map are distinct, since the equality of the
semantics compares the elements of the input as it compares what they are lowered to (`hQ`). -/
theorem ek_has_type : ∀ {A : Ty} {e : LK}, ekTyOk D τ τs M A = true → ekOf τ ds A = some e →
    ∀ {vars : List Binding} {x : Value}, OfTy cs ss A x → O.has_type P (.Env [] vars) x A = true →
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowC cs ss cd K τ τs M A x)
      (lowTy τs M A) = true
  | .IntegerType, _, _, _, _, _, hx, _ | .BooleanType, _, _, _, _, _, hx, _ => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    (rw [(hTQ.so hO).has_type] <;> try twf)
    rfl
  | .RealType, _, _, _, _, _, hx, ht | .StringType, _, _, _, _, _, hx, ht => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    (rw [(hTQ.so hO).has_type] <;> try twf)
    exact ht
  | .BVType sg w, _, _, he, _, _, hx, ht => by
    cases sg
    · cases hx
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      (rw [(hTQ.so hO).has_type] <;> try twf)
      exact ht
    · cases hx with
      | bv hb =>
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
      (rw [(hTQ.so hO).has_type] <;> try twf)
      simp
      rw [pow2_eq (by omega)]
      omega
  | .CharType, _, _, _, _, _, hx, _ => by
    have := conv_typed (cd := cd .CharType) hO hTQ hM hRC hx (T' := .BVType false 16) rfl
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .UnitType, _, hok, _, _, _, hx, _ => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    up_typing
    rw [(hTQ.so hO).have_types]; twf
  | .FPType a b, _, hok, _, _, _, hx, _ => by
    have := conv_typed (cd := cd (.FPType a b)) hO hTQ hM hRC hx (T' := .BVType false (a + b))
      (by simpa [ekTyOk, convEq] using hok)
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .RoundingModeType, _, _, _, _, _, hx, _ => by
    have := conv_typed (cd := cd .RoundingModeType) hO hTQ hM hRC hx (T' := .BVType false 3) rfl
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .TypeParameter a, _, hok, _, _, _, hx, _ => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      cases hx with
      | tparam _ i =>
        simp only [lowC, lowerIn, wrapTy, hc, lowTy, hs]
        exact wrap_has_type hO hTQ hok.1.1 (hR a c (Inox.Lowered.mem_of_lookup hc)) i _
    · cases hok
  | .ADTType s Us, _, hok, he, _, _, hx, ht => hDt s Us _ he hok _ _ hx ht
  | .RefinementType z A p, _, hok, he, _, _, hx, ht => by
    simp only [ekTyOk] at hok
    simp only [ekOf] at he
    simp only [lowC, lowTy]
    cases hx with
    | refine hx => exact ek_has_type hok he hx ((Inox.Lowered.has_type_ref hO hTW).mp ht).1
  | .TupleType As, _, hok, he, _, _, hx, ht => by
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [ekOf] at he
    obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | tuple hx =>
    simp only [lowC, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    up_typing
    exact eks_have_types hok.1 hes (forall_of_ofTys hx) ht
  | .SigmaType ps U, _, hok, he, _, _, hx, ht => by
    rw [ekTyOk_sigma] at hok
    rw [ekOf_sigma] at he
    simp only [ekTyOk, Bool.and_eq_true] at hok
    obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨xs, rfl, hs⟩ := (has_type_sigma hO hTW).mp ht
    replace hx := ofTy_sigma_tuple.mp hx
    cases hx with
    | tuple hx =>
    rw [lowC_sigma, lowTy_sigma]
    simp only [lowC, lowTy]
    up_typing
    exact eks_have_typesP ps hok.1 hes (forall_of_ofTys hx) hs
  | .SetType A, _, hok, he, _, _, hx, ht => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [ekTyOk] at hok
    cases hx with
    | @set _ A' xs h =>
      simp only [lowC, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
      simp only [Bool.and_eq_true] at ht ⊢
      refine ⟨by simp [env_types, resolve_empty hO], all_have_type_of hO hTQ fun y hy => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact ek_has_type (A := A) (Bool.and_eq_true_iff.mp hok).1 he' (h z hz) (all_have_type_mem hO hTW ht.2.1 z hz)
      · have h2 := ht.2.2
        simp only [decide_eq_true_eq] at h2 ⊢
        obtain ⟨f, hf⟩ := h2
        exact ⟨f, distinct_map hO (hQ (ekOf_elK hdE he')) (hNC (ekOf_elK hdE he')) _ (fun x hx =>
          ⟨ek_has hD he' (h x hx) (hHC he' (h x hx) (all_have_type_mem hO hTW ht.2.1 x hx)),
            ek_vk hrp hD hE hK he' (rep_self (h x hx))⟩) hf⟩
  | .MapType A B, _, hok, he, _, _, hx, ht => by
    simp only [ekTyOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hA, hB⟩, -⟩ := hok
    simp only [ekOf] at he
    split at he <;> cases he
    next kk ww hka hwb _ =>
    cases hx with
    | @map _ _ A' B' es d h1 h2 hd =>
      simp only [lowC, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
      simp only [Bool.and_eq_true] at ht ⊢
      obtain ⟨_, htd, htm, htk⟩ := ht
      refine ⟨⟨by simp [env_types, resolve_empty hO], by simp [env_types, resolve_empty hO]⟩,
        ek_has_type hB hwb hd htd, map_has_type_of hO hTQ fun a b hm => ?_, ?_⟩
      · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
        cases en with
        | MapEntry a' b' =>
        simp only [entryKey, entryVal, MapEntry.MapEntry.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have := map_has_type_mem hO hTW htm a' b' hab
        exact ⟨ek_has_type hA hka (h1 a' b' hab) this.1, ek_has_type hB hwb (h2 a' b' hab) this.2⟩
      · rw [map_keys_map]
        simp only [decide_eq_true_eq] at htk ⊢
        obtain ⟨f, hf⟩ := htk
        exact ⟨f, distinct_map hO (hQ (ekOf_elK hdE hka)) (hNC (ekOf_elK hdE hka)) _ (fun x hx => by
          obtain ⟨b, hb⟩ := mem_map_keys_iff.mp hx
          exact ⟨ek_has hD hka (h1 x b hb) (hHC hka (h1 x b hb) (map_has_type_mem hO hTW htm x b hb).1),
            ek_vk hrp hD hE hK hka (rep_self (h1 x b hb))⟩) hf⟩
  | .BagType _, _, _, he, _, _, _, _
  | .FunctionType _ _, _, _, he, _, _, _, _ | .PropType, _, _, he, _, _, _, _
  | .PiType _ _, _, _, he, _, _, _, _ => by simp [ekOf] at he
termination_by A => sizeOf A
decreasing_by all_goals sigma_dec
/-- `ek_has_type` position by position. -/
theorem eks_have_types : ∀ {As : List Ty} {es : List LK}, ekTysOk D τ τs M As = true →
    ekOfs τ ds As = some es → ∀ {vars : List Binding} {xs : List Value},
      List.Forall₂ (fun x A => OfTy cs ss A x) xs As →
    O.have_types P (.Env [] vars) xs As = true →
    O.have_types (programWithR D Rf eqs extra fe) (.Env [] []) (lowCs cs ss cd K τ τs M As xs)
      (lowTys τs M As) = true
  | [], _, _, _, _, _, .nil, _ => by
    simp only [lowCs, lowerVs, lowTys]
    rw [(hTQ.so hO).have_types]; twf
  | A :: As, _, hok, he, _, _, .cons hx hr, ht => by
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [ekOfs] at he
    split at he <;> cases he
    next h1 h2 =>
    simp only [lowCs, lowTys]
    (rw [(hTW.so hO).have_types] at ht <;> try twf)
    up_typing
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨ek_has_type hok.1 h1 hx ht.1, eks_have_types hok.2 h2 hr ht.2⟩
termination_by As => sizeOf As
decreasing_by all_goals sigma_dec
/-- `ek_has_type` at each component of a dependent tuple. -/
theorem eks_have_typesP {U : Ty} : ∀ (ps : List Param) {es : List LK},
    ekTysOk D τ τs M (param_types ps ++ [U]) = true → ekOfs τ ds (param_types ps ++ [U]) = some es →
    ∀ {vars : List Binding} {xs : List Value},
      List.Forall₂ (fun x A => OfTy cs ss A x) xs (param_types ps ++ [U]) →
    SigmaTyped O P (.Env [] vars) xs ps U →
    O.have_types (programWithR D Rf eqs extra fe) (.Env [] [])
      (lowCs cs ss cd K τ τs M (param_types ps ++ [U]) xs) (lowTys τs M (param_types ps ++ [U])) = true
  | [], _, hok, he, _, _, .cons hx .nil, ht => by
    simp only [param_types, List.nil_append, ekTysOk, Bool.and_eq_true] at hok
    simp only [param_types, List.nil_append, ekOfs] at he
    split at he <;> cases he
    next h1 _ =>
    simp only [param_types, List.nil_append, lowCs, lowerVs, lowTys]
    up_typing
    simp only [Bool.and_eq_true]
    exact ⟨ek_has_type hok.1 h1 hx ht, by rw [(hTQ.so hO).have_types]; twf⟩
  | .Param x A :: ps, _, hok, he, _, _, .cons hx hr, ht => by
    simp only [param_types, List.cons_append, ekTysOk, Bool.and_eq_true] at hok
    simp only [param_types, List.cons_append, ekOfs] at he
    split at he <;> cases he
    next h1 h2 =>
    simp only [param_types, List.cons_append, lowCs, lowTys]
    up_typing
    simp only [Bool.and_eq_true]
    simp only [SigmaTyped] at ht
    exact ⟨ek_has_type hok.1 h1 hx ht.1, eks_have_typesP ps hok.2 h2 hr ht.2⟩
termination_by ps => sizeOf ps + sizeOf U
decreasing_by all_goals sigma_dec
end

/-- A map of a type of `tabK` is lowered to one of its lowered type in the program of Logos. -/
theorem tab_has_type {A B : Ty} {e : LK} (hok : tabTyOk D τ τs M (.MapType A B) = true)
    (he : tabK τ ds A B = some e) {vars : List Binding} {x : Value}
    (hx : OfTy cs ss (.MapType A B) x) (ht : O.has_type P (.Env [] vars) x (.MapType A B) = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowC cs ss cd K τ τs M (.MapType A B) x)
      (lowTy τs M (.MapType A B)) = true := by
  simp only [tabTyOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hA, hB⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨kk, ww, hka, hwb, -, -⟩ := tabK_spec he
  cases hx with
  | @map _ _ A' B' es d h1 h2 hd =>
    simp only [lowC, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
    simp only [Bool.and_eq_true] at ht ⊢
    obtain ⟨_, htd, htm, htk⟩ := ht
    refine ⟨⟨by simp [env_types, resolve_empty hO], by simp [env_types, resolve_empty hO]⟩,
      ek_has_type hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE hHC hB hwb hd htd, map_has_type_of hO hTQ fun a b hm => ?_, ?_⟩
    · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
      cases en with
      | MapEntry a' b' =>
      simp only [entryKey, entryVal, MapEntry.MapEntry.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have := map_has_type_mem hO hTW htm a' b' hab
      exact ⟨ek_has_type hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE hHC hA hka (h1 a' b' hab) this.1, ek_has_type hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE hHC hB hwb (h2 a' b' hab) this.2⟩
    · rw [map_keys_map]
      simp only [decide_eq_true_eq] at htk ⊢
      obtain ⟨f, hf⟩ := htk
      exact ⟨f, distinct_map hO (hQ (ekOf_elK hdE hka)) (hNC (ekOf_elK hdE hka)) _ (fun x hx => by
        obtain ⟨b, hb⟩ := mem_map_keys_iff.mp hx
        exact ⟨ek_has hD hka (h1 x b hb) (hHC hka (h1 x b hb) (map_has_type_mem hO hTW htm x b hb).1),
          ek_vk hrp hD hE hK hka (rep_self (h1 x b hb))⟩) hf⟩

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query in the program of Logos. -/
theorem sm_has_type {fk : Ty → Option LK} {T' T : Ty} (hT : smTyOk D τ τs ds M T' T = true)
    {vars : List Binding} {v : Value}
    (hv : OfTy cs ss T' v) (ht : O.has_type P (.Env [] vars) v T' = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerQ cs ss cd K τ τs M ds fk T' v) T =
      true := by
  obtain ⟨k, hk, rfl, hok⟩ := smTyOk_spec hT
  simp only [lowerQ, hk, Option.isSome_some, ite_true]
  rcases smKind_cases hk with he | ⟨A, B, rfl, he, ht'⟩
  · rcases hok with ⟨-, hok⟩ | ⟨he', -⟩
    · exact ek_has_type hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE hHC hok he hv ht
    · rw [he] at he'; cases he'
  · rcases hok with ⟨he', -⟩ | ⟨-, hok⟩
    · rw [he] at he'; cases he'
    · exact tab_has_type hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE hHC hok ht' hv ht

end

theorem witV_has_type {O : Oracle} (hO : O.Sound) (hTW : O.TypingWF P) {E : Env} {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type P E v T = true := witV_has hO hTW h

theorem awit_has {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {ek : Ty → Option LK}
    {v : Value} {T : Ty} (h : AWitV O Q ek v T) : ∃ E, O.has_type Q E v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht, -⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · exact ⟨.Env [] [], witV_has_type hO hTW h⟩
  · exact ⟨E, ht⟩
  · exact ⟨_, ht⟩
  · exact ⟨.Env [] [], collV_has_type hO hTW hk⟩
  · exact ⟨_, ht⟩

/-- A witness of a type of function values is of it, in an environment without variables of types. -/
theorem awit_fn_has {O : Oracle} {Q : Program} {cg : Wits} {v : Value} {T : Ty} (hS : FnShape T)
    (hek : cg.ek T = none) (h : AWitV O Q cg.ek v T) :
    ∃ vars, O.has_type Q (.Env [] vars) v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht, -⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨h, -⟩
  · rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [WitV, WitV.WitV0, keptTy] at h
  · rcases hS with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · exact ⟨vars, ht⟩
  · rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases v <;> simp [CollV] at hk
  · rw [hek] at h; cases h

/-- A witness of a type of elements that `cg` gives a kind is of it, in an environment without
variables of types. -/
theorem awit_el {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {cg : Wits} {v : Value}
    {T : Ty} {k : LK} (hk : cg.ek T = some k) (h : AWitV O Q cg.ek v T) :
    ∃ vars, O.has_type Q (.Env [] vars) v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht, hE⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · exact ⟨[], witV_has_type hO hTW h⟩
  · obtain ⟨tys, vars⟩ := E
    cases hE (.inr (by simp [hk]))
    exact ⟨vars, ht⟩
  · exact ⟨_, ht⟩
  · exact ⟨[], collV_has_type hO hTW hk⟩
  · exact ⟨_, ht⟩

/-- A witness of a type of function values is a closure. -/
theorem awit_clo {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {ek : Ty → Option LK}
    {v : Value} {T : Ty} (hs : FnShape T) (h : AWitV O Q ek v T) : ∃ ps b e, v = .ClosureV ps b e := by
  have hcl : ∀ {vars}, O.has_type Q (.Env [] vars) v T = true → ∃ ps b e, v = .ClosureV ps b e := by
    intro vars ht
    cases v with
    | ClosureV ps b e => exact ⟨ps, b, e, rfl⟩
    | _ =>
      exfalso
      rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (rw [(hTW.so hO).has_type] at ht <;> try twf) <;> simp at ht
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [WitV, WitV.WitV0, keptTy] at h
  · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · exact hcl ht
  · exfalso
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases v <;> simp [CollV] at hk
  · exact hcl ht

/-- A witness of a type of function values is a function value of the type. -/
theorem awit_fnTcv {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {ek : Ty → Option LK}
    {v : Value} {T : Ty} (hs : FnShape T)
    (hT : ByResults.on → T = erase T ∧ toldTy ByResults.looses true true R.ctors R.sorts (erase T) = true)
    (h : AWitV O R.program ek v T) : CVal O R.program (erase T) v := by
  have ha : isArrow T = true := by rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have key : ∀ vars, O.has_type R.program (.Env [] vars) v T = true → CVal O R.program (erase T) v :=
    fun vars ht => ⟨(funPlain_of_has_type hO hTW.toAnswered ha ht).2, fun on =>
      (((hR on).told _ (hT on).2 vars v).1 ((hT on).1 ▸ ht)).2 on⟩
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [WitV, WitV.WitV0, keptTy] at h
  · cases ha
  · exact key vars ht
  · exfalso
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases v <;> simp [CollV] at hk
  · exact key vars ht

/-- A witness that `ek` gives no kind, of no tuple, function or collection type, is of its type
in an environment that resolves the type to itself. -/
theorem awit_has_res {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {ek : Ty → Option LK}
    {v : Value} {T : Ty} (h : AWitV O Q ek v T) (hek : ek T = none) (hn : ∀ Ts, T ≠ .TupleType Ts)
    (hf : ¬ FnShape T) (hc : ∀ k, ¬ CollV v T k) :
    ∃ E, O.has_type Q E v T = true ∧ O.resolve (env_types E) T = T := by
  rcases h with h | ⟨s, tps, E, rfl, hcl, ht, -⟩ | ⟨hs, -⟩ | ⟨k, hk⟩ | ⟨hk, -⟩
  · refine ⟨.Env [] [], witV_has_type hO hTW h, ?_⟩
    unfold WitV at h
    split at h
    · exact absurd rfl (hn _)
    · have hk := h.1
      cases T <;> simp [keptTy] at hk <;> simp [hO.resolve]
  · exact ⟨E, ht, adtRes hO hcl⟩
  · exact absurd hs hf
  · exact absurd hk (hc k)
  · rw [hek] at hk; cases hk

/-- The values of the types of `keptTy` are lowered to themselves. -/
theorem witV0_low {cd : Value → Int} {K : CMap} {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : lowerV cd K v = v := by
  obtain ⟨hk, h⟩ := h
  cases T with
  | BVType s w => cases s <;> cases v <;> simp_all [keptTy, lowerV]
  | _ => cases v <;> simp_all [keptTy, lowerV]

theorem witV0s_low {cd : Value → Int} {K : CMap} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : lowerVs cd K vs = vs := by
  induction h with
  | nil => rfl
  | @cons v T _ _ hv _ ih =>
    simp [lowerVs, witV0_low hv, ih]

theorem witV0s_vrs {K : CMap} {C : Codes} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : VRs K C vs vs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (.prim (witV0_prim hv)) ih

theorem witV0s_noClo {vs : List Value} {Ts : List Ty} (h : List.Forall₂ WitV.WitV0 vs Ts) :
    any_contains_function vs = false := by
  induction h with
  | nil => rfl
  | @cons v T _ _ hv _ ih =>
    have : contains_function v = false := by
      have := witV0_prim hv
      cases v <;> simp_all [IsPrim, contains_function]
    simp [any_contains_function, this, ih]

/-- A witness, where the variable of the query of its type `T'` is of the type `T` (`linkCheck`),
is related to its lowering, which is of the type `T`: of a type of `fieldTyOk`, or a value of
`WitV` that it lowers to itself, or a set or a map of primitive values, which is related to it by its
members or its lookups. -/
theorem awit_vh {cd : Ty → Value → Int} {CT : DCodes} {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link} {y : Id} {v : Value}
    {T' T : Ty} {K : CMap} {D : List Data} {Rf : List Refinement} {C : Codes}
    {I : Id → Option Id}
    (hM : dataMapOk R.ctors R.sorts K D L.μ = true) (hRC : RefCtors R.funs R.ctors R.sorts K D Rf I L.μ)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps R.ctors L.μ C) (hw : AWitV O R.program (L.wits R).ek v T')
    (hek : (L.wits R).ek T' = none)
    (hc : (witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T ||
      witFnTyOk (L.wits R) T' T || (witCollOk T' T && adtWitOk R L y)) = true) {w : Value} (hvw : LowOf cd K v w) :
    (VR K C v w ∨ VK K C .any v w CT ∧ ∃ U k, CollV v U k) ∧ HasV D w T ∧
      (fieldTyOk L.μ T' T = true ∨
        (T' = T ∧ ∀ {P : Program}, O.TypingWF P → ∀ E, O.has_type P E w T = true) ∨
        T = .IntegerType ∧ ∃ ps b e, v = .ClosureV ps b e) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | hcl
  rotate_left
  · obtain ⟨hcl, -⟩ := hcl
    simp only [witCollOk, Bool.and_eq_true] at hcl
    obtain ⟨hs, he⟩ := hcl
    cases Inox.Lowered.tyEq_eq _ _ _ he
    obtain ⟨k, hk⟩ : ∃ k, CollV v T' k := by
      rcases hw with hw | ⟨_, _, _, rfl, -⟩ | ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ | hk | ⟨hk, -⟩
      · revert hs; cases T' <;> simp <;> simp [WitV, WitV.WitV0, keptTy] at hw
      · simp at hs
      · simp at hs
      · simp at hs
      · exact hk
      · rw [hek] at hk; cases hk
    have hl := lowOf_noClo (fun _ => 0) hvw (collV_noClo hk)
    subst hl
    obtain ⟨h1, h2, h3⟩ := collV_low (cd := fun _ => 0) (CT := CT) (K := K) (C := C) (D := D) hk
    exact ⟨.inr ⟨collV_any hk h1, _, _, hk⟩, h2, .inr (.inl ⟨rfl, fun hP E => collV_has_type hO hP h3⟩)⟩
  rcases hc with hc | hfn
  rotate_left
  · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hfn
    obtain ⟨hT, k, hk⟩ := hfn
    have hT : T = .IntegerType := by revert hT; cases T <;> simp
    subst hT
    obtain ⟨ps, b, e, rfl⟩ := awit_clo hO hTW (witFnKind_shape hk).1 hw
    cases hvw with
    | clo U =>
      obtain ⟨B, hB, hb⟩ := hC U (.ClosureV ps b e)
      exact ⟨.inl (.code hB hb), by simp [HasV], .inr (.inr ⟨rfl, ps, b, e, rfl⟩)⟩
    | other h => exact absurd rfl (h ps b e)
  rcases hc with (hc | ⟨hft, -⟩) | hc
  · obtain ⟨rfl, hT⟩ := witTyEq_eq hc
    have hw' : WitV v T' := awit_witV (fun U h hA => ((L.wits R).ek_wit U h hA).1) hw hT
    have hw0 := (witV_kept hT).mp hw'
    have hp := witV0_prim hw0
    have hl : w = v := by
      rw [lowOf_noClo (fun _ => 0) hvw (by cases v <;> simp_all [IsPrim, contains_function])]
      exact witV0_low hw0
    subst hl
    exact ⟨.inl (.prim hp), kept_hasV hw0, .inr (.inl ⟨rfl, fun hP _ => witV_has_type hO hP hw'⟩)⟩
  · obtain ⟨E, ht, hres⟩ := awit_has_res hO hTW hw hek (fun Ts h => by subst h; simp [fieldTyOk] at hft)
      (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)
      (fun k hk => by
        rcases collV_cases hk with ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, -, rfl, -⟩ <;>
          simp [fieldTyOk] at hft)
    obtain ⟨h1, h2⟩ := lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hM hRC hC hrep
      (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1) T' T E (by omega) ht
      (by rw [hres]; exact hft) w hvw
    exact ⟨.inl h1, h2, .inl hft⟩
  · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
    have hw' : WitV v (.TupleType Ts) := by
      rcases hw with hw | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩ | ⟨_, h⟩ | ⟨h, -⟩
      · exact hw
      rotate_right
      · rw [hek] at h; cases h
      rotate_right
      · cases v <;> simp [CollV] at h
      all_goals cases h
    obtain ⟨vs, rfl, hw'⟩ := witV_tuple hw'
    have hl : w = .TupleV vs := by
      rw [lowOf_noClo (fun _ => 0) hvw (by simp [contains_function, witV0s_noClo hw'])]
      simp [lowerV, witV0s_low hw']
    subst hl
    exact ⟨.inl (.tuple (witV0s_vrs hw')), tup_hasV hT hf hw', .inr (.inl ⟨rfl, fun hP _ => witV_has_type hO hP hw'⟩)⟩

/-- A value of the kind of a parameter of a primitive type is of that type. -/
theorem ofTy_of_has_scalar {L : Link} {R : InputRead} {Cd : Vals}
    {τ : List (Id × Id)} {ds : Insts} {fg cg : List (Ty × Id)} {T : Ty} {v : Value}
    (hT : basicTy T = true) (h : Has (L.sig R).kinds Cd (paramKind τ ds fg cg T) v) :
    OfTy R.ctors R.sorts T v := by
  have ha : argL [] (L.ins R) τ ds (fun _ => false) T = true := argL_basicTy hT
  have hk : valK τ ds T = valK τ (L.ds R) T := by
    cases T <;> first | (simp [basicTy] at hT; done) | simp only [valK]
  rw [argL_paramKind ha, hk] at h
  replace ha : argL [] (L.ins R) τ (L.ds R) (fun _ => false) T = true := argL_basicTy hT
  exact argL_ofTy (S := []) (dsIn_link L R) (richIn_link L R fun _ h => by cases h) rfl ha h

/-- Values of the kinds of parameters of primitive types are of those types. -/
theorem has_prims {L : Link} {R : InputRead} {Cd : Vals} {τ : List (Id × Id)}
    {ds : Insts} {fg cg : List (Ty × Id)} : ∀ {Ts : List Ty} {vs : List Value},
    Ts.all basicTy = true → Has (L.sig R).kinds Cd (.tuple (Ts.map (paramKind τ ds fg cg))) (.TupleV vs) →
    List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, v :: vs, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 h2 => exact .cons (ofTy_of_has_scalar hT.1 h1) (has_prims hT.2 h2)

/-- A value of a primitive type is an argument of it (`ArgOf`). -/
theorem argOf_scalar {O : Oracle} {R : InputRead} {T : Ty} {v : Value} (hT : basicTy T = true)
    (h : OfTy R.ctors R.sorts T v) : ArgOf O R v T := by
  have hC : HasColls (Dist O R.program) v := by
    cases h
    case adt | tuple | sigma | set | map | refine => simp [basicTy] at hT
    all_goals exact .other (by simp) (by simp) (by simp) (by simp)
  exact ⟨h, (argL_tcva (A' := .admitted O R.program) (P := R.program) (S := []) (A := {}) (τ := [])
    (ds := {}) (fo := fun _ => false) richIn_none rfl (by simp) T (argL_basicTy hT) h hC).1⟩

theorem argOfs_prims {O : Oracle} {R : InputRead} : ∀ {vs : List Value} {Ts : List Ty},
    Ts.all basicTy = true → List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts →
    List.Forall₂ (ArgOf O R) vs Ts
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hT, .cons h hr => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    exact .cons (argOf_scalar hT.1 h) (argOfs_prims hT.2 hr)

/-- What `gfInfo` reads of a function of the input. -/
theorem gfInfo_spec {R : InputRead} {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) :
    (∃ ps pts rt, lookup_fun R.funs f = .Ok (.FunDef f [] ps pts rt
      (.UninterpretedCall u [] (ps.map .Variable))) ∧ ps.Nodup ∧ Ts.length = ps.length) ∧
    (∃ u' T, R.unintTys.find? (·.1 == u) = some (u', [], T) ∧ unintSigTys T = some (Ts, U)) ∧
    Ts.all keptTy = true ∧ keptTy (baseTy U) = true := by
  unfold gfInfo at hi
  split at hi
  · rename_i f0 ps pts rt u0 es hl
    split at hi
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hes⟩, hnd⟩ := hc
      rw [argsAreVars_eq hes] at hl
      split at hi
      · rename_i u' T hfd
        split at hi
        · rename_i Ts' U' hst
          split at hi
          · rename_i hc2
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            simp only [Bool.and_eq_true] at hc2
            exact ⟨⟨ps, pts, rt, hl, hnd, by simpa using hc2.1.1⟩, ⟨u', T, hfd, hst⟩, hc2.1.2, hc2.2⟩
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · cases hi

end Inox.Joined
