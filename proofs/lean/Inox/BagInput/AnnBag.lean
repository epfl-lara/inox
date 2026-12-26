/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Fit
public import Inox.BagInput.FitBase
public import Inox.BagInput.FitPoly
public import Inox.AnnChecks
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The hooks of `Ann` for the configuration of a coverage

`annHooks_of` gives `AnnHooks` for `K_of C`, at the types without the datatype of the encoder and
without propositions. The hook of bags comes from the check of the bag itself: the rule of typing on
the elements of bags (`bag_elem_type`) gives the kind without functions that `okTy` asks
(`foKind_eq_type`), where the sorts with an equality have no functions in them, and those with a custom
one aren't sorts with type arguments of the coverage (`eqSortsCheck`). `closureFit_nil_of` gives the part of the hook of closures on the signature,
at the type bindings of pure closures, which are empty.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {C : Coverage}

section
variable {ss : List ADTSort} {es : List Id}

mutual
/-- The types with an equality have kinds without functions or propositions. -/
theorem foKind_eq_type (hgen : EqSorts C ss es) : ∀ t : Ty,
    eq_type ss es true t = true →
    foKind (foOf C.sig) (kindOf (K0 C) t) = true
  | .TupleType ts, h => by
    simp only [eq_type] at h; simp only [Encoded.kindOf, foKind]; exact foKinds_eq_types hgen ts h
  | .SetType u, h => by
    simp only [eq_type, Bool.true_and] at h; simp only [Encoded.kindOf, foKind]; exact foKind_eq_type hgen u h
  | .BagType _, _ => by simp [Encoded.kindOf, foKind]
  | .MapType k w, h => by
    simp only [eq_type, Bool.true_and, Bool.and_eq_true] at h
    simp only [Encoded.kindOf, foKind, Bool.and_eq_true]
    exact ⟨foKind_eq_type hgen k h.1, foKind_eq_type hgen w h.2⟩
  | .ADTType s tps, h => by
    simp only [Encoded.kindOf]
    simp only [eq_type, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h
    have hfo : foOf C.sig s = true := hgen.2.1 s (h.imp id fun h => h.1.1)
    cases hg : (K0 C).gen s with
    | false => simpa [foKind] using hfo
    | true =>
      rcases h with h | ⟨-, h⟩
      · have : genOf C s = false := hgen.1 s h
        simp only [K0] at hg
        rw [this] at hg; cases hg
      · simp only [↓reduceIte, foKind, hfo, Bool.true_and, foKinds_append_kinds, foKinds_eq_types hgen tps h]
        exact foKinds_bags _ _ _
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by
    simp only [Encoded.kindOf, K0]; rfl
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [eq_type] at h
theorem foKinds_eq_types (hgen : EqSorts C ss es) : ∀ ts : List Ty,
    eq_types ss es true ts = true →
    foKinds (foOf C.sig) (kindsOf (K0 C) ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [eq_types, Bool.and_eq_true] at h
    simp only [Encoded.kindsOf, foKinds, Bool.and_eq_true]
    exact ⟨foKind_eq_type hgen t h.1, foKinds_eq_types hgen ts h.2⟩
end

end

theorem fnTy_eq_type {sets : Bool} : ∀ {t : Ty}, eq_type ss es sets t = true → fnTy t = false
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h => by simp [eq_type] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ | .TypeParameter _, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _ | .ADTType _ _, _ | .SigmaType _ _, _ => rfl

theorem fnTys_eq_types {sets : Bool} : ∀ {ts : List Ty}, eq_types ss es sets ts = true → ∀ t ∈ ts, fnTy t = false
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [eq_types, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact fnTy_eq_type h.1
    · exact fnTys_eq_types h.2 u hu

mutual
/-- The types of elements of bags have bags whose elements are of `fkTy`. -/
theorem bagsFo_eq_type (hgen : EqSorts C ss es) : ∀ t : Ty, eq_type ss es true t = true → bagsFo C t = true
  | .TupleType ts, h => by simp only [eq_type] at h; simp only [bagsFo]; exact bagsFos_eq_types hgen ts h
  | .SetType u, h => by
    simp only [eq_type, Bool.true_and] at h; simp only [bagsFo]; exact bagsFo_eq_type hgen u h
  | .BagType u, h => by
    simp only [eq_type] at h
    simp only [bagsFo, Bool.and_eq_true]
    exact ⟨by rw [fkTy_erase, fkTy_eq]; exact foKind_eq_type hgen u h, bagsFo_eq_type hgen u h⟩
  | .MapType k w, h => by
    simp only [eq_type, Bool.true_and, Bool.and_eq_true] at h
    simp only [bagsFo, Bool.and_eq_true]
    exact ⟨bagsFo_eq_type hgen k h.1, bagsFo_eq_type hgen w h.2⟩
  | .ADTType s tps, h => by
    simp only [eq_type, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [bagsFo, Bool.or_eq_true, Bool.not_eq_true']
    rcases h with h | ⟨-, h⟩
    · exact .inl (hgen.1 s h)
    · exact .inr (bagsFks_eq_types hgen tps h)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => rfl
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [eq_type] at h
theorem bagsFos_eq_types (hgen : EqSorts C ss es) : ∀ ts : List Ty, eq_types ss es true ts = true → bagsFos C ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [eq_types, Bool.and_eq_true] at h
    simp only [bagsFos, Bool.and_eq_true]
    exact ⟨bagsFo_eq_type hgen t h.1, bagsFos_eq_types hgen ts h.2⟩
theorem bagsFks_eq_types (hgen : EqSorts C ss es) : ∀ ts : List Ty, eq_types ss es true ts = true → bagsFks C ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [eq_types, Bool.and_eq_true] at h
    simp only [bagsFks, Bool.and_eq_true, fkTy_eq]
    exact ⟨⟨foKind_eq_type hgen t h.1, bagsFo_eq_type hgen t h.1⟩, bagsFks_eq_types hgen ts h.2⟩
end

/-- The erased types of the elements of bags are of `okTy`. -/
theorem okTy_eq_type (hgen : EqSorts C ss es) {u : Ty} (hn : noBag C.names u = true)
    (hb : eq_type ss es true u = true) : okTy C (erase u) = true := by
  simp only [okTy, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨noBag_erase _ u hn, by rw [kindOf_erase]; exact foKind_eq_type hgen _ hb⟩,
    bagsFo_erase _ (bagsFo_eq_type hgen _ hb)⟩, .inl hgen.2.2⟩

/-- The hook of bags: the encoder takes the bags that check at a type without its datatype, and
the type of their elements is that of the elements of the index that `K_of C` gives them. -/
theorem bagHook_of (hel : elemsOk C.plain = true) {O : Oracle} {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality}
    {ft : FunctionTypes} {gt : List Inst} {L : List LambdaEntry}
    (hgen : EqSorts C ss (eq_sorts cs ss true)) {u t : Ty} {xs : List BagEntry}
    (hn : noBag C.names u = true)
    (hc : value_checks O (.Program fs cs ss is' eqv ft) gt L (.BagType u) (.BagV t xs) = true) :
    (K_of C).elemOk u = true ∧ erase t = erase (elemsAt C ((K_of C).bag (erase u))) := by
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he, hb⟩, -⟩, -⟩ := hc
  simp only [bag_elem_type] at hb
  have hok : okTy C (erase u) = true := by
    have := okTy_eq_type hgen (noBag_erase _ u hn) hb
    rwa [erase_erase] at this
  refine ⟨hok, ?_⟩
  have h := (elemsAt_bagOf hel (erase u) (erase_erase u) hok).1
  show erase t = erase (elemsAt C (bagOf C (erase u)))
  rw [h, he, erase_erase]

/-- The sorts of the input satisfy `EqSorts`, from `fitBase`. -/
theorem fitBase_eqSorts {R0 : InputRead} (hf : fitBase C R0 = true) :
    EqSorts C R0.sorts (eq_sorts R0.ctors R0.sorts true) := by
  simp only [fitBase, Bool.and_eq_true] at hf
  exact eqSortsCheck_sound hf.2

/-- The part of the hook of a closure without type bindings on the signature, as for pure
closures: the types of elements of `sigOf C` relate the empty bindings to themselves, the
configuration fits the program, and the arguments of compared functions are of `ArgTy`. -/
theorem closureFit_nil_of {R0 : InputRead} (hel : elemsOk C.plain = true)
    {gt : List Inst} (hF : Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt [])
    {O : Oracle} (hO : O.Sound) :
    ∃ Te : Nat → Ty → Prop, TysAt O C.names (sigOf C).quant Te (elemsAt C) [] (encTBs C.names []) ∧
      Fit C.names (sigOf C) Te (K_of C) R0.ctors R0.sorts gt (env_subst O []) ∧
      ∀ ps : List Param, (param_types ps).all (K_of C).paramOk = true →
        (sigOf C).cmpArgs (kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types ps)))) = true →
        ArgTy (sigOf C) C.names (fun i T => T = elemsAt C i) (erase (O.resolve [] (.TupleType (param_types ps))))
          (.tuple (kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types ps))))) :=
  ⟨teOf C, tysAt_nil (C := C) hO C.names fun _ h => h, hF, fun ps hp h =>
    hF.cmp ps hp h O hO _ (elemsAt_erase hel) rfl (KeysK.at keysK_sigOf hO C.names (elemsAt C)) _ _ (tysAt_nil (C := C) hO C.names fun _ h => absurd h Bool.false_ne_true)⟩

end

end Inox.BagInput
