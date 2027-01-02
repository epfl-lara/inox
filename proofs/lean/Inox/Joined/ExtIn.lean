/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtFo
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.PerKnown
public import Inox.Joined.OpenTyping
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
# Types of function values whose values of one class are extensionally equal

At the types of `extIn`, whose functions have parameters of types that Inox gives only values of
type-checked closures (`inTy`), two values of one class are extensionally equal.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-! ## The types whose values of one class are extensionally equal -/

/-- Where functions are partial and the classes go by results, types whose values, as Inox types them, are values of
type-checked closures (`has_type_knR`), which are the same as themselves as functions though function values needn't
terminate (`selfResTy`). -/
def looseTold [ByResults] (P : Program) (T : Ty) : Bool :=
  ByResults.on && partFns P && knR false (pCs P) (pSs P) T && tyBeq (erase T) T &&
    selfResTy ByResults.looses (pCs P) (pSs P) true T

/-- Types whose values, as Inox types them, are values of type-checked closures: those of `toldTy`, and
types without refinements of `HasTyOk`, such as types of functions, where functions are total too. Where
the classes go by results, only the former, whose values are the same as themselves as functions, and where
functions are partial the types whose values are so though they needn't terminate (`looseTold`). -/
def inTy [ByResults] (P : Program) (T : Ty) : Bool :=
  toldTy ByResults.looses (partFns P) ByResults.on (pCs P) (pSs P) T ||
    (!ByResults.on && (hasTyFieldsB P && HasTyOk (pSs P) T && eqCovB P T && tyBeq (erase T) T) || looseTold P T)

/-- As `extTo`, of function types whose parameters are of `inTy`: values of one class at such a type are
extensionally equal. Those that aren't are lowered to distinct integers. -/
def extIn [ByResults] (P : Program) (T : Ty) : Bool := byResults (inTy P) (pCs P) (pSs P) T

omit hO hTW [KeepsAdmitted O P] in
/-- The types of `extIn` don't depend on the interpretations of the program. -/
theorem extIn_interps [ByResults] {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} (T : Ty) :
    extIn (.Program fs cs ss is fe ft) T = extIn (.Program fs cs ss is' fe ft) T := rfl

omit hO hTW [KeepsAdmitted O P] in
theorem looseTold_spec [ByResults] {T : Ty} (h : looseTold P T = true) : ByResults.on = true ∧ partFns P = true ∧
    knR false (pCs P) (pSs P) T = true ∧ erase T = T ∧
      selfResTy ByResults.looses (pCs P) (pSs P) true T = true := by
  simp only [looseTold, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, tyBeq_eq _ _ h.1.2, h.2⟩

omit hO hTW [KeepsAdmitted O P] in
theorem inTy_erase [ByResults] {T : Ty} (h : inTy P T = true) : erase T = T := by
  simp only [inTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h | h
  · exact toldR_erase h
  · exact tyBeq_eq _ _ h.2.2
  · exact (looseTold_spec h).2.2.2.1

/-- What Inox gives a type of `inTy` is a value that the classes speak of. -/
theorem val_of_inTy [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty} (hT : inTy P T = true)
    {E : List Binding} {v : Value} (h : O.has_type P (.Env [] E) v T = true) : CVal O P T v := by
  have he := inTy_erase hT
  simp only [inTy, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hT
  rcases hT with hT | ⟨off, hT⟩ | hT
  rotate_right
  · obtain ⟨on, hp, hk, hE, hs⟩ := looseTold_spec hT
    have ht := (has_type_knR hO hTW (partFns_iff.1 hp) T hk E v).1 h
    exact ⟨ht, fun _ => (hR on).2 T v hs (perTy_of_knR T hk) hE ht⟩
  · exact (has_type_toldR hO hTW hR hT E v).1 h
  · exact ⟨he ▸ tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hT.1.1.1) hT.1.1.2
      (by rw [he]; exact eqCovB_ok hT.1.2) h, fun on => by
      rw [off] at on; cases on⟩

/-- Every value of a type-checked closure at a type of `looseTold` has it, as Inox types it. -/
theorem has_type_looseTold [ByResults] {T : Ty} (hT : looseTold P T = true) {E : List Binding} {v : Value}
    (h : TCV O P T v) : O.has_type P (.Env [] E) v T = true := by
  obtain ⟨-, hp, hk, -, -⟩ := looseTold_spec hT
  exact (has_type_knR hO hTW (partFns_iff.1 hp) T hk E v).2 h

theorem vals_of_inTy [ByResults] (hR : ByResults.on → ResTold O P) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, inTy P T = true) {E : List Binding}
    {xs : List Value} (h : O.have_types P (.Env [] E) xs Ts = true) : CVals O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW] at h
  rw [vals_iff_forall₂]
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (val_of_inTy hO hTW hR (hT _ (.head _)) h) (ih fun T h => hT T (.tail _ h))

theorem argsIn_of [ByResults] (hR : ByResults.on → ResTold O P) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, inTy P T = true) : ArgsIn O P Ts :=
  fun _ => vals_of_inTy hO hTW hR hT

omit [KeepsAdmitted O P] in
/-- What the semantics gives a type of `inTy` in one environment, it gives it in every other. -/
theorem have_types_inTy [ByResults] {Ts : List Ty} (hT : ∀ T ∈ Ts, inTy P T = true) (E E' : List Binding)
    {xs : List Value} (h : O.have_types P (.Env [] E) xs Ts = true) :
    List.Forall₂ (fun x T => O.has_type P (.Env [] E') x T = true) xs Ts := by
  rw [Inox.Lowered.have_types_iff hO hTW] at h
  induction h with
  | nil => exact .nil
  | @cons v T _ _ h _ ih =>
    refine .cons ?_ (ih fun T h => hT T (.tail _ h))
    have := hTW.respecting _ _ (sq_erased (P := P) (inTy_erase (hT T (.head _))) E' E v)
    simp only [Oracle.answer] at this
    rw [this]; exact h

/-- The types of `extIn` are those of `ext_of_csame`. -/
theorem extIn_of [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty} (h : extIn P T = true) : ExtIn O P T :=
  resT_of_byResults (fun _ => argsIn_of hO hTW hR) h

end Inox.Joined
