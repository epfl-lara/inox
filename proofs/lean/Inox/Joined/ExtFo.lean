/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTy
public import Inox.Joined.ExtTypes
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
# Types at which extensional equality is the equality of classes

At the types of `toldTy`, the semantics gives the type exactly the values of type-checked closures,
functions of any order included where functions are partial (`has_type_told`). At the types of
`extTy`, whose functions have parameters of such types, two values of type-checked closures are
extensionally equal exactly when they are of one class (`ext_iff_csame`, by `extT_of_extTy`). At those of
`extTo`, extensionally equal values are of one class (`csame_of_ext`, by `extTo_of`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- The semantics gives the types of `toldTy` exactly the values of type-checked closures, in every
environment. -/
theorem has_type_told {T : Ty} (hT : Told P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := by
  rcases toldTy_cases hT with ⟨h, -⟩ | ⟨hP, h⟩
  · exact has_type_fc hO hTW _ T v E (Nat.lt_succ_self _) h
  · exact has_type_knR hO hTW (partFns_iff.1 (hP.resolve_right (by simp))) T h E v

theorem have_types_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) (E : List Binding)
    (xs : List Value) : O.have_types P (.Env [] E) xs Ts = true ↔ TCVL O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW, tcvl_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_told hO hTW (hT T hm) E v

omit [KeepsAdmitted O P] in
/-- The semantics gives the types of `shTy` exactly the values of type-checked closures, also at
maps with keys of finite types, which `toldTy` leaves out. -/
theorem have_types_sh {Ts : List Ty} (hT : ∀ T ∈ Ts, Sh P T) (E : List Binding)
    (xs : List Value) : O.have_types P (.Env [] E) xs Ts = true ↔ TCVL O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW, tcvl_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_sh_tcv hO hTW (hT T hm) E v

theorem argsTold_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) : ArgsTold (.admitted O P) O P Ts :=
  have_types_told hO hTW hT []

omit hO hTW in
theorem told_erase {T : Ty} (h : Told P T) : erase T = T := toldTy_erase h

omit [KeepsAdmitted O P] in
/-- The types of `extTyOf` are those of `ext_iff_csame`, if the semantics gives those of `toldTy`
exactly the values that the classes speak of. -/
theorem extT_of_told [ByResults] {lo : List Ty} {part on : Bool} (h : ∀ T, toldTy lo part on (pCs P) (pSs P) T = true →
    ∀ v, O.has_type P (.Env [] []) v T = true ↔ CVal O P T v)
    {T : Ty} (hT : extTyOf lo part on (pCs P) (pSs P) T = true) : ExtT O P T :=
  byResults_rec (M := ExtT O P) .fo .tuple (fun hTs hU => .fn (fun xs => by
    rw [Inox.Lowered.have_types_iff hO hTW, vals_iff_forall₂]
    exact forall₂_congr_mem fun v _ T hm => h T (hTs T hm) v) hU) .adt hT

/-- Where the classes go by results, the semantics gives the types of `toldTy` exactly the values that
are the same as themselves as functions, in every environment. -/
def ResTold [ByResults] (O : Oracle) (P : Program) : Prop :=
  ∀ T, toldTy ByResults.looses true true (pCs P) (pSs P) T = true → ∀ E v,
    O.has_type P (.Env [] E) v T = true ↔ CVal O P T v

/-- The semantics gives the types of `ToldR` exactly the values that the classes speak of. -/
theorem has_type_toldR [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty} (hT : ToldR P T)
    (E : List Binding) (v : Value) : O.has_type P (.Env [] E) v T = true ↔ CVal O P T v := by
  by_cases on : ByResults.on
  · refine hR on T ?_ E v
    have ht := toldTy_tight (part := partFns P) (by simpa only [ToldR, on] using hT)
    rcases toldTy_cases hT with ⟨h, hk⟩ | ⟨-, h⟩
    · simp [toldTy, h, hk, ht]
    · rw [on] at h
      simp [toldTy, h, ht]
  · refine (has_type_told hO hTW (by simpa [Told, ToldR, toldTy, on] using hT) E v).trans
      ⟨fun h => ⟨h, fun on' => (on on').elim⟩, And.left⟩

/-- The types of `extTy` are those of `ext_iff_csame`. -/
theorem extT_of_extTy [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty}
    (h : extTy P T = true) : ExtT O P T :=
  extT_of_told hO hTW (fun _ hT v => has_type_toldR hO hTW hR hT [] v) h

omit hO hTW [KeepsAdmitted O P] in
/-- The types of `byResultsTo` are those of `ResT`. -/
theorem resT_of_to {A : List Ty → Prop} {arg : Ty → Bool} (hA : ∀ Ts : List Ty, (∀ T ∈ Ts, arg T = true) → A Ts) {T : Ty}
    (h : byResultsTo arg (pCs P) (pSs P) T = true) : ResT A P T := by
  simp only [byResultsTo, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hT, h⟩ := h
  generalize madeFamily (pCs P) (pSs P) 16 [T] = Gs at hT h
  refine ⟨fun T => resFo (pCs P) (pSs P) T = true ∨ T ∈ Gs, fun T hT => ?_, .inr (mem_of_any_tyBeq hT)⟩
  have fo : resFo (pCs P) (pSs P) T = true → ResF A P (fun T => resFo (pCs P) (pSs P) T = true ∨ T ∈ Gs) T :=
    fun h => by
      simp only [resFo, Bool.and_eq_true] at h
      exact .fo h.1 (.of_foKeys h.2)
  rcases hT with hT | hT
  · exact fo hT
  have h := h T hT
  simp only [madeIn, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨hp, h⟩
  · exact fo h
  replace hp := fun F hF => (hp F hF).imp_right mem_of_any_tyBeq
  split at h
  · exact .fn (hA _ (by simpa using h)) (hp _ (by simp [madeOf]))
  · exact .tuple hp
  · exact .adt (by simpa using h) fun hc hF => hp _ (mem_fieldTysOf hc hF)
  · cases h

/-- The types of `extTo` are those of `csame_of_ext`. -/
theorem extTo_of [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty} (h : extTo P T = true) : ExtTo O P T :=
  resT_of_to (fun Ts hTs xs => by
    rw [Inox.Lowered.have_types_iff hO hTW, vals_iff_forall₂]
    exact forall₂_congr_mem fun v _ T hm => has_type_toldR hO hTW hR (hTs T hm) [] v) h

omit hO hTW in
theorem toldR_erase [ByResults] {T : Ty} (h : ToldR P T) : erase T = T := toldTy_erase h

theorem argsVal_toldR [ByResults] (hR : ByResults.on → ResTold O P) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, ToldR P T) : ArgsVal O P Ts := fun xs => by
  rw [Inox.Lowered.have_types_iff hO hTW, vals_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_toldR hO hTW hR (hT T hm) [] v

end Inox.Joined
