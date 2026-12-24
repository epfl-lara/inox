/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTy
public import Inox.Joined.ExtTypes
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
extensionally equal exactly when they are of one class (`ext_iff_csame`, by `extT_of_extTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- The semantics gives the types of `toldTy` exactly the values of type-checked closures, in every
environment. -/
theorem has_type_told {T : Ty} (hT : Told P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := by
  rcases toldTy_cases hT with h | ⟨hP, h⟩ | ⟨h, -⟩
  · exact (has_type_sh hO hTW hTW _ T v E (Nat.lt_succ_self _) h).trans
      ⟨tcv_of_valTy _ _ _ (Nat.lt_succ_self _) (sh_fo h), tcv_valTy⟩
  · exact has_type_kn hO hTW (partFns_iff.1 hP) T h E v
  · cases h

theorem have_types_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) (E : List Binding)
    (xs : List Value) : O.have_types P (.Env [] E) xs Ts = true ↔ TCVL O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW, tcvl_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_told hO hTW (hT T hm) E v

theorem argsTold_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) : ArgsTold O P Ts :=
  have_types_told hO hTW hT []

omit hO hTW in
theorem told_erase {T : Ty} (h : Told P T) : erase T = T := toldTy_erase h

omit hO hTW in
/-- Where functions are total, the types of `toldTy` are those of `shTy`. -/
theorem told_sh {T : Ty} (h : Told P T) (hP : partFns P = false) : Sh P T := by
  simpa [Told, toldTy, hP] using h

/-- The types of `extTyOf` are those of `ext_iff_csame`, if the semantics gives those of `toldTy`
exactly the values that the classes speak of. -/
theorem extT_of_told [ByResults] {part on : Bool} (h : ∀ T, toldTy part on (pCs P) (pSs P) T = true →
    ∀ v, O.has_type P (.Env [] []) v T = true ↔ CVal O P T v) :
    ∀ {T : Ty}, extTyOf part on (pCs P) (pSs P) T = true → ExtT O P T
  | .FunctionType Ts U, hT => by
    simp only [extTyOf, Bool.and_eq_true, List.all_eq_true] at hT
    refine .fn (fun xs => ?_) (extT_of_told h hT.2)
    rw [Inox.Lowered.have_types_iff hO hTW, vals_iff_forall₂]
    exact forall₂_congr_mem fun v _ T hm => h T (hT.1 T hm) v
  | .TupleType Ts, hT => by
    simp only [extTyOf, extTysOf_iff] at hT
    exact .tuple fun T hm =>
      have := List.sizeOf_lt_of_mem hm
      extT_of_told h (hT T hm)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .fo (by simpa only [extTyOf] using h)

/-- Where the classes go by results, the semantics gives the types of `toldTy` exactly the values that
are the same as themselves as functions, in every environment. -/
def ResTold [ByResults] (O : Oracle) (P : Program) : Prop :=
  ∀ T, toldTy true true (pCs P) (pSs P) T = true → ∀ E v,
    O.has_type P (.Env [] E) v T = true ↔ CVal O P T v

/-- The semantics gives the types of `ToldR` exactly the values that the classes speak of. -/
theorem has_type_toldR [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty} (hT : ToldR P T)
    (E : List Binding) (v : Value) : O.has_type P (.Env [] E) v T = true ↔ CVal O P T v := by
  by_cases on : ByResults.on
  · refine hR on T ?_ E v
    rcases toldTy_cases hT with h | ⟨-, h⟩ | ⟨-, h⟩ <;> simp [toldTy, h]
  · refine (has_type_told hO hTW (by simpa only [Told, ToldR, on] using hT) E v).trans
      ⟨fun h => ⟨h, fun on' => (on on').elim⟩, And.left⟩

/-- The types of `extTy` are those of `ext_iff_csame`. -/
theorem extT_of_extTy [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty}
    (h : extTy P T = true) : ExtT O P T :=
  extT_of_told hO hTW (fun _ hT v => has_type_toldR hO hTW hR hT [] v) h

omit hO hTW in
theorem toldR_erase [ByResults] {T : Ty} (h : ToldR P T) : erase T = T := toldTy_erase h

theorem argsVal_toldR [ByResults] (hR : ByResults.on → ResTold O P) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, ToldR P T) : ArgsVal O P Ts := fun xs => by
  rw [Inox.Lowered.have_types_iff hO hTW, vals_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_toldR hO hTW hR (hT T hm) [] v

end Inox.Joined
