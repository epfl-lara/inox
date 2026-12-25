/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvOfTyped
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
# Values that aren't determined not to be of a type

These are values of type-checked closures (`tcv_of_open`), as those that Inox types.
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

theorem mem_erase_all_of : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → erase T ∈ erase_all Ts
  | _ :: _, _, .head _ => by simp only [erase_all]; exact .head _
  | _ :: _, _, .tail _ h => by simp only [erase_all]; exact .tail _ (mem_erase_all_of h)

section
variable [hC : AdmitsCaptured (.admitted O P) O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- A value whose typing isn't determined to be false is of type-checked closures. -/
theorem tcv_of_open {T : Ty} {E : List Binding} {v : Value}
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : openAns O (.has_type P (.Env [] E) v T) = true) : TCV O P (erase T) v := by
  have h := open_type hTW h
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_typed (A := .admitted O (.Program fs cs ss is eqs ft)) hO hTW v [] T E (by rw [QEquiv.resolveT_nil]; exact hT) h
  rwa [QEquiv.resolveT_nil] at this

/-- `tcv_of_open` for the values of several types. -/
theorem tcvl_of_open {Ts : List Ty} {E : List Binding} {vs : List Value}
    (hT : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_all Ts) = true)
    (h : openAns O (.have_types P (.Env [] E) vs Ts) = true) : TCVL O P (erase_all Ts) vs := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcvl_of_types hTW (tenv := []) (fun x _ T hm hs =>
    tcv_of_typed (A := .admitted O (.Program fs cs ss is eqs ft)) hO hTW x [] T E (by
      rw [QEquiv.resolveT_nil]; exact tcvTys_all.mp hT _ (mem_erase_all_of hm)) (open_type hTW hs)) h
  rwa [QEquiv.resolveA_nil] at this

end

end Inox.Joined
