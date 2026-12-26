/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.KnownTy
public import Inox.Joined.NoAsmTyped
public import Inox.Joined.Read
public import Inox.Joined.SafeNames
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.UnintInstances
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
# The functions of an input that assume nothing

Where functions are total, Inox types a closure only if its application comes to no `PropAssume`
(`Oracle.AdmitNeed`). It types the interpretations of the uninterpreted functions of the input, so these
come to none either (`unint_safe`), and a lambda may call them (`safe_le`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The uninterpreted functions of the input without type parameters, of types whose closures type check. -/
def safeUnints (R : InputRead) : List (Id × Nat) :=
  R.unintTys.filterMap fun
    | (f, [], T) => if tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) then some (f, 0) else none
    | _ => none

/-- The functions and the constructors of the input whose evaluation comes to no `PropAssume`, whatever
the interpretations of its uninterpreted functions are, of their types. -/
def InputRead.safe (R : InputRead) : Safe := safeNamesU (safeUnints R) R.program

variable {O : Oracle}

theorem unint_safe (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    [InterpsOk O R] (hN : ¬(O.AdmitsAll R.program ∨ progPartial R.program = true)) :
    ∀ f ∈ safeUnints R, (safeAll R.program).it f = true := by
  intro g hg
  have hit : R.InterpsTyped O := InterpsOk.typed
  obtain ⟨⟨f, tps, T⟩, hm, hg⟩ := List.mem_filterMap.mp hg
  split at hg
  swap
  · cases hg
  next f' T' he =>
  cases he
  split at hg
  swap
  · cases hg
  next hF =>
  cases hg
  refine safeAll_it fun tps ps pts rt b hi hl => ?_
  obtain rfl := List.length_eq_zero_iff.mp hl
  have ht := (hit.2.2 _ _ _ hm [] ps _ _ b hi rfl).2.1
  simp only [List.zip_nil_left, tyAt_nil] at ht
  have ha := admitNeed_or (admitNeed_of_typed hO hTW _ [] _ []
    (by rw [Inox.QEquiv.resolveT_nil]; exact hF)
    (open_type hTW (openAns_true hTW (by simp [Question.IsExt]) ht))) hN
  simp only [interpClosure, noAsmV, Bool.or_eq_true, Bool.and_eq_true] at ha
  exact ha.elim inert_noAsm (·.1)

/-- Where Inox admits only the closures that assume nothing, those that call the functions of `R.safe`
don't. -/
theorem safe_le (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    [InterpsOk O R] (hN : ¬(O.AdmitsAll R.program ∨ progPartial R.program = true)) :
    R.safe.Le (safeAll R.program) := safeNamesU_le (unint_safe hO hTW hN)

end Inox.Joined
