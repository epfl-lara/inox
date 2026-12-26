/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ArgLow
public import Inox.Joined.TypedOfTy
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
# Arguments of the erasures of the types of parameters

The link types function values without the refinements and the dependencies of their parameters
(`plainTy`). An argument of the erasure of the type of a parameter is one of the parameter
(`argOf_of_erase`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge
open Inox.Simplified (OfTy)

set_option linter.unusedSectionVars false
variable [FunTyping]

theorem erase_all_eq_map : ∀ Ts : List Ty, erase_all Ts = Ts.map erase
  | [] => rfl
  | T :: Ts => by simp only [erase_all, List.map_cons, erase_all_eq_map Ts]

/-- An argument of the erasure of the type of a parameter is one of the parameter. -/
theorem argOf_of_erase {O : Oracle} {R : InputRead} {x : Value} {T : Ty}
    (h : ArgOf O R x (erase T)) : ArgOf O R x T := by
  have h2 : TCV O R.program (erase T) x := by simpa only [erase_erase] using h.2
  exact ⟨ofTy_of_tcv h2, h2⟩

/-- `argOf_of_erase` of each argument. -/
theorem argOfs_of_erase {O : Oracle} {R : InputRead} :
    ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (ArgOf O R) xs (erase_all Ts) → List.Forall₂ (ArgOf O R) xs Ts
  | [], [], _ => .nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, .cons h hs => .cons (argOf_of_erase h) (argOfs_of_erase hs)

end Inox.Joined
