/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamRen
public import Inox.Joined.Mk
public import Inox.Joined.PropKinds
public import Inox.Joined.FnArgs
import all Inox.FEval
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
# The function values of the query at their kinds

The query has a function value of the input as a closure `mkClo h ps j` of its code `j`, whose
integers differ where the functions `h` or the codes do (`trV_mkClo_ne`), or as the code itself,
as its kind says (`kindVal`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (mkClo fnParams LK)

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}


/-- Closures `mkClo` of distinct functions or codes have distinct integers. -/
theorem trV_mkClo_ne {D : List Data} {h h' : Id} {ps qs : List Param} {j k : Int}
    (hne : ¬(h = h' ∧ j = k)) : trV D (mkClo h ps j) ≠ trV D (mkClo h' qs k) := by
  intro he
  have hc : funCode (mkClo h ps j) = funCode (mkClo h' qs k) := by
    simp only [mkClo, trV] at he
    injection he
  exact hne (mkClo_same (funCode_eq_iff.1 hc))

/-! ## The kinds of the link -/

section Kinds

/-- The value of the query of a function value of the kind `k` of the code `j`. -/
def kindVal : LK → Int → Value
  | .fn h n, j => mkClo h (fnParams n) j
  | _, j => .IntV j


theorem feval_equals_ok {G : Graph} {Q : Program} {m : Int} {env : Env} {a b : Expr} {x y : Value}
    (ha : feval G O Q m env a = .Ok x) (hb : feval G O Q m env b = .Ok y) :
    feval G O Q m env (.Equals a b) = (match O.value_eq Q m x y with
      | .Ok same => .Ok (.BoolV same)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) := by
  rw [fevalA]; simp only [ha, hb]; cases O.value_eq Q m x y <;> rfl

theorem feval_equals_int (hO : O.Sound) {G : Graph} {Q : Program} {m : Int} {env : Env}
    {a b : Expr} {i j : Int}
    (ha : feval G O Q m env a = .Ok (.IntV i)) (hb : feval G O Q m env b = .Ok (.IntV j)) :
    feval G O Q m env (.Equals a b) = .Ok (.BoolV (decide (i = j))) := by
  rw [feval_equals_ok ha hb]
  have : O.value_eq Q m (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by rw [hO.value_eq]; simp
  rw [this]

end Kinds

end Inox.Joined
