/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedSolutions.Check
import Inox.SetTypings.Nested

/-!
# Solutions of the query whose values have the types of the input

The certificate's input declares the types of the values of a solution of the query (`Typed`),
through the refinements of its link with the query: those of the fields of the constructors, of the
results of the applications of the variables of function values, and of the members of the sets of
refined integers.
-/

namespace Inox.TypedSolutions
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- The values `vs` of the variables of the query of `r` have the types that the input `R` gives
them through the link `L`: their types in the program with the refinements of the fields of the
input, the refined results of the applications of the variables of function values
(`appRefsOf`, `RaOk`), and members of the predicates of the sets of refined integers
(`setQs`, `SetBsOk`). -/
def Typed (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (extra : List FunDef) (fe : FunctionEquality) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => O.has_type (progT R r L extra fe) (Env.Env [] []) v T = true) vs
      ((varsR r).map Prod.snd) ∧
    ∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
      RaOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L) ∧
      SetBsOk bs (setQs R (varsR r) L)

/-- `Typed`, requiring oracle typing only on variables of non-function types
(`∀ As B, T ≠ .FunctionType As B`). -/
def TypedNF (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (extra : List FunDef) (fe : FunctionEquality) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
      O.has_type (progT R r L extra fe) (Env.Env [] []) v T = true) vs
      ((varsR r).map Prod.snd) ∧
    ∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
      RaOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L) ∧
      SetBsOk bs (setQs R (varsR r) L)

end Inox.TypedSolutions
