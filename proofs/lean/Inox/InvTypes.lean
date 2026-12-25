/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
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


/-!
# The types whose sorts have only values of Inox

A value of a model at the sort of a type needs not be that of a value of the type: a real of the models
needs not be a fraction, nor an integer the code of a function value. `invTyB` accepts the types that
reach neither, in the fields of their datatypes included, and the canonical values of their sorts are
those of their values (`typed_invB`).
-/

namespace Inox.Bridge

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics

mutual
/-- No real nor function is in the type, nor a datatype but those of `ns`. -/
def invTy (ns : List Id) : Ty → Bool
  | .RealType | .FunctionType _ _ => false
  | .SetType A => invTy ns A
  | .MapType A B => invTy ns A && invTy ns B
  | .TupleType Ts => invTys ns Ts
  | .ADTType s _ => ns.contains s
  | _ => true
/-- `invTy` of each type. -/
def invTys (ns : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => invTy ns T && invTys ns Ts
end

/-- The fields of the datatypes `ns` are of types of `invTy ns`. -/
def invData (D : List Data) (ns : List Id) : Bool :=
  D.all fun d => !ns.contains d.name || d.ctors.all fun c => c.2.all fun f => invTy ns f.2

/-- The datatypes that reach no real nor function. -/
def invDatas (D : List Data) : List Id :=
  let ns := D.foldl (fun ns _ => (D.filter fun d => ns.contains d.name &&
    d.ctors.all fun c => c.2.all fun f => invTy ns f.2).map Data.name) (D.map Data.name)
  if invData D ns then ns else []

theorem invTys_iff {ns : List Id} : ∀ {Ts : List Ty},
    invTys ns Ts = true ↔ ∀ T ∈ Ts, invTy ns T = true
  | [] => by simp [invTys]
  | T :: Ts => by simp [invTys, invTys_iff (Ts := Ts)]

theorem invDatas_ok (D : List Data) : invData D (invDatas D) = true := by
  simp only [invDatas]
  split
  · assumption
  · simp [invData]

theorem invClosed_of {D : List Data} {ns : List Id} (h : invData D ns = true) :
    InvClosed D fun T => invTy ns T = true where
  real := by simp [invTy]
  fn _ _ := by simp [invTy]
  set _ h := by simpa only [invTy] using h
  map _ _ h := by simpa only [invTy, Bool.and_eq_true] using h
  tuple _ h := invTys_iff.mp (by simpa only [invTy] using h)
  data d hd hn c hc f hf := by
    simp only [invTy] at hn
    have := List.all_eq_true.mp h d hd
    rw [hn, Bool.not_true, Bool.false_or] at this
    exact List.all_eq_true.mp (List.all_eq_true.mp this c hc) f hf

/-- The type reaches no real nor function, in the fields of the datatypes `D` neither. -/
def invTyB (D : List Data) (T : Ty) : Bool := invTy (invDatas D) T

variable [FunCodes] [FunTyping]

/-- A canonical value of the sort of a type of `invTyB` is that of a value of the type. -/
theorem typed_invB {D : List Data} (hD : DataOk D) {uc : SmtUSortDom} {w : SmtValue} {T : Ty}
    (hT : FragTy D T) (hi : invTyB D T = true) (hw : __smtx_typeof_value w = trT D T)
    (hcw : __smtx_value_canonical uc w = true) : ∃ v, HasV D v T ∧ w = trV D v :=
  typed_inv_of hD (invClosed_of (invDatas_ok D)) hT hi hw hcw

end Inox.Bridge
