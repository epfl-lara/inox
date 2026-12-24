/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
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
# The types of which every value of the query is one of the input

Each value of the type that a type of `ontoTy` is lowered to is what a value of the type is lowered to
(`kA_up` in `ElemOnto`). The types of `rightTy` only need this of the parts that are related by more
than their own values, the maps and the datatypes (`kA_right`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

mutual
/-- The type `A` holds no rounding modes and no floating-point numbers, as not all bit-vectors of
their width are codes of a rounding mode, or encode one with the encoding of NaN, its type parameters have a datatype, its datatypes are of `dk`, its types of functions of `fn`, and the types
of the keys of its maps of `ky`. -/
def ontoTy (τs : List (Id × Id)) (dk : Id → List Ty → Bool) (fn ky : Ty → Bool) : Ty → Bool
  | .RoundingModeType | .FPType _ _ => false
  | .TypeParameter a => (τs.lookup a).isSome
  | .ADTType s Us => dk s Us
  | .FunctionType As B => fn (.FunctionType As B)
  | .PiType ps B => fn (.PiType ps B)
  | .RefinementType _ T _ => ontoTy τs dk fn ky T
  | .TupleType Ts => ontoTys τs dk fn ky Ts
  | .SetType A => ontoTy τs dk fn ky A
  | .MapType A B => ky A && ontoTy τs dk fn ky A && ontoTy τs dk fn ky B
  | .SigmaType ps U => ontoPs τs dk fn ky ps && ontoTy τs dk fn ky U
  | _ => true
/-- `ontoTy` of each type. -/
def ontoTys (τs : List (Id × Id)) (dk : Id → List Ty → Bool) (fn ky : Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => ontoTy τs dk fn ky T && ontoTys τs dk fn ky Ts
/-- `ontoTy` of the type of each parameter. -/
def ontoPs (τs : List (Id × Id)) (dk : Id → List Ty → Bool) (fn ky : Ty → Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => ontoTy τs dk fn ky T && ontoPs τs dk fn ky ps
end

theorem ontoTy_sigma {τs : List (Id × Id)} {dk : Id → List Ty → Bool} {fn ky : Ty → Bool}
    (ps : List Param) (U : Ty) : ontoTy τs dk fn ky (.SigmaType ps U) =
      ontoTy τs dk fn ky (.TupleType (param_types ps ++ [U])) := by
  simp only [ontoTy]
  induction ps with
  | nil => simp only [ontoPs, param_types, List.nil_append, ontoTys, Bool.true_and, Bool.and_true]
  | cons p ps ih =>
    cases p
    simp only [ontoPs, param_types, List.cons_append, ontoTys, ← ih, Bool.and_assoc]

mutual
/-- The maps, the datatypes and the type parameters of the type are of `up`, also in tuples and in
sets. -/
def rightTy (up : Ty → Bool) : Ty → Bool
  | .RefinementType _ T _ => rightTy up T
  | .TupleType Ts => rightTys up Ts
  | .SetType A => rightTy up A
  | .MapType A B => up (.MapType A B)
  | .ADTType s Us => up (.ADTType s Us)
  | .TypeParameter a => up (.TypeParameter a)
  | .SigmaType ps U => rightPs up ps && rightTy up U
  | _ => true
/-- `rightTy` of each type. -/
def rightTys (up : Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => rightTy up T && rightTys up Ts
/-- `rightTy` of the type of each parameter. -/
def rightPs (up : Ty → Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => rightTy up T && rightPs up ps
end

theorem rightTy_sigma {up : Ty → Bool} (ps : List Param) (U : Ty) : rightTy up (.SigmaType ps U) =
    rightTy up (.TupleType (param_types ps ++ [U])) := by
  simp only [rightTy]
  induction ps with
  | nil => simp only [rightPs, param_types, List.nil_append, rightTys, Bool.true_and, Bool.and_true]
  | cons p ps ih =>
    cases p
    simp only [rightPs, param_types, List.cons_append, rightTys, ← ih, Bool.and_assoc]

/-- The datatypes of `ds`, as `kA` has them. -/
def Insts.dom (ds : Insts) (s : Id) (Us : List Ty) : Bool := ds.rich s Us || Us.isEmpty && ds s

/-- The names of the kinds of the datatypes of `ds`, as `kA` has them. -/
def Insts.nm (ds : Insts) (s : Id) (Us : List Ty) : Id := ds.name s (erase_all Us)

/-- The type `A` has a kind of `kA` that is first-order, for datatypes of the kinds of `E`. -/
def foA (E : Id → Bool) (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id)
    (cg : Ty → Option Id) (A : Ty) : Bool := (kA τ dom nm cg A).any (foK E ·)

theorem foA_spec {E : Id → Bool} {τ : List (Id × Id)} {dom : Id → List Ty → Bool}
    {nm : Id → List Ty → Id} {cg : Ty → Option Id} (A : Ty) (k : LK) (h : kA τ dom nm cg A = some k)
    (hf : foA E τ dom nm cg A = true) : foK E k = true := by
  simpa only [foA, h, Option.any_some] using hf

end Inox.Joined
