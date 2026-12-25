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
# Datatypes without refined fields

The datatypes of the query whose values reach no refined field (`plainNames`), of which the
program of the query types every value, and the types of the input whose maps are lowered to maps
of such keys and values (`mapsPlain`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The fields of the constructors `Rf` doesn't refine, of the datatypes of `ns`, are of types
of `ns`. -/
def plainFields (D : List Data) (Rf : List Refinement) (ns : List Id) : Bool :=
  D.all fun d => !ns.contains d.name ||
    d.ctors.all fun c => Rf.all (·.1 != c.1) && c.2.all fun f => foInB ns f.2

/-- The datatypes of `D` whose values reach no refined field: those that `D.length + 1` steps
keep. The check asks that the set is closed (`plainFields`), rather than relying on the number of
steps. -/
def plainNames (D : List Data) (Rf : List Refinement) : List Id :=
  (fun ns => (D.filter fun d => ns.contains d.name &&
    d.ctors.all fun c => Rf.all (·.1 != c.1) && c.2.all fun f => foInB ns f.2).map
      (·.name))^[D.length + 1] (D.map (·.name))

mutual
/-- The type `T` of Logos is of values without maps nor functions, where its datatypes are of `ns`. -/
def mapFreeIn (ns : List Id) : Ty → Bool
  | .ADTType s _ => ns.contains s
  | .SetType A => mapFreeIn ns A
  | .TupleType Ts => mapFreesIn ns Ts
  | .MapType _ _ | .FunctionType _ _ => false
  | _ => true
/-- `mapFreeIn` of each type. -/
def mapFreesIn (ns : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => mapFreeIn ns T && mapFreesIn ns Ts
end

/-- The fields of the constructors of the datatypes of `ns` are of types of `ns` without maps. -/
def mapFreeD (D : List Data) (ns : List Id) : Bool :=
  D.all fun d => !ns.contains d.name || d.ctors.all fun c => c.2.all fun f => mapFreeIn ns f.2

/-- The datatypes of `D` whose values have no maps: those that `D.length + 1` steps keep. The check
asks that the set is closed (`mapFreeD`). -/
def mapFreeNames (D : List Data) : List Id :=
  (fun ns => (D.filter fun d => ns.contains d.name &&
    d.ctors.all fun c => c.2.all fun f => mapFreeIn ns f.2).map (·.name))^[D.length + 1]
      (D.map (·.name))

mutual
/-- The maps in the type `A` of the input are lowered to maps whose keys and values are of types of
`ns`: a map of the input says nothing of the values that a map of the query has at keys that no
value of the input is lowered to. So are the datatypes that are lowered along the types of their
fields, which may be such maps, unless they are of `ms`, the datatypes whose values have no maps. -/
def mapsPlain (τs : List (Id × Id)) (M : List (Ty × Id)) (ns ms : List Id) : Ty → Bool
  | .RefinementType _ T _ => mapsPlain τs M ns ms T
  | .SetType A => mapsPlain τs M ns ms A
  | .TupleType Ts => mapsPlains τs M ns ms Ts
  | .SigmaType ps U => mapsPlainP τs M ns ms ps && mapsPlain τs M ns ms U
  | .MapType A B => foInB ns (lowTy τs M A) && foInB ns (lowTy τs M B)
  | .ADTType s Us => !richIn M s Us || foInB ns (lowTy τs M (.ADTType s Us)) ||
      mapFreeIn ms (lowTy τs M (.ADTType s Us))
  | _ => true
/-- `mapsPlain` of each type. -/
def mapsPlains (τs : List (Id × Id)) (M : List (Ty × Id)) (ns ms : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => mapsPlain τs M ns ms T && mapsPlains τs M ns ms Ts
/-- `mapsPlain` of the type of each parameter. -/
def mapsPlainP (τs : List (Id × Id)) (M : List (Ty × Id)) (ns ms : List Id) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => mapsPlain τs M ns ms T && mapsPlainP τs M ns ms ps
end

end Inox.Joined
