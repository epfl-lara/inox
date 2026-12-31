/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Mono
public import Inox.CountBridge
public import Inox.Model
public import Inox.Sets
public import Inox.Maps
public import Inox.FinMaps
public import Inox.NormalFormK
public import Inox.Classes
public import Cpc.Proofs.TypePreservation.Helpers
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.Proofs.Canonical.Maps
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The types and the values of the bridge: integers, Booleans, reals, bit-vectors, datatypes, sets

`Inox/Bridge.lean` ties the semantics of Inox to the models of Logos on the expressions of some
types. This module gives the types (`FragTy`), their sorts (`trT`), their values (`HasV`) and
the values of the models that those are (`trV`), and proves what the bridge uses of them:

- a value of a type is a canonical value of its sort (`typed_trV`), and a canonical value of the
  sort of a type is that of a value of the type (`typed_inv1`);
- two values of a type are equal for the semantics when they are the same value of Logos
  (`value_eq_hasV`). A set of the semantics is the list of its elements, so two lists with the
  same elements are two values, that are equal for the semantics and are the same set of Logos
  (`trV_set_eq`, with `Inox/Sets.lean`);
- the operators of the sets of Logos, on the values (`trV_union` and the like).

A datatype of Inox is a datatype of SMT-LIB. `Data` gives the names of its constructors and of
their fields, which a datatype of Logos doesn't have: a constructor of Logos is the datatype
and an index. `DataOk` is what the datatypes `D` are asked: distinct names, fields of the types
of the bridge, and a declaration whose constructors have the sorts of these fields.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

/-- The name of a constant: the codes of the characters of an identifier. -/
def nm (s : Id) : native_String := s.toList.map Char.toNat

theorem nm_inj {a b : Id} (h : nm a = nm b) : a = b :=
  String.toList_inj.mp (List.map_injective_iff.mpr (fun _ _ h => Char.toNat_inj.mp h) h)

/-! ## Datatypes -/

/-- A datatype: its name, the declaration of Logos that it is a datatype of, and its
constructors in the order of the declaration, each with the names and the types of its fields. -/
structure Data where
  name : Id
  decl : SmtDatatypeDecl
  ctors : List (Id × List (Id × Ty))
  /-- Whether the datatype is the one of the tuples of the sorts of its fields. -/
  tuple : Bool := false

/-- The datatype named `s`. -/
def findData (D : List Data) (s : Id) : Option Data := D.find? (·.name == s)

theorem findData_spec {D : List Data} {s : Id} {d : Data} (h : findData D s = some d) :
    d ∈ D ∧ d.name = s := by
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp⟩

/-- The sorts of the fields of a constructor. -/
def consFields : SmtDatatypeCons → List SmtType
  | .unit => []
  | .cons U c => U :: consFields c

/-- The sorts of the fields of the constructor of index `i`. -/
def ctorFields : SmtDatatype → Nat → Option (List SmtType)
  | .null, _ => none
  | .sum c _, 0 => some (consFields c)
  | .sum _ d, i + 1 => ctorFields d i

/-- The sorts of the components of the tuples that the datatype `d` is the datatype of, when it
is one of tuples: the sorts of the fields of its first constructor, as its declaration has
them. -/
def tupSorts (d : Data) : Option (List SmtType) :=
  if d.tuple then
    ctorFields (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl) 0
  else none

/-- The datatype of the tuples of components of the sorts `Us`: tuples are values of a datatype
in SMT-LIB, one for each list of sorts. -/
def findTuple (D : List Data) (Us : List SmtType) : Option Data :=
  D.find? fun d => tupSorts d == some Us

theorem findTuple_spec {D : List Data} {Us : List SmtType} {d : Data}
    (h : findTuple D Us = some d) : d ∈ D ∧ tupSorts d = some Us := by
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp⟩

/-- The rational of a fraction. -/
def ratOf (n d : Int) : ℚ := (n : ℚ) / (d : ℚ)

mutual
/-- The sorts of the types of the bridge. -/
def trT (D : List Data) : Ty → SmtType
  | .IntegerType => .Int
  | .BooleanType => .Bool
  | .RealType => .Real
  | .BVType _ w => .BitVec w.toNat
  | .StringType => .Seq .Char
  | .SetType A => .Set (trT D A)
  | .MapType A B => .Map (trT D A) (trT D B)
  | .ADTType s [] =>
    match findData D s with
    | some d => .Datatype (nm s) d.decl
    | none => .None
  | .FunctionType _ _ => .Int
  | .TupleType Ts =>
    match findTuple D (trTs D Ts) with
    | some d => .Datatype (nm d.name) d.decl
    | none => .None
  | _ => .None

/-- The sorts of the types `Ts`. -/
def trTs (D : List Data) : List Ty → List SmtType
  | [] => []
  | T :: Ts => trT D T :: trTs D Ts
end

theorem trTs_eq (D : List Data) : ∀ Ts : List Ty, trTs D Ts = Ts.map (trT D)
  | [] => rfl
  | T :: Ts => by rw [trTs, trTs_eq D Ts]; rfl

/-- The sort of the type `A` is infinite, in every model (`infSort_finite`): a map of Logos with
keys of a finite sort has the default of its sort, which the map of a value of the semantics needs
not have. -/
def KeyInf (D : List Data) (A : Ty) : Prop := infSort (trT D A) = true

theorem KeyInf.finite {D : List Data} {A : Ty} (h : KeyInf D A) (uc : SmtUSortDom) :
    __smtx_is_finite_type uc (trT D A) = false := infSort_finite h uc

/-- The sort of the type `A` is finite and its values are listed (`finKey`), and the sort of the
values `B` has a default that is typed and canonical in every model (`simpleSort`): the map of a
value of the semantics over such keys is its table (`mapV`). -/
def KeyFin (D : List Data) (A B : Ty) : Prop :=
  finKey (trT D A) = true ∧ simpleSort (trT D B) = true

/-- The maps of the bridge: of keys of an infinite sort, or of a listed finite sort. -/
def KeyOk (D : List Data) (A B : Ty) : Prop := KeyInf D A ∨ KeyFin D A B

theorem KeyInf.finKey {D : List Data} {A : Ty} (h : KeyInf D A) : finKey (trT D A) = false :=
  finKey_of_infSort h

mutual
/-- The types without a type of functions. -/
def Fo : Ty → Prop
  | .FunctionType _ _ => False
  | .SetType A => Fo A
  | .MapType A B => Fo A ∧ Fo B
  | .TupleType Ts => Fos Ts
  | _ => True
/-- The types `Ts` are without a type of functions. -/
def Fos : List Ty → Prop
  | [] => True
  | T :: Ts => Fo T ∧ Fos Ts
end

mutual
/-- A type without a datatype. -/
def Flat : Ty → Prop
  | .ADTType _ _ => False
  | .SetType A => Flat A
  | .MapType A B => Flat A ∧ Flat B
  | .TupleType Ts => Flats Ts
  | _ => True
/-- The types `Ts` are without a datatype. -/
def Flats : List Ty → Prop
  | [] => True
  | T :: Ts => Flat T ∧ Flats Ts
end

mutual
/-- The datatypes of `T` are of `fo`. -/
def FoIn (fo : List Id) : Ty → Prop
  | .ADTType s _ => s ∈ fo
  | .SetType A => FoIn fo A
  | .MapType A B => FoIn fo A ∧ FoIn fo B
  | .TupleType Ts => FoIns fo Ts
  | _ => True
/-- The datatypes of the types `Ts` are of `fo`. -/
def FoIns (fo : List Id) : List Ty → Prop
  | [] => True
  | T :: Ts => FoIn fo T ∧ FoIns fo Ts
end

theorem foIns_iff {fo : List Id} : ∀ {Ts : List Ty}, FoIns fo Ts ↔ ∀ T ∈ Ts, FoIn fo T
  | [] => by simp [FoIns]
  | T :: Ts => by simp [FoIns, foIns_iff (Ts := Ts)]

mutual
/-- Whether `T` has no type of functions, and its datatypes are of `fo`. -/
def foInB (fo : List Id) : Ty → Bool
  | .FunctionType _ _ => false
  | .ADTType s _ => fo.contains s
  | .SetType A => foInB fo A
  | .MapType A B => foInB fo A && foInB fo B
  | .TupleType Ts => foInsB fo Ts
  | _ => true
/-- `foInB` of each of the types `Ts`. -/
def foInsB (fo : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => foInB fo T && foInsB fo Ts
end

mutual
theorem foInB_spec {fo : List Id} : ∀ {T : Ty}, foInB fo T = true → Fo T ∧ FoIn fo T
  | .FunctionType _ _, h => by simp [foInB] at h
  | .ADTType s _, h => by simpa [foInB, Fo, FoIn] using h
  | .SetType A, h => by simpa [foInB, Fo, FoIn] using foInB_spec (T := A) (by simpa [foInB] using h)
  | .MapType A B, h => by
    simp only [foInB, Bool.and_eq_true] at h
    have ha := foInB_spec h.1
    have hb := foInB_spec h.2
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  | .TupleType Ts, h => by
    have := foInsB_spec (Ts := Ts) (by simpa [foInB] using h)
    exact ⟨this.1, this.2⟩
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _
  | .UnitType, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => ⟨trivial, trivial⟩
theorem foInsB_spec {fo : List Id} : ∀ {Ts : List Ty}, foInsB fo Ts = true → Fos Ts ∧ FoIns fo Ts
  | [], _ => ⟨trivial, trivial⟩
  | T :: Ts, h => by
    simp only [foInsB, Bool.and_eq_true] at h
    have h1 := foInB_spec h.1
    have h2 := foInsB_spec h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
end

/-- The datatypes of `fo` whose fields are of `foInB fo`. -/
def foStep (D : List Data) (fo : List Id) : List Id :=
  fo.filter fun n => match findData D n with
    | some d => d.ctors.all fun c => c.2.all fun f => foInB fo f.2
    | none => false

/-- The datatypes that the semantics compares structurally: the greatest set of datatypes of `D`
whose fields have no type of functions and are of datatypes of the set, as `D.length + 1` steps
of `foStep` reach it from all the datatypes. The check asks that the set it computes is closed
(`FoData`), rather than relying on the number of steps. -/
def foNames (D : List Data) : List Id :=
  (foStep D)^[D.length + 1] (D.map (·.name))

/-- The datatypes of `foNames D` have fields of types without functions whose datatypes are of
`foNames D`. Datatypes with fields of functions, and those that reach them, are not compared. -/
def FoData (D : List Data) : Prop :=
  ∀ d ∈ D, d.name ∈ foNames D → ∀ c ∈ d.ctors, ∀ f ∈ c.2, Fo f.2 ∧ FoIn (foNames D) f.2

/-- The types whose values the semantics compares: those without a type of functions, in the
fields of their datatypes too (`FoData`, `foNames`). A closure is not compared unless the program
compares functions by their values. -/
def EqTy (D : List Data) (T : Ty) : Prop := Fo T ∧ (Flat T ∨ (FoData D ∧ FoIn (foNames D) T))

/-- A type of functions. -/
def IsFn : Ty → Prop
  | .FunctionType _ _ => True
  | _ => False

/-- The types of the elements of the sets of the bridge: those that the semantics compares
(`EqTy`), and the types of functions, whose values it compares where it can, which a set of them
is only made where it could. -/
def SetEl (D : List Data) (T : Ty) : Prop := EqTy D T ∨ IsFn T

mutual
/-- The type holds no map whose keys are Booleans or bit-vectors (`finTag`), where a datatype holds
none exactly where `dt` holds. The semantics compares such maps key by key, and their normal forms
`canonD` are not those of the semantics, while lookups of the lowered maps class keys by `canonD`: on
values without such maps, these are the normal forms of the semantics (`canonK_eq_canonD`). -/
def finFree (dt : Bool) : Ty → Bool
  | .ADTType _ _ => dt
  | .SetType A => finFree dt A
  | .MapType A B => !finTag A && finFree dt A && finFree dt B
  | .TupleType Ts => finFrees dt Ts
  | _ => true
/-- `finFree` of each type. -/
def finFrees (dt : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => finFree dt T && finFrees dt Ts
end

/-- The fields of the datatypes of `D` hold no map over Booleans or bit-vectors. -/
def dataFinFree (D : List Data) : Bool :=
  D.all fun d => d.ctors.all fun c => c.2.all fun f => finFree true f.2

/-- The values of the type `T` of the bridge hold no map over Booleans or bit-vectors, in the fields
of the datatypes of `D` too. -/
def finFreeD (D : List Data) (T : Ty) : Bool := finFree (dataFinFree D) T

mutual
/-- The types of the bridge. The elements of a set and the keys and the values of a map are of
types that the semantics compares (`EqTy`). A type of functions is over types of the bridge. -/
def FragTy (D : List Data) : Ty → Prop
  | .IntegerType => True
  | .BooleanType => True
  | .RealType => True
  | .BVType _ w => 0 < w
  | .StringType => True
  | .SetType A => FragTy D A ∧ SetEl D A
  | .MapType A B => FragTy D A ∧ FragTy D B ∧ KeyOk D A B ∧ EqTy D A ∧ EqTy D B ∧ finFreeD D A = true
  | .ADTType s [] => (findData D s).isSome
  | .FunctionType As B => FragTys D As ∧ FragTy D B
  | .TupleType Ts => FragTys D Ts ∧ (findTuple D (trTs D Ts)).isSome
  | _ => False
/-- The types `Ts` are of the bridge. -/
def FragTys (D : List Data) : List Ty → Prop
  | [] => True
  | T :: Ts => FragTy D T ∧ FragTys D Ts
end

theorem fos_iff : ∀ {Ts : List Ty}, Fos Ts ↔ ∀ T ∈ Ts, Fo T
  | [] => by simp [Fos]
  | T :: Ts => by simp [Fos, fos_iff (Ts := Ts)]

theorem flats_iff : ∀ {Ts : List Ty}, Flats Ts ↔ ∀ T ∈ Ts, Flat T
  | [] => by simp [Flats]
  | T :: Ts => by simp [Flats, flats_iff (Ts := Ts)]

theorem fragTys_iff {D : List Data} : ∀ {Ts : List Ty}, FragTys D Ts ↔ ∀ T ∈ Ts, FragTy D T
  | [] => by simp [FragTys]
  | T :: Ts => by simp [FragTys, fragTys_iff (Ts := Ts)]

mutual
/-- A type of the bridge has no refinement to erase. -/
theorem erase_frag {D : List Data} : ∀ {T : Ty}, FragTy D T → erase T = T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _ => rfl
  | .SetType A, h => by show Ty.SetType (erase A) = _; rw [erase_frag h.1]
  | .MapType A B, h => by show Ty.MapType (erase A) (erase B) = _; rw [erase_frag h.1, erase_frag h.2.1]
  | .ADTType _ [], _ => rfl
  | .FunctionType As B, h => by
    show Ty.FunctionType (erase_all As) (erase B) = _; rw [erase_frags h.1, erase_frag h.2]
  | .TupleType Ts, h => by show Ty.TupleType (erase_all Ts) = _; rw [erase_frags h.1]
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => h.elim
/-- Types of the bridge have no refinement to erase. -/
theorem erase_frags {D : List Data} : ∀ {Ts : List Ty}, FragTys D Ts → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by show erase T :: erase_all Ts = _; rw [erase_frag h.1, erase_frags h.2]
end

/-- The components of a type of tuples that the semantics compares are compared. -/
theorem eqTy_tuple {D : List Data} {Ts : List Ty} (h : EqTy D (.TupleType Ts)) :
    ∀ T ∈ Ts, EqTy D T := by
  intro T hT
  have h1 : Fos Ts := by simpa only [Fo] using h.1
  refine ⟨fos_iff.mp h1 T hT, h.2.imp (fun hf => ?_) (fun hd => ⟨hd.1, ?_⟩)⟩
  · have h2 : Flats Ts := by simpa only [Flat] using hf
    exact flats_iff.mp h2 T hT
  · have h3 : FoIns (foNames D) Ts := by simpa only [FoIn] using hd.2
    exact foIns_iff.mp h3 T hT

theorem tupSorts_spec {d : Data} {Us : List SmtType} (h : tupSorts d = some Us) :
    d.tuple = true ∧
      ctorFields (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl) 0 = some Us := by
  unfold tupSorts at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- A type of tuples of the bridge: its components are of the bridge and `D` has the datatype of
their sorts, which is the sort of the type. -/
theorem fragTy_tuple {D : List Data} {Ts : List Ty} (h : FragTy D (.TupleType Ts)) :
    (∀ T ∈ Ts, FragTy D T) ∧ ∃ d, findTuple D (trTs D Ts) = some d ∧ d ∈ D ∧
      tupSorts d = some (trTs D Ts) ∧ trT D (.TupleType Ts) = .Datatype (nm d.name) d.decl := by
  simp only [FragTy] at h
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨fragTys_iff.mp h.1, d, hd, (findTuple_spec hd).1, (findTuple_spec hd).2, by
    simp only [trT, hd]⟩

/-- The fields `fs` of a constructor, as Logos has them once the references to the datatypes of
its declaration are resolved. -/
def consT (D : List Data) : List (Id × Ty) → SmtDatatypeCons
  | [] => .unit
  | f :: fs => .cons (trT D f.2) (consT D fs)

/-- The constructors `cs` of a datatype, as Logos has them once resolved. -/
def sumT (D : List Data) : List (Id × List (Id × Ty)) → SmtDatatype
  | [] => .null
  | c :: cs => .sum (consT D c.2) (sumT D cs)

/-- What is asked of the datatypes `D`. -/
structure DataOk (D : List Data) : Prop where
  /-- The datatypes have distinct names. -/
  nodup : (D.map (·.name)).Nodup
  /-- The constructors have distinct names, over all the datatypes. -/
  ctors : (D.flatMap fun d => d.ctors.map (·.1)).Nodup
  /-- The fields have distinct names, over all the constructors. -/
  sels : (D.flatMap fun d => d.ctors.flatMap fun c => c.2.map (·.1)).Nodup
  /-- The fields are of types of the bridge. -/
  fields : ∀ d ∈ D, ∀ c ∈ d.ctors, ∀ f ∈ c.2, FragTy D f.2
  /-- The declaration of a datatype gives it the constructors of `ctors`. -/
  resolved : ∀ d ∈ D,
    __smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl = sumT D d.ctors
  /-- The sort of a datatype is well formed. -/
  wf : ∀ d ∈ D, __smtx_type_wf (.Datatype (nm d.name) d.decl) = true
  /-- A datatype of tuples has one constructor. -/
  tuples : ∀ d ∈ D, d.tuple = true → d.ctors.length = 1

theorem findData_of_mem {D : List Data} (hD : (D.map (·.name)).Nodup) {d : Data} (hd : d ∈ D) :
    findData D d.name = some d := by
  induction D with
  | nil => cases hd
  | cons a D ih =>
    rw [List.map_cons, List.nodup_cons] at hD
    rcases List.mem_cons.mp hd with rfl | hd'
    · simp [findData]
    · have hne : a.name ≠ d.name := fun h => hD.1 (List.mem_map.mpr ⟨d, hd', h.symm⟩)
      have := ih hD.2 hd'
      simp only [findData] at this ⊢
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact this

mutual
/-- Flat first-order equality types (`Fo T ∧ Flat T`). -/
def flatEqTyB : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ | .StringType => true
  | .TupleType Ts => flatEqTysB Ts
  | .SetType A => flatEqTyB A
  | .MapType A B => flatEqTyB A && flatEqTyB B
  | _ => false

/-- `flatEqTyB` for each component type. -/
def flatEqTysB : List Ty → Bool
  | [] => true
  | T :: Ts => flatEqTyB T && flatEqTysB Ts
end

/-- Computes `FoData D` from `foNames D`. -/
def foDataCheck (D : List Data) : Bool :=
  (foNames D).all fun n =>
    match findData D n with
    | some d => d.ctors.all fun c => c.2.all fun f => foInB (foNames D) f.2
    | none => true

/-- Computable equality-type check ensuring `EqTy D T`. -/
def eqTyCheck (D : List Data) (T : Ty) : Bool :=
  flatEqTyB T || (foDataCheck D && foInB (foNames D) T)

mutual
theorem flatEqTyB_spec : ∀ {T : Ty}, flatEqTyB T = true → Fo T ∧ Flat T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _ =>
    ⟨trivial, trivial⟩
  | .TupleType Ts, h => by
    have := flatEqTysB_spec (Ts := Ts) (by simpa [flatEqTyB] using h)
    exact ⟨this.1, this.2⟩
  | .SetType A, h => flatEqTyB_spec (T := A) (by simpa [flatEqTyB] using h)
  | .MapType A B, h => by
    simp only [flatEqTyB, Bool.and_eq_true] at h
    have ha := flatEqTyB_spec h.1
    have hb := flatEqTyB_spec h.2
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .SigmaType _ _, h => by
    simp [flatEqTyB] at h
  | .PiType _ _, h => by simp [flatEqTyB] at h

theorem flatEqTysB_spec : ∀ {Ts : List Ty}, flatEqTysB Ts = true → Fos Ts ∧ Flats Ts
  | [], _ => ⟨trivial, trivial⟩
  | T :: Ts, h => by
    simp only [flatEqTysB, Bool.and_eq_true] at h
    have h1 := flatEqTyB_spec h.1
    have h2 := flatEqTysB_spec h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
end

theorem foData_of_foDataCheck {D : List Data} (hD : DataOk D)
    (h : foDataCheck D = true) : FoData D := by
  intro d hd hn c hc f hf
  have hm := List.all_eq_true.mp h d.name hn
  rw [findData_of_mem hD.nodup hd] at hm
  exact foInB_spec (List.all_eq_true.mp (List.all_eq_true.mp hm c hc) f hf)

theorem eqTy_of_check {D : List Data} (hD : DataOk D) {T : Ty}
    (h : eqTyCheck D T = true) : EqTy D T := by
  simp only [eqTyCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hf | ⟨hfc, hfi⟩
  · obtain ⟨h1, h2⟩ := flatEqTyB_spec hf
    exact ⟨h1, .inl h2⟩
  · obtain ⟨h1, h2⟩ := foInB_spec hfi
    exact ⟨h1, .inr ⟨foData_of_foDataCheck hD hfc, h2⟩⟩

theorem trT_data {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) :
    trT D (.ADTType d.name []) = .Datatype (nm d.name) d.decl := by
  simp only [trT, findData_of_mem hD.nodup hd]

theorem fragTy_data {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) :
    FragTy D (.ADTType d.name []) := by
  simp only [FragTy, findData_of_mem hD.nodup hd, Option.isSome_some]

/-- A type of the bridge is of integers, of Booleans, of reals, of bit-vectors, a datatype of
`D`, of sets of a type of the bridge, or of maps of such types with keys of an infinite sort. -/
theorem fragTy_cases {D : List Data} {T : Ty} (h : FragTy D T) :
    T = .IntegerType ∨ T = .BooleanType ∨ T = .RealType ∨ (∃ s w, 0 < w ∧ T = .BVType s w) ∨
      T = .StringType ∨ (∃ d ∈ D, T = .ADTType d.name []) ∨ (∃ A, FragTy D A ∧ T = .SetType A) ∨
      (∃ A B, FragTy D A ∧ FragTy D B ∧ KeyOk D A B ∧ T = .MapType A B) ∨
      (∃ As B, T = .FunctionType As B) ∨ ∃ Ts, T = .TupleType Ts := by
  cases T
  case IntegerType => exact .inl rfl
  case BooleanType => exact .inr (.inl rfl)
  case RealType => exact .inr (.inr (.inl rfl))
  case BVType s w => exact .inr (.inr (.inr (.inl ⟨s, w, h, rfl⟩)))
  case StringType => exact .inr (.inr (.inr (.inr (.inl rfl))))
  case SetType A => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨A, h.1, rfl⟩))))))
  case MapType A B =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨A, B, h.1, h.2.1, h.2.2.1, rfl⟩)))))))
  case FunctionType As B =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨As, B, rfl⟩))))))))
  case TupleType Ts =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨Ts, rfl⟩))))))))
  case ADTType s args =>
    cases args with
    | nil =>
      simp only [FragTy] at h
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨hm, rfl⟩ := findData_spec hd
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨d, hm, rfl⟩)))))
    | cons _ _ => exact absurd h id
  all_goals exact absurd h id

mutual
/-- The types of the bridge, by induction: a property of the base types that holds of the sets
of a type where it holds, holds of all. -/
theorem fragTy_induct {D : List Data} {motive : Ty → Prop} (int : motive .IntegerType)
    (bool : motive .BooleanType) (real : motive .RealType)
    (bv : ∀ s w, 0 < w → motive (.BVType s w)) (str : motive .StringType) (data : ∀ d ∈ D, motive (.ADTType d.name []))
    (set : ∀ A, FragTy D A → motive A → motive (.SetType A))
    (map : ∀ A B, FragTy D A → FragTy D B → KeyOk D A B → motive A → motive B →
      motive (.MapType A B))
    (fn : ∀ As B, FragTy D (.FunctionType As B) → motive (.FunctionType As B))
    (tup : ∀ Ts, FragTy D (.TupleType Ts) → (∀ T ∈ Ts, motive T) → motive (.TupleType Ts)) :
    ∀ T, FragTy D T → motive T
  | .IntegerType, _ => int
  | .BooleanType, _ => bool
  | .RealType, _ => real
  | .BVType s w, h => bv s w h
  | .StringType, _ => str
  | .SetType A, h => set A h.1 (fragTy_induct int bool real bv str data set map fn tup A h.1)
  | .MapType A B, h => map A B h.1 h.2.1 h.2.2.1
    (fragTy_induct int bool real bv str data set map fn tup A h.1)
    (fragTy_induct int bool real bv str data set map fn tup B h.2.1)
  | .FunctionType As B, h => fn As B h
  | .TupleType Ts, h => tup Ts h (fragTys_induct int bool real bv str data set map fn tup Ts h.1)
  | .ADTType s [], h => by
    simp only [FragTy] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hm, rfl⟩ := findData_spec hd
    exact data d hm
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h
  | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => absurd h id

theorem fragTys_induct {D : List Data} {motive : Ty → Prop} (int : motive .IntegerType)
    (bool : motive .BooleanType) (real : motive .RealType)
    (bv : ∀ s w, 0 < w → motive (.BVType s w)) (str : motive .StringType) (data : ∀ d ∈ D, motive (.ADTType d.name []))
    (set : ∀ A, FragTy D A → motive A → motive (.SetType A))
    (map : ∀ A B, FragTy D A → FragTy D B → KeyOk D A B → motive A → motive B →
      motive (.MapType A B))
    (fn : ∀ As B, FragTy D (.FunctionType As B) → motive (.FunctionType As B))
    (tup : ∀ Ts, FragTy D (.TupleType Ts) → (∀ T ∈ Ts, motive T) → motive (.TupleType Ts)) :
    ∀ Ts, FragTys D Ts → ∀ T ∈ Ts, motive T
  | [], _ => fun _ h => nomatch h
  | T :: Ts, h => fun U hU =>
    (List.mem_cons.mp hU).elim
      (fun e => e ▸ fragTy_induct int bool real bv str data set map fn tup T h.1)
      (fun hU => fragTys_induct int bool real bv str data set map fn tup Ts h.2 U hU)
end

theorem trT_component {D : List Data} (hD : DataOk D) {T : Ty} (h : FragTy D T) :
    __smtx_type_wf_component (trT D T) = true := by
  refine fragTy_induct (motive := fun T => __smtx_type_wf_component (trT D T) = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ T h
  · simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and]
  · simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and]
  · simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and]
  · intro s w _
    simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and]
  · simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and]
  · intro d hd
    rw [trT_data hD hd]
    have := hD.wf d hd
    simpa only [__smtx_type_wf] using this
  · intro A _ ih
    simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at ih
    simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and, ih.1, ih.2]
  · intro A B _ _ _ iha ihb
    simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at iha ihb
    simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and, iha.1, iha.2, ihb.1,
      ihb.2, __smtx_inhabited_type]
  · intro As B _
    simp [trT, __smtx_type_wf_component, __smtx_type_wf_rec, native_and]
  · intro Ts h _
    obtain ⟨_, d, _, hd, _, hT⟩ := fragTy_tuple h
    rw [hT]
    have := hD.wf d hd
    simpa only [__smtx_type_wf] using this

theorem trT_wf {D : List Data} (hD : DataOk D) {T : Ty} (h : FragTy D T) :
    __smtx_type_wf (trT D T) = true := by
  rcases fragTy_cases h with
    rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, _, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
      ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
  rotate_right 2
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .IntegerType) hD trivial
  · obtain ⟨_, d, _, hd, _, hT⟩ := fragTy_tuple h
    rw [hT]; exact hD.wf d hd
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .IntegerType) hD h
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .BooleanType) hD h
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .RealType) hD h
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .BVType sg w) hD h
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .StringType) hD h
  · rw [trT_data hD hd]; exact hD.wf d hd
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .SetType A) hD h
  · simp only [trT, __smtx_type_wf]; exact trT_component (T := .MapType A B) hD h

theorem trT_ne {D : List Data} (hD : DataOk D) {T : Ty} (h : FragTy D T) : trT D T ≠ .None := by
  rcases fragTy_cases h with
    rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, _, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
      ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
  rotate_right 2
  · simp [trT]
  · obtain ⟨_, d, _, _, _, hT⟩ := fragTy_tuple h
    rw [hT]; simp
  · simp [trT]
  · simp [trT]
  · simp [trT]
  · simp [trT]
  · simp [trT]
  · rw [trT_data hD hd]; simp
  · simp [trT]
  · simp [trT]

/-! ## Constructors -/

/-- The index and the value of the first entry of `cs` named `c`. -/
def lookupIdx {α : Type} (c : Id) : List (Id × α) → Option (Nat × α)
  | [] => none
  | k :: cs => if k.1 = c then some (0, k.2) else (lookupIdx c cs).map fun r => (r.1 + 1, r.2)

theorem lookupIdx_spec {α : Type} {c : Id} : ∀ {cs : List (Id × α)} {i : Nat} {a : α},
    lookupIdx c cs = some (i, a) → cs[i]? = some (c, a)
  | [], _, _, h => by cases h
  | k :: cs, i, a, h => by
    simp only [lookupIdx] at h
    split at h
    · rename_i hk
      cases h
      obtain ⟨k1, k2⟩ := k
      cases hk
      rfl
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, rfl⟩ := h
      simpa using lookupIdx_spec (cs := cs) hr

theorem lookupIdx_of {α : Type} {c : Id} : ∀ {cs : List (Id × α)}, (cs.map (·.1)).Nodup →
    ∀ {i : Nat} {a : α}, cs[i]? = some (c, a) → lookupIdx c cs = some (i, a)
  | [], _, _, _, h => by simp at h
  | k :: cs, hn, i, a, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [lookupIdx]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have hne : k.1 ≠ c := fun e =>
        hn.1 (List.mem_map.mpr ⟨(c, a), List.mem_of_getElem? h, e.symm⟩)
      simp only [lookupIdx, hne, ↓reduceIte, lookupIdx_of hn.2 h, Option.map_some]

/-- The index and the fields of the constructor `c` in the datatype `d`. -/
def ctorIn (d : Data) (c : Id) : Option (Nat × List (Id × Ty)) := lookupIdx c d.ctors

/-- The datatype, the index and the fields of the constructor `c`. -/
def findCtor (D : List Data) (c : Id) : Option (Data × Nat × List (Id × Ty)) :=
  D.findSome? fun d => (ctorIn d c).map fun k => (d, k)

theorem findCtor_spec {D : List Data} {c : Id} {d : Data} {i : Nat} {fs : List (Id × Ty)}
    (h : findCtor D c = some (d, i, fs)) : d ∈ D ∧ d.ctors[i]? = some (c, fs) := by
  obtain ⟨d', hd', hk⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hk
  obtain ⟨k, hk, rfl, rfl⟩ := hk
  exact ⟨hd', lookupIdx_spec hk⟩

theorem ctorIn_of {d : Data} (hn : (d.ctors.map (·.1)).Nodup) {c : Id} {i : Nat}
    {fs : List (Id × Ty)} (h : d.ctors[i]? = some (c, fs)) : ctorIn d c = some (i, fs) :=
  lookupIdx_of hn h

theorem ctors_nodup {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) :
    (d.ctors.map (·.1)).Nodup := by
  have := hD.ctors
  rw [List.nodup_flatMap] at this
  exact this.1 d hd

/-- The constructor of index `i` of a datatype of `D` is found by its name. -/
theorem findCtor_of {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) {c : Id} {i : Nat}
    {fs : List (Id × Ty)} (h : d.ctors[i]? = some (c, fs)) : findCtor D c = some (d, i, fs) := by
  have hcm : c ∈ d.ctors.map (·.1) :=
    List.mem_map.mpr ⟨(c, fs), List.mem_of_getElem? h, rfl⟩
  cases hf : findCtor D c with
  | none =>
    rw [findCtor, List.findSome?_eq_none_iff] at hf
    have := hf d hd
    rw [ctorIn_of (ctors_nodup hD hd) h] at this
    cases this
  | some r =>
    obtain ⟨d', i', fs'⟩ := r
    obtain ⟨hd', h'⟩ := findCtor_spec hf
    have hcm' : c ∈ d'.ctors.map (·.1) :=
      List.mem_map.mpr ⟨(c, fs'), List.mem_of_getElem? h', rfl⟩
    have hdd : d' = d := by
      by_contra hne
      have hdis := (List.nodup_flatMap.mp hD.ctors).2
      rcases List.mem_iff_getElem.mp hd with ⟨a, ha, rfl⟩
      rcases List.mem_iff_getElem.mp hd' with ⟨b, hb, hbe⟩
      have hab : a ≠ b := fun e => hne (by subst e; exact hbe.symm)
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have := List.pairwise_iff_getElem.mp hdis a b ha hb hlt
        exact this hcm (hbe ▸ hcm')
      · have := List.pairwise_iff_getElem.mp hdis b a hb ha hlt
        exact this (hbe ▸ hcm') hcm
    subst hdd
    have := ctorIn_of (ctors_nodup hD hd) h
    have h2 := ctorIn_of (ctors_nodup hD hd) h'
    rw [this] at h2
    cases h2
    rfl

/-! ## Values -/

/-- The integers that function values are in a model, which the bridge takes as given:
`FunCodes.code v` is the integer of the function value `v`, the same for the values of one class
of equivalent values (`Inox.Classes.Same`), which evaluation can't tell apart
(`Inox.Classes.apply_same`). The theorems of the bridge hold of each such coding; the typing of
the programs asks of it what the program's equality of function values asks (`AppSig`). -/
class FunCodes where
  code : Value → Int
  same : ∀ {a b : Value}, Inox.Classes.Same a b → code a = code b

/-- The code of a function value, the integer that it is in a model. -/
noncomputable def funCode [FunCodes] (v : Value) : Int := FunCodes.code v

theorem funCode_same [FunCodes] {a b : Value} (h : Inox.Classes.Same a b) : funCode a = funCode b :=
  FunCodes.same h

variable [FunCodes]

/-- The key of an entry. -/
def entKey : MapEntry → Value
  | .MapEntry k _ => k

/-- The value of an entry. -/
def entVal : MapEntry → Value
  | .MapEntry _ v => v

mutual
/-- The values of the bridge, as SMT values: a value of a datatype is its constructor applied to
the values of its fields, one at a time, and a set is the set of Logos of the list of its
elements. -/
noncomputable def trV (D : List Data) : Value → SmtValue
  | .IntV i => .Numeral i
  | .BoolV b => .Boolean b
  | .RealV n d => .Real (native_rat_to_real (ratOf n d))
  | .BVV _ w x => .Binary w x
  | .StringV cs => .Seq (native_pack_string (cs.map Int.toNat))
  | .SetV A xs => .Set (setOf (trT D (erase A)) (trVl D xs))
  | .MapV A _ es d => .Map (mapV (trT D (erase A)) (trV D d) (trEs D es))
  | .ADTV c _ vs =>
    match findCtor D c with
    | some (d, i, _) => trVs D (.DtCons (nm d.name) d.decl i) vs
    | none => .NotValue
  | .ClosureV ps b e => .Numeral (funCode (.ClosureV ps b e))
  | .TupleV vs =>
    match findTuple D ((trVl D vs).map __smtx_typeof_value) with
    | some d => trVs D (.DtCons (nm d.name) d.decl 0) vs
    | none => .NotValue
  | _ => .NotValue

/-- The value `f` applied to the values `vs`, one at a time. -/
noncomputable def trVs (D : List Data) (f : SmtValue) : List Value → SmtValue
  | [] => f
  | v :: vs => trVs D (.Apply f (trV D v)) vs

/-- The values `vs`, as SMT values. -/
noncomputable def trVl (D : List Data) : List Value → List SmtValue
  | [] => []
  | v :: vs => trV D v :: trVl D vs

/-- The entries `es` of a map, as pairs of SMT values. -/
noncomputable def trEs (D : List Data) : List MapEntry → List (SmtValue × SmtValue)
  | [] => []
  | .MapEntry k v :: es => (trV D k, trV D v) :: trEs D es
end

theorem trVl_eq (D : List Data) : ∀ vs : List Value, trVl D vs = vs.map (trV D)
  | [] => rfl
  | v :: vs => by rw [trVl, trVl_eq D vs]; rfl

theorem trEs_eq (D : List Data) : ∀ es : List MapEntry,
    trEs D es = es.map fun e => (trV D (entKey e), trV D (entVal e))
  | [] => rfl
  | .MapEntry k v :: es => by rw [trEs, trEs_eq D es]; rfl

omit [FunCodes] in
theorem sizeOf_entries {es : List MapEntry} {e : MapEntry} (he : e ∈ es) :
    sizeOf (entKey e) < sizeOf es ∧ sizeOf (entVal e) < sizeOf es := by
  have := List.sizeOf_lt_of_mem he
  cases e with
  | MapEntry a b => simp only [entKey, entVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega

/-- The typing of function values, which the bridge takes as given: `FunTyping.ok v As B` says
that the function value `v` is of the type of functions from `As` to `B`. The semantics types a
function value by what its applications return, which the oracle answers, so the bridge doesn't
define it: the theorems that are about an oracle take the oracle's typing for it. -/
class FunTyping where
  ok : Value → List Ty → Ty → Prop

/-- Without a typing of function values, each one is of each type of functions. -/
instance (priority := low) FunTyping.any : FunTyping := ⟨fun _ _ _ => True⟩

set_option linter.unusedSectionVars false

variable [FunTyping]

mutual
/-- `v` is a value of type `T`, a type of the bridge. -/
def HasV (D : List Data) : Value → Ty → Prop
  | .IntV _, .IntegerType => True
  | .BoolV _, .BooleanType => True
  | .RealV n d, .RealType => ∃ q : ℚ, n = q.num ∧ d = q.den
  | .BVV s' w' x, .BVType s w => s' = s ∧ w' = w ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat
  | .StringV cs, .StringType => ∀ c ∈ cs, 0 ≤ c ∧ c < 196608
  | .ADTV c tps vs, .ADTType s [] =>
    tps = [] ∧
      ∃ d i fs, findCtor D c = some (d, i, fs) ∧ d.name = s ∧ HasVs D vs (fs.map Prod.snd)
  | .SetV B xs, .SetType A => erase B = A ∧ (FragTy D A ∧ SetEl D A) ∧ HasVall D xs A
  | .MapV A' B' es d, .MapType A B =>
    erase A' = A ∧ erase B' = B ∧ FragTy D A ∧ FragTy D B ∧
      (KeyOk D A B ∧ EqTy D A ∧ EqTy D B ∧ finFreeD D A = true) ∧
      HasV D d B ∧ HasEs D es A B
  | .ClosureV ps b e, .FunctionType As B =>
    (FragTys D As ∧ FragTy D B) ∧ FunTyping.ok (.ClosureV ps b e) As B
  | .TupleV vs, .TupleType Ts => FragTy D (.TupleType Ts) ∧ HasVs D vs Ts
  | _, _ => False

/-- The values `vs` are of the types `Ts`. -/
def HasVs (D : List Data) : List Value → List Ty → Prop
  | [], [] => True
  | v :: vs, T :: Ts => HasV D v T ∧ HasVs D vs Ts
  | _, _ => False

/-- The values `vs` are all of the type `T`. -/
def HasVall (D : List Data) : List Value → Ty → Prop
  | [], _ => True
  | v :: vs, T => HasV D v T ∧ HasVall D vs T

/-- The entries `es` are of keys of the type `A` and values of the type `B`. -/
def HasEs (D : List Data) : List MapEntry → Ty → Ty → Prop
  | [], _, _ => True
  | .MapEntry k v :: es, A, B => HasV D k A ∧ HasV D v B ∧ HasEs D es A B
end

theorem hasEs_iff {D : List Data} {A B : Ty} : ∀ {es : List MapEntry},
    HasEs D es A B ↔ ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B
  | [] => by simp [HasEs]
  | .MapEntry k v :: es => by
    rw [HasEs, hasEs_iff (es := es), List.forall_mem_cons]
    simp only [entKey, entVal, and_assoc]

theorem hasVall_iff {D : List Data} {T : Ty} : ∀ {vs : List Value},
    HasVall D vs T ↔ ∀ v ∈ vs, HasV D v T
  | [] => by simp [HasVall]
  | v :: vs => by simp [HasVall, hasVall_iff (vs := vs)]

theorem hasVs_iff {D : List Data} : ∀ {vs : List Value} {Ts : List Ty},
    HasVs D vs Ts ↔ List.Forall₂ (HasV D) vs Ts
  | [], [] => by simp [HasVs]
  | [], _ :: _ => by simp [HasVs]
  | _ :: _, [] => by simp [HasVs]
  | v :: vs, T :: Ts => by simp [HasVs, hasVs_iff (vs := vs) (Ts := Ts)]

/-- A value of a type of bit-vectors is of the sign and of the width of the type, and in its
range. -/
theorem hasV_bv_inv {D : List Data} {s : Bool} {w' x : Int} {T : Ty}
    (h : HasV D (.BVV s w' x) T) :
    T = .BVType s w' ∧ 0 < w' ∧ 0 ≤ x ∧ x < 2 ^ w'.toNat := by
  cases T <;> try (simp [HasV] at h; done)
  case BVType t w =>
    simp only [HasV] at h
    obtain ⟨rfl, rfl, h⟩ := h
    exact ⟨rfl, h⟩

/-- Closes a goal with a value `h` of a type that has no such value. -/
macro "no_hasV " h:ident : tactic =>
  `(tactic| first
    | (have h' := (hasV_bv_inv $h).1; cases h'; done)
    | (simp [HasV] at $h:ident; done))

theorem hasV_bv {D : List Data} {v : Value} {s : Bool} {w : Int} (h : HasV D v (.BVType s w)) :
    ∃ x, v = .BVV s w x ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  cases v <;> try (simp [HasV] at h; done)
  case BVV t w' x =>
    obtain ⟨hT, hr⟩ := hasV_bv_inv h
    cases hT
    exact ⟨x, rfl, hr⟩

theorem hasV_bv_of {D : List Data} {s : Bool} {w x : Int} (hw : 0 < w) (h0 : 0 ≤ x)
    (hx : x < 2 ^ w.toNat) : HasV D (.BVV s w x) (.BVType s w) := by
  simp only [HasV]; exact ⟨trivial, trivial, hw, h0, hx⟩

/-- A value of the reals is a fraction in lowest terms with a positive denominator. -/
theorem hasV_real {D : List Data} {v : Value} (h : HasV D v .RealType) :
    ∃ q : ℚ, v = .RealV q.num q.den := by
  cases v <;> try no_hasV h
  case RealV n d =>
    simp only [HasV] at h
    obtain ⟨q, rfl, rfl⟩ := h
    exact ⟨q, rfl⟩

theorem hasV_real_of {D : List Data} (q : ℚ) : HasV D (.RealV q.num q.den) .RealType := by
  simp only [HasV]; exact ⟨q, rfl, rfl⟩

theorem ratOf_num_den (q : ℚ) : ratOf q.num q.den = q := by
  simp [ratOf, Rat.num_div_den]

theorem hasV_int {D : List Data} {v : Value} (h : HasV D v .IntegerType) : ∃ i, v = .IntV i := by
  cases v <;> first | exact ⟨_, rfl⟩ | no_hasV h

theorem hasV_bool {D : List Data} {v : Value} (h : HasV D v .BooleanType) :
    ∃ b, v = .BoolV b := by
  cases v <;> first | exact ⟨_, rfl⟩ | no_hasV h

/-- A value of a datatype is a constructor of it with values of the types of its fields. -/
theorem hasV_data {D : List Data} {v : Value} {s : Id} (h : HasV D v (.ADTType s [])) :
    ∃ c vs d i fs, v = .ADTV c [] vs ∧ findCtor D c = some (d, i, fs) ∧ d.name = s ∧
      List.Forall₂ (HasV D) vs (fs.map Prod.snd) := by
  cases v <;> try no_hasV h
  case ADTV c tps vs =>
    simp only [HasV] at h
    obtain ⟨rfl, d, i, fs, hc, hs, hvs⟩ := h
    exact ⟨c, vs, d, i, fs, rfl, hc, hs, hasVs_iff.mp hvs⟩

theorem hasV_adt {D : List Data} {c : Id} {vs : List Value} {d : Data} {i : Nat}
    {fs : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs))
    (hvs : List.Forall₂ (HasV D) vs (fs.map Prod.snd)) :
    HasV D (.ADTV c [] vs) (.ADTType d.name []) := by
  simp only [HasV]
  exact ⟨trivial, d, i, fs, hc, rfl, hasVs_iff.mpr hvs⟩

/-- A value of a type of tuples is a tuple of values of the types of its components. -/
theorem hasV_tuple {D : List Data} {v : Value} {Ts : List Ty} (h : HasV D v (.TupleType Ts)) :
    ∃ vs, v = .TupleV vs ∧ List.Forall₂ (HasV D) vs Ts := by
  cases v <;> try no_hasV h
  case TupleV vs =>
    simp only [HasV] at h
    exact ⟨vs, rfl, hasVs_iff.mp h.2⟩

theorem hasV_tuple_of {D : List Data} {vs : List Value} {Ts : List Ty}
    (hT : FragTy D (.TupleType Ts)) (hvs : List.Forall₂ (HasV D) vs Ts) :
    HasV D (.TupleV vs) (.TupleType Ts) := by
  simp only [HasV]
  exact ⟨hT, hasVs_iff.mpr hvs⟩

/-- A value of a type of sets is a set of that type, of elements of the type of its elements. -/
theorem hasV_set {D : List Data} {v : Value} {A : Ty} (h : HasV D v (.SetType A)) :
    ∃ B xs, v = .SetV B xs ∧ erase B = A ∧ FragTy D A ∧ ∀ x ∈ xs, HasV D x A := by
  cases v <;> try no_hasV h
  case SetV B xs =>
    simp only [HasV] at h
    obtain ⟨hB, hA, hxs⟩ := h
    exact ⟨B, xs, rfl, hB, hA.1, hasVall_iff.mp hxs⟩

/-- A set whose type erases to that of the elements of a type of sets is a value of that type,
when its elements are values of that type of elements. -/
theorem hasV_set_of' {D : List Data} {A B : Ty} {xs : List Value} (hB : erase B = A)
    (hA : FragTy D A) (hE : SetEl D A) (h : ∀ x ∈ xs, HasV D x A) :
    HasV D (.SetV B xs) (.SetType A) := by
  simp only [HasV]
  exact ⟨hB, ⟨hA, hE⟩, hasVall_iff.mpr h⟩

theorem hasV_set_of {D : List Data} {A : Ty} {xs : List Value} (hA : FragTy D A)
    (hE : SetEl D A) (h : ∀ x ∈ xs, HasV D x A) : HasV D (.SetV A xs) (.SetType A) :=
  hasV_set_of' (erase_frag hA) hA hE h

/-- The SMT value of a set does not depend on the refinements of the type of its elements. -/
theorem trV_retag {D : List Data} {A B : Ty} (xs : List Value) (hB : erase B = A)
    (hA : FragTy D A) : trV D (.SetV B xs) = trV D (.SetV A xs) := by
  simp only [trV, hB, erase_frag hA]

/-- A value of a type of maps is a map of that type, with a default and entries of the types of
its keys and of its values. -/
theorem hasV_map {D : List Data} {v : Value} {A B : Ty} (h : HasV D v (.MapType A B)) :
    ∃ A' B' es d, v = .MapV A' B' es d ∧ erase A' = A ∧ erase B' = B ∧ FragTy D A ∧ FragTy D B ∧
      KeyOk D A B ∧ HasV D d B ∧ ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B := by
  cases v <;> try no_hasV h
  case MapV A' B' es d =>
    simp only [HasV] at h
    obtain ⟨hA', hB', hA, hB, hk, hd, hes⟩ := h
    exact ⟨A', B', es, d, rfl, hA', hB', hA, hB, hk.1, hd, hasEs_iff.mp hes⟩

/-- The SMT value of a map does not depend on the refinements of the types of its keys and its
values. -/
theorem trV_map_retag {D : List Data} {A B A' B' : Ty} (es : List MapEntry) (d : Value)
    (hA' : erase A' = A) (hA : FragTy D A) :
    trV D (.MapV A' B' es d) = trV D (.MapV A B es d) := by
  simp only [trV, hA', erase_frag hA]

/-- The keys of a map of the bridge hold no map over Booleans or bit-vectors. -/
theorem hasV_map_finFree {D : List Data} {v : Value} {A B : Ty} (h : HasV D v (.MapType A B)) :
    finFreeD D A = true := by
  cases v <;> try no_hasV h
  case MapV A' B' es d =>
    simp only [HasV] at h
    exact h.2.2.2.2.1.2.2.2

theorem hasV_map_of' {D : List Data} {A B A' B' : Ty} {es : List MapEntry} {d : Value}
    (hA' : erase A' = A) (hB' : erase B' = B)
    (hA : FragTy D A) (hB : FragTy D B) (hk : KeyOk D A B) (hEA : EqTy D A) (hEB : EqTy D B)
    (hfk : finFreeD D A = true) (hd : HasV D d B)
    (h : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) :
    HasV D (.MapV A' B' es d) (.MapType A B) := by
  simp only [HasV]
  exact ⟨hA', hB', hA, hB, ⟨hk, hEA, hEB, hfk⟩, hd, hasEs_iff.mpr h⟩

theorem hasV_map_of {D : List Data} {A B : Ty} {es : List MapEntry} {d : Value}
    (hA : FragTy D A) (hB : FragTy D B) (hk : KeyOk D A B) (hEA : EqTy D A) (hEB : EqTy D B)
    (hfk : finFreeD D A = true) (hd : HasV D d B)
    (h : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) : HasV D (.MapV A B es d) (.MapType A B) := by
  simp only [HasV]
  exact ⟨erase_frag hA, erase_frag hB, hA, hB, ⟨hk, hEA, hEB, hfk⟩, hd, hasEs_iff.mpr h⟩

theorem hasV_fragTy {D : List Data} {v : Value} {T : Ty} (h : HasV D v T) : FragTy D T := by
  cases T <;> try (cases v <;> no_hasV h)
  case IntegerType => trivial
  case BooleanType => trivial
  case RealType => trivial
  case BVType s w =>
    obtain ⟨x, rfl, hw, _⟩ := hasV_bv h
    exact hw
  case StringType => trivial
  case ADTType s args =>
    cases args with
    | nil =>
      obtain ⟨c, vs, d, i, fs, _, hc, rfl, _⟩ := hasV_data h
      simp only [FragTy, findData]
      exact List.find?_isSome.mpr ⟨d, (findCtor_spec hc).1, by simp⟩
    | cons _ _ =>
      cases v <;> no_hasV h
  case SetType A =>
    cases v <;> try no_hasV h
    simp only [HasV] at h
    exact h.2.1
  case MapType A B =>
    cases v <;> try no_hasV h
    simp only [HasV] at h
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  case FunctionType As B =>
    cases v <;> try no_hasV h
    simp only [HasV] at h
    simpa only [FragTy] using h.1
  case TupleType Ts =>
    cases v <;> try no_hasV h
    simp only [HasV] at h
    exact h.1

/-! ## The sorts of the constructors -/

/-- The sort of a constructor of the sort `T` that still takes fields of the sorts `Us`. -/
def chainT (T : SmtType) : List SmtType → SmtType
  | [] => T
  | U :: Us => .DtcAppType U (chainT T Us)

theorem chainT_ne {T : SmtType} (h : T ≠ .None) : ∀ Us : List SmtType, chainT T Us ≠ .None
  | [] => h
  | _ :: _ => by simp [chainT]

theorem cons_value_rec_zero (T : SmtType) (d : SmtDatatype) : ∀ c : SmtDatatypeCons,
    __smtx_typeof_dt_cons_value_rec T (.sum c d) 0 = chainT T (consFields c)
  | .unit => by simp [__smtx_typeof_dt_cons_value_rec, consFields, chainT]
  | .cons U c => by
    simp [__smtx_typeof_dt_cons_value_rec, consFields, chainT, cons_value_rec_zero T d c]

theorem cons_value_rec (T : SmtType) : ∀ (d : SmtDatatype) (i : Nat),
    __smtx_typeof_dt_cons_value_rec T d i = ((ctorFields d i).map (chainT T)).getD .None
  | .null, i => by cases i <;> simp [__smtx_typeof_dt_cons_value_rec, ctorFields]
  | .sum c d, 0 => by simp [ctorFields, cons_value_rec_zero]
  | .sum c d, i + 1 => by
    simp [__smtx_typeof_dt_cons_value_rec, ctorFields, cons_value_rec T d i]

theorem cons_rec_zero (T : SmtType) (d : SmtDatatype) : ∀ c : SmtDatatypeCons,
    __smtx_typeof_dt_cons_rec T (.sum c d) 0 = chainT T (consFields c)
  | .unit => by simp [__smtx_typeof_dt_cons_rec, consFields, chainT]
  | .cons U c => by
    simp [__smtx_typeof_dt_cons_rec, consFields, chainT, cons_rec_zero T d c]

theorem cons_rec (T : SmtType) : ∀ (d : SmtDatatype) (i : Nat),
    __smtx_typeof_dt_cons_rec T d i = ((ctorFields d i).map (chainT T)).getD .None
  | .null, i => by cases i <;> simp [__smtx_typeof_dt_cons_rec, ctorFields]
  | .sum c d, 0 => by simp [ctorFields, cons_rec_zero]
  | .sum c d, i + 1 => by
    simp [__smtx_typeof_dt_cons_rec, ctorFields, cons_rec T d i]

theorem consFields_consT (D : List Data) : ∀ fs : List (Id × Ty),
    consFields (consT D fs) = fs.map fun f => trT D f.2
  | [] => rfl
  | f :: fs => by simp [consT, consFields, consFields_consT D fs]

theorem ctorFields_sumT (D : List Data) : ∀ (cs : List (Id × List (Id × Ty))) (i : Nat),
    ctorFields (sumT D cs) i = (cs[i]?).map fun k => k.2.map fun f => trT D f.2
  | [], i => by simp [sumT, ctorFields]
  | c :: cs, 0 => by simp [sumT, ctorFields, consFields_consT]
  | c :: cs, i + 1 => by simp [sumT, ctorFields, ctorFields_sumT D cs i]

/-- The sorts of the fields of the constructor of index `i` of a datatype of `D`. -/
theorem ctorFields_data {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) (i : Nat) :
    ctorFields (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl) i =
      (d.ctors[i]?).map fun k => k.2.map fun f => trT D f.2 := by
  rw [hD.resolved d hd, ctorFields_sumT]

/-! ## Equivalent values are the same value of Logos -/

section Equivalent
open Inox.Equivalent

theorem trV_equiv_k (D : List Data) : ∀ (k : Nat) (v w : Value), sizeOf v < k →
    equiv_value v w = true → trV D v = trV D w := by
  intro k
  induction k with
  | zero => intro v w h; omega
  | succ k ih =>
    intro v w hs h
    have hl : ∀ (vs ws : List Value), sizeOf vs ≤ k → equiv_values vs ws = true →
        trVl D vs = trVl D ws := by
      intro vs
      induction vs with
      | nil => intro ws _ h; cases ws <;> simp at h; rfl
      | cons a vs ihl =>
        intro ws hk h
        cases ws with
        | nil => simp at h
        | cons b ws =>
          simp only [values_cons, Bool.and_eq_true] at h
          simp only [List.cons.sizeOf_spec] at hk
          rw [trVl, trVl, ih a b (by omega) h.1, ihl ws (by omega) h.2]
    have hf : ∀ (vs ws : List Value), sizeOf vs ≤ k → equiv_values vs ws = true →
        ∀ f, trVs D f vs = trVs D f ws := by
      intro vs
      induction vs with
      | nil => intro ws _ h f; cases ws <;> simp at h; rfl
      | cons a vs ihl =>
        intro ws hk h f
        cases ws with
        | nil => simp at h
        | cons b ws =>
          simp only [values_cons, Bool.and_eq_true] at h
          simp only [List.cons.sizeOf_spec] at hk
          rw [trVs, trVs, ih a b (by omega) h.1, ihl ws (by omega) h.2]
    have he : ∀ (xs ys : List MapEntry), sizeOf xs ≤ k → equiv_map xs ys = true →
        trEs D xs = trEs D ys := by
      intro xs
      induction xs with
      | nil => intro ys _ h; cases ys <;> simp at h; rfl
      | cons a xs ihl =>
        intro ys hk h
        cases ys with
        | nil => simp at h
        | cons b ys =>
          cases a; cases b
          simp only [map_cons, Bool.and_eq_true] at h
          simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hk
          rw [trEs, trEs, ih _ _ (by omega) h.1.1, ih _ _ (by omega) h.1.2,
            ihl ys (by omega) h.2]
    revert hs
    refine eqv_elim (motive := fun v w => sizeOf v < k + 1 → trV D v = trV D w) v w h
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v _ _; rfl
    · intro vs ws h hs
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [trV]; rw [hl vs ws (by omega) h]
      split
      · exact hf vs ws (by omega) h _
      · rfl
    · intro ps b tys vars qs c tys2 vars2 pairs h1 h2 _
      simp only [trV]
      rw [funCode_same (.step (ev_closure h1 h2))]
    · intro t u xs ys hb h hs
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [trV]; rw [hl xs ys (by omega) h, hb]
    · intro t u xs ys _ _ _; simp only [trV]
    · intro kt t kt2 t2 xs ys d e hk _ hm hd hs
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [trV]; rw [he xs ys (by omega) hm, ih d e (by omega) hd, hk]
    · intro c tps vs ws h hs
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [trV]
      split
      · exact hf vs ws (by omega) h _
      · rfl
    · intros; simp only [trV]

/-- Equivalent values are the same value of Logos. -/
theorem trV_equiv (D : List Data) {v w : Value} (h : equiv_value v w = true) :
    trV D v = trV D w :=
  trV_equiv_k D _ v w (Nat.lt_succ_self _) h

/-- Values of the same class are the same value of Logos. -/
theorem trV_same (D : List Data) {v w : Value} (h : Inox.Classes.Same v w) :
    trV D v = trV D w := by
  induction h with
  | step h => exact trV_equiv D h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Equivalent

/-! ## Applications of constructors -/

/-- The value `f` applied to the values `as`, one at a time. -/
def applyVs (f : SmtValue) (as : List SmtValue) : SmtValue := as.foldl .Apply f

theorem trVs_eq (D : List Data) : ∀ (vs : List Value) (f : SmtValue),
    trVs D f vs = applyVs f (vs.map (trV D))
  | [], f => by simp [trVs, applyVs]
  | v :: vs, f => by
    rw [trVs, trVs_eq D vs]
    simp [applyVs]

theorem applyVs_snoc (f : SmtValue) (as : List SmtValue) (a : SmtValue) :
    applyVs f (as ++ [a]) = .Apply (applyVs f as) a := by
  simp [applyVs]

theorem typeof_applyVs {T0 : SmtType} : ∀ (as : List SmtValue) (Us : List SmtType)
    (f : SmtValue), __smtx_typeof_value f = chainT T0 Us →
    List.Forall₂ (fun a U => __smtx_typeof_value a = U ∧ U ≠ .None) as Us →
    __smtx_typeof_value (applyVs f as) = T0
  | [], [], f, hf, _ => hf
  | a :: as, U :: Us, f, hf, .cons ⟨ha, hU⟩ hs => by
    apply typeof_applyVs as Us (.Apply f a) _ hs
    simp [__smtx_typeof_value, __smtx_typeof_apply_value, __smtx_typeof_guard, native_ite,
      native_Teq, hf, ha, hU, chainT]

theorem canonical_applyVs (uc : SmtUSortDom) : ∀ (as : List SmtValue) (f : SmtValue),
    __smtx_value_canonical uc f = true → (∀ a ∈ as, __smtx_value_canonical uc a = true) →
    __smtx_value_canonical uc (applyVs f as) = true
  | [], f, hf, _ => hf
  | a :: as, f, hf, h => by
    apply canonical_applyVs uc as (.Apply f a) _ (fun b hb => h b (.tail _ hb))
    simp [__smtx_value_canonical, native_and, hf, h a (.head _)]

theorem head_applyVs : ∀ (as : List SmtValue) (f : SmtValue),
    __smtx_apply_head_value (applyVs f as) = __smtx_apply_head_value f
  | [], _ => rfl
  | a :: as, f => by
    have := head_applyVs as (.Apply f a)
    simpa [applyVs, __smtx_apply_head_value] using this

theorem data_eq_of_name {D : List Data} (hD : (D.map (·.name)).Nodup) {d d' : Data}
    (hd : d ∈ D) (hd' : d' ∈ D) (h : d.name = d'.name) : d = d' := by
  have h1 := findData_of_mem hD hd
  have h2 := findData_of_mem hD hd'
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-! ## The values of the types are values of their sorts -/

/-- What the SMT value of a value `v` of type `T` is: a canonical value of the sort of `T`. -/
def ValueOk (D : List Data) (uc : SmtUSortDom) (v : Value) (T : Ty) : Prop :=
  __smtx_typeof_value (trV D v) = trT D T ∧ __smtx_value_canonical uc (trV D v) = true

theorem agrees_adt {D : List Data} (hD : DataOk D) (uc : SmtUSortDom) {c : Id}
    {vs : List Value} {d : Data} {i : Nat} {fs : List (Id × Ty)}
    (hc : findCtor D c = some (d, i, fs))
    (ih : List.Forall₂ (ValueOk D uc) vs (fs.map Prod.snd)) :
    ValueOk D uc (.ADTV c [] vs) (.ADTType d.name []) := by
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  have hfs : ∀ f ∈ fs, FragTy D f.2 := hD.fields d hd (c, fs) (List.mem_of_getElem? hi)
  simp only [ValueOk, trV, hc, trVs_eq, trT_data hD hd]
  refine ⟨?_, ?_⟩
  · apply typeof_applyVs (Us := fs.map fun f => trT D f.2)
    · simp only [__smtx_typeof_value, cons_value_rec, ctorFields_data hD hd, hi, Option.map_some,
        Option.getD_some]
    · clear hi hc
      induction fs generalizing vs with
      | nil => cases ih; exact .nil
      | cons f fs ihf =>
        cases ih with
        | cons h hs =>
          exact .cons ⟨h.1, trT_ne hD (hfs f (.head _))⟩
            (ihf hs fun g hg => hfs g (.tail _ hg))
  · apply canonical_applyVs uc _ _ (by simp [__smtx_value_canonical])
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    clear hi hc hfs
    generalize fs.map Prod.snd = Ts at ih
    induction ih with
    | nil => cases hv
    | cons h _ ihf =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact h.2
      · exact ihf hv'

theorem typeof_trVl {D : List Data} : ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ (fun v T => __smtx_typeof_value (trV D v) = trT D T) vs Ts →
    (vs.map (trV D)).map __smtx_typeof_value = Ts.map (trT D)
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [List.map_cons, h, typeof_trVl hs]

/-- The SMT value of a tuple of values that are of the sorts of the types `Ts`: the constructor
of the datatype of these sorts, applied to the values. -/
theorem trV_tuple_of {D : List Data} {vs : List Value} {Ts : List Ty} {d : Data}
    (hd : findTuple D (trTs D Ts) = some d)
    (hty : List.Forall₂ (fun v T => __smtx_typeof_value (trV D v) = trT D T) vs Ts) :
    trV D (.TupleV vs) = applyVs (.DtCons (nm d.name) d.decl 0) (vs.map (trV D)) := by
  have hkey : (trVl D vs).map __smtx_typeof_value = trTs D Ts := by
    rw [trVl_eq, trTs_eq]
    exact typeof_trVl hty
  simp only [trV, hkey, hd, trVs_eq]

theorem agrees_tuple {D : List Data} (hD : DataOk D) (uc : SmtUSortDom) {vs : List Value}
    {Ts : List Ty} (hT : FragTy D (.TupleType Ts)) (ih : List.Forall₂ (ValueOk D uc) vs Ts) :
    ValueOk D uc (.TupleV vs) (.TupleType Ts) := by
  obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple hT
  have hty : List.Forall₂ (fun v T => __smtx_typeof_value (trV D v) = trT D T) vs Ts :=
    ih.imp fun _ _ h => h.1
  simp only [ValueOk, trV_tuple_of hf hty, hT']
  refine ⟨?_, ?_⟩
  · apply typeof_applyVs (Us := trTs D Ts)
    · simp only [__smtx_typeof_value, cons_value_rec, (tupSorts_spec hs).2, Option.map_some,
        Option.getD_some]
    · rw [trTs_eq]
      clear hf hs hT' hty hT
      induction ih with
      | nil => exact .nil
      | cons h _ ihf =>
        exact .cons ⟨h.1, trT_ne hD (hTs _ (.head _))⟩ (ihf fun T hT => hTs T (.tail _ hT))
  · apply canonical_applyVs uc _ _ (by simp [__smtx_value_canonical])
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    clear hf hs hT' hty hT hTs
    induction ih with
    | nil => cases hv
    | cons h _ ihf =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact h.2
      · exact ihf hv'

theorem forall₂_imp_mem {α β : Type} {R Q : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b, R a b → Q a b) → List.Forall₂ Q l m
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, .cons h hs, f =>
    .cons (f _ (.head _) _ h) (forall₂_imp_mem hs fun a ha => f a (.tail _ ha))

/-- The string of the characters `cs` of the semantics, which are below `196608` as those of
Logos are,, is a canonical
string of Logos. -/
theorem str_ok (uc : SmtUSortDom) : ∀ cs : List Int, (∀ c ∈ cs, 0 ≤ c ∧ c < 196608) →
    __smtx_typeof_seq_value (native_pack_string (cs.map Int.toNat)) = .Seq .Char ∧
      __smtx_seq_canonical uc (native_pack_string (cs.map Int.toNat)) = true
  | [], _ => by simp [native_pack_string, native_pack_seq, __smtx_typeof_seq_value,
      __smtx_seq_canonical]
  | c :: cs, h => by
    have ih := str_ok uc cs fun c hc => h c (.tail _ hc)
    have hc : c.toNat < 196608 := by have := h c (.head _); omega
    obtain ⟨ih1, ih2⟩ := ih
    simp only [native_pack_string, List.map_cons, native_pack_seq] at ih1 ih2 ⊢
    simp only [__smtx_typeof_seq_value, __smtx_seq_canonical, __smtx_typeof_value,
      __smtx_value_canonical, ih1, ih2]
    simp [native_char_valid, hc, native_ite, native_Teq, native_and]

/-- Strings of characters of the semantics are the same string of Logos only if they are the
same. -/
theorem str_inj : ∀ (a b : List Int), (∀ c ∈ a, 0 ≤ c ∧ c < 196608) →
    (∀ c ∈ b, 0 ≤ c ∧ c < 196608) →
    native_pack_string (a.map Int.toNat) = native_pack_string (b.map Int.toNat) → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [native_pack_string, native_pack_seq] at h
  | _ :: _, [], _, _, h => by simp [native_pack_string, native_pack_seq] at h
  | x :: a, y :: b, ha, hb, h => by
    simp only [native_pack_string, List.map_cons, native_pack_seq] at h
    injection h with h1 h2
    injection h1 with h3
    have hx := ha x (.head _)
    have hy := hb y (.head _)
    have hxy : x = y := by have h4 : x.toNat = y.toNat := h3; omega
    rw [hxy, str_inj a b (fun c hc => ha c (.tail _ hc)) (fun c hc => hb c (.tail _ hc)) h2]

/-- A canonical string of Logos is that of characters of the semantics. -/
theorem str_inv (uc : SmtUSortDom) : ∀ q : SmtSeq, __smtx_typeof_seq_value q = .Seq .Char →
    __smtx_seq_canonical uc q = true →
    ∃ cs : List Int, (∀ c ∈ cs, 0 ≤ c ∧ c < 196608) ∧ q = native_pack_string (cs.map Int.toNat)
  | .empty T, h, _ => by
    simp only [__smtx_typeof_seq_value, SmtType.Seq.injEq] at h
    subst h
    exact ⟨[], by simp, by simp [native_pack_string, native_pack_seq]⟩
  | .cons v vs, h, hc => by
    have hvs : __smtx_typeof_seq_value vs = .Seq .Char ∧ __smtx_typeof_value v = .Char := by
      by_cases hEq : native_Teq (SmtType.Seq (__smtx_typeof_value v)) (__smtx_typeof_seq_value vs)
      · have h1 : __smtx_typeof_seq_value vs = .Seq .Char := by
          simpa [__smtx_typeof_seq_value, native_ite, hEq] using h
        have h2 : SmtType.Seq (__smtx_typeof_value v) = __smtx_typeof_seq_value vs := by
          simpa [native_Teq] using hEq
        rw [h1] at h2
        exact ⟨h1, SmtType.Seq.inj h2⟩
      · simp [__smtx_typeof_seq_value, native_ite, hEq] at h
    obtain ⟨c, rfl, hcv⟩ := char_value_canonical hvs.2
    simp only [__smtx_seq_canonical, native_and, Bool.and_eq_true] at hc
    obtain ⟨cs, hcs, rfl⟩ := str_inv uc vs hvs.1 hc.2
    refine ⟨((c : Nat) : Int) :: cs, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have h0 : (c : Nat) < 196608 := by simpa [native_char_valid] using hcv
        exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h0⟩
      · exact hcs x hx
    · simp [native_pack_string, native_pack_seq]

theorem agrees_k {D : List Data} (hD : DataOk D) (uc : SmtUSortDom) :
    ∀ (k : Nat) (v : Value) (T : Ty), sizeOf v < k → HasV D v T → ValueOk D uc v T
  | 0, _, _, h, _ => by omega
  | k + 1, v, T, hk, h => by
    rcases fragTy_cases (hasV_fragTy h) with
      rfl | rfl | rfl | ⟨s, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    rotate_right 2
    · cases v <;> try no_hasV h
      exact ⟨rfl, rfl⟩
    · obtain ⟨vs, rfl, hvs⟩ := hasV_tuple h
      exact agrees_tuple hD uc (hasV_fragTy h) (forall₂_imp_mem hvs fun a ha b hab =>
        agrees_k hD uc k a b (by
          have := List.sizeOf_lt_of_mem ha
          simp only [Value.TupleV.sizeOf_spec] at hk
          omega) hab)
    · obtain ⟨i, rfl⟩ := hasV_int h
      exact ⟨rfl, rfl⟩
    · obtain ⟨b, rfl⟩ := hasV_bool h
      exact ⟨rfl, rfl⟩
    · obtain ⟨q, rfl⟩ := hasV_real h
      exact ⟨rfl, rfl⟩
    · obtain ⟨x, rfl, hw, h0, hx⟩ := hasV_bv h
      have hp : native_int_pow2 w = 2 ^ w.toNat := by
        simp [native_int_pow2, native_zexp_total, Int.not_lt.mpr (Int.le_of_lt hw)]
      have hm : native_zeq x (native_mod_total x (native_int_pow2 w)) = true := by
        simp [native_zeq, native_mod_total, hp, Int.emod_eq_of_lt h0 hx]
      have hz : native_zleq 0 w = true := by simp [native_zleq, Int.le_of_lt hw]
      refine ⟨?_, ?_⟩
      · simp [trV, trT, __smtx_typeof_value, native_ite, native_and, hz, hm, native_int_to_nat]
      · simp [trV, __smtx_value_canonical, native_ite, hz, hm]
    · cases v <;> try no_hasV h
      simp only [ValueOk, trV, trT, __smtx_typeof_value, __smtx_value_canonical]
      exact str_ok uc _ (by simpa only [HasV] using h)
    · obtain ⟨c, vs, d', i, fs, rfl, hc, hs, hvs⟩ := hasV_data h
      rw [← hs]
      exact agrees_adt hD uc hc (forall₂_imp_mem hvs fun a ha b hab => agrees_k hD uc k a b (by
        have := List.sizeOf_lt_of_mem ha
        simp only [Value.ADTV.sizeOf_spec] at hk
        omega) hab)
    · obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set h
      have hall : ∀ w ∈ xs.map (trV D), __smtx_typeof_value w = trT D A ∧
          __smtx_value_canonical uc w = true := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        exact agrees_k hD uc k x A (by
          have := List.sizeOf_lt_of_mem hx
          simp only [Value.SetV.sizeOf_spec] at hk
          omega) (hxs x hx)
      simp only [ValueOk, trV, trT, trVl_eq, hB]
      refine ⟨?_, setOf_value_canonical uc _ _ fun w hw => (hall w hw).2⟩
      simp only [__smtx_typeof_value, setOf_typeof _ _ fun w hw => (hall w hw).1,
        __smtx_map_to_set_type]
    · obtain ⟨A', B', es, d, rfl, hA', -, hA, hB, hkA, hd, hes⟩ := hasV_map h
      have hsz : ∀ e ∈ es, sizeOf (entKey e) < k ∧ sizeOf (entVal e) < k := by
        intro e he
        have := sizeOf_entries he
        simp only [Value.MapV.sizeOf_spec] at hk
        omega
      have hdk : sizeOf d < k := by simp only [Value.MapV.sizeOf_spec] at hk; omega
      have hdo := agrees_k hD uc k d B hdk hd
      have hent : ∀ e ∈ trEs D es, __smtx_typeof_value e.1 = trT D A ∧
          __smtx_typeof_value e.2 = trT D B ∧ __smtx_value_canonical uc e.1 = true ∧
          __smtx_value_canonical uc e.2 = true := by
        rw [trEs_eq]
        intro p hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        have h1 := agrees_k hD uc k _ A (hsz e he).1 (hes e he).1
        have h2 := agrees_k hD uc k _ B (hsz e he).2 (hes e he).2
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      simp only [ValueOk, trV, trT, hA']
      rcases hkA with hkA | ⟨hfin, hsimp⟩
      swap
      · exact mapV_fin_ok uc hfin hsimp hdo.1 hdo.2 fun e he => ⟨(hent e he).2.1, (hent e he).2.2.2⟩
      have hdc : __smtx_map_canonical uc (.default (trT D A) (trV D d)) = true := by
        simp [__smtx_map_canonical, __smtx_map_default_canonical, native_and, native_ite, hkA.finite uc,
          hdo.2]
      rw [mapV_inf hkA.finKey]
      refine ⟨?_, mapOf_value_canonical uc _ _ hdc _ fun e he =>
        ⟨(hent e he).2.2.1, (hent e he).2.2.2⟩⟩
      simp only [__smtx_typeof_value]
      exact mapOf_typeof _ _ _ hdo.1 _ fun e he => ⟨(hent e he).1, (hent e he).2.1⟩

theorem agrees_trV {D : List Data} (hD : DataOk D) (uc : SmtUSortDom) (v : Value) (T : Ty)
    (h : HasV D v T) : ValueOk D uc v T :=
  agrees_k hD uc _ v T (Nat.lt_succ_self _) h

theorem typed_trV {D : List Data} (hD : DataOk D) (M : SmtModel) (s : native_String) {v : Value}
    {T : Ty} (h : HasV D v T) : Typed M (s, trT D T) (trV D v) :=
  ⟨(agrees_trV hD M.usortDom v T h).1, (agrees_trV hD M.usortDom v T h).2⟩

theorem trV_ne {D : List Data} (hD : DataOk D) {v : Value} {T : Ty} (h : HasV D v T) :
    trV D v ≠ .NotValue := by
  intro e
  have := (agrees_trV hD default v T h).1
  rw [e] at this
  exact trT_ne hD (hasV_fragTy h) this.symm

theorem applyVs_inj : ∀ (as bs : List SmtValue) (f g : SmtValue), as.length = bs.length →
    applyVs f as = applyVs g bs → f = g ∧ as = bs
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | a :: as, b :: bs, f, g, hl, h => by
    obtain ⟨h1, h2⟩ := applyVs_inj as bs (.Apply f a) (.Apply g b) (by simpa using hl)
      (by simpa [applyVs] using h)
    cases h1
    exact ⟨rfl, by rw [h2]⟩
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

/-- Two values of datatypes are the same SMT value when they are of the same constructor, with
fields that are the same SMT values. -/
theorem trV_adt_eq {D : List Data} (hD : DataOk D) {c c' : Id} {xs ys : List Value}
    {d d' : Data} {i i' : Nat} {fs fs' : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs))
    (hc' : findCtor D c' = some (d', i', fs')) (hl : xs.length = fs.length)
    (hl' : ys.length = fs'.length) :
    trV D (.ADTV c [] xs) = trV D (.ADTV c' [] ys) ↔
      c = c' ∧ xs.map (trV D) = ys.map (trV D) := by
  simp only [trV, hc, hc', trVs_eq]
  constructor
  · intro h
    have hh := congrArg __smtx_apply_head_value h
    rw [head_applyVs, head_applyVs] at hh
    simp only [__smtx_apply_head_value, SmtValue.DtCons.injEq] at hh
    obtain ⟨hn, _, rfl⟩ := hh
    have hdd := data_eq_of_name hD.nodup (findCtor_spec hc).1 (findCtor_spec hc').1 (nm_inj hn)
    subst hdd
    have h1 := (findCtor_spec hc).2
    rw [(findCtor_spec hc').2] at h1
    cases h1
    exact ⟨rfl, (applyVs_inj _ _ _ _ (by simp [hl, hl']) h).2⟩
  · rintro ⟨rfl, hm⟩
    rw [hc] at hc'
    cases hc'
    rw [hm]

/-- The SMT value of a tuple of a type: the constructor of the datatype of the sorts of its
components, applied to the values. -/
theorem trV_tuple {D : List Data} (hD : DataOk D) {vs : List Value} {Ts : List Ty} {d : Data}
    (hd : findTuple D (trTs D Ts) = some d) (hvs : List.Forall₂ (HasV D) vs Ts) :
    trV D (.TupleV vs) = applyVs (.DtCons (nm d.name) d.decl 0) (vs.map (trV D)) :=
  trV_tuple_of hd (hvs.imp fun _ _ h => (agrees_trV hD default _ _ h).1)

/-- Two tuples of a type are the same SMT value when their components are. -/
theorem trV_tuple_eq {D : List Data} (hD : DataOk D) {xs ys : List Value} {Ts : List Ty}
    (hT : FragTy D (.TupleType Ts)) (hxs : List.Forall₂ (HasV D) xs Ts)
    (hys : List.Forall₂ (HasV D) ys Ts) :
    trV D (.TupleV xs) = trV D (.TupleV ys) ↔ xs.map (trV D) = ys.map (trV D) := by
  obtain ⟨_, d, hf, _, _, _⟩ := fragTy_tuple hT
  rw [trV_tuple hD hf hxs, trV_tuple hD hf hys]
  exact ⟨fun h => (applyVs_inj _ _ _ _ (by simp [hxs.length_eq, hys.length_eq]) h).2,
    fun h => by rw [h]⟩

/-- Two sets of a type are the same SMT value when their elements are the same SMT values. -/
theorem trV_set_eq {D : List Data} (hD : DataOk D) {A : Ty} (hA : FragTy D A) {xs ys : List Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hys : ∀ y ∈ ys, HasV D y A) :
    trV D (.SetV A xs) = trV D (.SetV A ys) ↔
      ∀ w, w ∈ xs.map (trV D) ↔ w ∈ ys.map (trV D) := by
  have hcx : ∀ w ∈ xs.map (trV D), __smtx_value_canonical default w = true := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD default x A (hxs x hx)).2
  have hcy : ∀ w ∈ ys.map (trV D), __smtx_value_canonical default w = true := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD default y A (hys y hy)).2
  simp only [trV, trVl_eq, erase_frag hA, SmtValue.Set.injEq]
  exact ⟨fun h => setOf_inj default _ hcx hcy h, fun h => setOf_ext default _ hcx hcy h⟩

/-! ## The values of the sorts are values of the types -/

/-- The sort of a constructor, applied to some of its fields or to all. -/
def IsChain : SmtType → Prop
  | .DtcAppType _ _ => True
  | .Datatype _ _ => True
  | _ => False

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β} {a : α}
    {b : β}, List.Forall₂ R as bs → R a b → List.Forall₂ R (as ++ [a]) (bs ++ [b])
  | [], [], _, _, _, h => .cons h .nil
  | _ :: _, _ :: _, _, _, .cons h hs, h' => .cons h (forall₂_snoc hs h')

/-- A value of the sort of a constructor is a constructor applied to values of the sorts of its
first fields. -/
theorem spine_inv : ∀ w : SmtValue, IsChain (__smtx_typeof_value w) →
    ∃ s dd i as fs, w = applyVs (.DtCons s dd i) as ∧
      ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) i = some fs ∧
      __smtx_typeof_value w = chainT (.Datatype s dd) (fs.drop as.length) ∧
      List.Forall₂ (fun a U => __smtx_typeof_value a = U) as (fs.take as.length)
  | .DtCons s dd i, h => by
    simp only [__smtx_typeof_value, cons_value_rec] at h ⊢
    cases hf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) i with
    | none => simp [hf, IsChain] at h
    | some fs => exact ⟨s, dd, i, [], fs, rfl, hf, by simp, by simp⟩
  | .Apply f a, h => by
    cases hft : __smtx_typeof_value f <;>
      simp only [__smtx_typeof_value, __smtx_typeof_apply_value, hft, IsChain] at h
    rename_i A B
    by_cases hA : A = .None
    · simp [__smtx_typeof_guard, native_ite, native_Teq, hA] at h
    by_cases hAa : A = __smtx_typeof_value a
    · have hty : __smtx_typeof_value (.Apply f a) = B := by
        simp [__smtx_typeof_value, __smtx_typeof_apply_value, hft, __smtx_typeof_guard,
          native_ite, native_Teq, hA, ← hAa]
      obtain ⟨s, dd, i, as, fs, rfl, hfs, hch, hall⟩ := spine_inv f (by rw [hft]; trivial)
      rw [hft] at hch
      cases hdrop : fs.drop as.length with
      | nil => rw [hdrop] at hch; cases hch
      | cons U rest =>
        rw [hdrop] at hch
        simp only [chainT, SmtType.DtcAppType.injEq] at hch
        obtain ⟨rfl, rfl⟩ := hch
        have hlt : as.length < fs.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
        have hget : fs[as.length]? = some A := by
          have := congrArg List.head? hdrop
          simpa [List.head?_drop] using this
        refine ⟨s, dd, i, as ++ [a], fs, (applyVs_snoc _ _ _).symm, hfs, ?_, ?_⟩
        · rw [hty]
          have : fs.drop (as ++ [a]).length = rest := by
            have := congrArg List.tail hdrop
            simpa [List.tail_drop] using this
          rw [this]
        · have : fs.take (as ++ [a]).length = fs.take as.length ++ [A] := by
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
            rw [List.take_add_one, hget]; rfl
          rw [this]
          exact forall₂_snoc hall hAa.symm
    · simp [__smtx_typeof_guard, native_ite, native_Teq, hA, hAa] at h
  | .Map m, h => by
    rcases typeof_map_value_shape m with ⟨T, U, hm⟩ | hm <;>
      simp [__smtx_typeof_value, hm, IsChain] at h
  | .Set m, h => by
    rcases typeof_map_value_shape m with ⟨T, U, hm⟩ | hm
    · simp only [__smtx_typeof_value, hm, __smtx_map_to_set_type] at h
      split at h <;> simp [IsChain] at h
    · simp [__smtx_typeof_value, hm, __smtx_map_to_set_type, IsChain] at h
  | .Seq q, h => by
    rcases typeof_seq_value_shape q with ⟨T, hm⟩ | hm <;>
      simp [__smtx_typeof_value, hm, IsChain] at h
  | .Binary w n, h => by
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp [IsChain] at h
  | .Char c, h => by
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp [IsChain] at h
  | .NotValue, h | .Boolean _, h | .Numeral _, h | .Real _, h | .Fun _ _ _, h | .UValue _ _, h
  | .RegLan _, h => by simp [__smtx_typeof_value, IsChain] at h

theorem sizeOf_applyVs_le : ∀ (as : List SmtValue) (f : SmtValue),
    sizeOf f ≤ sizeOf (applyVs f as)
  | [], _ => Nat.le_refl _
  | a :: as, f => by
    have := sizeOf_applyVs_le as (.Apply f a)
    simp only [applyVs, List.foldl_cons, SmtValue.Apply.sizeOf_spec] at this ⊢
    omega

theorem sizeOf_applyVs_lt : ∀ (as : List SmtValue) (f : SmtValue), ∀ a ∈ as,
    sizeOf a < sizeOf (applyVs f as)
  | b :: as, f, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · have := sizeOf_applyVs_le as (.Apply f a)
      simp only [applyVs, List.foldl_cons, SmtValue.Apply.sizeOf_spec] at this ⊢
      omega
    · exact sizeOf_applyVs_lt as (.Apply f b) a ha'

theorem exists_values {D : List Data} : ∀ {as : List SmtValue} {fs : List (Id × Ty)},
    List.Forall₂ (fun a f => ∃ v, HasV D v f.2 ∧ a = trV D v) as fs →
    ∃ vs, List.Forall₂ (HasV D) vs (fs.map Prod.snd) ∧ as = vs.map (trV D)
  | [], [], _ => ⟨[], .nil, rfl⟩
  | _ :: _, _ :: _, .cons ⟨v, hv, rfl⟩ hs => by
    obtain ⟨vs, hvs, rfl⟩ := exists_values hs
    exact ⟨v :: vs, .cons hv hvs, rfl⟩

theorem exists_all {D : List Data} {A : Ty} : ∀ {ws : List SmtValue},
    (∀ w ∈ ws, ∃ v, HasV D v A ∧ w = trV D v) →
    ∃ xs : List Value, (∀ x ∈ xs, HasV D x A) ∧ ws = xs.map (trV D)
  | [], _ => ⟨[], ⟨fun _ h => (nomatch h), rfl⟩⟩
  | w :: ws, h => by
    obtain ⟨v, hv, rfl⟩ := h w (.head _)
    obtain ⟨xs, hxs, rfl⟩ := exists_all fun x hx => h x (.tail _ hx)
    refine ⟨v :: xs, fun x hx => ?_, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hv
    · exact hxs x hx'

theorem canonical_applyVs_inv (uc : SmtUSortDom) : ∀ (as : List SmtValue) (f : SmtValue),
    __smtx_value_canonical uc (applyVs f as) = true →
    __smtx_value_canonical uc f = true ∧ ∀ a ∈ as, __smtx_value_canonical uc a = true
  | [], _, h => ⟨h, by simp⟩
  | a :: as, f, h => by
    obtain ⟨h1, h2⟩ := canonical_applyVs_inv uc as (.Apply f a) h
    simp only [__smtx_value_canonical, native_and, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h1.2
    · exact h2 b hb'

theorem exists_entries {D : List Data} {A B : Ty} : ∀ {ps : List (SmtValue × SmtValue)},
    (∀ p ∈ ps, (∃ v, HasV D v A ∧ p.1 = trV D v) ∧ ∃ v, HasV D v B ∧ p.2 = trV D v) →
    ∃ es : List MapEntry, (∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) ∧
      ps = trEs D es
  | [], _ => ⟨[], (fun _ h => nomatch h), rfl⟩
  | p :: ps, h => by
    obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := h p (.head _)
    obtain ⟨es, hes, rfl⟩ := exists_entries fun q hq => h q (.tail _ hq)
    refine ⟨.MapEntry a b :: es, fun e he => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨ha, hb⟩
      · exact hes e he'
    · obtain ⟨p1, p2⟩ := p
      simp only at h1 h2
      simp [trEs, h1, h2]

mutual
/-- No real is in the type: it is not the reals, nor the sets of such a type. -/
def NoReal : Ty → Prop
  | .RealType => False
  | .FunctionType _ _ => False
  | .SetType A => NoReal A
  | .MapType A B => NoReal A ∧ NoReal B
  | .TupleType Ts => NoReals Ts
  | _ => True
/-- No real is in the types `Ts`. -/
def NoReals : List Ty → Prop
  | [] => True
  | T :: Ts => NoReal T ∧ NoReals Ts
end

theorem noReals_iff : ∀ {Ts : List Ty}, NoReals Ts ↔ ∀ T ∈ Ts, NoReal T
  | [] => by simp [NoReals]
  | T :: Ts => by simp [NoReals, noReals_iff (Ts := Ts)]

theorem exists_tuple {D : List Data} : ∀ {as : List SmtValue} {Ts : List Ty},
    List.Forall₂ (fun a T => ∃ v, HasV D v T ∧ a = trV D v) as Ts →
    ∃ vs, List.Forall₂ (HasV D) vs Ts ∧ as = vs.map (trV D)
  | [], [], _ => ⟨[], .nil, rfl⟩
  | _ :: _, _ :: _, .cons ⟨v, hv, rfl⟩ hs => by
    obtain ⟨vs, hvs, rfl⟩ := exists_tuple hs
    exact ⟨v :: vs, .cons hv hvs, rfl⟩

/-- No datatype has a field with a real. -/
def RealFree (D : List Data) : Prop := ∀ d ∈ D, ∀ c ∈ d.ctors, ∀ f ∈ c.2, NoReal f.2

/-- The types of `N` are without reals and functions, also in the fields of their datatypes: `N` holds
of the parts of its types. -/
structure InvClosed (D : List Data) (N : Ty → Prop) : Prop where
  real : ¬ N .RealType
  fn : ∀ As B, ¬ N (.FunctionType As B)
  set : ∀ A, N (.SetType A) → N A
  map : ∀ A B, N (.MapType A B) → N A ∧ N B
  tuple : ∀ Ts, N (.TupleType Ts) → ∀ T ∈ Ts, N T
  data : ∀ d ∈ D, N (.ADTType d.name []) → ∀ c ∈ d.ctors, ∀ f ∈ c.2, N f.2

theorem invClosed_noReal {D : List Data} (hR : RealFree D) : InvClosed D NoReal where
  real := id
  fn _ _ := id
  set _ := id
  map _ _ := id
  tuple _ h := noReals_iff.mp (by simpa only [NoReal] using h)
  data d hd _ := hR d hd

theorem typed_inv_k {D : List Data} (hD : DataOk D) {N : Ty → Prop} (hN : InvClosed D N)
    (uc : SmtUSortDom) : ∀ (k : Nat) (w : SmtValue),
    sizeOf w < k → ∀ T, FragTy D T → N T → __smtx_typeof_value w = trT D T →
    __smtx_value_canonical uc w = true → ∃ v, HasV D v T ∧ w = trV D v
  | 0, _, h, _, _, _, _, _ => by omega
  | k + 1, w, hk, T, hT, hne, hw, hcw => by
    rcases fragTy_cases hT with
      rfl | rfl | rfl | ⟨sg, u, hu, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, hA, hB, hkA, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    rotate_right 2
    · exact absurd hne (hN.fn _ _)
    · obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple hT
      rw [hT'] at hw
      obtain ⟨s, dd, i, as, fs, rfl, hfs, hch, hall⟩ := spine_inv w (by rw [hw]; trivial)
      rw [hw] at hch
      cases hdrop : fs.drop as.length with
      | cons U rest => rw [hdrop] at hch; cases hch
      | nil =>
        rw [hdrop] at hch
        simp only [chainT, SmtType.Datatype.injEq] at hch
        obtain ⟨rfl, rfl⟩ := hch
        have hi : i = 0 := by
          have h1 := hfs
          rw [ctorFields_data hD hd] at h1
          cases hg : d.ctors[i]? with
          | none => rw [hg] at h1; cases h1
          | some _ =>
            obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.mp hg
            have h3 : d.ctors.length = 1 := hD.tuples d hd (tupSorts_spec hs).1
            exact Nat.lt_one_iff.mp (h3 ▸ h2)
        subst hi
        rw [(tupSorts_spec hs).2] at hfs
        cases hfs
        have htake : (trTs D Ts).take as.length = trTs D Ts :=
          List.take_of_length_le (List.drop_eq_nil_iff.mp hdrop)
        rw [htake, trTs_eq] at hall
        have hfr : ∀ T ∈ Ts, N T := hN.tuple _ hne
        have hcan := (canonical_applyVs_inv uc as _ hcw).2
        have hsz : ∀ a ∈ as, sizeOf a < k := fun a ha => by
          have := sizeOf_applyVs_lt as (.DtCons (nm d.name) d.decl 0) a ha
          omega
        have hex : ∀ (Ts : List Ty) (as : List SmtValue),
            List.Forall₂ (fun a U => __smtx_typeof_value a = U) as (Ts.map (trT D)) →
            (∀ T ∈ Ts, FragTy D T) → (∀ T ∈ Ts, N T) →
            (∀ a ∈ as, __smtx_value_canonical uc a = true) → (∀ a ∈ as, sizeOf a < k) →
            List.Forall₂ (fun a T => ∃ v, HasV D v T ∧ a = trV D v) as Ts := by
          intro Ts
          induction Ts with
          | nil =>
            intro as h _ _ _ _
            rw [List.map_nil] at h
            cases h; exact .nil
          | cons T Ts ih =>
            intro as h h1 h2 h3 h4
            rw [List.map_cons] at h
            cases h with
            | cons ha has =>
              exact .cons (typed_inv_k hD hN uc k _ (h4 _ (.head _)) T (h1 T (.head _))
                  (h2 T (.head _)) ha (h3 _ (.head _)))
                (ih _ has (fun g hg => h1 g (.tail _ hg)) (fun g hg => h2 g (.tail _ hg))
                  (fun b hb => h3 b (.tail _ hb)) fun b hb => h4 b (.tail _ hb))
        have hex := hex Ts as hall hTs hfr hcan hsz
        obtain ⟨vs, hvs, rfl⟩ := exists_tuple hex
        exact ⟨.TupleV vs, hasV_tuple_of hT hvs, (trV_tuple hD hf hvs).symm⟩
    · obtain ⟨i, rfl⟩ := int_value_canonical hw
      exact ⟨.IntV i, by simp [HasV], rfl⟩
    · obtain ⟨b, rfl⟩ := bool_value_canonical hw
      exact ⟨.BoolV b, by simp [HasV], rfl⟩
    · exact absurd hne hN.real
    · simp only [trT] at hw
      obtain ⟨n, rfl⟩ := bitvec_value_canonical hw
      have hu' : native_nat_to_int u.toNat = u := by
        simp [native_nat_to_int, Int.toNat_of_nonneg (Int.le_of_lt hu)]
      rw [hu'] at hw ⊢
      have hr := bitvec_payload_range_of_canonical (w := u) (n := n)
        (by simp [native_zleq, Int.le_of_lt hu]) (bitvec_payload_canonical hw)
      have hp : native_int_pow2 u = 2 ^ u.toNat := by
        simp [native_int_pow2, native_zexp_total, Int.not_lt.mpr (Int.le_of_lt hu)]
      rw [hp] at hr
      exact ⟨.BVV sg u n, hasV_bv_of hu hr.1 hr.2, rfl⟩
    · simp only [trT] at hw
      obtain ⟨q, rfl⟩ := seq_value_canonical hw
      obtain ⟨cs, hcs, rfl⟩ := str_inv uc q hw (by simpa only [__smtx_value_canonical] using hcw)
      exact ⟨.StringV cs, by simpa only [HasV] using hcs, rfl⟩
    · rw [trT_data hD hd] at hw
      obtain ⟨s, dd, i, as, fs, rfl, hfs, hch, hall⟩ := spine_inv w (by rw [hw]; trivial)
      rw [hw] at hch
      cases hdrop : fs.drop as.length with
      | cons U rest => rw [hdrop] at hch; cases hch
      | nil =>
        rw [hdrop] at hch
        simp only [chainT, SmtType.Datatype.injEq] at hch
        obtain ⟨rfl, rfl⟩ := hch
        rw [ctorFields_data hD hd] at hfs
        simp only [Option.map_eq_some_iff] at hfs
        obtain ⟨⟨c, flds⟩, hi, rfl⟩ := hfs
        have htake : (flds.map fun f => trT D f.2).take as.length =
            flds.map fun f => trT D f.2 := by
          apply List.take_of_length_le
          have := List.drop_eq_nil_iff.mp hdrop
          exact this
        rw [htake] at hall
        have hflds : ∀ f ∈ flds, FragTy D f.2 := hD.fields d hd (c, flds) (List.mem_of_getElem? hi)
        have hfr : ∀ f ∈ flds, N f.2 := hN.data d hd hne (c, flds) (List.mem_of_getElem? hi)
        have hcan := (canonical_applyVs_inv uc as _ hcw).2
        have hex : List.Forall₂ (fun a f => ∃ v, HasV D v f.2 ∧ a = trV D v) as flds := by
          have hsz : ∀ a ∈ as, sizeOf a < k := fun a ha => by
            have := sizeOf_applyVs_lt as (.DtCons (nm d.name) d.decl i) a ha
            omega
          clear hi hdrop htake hw hk hcw
          induction flds generalizing as with
          | nil => cases hall; exact .nil
          | cons f flds ih =>
            cases hall with
            | cons ha has =>
              exact .cons (typed_inv_k hD hN uc k _ (hsz _ (.head _)) f.2 (hflds f (.head _))
                  (hfr f (.head _)) ha (hcan _ (.head _)))
                (ih _ has (fun g hg => hflds g (.tail _ hg)) (fun g hg => hfr g (.tail _ hg))
                  (fun b hb => hcan b (.tail _ hb)) fun b hb => hsz b (.tail _ hb))
        obtain ⟨vs, hvs, rfl⟩ := exists_values hex
        have hc := findCtor_of hD hd hi
        exact ⟨.ADTV c [] vs, hasV_adt hc hvs, by simp only [trV, hc, trVs_eq]⟩
    · simp only [trT] at hw
      obtain ⟨m, rfl⟩ := set_value_canonical hw
      obtain ⟨hm, hks⟩ := set_inv uc hw hcw
      have hex : ∀ j ∈ keys m, ∃ v, HasV D v A ∧ j = trV D v := fun j hj => by
        obtain ⟨h1, h2, h3⟩ := hks j hj
        exact typed_inv_k hD hN uc k j (by simp only [SmtValue.Set.sizeOf_spec] at hk; omega) A hA
          (hN.set _ hne) h1 h2
      obtain ⟨xs, hxs, hkeys⟩ := exists_all hex
      refine ⟨.SetV A xs, hasV_set_of hA hT.2 hxs, ?_⟩
      simp only [trV, trVl_eq, erase_frag hA]
      rw [← hkeys]
      exact congrArg SmtValue.Set hm
    · simp only [trT] at hw
      obtain ⟨m, rfl⟩ := map_value_canonical hw
      obtain ⟨hm, hdc, hdt, hks⟩ := map_inv uc hw hcw
      have hdcan : __smtx_value_canonical uc (__smtx_map_get_default m) = true := by
        simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hdc
        exact hdc.2
      have hsm : sizeOf m < k := by simp only [SmtValue.Map.sizeOf_spec] at hk; omega
      obtain ⟨dv, hdv, hdeq⟩ := typed_inv_k hD hN uc k _
        (Nat.lt_trans (sizeOf_get_default m) hsm) B hB (hN.map _ _ hne).2 hdt hdcan
      have hex : ∀ p ∈ entries m, (∃ v, HasV D v A ∧ p.1 = trV D v) ∧
          ∃ v, HasV D v B ∧ p.2 = trV D v := fun p hp => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hks p hp
        exact ⟨typed_inv_k hD hN uc k _ (by omega) A hA (hN.map _ _ hne).1 h1 h3,
          typed_inv_k hD hN uc k _ (by omega) B hB (hN.map _ _ hne).2 h2 h4⟩
      obtain ⟨es, hes, hents⟩ := exists_entries hex
      refine ⟨.MapV A B es dv, hasV_map_of hA hB hkA hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 hdv hes, ?_⟩
      simp only [trV, erase_frag hA]
      rw [← hents, ← hdeq]
      rcases hkA with hinf | ⟨hfin, _⟩
      · rw [mapV_inf hinf.finKey]; exact congrArg SmtValue.Map hm
      · exact congrArg SmtValue.Map (mapV_of_canonical uc hfin hw hcw).symm

/-- A canonical value of the sort of a type of the bridge is that of a value of the type, for the types
of `N`, which reach no real nor function: a real of the models needs not be a fraction. -/
theorem typed_inv_of {D : List Data} (hD : DataOk D) {N : Ty → Prop} (hN : InvClosed D N)
    {uc : SmtUSortDom} {w : SmtValue} {T : Ty} (hT : FragTy D T) (hne : N T)
    (hw : __smtx_typeof_value w = trT D T) (hcw : __smtx_value_canonical uc w = true) :
    ∃ v, HasV D v T ∧ w = trV D v :=
  typed_inv_k hD hN uc _ w (Nat.lt_succ_self _) T hT hne hw hcw

/-- A canonical value of the sort of a type of the bridge is that of a value of the type, where
no real is involved: a real of the models needs not be a fraction. -/
theorem typed_inv1 {D : List Data} (hD : DataOk D) (hR : RealFree D) {uc : SmtUSortDom}
    {w : SmtValue} {T : Ty} (hT : FragTy D T) (hne : NoReal T)
    (hw : __smtx_typeof_value w = trT D T) (hcw : __smtx_value_canonical uc w = true) :
    ∃ v, HasV D v T ∧ w = trV D v :=
  typed_inv_of hD (invClosed_noReal hR) hT hne hw hcw

/-! ## The operators of the sets, on the values -/

/-- The SMT values of the elements of a set are canonical values of the sort of their type. -/
theorem elems_ok {D : List Data} (hD : DataOk D) (uc : SmtUSortDom) {xs : List Value} {A : Ty}
    (h : ∀ x ∈ xs, HasV D x A) : ∀ w ∈ xs.map (trV D),
      __smtx_value_canonical uc w = true ∧ __smtx_typeof_value w = trT D A := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  exact ⟨(agrees_trV hD uc x A (h x hx)).2, (agrees_trV hD uc x A (h x hx)).1⟩

theorem trV_singleton {D : List Data} (hD : DataOk D) {A : Ty} {x : Value} (hx : HasV D x A) :
    __smtx_model_eval_set_singleton (trV D x) = trV D (.SetV A [x]) := by
  rw [singleton_eq, (agrees_trV hD default x A hx).1]
  simp only [trV, trVl, erase_frag (hasV_fragTy hx)]

theorem trV_union {D : List Data} (hD : DataOk D) {A : Ty} (hA : FragTy D A) {xs ys zs : List Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hys : ∀ y ∈ ys, HasV D y A)
    (hzs : ∀ z ∈ zs, HasV D z A)
    (hm : ∀ w, w ∈ zs.map (trV D) ↔ w ∈ xs.map (trV D) ∨ w ∈ ys.map (trV D)) :
    __smtx_model_eval_set_union (trV D (.SetV A xs)) (trV D (.SetV A ys)) =
      trV D (.SetV A zs) := by
  simp only [trV, trVl_eq, erase_frag hA]
  rw [union_eq default _ (elems_ok hD default hxs) (elems_ok hD default hys)]
  congr 1
  exact setOf_ext default _
    (fun w hw => (List.mem_append.mp hw).elim (fun h => (elems_ok hD default hxs w h).1)
      fun h => (elems_ok hD default hys w h).1)
    (fun w hw => (elems_ok hD default hzs w hw).1)
    fun w => by rw [List.mem_append]; exact (hm w).symm

theorem trV_inter {D : List Data} (hD : DataOk D) {A : Ty} (hA : FragTy D A) {xs ys : List Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hys : ∀ y ∈ ys, HasV D y A) :
    __smtx_model_eval_set_inter (trV D (.SetV A xs)) (trV D (.SetV A ys)) =
      trV D (.SetV A (xs.filter fun x => decide (trV D x ∈ ys.map (trV D)) == true)) := by
  have hf : (xs.filter fun x => decide (trV D x ∈ ys.map (trV D)) == true) =
      xs.filter ((fun w => decide (w ∈ ys.map (trV D))) ∘ trV D) :=
    List.filter_congr fun x _ => by simp
  simp only [trV, trVl_eq, erase_frag hA]
  rw [inter_eq default _ (elems_ok hD default hxs) (elems_ok hD default hys), hf,
    List.filter_map]

theorem trV_minus {D : List Data} (hD : DataOk D) {A : Ty} (hA : FragTy D A) {xs ys : List Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hys : ∀ y ∈ ys, HasV D y A) :
    __smtx_model_eval_set_minus (trV D (.SetV A xs)) (trV D (.SetV A ys)) =
      trV D (.SetV A (xs.filter fun x => decide (trV D x ∈ ys.map (trV D)) == false)) := by
  have hf : (xs.filter fun x => decide (trV D x ∈ ys.map (trV D)) == false) =
      xs.filter ((fun w => !decide (w ∈ ys.map (trV D))) ∘ trV D) :=
    List.filter_congr fun x _ => by simp
  simp only [trV, trVl_eq, erase_frag hA]
  rw [minus_eq default _ (elems_ok hD default hxs) (elems_ok hD default hys), hf,
    List.filter_map]

theorem trV_member {D : List Data} (hD : DataOk D) {A : Ty} (hA : FragTy D A) {xs : List Value} (v : Value)
    (hxs : ∀ x ∈ xs, HasV D x A) :
    __smtx_model_eval_set_member (trV D v) (trV D (.SetV A xs)) =
      .Boolean (decide (trV D v ∈ xs.map (trV D))) := by
  simp only [trV, trVl_eq, erase_frag hA]
  exact member_eq default _ _ _ fun w hw => (elems_ok hD default hxs w hw).1

theorem trV_subset {D : List Data} (hD : DataOk D) {A : Ty} (hA : FragTy D A) {xs ys : List Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hys : ∀ y ∈ ys, HasV D y A) :
    __smtx_model_eval_set_subset (trV D (.SetV A xs)) (trV D (.SetV A ys)) =
      .Boolean (decide (∀ w ∈ xs.map (trV D), w ∈ ys.map (trV D))) := by
  simp only [trV, trVl_eq, erase_frag hA]
  exact subset_eq default _ (elems_ok hD default hxs) (elems_ok hD default hys)

/-! ## Equality -/

section Equality
variable {O : Oracle} {fuel : Int}

open Classical in
theorem values_eq_of {D : List Data} (hO : O.Sound) (P : Program) :
    ∀ (xs ys : List Value) (Ts : List Ty), List.Forall₂ (HasV D) xs Ts →
      List.Forall₂ (HasV D) ys Ts →
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ T ∈ Ts, HasV D x T → HasV D y T →
        O.value_eq P fuel x y = .Ok (decide (trV D x = trV D y))) →
      O.values_eq P fuel xs ys = .Ok (decide (xs.map (trV D) = ys.map (trV D)))
  | [], [], _, _, _, _ => by rw [hO.values_eq]; simp
  | [], _ :: _, _, .nil, h2, _ => nomatch h2
  | _ :: _, [], _, .cons _ _, h2, _ => nomatch h2
  | x :: xs, y :: ys, _, .cons hx hxs, .cons hy hys, h => by
    rw [hO.values_eq]
    dsimp only
    rw [h x (.head _) y (.head _) _ (.head _) hx hy]
    dsimp only
    have ih := values_eq_of hO P xs ys _ hxs hys fun a ha b hb T hT =>
      h a (.tail _ ha) b (.tail _ hb) T (.tail _ hT)
    by_cases hxy : trV D x = trV D y
    · rw [dite_eq_left_of_eq_true (by simp [hxy]), ih]
      simp [hxy]
    · simp [hxy]

open Classical in
theorem set_contains_of {D : List Data} (hO : O.Sound) (P : Program) (v : Value) :
    ∀ xs : List Value, (∀ x ∈ xs, O.value_eq P fuel x v = .Ok (decide (trV D x = trV D v))) →
      O.set_contains P fuel xs v = .Ok (decide (trV D v ∈ xs.map (trV D)))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    rw [hO.set_contains]
    dsimp only
    rw [h x (.head _)]
    dsimp only
    have ih := set_contains_of hO P v xs fun a ha => h a (.tail _ ha)
    by_cases hxv : trV D x = trV D v
    · simp [hxv]
    · have hvx : trV D v ≠ trV D x := fun e => hxv e.symm
      rw [dite_eq_right_of_eq_false (by simp [hxv]), ih]
      simp [hvx]

open Classical in
/-- Where a value is looked for in a list, and the comparisons that have results say whether the
SMT values are the same, the result says whether its SMT value is among theirs. -/
theorem set_contains_ok {D : List Data} (hO : O.Sound) (P : Program) (v : Value) :
    ∀ (xs : List Value) (b : Bool),
      (∀ x ∈ xs, ∀ c, O.value_eq P fuel x v = .Ok c → c = decide (trV D x = trV D v)) →
      O.set_contains P fuel xs v = .Ok b → b = decide (trV D v ∈ xs.map (trV D))
  | [], b, _, hb => by
    rw [hO.set_contains] at hb
    cases hb
    simp
  | x :: xs, b, h, hb => by
    rw [hO.set_contains] at hb
    dsimp only at hb
    split at hb <;> try contradiction
    rename_i c hc
    have hc' := h x (.head _) c hc
    subst hc'
    by_cases hxv : trV D x = trV D v
    · rw [dite_eq_left_of_eq_true (by simp [hxv])] at hb
      cases hb
      simp [hxv]
    · have hvx : trV D v ≠ trV D x := fun e => hxv e.symm
      rw [dite_eq_right_of_eq_false (by simp [hxv])] at hb
      rw [set_contains_ok hO P v xs b (fun a ha => h a (.tail _ ha)) hb]
      simp [hvx]

open Classical in
/-- Where a list of values is looked for in another, and the comparisons that have results say
whether the SMT values are the same, the result says whether its SMT values are among the
others. -/
theorem subset_ok {D : List Data} (hO : O.Sound) (P : Program) (ys : List Value) :
    ∀ (xs : List Value) (b : Bool),
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ c, O.value_eq P fuel y x = .Ok c → c = decide (trV D y = trV D x)) →
      O.subset P fuel xs ys = .Ok b → b = decide (∀ w ∈ xs.map (trV D), w ∈ ys.map (trV D))
  | [], b, _, hb => by
    rw [hO.subset] at hb
    cases hb
    simp
  | x :: xs, b, h, hb => by
    rw [hO.subset] at hb
    dsimp only at hb
    split at hb <;> try contradiction
    rename_i c hc
    have hc' := set_contains_ok hO P x ys c (fun y hy => h x (.head _) y hy) hc
    subst hc'
    by_cases hin : trV D x ∈ ys.map (trV D)
    · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true hin])] at hb
      rw [subset_ok hO P ys xs b (fun a ha => h a (.tail _ ha)) hb]
      apply decide_eq_decide.mpr
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h' => ⟨hin, h'⟩, fun h' => h'.2⟩
    · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false hin]; simp)] at hb
      cases hb
      symm
      apply decide_eq_false
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact fun h' => hin h'.1

open Classical in
theorem subset_of {D : List Data} (hO : O.Sound) (P : Program) (ys : List Value) :
    ∀ xs : List Value,
      (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P fuel y x = .Ok (decide (trV D y = trV D x))) →
      O.subset P fuel xs ys = .Ok (decide (∀ w ∈ xs.map (trV D), w ∈ ys.map (trV D)))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]
    dsimp only
    rw [set_contains_of hO P x ys fun y hy => h x (.head _) y hy]
    dsimp only
    have ih := subset_of hO P ys xs fun a ha => h a (.tail _ ha)
    by_cases hin : trV D x ∈ ys.map (trV D)
    · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true hin]), ih]
      congr 1
      apply decide_eq_decide.mpr
      simp only [List.map_cons, List.forall_mem_cons]
      exact ⟨fun h => ⟨hin, h⟩, fun h => h.2⟩
    · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false hin]; simp)]
      congr 1
      symm
      apply decide_eq_false
      simp only [List.map_cons, List.forall_mem_cons]
      exact fun h => hin h.1

open Classical in
/-- The value of the key `k` in the entries `xs`, with the default `d`, where keys are compared by
their SMT values: that of its first entry, or the default. -/
noncomputable def getE (D : List Data) (d k : Value) : List MapEntry → Value
  | [] => d
  | e :: es => if trV D (entKey e) = trV D k then entVal e else getE D d k es

theorem trV_getE (D : List Data) (d k : Value) : ∀ xs : List MapEntry,
    trV D (getE D d k xs) = lookupE (trV D d) (trV D k) (trEs D xs)
  | [] => rfl
  | .MapEntry a b :: xs => by
    simp only [getE, entKey, entVal, trEs, lookupE]
    split <;> simp_all [trV_getE D d k xs]

theorem getE_mem (D : List Data) (d k : Value) : ∀ xs : List MapEntry,
    getE D d k xs = d ∨ ∃ e ∈ xs, getE D d k xs = entVal e
  | [] => .inl rfl
  | x :: xs => by
    simp only [getE]
    split
    · exact .inr ⟨x, .head _, rfl⟩
    · rcases getE_mem D d k xs with h | ⟨e, he, h⟩
      · exact .inl h
      · exact .inr ⟨e, .tail _ he, h⟩

open Classical in
theorem map_get_of {D : List Data} (hO : O.Sound) (P : Program) (d k : Value) :
    ∀ xs : List MapEntry,
      (∀ e ∈ xs, O.value_eq P fuel (entKey e) k = .Ok (decide (trV D (entKey e) = trV D k))) →
      O.map_get P fuel xs k d = .Ok (getE D d k xs)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry a b :: xs, h => by
    rw [hO.map_get]
    dsimp only
    rw [show O.value_eq P fuel a k = _ from h (.MapEntry a b) (.head _)]
    dsimp only
    by_cases hak : trV D a = trV D k
    · simp [hak, getE, entKey, entVal]
    · rw [dite_eq_right_of_eq_false (by simp [entKey, hak]),
        map_get_of hO P d k xs fun e he => h e (.tail _ he)]
      simp [getE, entKey, hak]

open Classical in
theorem same_entries_of {D : List Data} (hO : O.Sound) (P : Program) (xs ys : List MapEntry)
    (d e : Value) :
    ∀ ks : List MapEntry,
      (∀ k ∈ ks, ∀ x ∈ xs ++ ys,
        O.value_eq P fuel (entKey x) (entKey k) = .Ok (decide (trV D (entKey x) = trV D (entKey k)))) →
      (∀ k ∈ ks, O.value_eq P fuel (getE D d (entKey k) xs) (getE D e (entKey k) ys) =
        .Ok (decide (trV D (getE D d (entKey k) xs) = trV D (getE D e (entKey k) ys)))) →
      O.same_entries P fuel ks xs d ys e = .Ok (decide (∀ k ∈ ks,
        trV D (getE D d (entKey k) xs) = trV D (getE D e (entKey k) ys)))
  | [], _, _ => by rw [hO.same_entries]; simp
  | .MapEntry a b :: ks, hk, hv => by
    rw [hO.same_entries]
    dsimp only
    have hx := map_get_of (D := D) hO P d a xs fun x hx =>
      hk (.MapEntry a b) (.head _) x (List.mem_append_left _ hx)
    have hy := map_get_of (D := D) hO P e a ys fun x hx =>
      hk (.MapEntry a b) (.head _) x (List.mem_append_right _ hx)
    rw [hx, hy]
    dsimp only
    have hab' := hv (.MapEntry a b) (.head _)
    simp only [entKey] at hab'
    rw [hab']
    dsimp only
    have ih := same_entries_of hO P xs ys d e ks (fun k hk' => hk k (.tail _ hk'))
      fun k hk' => hv k (.tail _ hk')
    rw [ih]
    dsimp only
    congr 1
    simp only [List.forall_mem_cons, entKey]
    exact (Bool.decide_and _ _).symm

/-- The default of the map of a value of a type of maps is canonical, for its sort of keys. -/
theorem default_canonical {D : List Data} (hD : DataOk D) (uc : SmtUSortDom) {A B : Ty}
    {d : Value} (hk : KeyInf D A) (hd : HasV D d B) :
    __smtx_map_canonical uc (.default (trT D A) (trV D d)) = true := by
  simp [__smtx_map_canonical, __smtx_map_default_canonical, native_and, native_ite, hk.finite uc,
    (agrees_trV hD uc d B hd).2]

theorem entries_canonical {D : List Data} (hD : DataOk D) (uc : SmtUSortDom) {A B : Ty}
    {es : List MapEntry} (h : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) :
    EntriesCanonical uc (trEs D es) := by
  rw [trEs_eq]
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact ⟨(agrees_trV hD uc _ A (h e he).1).2, (agrees_trV hD uc _ B (h e he).2).2⟩

theorem lookupE_of_not_mem (d x : SmtValue) : ∀ ps : List (SmtValue × SmtValue),
    (∀ p ∈ ps, p.1 ≠ x) → lookupE d x ps = d
  | [], _ => rfl
  | p :: ps, h => by
    simp only [lookupE, h p (.head _), ↓reduceIte]
    exact lookupE_of_not_mem d x ps fun q hq => h q (.tail _ hq)

theorem getE_props {D : List Data} {A B : Ty} {d k : Value} {xs : List MapEntry}
    (hd : HasV D d B) (hxs : ∀ x ∈ xs, HasV D (entKey x) A ∧ HasV D (entVal x) B) (A' B' : Ty) :
    HasV D (getE D d k xs) B ∧ sizeOf (getE D d k xs) < sizeOf (Value.MapV A' B' xs d) := by
  rcases getE_mem D d k xs with h | ⟨e, he, h⟩
  · rw [h]; exact ⟨hd, by simp only [Value.MapV.sizeOf_spec]; omega⟩
  · rw [h]
    have := sizeOf_entries he
    exact ⟨(hxs e he).2, by simp only [Value.MapV.sizeOf_spec]; omega⟩

/-- Two maps of a type are the same SMT value when they have the same default and give the keys
of their entries the same values. -/
theorem trV_map_eq {D : List Data} (hD : DataOk D) {A B : Ty} {xs ys : List MapEntry}
    {d e : Value} (hA : FragTy D A) (hk : KeyInf D A) (hd : HasV D d B) (he : HasV D e B)
    (hxs : ∀ x ∈ xs, HasV D (entKey x) A ∧ HasV D (entVal x) B)
    (hys : ∀ y ∈ ys, HasV D (entKey y) A ∧ HasV D (entVal y) B) :
    trV D (.MapV A B xs d) = trV D (.MapV A B ys e) ↔
      trV D d = trV D e ∧ ∀ k ∈ xs ++ ys,
        trV D (getE D d (entKey k) xs) = trV D (getE D e (entKey k) ys) := by
  have hdc := default_canonical hD default hk hd
  have hec := default_canonical hD default hk he
  have hxc := entries_canonical hD default hxs
  have hyc := entries_canonical hD default hys
  simp only [trV, SmtValue.Map.injEq, trV_getE, erase_frag hA]
  rw [mapV_inf hk.finKey, mapV_inf hk.finKey]
  constructor
  · intro h
    have hl := congrArg smt_map_default_leaf h
    rw [mapOf_leaf, mapOf_leaf, SmtMap.default.injEq] at hl
    refine ⟨hl.2, fun k _ => ?_⟩
    rw [← hl.2] at h ⊢
    exact mapOf_inj default _ _ hdc hxc hyc h _
  · rintro ⟨hde, hks⟩
    rw [← hde] at hks ⊢
    apply mapOf_ext default _ _ hdc hxc hyc
    intro x
    by_cases hx : ∃ k ∈ xs ++ ys, trV D (entKey k) = x
    · obtain ⟨k, hk', rfl⟩ := hx
      exact hks k hk'
    · have hnx : ∀ p ∈ trEs D xs, p.1 ≠ x := by
        rw [trEs_eq]; intro p hp
        obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hp
        exact fun h => hx ⟨k, List.mem_append_left _ hk', h⟩
      have hny : ∀ p ∈ trEs D ys, p.1 ≠ x := by
        rw [trEs_eq]; intro p hp
        obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hp
        exact fun h => hx ⟨k, List.mem_append_right _ hk', h⟩
      rw [lookupE_of_not_mem _ _ _ hnx, lookupE_of_not_mem _ _ _ hny]

/-- The parameter `p` of a constructor of a program is the field `f`: of its name, and of its type
or of a refinement of it. -/
def FieldParam (p : Param) (f : Id × Ty) : Prop :=
  match p with
  | .Param x T => x = f.1 ∧ (T = f.2 ∨ ∃ y q, T = .RefinementType y f.2 q)

/-- The program has the constructors of `D`, with their fields, maybe refined (`FieldParam`), in
datatypes without type parameters, without invariants and without an equality of their own, and
no other constructor. -/
def ProgData (D : List Data) : Program → Prop
  | .Program _ cs ss _ _ _ => (∀ c d i fs, findCtor D c = some (d, i, fs) →
      (∃ ps, lookup_ctor cs c = .Ok (.Constructor c d.name ps) ∧ List.Forall₂ FieldParam ps fs) ∧
      lookup_sort ss d.name = .Ok (.Sort d.name [] none none)) ∧
    ∀ c k, lookup_ctor cs c = .Ok k → ∃ d i fs, findCtor D c = some (d, i, fs)

/-! ## The keys of an infinite sort never cover their type

The semantics compares two maps without their defaults where their keys are all the values of the
type of the keys, which it counts (`count_upto`). The types of the bridge whose sorts are
infinite (`KeyInf`) have no count. -/

/-- The sorts of the fields of the constructors of a datatype. -/
def dtFields : SmtDatatype → List SmtType
  | .null => []
  | .sum c d => consFields c ++ dtFields d

theorem infField_infSort : ∀ {U : SmtType}, infField U = true → infSort U = true := by
  intro U h
  cases U <;> simp_all [infField, infSort]

theorem dtc_resolve_cons (T : SmtType) (c : SmtDatatypeCons) (dd : SmtDatatypeDecl) :
    ∃ T', __smtx_dtc_resolve (.cons T c) dd = .cons T' (__smtx_dtc_resolve c dd) ∧
      (infField T = true → T' = T) := by
  cases T <;> first
    | exact ⟨_, rfl, fun _ => rfl⟩
    | exact ⟨_, rfl, fun h => by simp [infField] at h⟩

/-- A field of a constructor that is infinite, before the declaration is resolved, is a field of
it once resolved: it is no reference to a datatype of the declaration. -/
theorem infCons_field {dd : SmtDatatypeDecl} : ∀ {c : SmtDatatypeCons}, infCons c = true →
    ∃ U, infField U = true ∧ sizeOf U < sizeOf c ∧ U ∈ consFields (__smtx_dtc_resolve c dd)
  | .unit, h => by simp [infCons] at h
  | .cons T c, h => by
    simp only [infCons, Bool.or_eq_true] at h
    obtain ⟨T', hr, hT⟩ := dtc_resolve_cons T c dd
    rw [hr]
    simp only [SmtDatatypeCons.cons.sizeOf_spec, consFields, List.mem_cons]
    rcases h with h | h
    · exact ⟨T, h, by omega, .inl (hT h).symm⟩
    · obtain ⟨U, hU, hs, hm⟩ := infCons_field (dd := dd) h
      exact ⟨U, hU, by omega, .inr hm⟩

theorem infDt_field {dd : SmtDatatypeDecl} : ∀ {d : SmtDatatype}, infDt d = true →
    ∃ U, infField U = true ∧ sizeOf U < sizeOf d ∧ U ∈ dtFields (__smtx_dt_resolve d dd)
  | .null, h => by simp [infDt] at h
  | .sum c d, h => by
    simp only [infDt, Bool.or_eq_true] at h
    simp only [__smtx_dt_resolve, dtFields, SmtDatatype.sum.sizeOf_spec, List.mem_append]
    rcases h with h | h
    · obtain ⟨U, hU, hs, hm⟩ := infCons_field (dd := dd) h
      exact ⟨U, hU, by omega, .inl hm⟩
    · obtain ⟨U, hU, hs, hm⟩ := infDt_field (dd := dd) h
      exact ⟨U, hU, by omega, .inr hm⟩

theorem infEntries_lookup {s : native_String} : ∀ {dd : SmtDatatypeDecl}, infEntries s dd = true →
    __smtx_dd_has_dt s dd = true →
      infDt (__smtx_dd_lookup s dd) = true ∧ sizeOf (__smtx_dd_lookup s dd) < sizeOf dd
  | .nil, _, h => by simp [__smtx_dd_has_dt] at h
  | .cons s2 d dd, hi, hh => by
    simp only [infEntries, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
    simp only [__smtx_dd_has_dt, native_or, Bool.or_eq_true] at hh
    simp only [__smtx_dd_lookup, native_ite, SmtDatatypeDecl.cons.sizeOf_spec]
    by_cases hs : native_streq s s2 = true
    · simp only [hs, ite_true]
      rcases hi.1 with h | h
      · simp [hs] at h
      · exact ⟨h, by omega⟩
    · simp only [hs, Bool.false_eq_true, ite_false]
      have := infEntries_lookup hi.2 (by simpa [hs] using hh)
      exact ⟨this.1, by omega⟩

theorem dtFields_sumT {D : List Data} : ∀ {cs : List (Id × List (Id × Ty))} {U : SmtType},
    U ∈ dtFields (sumT D cs) → ∃ c ∈ cs, ∃ f ∈ c.2, U = trT D f.2
  | [], _, h => by simp [sumT, dtFields] at h
  | c :: cs, U, h => by
    simp only [sumT, dtFields, List.mem_append, consFields_consT, List.mem_map] at h
    rcases h with ⟨f, hf, rfl⟩ | h
    · exact ⟨c, List.mem_cons_self, f, hf, rfl⟩
    · obtain ⟨c', hc, h⟩ := dtFields_sumT h
      exact ⟨c', List.mem_cons_of_mem _ hc, h⟩

theorem has_dt_of_wf {s : native_String} {dd : SmtDatatypeDecl}
    (h : __smtx_type_wf (.Datatype s dd) = true) : __smtx_dd_has_dt s dd = true := by
  simp only [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, native_and,
    Bool.and_eq_true] at h
  exact h.2.1

/-- A field of a datatype of the bridge whose sort is infinite, and smaller than its sort. -/
theorem infField_of_data {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D)
    (h : infEntries (nm d.name) d.decl = true) :
    ∃ U, infField U = true ∧ sizeOf U < sizeOf d.decl ∧ U ∈ dtFields (sumT D d.ctors) := by
  obtain ⟨h1, hs⟩ := infEntries_lookup h (has_dt_of_wf (hD.wf d hd))
  obtain ⟨U, hU, hsU, hm⟩ := infDt_field (dd := d.decl) h1
  rw [hD.resolved d hd] at hm
  exact ⟨U, hU, by omega, hm⟩

mutual
theorem subst_nil_frag {D : List Data} : ∀ {T : Ty}, FragTy D T → subst_type [] T = T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _ => by
    simp [subst_type]
  | .SetType A, h => by simp [subst_type, subst_nil_frag h.1]
  | .MapType A B, h => by simp [subst_type, subst_nil_frag h.1, subst_nil_frag h.2.1]
  | .ADTType s [], _ => by simp [subst_type, subst_types]
  | .FunctionType As B, h => by simp [subst_type, subst_nils_frag h.1, subst_nil_frag h.2]
  | .TupleType Ts, h => by simp [subst_type, subst_nils_frag h.1]
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [FragTy] at h
theorem subst_nils_frag {D : List Data} : ∀ {Ts : List Ty}, FragTys D Ts → subst_types [] Ts = Ts
  | [], _ => by simp [subst_types]
  | T :: Ts, h => by simp [subst_types, subst_nil_frag h.1, subst_nils_frag h.2]
end

theorem count_product_none {ss : List ADTSort} {cs : List Constructor} {k c : Int} :
    ∀ {ts : List Ty}, (∃ t ∈ ts, count_upto ss cs k c t = none) →
    count_product ss cs k c ts = none
  | [], ⟨_, h, _⟩ => by cases h
  | t :: ts, ⟨u, hu, h⟩ => by
    rw [count_product]
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [h]
    · split
      · simp [count_product_none ⟨u, hu, h⟩]
      · rfl

theorem count_ctors_none {ss : List ADTSort} {cs : List Constructor} {k c : Int} {s : Id}
    {targs : List Param} : ∀ {xs : List Constructor},
    (∃ i fs, Constructor.Constructor i s fs ∈ xs ∧
      count_product ss cs (k - 1) c (erase_all (subst_types targs (param_types fs))) = none) →
    count_ctors ss cs k c s targs xs = none
  | [], ⟨_, _, h, _⟩ => by cases h
  | .Constructor i' s' fs' :: xs, ⟨i, fs, hm, h⟩ => by
    rw [count_ctors]
    split
    · rfl
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      split
      · simp [h]
      · rfl
    · rw [count_ctors_none ⟨i, fs, hm, h⟩]

theorem lookup_ctor_mem_d : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d a b :: cs, c, k, h => by
    rw [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem_d h)

theorem fieldParam_mem : ∀ {ps : List Param} {fs : List (Id × Ty)}, List.Forall₂ FieldParam ps fs →
    ∀ f ∈ fs, ∃ T ∈ param_types ps, T = f.2 ∨ ∃ y q, T = .RefinementType y f.2 q
  | [], [], .nil, _, h => by cases h
  | .Param x T :: ps, g :: fs, .cons hp hs, f, hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨T, by simp [param_types], hp.2⟩
    · obtain ⟨U, hU, h⟩ := fieldParam_mem hs f hf
      exact ⟨U, by simp only [param_types, List.mem_cons]; exact .inr hU, h⟩

theorem mem_erase_subst : ∀ {ts : List Ty} {T : Ty}, T ∈ ts →
    erase (subst_type [] T) ∈ erase_all (subst_types [] ts)
  | [], _, h => by cases h
  | t :: ts, T, h => by
    simp only [subst_types, erase_all, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_erase_subst h)

theorem erase_mem_erase_all : ∀ {ts : List Ty} {T : Ty}, T ∈ ts → erase T ∈ erase_all ts
  | [], _, h => by cases h
  | t :: ts, T, h => by
    simp only [erase_all, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl rfl
    · exact .inr (erase_mem_erase_all h)

/-- The semantics doesn't count the values of a type of the bridge whose sort is infinite: by
induction on the size of the sort, as the infinite field of a datatype is smaller than it. -/
theorem count_keyInf_n {D : List Data} (hD : DataOk D) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hPD : ProgData D (.Program fs cs ss is fe ft)) (c : Int) : ∀ (n : Nat) (k : Int) {A : Ty},
    sizeOf (trT D A) < n → FragTy D A → KeyInf D A → count_upto ss cs k c (erase A) = none
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, k, A, hn, hA, h => by
    have ih : ∀ {k : Int} {A : Ty}, sizeOf (trT D A) < n → FragTy D A → KeyInf D A →
        count_upto ss cs k c (erase A) = none := fun h1 h2 h3 => count_keyInf_n hD hPD c n _ h1 h2 h3
    match A, hA, h with
    | .IntegerType, _, _ | .RealType, _, _ | .StringType, _, _ => simp [erase, count_upto]
    | .FunctionType _ _, _, _ => simp [erase, count_upto]
    | .BooleanType, _, h | .BVType _ _, _, h => simp [KeyInf, trT, infSort] at h
    | .SetType A, hA, h =>
      simp only [KeyInf, trT, infSort] at h
      simp only [trT, SmtType.Set.sizeOf_spec] at hn
      simp [erase, count_upto, ih (by omega) hA.1 h]
    | .MapType A B, hA, h =>
      simp only [KeyInf, trT, infSort, Bool.and_eq_true, Bool.or_eq_true] at h
      simp only [trT, SmtType.Map.sizeOf_spec] at hn
      rcases h.2 with h | h
      · simp [erase, count_upto, ih (by omega) hA.1 h]
      · rw [erase, count_upto]
        split
        · simp [ih (by omega) hA.2.1 h]
        · rfl
    | .ADTType s [], hA, h =>
      simp only [FragTy, Option.isSome_iff_exists] at hA
      obtain ⟨d, hfd⟩ := hA
      obtain ⟨hd, rfl⟩ := findData_spec hfd
      simp only [KeyInf, trT, hfd, infSort] at h
      simp only [trT, hfd, SmtType.Datatype.sizeOf_spec] at hn
      obtain ⟨U, hU, hsU, hm⟩ := infField_of_data hD hd h
      obtain ⟨⟨cn, cfs⟩, hc, f, hf, rfl⟩ := dtFields_sumT hm
      have hfF : FragTy D f.2 := hD.fields d hd _ hc f hf
      have hcnt := ih (k := k - 1) (by omega) hfF (infField_infSort hU)
      obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hc
      have hfc := findCtor_of hD hd hi'
      obtain ⟨⟨ps, hl, hps⟩, hs⟩ := hPD.1 cn d i cfs hfc
      obtain ⟨T, hT, hTf⟩ := fieldParam_mem hps f hf
      have hTe : erase (subst_type [] T) = erase f.2 := by
        rcases hTf with rfl | ⟨y, q, rfl⟩
        · rw [subst_nil_frag hfF]
        · simp only [subst_type, subst_nil_frag hfF]
      simp only [erase, erase_all, count_upto, hs]
      apply count_ctors_none
      refine ⟨cn, ps, lookup_ctor_mem_d hl, count_product_none ⟨_, ?_, hTe ▸ hcnt⟩⟩
      simp only [zip_params]
      exact mem_erase_subst hT
    | .TupleType Ts, hA, h =>
      obtain ⟨hTs, ht⟩ := hA
      rw [Option.isSome_iff_exists] at ht
      obtain ⟨d, hft⟩ := ht
      obtain ⟨hd, hts⟩ := findTuple_spec hft
      simp only [KeyInf, trT, hft, infSort] at h
      simp only [trT, hft, SmtType.Datatype.sizeOf_spec] at hn
      obtain ⟨U, hU, hsU, hm⟩ := infField_of_data hD hd h
      simp only [tupSorts] at hts
      split at hts
      · next htup =>
        have hl := hD.tuples d hd htup
        rw [hD.resolved d hd] at hts
        obtain ⟨c0, hc0⟩ : ∃ c0, d.ctors = [c0] := by
          match hcs : d.ctors, hl with
          | [c0], _ => exact ⟨c0, rfl⟩
        rw [hc0] at hts hm
        simp only [sumT, ctorFields, Option.some.injEq] at hts
        simp only [sumT, dtFields, List.append_nil] at hm
        rw [hts, trTs_eq, List.mem_map] at hm
        obtain ⟨T, hT, rfl⟩ := hm
        have hTF : FragTy D T := (fragTys_iff.mp hTs) T hT
        simp only [erase, count_upto]
        exact count_product_none ⟨erase T, erase_mem_erase_all hT,
          ih (by omega) hTF (infField_infSort hU)⟩
      · cases hts
    | .ADTType _ (_ :: _), hA, _ | .UnitType, hA, _ | .CharType, hA, _ | .FPType _ _, hA, _
    | .RoundingModeType, hA, _ | .TypeParameter _, hA, _ | .BagType _, hA, _
    | .RefinementType _ _ _, hA, _ | .PropType, hA, _ | .PiType _ _, hA, _
    | .SigmaType _ _, hA, _ => simp [FragTy] at hA

theorem count_keyInf {D : List Data} (hD : DataOk D) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hPD : ProgData D (.Program fs cs ss is fe ft)) (k c : Int) {A : Ty} (hA : FragTy D A)
    (hk : KeyInf D A) : count_upto ss cs k c (erase A) = none :=
  count_keyInf_n hD hPD c _ k (Nat.lt_succ_self _) hA hk

/-- Maps of keys of a type of the bridge whose sort is infinite never cover their keys. -/
theorem keys_cover_keyInf {D : List Data} (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    {O : Oracle} {fuel : Int} {A t : Ty} (hA : FragTy D A) (hk : KeyInf D A) (ht : erase t = A)
    (xs ys : List MapEntry) : keys_cover O P fuel t xs ys = .Ok false := by
  obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
  have h := bounded_count_none (fun k => count_keyInf hD hPD k 1 hA hk)
  rw [erase_frag hA, ← ht] at h
  simp only [keys_cover, h]

/-! ## The keys of a listed finite sort cover it where all its values are keys

Over keys of a sort of `finKey`, the semantics counts the distinct keys of the two maps
(`distinct_keys`) and compares the count with that of the type (`count_upto`): the keys cover the
type exactly when every listed value of its sort is the value of a key (`keys_cover_keyFin`). -/

theorem append_entries_eq : ∀ xs ys : List MapEntry, append_entries xs ys = xs ++ ys
  | [], _ => rfl
  | e :: xs, ys => by simp [append_entries, append_entries_eq xs ys]

open Classical in
/-- The values of `l` that are not in `S`, each once. -/
noncomputable def newL (S : List SmtValue) : List SmtValue → List SmtValue
  | [] => []
  | x :: l => if x ∈ S then newL S l else x :: newL (x :: S) l

theorem mem_newL : ∀ {S l : List SmtValue} {y : SmtValue}, y ∈ newL S l ↔ y ∈ l ∧ y ∉ S
  | S, [], y => by simp [newL]
  | S, x :: l, y => by
    unfold newL
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      rw [mem_newL, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd hx h2
        · exact ⟨h1, h2⟩
    · simp only [hx, ↓reduceIte]
      rw [List.mem_cons, mem_newL, List.mem_cons, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨.inl rfl, hx⟩
        · exact ⟨.inr h1, fun h => h2 (.inr h)⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact .inl h1
        · by_cases hyx : y = x
          · exact .inl hyx
          · exact .inr ⟨h1, fun h => h.elim hyx h2⟩

theorem nodup_newL : ∀ {S l : List SmtValue}, (newL S l).Nodup
  | S, [] => by simp [newL]
  | S, x :: l => by
    unfold newL
    split
    · exact nodup_newL
    · exact List.nodup_cons.mpr ⟨fun h => (mem_newL.mp h).2 List.mem_cons_self, nodup_newL⟩

open Classical in
/-- The count of the distinct keys of entries, where the semantics compares the keys as their
values. -/
theorem distinct_keys_of {D : List Data} (hO : O.Sound) (P : Program) {U : List Value}
    (hU : ∀ a ∈ U, ∀ b ∈ U, O.value_eq P fuel a b = .Ok (decide (trV D a = trV D b))) :
    ∀ {es : List MapEntry} {acc : List Value}, (∀ a ∈ acc, a ∈ U) → (∀ q ∈ es, entKey q ∈ U) →
      distinct_keys O P fuel acc es =
        .Ok ((newL (acc.map (trV D)) (es.map fun q => trV D (entKey q))).length : Int)
  | [], _, _, _ => by simp [distinct_keys, newL]
  | .MapEntry k w :: rest, acc, ha, hes => by
    have hk : k ∈ U := hes _ List.mem_cons_self
    have hes' : ∀ q ∈ rest, entKey q ∈ U := fun q hq => hes q (List.mem_cons_of_mem _ hq)
    simp only [distinct_keys]
    rw [set_contains_of hO P k acc fun x hx => hU x (ha x hx) k hk]
    have hek : entKey (.MapEntry k w) = k := rfl
    simp only [List.map_cons, hek, newL]
    by_cases hm : trV D k ∈ acc.map (trV D)
    · simp only [hm, decide_true, dite_true, ↓reduceIte]
      exact distinct_keys_of hO P hU ha hes'
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.length_cons]
      have ha' : ∀ a ∈ k :: acc, a ∈ U := fun a h => (List.mem_cons.mp h).elim (· ▸ hk) (ha a)
      rw [distinct_keys_of hO P hU ha' hes']
      simp only [List.map_cons, Nat.cast_add, Nat.cast_one]

theorem pow_upto_two : ∀ (n : Nat) {acc c : Int} (e : Int), e.toNat = n → 0 ≤ e → 1 ≤ acc →
    pow_upto acc 2 e c = Semantics.min (acc * 2 ^ n) c
  | n, acc, c, e, hn, he, ha => by
    rw [pow_upto]
    have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
    have hap : acc * 1 ≤ acc * 2 ^ n := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_one] at hap
    by_cases hc : c ≤ acc
    · simp only [hc, ↓reduceDIte, Semantics.min]
      generalize acc * 2 ^ n = q at *
      split <;> omega
    · simp only [hc, ↓reduceDIte]
      by_cases he0 : e ≤ 0
      · have : n = 0 := by omega
        subst this
        simp only [he0, ↓reduceDIte, Int.pow_zero, Int.mul_one, Semantics.min]
        split <;> omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [he0, ↓reduceDIte, show ¬ (2 : Int) ≤ 1 by decide]
        rw [pow_upto_two m (e - 1) (by omega) (by omega) (by omega), Int.pow_succ,
          Int.mul_assoc, Int.mul_comm 2]

theorem length_keysOf_bv (w : Nat) : (keysOf (.BitVec w)).length = 2 ^ w := by
  simp [keysOf]

theorem nodup_keysOf : ∀ T : SmtType, (keysOf T).Nodup
  | .Bool => by simp [keysOf]
  | .BitVec w => by
    simp only [keysOf]
    refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    simp only [SmtValue.Binary.injEq, true_and] at h
    exact Int.ofNat.inj h
  | .Int | .Real | .Char | .None | .RegLan | .Seq _ | .Set _ | .Map _ _ | .Datatype _ _
  | .TypeRef _ | .USort _ | .FunType _ _ | .DtcAppType _ _ => by simp [keysOf]

/-- The types of the bridge over a listed finite sort are the Booleans and the bit-vectors, whose
values the semantics counts as they are listed. -/
theorem count_keyFin {D : List Data} {ss : List ADTSort} {cs : List Constructor} {K c : Int}
    {A : Ty} (hA : FragTy D A) (hk : finKey (trT D A) = true) :
    count_upto ss cs K c A = some (Semantics.min ((keysOf (trT D A)).length : Int) c) := by
  cases A with
  | BooleanType => simp [count_upto, trT, keysOf]
  | BVType s w =>
    simp only [FragTy] at hA
    rw [count_upto, trT, length_keysOf_bv, pow_upto_two w.toNat w rfl (by omega) (by omega)]
    simp
  | ADTType s args =>
    cases args with
    | nil => simp only [trT] at hk; split at hk <;> simp [finKey] at hk
    | cons _ _ => simp [trT, finKey] at hk
  | TupleType Ts => simp only [trT] at hk; split at hk <;> simp [finKey] at hk
  | _ => first | exact absurd hA id | simp [trT, finKey] at hk

/-- The bounded count of a type of the bridge over a listed finite sort is its count at any depth. -/
theorem bounded_keyFin {D : List Data} {ss : List ADTSort} {cs : List Constructor} {c : Int}
    {A : Ty} (hA : FragTy D A) (hk : finKey (trT D A) = true) :
    bounded_count ss cs c A = some (Semantics.min ((keysOf (trT D A)).length : Int) c) := by
  refine bounded_count_all ?_ fun _ => count_keyFin hA hk
  cases A with
  | BooleanType | BVType _ _ => simp [keyDepth]
  | ADTType s args =>
    cases args with
    | nil => simp only [trT] at hk; split at hk <;> simp [finKey] at hk
    | cons _ _ => simp [trT, finKey] at hk
  | TupleType Ts => simp only [trT] at hk; split at hk <;> simp [finKey] at hk
  | _ => first | exact absurd hA id | simp [trT, finKey] at hk

open Classical in
/-- Over keys of a listed finite sort, the keys of two maps cover their type exactly where every
listed value is the value of one of their keys. -/
theorem keys_cover_keyFin {D : List Data} (hD : DataOk D) (hO : O.Sound) {P : Program} {A t : Ty}
    (hA : FragTy D A) (hk : finKey (trT D A) = true) (ht : erase t = A) {xs ys : List MapEntry}
    (hkeys : ∀ q ∈ xs ++ ys, HasV D (entKey q) A)
    (heq : ∀ x ∈ xs ++ ys, ∀ q ∈ xs ++ ys, O.value_eq P fuel (entKey x) (entKey q) =
      .Ok (decide (trV D (entKey x) = trV D (entKey q)))) :
    keys_cover O P fuel t xs ys =
      .Ok (decide (∀ x ∈ keysOf (trT D A), ∃ q ∈ xs ++ ys, trV D (entKey q) = x)) := by
  have hU : ∀ a ∈ (xs ++ ys).map entKey, ∀ b ∈ (xs ++ ys).map entKey,
      O.value_eq P fuel a b = .Ok (decide (trV D a = trV D b)) := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact heq x hx q hq
  obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
  simp only [keys_cover, ht, bounded_keyFin (ss := ss) (cs := cs) hA hk,
    append_entries_eq]
  rw [distinct_keys_of hO _ hU (acc := []) (by simp) fun q hq => List.mem_map_of_mem hq]
  simp only [List.map_nil, Result.Ok.injEq, decide_eq_decide]
  set L := (xs ++ ys).map fun q => trV D (entKey q)
  have hLK : newL [] L ⊆ keysOf (trT D A) := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (mem_newL.mp hy).1
    exact mem_keysOf hk (agrees_trV hD default _ A (hkeys q hq)).1
  have hle := List.Nodup.length_le_of_subset nodup_newL hLK
  have hiff : (∀ x ∈ keysOf (trT D A), ∃ q ∈ xs ++ ys, trV D (entKey q) = x) ↔ keysOf (trT D A) ⊆ newL [] L := by
    constructor
    · intro h x hx
      obtain ⟨q, hq, rfl⟩ := h x hx
      exact mem_newL.mpr ⟨List.mem_map_of_mem hq, by simp⟩
    · intro h x hx
      exact List.mem_map.mp (mem_newL.mp (h hx)).1
  rw [hiff]
  generalize hn : (newL [] L).length = n at hle
  constructor
  · intro hc x hx
    apply Classical.byContradiction
    intro hxn
    have hsub : newL [] L ⊆ (keysOf (trT D A)).erase x := fun y hy =>
      (List.mem_erase_of_ne (fun e => hxn (by rw [← e]; exact hy))).mpr (hLK hy)
    have h1 := List.Nodup.length_le_of_subset nodup_newL hsub
    rw [List.length_erase_of_mem hx, hn] at h1
    have : 0 < (keysOf (trT D A)).length := List.length_pos_of_mem hx
    simp only [Semantics.min] at hc
    split at hc <;> omega
  · intro h
    have h2 := List.Nodup.length_le_of_subset (nodup_keysOf _) h
    rw [hn] at h2
    simp only [Semantics.min]
    split <;> omega

open Classical in
/-- Two maps of a type over keys of a listed finite sort are the same SMT value when they give the
keys of their entries the same values, and have the same default or keys that cover the sort. -/
theorem trV_map_eq_fin {D : List Data} (hD : DataOk D) {A B : Ty} {xs ys : List MapEntry}
    {d e : Value} (hA : FragTy D A) (hk : KeyFin D A B) (hd : HasV D d B) (he : HasV D e B)
    (hxs : ∀ x ∈ xs, HasV D (entKey x) A ∧ HasV D (entVal x) B)
    (hys : ∀ y ∈ ys, HasV D (entKey y) A ∧ HasV D (entVal y) B) :
    trV D (.MapV A B xs d) = trV D (.MapV A B ys e) ↔
      (trV D d = trV D e ∨ ∀ x ∈ keysOf (trT D A), ∃ q ∈ xs ++ ys, trV D (entKey q) = x) ∧
        ∀ k ∈ xs ++ ys, trV D (getE D d (entKey k) xs) = trV D (getE D e (entKey k) ys) := by
  have hdo := agrees_trV hD default d B hd
  have heo := agrees_trV hD default e B he
  have hxc := entries_canonical hD default hxs
  have hyc := entries_canonical hD default hys
  have hz := default_table_canonical default hk.1 hk.2
  have hfx : ∀ x ∈ keysOf (trT D A), __smtx_value_canonical default (lookupE (trV D d) x (trEs D xs)) = true :=
    fun x _ => lookupE_ok (P := fun v => __smtx_value_canonical default v = true) hdo.2
      fun p hp => (hxc p hp).2
  have hfy : ∀ x ∈ keysOf (trT D A), __smtx_value_canonical default (lookupE (trV D e) x (trEs D ys)) = true :=
    fun x _ => lookupE_ok (P := fun v => __smtx_value_canonical default v = true) heo.2
      fun p hp => (hyc p hp).2
  have hkey : ∀ q ∈ xs ++ ys, trV D (entKey q) ∈ keysOf (trT D A) := fun q hq =>
    mem_keysOf hk.1 (agrees_trV hD default _ A (by
      rcases List.mem_append.mp hq with hq | hq
      · exact (hxs q hq).1
      · exact (hys q hq).1)).1
  have hnot : ∀ x, (¬ ∃ q ∈ xs ++ ys, trV D (entKey q) = x) →
      lookupE (trV D d) x (trEs D xs) = trV D d ∧ lookupE (trV D e) x (trEs D ys) = trV D e := by
    intro x hx
    constructor
    · apply lookupE_of_not_mem
      rw [trEs_eq]; intro p hp
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hp
      exact fun h => hx ⟨k, List.mem_append_left _ hk', h⟩
    · apply lookupE_of_not_mem
      rw [trEs_eq]; intro p hp
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hp
      exact fun h => hx ⟨k, List.mem_append_right _ hk', h⟩
  simp only [trV, SmtValue.Map.injEq, trV_getE, erase_frag hA]
  rw [mapV_fin hk.1, mapV_fin hk.1, hdo.1, heo.1]
  constructor
  · intro h
    have hall := tableOf_inj default hz hfx hfy h
    refine ⟨?_, fun q hq => hall _ (hkey q hq)⟩
    by_cases hc : ∀ x ∈ keysOf (trT D A), ∃ q ∈ xs ++ ys, trV D (entKey q) = x
    · exact .inr hc
    · left
      simp only [not_forall] at hc
      obtain ⟨x, hx, hxn⟩ := hc
      have := hall x hx
      rw [(hnot x hxn).1, (hnot x hxn).2] at this
      exact this
  · rintro ⟨hde, hks⟩
    apply tableOf_ext
    intro x hx
    by_cases hq : ∃ q ∈ xs ++ ys, trV D (entKey q) = x
    · obtain ⟨q, hq', rfl⟩ := hq
      exact hks q hq'
    · rw [(hnot x hq).1, (hnot x hq).2]
      rcases hde with hde | hc
      · exact hde
      · exact absurd (hc x hx) hq

/-- `ProgData` where the fields are not refined: the parameters of the constructors are their
fields. -/
def ProgPlain (D : List Data) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c d i fs, findCtor D c = some (d, i, fs) →
      lookup_ctor cs c = .Ok (.Constructor c d.name (fs.map fun f => .Param f.1 f.2))

/-- Selecting a field only depends on the names of the parameters. -/
theorem select_field_params : ∀ {ps : List Param} {fs : List (Id × Ty)},
    List.Forall₂ FieldParam ps fs → ∀ (vs : List Value) (x : Id),
    select_field ps vs x = select_field (fs.map fun f => Param.Param f.1 f.2) vs x
  | [], [], .nil, _, _ => rfl
  | .Param y T :: _, f :: _, .cons hp hs, vs, x => by
    obtain ⟨rfl, _⟩ := hp
    cases vs with
    | nil => simp [select_field]
    | cons v vs =>
      simp only [List.map_cons, select_field]
      split
      · rfl
      · exact select_field_params hs vs x

/-- The values of a datatype of `D` are compared structurally. -/
theorem sort_equality_of {D : List Data} {P : Program} (hPD : ProgData D P) {c : Id} {d : Data}
    {i : Nat} {fs : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs)) :
    sort_equality P c = none := by
  cases P with
  | Program fns cs ss is eq _ =>
  obtain ⟨⟨ps, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
  simp only [sort_equality, hlc, hls]

open Classical in
theorem value_eq_k {D : List Data} (hD : DataOk D) (hO : O.Sound) (P : Program)
    (hPD : ProgData D P) :
    ∀ (k : Nat) (a b : Value) (T : Ty), sizeOf a < k → sizeOf b < k → EqTy D T → HasV D a T →
      HasV D b T → O.value_eq P fuel a b = .Ok (decide (trV D a = trV D b))
  | 0, _, _, _, h, _, _, _, _ => by omega
  | k + 1, a, b, T, hka, hkb, hE, ha, hb => by
    have hF := hasV_fragTy ha
    rcases fragTy_cases (hasV_fragTy ha) with
      rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    rotate_right 2
    · exact absurd hE.1 id
    · obtain ⟨xs, rfl, hxs⟩ := hasV_tuple ha
      obtain ⟨ys, rfl, hys⟩ := hasV_tuple hb
      rw [hO.value_eq]
      dsimp only
      rw [values_eq_of hO P xs ys _ hxs hys fun x hx y hy U hU hxU hyU =>
        value_eq_k hD hO P hPD k x y U (by
          have h1 := List.sizeOf_lt_of_mem hx
          simp only [Value.TupleV.sizeOf_spec] at hka
          omega) (by
          have h2 := List.sizeOf_lt_of_mem hy
          simp only [Value.TupleV.sizeOf_spec] at hkb
          omega) (eqTy_tuple hE U hU) hxU hyU]
      congr 1
      apply decide_eq_decide.mpr
      exact (trV_tuple_eq hD hF hxs hys).symm
    · obtain ⟨i, rfl⟩ := hasV_int ha
      obtain ⟨j, rfl⟩ := hasV_int hb
      rw [hO.value_eq]; simp [trV]
    · obtain ⟨i, rfl⟩ := hasV_bool ha
      obtain ⟨j, rfl⟩ := hasV_bool hb
      rw [hO.value_eq]; simp [trV]
    · obtain ⟨p, rfl⟩ := hasV_real ha
      obtain ⟨q, rfl⟩ := hasV_real hb
      rw [hO.value_eq]
      dsimp only
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro h; rw [h]
      · intro h
        simp only [trV, SmtValue.Real.injEq] at h
        have := Rat.cast_injective h
        rw [ratOf_num_den, ratOf_num_den] at this
        rw [this]
    · obtain ⟨x, rfl, _⟩ := hasV_bv ha
      obtain ⟨y, rfl, _⟩ := hasV_bv hb
      rw [hO.value_eq]; simp [trV]
    · cases a <;> try no_hasV ha
      cases b <;> try no_hasV hb
      rename_i xs ys
      simp only [HasV] at ha hb
      rw [hO.value_eq]
      dsimp only
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro h; rw [h]
      · intro h
        simp only [trV, SmtValue.Seq.injEq] at h
        rw [str_inj xs ys ha hb h]
    · obtain ⟨c, xs, d1, i, fs, rfl, hc, hs, hxs⟩ := hasV_data ha
      obtain ⟨c', ys, d2, i', fs', rfl, hc', hs', hys⟩ := hasV_data hb
      rw [hO.value_eq]
      dsimp only
      rw [sort_equality_of hPD hc]
      dsimp only
      have hiff := trV_adt_eq hD hc hc' (xs := xs) (ys := ys) (by simpa using hxs.length_eq)
        (by simpa using hys.length_eq)
      by_cases hcc : c = c'
      · subst hcc
        rw [hc] at hc'
        cases hc'
        rw [dite_eq_left_of_eq_true (eq_true rfl), values_eq_of hO P xs ys _ hxs hys
          fun x hx y hy U hU hxU hyU => value_eq_k hD hO P hPD k x y U (by
            have h1 := List.sizeOf_lt_of_mem hx
            simp only [Value.ADTV.sizeOf_spec] at hka
            omega) (by
            have h2 := List.sizeOf_lt_of_mem hy
            simp only [Value.ADTV.sizeOf_spec] at hkb
            omega) (by
            have hFD := hE.2.resolve_left id
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
            have hdm := (findCtor_spec hc).1
            have hcm := (findCtor_spec hc).2
            have hn : d1.name ∈ foNames D := by
              have := hFD.2
              simp only [FoIn] at this
              rw [hs]; exact this
            have hfo := hFD.1 _ hdm hn (c, fs) (List.mem_of_getElem? hcm) f hf
            exact ⟨hfo.1, .inr ⟨hFD.1, hfo.2⟩⟩) hxU hyU]
        congr 1
        apply decide_eq_decide.mpr
        rw [hiff]
        exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
      · rw [dite_eq_right_of_eq_false (eq_false hcc)]
        congr 1
        symm
        apply decide_eq_false
        rw [hiff]
        exact fun h => hcc h.1
    · obtain ⟨Ba, xs, rfl, hBa, hA, hxs⟩ := hasV_set ha
      obtain ⟨Bb, ys, rfl, hBb, _, hys⟩ := hasV_set hb
      rw [trV_retag xs hBa hA, trV_retag ys hBb hA]
      have hsz : ∀ x ∈ xs, ∀ y ∈ ys, sizeOf x < k ∧ sizeOf y < k := fun x hx y hy => by
        have h1 := List.sizeOf_lt_of_mem hx
        have h2 := List.sizeOf_lt_of_mem hy
        simp only [Value.SetV.sizeOf_spec] at hka hkb
        omega
      rw [hO.value_eq]
      dsimp only
      rw [subset_of hO P ys xs fun x hx y hy => value_eq_k hD hO P hPD k y x A
        (hsz x hx y hy).2 (hsz x hx y hy).1 hE (hys y hy) (hxs x hx)]
      dsimp only
      have hiff := trV_set_eq hD hA hxs hys
      by_cases h1 : ∀ w ∈ xs.map (trV D), w ∈ ys.map (trV D)
      · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true h1]),
          subset_of hO P xs ys fun y hy x hx => value_eq_k hD hO P hPD k x y A (hsz x hx y hy).1
            (hsz x hx y hy).2 hE (hxs x hx) (hys y hy)]
        congr 1
        apply decide_eq_decide.mpr
        rw [hiff]
        exact ⟨fun h2 w => ⟨h1 w, h2 w⟩, fun h w hw => (h w).mpr hw⟩
      · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false h1]; simp)]
        congr 1
        symm
        apply decide_eq_false
        rw [hiff]
        exact fun h => h1 fun w hw => (h w).mp hw
    · obtain ⟨A1, B1, xs, d, rfl, hA1, -, hA, _, hkA, hd, hxs⟩ := hasV_map ha
      obtain ⟨A2, B2, ys, e, rfl, hA2, -, _, _, _, he, hys⟩ := hasV_map hb
      simp only [Value.MapV.sizeOf_spec] at hka hkb
      have hent : ∀ x ∈ xs ++ ys, HasV D (entKey x) A ∧ sizeOf (entKey x) < k := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hxs x hx).1, by have := (sizeOf_entries hx).1; omega⟩
        · exact ⟨(hys x hx).1, by have := (sizeOf_entries hx).1; omega⟩
      have hkeys : ∀ ks ∈ [xs, ys], ∀ q ∈ ks, ∀ x ∈ xs ++ ys, O.value_eq P fuel (entKey x) (entKey q) =
          .Ok (decide (trV D (entKey x) = trV D (entKey q))) := by
        intro ks hks q hq x hx
        have hq' : q ∈ xs ++ ys := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hks
          rcases hks with rfl | rfl
          · exact List.mem_append_left _ hq
          · exact List.mem_append_right _ hq
        exact value_eq_k hD hO P hPD k _ _ A (hent x hx).2 (hent q hq').2 hF.2.2.2.1
          (hent x hx).1 (hent q hq').1
      have hvals : ∀ (ks : List MapEntry), ∀ q ∈ ks,
          O.value_eq P fuel (getE D d (entKey q) xs) (getE D e (entKey q) ys) =
          .Ok (decide (trV D (getE D d (entKey q) xs) = trV D (getE D e (entKey q) ys))) := by
        intro ks q _
        have h1 := getE_props (k := entKey q) hd hxs A1 B1
        have h2 := getE_props (k := entKey q) he hys A2 B2
        simp only [Value.MapV.sizeOf_spec] at h1 h2
        exact value_eq_k hD hO P hPD k _ _ B (by omega) (by omega) hF.2.2.2.2.1 h1.1 h2.1
      rcases hkA with hkA | hkF
      · have hiff := trV_map_eq hD hA hkA hd he hxs hys
        rw [← trV_map_retag (A' := A1) (B' := B1) (B := B) xs d hA1 hA,
          ← trV_map_retag (A' := A2) (B' := B2) (B := B) ys e hA2 hA] at hiff
        rw [hO.value_eq]
        dsimp only
        rw [value_eq_k hD hO P hPD k d e B (by omega) (by omega) hF.2.2.2.2.1 hd he]
        dsimp only
        by_cases hde : trV D d = trV D e
        · rw [dite_eq_left_of_eq_true (by simp [hde]),
            same_entries_of hO P xs ys d e xs (hkeys xs (by simp)) (hvals xs)]
          dsimp only
          by_cases h1 : ∀ q ∈ xs, trV D (getE D d (entKey q) xs) = trV D (getE D e (entKey q) ys)
          · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true h1]),
              same_entries_of hO P xs ys d e ys (hkeys ys (by simp)) (hvals ys)]
            congr 1
            apply decide_eq_decide.mpr
            rw [hiff]
            constructor
            · intro h2
              refine ⟨hde, fun q hk' => ?_⟩
              rcases List.mem_append.mp hk' with hk' | hk'
              · exact h1 q hk'
              · exact h2 q hk'
            · exact fun h q hk' => h.2 q (List.mem_append_right _ hk')
          · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false h1]; simp)]
            congr 1
            symm
            apply decide_eq_false
            rw [hiff]
            exact fun h => h1 fun q hk' => h.2 q (List.mem_append_left _ hk')
        · rw [dite_eq_right_of_eq_false (by simp [hde]), keys_cover_keyInf hD hPD hA hkA hA1]
          dsimp only
          rw [dite_eq_right_of_eq_false (by simp)]
          congr 1
          symm
          apply decide_eq_false
          rw [hiff]
          exact fun h => hde h.1
      · have hse : (match O.same_entries P fuel xs xs d ys e with
            | Result.Ok l => if _h : l = true then O.same_entries P fuel ys xs d ys e else Result.Ok false
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel) =
            Result.Ok (decide (∀ q ∈ xs ++ ys,
              trV D (getE D d (entKey q) xs) = trV D (getE D e (entKey q) ys))) := by
          rw [same_entries_of hO P xs ys d e xs (hkeys xs (by simp)) (hvals xs)]
          dsimp only
          by_cases h1 : ∀ q ∈ xs, trV D (getE D d (entKey q) xs) = trV D (getE D e (entKey q) ys)
          · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true h1]),
              same_entries_of hO P xs ys d e ys (hkeys ys (by simp)) (hvals ys)]
            congr 1
            apply decide_eq_decide.mpr
            exact ⟨fun h2 q hq => (List.mem_append.mp hq).elim (h1 q) (h2 q),
              fun h q hq => h q (List.mem_append_right _ hq)⟩
          · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false h1]; simp)]
            congr 1
            symm
            apply decide_eq_false
            exact fun h => h1 fun q hq => h q (List.mem_append_left _ hq)
        have hiff := trV_map_eq_fin hD hA hkF hd he hxs hys
        rw [← trV_map_retag (A' := A1) (B' := B1) (B := B) xs d hA1 hA,
          ← trV_map_retag (A' := A2) (B' := B2) (B := B) ys e hA2 hA] at hiff
        rw [hO.value_eq]
        dsimp only
        rw [value_eq_k hD hO P hPD k d e B (by omega) (by omega) hF.2.2.2.2.1 hd he]
        dsimp only
        by_cases hde : trV D d = trV D e
        · rw [dite_eq_left_of_eq_true (by simp [hde])]
          refine hse.trans ?_
          congr 1
          apply decide_eq_decide.mpr
          rw [hiff]
          exact ⟨fun h => ⟨.inl hde, h⟩, fun h => h.2⟩
        · rw [dite_eq_right_of_eq_false (by simp [hde]),
            keys_cover_keyFin hD hO hA hkF.1 hA1 (fun q hq => (hent q hq).1)
              (fun x hx q hq => by
                rcases List.mem_append.mp hq with hq' | hq'
                · exact hkeys xs (by simp) q hq' x hx
                · exact hkeys ys (by simp) q hq' x hx)]
          dsimp only
          by_cases hc : ∀ x ∈ keysOf (trT D A), ∃ q ∈ xs ++ ys, trV D (entKey q) = x
          · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true hc])]
            refine hse.trans ?_
            congr 1
            apply decide_eq_decide.mpr
            rw [hiff]
            exact ⟨fun h => ⟨.inr hc, h⟩, fun h => h.2⟩
          · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false hc]; simp)]
            congr 1
            symm
            apply decide_eq_false
            rw [hiff]
            exact fun h => h.1.elim hde hc

open Classical in
/-- The equality of the semantics on the values of a type is that of their SMT values. -/
theorem value_eq_hasV {D : List Data} (hD : DataOk D) (hO : O.Sound) (P : Program)
    (hPD : ProgData D P) {a b : Value}
    {T : Ty} (hE : EqTy D T) (ha : HasV D a T) (hb : HasV D b T) :
    O.value_eq P fuel a b = .Ok (decide (trV D a = trV D b)) :=
  value_eq_k hD hO P hPD (sizeOf a + sizeOf b + 1) a b T (by omega) (by omega) hE ha hb

theorem hasVs_no_closure {D : List Data} : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (HasV D) xs Ts → (∀ x ∈ xs, ∀ U ∈ Ts, HasV D x U → contains_function x = false) →
      any_contains_function xs = false
  | [], [], _, _ => by simp [any_contains_function]
  | x :: xs, T :: Ts, .cons h1 h2, hc => by
    simp only [any_contains_function, Bool.or_eq_false_iff]
    exact ⟨hc x (.head _) T (.head _) h1,
      hasVs_no_closure h2 fun y hy U hU => hc y (.tail _ hy) U (.tail _ hU)⟩

theorem no_closure_k {D : List Data} :
    ∀ (k : Nat) (a : Value) (T : Ty), sizeOf a < k → EqTy D T → HasV D a T →
      contains_function a = false
  | 0, _, _, h, _, _ => by omega
  | k + 1, a, T, hka, hE, ha => by
    rcases fragTy_cases (hasV_fragTy ha) with
      rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int ha; simp [contains_function]
    · obtain ⟨i, rfl⟩ := hasV_bool ha; simp [contains_function]
    · obtain ⟨p, rfl⟩ := hasV_real ha; simp [contains_function]
    · obtain ⟨x, rfl, _⟩ := hasV_bv ha; simp [contains_function]
    · cases a <;> try no_hasV ha
      simp [contains_function]
    · obtain ⟨c, xs, d1, i, fs, rfl, hc, hs, hxs⟩ := hasV_data ha
      simp only [contains_function]
      exact hasVs_no_closure hxs fun x hx U hU hxU => no_closure_k k x U (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hka
        omega) (by
        have hFD := hE.2.resolve_left id
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
        have hdm := (findCtor_spec hc).1
        have hcm := (findCtor_spec hc).2
        have hn : d1.name ∈ foNames D := by
          have := hFD.2
          simp only [FoIn] at this
          rw [hs]; exact this
        have hfo := hFD.1 _ hdm hn (c, fs) (List.mem_of_getElem? hcm) f hf
        exact ⟨hfo.1, .inr ⟨hFD.1, hfo.2⟩⟩) hxU
    · obtain ⟨Ba, xs, rfl, -, -, hxs⟩ := hasV_set ha
      simp only [contains_function]
      exact any_no_closure_iff.mpr fun x hx => no_closure_k k x A (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hka
        omega) hE (hxs x hx)
    · have hf := hasV_fragTy ha
      simp only [FragTy] at hf
      obtain ⟨A1, B1, xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map ha
      simp only [Value.MapV.sizeOf_spec] at hka
      simp only [contains_function, Bool.or_eq_false_iff]
      refine ⟨any_no_closure_map_iff.mpr fun k' v hm => ?_, no_closure_k k d B (by omega) hf.2.2.2.2.1 hd⟩
      have h1 := sizeOf_entries hm
      have h2 := hxs _ hm
      simp only [entKey, entVal] at h1 h2
      exact ⟨no_closure_k k k' A (by omega) hf.2.2.2.1 h2.1,
        no_closure_k k v B (by omega) hf.2.2.2.2.1 h2.2⟩
    · exact absurd hE.1 id
    · obtain ⟨xs, rfl, hxs⟩ := hasV_tuple ha
      simp only [contains_function]
      exact hasVs_no_closure hxs fun x hx U hU hxU => no_closure_k k x U (by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hka
        omega) (eqTy_tuple hE U hU) hxU

/-- The values of a type that the semantics compares have no closures. -/
theorem no_closure_hasV {D : List Data} {a : Value} {T : Ty} (hE : EqTy D T) (ha : HasV D a T) :
    contains_function a = false :=
  no_closure_k _ a T (Nat.lt_succ_self _) hE ha

open Classical in
/-- The value of a key in a map of a type: its first entry of the key, else the default. -/
theorem map_get_hasV {D : List Data} (hD : DataOk D) (hO : O.Sound) (P : Program)
    (hPD : ProgData D P) {xs : List MapEntry} {d k : Value} {A B : Ty}
    (hE : EqTy D A)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) (hd : HasV D d B)
    (hk : HasV D k A) :
    O.map_get P fuel xs k d = .Ok (getE D d k xs) ∧ HasV D (getE D d k xs) B := by
  refine ⟨map_get_of hO P d k xs fun e he => value_eq_hasV hD hO P hPD hE (hxs e he).1 hk, ?_⟩
  rcases getE_mem D d k xs with h | ⟨e, he, h⟩
  · rw [h]; exact hd
  · rw [h]; exact (hxs e he).2

/-- The selection of a key in the map of a value of a type of maps. -/
theorem trV_select {D : List Data} (hD : DataOk D) {A B : Ty} {xs : List MapEntry} {d : Value}
    (hA : FragTy D A) (hkA : KeyInf D A) (hd : HasV D d B)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) (k : Value) :
    __smtx_model_eval_select (trV D (.MapV A B xs d)) (trV D k) = trV D (getE D d k xs) := by
  rw [trV_getE]
  simp only [trV, erase_frag hA]
  rw [mapV_inf hkA.finKey]
  exact select_eq default _ _ (default_canonical hD default hkA hd) _
    (entries_canonical hD default hxs) _

/-- The selection of a key of its type in the map of a value of a type of maps of the bridge. -/
theorem trV_select_ok {D : List Data} (hD : DataOk D) {A B : Ty} {xs : List MapEntry} {d : Value}
    (hA : FragTy D A) (hkA : KeyOk D A B) (hd : HasV D d B)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) {k : Value} (hk : HasV D k A) :
    __smtx_model_eval_select (trV D (.MapV A B xs d)) (trV D k) = trV D (getE D d k xs) := by
  rcases hkA with hkA | hkF
  · exact trV_select hD hA hkA hd hxs k
  rw [trV_getE]
  simp only [trV, erase_frag hA]
  have hdo := agrees_trV hD default d B hd
  have hxc := entries_canonical hD default hxs
  rw [mapV_fin hkF.1, hdo.1]
  exact select_tableOf default (default_table_canonical default hkF.1 hkF.2)
    (fun x _ => lookupE_ok (P := fun v => __smtx_value_canonical default v = true) hdo.2
      fun p hp => (hxc p hp).2)
    (mem_keysOf hkF.1 (agrees_trV hD default k A hk).1)

open Classical in
/-- The removal of the first entry of a key from the entries of a map of a type. -/
theorem map_remove_hasV {D : List Data} (hD : DataOk D) (hO : O.Sound) (P : Program)
    (hPD : ProgData D P) {k : Value} {A B : Ty} (hE : EqTy D A) (hk : HasV D k A) :
    ∀ {xs ys : List MapEntry}, (∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) →
      map_remove O P fuel xs k = .Ok ys →
      (∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) B) ∧
        ∀ (dd x : SmtValue), x ≠ trV D k → lookupE dd x (trEs D ys) = lookupE dd x (trEs D xs)
  | [], ys, _, h => by
    simp only [map_remove] at h; cases h
    exact ⟨(fun _ h => nomatch h), fun _ _ _ => rfl⟩
  | .MapEntry a b :: xs, ys, hxs, h => by
    have ha : HasV D a A := (hxs _ (.head _)).1
    simp only [map_remove] at h
    rw [value_eq_hasV hD hO P hPD hE ha hk] at h
    dsimp only at h
    by_cases hak : trV D a = trV D k
    · rw [dite_eq_left_of_eq_true (by simp [hak])] at h
      obtain ⟨h1, h2⟩ := map_remove_hasV hD hO P hPD hE hk (fun e he => hxs e (.tail _ he)) h
      refine ⟨h1, fun dd x hx => ?_⟩
      simp only [trEs, lookupE]
      rw [ite_eq_right (by rw [hak]; exact Ne.symm hx), h2 dd x hx]
    · rw [dite_eq_right_of_eq_false (by simp [hak])] at h
      cases hr : map_remove O P fuel xs k with
      | Ok zs =>
        rw [hr] at h
        simp only [Result.Ok.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := map_remove_hasV hD hO P hPD hE hk (fun e he => hxs e (.tail _ he)) hr
        refine ⟨fun e he => ?_, fun dd x hx => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact hxs _ (.head _)
          · exact h1 e he
        · simp only [trEs, lookupE]
          rw [h2 dd x hx]
      | Stuck => rw [hr] at h; cases h
      | OutOfFuel => rw [hr] at h; cases h

open Classical in
/-- The update of a key in the entries of a map of a type. -/
theorem map_put_hasV {D : List Data} (hD : DataOk D) (hO : O.Sound) (P : Program)
    (hPD : ProgData D P) {xs ys : List MapEntry} {k v : Value} {A B : Ty} (hE : EqTy D A)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) (hk : HasV D k A)
    (hv : HasV D v B) (h : map_put O P fuel xs k v = .Ok ys) :
    (∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) B) ∧
      ∀ (dd x : SmtValue),
        lookupE dd x (trEs D ys) = lookupE dd x ((trV D k, trV D v) :: trEs D xs) := by
  simp only [map_put] at h
  cases hr : map_remove O P fuel xs k with
  | Ok zs =>
    rw [hr] at h
    simp only [Result.Ok.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := map_remove_hasV hD hO P hPD hE hk hxs hr
    refine ⟨fun e he => ?_, fun dd x => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hk, hv⟩
      · exact h1 e he
    · simp only [trEs, lookupE]
      split
      · rfl
      · rename_i hx
        rw [h2 dd x fun h => hx h.symm]
  | Stuck => rw [hr] at h; cases h
  | OutOfFuel => rw [hr] at h; cases h

/-- The store of a key in the map of a value of a type of maps. -/
theorem trV_store {D : List Data} (hD : DataOk D) {A B : Ty} {xs ys : List MapEntry}
    {d k v : Value} (hA : FragTy D A) (hkA : KeyInf D A) (hd : HasV D d B)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B)
    (hys : ∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) B) (hk : HasV D k A)
    (hv : HasV D v B)
    (hl : ∀ (dd x : SmtValue),
      lookupE dd x (trEs D ys) = lookupE dd x ((trV D k, trV D v) :: trEs D xs)) :
    __smtx_model_eval_store (trV D (.MapV A B xs d)) (trV D k) (trV D v) =
      trV D (.MapV A B ys d) := by
  simp only [trV, erase_frag hA]
  rw [mapV_inf hkA.finKey, mapV_inf hkA.finKey, store_eq]
  have hkv := entries_canonical hD default (es := .MapEntry k v :: xs) fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hk, hv⟩
    · exact hxs e he
  congr 1
  exact mapOf_ext default _ _ (default_canonical hD default hkA hd) hkv
    (entries_canonical hD default hys) fun x => (hl _ x).symm

/-- The store of a key in the map of a value of a type of maps of the bridge. -/
theorem trV_store_ok {D : List Data} (hD : DataOk D) {A B : Ty} {xs ys : List MapEntry}
    {d k v : Value} (hA : FragTy D A) (hkA : KeyOk D A B) (hd : HasV D d B)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B)
    (hys : ∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) B) (hk : HasV D k A)
    (hv : HasV D v B)
    (hl : ∀ (dd x : SmtValue),
      lookupE dd x (trEs D ys) = lookupE dd x ((trV D k, trV D v) :: trEs D xs)) :
    __smtx_model_eval_store (trV D (.MapV A B xs d)) (trV D k) (trV D v) =
      trV D (.MapV A B ys d) := by
  rcases hkA with hkA | hkF
  · exact trV_store hD hA hkA hd hxs hys hk hv hl
  simp only [trV, erase_frag hA]
  have hdo := agrees_trV hD default d B hd
  have hxc := entries_canonical hD default hxs
  rw [mapV_fin hkF.1, mapV_fin hkF.1, hdo.1,
    store_tableOf default (default_table_canonical default hkF.1 hkF.2)
      (fun x _ => lookupE_ok (P := fun v => __smtx_value_canonical default v = true) hdo.2
        fun p hp => (hxc p hp).2)
      (mem_keysOf hkF.1 (agrees_trV hD default k A hk).1) (agrees_trV hD default v B hv).2]
  congr 1
  apply tableOf_ext
  intro x _
  rw [hl, lookupE]
  by_cases hx : x = trV D k
  · subst hx; simp
  · simp [hx, Ne.symm hx]

/-- Every listed value of the sort of a type of keys of a listed finite sort is that of a value of
the type. -/
theorem key_of_keysOf {D : List Data} {A : Ty} (hA : FragTy D A) {x : SmtValue}
    (hx : x ∈ keysOf (trT D A)) : ∃ u, HasV D u A ∧ trV D u = x := by
  cases A with
  | BooleanType =>
    simp only [trT, keysOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨.BoolV false, trivial, rfl⟩
    · exact ⟨.BoolV true, trivial, rfl⟩
  | BVType s w =>
    simp only [FragTy] at hA
    simp only [trT, keysOf, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨.BVV s w i, hasV_bv_of hA (Int.natCast_nonneg i) (by exact_mod_cast hi), ?_⟩
    have hw : native_nat_to_int w.toNat = w := Int.toNat_of_nonneg (by omega)
    simp only [trV, hw]
    rfl
  | ADTType s args =>
    cases args with
    | nil => simp only [trT] at hx; split at hx <;> simp [keysOf] at hx
    | cons _ _ => simp [trT, keysOf] at hx
  | TupleType Ts => simp only [trT] at hx; split at hx <;> simp [keysOf] at hx
  | _ => first | exact absurd hA id | simp [trT, keysOf] at hx

/-- Maps of a type of the bridge with the same default and the same values at the keys of their
entries are the same SMT value. -/
theorem trV_map_eq_of {D : List Data} (hD : DataOk D) {A B : Ty} {xs ys : List MapEntry}
    {d e : Value} (hA : FragTy D A) (hk : KeyOk D A B) (hd : HasV D d B) (he : HasV D e B)
    (hxs : ∀ x ∈ xs, HasV D (entKey x) A ∧ HasV D (entVal x) B)
    (hys : ∀ y ∈ ys, HasV D (entKey y) A ∧ HasV D (entVal y) B) (hde : trV D d = trV D e)
    (hks : ∀ k ∈ xs ++ ys, trV D (getE D d (entKey k) xs) = trV D (getE D e (entKey k) ys)) :
    trV D (.MapV A B xs d) = trV D (.MapV A B ys e) := by
  rcases hk with hI | hF
  · exact (trV_map_eq hD hA hI hd he hxs hys).mpr ⟨hde, hks⟩
  · exact (trV_map_eq_fin hD hA hF hd he hxs hys).mpr ⟨.inl hde, hks⟩

/-- Two maps of a type of the bridge are the same SMT value where they give every key of the type
the same value, and, over keys of an infinite sort, have the same default. -/
theorem trV_map_ext {D : List Data} (hD : DataOk D) {A B : Ty} {xs ys : List MapEntry}
    {d e : Value} (hA : FragTy D A) (hk : KeyOk D A B) (hd : HasV D d B) (he : HasV D e B)
    (hxs : ∀ x ∈ xs, HasV D (entKey x) A ∧ HasV D (entVal x) B)
    (hys : ∀ y ∈ ys, HasV D (entKey y) A ∧ HasV D (entVal y) B)
    (hdef : KeyInf D A → trV D d = trV D e)
    (hl : ∀ u, HasV D u A → trV D (getE D d u xs) = trV D (getE D e u ys)) :
    trV D (.MapV A B xs d) = trV D (.MapV A B ys e) := by
  rcases hk with hI | hF
  · refine (trV_map_eq hD hA hI hd he hxs hys).mpr ⟨hdef hI, fun k hk => hl _ ?_⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact (hxs k hk).1
    · exact (hys k hk).1
  · simp only [trV, erase_frag hA]
    rw [mapV_fin hF.1, mapV_fin hF.1, (agrees_trV hD default d B hd).1,
      (agrees_trV hD default e B he).1]
    congr 1
    apply tableOf_ext
    intro x hx
    obtain ⟨u, hu, rfl⟩ := key_of_keysOf hA hx
    rw [← trV_getE, ← trV_getE]
    exact hl u hu

end Equality

/-! ## Fields -/

theorem lookupIdx_none {α : Type} {c : Id} {cs : List (Id × α)} (h : c ∉ cs.map (·.1)) :
    lookupIdx c cs = none := by
  cases hl : lookupIdx c cs with
  | none => rfl
  | some r =>
    obtain ⟨i, a⟩ := r
    exact absurd (List.mem_map.mpr ⟨(c, a), List.mem_of_getElem? (lookupIdx_spec hl), rfl⟩) h

/-- The constructor of `cs` that has the field `x`, with the index and the type of the field. -/
def selIn (x : Id) : List (Id × List (Id × Ty)) → Option (Nat × Nat × Ty)
  | [] => none
  | c :: cs =>
    match lookupIdx x c.2 with
    | some r => some (0, r)
    | none => (selIn x cs).map fun r => (r.1 + 1, r.2)

/-- The datatype and the constructor that have the field `x`, with the index and the type of
the field. -/
def findSel (D : List Data) (x : Id) : Option (Data × Nat × Nat × Ty) :=
  D.findSome? fun d => (selIn x d.ctors).map fun r => (d, r)

theorem selIn_spec {x : Id} : ∀ {cs : List (Id × List (Id × Ty))} {i j : Nat} {T : Ty},
    selIn x cs = some (i, j, T) → ∃ c fs, cs[i]? = some (c, fs) ∧ fs[j]? = some (x, T)
  | [], _, _, _, h => by cases h
  | c :: cs, i, j, T, h => by
    simp only [selIn] at h
    split at h
    · rename_i r hr
      cases h
      exact ⟨c.1, c.2, rfl, lookupIdx_spec hr⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, hjT⟩ := h
      obtain ⟨r1, r2, r3⟩ := r
      cases hjT
      simpa using selIn_spec (cs := cs) hr

theorem findSel_spec {D : List Data} {x : Id} {d : Data} {i j : Nat} {T : Ty}
    (h : findSel D x = some (d, i, j, T)) :
    d ∈ D ∧ ∃ c fs, d.ctors[i]? = some (c, fs) ∧ fs[j]? = some (x, T) := by
  obtain ⟨d', hd', hk⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hk
  obtain ⟨k, hk, rfl, rfl⟩ := hk
  exact ⟨hd', selIn_spec hk⟩

theorem selIn_of {x : Id} : ∀ {cs : List (Id × List (Id × Ty))},
    (cs.flatMap fun c => c.2.map (·.1)).Nodup → ∀ {i j : Nat} {c : Id} {fs : List (Id × Ty)}
    {T : Ty}, cs[i]? = some (c, fs) → fs[j]? = some (x, T) → selIn x cs = some (i, j, T)
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | k :: cs, hn, i, j, c, fs, T, hi, hj => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨hk, hcs, hdis⟩ := hn
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [selIn, lookupIdx_of hk hj]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have hx : x ∈ cs.flatMap fun c => c.2.map (·.1) :=
        List.mem_flatMap.mpr ⟨(c, fs), List.mem_of_getElem? hi,
          List.mem_map.mpr ⟨(x, T), List.mem_of_getElem? hj, rfl⟩⟩
      have hnot : x ∉ k.2.map (·.1) := fun hm => hdis x hm x hx rfl
      simp only [selIn, lookupIdx_none hnot, selIn_of hcs hi hj, Option.map_some]

theorem sels_nodup {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) :
    (d.ctors.flatMap fun c => c.2.map (·.1)).Nodup :=
  (List.nodup_flatMap.mp hD.sels).1 d hd

/-- The field of index `j` of the constructor of index `i` of a datatype of `D` is found by its
name. -/
theorem findSel_of {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) {c x : Id}
    {i j : Nat} {fs : List (Id × Ty)} {T : Ty} (hi : d.ctors[i]? = some (c, fs))
    (hj : fs[j]? = some (x, T)) : findSel D x = some (d, i, j, T) := by
  have hxm : x ∈ d.ctors.flatMap fun c => c.2.map (·.1) :=
    List.mem_flatMap.mpr ⟨(c, fs), List.mem_of_getElem? hi,
      List.mem_map.mpr ⟨(x, T), List.mem_of_getElem? hj, rfl⟩⟩
  have hin := selIn_of (sels_nodup hD hd) hi hj
  cases hf : findSel D x with
  | none =>
    rw [findSel, List.findSome?_eq_none_iff] at hf
    have := hf d hd
    rw [hin] at this
    cases this
  | some r =>
    obtain ⟨d', i', j', T'⟩ := r
    obtain ⟨hd', c', fs', hi', hj'⟩ := findSel_spec hf
    have hxm' : x ∈ d'.ctors.flatMap fun c => c.2.map (·.1) :=
      List.mem_flatMap.mpr ⟨(c', fs'), List.mem_of_getElem? hi',
        List.mem_map.mpr ⟨(x, T'), List.mem_of_getElem? hj', rfl⟩⟩
    have hdd : d' = d := by
      by_contra hne
      have hdis := (List.nodup_flatMap.mp hD.sels).2
      rcases List.mem_iff_getElem.mp hd with ⟨a, ha, rfl⟩
      rcases List.mem_iff_getElem.mp hd' with ⟨b, hb, hbe⟩
      have hab : a ≠ b := fun e => hne (by subst e; exact hbe.symm)
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have := List.pairwise_iff_getElem.mp hdis a b ha hb hlt
        exact this hxm (hbe ▸ hxm')
      · have := List.pairwise_iff_getElem.mp hdis b a hb ha hlt
        exact this (hbe ▸ hxm') hxm
    subst hdd
    have h2 := selIn_of (sels_nodup hD hd) hi' hj'
    rw [hin] at h2
    cases h2
    rfl

/-- The component of an index of a tuple: the indices are from one. -/
theorem nth_spec : ∀ (vs : List Value) (i : Int) (v : Value), nth vs i = .Ok v →
    1 ≤ i ∧ vs[(i - 1).toNat]? = some v
  | [], _, _, h => by simp [nth] at h
  | w :: ws, i, v, h => by
    rw [nth] at h
    by_cases hi : i = 1
    · subst hi
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
      cases h
      exact ⟨Int.le_refl _, rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false hi)] at h
      obtain ⟨h1, h2⟩ := nth_spec ws (i - 1) v h
      refine ⟨by omega, ?_⟩
      have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
      rw [this, List.getElem?_cons_succ]
      exact h2

theorem select_field_spec : ∀ (fs : List (Id × Ty)) (vs : List Value) {x : Id} {v : Value},
    select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok v →
    ∃ (j : Nat) (T : Ty), fs[j]? = some (x, T) ∧ vs[j]? = some v
  | [], _, _, _, h => by rw [List.map_nil, select_field] at h; cases h
  | f :: fs, [], _, _, h => by rw [List.map_cons, select_field] at h; cases h
  | f :: fs, w :: vs, x, v, h => by
    rw [List.map_cons, select_field] at h
    split at h
    · rename_i hf
      cases h
      obtain ⟨f1, f2⟩ := f
      cases hf
      exact ⟨0, f2, rfl, rfl⟩
    · obtain ⟨j, T, hj, hv⟩ := select_field_spec fs vs h
      exact ⟨j + 1, T, by simpa using hj, by simpa using hv⟩

/-- The argument of index `j` of a constructor applied to the values `as`. -/
theorem arg_nth_applyVs (f : SmtValue) : ∀ (as : List SmtValue) (j : Nat) (a : SmtValue),
    as[j]? = some a → __smtx_apply_arg_nth_value (applyVs f as) j as.length = a := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro j a h; simp at h
  | append_singleton bs b ih =>
    intro j a h
    rw [applyVs_snoc]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      __smtx_apply_arg_nth_value, native_ite, native_nateq]
    by_cases hj : j = bs.length
    · subst hj
      simp at h
      simp [h]
    · have hlt : j < bs.length := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simp at this
        omega
      rw [List.getElem?_append_left hlt] at h
      simp [hj, ih j a h]

theorem dtc_num_sels (dd : SmtDatatypeDecl) : ∀ c : SmtDatatypeCons,
    __smtx_dtc_num_sels c = (consFields (__smtx_dtc_resolve c dd)).length
  | .unit => by simp [__smtx_dtc_num_sels, __smtx_dtc_resolve, consFields]
  | .cons U c => by
    cases U <;>
      simp [__smtx_dtc_num_sels, __smtx_dtc_resolve, consFields, dtc_num_sels dd c]

theorem dt_num_sels (dd : SmtDatatypeDecl) : ∀ (d : SmtDatatype) (i : Nat),
    __smtx_dt_num_sels d i = (((ctorFields (__smtx_dt_resolve d dd) i).map List.length).getD 0)
  | .null, i => by cases i <;> simp [__smtx_dt_num_sels, __smtx_dt_resolve, ctorFields]
  | .sum c d, 0 => by simp [__smtx_dt_num_sels, __smtx_dt_resolve, ctorFields, dtc_num_sels dd c]
  | .sum c d, i + 1 => by
    simp [__smtx_dt_num_sels, __smtx_dt_resolve, ctorFields, dt_num_sels dd d i]

theorem ret_typeof_sel_rec : ∀ (d : SmtDatatype) (i j : Nat),
    __smtx_ret_typeof_sel_rec d i j = (((ctorFields d i).bind (·[j]?)).getD .None)
  | .null, i, j => by cases i <;> cases j <;> simp [__smtx_ret_typeof_sel_rec, ctorFields]
  | .sum .unit d, 0, j => by cases j <;> simp [__smtx_ret_typeof_sel_rec, ctorFields, consFields]
  | .sum (.cons T c) d, 0, 0 => by simp [__smtx_ret_typeof_sel_rec, ctorFields, consFields]
  | .sum (.cons T c) d, 0, j + 1 => by
    have := ret_typeof_sel_rec (.sum c d) 0 j
    simp [__smtx_ret_typeof_sel_rec, ctorFields, consFields] at this ⊢
    exact this
  | .sum c d, i + 1, j => by
    simp [__smtx_ret_typeof_sel_rec, ctorFields, ret_typeof_sel_rec d i j]

/-! ## Reals -/

/-- The greatest common divisor of the semantics is that of the integers. -/
theorem gcd_nat (m k : Nat) : Inox.Semantics.gcd (m : Int) (k : Int) = (Nat.gcd m k : Int) := by
  induction k using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    rw [Inox.Semantics.gcd]
    split
    · next h =>
      have : k = 0 := by omega
      subst this; simp
    · next h =>
      have hk : 0 < k := by omega
      rw [← Int.natCast_mod, ih (m % k) (Nat.mod_lt _ hk) k]
      congr 1
      rw [Nat.gcd_comm m k, Nat.gcd_rec k m]
      exact Nat.gcd_comm _ _

theorem sign_eq {d : Int} (h : d ≠ 0) :
    (if _h : d < 0 then (0 : Int) - 1 else 1) = d.sign := by
  rcases Int.lt_trichotomy d 0 with h1 | h1 | h1
  · simp [h1, Int.sign_eq_neg_one_of_neg h1]
  · exact absurd h1 h
  · simp [Int.not_lt.mpr (Int.le_of_lt h1), Int.sign_eq_one_of_pos h1]

theorem ratOf_num (n d : Int) : (ratOf n d).num = d.sign * n / (d.gcd n : Int) := by
  rw [ratOf, ← Rat.divInt_eq_div, Rat.num_divInt]

theorem ratOf_den (n d : Int) (h : d ≠ 0) :
    ((ratOf n d).den : Int) = d.sign * d / (d.gcd n : Int) := by
  rw [ratOf, ← Rat.divInt_eq_div, Rat.den_divInt, ite_eq_right h, Int.sign_mul_self_eq_natAbs]; simp

/-- A fraction of the semantics is the rational that it is, in lowest terms. -/
theorem real_eq {n d : Int} (h : d ≠ 0) :
    real n d = .Ok (.RealV (ratOf n d).num (ratOf n d).den) := by
  have hg : Inox.Semantics.gcd (Inox.Semantics.abs n) (Inox.Semantics.abs d) = (d.gcd n : Int) := by
    have ha : ∀ x : Int, Inox.Semantics.abs x = (x.natAbs : Int) := by
      intro x; rw [Inox.Semantics.abs]; split <;> omega
    rw [ha, ha, gcd_nat, Nat.gcd_comm]
    rfl
  have hdn : ((d.gcd n : Nat) : Int) ∣ n := Int.gcd_dvd_right _ _
  have hdd : ((d.gcd n : Nat) : Int) ∣ d := Int.gcd_dvd_left _ _
  simp only [real, dite_eq_right h, hg, sign_eq h, ratOf_num, ratOf_den n d h,
    Int.mul_ediv_assoc _ hdn, Int.mul_ediv_assoc _ hdd]

/-! ## Bit-vectors -/

theorem pow2_toNat : ∀ (k : Nat) (w : Int), w.toNat = k → 0 ≤ w → pow2 w = 2 ^ k
  | 0, w, hk, hw => by
    have : w = 0 := by omega
    subst this
    rw [pow2]; simp
  | k + 1, w, hk, hw => by
    rw [pow2]
    have hn : ¬ w ≤ 0 := by omega
    rw [dite_eq_right hn, pow2_toNat k (w - 1) (by omega) (by omega), Int.pow_succ, Int.mul_comm]

/-- The power of two of the semantics is that of the integers. -/
theorem pow2_eq {w : Int} (hw : 0 ≤ w) : pow2 w = 2 ^ w.toNat := pow2_toNat _ w rfl hw

/-- The power of two of Logos is that of the integers. -/
theorem int_pow2_eq {w : Int} (hw : 0 ≤ w) : native_int_pow2 w = 2 ^ w.toNat := by
  simp [native_int_pow2, native_zexp_total, Int.not_lt.mpr hw]

theorem two_pow_pos (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

/-- A bit-vector of the semantics is a value of its type. -/
theorem hasV_bvmk {D : List Data} {s : Bool} {w : Int} (hw : 0 < w) (z : Int) :
    HasV D (bv s w z) (.BVType s w) := by
  rw [bv, pow2_eq (Int.le_of_lt hw)]
  exact hasV_bv_of hw (Int.emod_nonneg _ (Int.ne_of_gt (two_pow_pos _)))
    (Int.emod_lt_of_pos _ (two_pow_pos _))

theorem trV_bvmk {D : List Data} {s : Bool} {w : Int} (hw : 0 < w) (z : Int) :
    trV D (bv s w z) = .Binary w (z % 2 ^ w.toNat) := by
  rw [bv, pow2_eq (Int.le_of_lt hw)]; rfl

end Inox.Bridge
