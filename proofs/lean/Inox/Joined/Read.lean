/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.InputPolarity
public import Inox.InterpParams
public import Inox.Joined.Never
public import Inox.Joined.TypedOfTy
public import Inox.Joined.LeafTcv
public import Inox.Joined.ChainCodes
public import Inox.Joined.TypingGraphTy
public import Inox.Reached
public import Inox.Halts
public import Inox.Input
public import Inox.Lowered
public import Inox.MergeFn
public import Inox.Joined.BoolInv
public import Inox.Joined.SettledDefs
public import Inox.Simplified
public import Inox.Closures
public import Inox.LamBodies
public import Inox.Countable
public import Inox.ClassCodes
public import Inox.Joined.ClosedEnv
public import Inox.TypeSubst
public import Inox.TypingClass
public import Inox.PropRead
public import Inox.PropLets
public import Inox.Extensional
public import Inox.BoundTyping
public import Inox.Lowered.TypingOf
public import Inox.Lowered.PropAssumes
public import Inox.Joined.SetGuard
public import Inox.Joined.StepCtx
public import Inox.Joined.StepInhab
public import Inox.Joined.ExactInhab
public import Inox.Joined.BodyLets
public import Inox.Joined.TruthSteps
public import Inox.Joined.ExtEval
public import Inox.Joined.ExtStep
public import Inox.Joined.InlineCalls
public import Inox.Quotient.CmpSorts
public import Inox.ApplyTyping
public import Inox.Joined.AdmitsLams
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

namespace Inox.Lowered
open Inox.Semantics

mutual
/-- No map of the kind has keys of Booleans or bit-vectors (`finTag`), at any depth of its sets,
maps and tuples. -/
def LK.noFinKeys : LK → Bool
  | .mmap A _ k w => !(A.any fun T => finTag (erase T)) && k.noFinKeys && w.noFinKeys
  | .mset _ e => e.noFinKeys
  | .tuple ks | .tupd _ ks => LK.noFinKeyss ks
  | _ => true
/-- `LK.noFinKeys` of each kind. -/
def LK.noFinKeyss : List LK → Bool
  | [] => true
  | k :: ks => k.noFinKeys && LK.noFinKeyss ks
end


end Inox.Lowered

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem eqPrim)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## The input -/

/-- The types that are read: bit-vectors are signed, as Inox reads them by default, or
unsigned. -/
def isPrimTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ | .StringType => true
  | _ => false

/-- The type of a variable of the query is that of the variable of the input, where Logos
reads a signed bit-vector as an unsigned one. -/
def primEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType
  | .StringType, .StringType => true
  | .BVType _ w, .BVType s' w' => !s' && w == w'
  | _, _ => false

theorem primEq_prim {a b : Ty} (h : primEq a b = true) : isPrimTy a = true := by
  cases a <;> cases b <;> simp_all [primEq, isPrimTy]

/-- The type of signed bit-vectors. -/
def isSignedTy : Ty → Bool
  | .BVType s _ => s
  | _ => false

/-- The unsigned view of a signed bit-vector, the value of the variable of the query of a
variable of the input of a signed bit-vector. -/
def unsignedOf : Value → Value
  | .BVV _ w x => .BVV false w x
  | v => v

/-- The type of a datatype, or a type parameter that no type argument binds, as an uninterpreted
sort of the input is, whose values are integers that Logos wraps in a datatype. -/
def isDataTy : Ty → Bool
  | .ADTType _ _ | .TypeParameter _ => true
  | _ => false

/-- The type parameter `T`, with the constructor of the datatype of Logos that wraps the integers
of its values, where `τ` matches it with one. -/
def wrapTy (τ : List (Id × Id)) : Ty → Option (Id × Id)
  | .TypeParameter a => (τ.lookup a).map (a, ·)
  | _ => none

/-- The instances of the datatypes of the input at type arguments that the lowering reads. Each has
a name (`name`), which the kind `.data` of its values has, and is of a sort (`sort`) at type
arguments (`targs`); `has` holds of the datatypes without type parameters whose values are elements
of sets and maps, and `rich` of the datatypes, at type arguments, whose fields are of any types, such
as sets and maps: their values are of the kinds of the types of their fields; `richId` holds of the
names of these. `low` gives the types of results of function values that are lowered along the type
(`lowA`), such as sets and maps with function values inside, with the kinds of their values.
`eqTyped` holds of the names of instances whose sorts have an equality of their own that has the
types of the fields (`EqCov`). -/
structure Insts where
  has : Id → Bool := fun _ => false
  rich : Id → List Ty → Bool := fun _ _ => false
  richId : Id → Bool := fun _ => false
  name : Id → List Ty → Id := fun s _ => s
  sort : Id → Id := id
  targs : Id → List Ty := fun _ => []
  low : Ty → Option LK := fun _ => none
  eqTyped : Id → Bool := fun _ => false

/-- `low`, which holds of no type of function values. -/
def Insts.lowOf (ds : Insts) : Ty → Option LK
  | .FunctionType _ _ | .PiType _ _ => none
  | T => ds.low T

instance : CoeFun Insts fun _ => Id → Bool := ⟨Insts.has⟩

mutual
/-- The kind of the elements of a set, or of the keys or the values of a map, of the type `A`: the
scalars, bit-vectors of a positive width among them, the wrappers of a type parameter that `τ`
matches with a constructor, the values of a datatype of `ds`, and tuples,
sets and maps of such elements, where the keys of the maps are of types that the program counts as infinite
whatever its sorts (`countless`), as the lowering keeps the normal forms of these alone (`foK`). -/
def ekOf (τ : List (Id × Id)) (ds : Insts) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .StringType => some .str
  | .CharType => some .char
  | .UnitType => some .unit
  | .RoundingModeType => some .rm
  | .BVType s w => if 0 < w then some (if s then .sbv w else .bv false w) else none
  | .FPType e s => if 1 ≤ e ∧ 2 ≤ s then some (.fp e s) else none
  | .TypeParameter a => (τ.lookup a).map fun c => .wrap (a, c)
  | .ADTType s Us => if ds.rich s Us then some (.data (ds.name s (erase_all Us)))
    else if Us.isEmpty && ds s then some (.data s) else none
  | .RefinementType _ T _ => ekOf τ ds T
  | .TupleType Ts => (ekOfs τ ds Ts).map .tuple
  | .SetType A => (ekOf τ ds A).map (.mset (some (erase A)))
  | .MapType A B => match ekOf τ ds A, ekOf τ ds B, countless (erase A) with
    | some k, some w, true => some (.mmap (some (erase A)) (some (erase B)) k w)
    | _, _, _ => none
  | .SigmaType ps U => (ekPs τ ds ps (match ekOf τ ds U with
    | some k => some [k]
    | none => none)).map .tuple
  | _ => none
/-- `ekOf` of each type. -/
def ekOfs (τ : List (Id × Id)) (ds : Insts) : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match ekOf τ ds T, ekOfs τ ds Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
/-- `ekOf` of the type of each parameter, before other kinds. -/
def ekPs (τ : List (Id × Id)) (ds : Insts) : List Param → Option (List LK) → Option (List LK)
  | [], r => r
  | .Param _ T :: ps, r => match ekOf τ ds T, ekPs τ ds ps r with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

/-- The kind of a dependent tuple is that of the tuple of its components. -/
theorem ekOf_sigma {τ : List (Id × Id)} {ds : Insts} (ps : List Param) (U : Ty) :
    ekOf τ ds (.SigmaType ps U) = ekOf τ ds (.TupleType (param_types ps ++ [U])) := by
  have h : ∀ ps : List Param, ekPs τ ds ps (match ekOf τ ds U with
      | some k => some [k]
      | none => none) = ekOfs τ ds (param_types ps ++ [U]) := by
    intro ps
    induction ps with
    | nil => simp only [ekPs, param_types, List.nil_append, ekOfs]; cases ekOf τ ds U <;> rfl
    | cons p ps ih => cases p; simp only [ekPs, param_types, List.cons_append, ekOfs, ih]
  simp only [ekOf, h]

/-- The kind of a map over keys of a finite tag (`finTag`) whose keys and values have kinds of
`ekOf`: a table, which `ekOf` never gives, so that such maps are no elements of sets or maps. -/
def tabK (τ : List (Id × Id)) (ds : Insts) (A B : Ty) : Option LK :=
  match ekOf τ ds A, ekOf τ ds B, finTag (erase A) with
  | some k, some w, true => some (.mmap (some (erase A)) (some (erase B)) k w)
  | _, _, _ => none

/-- The kinds of maps whose keys are of a kind of tables (`LK.isTab`): those of `tabK`. -/
def tabElemK (τ : List (Id × Id)) (ds : Insts) : Ty → Option LK
  | .MapType A B => if (ekOf τ ds A).any LK.isTab then tabK τ ds A B else none
  | _ => none

/-- The kind of a variable of a type of sets or maps of elements of `ekOf`, of a map of `tabK`, or
of a datatype whose fields are of such types. -/
def smKind (τ : List (Id × Id)) (ds : Insts) (T : Ty) : Option LK :=
  match T with
  | .SetType _ => ekOf τ ds T
  | .MapType A B => (ekOf τ ds T).or (tabK τ ds A B)
  | .ADTType s Us => if ds.rich s Us then ekOf τ ds T else none
  | _ => none

/-- The entry of a map of types of datatypes to datatypes of Logos for a type whose values are lowered
along the types of their fields (`lowA`): the fields may be of any types, not only of those of
`fieldTyOk`, which the entries of the types themselves are for. -/
def richTy (T : Ty) : Ty := .RefinementType "" T (.BooleanLiteral true)

/-- The type of a datatype that an entry of a map of types of datatypes is for. -/
def unRich : Ty → Ty
  | .RefinementType _ (.ADTType s tps) _ => .ADTType s tps
  | T => T

/-- `M` has an entry for the datatype `s` at the type arguments `tps`, whose values are lowered along
the types of their fields. -/
def richIn (M : List (Ty × Id)) (s : Id) (tps : List Ty) : Bool :=
  M.any fun p => Inox.Lowered.tyEq 100 p.1 (richTy (.ADTType s tps))

/-- The datatype of Logos that `M` matches the datatype `s` of the input at the type arguments `tps`
with, or `s`. -/
def lowData (M : List (Ty × Id)) (s : Id) (tps : List Ty) : Id :=
  match M.find? (fun p => Inox.Lowered.tyEq 100 p.1 (.ADTType s tps) ||
      Inox.Lowered.tyEq 100 p.1 (richTy (.ADTType s tps))) with
  | some (_, s') => s'
  | none => s

mutual
/-- The type of Logos of the values of the type `A` of the input: a type parameter is its wrapper's
datatype that `τs` matches it with, a datatype is the one of Logos that `M` matches it with, the
scalars that Logos doesn't have are the bit-vectors of their bits, and the unit type is that of
the empty tuple. Function values are the integers of their codes. -/
def lowTy (τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Ty
  | .TypeParameter a => match τs.lookup a with
    | some s => .ADTType s []
    | none => .TypeParameter a
  | .ADTType s tps => .ADTType (lowData M s tps) []
  | .BVType _ w => .BVType false w
  | .CharType => .BVType false 16
  | .UnitType => .TupleType []
  | .FPType e s => .BVType false (e + s)
  | .RoundingModeType => .BVType false 3
  | .RefinementType _ T _ => lowTy τs M T
  | .TupleType Ts => .TupleType (lowTys τs M Ts)
  | .SetType A => .SetType (lowTy τs M A)
  | .MapType A B => .MapType (lowTy τs M A) (lowTy τs M B)
  | .FunctionType _ _ | .PiType _ _ => .IntegerType
  | .SigmaType ps U => .TupleType (lowPs τs M ps ++ [lowTy τs M U])
  | T => T
/-- `lowTy` of each type. -/
def lowTys (τs : List (Id × Id)) (M : List (Ty × Id)) : List Ty → List Ty
  | [] => []
  | T :: Ts => lowTy τs M T :: lowTys τs M Ts
/-- `lowTy` of the type of each parameter. -/
def lowPs (τs : List (Id × Id)) (M : List (Ty × Id)) : List Param → List Ty
  | [] => []
  | .Param _ T :: ps => lowTy τs M T :: lowPs τs M ps
end

/-- A dependent tuple is lowered to the tuple of its components. -/
theorem lowTy_sigma (τs : List (Id × Id)) (M : List (Ty × Id)) (ps : List Param) (U : Ty) :
    lowTy τs M (.SigmaType ps U) = lowTy τs M (.TupleType (param_types ps ++ [U])) := by
  have h : ∀ ps : List Param, lowPs τs M ps ++ [lowTy τs M U] = lowTys τs M (param_types ps ++ [U]) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp only [lowPs, param_types, List.cons_append, lowTys, ih]
  simp only [lowTy, h]

/-- The components of a dependent tuple are no larger than its type. -/
theorem sizeOf_sigma (U : Ty) : ∀ ps : List Param,
    sizeOf (param_types ps ++ [U]) ≤ sizeOf (Ty.SigmaType ps U)
  | [] => by simp [param_types]
  | .Param x T :: ps => by
    have := sizeOf_sigma U ps
    simp only [param_types, List.cons_append, List.cons.sizeOf_spec, Ty.SigmaType.sizeOf_spec,
      Param.Param.sizeOf_spec] at this ⊢
    omega

theorem sizeOf_sigma_dec (ps : List Param) (U : Ty) :
    2 * sizeOf (param_types ps ++ [U]) - 1 < 2 * (1 + sizeOf ps + sizeOf U) := by
  have := sizeOf_sigma U ps
  simp only [Ty.SigmaType.sizeOf_spec] at this
  omega

/-- The termination of the proofs on types and their lists of components, those of dependent tuples
included. -/
macro "sigma_dec" : tactic => `(tactic| (simp_wf <;> first | omega | exact sizeOf_sigma_dec _ _))

/-- `c` is the constructor of the datatype `s` of `D` of a single integer field. -/
def wrapOk (D : List Data) (c s : Id) : Bool :=
  match findCtor D c with
  | some (d, _, [(_, .IntegerType)]) => d.name == s
  | _ => false

/-- The kind of the values of a type, without the kinds of the components and the elements of
tuples and collections: the kind that a typing symbol of the type has. -/
def kindOfTy : Ty → LK
  | .IntegerType => .int
  | .RealType => .real
  | .BooleanType | .StringType => .prim
  | .BVType s w => if s then .sbv w else .prim
  | .CharType => .char
  | .UnitType => .unit
  | .FPType e s => .fp e s
  | .RoundingModeType => .rm
  | .RefinementType _ T _ => kindOfTy T
  | _ => .any

/-- The kind of the parameters and of the results of the type `T` in the reading of the kinds of the
others (`kindReadings`), where `own`: the Booleans have their own kind there, which is that of the fields
of datatypes. -/
def sigKindOfTy (own : Bool) : Ty → LK
  | .BooleanType => if own then .bool else .prim
  | T => kindOfTy T

/-- The type `T` with the variable `y` of the predicates of its refinements renamed `v`, where no
binder of `T` shadows it, `n` deep (`alphaTy`). -/
def renameTy (y v : Id) : Nat → Ty → Option Ty
  | 0, _ => none
  | n + 1, T =>
    let rn (Ts : List Ty) : Option (List Ty) := Ts.mapM (renameTy y v n)
    match T with
    | .RefinementType x B p => do
      if x == y then none
      pure (.RefinementType x (← renameTy y v n B) (renVars 100 (fun z => if z = y then v else z) p))
    | .TupleType Ts => do pure (.TupleType (← rn Ts))
    | .FunctionType Ts U => do pure (.FunctionType (← rn Ts) (← renameTy y v n U))
    | .ADTType s Ts => do pure (.ADTType s (← rn Ts))
    | .SetType A => do pure (.SetType (← renameTy y v n A))
    | .BagType A => do pure (.BagType (← renameTy y v n A))
    | .MapType A B => do pure (.MapType (← renameTy y v n A) (← renameTy y v n B))
    | .PiType ps U | .SigmaType ps U =>
      if ps.any (fun | .Param x _ => x == y) then none
      else do
        let ps' ← ps.mapM fun | .Param x A => do pure (Param.Param x (← renameTy y v n A))
        let U' ← renameTy y v n U
        pure (match T with | .PiType _ _ => .PiType ps' U' | _ => .SigmaType ps' U')
    | T => pure T

mutual
/-- The type `T` with the variables of its refinements and of its parameters named by their depth
from `n`, `_r0`, `_r1`, …, as the names of the typing symbols of its type name them
(`Inox.alphaType`), `f` deep. -/
def alphaTy : Nat → Nat → Ty → Option Ty
  | 0, _, _ => none
  | f + 1, n, T => match T with
    | .RefinementType y B p => do
      let v := s!"_r{n}"
      pure (.RefinementType v (← alphaTy f (n + 1) B) (renVars 100 (fun z => if z = y then v else z) p))
    | .TupleType Ts => do pure (.TupleType ((← alphaSeq f n (Ts.map (none, ·))).map Prod.snd))
    | .FunctionType Ts U => do
      match (← alphaSeq f n ((Ts ++ [U]).map (none, ·))).map Prod.snd |>.reverse with
      | U' :: Ts' => pure (.FunctionType Ts'.reverse U')
      | [] => none
    | .PiType ps U | .SigmaType ps U => do
      let cs ← alphaSeq f n (ps.map (fun | .Param x A => (some x, A)) ++ [(none, U)])
      match cs.reverse with
      | (_, U') :: rest =>
        let ps' ← rest.reverse.mapM fun | (some x, A) => some (Param.Param x A) | (none, _) => none
        pure (match T with | .PiType _ _ => .PiType ps' U' | _ => .SigmaType ps' U')
      | [] => none
    | .ADTType s Ts => do pure (.ADTType s (← Ts.mapM (alphaTy f n)))
    | .SetType A => do pure (.SetType (← alphaTy f n A))
    | .BagType A => do pure (.BagType (← alphaTy f n A))
    | .MapType A B => do pure (.MapType (← alphaTy f n A) (← alphaTy f n B))
    | T => pure T
/-- The components of a dependent type, each named or not (`alphaTy`): a named one, or a refined
one, names the components after it by its depth `n`. -/
def alphaSeq : Nat → Nat → List (Option Id × Ty) → Option (List (Option Id × Ty))
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, n, (x, A) :: cs => do
    let v := s!"_r{n}"
    let y? : Option Id := match x, A with
      | some y, _ => some y
      | none, .RefinementType y _ _ => some y
      | none, _ => none
    match y? with
    | some y =>
      let A' ← match A with
        | .RefinementType y' B p =>
          if y' == y then alphaTy f n A
          else do pure (.RefinementType y' (← alphaTy f (n + 1) B) p)
        | _ => alphaTy f (n + 1) A
      let rest ← cs.mapM fun (z, C) => do pure (z, ← renameTy y v 100 C)
      pure ((x.map fun _ => v, A') :: (← alphaSeq f (n + 1) rest))
    | none => do pure ((none, ← alphaTy f n A) :: (← alphaSeq f n cs))
end

/-- A type of function values, not dependent and not refined. -/
def isFunArrow : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- A type of function values, not refined. -/
def isArrow : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | _ => false

/-- The integers or the Booleans. -/
def intOrBool : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The primitive types whose values Inox types as `OfTy` does: the integers, the Booleans, the
reals, the bit-vectors of a positive width, the characters, the unit type, the floating-point
numbers of a format of at least one exponent bit and two significand bits, the rounding modes and
the strings. -/
def basicTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .CharType | .UnitType | .RoundingModeType
  | .StringType => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => decide (1 ≤ e ∧ 2 ≤ s)
  | _ => false

theorem basicTy_of_keptTy {T : Ty} (h : keptTy T = true) : basicTy T = true := by
  cases T <;> simp_all [keptTy, basicTy]
  case BVType s w => cases s <;> simp_all

/-- A type of function values of integers and Booleans to function values of integers and
Booleans to integers or Booleans. -/
def isCurried : Ty → Bool
  | .FunctionType Ts (.FunctionType Ts' U) => Ts.all intOrBool && Ts'.all intOrBool && intOrBool U
  | _ => false

mutual
/-- The value of the query of a value of the input: its constructors are those that `K` matches
them with, without type arguments, its bit-vectors are unsigned, as Logos reads them, its
function values are their codes, its tuples are the tuples of the values of the query of
their components, and the element types its sets and maps store are erased, so that values that
differ only in refinements of those types are lowered alike. -/
noncomputable def lowerV (cd : Value → Int) (K : Id → List Ty → Option Id) : Value → Value
  | .BVV _ w x => .BVV false w x
  | .CharV c => .BVV false 16 c
  | .UnitV => .TupleV []
  | .FPV e s x => .BVV false (e + s) x
  | .RoundingModeV m => .BVV false 3 (rmCode m)
  | .ADTV c t vs => .ADTV ((K c t).getD c) [] (lowerVs cd K vs)
  | .ClosureV ps b e => .IntV (cd (.ClosureV ps b e))
  | .TupleV vs => .TupleV (lowerVs cd K vs)
  | .SetV t xs => .SetV (erase t) xs
  | .MapV a b es d => .MapV (erase a) (erase b) es d
  | v => v
/-- `lowerV` of each value. -/
noncomputable def lowerVs (cd : Value → Int) (K : Id → List Ty → Option Id) : List Value → List Value
  | [] => []
  | v :: vs => lowerV cd K v :: lowerVs cd K vs
end

/-! ### Lowering along types

Codes of function values are taken at the type at which the query uses them, so the lowering of a
value follows its type: a closure of a function type `T` is lowered to its code at `T`, and the
components of tuples and the fields of data values are lowered at their types (`ctorTys`). Where
the type doesn't match the value, the value is lowered as `lowerV` lowers it, with codes at that
type. Values without function values are lowered alike with any codes (`lowerV_noClo`). -/

mutual
/-- The value of the query of a value `v` of the type `T`, with the codes `cd T` of function
values at their types. -/
noncomputable def lowerT (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) : Ty → Value → Value
  | .FunctionType Ts U, .ClosureV ps b e => .IntV (cd (.FunctionType Ts U) (.ClosureV ps b e))
  | .TupleType Ts, .TupleV vs => .TupleV (lowerTs cs ss cd K Ts vs)
  | .ADTType s tps, .ADTV c t vs => match ctorTys cs ss s tps c with
    | some Fs => .ADTV ((K c t).getD c) [] (lowerTs cs ss cd K Fs vs)
    | none => lowerV (cd (.ADTType s tps)) K (.ADTV c t vs)
  | .RefinementType _ T _, v => lowerT cs ss cd K T v
  | .SigmaType ps U, .TupleV vs =>
    .TupleV (lowerTs cs ss cd K (append_types (erase_params ps) [erase U]) vs)
  | T, v => lowerV (cd T) K v

/-- `lowerT` position by position. -/
noncomputable def lowerTs (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) : List Ty → List Value → List Value
  | T :: Ts, v :: vs => lowerT cs ss cd K T v :: lowerTs cs ss cd K Ts vs
  | _, vs => lowerVs (cd .UnitType) K vs
end

mutual
/-- Values without function values are lowered alike with every codes. -/
theorem lowerV_noClo (cd cd' : Value → Int) (K : Id → List Ty → Option Id) :
    ∀ v : Value, contains_function v = false → lowerV cd K v = lowerV cd' K v
  | .ClosureV .., h => by simp [contains_function] at h
  | .TupleV vs, h => by
    simp only [contains_function] at h; simp only [lowerV, lowerVs_noClo cd cd' K vs h]
  | .ADTV c t vs, h => by
    simp only [contains_function] at h; simp only [lowerV, lowerVs_noClo cd cd' K vs h]
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ | .SetV _ _, _ | .BagV _ _, _
  | .MapV _ _ _ _, _ | .PropV _ _, _ => by simp [lowerV]

theorem lowerVs_noClo (cd cd' : Value → Int) (K : Id → List Ty → Option Id) :
    ∀ vs : List Value, any_contains_function vs = false → lowerVs cd K vs = lowerVs cd' K vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at h
    simp only [lowerVs, lowerV_noClo cd cd' K v h.1, lowerVs_noClo cd cd' K vs h.2]
end

/-- Along a type that holds no function values, tuples or data values, a value is lowered as
`lowerV` lowers it, with the codes of that type. -/
theorem lowerT_base {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} {T : Ty} (hf : ∀ Ts U, T ≠ .FunctionType Ts U)
    (ht : ∀ Ts, T ≠ .TupleType Ts) (ha : ∀ s tps, T ≠ .ADTType s tps)
    (hr : ∀ x U p, T ≠ .RefinementType x U p) (hs : ∀ ps U, T ≠ .SigmaType ps U) (v : Value) :
    lowerT cs ss cd K T v = lowerV (cd T) K v := by
  cases T <;> simp_all <;> cases v <;> simp [lowerT]

mutual
/-- `w` lowers `v` with codes of its function values at some types: as `lowerV` lowers `v`,
where each function value is lowered to its code at a type of its own. The lowerings along
types (`lowerT`) and with the codes of one type (`lowerV`) are such lowerings, and what holds of
the lowering of a value for every such lowering is proved once, of `LowOf`. -/
inductive LowOf (cd : Ty → Value → Int) (K : Id → List Ty → Option Id) : Value → Value → Prop where
  | clo {ps : List Param} {b : Expr} {e : Env} (T : Ty) :
      LowOf cd K (.ClosureV ps b e) (.IntV (cd T (.ClosureV ps b e)))
  | tuple {vs ws : List Value} (h : LowOfs cd K vs ws) : LowOf cd K (.TupleV vs) (.TupleV ws)
  | adt {c : Id} {t : List Ty} {vs ws : List Value} (h : LowOfs cd K vs ws) :
      LowOf cd K (.ADTV c t vs) (.ADTV ((K c t).getD c) [] ws)
  | other {v : Value} (hc : ∀ ps b e, v ≠ .ClosureV ps b e) (ht : ∀ vs, v ≠ .TupleV vs)
      (ha : ∀ c t vs, v ≠ .ADTV c t vs) : LowOf cd K v (lowerV (cd .UnitType) K v)
/-- `LowOf` position by position. -/
inductive LowOfs (cd : Ty → Value → Int) (K : Id → List Ty → Option Id) : List Value → List Value → Prop where
  | nil : LowOfs cd K [] []
  | cons {v w : Value} {vs ws : List Value} (h : LowOf cd K v w) (hs : LowOfs cd K vs ws) :
      LowOfs cd K (v :: vs) (w :: ws)
end

theorem lowerV_other {cd cd' : Value → Int} {K : Id → List Ty → Option Id} {v : Value}
    (hc : ∀ ps b e, v ≠ .ClosureV ps b e) (ht : ∀ vs, v ≠ .TupleV vs)
    (ha : ∀ c t vs, v ≠ .ADTV c t vs) : lowerV cd K v = lowerV cd' K v := by
  cases v <;> simp_all [lowerV]

mutual
/-- The lowering with the codes of one type is a `LowOf`. -/
theorem lowerV_low (cd : Ty → Value → Int) (K : Id → List Ty → Option Id) (T : Ty) :
    ∀ v : Value, LowOf cd K v (lowerV (cd T) K v)
  | .ClosureV ps b e => by simp only [lowerV]; exact .clo T
  | .TupleV vs => by simp only [lowerV]; exact .tuple (lowerVs_low cd K T vs)
  | .ADTV c t vs => by simp only [lowerV]; exact .adt (lowerVs_low cd K T vs)
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .PropV _ _ => by
    rw [lowerV_other (cd' := cd .UnitType) (by simp) (by simp) (by simp)]
    exact .other (by simp) (by simp) (by simp)
theorem lowerVs_low (cd : Ty → Value → Int) (K : Id → List Ty → Option Id) (T : Ty) :
    ∀ vs : List Value, LowOfs cd K vs (lowerVs (cd T) K vs)
  | [] => .nil
  | v :: vs => .cons (lowerV_low cd K T v) (lowerVs_low cd K T vs)
end

mutual
/-- A value without function values has one lowering: that of `lowerV`, with any codes. -/
theorem lowOf_noClo {cd : Ty → Value → Int} {K : Id → List Ty → Option Id} (cd' : Value → Int) :
    ∀ {v w : Value}, LowOf cd K v w → contains_function v = false → w = lowerV cd' K v
  | _, _, .clo _, h => by simp [contains_function] at h
  | _, _, .tuple hs, h => by
    simp only [contains_function] at h; simp only [lowerV, lowOfs_noClo cd' hs h]
  | _, _, .adt hs, h => by
    simp only [contains_function] at h; simp only [lowerV, lowOfs_noClo cd' hs h]
  | _, _, .other hc ht ha, _ => lowerV_other hc ht ha
theorem lowOfs_noClo {cd : Ty → Value → Int} {K : Id → List Ty → Option Id} (cd' : Value → Int) :
    ∀ {vs ws : List Value}, LowOfs cd K vs ws → any_contains_function vs = false → ws = lowerVs cd' K vs
  | _, _, .nil, _ => rfl
  | _, _, .cons hw hws, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at h
    simp only [lowerVs, lowOf_noClo cd' hw h.1, lowOfs_noClo cd' hws h.2]
end

mutual
/-- The lowering along types is a `LowOf`. -/
theorem lowerT_low (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) : ∀ (T : Ty) (v : Value), LowOf cd K v (lowerT cs ss cd K T v)
  | .FunctionType Ts U, .ClosureV ps b e => by simp only [lowerT]; exact .clo _
  | .TupleType Ts, .TupleV vs => by simp only [lowerT]; exact .tuple (lowerTs_low cs ss cd K Ts vs)
  | .ADTType s tps, .ADTV c t vs => by
    simp only [lowerT]
    split
    · exact .adt (lowerTs_low cs ss cd K _ vs)
    · exact lowerV_low cd K _ _
  | .RefinementType _ T _, v => by simp only [lowerT]; exact lowerT_low cs ss cd K T v
  | T, v => by
    rw [lowerT.eq_def]
    split <;> first
      | exact .clo _
      | exact .tuple (lowerTs_low cs ss cd K _ _)
      | exact lowerT_low cs ss cd K _ _
      | (split
         · exact .adt (lowerTs_low cs ss cd K _ _)
         · exact lowerV_low cd K _ _)
      | exact lowerV_low cd K _ _
theorem lowerTs_low (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) : ∀ (Ts : List Ty) (vs : List Value), LowOfs cd K vs (lowerTs cs ss cd K Ts vs)
  | T :: Ts, v :: vs => by
    simp only [lowerTs]; exact .cons (lowerT_low cs ss cd K T v) (lowerTs_low cs ss cd K Ts vs)
  | [], vs => by simp only [lowerTs]; exact lowerVs_low cd K _ vs
  | _ :: _, [] => by simp only [lowerTs]; exact lowerVs_low cd K _ []
end

/-- Along any type, a value without function values is lowered as `lowerV` lowers it. -/
theorem lowerT_noClo {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} (cd' : Value → Int) {T : Ty} {v : Value} (h : contains_function v = false) :
    lowerT cs ss cd K T v = lowerV cd' K v :=
  lowOf_noClo cd' (lowerT_low cs ss cd K T v) h

mutual
/-- With the same codes at every type, a `LowOf` is the lowering of `lowerV`. -/
theorem lowOf_const {c : Value → Int} {K : Id → List Ty → Option Id} :
    ∀ {v w : Value}, LowOf (fun _ => c) K v w → w = lowerV c K v
  | _, _, .clo _ => by simp [lowerV]
  | _, _, .tuple h => by rw [lowOfs_const h]; simp [lowerV]
  | _, _, .adt h => by rw [lowOfs_const h]; simp [lowerV]
  | _, _, .other hc ht ha => lowerV_other hc ht ha
/-- `lowOf_const` position by position. -/
theorem lowOfs_const {c : Value → Int} {K : Id → List Ty → Option Id} :
    ∀ {vs ws : List Value}, LowOfs (fun _ => c) K vs ws → ws = lowerVs c K vs
  | _, _, .nil => by simp [lowerVs]
  | _, _, .cons h hs => by rw [lowOf_const h, lowOfs_const hs]; simp [lowerVs]
end

/-- The value of the query of a value of the input of the type `T`: the wrapper of an integer
of a type parameter that `τ` matches, or as `lowerV` lowers it. -/
noncomputable def lowerIn (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) (τ : List (Id × Id)) (T : Ty) (v : Value) : Value :=
  match wrapTy τ T, v with
  | some w, .GenericV _ i => .ADTV w.2 [] [.IntV i]
  | _, _ => lowerT cs ss cd K T v

theorem wrapOk_hasV {D : List Data} {c s : Id} (h : wrapOk D c s = true) (i : Int) :
    HasV D (.ADTV c [] [.IntV i]) (.ADTType s []) := by
  unfold wrapOk at h
  split at h
  · next d k f hf =>
    simp only [beq_iff_eq] at h
    exact ⟨rfl, d, k, _, hf, h, by simp [HasVs, HasV]⟩
  · cases h

theorem lowerIn_none {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} {τ : List (Id × Id)} {T : Ty} (h : wrapTy τ T = none)
    (v : Value) : lowerIn cs ss cd K τ T v = lowerT cs ss cd K T v := by
  simp [lowerIn, h]

/-! ### Lowerings through the elements of collections -/

mutual
/-- `v` holds no bag, proposition, set nor map outside closures: `lowerT` lowers values related by
`TR` alike (`lowerT_cstepN`), as it keeps sets and maps as they are. -/
def NoColl : Value → Prop
  | .SetV _ _ | .MapV _ _ _ _ | .BagV _ _ | .PropV _ _ => False
  | .TupleV vs => NoColls vs
  | .ADTV _ _ vs => NoColls vs
  | _ => True
/-- `NoColl` of each value. -/
def NoColls : List Value → Prop
  | [] => True
  | v :: vs => NoColl v ∧ NoColls vs
end

open Classical in
/-- The value of the type `T` without collections whose normal form for the equality of the semantics
is `w`, where there is one: the normal form of a value of a datatype has no type arguments, which
tell the constructor of Logos that it is lowered to. -/
noncomputable def unCanon (cs : List Constructor) (ss : List ADTSort) (T : Ty) (w : Value) : Value :=
  if h : ∃ v, NoColl v ∧ valTy cs ss (erase T) v = true ∧ canonD v = w then h.choose else w

/-! ### Lowerings along the types of fields -/

/-- The type of a parameter. -/
def paramTy : Param → Ty
  | .Param _ T => T

/-- The entries whose key is not of the class of an earlier one. -/
noncomputable def dedupE (es : List MapEntry) : List MapEntry :=
  dedupTr (fun e => canonD (entryKey e)) es

/-- The fields of the constructor `c` of the datatype `s` at the type arguments `tps`. -/
def fieldsAt (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (c : Id) :
    List Ty :=
  match lookup_ctor cs c, lookup_sort ss s with
  | .Ok (.Constructor _ _ fs), .Ok (.Sort _ tparams _ _) =>
    (substParams (tparams.zip tps) fs).map paramTy
  | _, _ => []

/-- The refinements and the dependent tuple around a type, which `lowA` goes through before the value. -/
def sigRank : Ty → Nat
  | .RefinementType _ T _ => sigRank T + 1
  | .SigmaType _ _ => 1
  | _ => 0

section Def
variable (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
  (K : Id → List Ty → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id))

mutual
/-- The value of the query of a value of the input of a type. The elements of a set, and the keys of a
map, are lowered without repeats: function values that are lowered to one code are one element. -/
noncomputable def lowA : Ty → Value → Value
  | .RefinementType _ T _, v => lowA T v
  | .TupleType Ts, .TupleV vs => .TupleV (lowAs Ts vs)
  | .SigmaType ps U, v => lowA (.TupleType (param_types ps ++ [U])) v
  | .SetType A, .SetV _ xs => .SetV (lowTy τs M A) (dedupTr canonD (lowAl A xs))
  | .MapType A B, .MapV _ _ es d =>
    .MapV (lowTy τs M A) (lowTy τs M B) (dedupE (lowAe A B es)) (lowA B d)
  | .ADTType s tps, .ADTV c _ vs =>
    .ADTV ((K c (erase_all tps)).getD c) [] (lowAs (fieldsAt cs ss s tps c) vs)
  | .TypeParameter a, .GenericV b i => match τ.lookup a with
    | some c => .ADTV c [] [.IntV i]
    | none => .GenericV b i
  | T, .ClosureV ps b e => .IntV (cd T (.ClosureV ps b e))
  | T, v => lowerV (cd T) (fun _ _ => none) v
termination_by T v => (sizeOf v, sigRank T)
decreasing_by
  all_goals first
    | decreasing_tactic
    | exact Prod.Lex.right _ (by simp [sigRank])
/-- `lowA` position by position. -/
noncomputable def lowAs : List Ty → List Value → List Value
  | T :: Ts, v :: vs => lowA T v :: lowAs Ts vs
  | _, _ => []
termination_by _ vs => (sizeOf vs, 0)
/-- `lowA` of each value, at one type. -/
noncomputable def lowAl (A : Ty) : List Value → List Value
  | [] => []
  | v :: vs => lowA A v :: lowAl A vs
termination_by vs => (sizeOf vs, 0)
/-- `lowA` of the keys and of the values of entries. -/
noncomputable def lowAe (A B : Ty) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry a b :: es => .MapEntry (lowA A a) (lowA B b) :: lowAe A B es
termination_by es => (sizeOf es, 0)
end

/-- The values of a dependent tuple are lowered as those of the tuple of its components. -/
theorem lowA_sigma (ps : List Param) (U : Ty) (v : Value) : lowA cs ss cd K τ τs M (.SigmaType ps U) v =
    lowA cs ss cd K τ τs M (.TupleType (param_types ps ++ [U])) v := by
  rw [lowA]

theorem lowAl_eq (A : Ty) : ∀ xs : List Value,
    lowAl cs ss cd K τ τs M A xs = xs.map (lowA cs ss cd K τ τs M A)
  | [] => by simp only [lowAl, List.map_nil]
  | x :: xs => by simp only [lowAl, List.map_cons, lowAl_eq A xs]

theorem lowAe_eq (A B : Ty) : ∀ es : List MapEntry, lowAe cs ss cd K τ τs M A B es =
    es.map fun e => .MapEntry (lowA cs ss cd K τ τs M A (entryKey e))
      (lowA cs ss cd K τ τs M B (entryVal e))
  | [] => by simp only [lowAe, List.map_nil]
  | .MapEntry a b :: es => by simp only [lowAe, List.map_cons, lowAe_eq A B es, entryKey, entryVal]
end Def

mutual
/-- The keys of maps in a kind have kinds without function values, and its
datatypes are of `P`. -/
def keysFo (E P : Id → Bool) : LK → Bool
  | .any => false
  | .data s => P s
  | .mset _ e => keysFo E P e
  | .mmap _ _ k w => foK E k && keysFo E P k && keysFo E P w
  | .tuple ks | .tupd _ ks => keysFos E P ks
  | _ => true
/-- `keysFo` of each kind. -/
def keysFos (E P : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => keysFo E P k && keysFos E P ks
end

mutual
/-- The kind of the values of a type of the input, where it has one: `dom` are the datatypes that
the link lowers, at their type arguments, whose kinds are those of the names `nm`, and `cg` gives
the dispatchers of the types of functions. -/
def kA (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id)
    (cg : Ty → Option Id) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .StringType => some .str
  | .CharType => some .char
  | .UnitType => some .unit
  | .RoundingModeType => some .rm
  | .BVType s w => if 0 < w then some (if s then .sbv w else .bv false w) else none
  | .FPType e s => if 1 ≤ e ∧ 2 ≤ s then some (.fp e s) else none
  | .TypeParameter a => (τ.lookup a).map fun c => .wrap (a, c)
  | .ADTType s tps => if dom s tps then some (.data (nm s tps)) else none
  | .RefinementType _ T _ => kA τ dom nm cg T
  | .TupleType Ts => (kAs τ dom nm cg Ts).map .tuple
  | .SetType A => (kA τ dom nm cg A).map (.mset (some (erase A)))
  | .MapType A B => match kA τ dom nm cg A, kA τ dom nm cg B with
    | some k, some w => some (.mmap (some (erase A)) (some (erase B)) k w)
    | _, _ => none
  | .FunctionType As B => (cg (erase (.FunctionType As B))).map .code
  | .PiType ps B => (cg (erase (.PiType ps B))).map .code
  | .SigmaType ps U => (kPs τ dom nm cg ps (match kA τ dom nm cg U with
    | some k => some [k]
    | none => none)).map .tuple
  | _ => none
/-- `kA` of each type. -/
def kAs (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id)
    (cg : Ty → Option Id) : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match kA τ dom nm cg T, kAs τ dom nm cg Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
/-- `kA` of the type of each parameter, before other kinds. -/
def kPs (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id)
    (cg : Ty → Option Id) : List Param → Option (List LK) → Option (List LK)
  | [], r => r
  | .Param _ T :: ps, r => match kA τ dom nm cg T, kPs τ dom nm cg ps r with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

/-- The kind of a dependent tuple is that of the tuple of its components. -/
theorem kA_sigma {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} (ps : List Param) (U : Ty) :
    kA τ dom nm cg (.SigmaType ps U) = kA τ dom nm cg (.TupleType (param_types ps ++ [U])) := by
  have h : ∀ ps : List Param, kPs τ dom nm cg ps (match kA τ dom nm cg U with
      | some k => some [k]
      | none => none) = kAs τ dom nm cg (param_types ps ++ [U]) := by
    intro ps
    induction ps with
    | nil => simp only [kPs, param_types, List.nil_append, kAs]; cases kA τ dom nm cg U <;> rfl
    | cons p ps ih => cases p; simp only [kPs, param_types, List.cons_append, kAs, ih]
  simp only [kA, h]

section Canonical
variable (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int) (K : Id → List Ty → Option Id)
  (τ τs : List (Id × Id)) (M : List (Ty × Id))

mutual
/-- The value of the query of a value of the input of the type `T`: sets, maps and tuples are
lowered through their elements, their entries and their components at their types, the normal
forms of values of datatypes as the values themselves (`unCanon`), the values of datatypes with
fields of any type along the types of the fields (`lowA`), and the other values as `lowerIn` lowers
them. -/
noncomputable def lowC : Ty → Value → Value
  | .SetType E, .SetV _ xs => .SetV (lowTy τs M E) (xs.map (lowC E))
  | .MapType A B, .MapV _ _ es d => .MapV (lowTy τs M A) (lowTy τs M B)
      (es.map fun e => .MapEntry (lowC A (entryKey e)) (lowC B (entryVal e))) (lowC B d)
  | .TupleType Ts, .TupleV vs => .TupleV (lowCs Ts vs)
  | .SigmaType ps U, .TupleV vs => .TupleV (lowCp ps (fun
    | v :: vs => lowC U v :: lowerVs (cd .UnitType) K vs
    | [] => lowerVs (cd .UnitType) K []) vs)
  | .RefinementType _ T _, v => lowC T v
  | .ADTType s tps, v => if richIn M s tps then lowA cs ss cd K τ τs M (.ADTType s tps) v
    else lowerIn cs ss cd K τ (.ADTType s tps) (unCanon cs ss (.ADTType s tps) v)
  | T, v => lowerIn cs ss cd K τ T v
/-- `lowC` position by position. -/
noncomputable def lowCs : List Ty → List Value → List Value
  | T :: Ts, v :: vs => lowC T v :: lowCs Ts vs
  | _, vs => lowerVs (cd .UnitType) K vs
/-- `lowC` at the type of each parameter, before what `f` gives the other values. -/
noncomputable def lowCp : List Param → (List Value → List Value) → List Value → List Value
  | .Param _ T :: ps, f, v :: vs => lowC T v :: lowCp ps f vs
  | [], f, vs => f vs
  | _, _, vs => lowerVs (cd .UnitType) K vs
end

/-- A dependent tuple is lowered as the tuple of its components. -/
theorem lowC_sigma (ps : List Param) (U : Ty) (vs : List Value) :
    lowC cs ss cd K τ τs M (.SigmaType ps U) (.TupleV vs) =
      lowC cs ss cd K τ τs M (.TupleType (param_types ps ++ [U])) (.TupleV vs) := by
  simp only [lowC, Value.TupleV.injEq]
  induction ps generalizing vs with
  | nil => cases vs <;> simp only [lowCp, param_types, List.nil_append, lowCs]
  | cons p ps ih =>
    cases p
    cases vs <;> simp only [lowCp, param_types, List.cons_append, lowCs, ih]

/-- The lowering of the normal form of a value for the equality of the semantics (`canonD`), so that
values that the semantics finds equal are lowered to one value. -/
noncomputable def lowerD (T : Ty) (v : Value) : Value := lowC cs ss cd K τ τs M T (canonD v)

open Classical in
/-- The value that `v` is lowered with along the type `T`: one of the values of the type whose
lowerings have the normal form of the lowering of `v`, the same one for each of these. -/
noncomputable def lowRep (T : Ty) (v : Value) : Value :=
  if h : ∃ w, OfTy cs ss T w ∧
      canonD (lowA cs ss cd K τ τs M T w) = canonD (lowA cs ss cd K τ τs M T v) then h.choose else v

/-- The value of the query of a result of a function value of the type `T`: the lowering along the type
for the types of `Insts.low`, of a value that is the same for all values with lowerings of one normal
form (`lowRep`), and `lowerD` for the others. -/
noncomputable def lowerR (ds : Insts) (T : Ty) (v : Value) : Value :=
  if (ds.lowOf T).isSome then lowA cs ss cd K τ τs M T (lowRep cs ss cd K τ τs M T v)
  else lowerD cs ss cd K τ τs M T v

/-- The value of the query of a value of a variable of the input of the type `T`: a set or a map of
elements of `ekOf` is lowered through its elements (`lowC`), a value of a type that `fk` gives a kind
with function values inside is lowered along the type (`lowA`), and the others are as `lowerIn` has
them. -/
noncomputable def lowerQ (ds : Insts) (fk : Ty → Option LK) (T : Ty) (v : Value) : Value :=
  if (smKind τ ds T).isSome then lowC cs ss cd K τ τs M T v
  else if (fk T).isSome then lowA cs ss cd K τ τs M T v else lowerIn cs ss cd K τ T v

theorem lowerQ_none {ds : Insts} {fk : Ty → Option LK} {T : Ty} (h : smKind τ ds T = none)
    (hf : fk T = none) (v : Value) :
    lowerQ cs ss cd K τ τs M ds fk T v = lowerIn cs ss cd K τ T v := by
  simp [lowerQ, h, hf]

theorem Insts.lowOf_low {ds : Insts} {T : Ty} {k : LK} (h : ds.lowOf T = some k) :
    ds.low T = some k ∧ isArrow T = false := by
  cases T <;> simp_all [Insts.lowOf, isArrow]

theorem lowRep_spec {T : Ty} {v : Value} (hv : OfTy cs ss T v) :
    OfTy cs ss T (lowRep cs ss cd K τ τs M T v) ∧
      canonD (lowA cs ss cd K τ τs M T (lowRep cs ss cd K τ τs M T v)) =
        canonD (lowA cs ss cd K τ τs M T v) := by
  have h : ∃ w, OfTy cs ss T w ∧
      canonD (lowA cs ss cd K τ τs M T w) = canonD (lowA cs ss cd K τ τs M T v) := ⟨v, hv, rfl⟩
  rw [lowRep, dite_eq_left h]
  exact h.choose_spec

/-- Values of a type whose lowerings along the type have one normal form are lowered to one value. -/
theorem lowerR_low {ds : Insts} {T : Ty} {k : LK} (hk : ds.lowOf T = some k) {v w : Value}
    (hw : OfTy cs ss T w)
    (h : canonD (lowA cs ss cd K τ τs M T v) = canonD (lowA cs ss cd K τ τs M T w)) :
    lowerR cs ss cd K τ τs M ds T v = lowerR cs ss cd K τ τs M ds T w := by
  have e : lowRep cs ss cd K τ τs M T v = lowRep cs ss cd K τ τs M T w := by
    have key : ∀ {c c' : Value}, c = c' →
        ∀ (h1 : ∃ u, OfTy cs ss T u ∧ canonD (lowA cs ss cd K τ τs M T u) = c)
          (h2 : ∃ u, OfTy cs ss T u ∧ canonD (lowA cs ss cd K τ τs M T u) = c'),
          h1.choose = h2.choose := by rintro _ _ rfl _ _; rfl
    unfold lowRep
    rw [dite_eq_left ⟨w, hw, h.symm⟩, dite_eq_left ⟨w, hw, rfl⟩]
    exact key h _ _
  simp only [lowerR, hk, Option.isSome_some, ↓reduceIte, e]

end Canonical

/-- The sort of a type of a datatype. -/
def sortOfTy : Ty → Option Id
  | .ADTType s _ => some s
  | _ => none

/-- A field of the type `T` of the input is lowered to a field of the type `T'` of Logos: they
are the same type of integers, booleans or reals, or `M` matches the type of a datatype `T`
with the datatype `T'`, or `T` refines a type that is lowered to `T'`. -/
def fieldTyOk (M : List (Ty × Id)) (T T' : Ty) : Bool :=
  match T, T' with
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType
  | .StringType, .StringType => true
  | .BVType false w, .BVType false w' => decide (w = w') && decide (0 < w)
  | .ADTType _ _, .ADTType s' [] => M.any fun (U, t) => tyEq 100 U T && t == s'
  | .RefinementType _ U _, T' => fieldTyOk M U T'
  | _, _ => false

/-- A type that is lowered to one of `fieldTyOk` is none of function values. -/
theorem fieldTyOk_isFnTy {M : List (Ty × Id)} : ∀ {T T' : Ty}, fieldTyOk M T T' = true →
    isFnTy T = false
  | .RefinementType _ U _, T', h => by
    rw [fieldTyOk] at h; exact fieldTyOk_isFnTy (T := U) h
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .ADTType _ _, _, _
  | .UnitType, _, _ | .CharType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ | .TupleType _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType _ _, _, _ | .PropType, _, _ | .SigmaType _ _, _, _ => rfl
  | .FunctionType _ _, _, h | .PiType _ _, _, h => by simp [fieldTyOk] at h

mutual
/-- The elements of the type `A` of the input are lowered to values of Logos of their type
(`lowTy`): a type parameter has a wrapper of a datatype of `D` of an integer, a datatype is lowered
to the one of `D` that `M` matches it with, tuples have a datatype of `D`, and the keys of maps are
infinite. -/
def ekTyOk (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .RoundingModeType
  | .FunctionType _ _ | .PiType _ _ => true
  | .UnitType => (findTuple D []).isSome
  | .BVType _ w => decide (0 < w)
  | .FPType e s => decide (0 < e + s)
  | .TypeParameter a => match τ.lookup a, τs.lookup a with
    | some c, some s => wrapOk D c s && (findData D s).isSome && (foNames D).contains s
    | _, _ => false
  | .ADTType s tps =>
    (findData D (lowData M s tps)).isSome && (foNames D).contains (lowData M s tps)
  | .RefinementType _ T _ => ekTyOk D τ τs M T
  | .TupleType Ts => ekTysOk D τ τs M Ts && (findTuple D (trTs D (lowTys τs M Ts))).isSome
  | .SetType A => ekTyOk D τ τs M A && finFreeD D (lowTy τs M A)
  | .MapType A B => ekTyOk D τ τs M A && ekTyOk D τ τs M B &&
    (infSort (trT D (lowTy τs M A)) && finFreeD D (lowTy τs M A))
  | .SigmaType ps U => ekPsOk D τ τs M ps && ekTyOk D τ τs M U &&
    (findTuple D (trTs D (lowTys τs M (param_types ps ++ [U])))).isSome
  | _ => false
/-- `ekTyOk` of each type. -/
def ekTysOk (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : List Ty → Bool
  | [] => true
  | T :: Ts => ekTyOk D τ τs M T && ekTysOk D τ τs M Ts
/-- `ekTyOk` of the type of each parameter. -/
def ekPsOk (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => ekTyOk D τ τs M T && ekPsOk D τ τs M ps
end

/-- The components of a dependent tuple are lowered to those of the tuple of them. -/
theorem ekTyOk_sigma {D : List Data} {τ τs : List (Id × Id)} {M : List (Ty × Id)} (ps : List Param)
    (U : Ty) : ekTyOk D τ τs M (.SigmaType ps U) =
      ekTyOk D τ τs M (.TupleType (param_types ps ++ [U])) := by
  have h : ∀ ps : List Param, (ekPsOk D τ τs M ps && ekTyOk D τ τs M U) =
      ekTysOk D τ τs M (param_types ps ++ [U]) := by
    intro ps
    induction ps with
    | nil => simp only [ekPsOk, param_types, List.nil_append, ekTysOk, Bool.true_and, Bool.and_true]
    | cons p ps ih =>
      cases p
      simp only [ekPsOk, param_types, List.cons_append, ekTysOk, ← ih, Bool.and_assoc]
  simp only [ekTyOk, h]

/-- The types of the maps of `tabK` whose lowering the bridge takes to tables: its keys and values are
of `ekTyOk`, the sort of the keys is finite and listed and holds no map over finite keys, and that of
the values has a default (`KeyFin`). -/
def tabTyOk (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Bool
  | .MapType A B => ekTyOk D τ τs M A && ekTyOk D τ τs M B && finKey (trT D (lowTy τs M A)) &&
      simpleSort (trT D (lowTy τs M B)) && finFreeD D (lowTy τs M A)
  | _ => false

/-- A variable of the input of a type of sets or maps is lowered to a variable of the query of
the type `T`: its elements are of `ekTyOk`, and the keys of a map are infinite, or the map is one
of `tabK` and of `tabTyOk`. -/
def smTyOk (D : List Data) (τ τs : List (Id × Id)) (ds : Insts) (M : List (Ty × Id))
    (T' T : Ty) : Bool :=
  (smKind τ ds T').isSome && Inox.Lowered.tyEq 100 (lowTy τs M T') T &&
    (if (ekOf τ ds T').isSome then ekTyOk D τ τs M T' else tabTyOk D τ τs M T')

/-- A field of a datatype whose values are lowered along the types of their fields (`lowA`) is
lowered to a field of its lowered type: its type is of `ekTyOk`, or, under refinements, one of maps
of `tabTyOk`, which are lowered to maps of the bridge over finite keys. Only the fields themselves
may be such maps: their elements, keys and values are of `ekTyOk`. -/
def fieldEkOk (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Bool
  | .RefinementType _ T _ => fieldEkOk D τ τs M T
  | T => ekTyOk D τ τs M T || tabTyOk D τ τs M T

/-- `fieldEkOk` of each type. -/
def fieldsEkOk (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : List Ty → Bool
  | [] => true
  | T :: Ts => fieldEkOk D τ τs M T && fieldsEkOk D τ τs M Ts

section FieldEk
variable {D : List Data} {τ τs : List (Id × Id)} {M : List (Ty × Id)}

/-- The types of `ekTyOk` are of `fieldEkOk`. -/
theorem fieldEkOk_of_ek : ∀ {T : Ty}, ekTyOk D τ τs M T = true → fieldEkOk D τ τs M T = true
  | .RefinementType _ T _, h => by
    rw [fieldEkOk]; rw [ekTyOk] at h; exact fieldEkOk_of_ek h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [fieldEkOk, h]

/-- `fieldEkOk_of_ek` of each type. -/
theorem fieldsEkOk_of_ek : ∀ {Ts : List Ty}, ekTysOk D τ τs M Ts = true →
    fieldsEkOk D τ τs M Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [ekTysOk, Bool.and_eq_true] at h
    simp only [fieldsEkOk, fieldEkOk_of_ek h.1, fieldsEkOk_of_ek h.2, Bool.and_self]

/-- A type of `fieldEkOk` that is neither one of maps nor a refinement is of `ekTyOk`. -/
theorem ek_of_fieldEkOk {T : Ty} (hm : ∀ A B, T ≠ .MapType A B)
    (hr : ∀ x U p, T ≠ .RefinementType x U p) (h : fieldEkOk D τ τs M T = true) :
    ekTyOk D τ τs M T = true := by
  cases T with
  | MapType A B => exact absurd rfl (hm A B)
  | RefinementType x U p => exact absurd rfl (hr x U p)
  | _ => simpa [fieldEkOk, tabTyOk] using h

/-- A refinement is of `fieldEkOk` where the type that it refines is. -/
theorem fieldEkOk_refine {x : Id} {T : Ty} {p : Expr} :
    fieldEkOk D τ τs M (.RefinementType x T p) = fieldEkOk D τ τs M T := by
  rw [fieldEkOk]

/-- A dependent tuple is of `fieldEkOk` where the tuple of its components is. -/
theorem fieldEkOk_sigma (ps : List Param) (U : Ty) :
    fieldEkOk D τ τs M (.SigmaType ps U) = fieldEkOk D τ τs M (.TupleType (param_types ps ++ [U])) := by
  simp only [fieldEkOk, tabTyOk, Bool.or_false, ekTyOk_sigma]

/-- The keys and the values of a map of `fieldEkOk` are of `ekTyOk`, and its keys are infinite or
finite and listed, with values of a sort with a default. -/
theorem fieldEkOk_map {A B : Ty} (h : fieldEkOk D τ τs M (.MapType A B) = true) :
    ekTyOk D τ τs M A = true ∧ ekTyOk D τ τs M B = true ∧ finFreeD D (lowTy τs M A) = true ∧
      (infSort (trT D (lowTy τs M A)) = true ∨
        finKey (trT D (lowTy τs M A)) = true ∧ simpleSort (trT D (lowTy τs M B)) = true) := by
  simp only [fieldEkOk, ekTyOk, tabTyOk, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hA, hB⟩, hi, hff⟩ | ⟨⟨⟨⟨hA, hB⟩, hk⟩, hs⟩, hff⟩
  · exact ⟨hA, hB, hff, .inl hi⟩
  · exact ⟨hA, hB, hff, .inr ⟨hk, hs⟩⟩

end FieldEk

theorem map_paramTy (Ts : List Ty) : (Ts.map (Param.Param "")).map paramTy = Ts := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, paramTy, List.cons.injEq, true_and]; exact ih

/-- The types of the components of a dependent tuple. -/
theorem map_paramTy_sigma (U : Ty) : ∀ ps : List Param,
    (ps ++ [Param.Param "" U]).map paramTy = param_types ps ++ [U]
  | [] => rfl
  | .Param _ _ :: ps => by
    simp only [List.cons_append, List.map_cons, paramTy, param_types, map_paramTy_sigma U ps]

mutual
/-- A variable of the input of the type of tuples `T` is lowered to a variable of Logos of the
type of tuples `T'`: their components are of types that `fieldTyOk` lowers, tuples of such
types, or types of function values lowered to the integers of their codes, position by position,
and `D` has a datatype for the tuples of `T'`. -/
def tupTyOk (D : List Data) (M : List (Ty × Id)) : Ty → Ty → Bool
  | .TupleType Ts, .TupleType Ts' => tupTysOk D M Ts Ts' && (findTuple D (trTs D Ts')).isSome
  | _, _ => false
/-- `tupTyOk` of the components, position by position. -/
def tupTysOk (D : List Data) (M : List (Ty × Id)) : List Ty → List Ty → Bool
  | [], [] => true
  | T :: Ts, T' :: Ts' =>
    (fieldTyOk M T T' || tupTyOk D M T T' || isArrow T && (T' matches .IntegerType)) &&
      tupTysOk D M Ts Ts'
  | _, _ => false
end

/-- A type of tuples. -/
def isTupTy : Ty → Bool
  | .TupleType _ => true
  | _ => false

theorem tupTyOk_tup {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) : ∃ Ts Ts', T = .TupleType Ts ∧ T' = .TupleType Ts' ∧
      tupTysOk D M Ts Ts' = true ∧ (findTuple D (trTs D Ts')).isSome = true := by
  cases T <;> cases T' <;> simp only [tupTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, rfl, rfl, h.1, h.2⟩

/-- A variable of the input of the type of tuples `T` is lowered to a variable of the query of
the datatype `T'` of the constructor `c`, a construction of `c` of its components: `c` is a
constructor of `T'` whose fields are of the types that `tupTysOk` lowers the components of `T` to,
position by position. -/
def tdTyOk (D : List Data) (M : List (Ty × Id)) (c : Id) : Ty → Ty → Bool
  | .TupleType Ts, .ADTType s [] => match findCtor D c with
    | some (d, _, fs) => d.name == s && tupTysOk D M Ts (fs.map Prod.snd)
    | none => false
  | _, _ => false

theorem tdTyOk_spec {D : List Data} {M : List (Ty × Id)} {c : Id} {T T' : Ty}
    (h : tdTyOk D M c T T' = true) : ∃ Ts s d i fs, T = .TupleType Ts ∧ T' = .ADTType s [] ∧
      findCtor D c = some (d, i, fs) ∧ d.name = s ∧ tupTysOk D M Ts (fs.map Prod.snd) = true := by
  unfold tdTyOk at h
  split at h
  · split at h
    · next d i fs hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, _, d, i, fs, rfl, rfl, hc, h.1, h.2⟩
    · cases h
  · cases h

/-- The types of the scalars, and of the values of type parameters, that are lowered to values of
another type: those of a component of a tuple are lowered along the type of the tuple. -/
def recodedTy : Ty → Bool
  | .CharType | .UnitType | .RoundingModeType | .FPType _ _ | .BVType true _ | .TypeParameter _ => true
  | .RefinementType _ T _ => recodedTy T
  | _ => false

/-- No type of `fieldTyOk` is of `recodedTy`. -/
theorem recodedTy_field {M : List (Ty × Id)} : ∀ {T T' : Ty}, fieldTyOk M T T' = true → recodedTy T = false
  | .RefinementType _ U _, T', h => by
    rw [fieldTyOk] at h; exact recodedTy_field (T := U) h
  | .BVType false _, _, _ => rfl
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .ADTType _ _, _, _
  | .StringType, _, _ | .TupleType _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType _ _, _, _ | .PropType, _, _ | .SigmaType _ _, _, _
  | .FunctionType _ _, _, _ | .PiType _ _, _, _ => rfl
  | .UnitType, _, h | .CharType, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .BVType true _, _, h => by simp [fieldTyOk] at h

mutual
/-- The type is one of sets or maps, of a datatype that `M` matches with a datatype of Logos along the
types of its fields, or of tuples with a component of such a type: the names of the constructors of the
values alone don't say what these are lowered to. -/
def alongTy (M : List (Ty × Id)) : Ty → Bool
  | .SetType _ | .MapType _ _ => true
  | .ADTType s Us => richIn M s Us
  | .TupleType Ts => alongTys M Ts
  | _ => false
/-- `alongTy` or `recodedTy` of one of the types. -/
def alongTys (M : List (Ty × Id)) : List Ty → Bool
  | [] => false
  | T :: Ts => alongTy M T || recodedTy T || alongTys M Ts
end

/-- A variable of the input of a type that `fk` gives a kind with function values inside is lowered
to a variable of the query of the type `T` that its values are lowered to along their type. -/
def fnTyOk (D : List Data) (τ τs : List (Id × Id)) (fk : Ty → Option LK) (M : List (Ty × Id))
    (T' T : Ty) : Bool :=
  (fk T').isSome && Inox.Lowered.tyEq 100 (lowTy τs M T') T && ekTyOk D τ τs M T'

theorem fnTyOk_spec {D : List Data} {τ τs : List (Id × Id)} {fk : Ty → Option LK} {M : List (Ty × Id)}
    {T' T : Ty} (h : fnTyOk D τ τs fk M T' T = true) :
    ∃ k, fk T' = some k ∧ T = lowTy τs M T' ∧ ekTyOk D τ τs M T' = true := by
  simp only [fnTyOk, Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1.1
  exact ⟨k, hk, (Inox.Lowered.tyEq_eq _ _ _ h.1.2).symm, h.2⟩

/-- The value of the query of a value `v` of the input of the type `T`, where the variable of the
input is lowered to a construction of the constructor `c` of its components (`Link.td`): the
components of a tuple are the fields of the construction. -/
def tdWrap : Option (Id × List Id) → Ty → Value → Value
  | some (c, _), .TupleType _, .TupleV vs => .ADTV c [] vs
  | _, _, v => v

@[simp] theorem tdWrap_none (T : Ty) (v : Value) : tdWrap none T v = v := by
  unfold tdWrap; split <;> simp_all

theorem tdWrap_of_ne {o : Option (Id × List Id)} {T : Ty} {v : Value}
    (h : ∀ Ts, T ≠ .TupleType Ts) : tdWrap o T v = v := by
  unfold tdWrap; split <;> simp_all

/-- The fields `fs` of the input are lowered to the fields `fs'` of Logos, position by
position. -/
def fieldsMatch (M : List (Ty × Id)) : List Param → List (Id × Ty) → Bool
  | [], [] => true
  | .Param _ T :: fs, (_, T') :: fs' =>
    (fieldTyOk M T T' || isArrow T && (T' matches .IntegerType)) &&
      fieldsMatch M fs fs'
  | _, _ => false

/-- The types of datatypes of the input that `M` matches with datatypes of `D` are lowered to
them: `K` matches each constructor of their sort with one of the datatype, of fields of the
types of the fields of the constructor, where the type parameters of the sort are the type
arguments, that are lowered to theirs. The entries of `richTy` are checked with the kinds of the
fields. These types are, without refinements, those that the
semantics types the fields at (`ctorTys`). -/
def dataMapOk (cs : List Constructor) (ss : List ADTSort) (K : Id → List Ty → Option Id) (D : List Data)
    (M : List (Ty × Id)) : Bool :=
  M.all fun (T, s') => match T with
    | .ADTType s tps => match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => cs.all fun
        | .Constructor c s1 fs => s1 != s || match K c (erase_all tps) with
          | some c' => match findCtor D c' with
            | some (d, _, fs') =>
              d.name == s' && (fieldsMatch M (substParams (tparams.zip tps) fs) fs' &&
                fs.all fun
                  | .Param _ T => tyEq 100 (erase (substTy (tparams.zip tps) T))
                      (erase (esubst (fun x => (tparams.zip tps).lookup x) T)))
            | none => false
          | none => false
      | _ => false
    | .RefinementType x (.ADTType s tps) (.BooleanLiteral true) =>
      x == "" && !M.any fun p => Inox.Lowered.tyEq 100 p.1 (.ADTType s tps)
    | _ => false

/-- The constructors of the datatypes `es` of the input, at their type arguments, are matched with
constructors of the first-order datatypes of `D` that `M` matches them with, of fields of the types that the types of
their fields are lowered to: these may be maps over finite keys, lowered to tables (`fieldEkOk`). -/
def richMapOk (cs : List Constructor) (ss : List ADTSort) (K : Id → List Ty → Option Id)
    (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) (es : List (Id × List Ty)) : Bool :=
  es.all fun (s, tps) => ekTyOk D τ τs M (.ADTType s tps) && cs.all fun
    | .Constructor c s0 _ => s0 != s ||
      match findCtor D ((K c (erase_all tps)).getD c) with
      | some (d, _, fs') => d.name == lowData M s tps &&
        Inox.Lowered.tysEqB (fs'.map Prod.snd) (lowTys τs M (fieldsAt cs ss s tps c)) &&
        fieldsEkOk D τ τs M (fieldsAt cs ss s tps c)
      | none => false

/-- The constructors of the sort `s` of the input with those of the datatype `s'` of `D`,
position by position. -/
def sortPairs (cs : List Constructor) (D : List Data) (s s' : Id) : List (Id × Id) :=
  match findData D s' with
  | some d => (cs.filterMap fun
      | .Constructor c s0 _ => if s0 == s then some c else none).zip (d.ctors.map (·.1))
  | none => []

/-- The types of datatypes in the type `T` of the input, of values lowered to values of `T'`, with the
datatypes of Logos of their values: also the types of the elements of sets and maps, and of the
components of tuples. -/
def dataPairs : Nat → Ty → Ty → List (Ty × Id)
  | 0, _, _ => []
  | n + 1, .RefinementType _ T _, T' => dataPairs n T T'
  | _ + 1, .ADTType s tps, .ADTType s' [] => [(.ADTType s tps, s')]
  | n + 1, .TupleType Ts, .TupleType Ts' => (Ts.zip Ts').flatMap fun (T, T') => dataPairs n T T'
  | n + 1, .SigmaType ps U, .TupleType Ts' =>
    ((param_types ps ++ [U]).zip Ts').flatMap fun (T, T') => dataPairs n T T'
  | n + 1, .SetType A, .SetType A' => dataPairs n A A'
  | n + 1, .MapType A B, .MapType A' B' => dataPairs n A A' ++ dataPairs n B B'
  | _, _, _ => []

/-- The types of datatypes of the fields of the constructors of the types of `M` with the
datatypes of the fields of the constructors of `D` at the same positions, those that `pairs` gives of the
two types of a field, added to `M`, `n` times. -/
def tyClosure (pairs : Ty → Ty → List (Ty × Id)) (cs : List Constructor) (ss : List ADTSort)
    (D : List Data) :
    Nat → List (Ty × Id) → List (Ty × Id)
  | 0, M => M
  | n + 1, M =>
    let more := M.flatMap fun (T, s') => match T with
      | .ADTType s tps => match lookup_sort ss s with
        | .Ok (.Sort _ tparams _ _) => cs.flatMap fun
          | .Constructor c s1 fs => if s1 != s then [] else match (sortPairs cs D s s').lookup c with
            | some c' => match findCtor D c' with
              | some (_, _, fs') => ((substParams (tparams.zip tps) fs).zip fs').flatMap fun
                | (.Param _ U, (_, U')) => pairs U U'
              | none => []
            | none => []
        | _ => []
      | _ => []
    let new := more.foldl (fun acc (U, t) =>
      if (M ++ acc).any fun (V, u) => tyEq 100 V U && u == t then acc else acc ++ [(U, t)]) []
    if new.isEmpty then M else tyClosure pairs cs ss D n (M ++ new)

/-- The constructors that `κ` matches, with those of their sorts and of the sorts of their
fields, position by position, `n` times. -/
def ctorClosure (cs : List Constructor) (D : List Data) :
    Nat → List (Id × Id) → List (Id × Id)
  | 0, κ => κ
  | n + 1, κ =>
    let more := κ.flatMap fun (c, c') =>
      match lookup_ctor cs c, findCtor D c' with
      | .Ok (.Constructor _ s fs), some (d, _, fs') =>
        sortPairs cs D s d.name ++ (fs.zip fs').flatMap fun
          | (.Param _ T, (_, T')) => match sortOfTy T, sortOfTy T' with
            | some t, some t' => sortPairs cs D t t'
            | _, _ => []
      | _, _ => []
    let κ' := (κ ++ more).eraseDups
    if κ'.length == κ.length then κ else ctorClosure cs D n κ'

/-- The kind of a field of the type `T`: integers, Booleans, reals, values of a
datatype, or any value. Booleans and reals have kinds of their own, which keep the equality of
the sort. -/
def fieldKindOfTy (nm : Id → List Ty → Id) : Ty → LK
  | .IntegerType => .int
  | .BooleanType => .bool
  | .RealType => .real
  | .ADTType s Us => .data (nm s (erase_all Us))
  | .RefinementType _ T _ => fieldKindOfTy nm T
  | _ => .any

/-- The kind of a field. -/
def fieldKindOf (nm : Id → List Ty → Id) : Param → LK
  | .Param _ T => fieldKindOfTy nm T

mutual
/-- The kind of the values of the type `T`, for every type whose values have one: the wrappers of
a type parameter that `τ` matches with one, scalars, values of datatypes, sets and maps of
elements of `ekOfB`, related to what they are lowered to by their members and their lookups, and
tuples of such values, also of dependent types. -/
def valK (τ : List (Id × Id)) (ds : Insts) : Ty → LK
  | .IntegerType => .int
  | .BooleanType => .bool
  | .RealType => .real
  | .StringType => .str
  | .CharType => .char
  | .UnitType => .unit
  | .BVType s w => if s then .sbv w else .bv false w
  | .FPType e s => .fp e s
  | .RoundingModeType => .rm
  | .TypeParameter a => match τ.lookup a with
    | some c => .wrap (a, c)
    | none => .any
  | .ADTType s Us => .data (ds.name s (erase_all Us))
  | .RefinementType _ T _ => valK τ ds T
  | .TupleType Ts => .tuple (valKs τ ds Ts)
  | .SigmaType ps U => .tuple (valKps τ ds ps ++ [valK τ ds U])
  | .SetType E => (ekOf τ ds (.SetType E)).getD .any
  | .MapType A B => (ekOf τ ds (.MapType A B)).getD ((tabK τ ds A B).getD .any)
  | _ => .any
/-- `valK` of each type. -/
def valKs (τ : List (Id × Id)) (ds : Insts) : List Ty → List LK
  | [] => []
  | T :: Ts => valK τ ds T :: valKs τ ds Ts
/-- `valK` of the type of each parameter. -/
def valKps (τ : List (Id × Id)) (ds : Insts) : List Param → List LK
  | [] => []
  | .Param _ T :: ps => valK τ ds T :: valKps τ ds ps
end

theorem valKs_eq_map (τ : List (Id × Id)) (ds : Insts) :
    ∀ Ts : List Ty, valKs τ ds Ts = Ts.map (valK τ ds)
  | [] => rfl
  | _ :: Ts => by simp [valKs, valKs_eq_map τ ds Ts]

theorem valKps_eq (τ : List (Id × Id)) (ds : Insts) :
    ∀ ps : List Param, valKps τ ds ps = valKs τ ds (param_types ps)
  | [] => rfl
  | .Param _ _ :: ps => by simp only [valKps, param_types, valKs, valKps_eq τ ds ps]

theorem valK_sigma (τ : List (Id × Id)) (ds : Insts) (ps : List Param) (U : Ty) :
    valK τ ds (.SigmaType ps U) = .tuple (valKs τ ds (param_types ps ++ [U])) := by
  simp only [valK, valKps_eq, valKs_eq_map, List.map_append, List.map_cons, List.map_nil]

/-- The graph of `fg` that applies the function values of the type `T`, without its
refinements. -/
def fnTyGraph (fg : List (Ty × Id)) (T : Ty) : Option Id :=
  (fg.find? fun p => Inox.Lowered.tyEq 100 p.1 (erase T)).map (·.2)

mutual
/-- The kind of the values of the type `T`, with function values inside: that of the values of
`valK`, the codes of the function values of a type that `cg` gives a graph, and tuples, sets and maps
of such kinds. -/
def argK (τ : List (Id × Id)) (ds : Insts) (cg : List (Ty × Id)) : Ty → LK
  | .FunctionType As B => match fnTyGraph cg (.FunctionType As B) with
    | some h => .code h
    | none => .any
  | .PiType ps B => match fnTyGraph cg (.PiType ps B) with
    | some h => .code h
    | none => .any
  | .RefinementType _ T _ => argK τ ds cg T
  | .TupleType Ts => .tuple (argKs τ ds cg Ts)
  | .SetType E => (ekOf τ ds (.SetType E)).getD (.mset (some (erase E)) (argK τ ds cg E))
  | .MapType A B => (ekOf τ ds (.MapType A B)).getD
      (.mmap (some (erase A)) (some (erase B)) (argK τ ds cg A) (argK τ ds cg B))
  | T => valK τ ds T
/-- `argK` of each type. -/
def argKs (τ : List (Id × Id)) (ds : Insts) (cg : List (Ty × Id)) : List Ty → List LK
  | [] => []
  | T :: Ts => argK τ ds cg T :: argKs τ ds cg Ts
end

/-- The kind of a parameter of the type `T` of a function value: that of its values (`argK`),
and, for a type of function values that `fg` gives a graph `h`, or `cg`, the closures that apply
them through `h`, or their codes. -/
def paramKind (τ : List (Id × Id)) (ds : Insts) (fg cg : List (Ty × Id)) (T : Ty) : LK :=
  match T with
  | .FunctionType As _ => match fnTyGraph fg T with
    | some h => .fn h As.length
    | none => match fnTyGraph cg T with
      | some h => .code h
      | none => .any
  | .PiType ps _ => match fnTyGraph fg T with
    | some h => .fn h ps.length
    | none => match fnTyGraph cg T with
      | some h => .code h
      | none => .any
  | T => argK τ ds cg T

/-- `paramKind` of a type of function values, dependent or not. -/
theorem paramKind_arrow {τ : List (Id × Id)} {ds : Insts} {fg cg : List (Ty × Id)} {T : Ty}
    (h : isArrow T = true) : ∃ n, paramKind τ ds fg cg T = match fnTyGraph fg T with
      | some h => .fn h n
      | none => match fnTyGraph cg T with
        | some h => .code h
        | none => .any := by
  unfold isArrow at h
  split at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · cases h

mutual
/-- The kind of the result of the type `U` of a function value: that of its values (`valK`),
where values of datatypes, also in tuples, are of the kind of their sort for the sorts of `ds`, at
no type arguments, and those that `cl` holds of at their type arguments, and of any kind otherwise,
and function values, also in tuples, are of the codes that a graph of `cg` applies. -/
def resKind (τ : List (Id × Id)) (ds : Insts) (cg : List (Ty × Id)) (cl : Id → List Ty → Option Id) :
    Ty → LK
  | .ADTType s Us => if ds.rich s Us then .data (ds.name s (erase_all Us))
    else if Us.isEmpty && ds s then .data s else match cl s Us with
    | some i => .data i
    | none => .any
  | .TupleType Ts => .tuple (resKinds τ ds cg cl Ts)
  | .RefinementType _ T _ => resKind τ ds cg cl T
  | .SigmaType _ _ => .any
  | .FunctionType As B => match fnTyGraph cg (.FunctionType As B) with
    | some h => .code h
    | none => .any
  | .PiType ps B => match fnTyGraph cg (.PiType ps B) with
    | some h => .code h
    | none => .any
  | T => valK τ ds T
/-- `resKind` of each type. -/
def resKinds (τ : List (Id × Id)) (ds : Insts) (cg : List (Ty × Id)) (cl : Id → List Ty → Option Id) :
    List Ty → List LK
  | [] => []
  | T :: Ts => resKind τ ds cg cl T :: resKinds τ ds cg cl Ts
end

/-- The graph of `fg` that applies the function values that function values of the result type `U`
give, with the number of their parameters. -/
def fnRes (fg : List (Ty × Id)) : Ty → Option (Id × Nat)
  | .FunctionType As B => (fnTyGraph fg (.FunctionType As B)).map (·, As.length)
  | _ => none

theorem fnRes_spec {fg : List (Ty × Id)} {U : Ty} {h : Id} {n : Nat}
    (hf : fnRes fg U = some (h, n)) : ∃ As B, U = .FunctionType As B ∧ n = As.length ∧
      fnTyGraph fg (.FunctionType As B) = some h := by
  unfold fnRes at hf
  split at hf
  · next As B =>
    obtain ⟨h', hg, he⟩ := Option.map_eq_some_iff.mp hf
    cases he
    exact ⟨As, B, rfl, rfl, hg⟩
  · cases hf

/-- The kind of the results of the type `U`: that of `Insts.low` for the types that are lowered along the
type, and `resKind` for the others. -/
def resK (τ : List (Id × Id)) (ds : Insts) (cg : List (Ty × Id)) (cl : Id → List Ty → Option Id)
    (U : Ty) : LK := (ds.lowOf U).getD (resKind τ ds cg cl U)

/-- `resK`, or, where a graph of `fg` applies the results, the closures that it applies. -/
def resKindF (τ : List (Id × Id)) (ds : Insts) (fg cg : List (Ty × Id))
    (cl : Id → List Ty → Option Id) (U : Ty) : LK :=
  match fnRes fg U with
  | some (h, n) => .fn h n
  | none => resK τ ds cg cl U

theorem resKindF_none {τ : List (Id × Id)} {ds : Insts} {fg cg : List (Ty × Id)}
    {cl : Id → List Ty → Option Id} {U : Ty}
    (h : fnRes fg U = none) : resKindF τ ds fg cg cl U = resK τ ds cg cl U := by
  simp only [resKindF, h]

/-- The kinds of the parameters and of the result of a type of function values. -/
def funKinds (τ : List (Id × Id)) (ds : Insts) (fg cg : List (Ty × Id))
    (cl : Id → List Ty → Option Id) : Ty → Option (List LK × LK)
  | .FunctionType Ts U => some (Ts.map (paramKind τ ds fg cg), resKindF τ ds fg cg cl U)
  | _ => none

/-- A type of a field of a sort of `S`: the integers, a sort at type arguments whose
instance is one of `S`, or a refinement of one of those. -/
def plainField (S : List Id) (A : Insts) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s Us => S.contains (A.name s Us) && A.sort (A.name s Us) == s &&
    tysEqB Us (A.targs (A.name s Us))
  | .RefinementType _ T _ => plainField S A T
  | _ => false

theorem plainField_isFnTy {S : List Id} {A : Insts} :
    ∀ T, plainField S A T = true → isFnTy T = false
  | .RefinementType _ B _, h => by
    simp only [plainField] at h; simp only [isFnTy]; exact plainField_isFnTy B h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .ADTType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp_all [plainField, isFnTy]

/-- The sort of the instance `s` of the input has as many type parameters as its type arguments, which
have no refinements, and the fields of its constructors, at these type arguments, are of the
types `plainField S A`. -/
def plainSort (cs : List Constructor) (ss : List ADTSort) (S : List Id) (A : Insts)
    (s : Id) : Bool :=
  match lookup_sort ss (A.sort s) with
  | .Ok (.Sort s' tparams _ _) => s' == A.sort s && A.name (A.sort s) (A.targs s) == s &&
    tparams.length == (A.targs s).length &&
    tysEqB (erase_all (A.targs s)) (A.targs s) && !A.richId s &&
    cs.all fun
      | .Constructor _ s0 fs => s0 != A.sort s ||
        (Inox.Simplified.substParams (tparams.zip (A.targs s)) fs).all (fun
          | .Param _ T => plainField S A T) &&
        fs.all fun
          | .Param _ T => Inox.Lowered.tyEq 100
              (erase (Inox.Simplified.substTy (tparams.zip (A.targs s)) T))
              (erase (esubst (fun x => (tparams.zip (A.targs s)).lookup x) T))
  | _ => false

/-- The fields `fs` of a constructor of the sort of the instance `s` at its type arguments. -/
def instFieldsA (ss : List ADTSort) (A : Insts) (s : Id) (fs : List Param) :
    List Param :=
  match lookup_sort ss (A.sort s) with
  | .Ok (.Sort _ tparams _ _) => Inox.Simplified.substParams (tparams.zip (A.targs s)) fs
  | _ => fs

theorem instFieldsA_of {ss : List ADTSort} {A : Insts} {s s' : Id} {tparams : List Id}
    {inv eq : Option Id} (h : lookup_sort ss (A.sort s) = .Ok (.Sort s' tparams inv eq)) (fs : List Param) :
    instFieldsA ss A s fs = Inox.Simplified.substParams (tparams.zip (A.targs s)) fs := by
  simp [instFieldsA, h]

theorem plainSort_spec {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Insts} {s : Id} (h : plainSort cs ss S A s = true) :
    ∃ tparams inv eq, lookup_sort ss (A.sort s) = .Ok (.Sort (A.sort s) tparams inv eq) ∧
      tparams.length = (A.targs s).length ∧ erase_all (A.targs s) = A.targs s ∧
      (∀ c s0 fs, Constructor.Constructor c s0 fs ∈ cs → s0 = A.sort s →
        ((Inox.Simplified.substParams (tparams.zip (A.targs s)) fs).all fun
          | .Param _ T => plainField S A T) = true) ∧ A.name (A.sort s) (A.targs s) = s := by
  unfold plainSort at h
  split at h
  · next s' tparams inv eq hls =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨rfl, hnm⟩, hl⟩, he⟩, -⟩, hcs⟩ := h
    refine ⟨tparams, inv, eq, hls, hl, tysEqB_eq he, fun c s0 fs hm hs => ?_, hnm⟩
    have := hcs _ hm
    subst hs
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at this
    exact this.1
  · cases h

/-- The sorts that `plainSort` holds of are none whose values are lowered along the types of their
fields. -/
theorem plainSort_rich {cs : List Constructor} {ss : List ADTSort} {S : List Id} {A : Insts} {s : Id}
    (h : plainSort cs ss S A s = true) : A.richId s = false := by
  unfold plainSort at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.2
  · cases h

/-- The fields of the constructors of a sort that `plainSort` holds of have the same erasure
with their type parameters replaced as `ctorTys` replaces them. -/
theorem plainSort_erase {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Insts} {s : Id} (h : plainSort cs ss S A s = true) {tparams : List Id}
    {s' : Id} {inv eq : Option Id} (hls : lookup_sort ss (A.sort s) = .Ok (.Sort s' tparams inv eq))
    {c : Id} {fs : List Param} (hm : Constructor.Constructor c (A.sort s) fs ∈ cs) {f : Id} {T : Ty}
    (hf : Param.Param f T ∈ fs) :
    erase (Inox.Simplified.substTy (tparams.zip (A.targs s)) T) =
      erase (esubst (fun x => (tparams.zip (A.targs s)).lookup x) T) := by
  unfold plainSort at h
  rw [hls] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hm
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at this
  exact Inox.Lowered.tyEq_eq _ _ _ (this.2 _ hf)

/-- The names of `S` that remain where those that `ok` doesn't accept, given the ones that remain,
are left out, at most `n` times. -/
def filterFix {α : Type} (ok : List α → α → Bool) : Nat → List α → List α
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter (ok S)
    if S'.length == S.length then S else filterFix ok n S'

/-- `ok` accepts the names that `filterFix` leaves, after as many rounds as there are names. -/
theorem filterFix_all {α : Type} {ok : List α → α → Bool} : ∀ {n : Nat} {S : List α}, S.length < n →
    (filterFix ok n S).all (ok (filterFix ok n S)) = true
  | 0, _, h => by omega
  | n + 1, S, h => by
    unfold filterFix
    dsimp only
    split
    · next he =>
      exact List.all_eq_true.mpr (List.length_filter_eq_length_iff.mp (by simpa using he))
    · next he =>
      have := List.length_filter_le (ok S) S
      exact filterFix_all (by simp only [beq_iff_eq] at he; omega)

/-- The sorts of `S` that remain where those that `plainSort` doesn't hold of are left out, at
most `n` times. -/
def plainOf (cs : List Constructor) (ss : List ADTSort) (A : Insts) :
    Nat → List Id → List Id :=
  filterFix fun S => plainSort cs ss S A

mutual
/-- A type of a field of a datatype of `S` of Logos: the integers, the Booleans, a datatype of
`S`, or a tuple of those. -/
def plainQField (S : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType => true
  | .BVType false w => decide (0 < w)
  | .ADTType s [] => S.contains s
  | .TupleType Ts => plainQFields S Ts
  | _ => false
/-- `plainQField` of each type. -/
def plainQFields (S : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => plainQField S T && plainQFields S Ts
end

mutual
/-- A type of a parameter of a dispatcher of the query: the scalars, a datatype of `S`, and
tuples, sets and maps of those. The graph of the dispatcher reads the values of such a type up to
the equality of the semantics (`trV_canonD`). -/
def qArg (S : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | .ADTType s [] => S.contains s
  | .TupleType Ts => qArgs S Ts
  | .SetType E => qArg S E
  | .MapType A B => qArg S A && qArg S B
  | _ => false
/-- `qArg` of each type. -/
def qArgs (S : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => qArg S T && qArgs S Ts
end

/-- A type of `qArg` that holds no map over Booleans or bit-vectors (`finFreeD`): its values of one
SMT value have one normal form `canonD`, as the graphs of the functions that decode their arguments
ask. -/
def qArgF (D : List Data) (S : List Id) (T : Ty) : Bool := qArg S T && finFreeD D T

theorem qArgF_spec {D : List Data} {S : List Id} {T : Ty} (h : qArgF D S T = true) :
    qArg S T = true ∧ finFreeD D T = true := by
  simpa only [qArgF, Bool.and_eq_true] using h

/-- The type of the keys of the tables that the values of the type `T` are lowered to: the erased
type of the keys of a map over Booleans or bit-vectors (`finTag`), under refinements. -/
def tabKeyOf : Ty → Option Ty
  | .MapType A _ => if finTag (erase A) then some (erase A) else none
  | .RefinementType _ T _ => tabKeyOf T
  | _ => none

/-- The type of the lowered keys of a type of keys of tables: bit-vectors are lowered to unsigned
ones, characters to the unsigned bit-vectors of 16 bits of their codes, rounding modes to those of 3
bits, and floating-point numbers to those of their bits. -/
def lowKeyTy : Ty → Ty
  | .BVType _ w => .BVType false w
  | .CharType => .BVType false 16
  | .RoundingModeType => .BVType false 3
  | .FPType e s => .BVType false (e + s)
  | T => T

/-- The values that the keys of a type of keys of tables are lowered to: all those of the lowered type
of keys, but for rounding modes, whose codes are 5 of the 8 bit-vectors of 3 bits, and for
floating-point numbers, whose bits are the canonical patterns of their format. -/
def lowTagKeys : Ty → List Value
  | .RoundingModeType => [0, 1, 2, 3, 4].map (Value.BVV false 3)
  | .FPType e s => (fpTabBits e s true).map (Value.BVV false (e + s))
  | T => tagKeys (lowKeyTy T)

/-- A type `T'` of a parameter of a dispatcher, for arguments of the type `T` of the input, where
there is one: of `qArg`, and either without maps over Booleans or bit-vectors (`qArgF`) or, where
`T` is a type of maps that are lowered to tables (`tabKeyOf`), a map over the type of the lowered
keys of these tables whose values hold no such maps. -/
def qArgT (D : List Data) (S : List Id) (T : Option Ty) (T' : Ty) : Bool :=
  qArg S T' && (finFreeD D T' || match T', T.bind tabKeyOf with
    | .MapType K V, some A => Inox.Lowered.tyEq 100 K (lowKeyTy A) && finTag K && finFreeD D V
    | _, _ => false)

/-- `qArgT` of each type `Ts'` of parameters of a dispatcher, for the types `Ts` of arguments of the
input at their positions. -/
def qArgsT (D : List Data) (S : List Id) : List Ty → List Ty → Bool
  | _, [] => true
  | [], T' :: Ts' => qArgT D S none T' && qArgsT D S [] Ts'
  | T :: Ts, T' :: Ts' => qArgT D S (some T) T' && qArgsT D S Ts Ts'

theorem plainQFields_iff {S : List Id} :
    ∀ {Ts : List Ty}, plainQFields S Ts = true ↔ ∀ T ∈ Ts, plainQField S T = true
  | [] => by simp [plainQFields]
  | T :: Ts => by simp [plainQFields, plainQFields_iff (Ts := Ts)]

/-- The fields of the constructors of the datatype `s` of `D` are of the types `plainQField S`. -/
def plainData (D : List Data) (S : List Id) (s : Id) : Bool :=
  match findData D s with
  | some d => d.ctors.all fun c => c.2.all fun f => plainQField S f.2
  | none => false

/-- The datatypes of `S` that remain where those that `plainData` doesn't hold of are left out,
at most `n` times. -/
def plainDataOf (D : List Data) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter (plainData D S)
    if S'.length == S.length then S else plainDataOf D n S'

/-- The datatypes of Logos whose values are integers, Booleans and values of such datatypes. -/
def plainDatas (D : List Data) : List Id := plainDataOf D (D.length + 1) (D.map (·.name))

/-- The fields of the constructors of the datatype `s` of `D` are of the types `qArg S`: they hold no
function values where the values of the datatypes of `S` hold none. -/
def foData (D : List Data) (S : List Id) (s : Id) : Bool :=
  match findData D s with
  | some d => d.ctors.all fun c => c.2.all fun f => qArg S f.2
  | none => false

/-- The datatypes of Logos whose values hold no function values, in sets, maps and tuples of their
fields included. -/
def foDatas (D : List Data) : List Id := filterFix (foData D) (D.length + 1) (D.map (·.name))

/-- The name of a field. -/
def paramName : Param → Id
  | .Param f _ => f

/-- `F` gives the field `p` the datatype `s` and its kind. -/
def fieldKindOk (F : Id → Option LK) (K : Param → LK) (p : Param) : Bool :=
  match F (paramName p) with
  | some k => LK.eqB k (K p)
  | none => false

theorem fieldKindOk_eq {F : Id → Option LK} {K : Param → LK} {p : Param}
    (h : fieldKindOk F K p = true) : F (paramName p) = some (K p) := by
  unfold fieldKindOk at h
  split at h
  · next k he => rw [he, LK.eqB_eq _ _ h]
  · cases h


/-- A function `f` of the input, of the type parameters `tparams`, whose parameters and result are of
the types `ps` and `U`, refinements included, and whose body is `body` before it checks the
refinements of the result (`postBody`). Under total functions, results without refinements have
contracts too, which say that the function terminates, and the type of the last parameter has the
precondition of the function (`preParams`): the contract says nothing of the calls that violate it. -/
structure Contract where
  f : Id
  tparams : List Id
  ps : List Param
  U : Ty
  body : Expr

/-- The body `b` where its value is assumed to have the refinements of the type `U`, innermost first,
other than those of its parts: this is how the calls of a function of the result type `U` check it. -/
def postBody : Ty → Expr → Expr
  | .RefinementType y T q, b =>
    .Let y (postBody T b) (if Inox.Input.isProp q then .PropAssume q (.Variable y)
      else .Assume q (.Variable y))
  | _, b => b

/-- The input: its functions, with the kinds of their parameters and of their results, its
constraints, its variables and whether it may compare functions. -/
structure InputRead where
  funs : List FunDef
  sigs : List (Id × List LK × LK)
  query : List Expr
  vars : List (Id × Ty)
  ctors : List Constructor
  sorts : List ADTSort
  extEq : Bool
  /-- the source expressions that the solver simplified, before it did, with the steps that
  rewrite them -/
  simps : List (Expr × List Step) := []
  /-- the types of the variables of function values whose results are refined, which `vars`
  gives without the refinements (`plainTy`) -/
  funTys : List (Id × Ty) := []
  /-- the interpretations of the uninterpreted functions that the definitions call -/
  interps : List Interpretation := []
  /-- the uninterpreted functions that the definitions call, with their type parameters and
  their types of function values, where these are read -/
  unintTys : List (Id × List Id × Ty) := []
  /-- the functions of the input whose results are of refined types, with these types and with their
  bodies before the check of the result, where these are read -/
  contracts : List Contract := []
  /-- the functions, with the type parameters that their parameters and their results are, if
  they are type parameters -/
  ptps : List (Id × List (Option Id) × Option Id) := []
  /-- whether the values of function types are total, as under `--assume-checked`, where the
  instances of quantifiers don't get stuck, or partial (`function-types` of the certificate) -/
  total : Bool := false
  /-- the type that a sort of the input reads as, with its refinements, such as the type of a
  typing symbol of the query (`Inox.typingSymbolType`) -/
  sortTy : Logos.Sexp → Option Ty := fun _ => none
  /-- the reading of the kinds of the parameters and of the results of the functions (`SigsAt`):
  of sets and maps, and of the instances of datatypes -/
  reading : Bool × Bool := (false, false)
  /-- where the values of function types are total, the types without refinements of the function
  values that needn't terminate outside of the refinements of their parameters: a type parameter
  stands for every type (`InputRead.loose`) -/
  loosePats : List Ty := []
  /-- where the values of function types are total, whether a datatype or a function of the input
  is at type arguments with refinements -/
  looseArgs : Bool := false

  /-- whether an expression of the input may assume a proposition (`LSig.propAsm`) -/
  propAsm : Bool := true
  /-- the functions whose bodies are propositions (`Inox.PropRead.propFuns`): the equivalences of
  quotients among them are predicates, and the others give Booleans -/
  props : List Id := []
  /-- the type arguments that the contracts of the functions are assumed at (`ContractsHold`): all
  of them, but for an encoded input, whose contracts are those of the input at the types that it
  encodes the same -/
  contractArgs : List Ty → Bool := fun _ => true
  /-- whether, under partial functions, the lowering has to get stuck where the input does
  (`LSig.isPartial`): what a quantifier says, whose instances that get stuck don't count, and what the
  contracts of the functions say of the calls of the query need it -/
  keepStuck : Bool := true
  /-- the uninterpreted functions whose interpretations have results of the types of their results at
  all arguments of the types of their parameters without refinements, also where functions are partial
  (`InputRead.refinedAt`): those of an encoded input whose interpretations check the refinements of
  their results -/
  refined : List Id := []
  /-- whether the oracle admits only some closures of the program, so that some of them can be opaque
  (`Oracle.Opaque`), as that of an encoded input whose functions take functions: of the closures of
  function types only those of `admLams` are known to be admitted -/
  exact : Bool := false
  /-- the lambdas of the program whose closures the oracle admits (`Oracle.AdmitsLams`) -/
  admLams : List (List Param × Expr × List Param) := []

/-- Whether the interpretations of the uninterpreted function `f` have results of the types of their
results at all arguments of the types of their parameters without refinements (`ResultsRefined`): where
functions are total, or where the input says so of `f` (`InputRead.refined`). -/
def InputRead.refinedAt (R : InputRead) (f : Id) : Bool := R.total || R.refined.contains f

/-- The lambdas whose closures the oracle admits, where it may have opaque closures. -/
def InputRead.admits (R : InputRead) : Option (List (List Param × Expr × List Param)) :=
  if R.exact then some R.admLams else none

/-- Whether the function values of a type of the erasure of `T` may have no values at some arguments
of the erasures of the types of their parameters: functions are total, and one of the types of the
input with this erasure has parameters with refinements, outside of which its function values
needn't terminate. Inox then types them at `T`, and not at its erasure. -/
def InputRead.loose (R : InputRead) (T : Ty) : Bool :=
  R.total && looseIn R.loosePats (erase T)

theorem loose_erase {R : InputRead} {T U : Ty} (h : erase T = erase U) : R.loose T = R.loose U := by
  simp only [InputRead.loose, h]

/-- Whether an expression of the input assumes a proposition (`asm`) or has a quantifier (`qt`): one of the
bodies of its functions, of its query, of the steps of its simplifications, or of the types of its
functions and variables. -/
def InputRead.hasE (R : InputRead) (asm qt : Bool) : Bool :=
  let e := Inox.Lowered.hasE asm qt
  let ty := hasETy asm qt
  R.funs.any (fun | .FunDef _ _ _ ts r b => hasETys asm qt ts || ty r || e b) ||
    R.query.any e || R.simps.any (fun (a, ss) => e a || ss.any (e ·.result)) ||
    R.vars.any (ty ·.2) || R.funTys.any (ty ·.2) || R.unintTys.any (ty ·.2.2) ||
    R.contracts.any (fun c => hasEParams asm qt c.ps || ty c.U || e c.body) ||
    R.ctors.any fun | .Constructor _ _ ps => hasEParams asm qt ps

/-- The type of the variable `x` of the input, of the type `T` in `vars`. -/
def InputRead.tyOf (R : InputRead) (x : Id) (T : Ty) : Ty := (R.funTys.lookup x).getD T

/-- The equality of functions of the input. -/
def InputRead.funEq (R : InputRead) : FunctionEquality :=
  if R.extEq then .ExtensionalEquality else .NoFunctionEquality

/-- The program of the input. -/
def InputRead.program (R : InputRead) : Program :=
  .Program R.funs R.ctors R.sorts R.interps
    (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (if R.total then .TotalFunctions else .PartialFunctions)

/-- A program with the functions and the datatypes of the input only, which is all that the checks of
the link read of it: unlike `InputRead.program`, it doesn't depend on the interpretations. -/
def InputRead.sorted (R : InputRead) : Program :=
  .Program R.funs R.ctors R.sorts [] .NoFunctionEquality .PartialFunctions

/-- The facts of the types of the variables of the input: they have values of these types, those of
primitive types primitive values, and no type argument binds a type parameter; and which functions
give Booleans. -/
def InputRead.varFacts (R : InputRead) : List Fact :=
  .noTys :: (Inox.Steps.Exact.boolFns R.funs).map .boolFn ++ R.vars.flatMap fun p => ((R.vars.lookup p.1).map fun T =>
    Inox.Closures.tyFacts R.ctors R.sorts true p.1 (R.tyOf p.1 T)).getD []

/-- The variables of an input with quotients whose types have values that are compared (`Quotient.cmpSorts`),
where the equivalences of the quotients aren't propositions: each of their values is equal to itself, by the
laws of the equivalences. An input without quotients has none. -/
def InputRead.selfs (R : InputRead) : List Id :=
  if (R.sorts.any fun | .Sort _ _ _ eq => eq.isSome) &&
      R.sorts.all (fun | .Sort _ _ _ eq => eq.all fun f => !R.props.contains f) then
    let E := Inox.Quotient.cmpSorts R.sorted
    R.vars.filterMap fun p => (R.vars.lookup p.1).bind fun T =>
      if Inox.Quotient.cmpT E false (erase (R.tyOf p.1 T)) then some p.1 else none
  else []

theorem InputRead.selfs_spec (R : InputRead) {x : Id} (h : x ∈ R.selfs) :
    ∃ T, R.vars.lookup x = some T ∧
      Inox.Quotient.cmpT (Inox.Quotient.cmpSorts R.program) false (erase (R.tyOf x T)) = true ∧
      ∀ c f, sort_equality R.program c = some f → R.props.contains f = false := by
  unfold InputRead.selfs at h
  split at h
  swap
  · cases h
  next hq =>
  rw [Bool.and_eq_true, List.all_eq_true] at hq
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp h
  obtain ⟨T, hT, hp⟩ := Option.bind_eq_some_iff.mp hp
  split at hp
  swap
  · cases hp
  next hc =>
  cases hp
  refine ⟨T, hT, ?_, fun c f hf => ?_⟩
  · rw [Inox.Quotient.cmpSorts_congr (P := R.program) (P' := R.sorted) rfl rfl]; exact hc
  simp only [sort_equality, InputRead.program] at hf
  split at hf
  · split at hf
    · next hl =>
      cases hf
      simpa using hq.2 _ (Inox.Simplified.lookup_sort_mem hl)
    · cases hf
  · cases hf

/-- The variables of `selfs` don't depend on the interpretations. -/
theorem InputRead.selfs_interps (R : InputRead) (is : List Interpretation) :
    ({ R with interps := is } : InputRead).selfs = R.selfs := rfl

/-- The facts that hold of the variables of the input: they have values of their types,
those of primitive types have primitive values, and those of `selfs` are equal to themselves. -/
def InputRead.facts (R : InputRead) : List Fact :=
  R.varFacts ++ (R.vars.filterMap (fun p => (R.vars.lookup p.1).bind fun T =>
      if isFunArrow T then none else some (.typed p.1 T)) ++
    (R.vars.filterMap (fun p => (R.vars.lookup p.1).bind fun T =>
      if isPrimTy T then some (.prim p.1) else none) ++ R.selfs.map .self))

/-- The types of values whose typing in Inox is that of `OfTy`: integers, Booleans, and
datatypes without type arguments. -/
def monoTy : Ty → Bool
  | .IntegerType | .BooleanType | .ADTType _ [] => true
  | _ => false

/-- The datatypes of the constructors `cs` and the sorts `ss` have no type parameters, and fields
of `monoTy` types. -/
def MonoSorts (cs : List Constructor) (ss : List ADTSort) : Prop :=
  ∀ c c' s fs, lookup_ctor cs c = .Ok (.Constructor c' s fs) →
    (∀ f T, Param.Param f T ∈ fs → monoTy T = true) ∧
    ∀ s' tps inv eq, lookup_sort ss s = .Ok (.Sort s' tps inv eq) → tps = []

theorem lookup_sort_noEq : ∀ {D : List Data} {s : Id} {x : ADTSort},
    lookup_sort (D.map fun d => .Sort d.name [] none none) s = .Ok x →
      ∃ t, x = .Sort t [] none none
  | [], _, _, h => by simp [lookup_sort] at h
  | d :: D, s, x, h => by
    simp only [List.map_cons] at h
    rw [lookup_sort] at h
    split at h
    · cases h; exact ⟨_, rfl⟩
    · exact lookup_sort_noEq h

/-- The sorts of the program of Logos have no equalities of their own. -/
theorem sortEq_programWithR (D : List Data) (Rf : List Refinement) (eqs : List Equation)
    (extra : List FunDef) (c : Id) :
    sort_equality (programWithR D Rf eqs extra fe) c = none := by
  simp only [sort_equality, programWithR]
  cases lookup_ctor (D.flatMap (ctorsOfDataR Rf)) c with
  | Ok k =>
    cases k with
    | Constructor _ s _ =>
      simp only []
      cases h2 : lookup_sort (D.map fun d => .Sort d.name [] none none) s with
      | Ok x =>
        obtain ⟨t, rfl⟩ := lookup_sort_noEq h2
        rfl
      | _ => rfl
  | _ => rfl

theorem fieldKindOfTy_plain (nm : Id → List Ty → Id) (T : Ty) : (fieldKindOfTy nm T).plain = true := by
  cases T with
  | RefinementType _ T _ => rw [fieldKindOfTy]; exact fieldKindOfTy_plain nm T
  | ADTType s args => cases args <;> rfl
  | _ => rfl

/-- The type of the first field `sel` of the fields `fs`. -/
def fieldTy : List Param → Id → Option Ty
  | [], _ => none
  | .Param f T :: fs, sel => if f = sel then some T else fieldTy fs sel

/-- The constructor of the sort `s` of the constructors `cs`, where it has only one. -/
def onlyCtor (cs : List Constructor) (s : Id) : Option Constructor :=
  match cs.filter (fun | .Constructor _ s' _ => s' == s) with
  | [k] => some k
  | _ => none

/-- The invariant `f` of the field `sel` of the variable `x`, as Inox assumes it of a variable of
a datatype: `(ite true (f x.sel) true)`. -/
def invTyping (x sel f : Id) : Expr :=
  .IfExpr (.BooleanLiteral true) (.FunctionInvocation f [] [.ADTSelector (.Variable x) sel])
    (.BooleanLiteral true)

/-- The invariant `f` of the variable `x`, as Inox assumes it of a variable of a datatype where
the lowering reads it: `(f x)`, at the type arguments `tps` of the sort of `x`. -/
def invVarTyping (x f : Id) (tps : List Ty := []) : Expr :=
  .FunctionInvocation f tps [.Variable x]

/-- The invariants of the variables of the input of datatypes, at the type arguments of their
sorts, and those of the fields of the variables of datatypes without type parameters and with one
constructor, which hold of the values of their types: the invariants that are Boolean
(`boolSorts`) and, next to quotients, known to have the same value where these are read (`invArgsOk`). -/
def typings (R : InputRead) : List Expr :=
  R.vars.flatMap fun p => (match R.vars.lookup p.1 with
    | some (.ADTType s tps) => match lookup_sort (boolSorts R.funs R.sorts) s with
      | .Ok (.Sort _ _ (some f) _) => if invArgsOk R.program f tps then [invVarTyping p.1 f tps] else []
      | _ => []
    | _ => []) ++ match R.vars.lookup p.1 with
    | some (.ADTType s []) => match lookup_sort R.sorts s, onlyCtor R.ctors s with
      | .Ok (.Sort _ [] _ _), some (.Constructor _ _ fs) =>
        (fieldNames fs).filterMap fun sel => match fieldTy fs sel with
          | some (.ADTType s' []) => match lookup_sort (boolSorts R.funs R.sorts) s' with
            | .Ok (.Sort _ _ (some f) _) => some (invTyping p.1 sel f)
            | _ => none
          | _ => none
      | _, _ => []
    | _ => []

theorem select_typed {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {sel : Id} {U : Ty} :
    ∀ (fs : List Param) (vs : List Value) (env : Env),
      O.params_have_types P env vs fs = true → fieldTy fs sel = some U →
      ∃ w env', select_field fs vs sel = .Ok w ∧ O.has_type P env' w U = true ∧
        env_types env' = env_types env
  | [], _, _, _, hU => by simp [fieldTy] at hU
  | .Param f T :: fs, vs, env, h, hU => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [Bool.and_eq_true] at h
      simp only [fieldTy] at hU
      by_cases hf : f = sel
      · simp only [hf, ite_true, Option.some.injEq] at hU
        subst hU
        exact ⟨v, env, by simp [select_field, hf], h.1, rfl⟩
      · simp only [hf, ite_false] at hU
        obtain ⟨w, env', hw, ht, he⟩ := select_typed hO hTW fs vs _ h.2 hU
        refine ⟨w, env', by simp [select_field, hf, hw], ht, ?_⟩
        rw [he]; cases env; rfl

theorem onlyCtor_eq {cs : List Constructor} {s c s2 : Id} {fs2 : List Param} {k : Constructor}
    (hk : onlyCtor cs s = some k) (hm : Constructor.Constructor c s2 fs2 ∈ cs) (hs : s2 = s) :
    k = .Constructor c s2 fs2 := by
  unfold onlyCtor at hk
  split at hk
  · next k' hf =>
    cases hk
    have : Constructor.Constructor c s2 fs2 ∈ cs.filter
        (fun | .Constructor _ s' _ => s' == s) := List.mem_filter.mpr ⟨hm, by simp [hs]⟩
    rw [hf] at this
    simp at this
    exact this.symm
  · cases hk

/-- The invariant of a field of a variable of a datatype holds of a value of its type, with
enough fuel. -/
theorem typing_holds {Gs : Graph} [Gs.Reads] {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered) (hBI : InvsBool O R.program)
    (hIH : InvsOn Gs O R.program)
    {bs : List Binding}
    {x s sel f s0 c0 s1 s' s'0 : Id} {inv eq eq' : Option Id} {tp' : List Id} {fs : List Param}
    {v : Value} (hx : lookup_var bs x = .Ok v)
    (hv : O.has_type R.program (.Env [] []) v (.ADTType s []) = true)
    (hs : lookup_sort R.sorts s = .Ok (.Sort s0 [] inv eq))
    (hc : onlyCtor R.ctors s = some (.Constructor c0 s1 fs))
    (hU : fieldTy fs sel = some (.ADTType s' []))
    (hs' : lookup_sort (boolSorts R.funs R.sorts) s' = .Ok (.Sort s'0 tp' (some f) eq')) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval Gs O R.program m (.Env [] bs) (invTyping x sel f) = .Ok (.BoolV true) := by
  have hsb := hs'
  replace hs' := (lookup_boolSorts_inv hs').1
  simp only [InputRead.program] at hv ⊢
  (rw [(hTW.so hO).has_type] at hv <;> try twf)
  cases v with
  | ADTV c tps vs =>
    simp only at hv
    split at hv
    · next c' s2 fs2 hc' =>
      rw [hs] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, hO.resolve_all] at hv
      obtain ⟨⟨rfl, rfl⟩, hp, _⟩ := hv
      obtain ⟨hmem, _, _, hk⟩ := lookup_ctor_mem hc'
      cases hk
      have := onlyCtor_eq hc hmem rfl
      cases this
      obtain ⟨w, env', hw, hwt, hwe⟩ := select_typed hO hTW fs vs _ hp hU
      have hwt0 := hwt
      (rw [(hTW.so hO).has_type] at hwt <;> try twf)
      cases w with
      | ADTV d tps' ws =>
        simp only at hwt
        split at hwt
        · next _ _ _ hcw =>
          rw [hs'] at hwt
          have hwi := hTW.wf_adt_inv hO hwt0 hcw hs'
          simp (disch := exact hwi) only [Bool.and_eq_true, (hTW.so hO).invariant_holds,
            decide_eq_true_eq] at hwt
          obtain ⟨_, _, N, r, hN, hr⟩ := hwt
          obtain rfl := holds_bool (hBI _ _ _ _ _ hsb _ _ _ _ _ hN) hr
          obtain ⟨N, hN⟩ := hIH _ _ _ _ _ hs' _ _ _ _ (by rw [hO.resolve_all]; exact invArgsOk_nil _ _) hwt0 hN
          rw [hwe] at hN
          simp only [env_types, bind_types] at hN
          refine ⟨N, fun m hm => ?_⟩
          have hcall := (Inox.FMono.fcall_mono_all hO (G := Gs) (O := O)
            (P := .Program R.funs R.ctors R.sorts R.interps
              (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R.total then .TotalFunctions else .PartialFunctions)) hm f []
            [] [.ADTV d tps' ws]).ok hN
          simp [invTyping, fevalA, feval_boolA, feval_listA, hx, hc', hw, hcall, env_types,
            env_vars, Graph.Reads.sel]
        · simp at hwt
      | _ => simp at hwt
    · simp at hv
  | _ => simp at hv

/-- The invariant of a variable of a datatype holds of a value of its type, with enough
fuel. -/
theorem var_typing_holds {Gs : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    (hBI : InvsBool O R.program) (hIH : InvsOn Gs O R.program) {bs : List Binding}
    {x s f s0 : Id} {tps : List Ty} {tparams : List Id} {eq : Option Id} {v : Value}
    (hx : lookup_var bs x = .Ok v)
    (hv : O.has_type R.program (.Env [] []) v (.ADTType s tps) = true)
    (hs : lookup_sort (boolSorts R.funs R.sorts) s = .Ok (.Sort s0 tparams (some f) eq))
    (ha : invArgsOk R.program f tps = true) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval Gs O R.program m (.Env [] bs) (invVarTyping x f tps) = .Ok (.BoolV true) := by
  have hsb := hs
  replace hs := (lookup_boolSorts_inv hs).1
  simp only [InputRead.program] at hv ⊢
  have hv0 := hv
  (rw [(hTW.so hO).has_type] at hv <;> try twf)
  cases v with
  | ADTV c tps0 vs =>
    simp only at hv
    split at hv
    · next c' s2 fs2 hc' =>
      rw [hs] at hv
      have hwi := hTW.wf_adt_inv hO hv0 hc' hs
      simp (disch := exact hwi) only [Bool.and_eq_true, (hTW.so hO).invariant_holds,
        decide_eq_true_eq] at hv
      obtain ⟨_, _, N, r, hN, hr⟩ := hv
      obtain rfl := holds_bool (hBI _ _ _ _ _ hsb _ _ _ _ _ hN) hr
      obtain ⟨N, hN⟩ := hIH _ _ _ _ _ hs _ _ _ _
        (by rw [env_types, Inox.Quotient.resolveAll_nil hO.toSoundRest]; exact ha) hv0 hN
      simp only [env_types] at hN
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := Gs) (O := O)
        (P := .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R.total then .TotalFunctions else .PartialFunctions)) hm f tps
        [] [.ADTV c tps0 vs]).ok hN
      simp [invVarTyping, fevalA, feval_listA, hx, hcall, env_types, env_vars]
    · simp at hv
  | _ => simp at hv

/-- The type `T` without its refinements. -/
def baseTy : Ty → Ty
  | .RefinementType _ U _ => baseTy U
  | T => T

/-- The refinements of a type are those of the type it refines and its own. -/
theorem erase_baseTy : ∀ U : Ty, erase U = erase (baseTy U)
  | .RefinementType _ B _ => by rw [erase, baseTy]; exact erase_baseTy B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType
  | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => rfl

theorem erase_params_types : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => by simp [erase_params, param_types]
  | .Param _ _ :: ps => by simp [erase_params, param_types, erase_params_types ps]

/-- The components of a dependent tuple type, without refinements. -/
theorem erase_sigma (ps : List Param) (U : Ty) :
    erase (.SigmaType ps U) = .TupleType (erase_all (param_types ps ++ [U])) := by
  have h : ∀ ts : List Ty, append_types (erase_all ts) [erase U] = erase_all (ts ++ [U]) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.cons_append, erase_all, append_types, ih]
  rw [erase, erase_params_types, h]

/-- The refinements of the type `U` hold of the value `r` in the environment `env`, as Inox
checks them where it types `r` (`has_type`). -/
def RefHolds (O : Oracle) (R : InputRead) (env : Env) : Ty → Value → Prop
  | .RefinementType y B p, r => (O.WFC (.holds R.program (env_bind env y r) p) ∧
      O.holds R.program (env_bind env y r) p = true) ∧ RefHolds O R env B r
  | _, _ => True

/-- An argument `x` of a parameter of the type `T` of a function value: of `T` as `OfTy` types
it, and of type-checked closures (`TCV`). Inox gives such a closure the erasure of `T` only if its
applications have values where functions are total, which the values of the applications of a
function value to it don't depend on. -/
def ArgOf (O : Oracle) (R : InputRead) (x : Value) (T : Ty) : Prop :=
  OfTy R.ctors R.sorts T x ∧ TCV O R.program (erase T) x

theorem args_ofTy {O : Oracle} {R : InputRead} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgOf O R) xs Ts) :
    List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts := List.Forall₂.imp (fun _ _ h => h.1) h

theorem args_tcv {O : Oracle} {R : InputRead} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (ArgOf O R) xs Ts →
      TCVL O R.program (erase_all Ts) xs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.2 (args_tcv hs)

/-- The value `v` is a function value of the type `T` of function values: a closure whose
parameters have the types of those of `T`, up to their refinements and to what their type
parameters stand for, that, applied to values of the types of its
parameters, as `OfTy` types them without their refinements, has values of the type of its
result, as `OfTy` types them without its refinements; and where the arguments are of the types
of the parameters as Inox types them (`have_types`, `params_have_types`), refinements included,
the results are of the type of the result as Inox types them (`has_type`), refinements included,
those nested in it too, where those of a dependent type of function values have the parameters
bound to the arguments. -/
def FunTypedE (O : Oracle) (R : InputRead) (E : List Binding) (T : Ty) (v : Value) : Prop :=
  admitted O R.program T v = true ∧
  match T with
  | .FunctionType Ts U => (∃ ps b e, v = .ClosureV ps b e ∧
      erase_all (O.resolve_all (env_types e) (param_types ps)) =
        erase_all (O.resolve_all (env_types (Env.Env [] E)) Ts)) ∧
    ∀ xs, List.Forall₂ (ArgOf O R) xs Ts → ResAll O R.program v xs fun r =>
        OfTy R.ctors R.sorts (baseTy U) r ∧
          (O.have_types R.program (Env.Env [] E) xs Ts = true →
            O.has_type R.program (Env.Env [] E) r U = true)
  | .PiType ps U => (∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (O.resolve_all (env_types e) (param_types qs)) =
        erase_params (O.resolve_params (env_types (Env.Env [] E)) ps)) ∧
    ∀ xs, List.Forall₂ (ArgOf O R) xs (param_types ps) → ResAll O R.program v xs fun r =>
        OfTy R.ctors R.sorts (baseTy U) r ∧
          (O.params_have_types R.program (Env.Env [] E) xs ps = true →
            ∃ bs, bind_all (param_ids ps) xs = .Ok bs ∧
              O.has_type R.program (Env.Env [] (append_env bs E)) r U = true)
  | _ => False

/-- `FunTypedE` in the environment without variables. -/
abbrev FunTyped (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop := FunTypedE O R [] T v

/-- The variables that the lambda `ps b` captures are those of `Γ`, and `vs` gives them integers
where `Γ` gives them the type of integers, and function values that Inox types at their types
otherwise. -/
def CapsTyped (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (ps : List Param) (b : Expr)
    (vs : List Binding) : Prop :=
  ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, (x, T) ∈ Γ ∧ lookup_var vs x = .Ok w ∧
    ((T = .IntegerType ∧ ∃ i, w = .IntV i) ∨
      ((∃ As B, T = .FunctionType As B) ∧ ∀ E, O.has_type P (.Env [] E) w (erase T) = true))

/-- The variables that the lambda `ps b` captures have types in the context `ctx` of the lambda
(`ctx_type`), the types of their binders in its scope, and `vs` gives them integers where `ctx`
gives them a type whose erasure is that of integers, and function values that Inox types at the
erasure of their type, in every environment, where it is a type of functions. -/
def CapsTypedAt (O : Oracle) (P : Program) (ctx : List Param) (ps : List Param) (b : Expr)
    (vs : List Binding) : Prop :=
  ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, ctx_type ctx x = some T ∧
    lookup_var vs x = .Ok w ∧
    ((erase T = .IntegerType ∧ ∃ i, w = .IntV i) ∨
      ((∃ As B, erase T = .FunctionType As B) ∧ ∀ E, O.has_type P (.Env [] E) w (erase T) = true))

/-- The captured values of a lambda that `CapsTyped` types in `Γ` have the types of `ctx` where
`ctx` gives each variable of `Γ` that the lambda captures a type of the same erasure. -/
theorem capsTypedAt_of {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {ctx ps : List Param}
    {b : Expr} {vs : List Binding} (hc : CapsTyped O P Γ ps b vs)
    (hag : ∀ x T, (x, T) ∈ Γ → occurs_free x (.Lambda ps b) = true →
      ∃ T', ctx_type ctx x = some T' ∧ erase T' = erase T) : CapsTypedAt O P ctx ps b vs := by
  intro x hx
  obtain ⟨T, w, hT, hw, h⟩ := hc x hx
  obtain ⟨T', hT', he⟩ := hag x T hT hx
  refine ⟨T', w, hT', hw, ?_⟩
  rw [he]
  rcases h with ⟨rfl, h⟩ | ⟨⟨As, B, rfl⟩, h⟩
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨⟨_, _, rfl⟩, h⟩

/-- A lambda that captures nothing captures values of the types of any context. -/
theorem capsTypedAt_closed {O : Oracle} {P : Program} {ctx ps : List Param} {b : Expr}
    {vs : List Binding} (h : ∀ x, occurs_free x (.Lambda ps b) = false) :
    CapsTypedAt O P ctx ps b vs :=
  fun x hx => absurd hx (by rw [h x]; simp)

/-- The value `v` is a function value of the type `T` of function values without its refinements: a
closure whose body type checks and that captures such values of their types, at any depth (`TCV`).
Its values on arguments of the types of its parameters are of the type of its result
(`funPlain_res`). -/
def FunPlain (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  isArrow T = true ∧ TCV O R.program (erase T) v

/-- Types of function values with the same erasure have the same function values. -/
theorem funPlain_erase {O : Oracle} {R : InputRead} {T T' : Ty} {v : Value}
    (h : FunPlain O R T v) (hT : isArrow T' = true) (he : erase T' = erase T) :
    FunPlain O R T' v := ⟨hT, he ▸ h.2⟩

/-- A function value that the semantics admits at its type. -/
theorem funPlain_of_admitted {O : Oracle} (hO : O.SoundRest) {R : InputRead}
    [KeepsAdmitted O R.program] {T : Ty} {v : Value}
    (hT : isArrow T = true)
    (h : admitted O R.program T v = true) : FunPlain O R T v :=
  ⟨hT, AdmitsCaptured.tcv (A := .admitted O R.program) hO h⟩

/-- A function value is a closure. -/
theorem funPlain_closure {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : FunPlain O R T v) : ∃ ps b e, v = .ClosureV ps b e := by
  obtain ⟨hT, h⟩ := h
  cases T <;> simp [isArrow] at hT <;> simp only [erase] at h <;> exact tcv_closure h

/-- The values of a function value on arguments of the types of its parameters are of the type of
its result. -/
theorem funPlain_res {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    {Ts : List Ty} {U : Ty} {v : Value}
    (h : FunPlain O R (.FunctionType Ts U) v) {xs : List Value}
    (hx : List.Forall₂ (ArgOf O R) xs Ts) : ResAll O R.program v xs fun r =>
      OfTy R.ctors R.sorts (baseTy U) r ∧ TCV O R.program (erase U) r := fun qa hqa n r hr => by
  have hr' := resAll_tcv hO (by simpa only [erase] using h.2) (args_tcv hx) qa hqa n r hr
  exact ⟨ofTy_of_tcv (P := R.program) (T := baseTy U) (by rw [← erase_baseTy]; exact hr'), hr'⟩

/-- `funPlain_res` at a dependent type of function values. -/
theorem funPlain_res_pi {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    {ps : List Param} {U : Ty}
    {v : Value} (h : FunPlain O R (.PiType ps U) v) {xs : List Value}
    (hx : List.Forall₂ (ArgOf O R) xs (param_types ps)) : ResAll O R.program v xs fun r =>
      OfTy R.ctors R.sorts (baseTy U) r ∧ TCV O R.program (erase U) r :=
  funPlain_res hO (Ts := param_types ps)
    ⟨rfl, by have := h.2; simp only [erase, erase_params_types] at this ⊢; exact this⟩ hx

/-- A value that Inox gives a type gives it the type without its refinements. -/
theorem has_type_base {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {env : Env} {r : Value} :
    ∀ U, O.has_type P env r U = true → O.has_type P env r (baseTy U) = true
  | .RefinementType _ B _, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact has_type_base hO hTW B h.1
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => h

/-- The integers or the Booleans that Inox gives a type of them are of it for `OfTy`. -/
theorem ofTy_intOrBool {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {r : Value} :
    ∀ U, intOrBool (baseTy U) = true → O.has_type P env r U = true → OfTy cs ss (baseTy U) r
  | .RefinementType _ B _, hb, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact ofTy_intOrBool hO hTW B hb h.1
  | .IntegerType, _, h => by (rw [(hTW.so hO).has_type] at h <;> try twf); cases r <;> simp at h; exact .int _
  | .BooleanType, _, h => by (rw [(hTW.so hO).has_type] at h <;> try twf); cases r <;> simp at h; exact .bool _
  | .UnitType, hb, _ | .CharType, hb, _ | .RealType, hb, _
  | .StringType, hb, _ | .BVType _ _, hb, _ | .FPType _ _, hb, _ | .RoundingModeType, hb, _
  | .TypeParameter _, hb, _ | .TupleType _, hb, _ | .SetType _, hb, _ | .BagType _, hb, _
  | .MapType _ _, hb, _ | .FunctionType _ _, hb, _ | .ADTType _ _, hb, _ | .PropType, hb, _
  | .PiType _ _, hb, _ | .SigmaType _ _, hb, _ => by simp [baseTy, intOrBool] at hb

/-- The typing of values at integer and Boolean types is determined, true or false. -/
theorem det_has_type_ib_any {O : Oracle} {P : Program} {env : Env} {T : Ty}
    (hT : intOrBool T = true) (v : Value) : ∃ β, O.Det (.has_type P env v T) β := by
  cases T <;> simp [intOrBool] at hT <;> exact ⟨_, Oracle.Det.leaf fun _ _ => rfl⟩

theorem det_have_types_ib_any {O : Oracle} {P : Program} {env : Env} :
    ∀ (vs : List Value) {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
      ∃ β, O.Det (.have_types P env vs Ts) β
  | [], [], _ => ⟨_, Oracle.Det.have_types_nil⟩
  | [], _ :: _, _ => ⟨_, Oracle.Det.leaf fun _ _ => rfl⟩
  | _ :: _, [], _ => ⟨_, Oracle.Det.leaf fun _ _ => rfl⟩
  | v :: vs, T :: Ts, hT => by
    obtain ⟨b1, h1⟩ := det_has_type_ib_any (P := P) (env := env) (O := O) (hT T List.mem_cons_self) v
    obtain ⟨b2, h2⟩ := det_have_types_ib_any (P := P) (env := env) (O := O) vs
      fun U hU => hT U (List.mem_cons_of_mem _ hU)
    exact ⟨b1 && b2, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2]⟩

/-- The typing of a value of the integers or the Booleans is the same in any program and any
environment. -/
theorem det_has_type_ib_two {O : Oracle} {P Q : Program} {env env' : Env} {T : Ty}
    (hT : intOrBool T = true) (v : Value) :
    ∃ β, O.Det (.has_type P env v T) β ∧ O.Det (.has_type Q env' v T) β := by
  cases T <;> simp [intOrBool] at hT <;>
    exact ⟨_, Oracle.Det.leaf fun _ _ => rfl, Oracle.Det.leaf fun _ _ => rfl⟩

theorem det_have_types_ib_two {O : Oracle} {P Q : Program} {env env' : Env} :
    ∀ (vs : List Value) {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
      ∃ β, O.Det (.have_types P env vs Ts) β ∧ O.Det (.have_types Q env' vs Ts) β
  | [], [], _ => ⟨_, Oracle.Det.have_types_nil, Oracle.Det.have_types_nil⟩
  | [], _ :: _, _ => ⟨_, Oracle.Det.leaf fun _ _ => rfl, Oracle.Det.leaf fun _ _ => rfl⟩
  | _ :: _, [], _ => ⟨_, Oracle.Det.leaf fun _ _ => rfl, Oracle.Det.leaf fun _ _ => rfl⟩
  | v :: vs, T :: Ts, hT => by
    obtain ⟨b1, h1, h1'⟩ := det_has_type_ib_two (O := O) (P := P) (Q := Q) (env := env)
      (env' := env') (hT T List.mem_cons_self) v
    obtain ⟨b2, h2, h2'⟩ := det_have_types_ib_two (O := O) (P := P) (Q := Q) (env := env)
      (env' := env') vs fun U hU => hT U (List.mem_cons_of_mem _ hU)
    exact ⟨b1 && b2, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2], Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1', hqa _ _ h2']⟩

theorem funTyped_funPlain {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] {T : Ty} {v : Value}
    {E : List Binding} (h : FunTypedE O R E T v) : FunPlain O R T v := by
  refine funPlain_of_admitted hO.toSoundRest ?_ h.1
  have h := h.2
  split at h
  · rfl
  · rfl
  · exact h.elim

/-- A function value that Inox gives a type of function values, in an environment without types. -/
theorem funPlain_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.Answered) {vars : List Binding} {T : Ty} {v : Value} (hT : isArrow T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) : FunPlain O R T v := by
  refine funPlain_of_admitted hO.toSoundRest hT ?_
  cases T <;> simp [isArrow] at hT
  all_goals
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true] at h
      have ha := h.2.2
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO] at ha
      exact ha
    | _ => simp at h

theorem isArrow_of {T : Ty} (h : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W) :
    isArrow T = true := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- A function value that Inox gives a type of function values is one of each type of function
values of the same erasure. -/
theorem funPlain_at {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.Answered)
    {vars : List Binding} {T T' : Ty} {v : Value} (hT : isArrow T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) (hT' : isArrow T' = true)
    (he : erase T' = erase T) : FunPlain O R T' v :=
  funPlain_erase (funPlain_of_has_type hO hTW hT h) hT' he

/-- The refinements of a type that Inox gives a value hold of it. -/
theorem refHolds_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered) {env : Env}
    {r : Value} : ∀ U, O.has_type R.program env r U = true → RefHolds O R env U r
  | .RefinementType y B p, h => by
    have h0 := h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact ⟨⟨hTW.wf_refinement_holds hO h0, h.2⟩, refHolds_of_has_type hO hTW B h.1⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .ADTType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp [RefHolds]

/-- The closure that the interpretation of an uninterpreted function of the type `T`, of the
parameters `ps` and the body `b`, is: its calls evaluate `b` where `ps` are the arguments. Its parameters
are annotated without refinements, which the typing of closures doesn't read. -/
def interpClosure (T : Ty) (ps : List Id) (b : Expr) : Value :=
  let Ts := match T with
    | .FunctionType Ts _ => Ts
    | .PiType qs _ => param_types qs
    | _ => []
  .ClosureV (interpParams ps (erase_all Ts)) b (.Env [] [])

theorem lookup_interpretation_some : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {ps : List Id} {pts : List Ty} {r : Ty} {b : Expr},
      Interpretation.Interpretation f tps ps pts r b ∈ is → ∃ i, lookup_interpretation is f tps = .Ok i
  | [], _, _, _, _, _, _, h => by cases h
  | .Interpretation g us ps' pts' r' b' :: is, f, tps, ps, pts, r, b, h => by
    rw [lookup_interpretation]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Interpretation.Interpretation.injEq] at h
        exact absurd ⟨h.1, h.2.1⟩ hne
      · exact lookup_interpretation_some h

/-- The interpretation that `lookup_interpretation` finds is in the list, of its name and its
type arguments. -/
theorem lookup_interpretation_mem : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {i : Interpretation}, lookup_interpretation is f tps = .Ok i →
      i ∈ is ∧ ∃ ps pts r b, i = .Interpretation f tps ps pts r b
  | [], _, _, _, h => by simp [lookup_interpretation] at h
  | .Interpretation g us ps pts r b :: is, f, tps, i, h => by
    rw [lookup_interpretation] at h
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact ⟨List.mem_cons_self, ps, pts, r, b, rfl⟩
    · obtain ⟨hm, hi⟩ := lookup_interpretation_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hi⟩

/-- An application of the closure of an interpretation is its call. -/
theorem fapply_interp {O : Oracle} {P : Program} {fuel : Int} {T : Ty} {ps : List Id}
    {b : Expr} {vs : List Value} {bs : List Binding} (hpos : ¬ fuel ≤ 0)
    (hbs : bind_all ps vs = .Ok bs) :
    fapply noGraph O P fuel (interpClosure T ps b) vs =
      feval noGraph O P (fuel - 1) (.Env [] bs) b := by
  simp only [interpClosure]
  rw [fapplyA_closure]
  simp only [hpos, dite_false, param_ids_interpParams, hbs, append_env_nil]

/-- The predicates that `pevalE` evaluates: comparisons of integers, negations and literals. -/
def pShape : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ | .Variable _ => true
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b => pShape a && pShape b
  | .Not a => pShape a
  | _ => false

/-- The variables of a predicate of `pShape`. -/
def pVars : Expr → List Id
  | .Variable x => [x]
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b => pVars a ++ pVars b
  | .Not a => pVars a
  | _ => []

/-- Where the variables of a predicate of `pShape` are integers or Booleans in the environment
that `ρ` gives, it has the value that `pevalE` gives it. -/
theorem eval_pevalVB {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)} :
    ∀ p, pShape p = true →
      (∀ x ∈ pVars p, ∀ w, lookup_var (env_vars env) x = .Ok w →
        ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b)) →
      ∀ v, eval O P true fuel env p = .Ok v →
      pevalE ρ p = some v ∧ ∀ w, v = w → (∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b := by
  intro p
  induction hn : sizeOf p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  cases p with
  | IntegerLiteral i =>
    intro _ hρ v hv
    simp only [eval, Result.Ok.injEq] at hv; subst hv
    exact ⟨rfl, fun w hw => .inl ⟨i, hw.symm⟩⟩
  | BooleanLiteral b =>
    intro _ hρ v hv
    simp only [eval, Result.Ok.injEq] at hv; subst hv
    exact ⟨rfl, fun w hw => .inr ⟨b, hw.symm⟩⟩
  | Variable x =>
    intro _ hρ v hv
    simp only [eval] at hv
    obtain ⟨h1, ⟨i, rfl⟩ | ⟨b, rfl⟩⟩ := hρ x (by simp [pVars]) v hv
    · exact ⟨h1, fun w hw => .inl ⟨i, hw.symm⟩⟩
    · exact ⟨h1, fun w hw => .inr ⟨b, hw.symm⟩⟩
  | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    intro hs hρ v hv
    have iha := ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl
    have ihb := ih _ (by subst hn; simp) b rfl
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [eval] at hv
    split at hv
    · next va hva =>
      split at hv
      · next vb hvb =>
        obtain ⟨ea, ta⟩ := iha hs.1 (fun x hx => hρ x (by simp [pVars, hx])) va hva
        obtain ⟨eb, tb⟩ := ihb hs.2 (fun x hx => hρ x (by simp [pVars, hx])) vb hvb
        rcases ta va rfl with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases tb vb rfl with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          simp [arith_lt, arith_le] at hv; subst hv;
          exact ⟨by simp [pevalE, ea, eb], fun w hw => .inr ⟨_, hw.symm⟩⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | Not a =>
    intro hs hρ v hv
    have iha := ih _ (by subst hn; simp) a rfl
    simp only [pShape] at hs
    simp only [eval, eval_bool] at hv
    split at hv
    · next ba hba =>
      split at hba
      · next va hva =>
        obtain ⟨ea, -⟩ := iha hs (fun x hx => hρ x (by simp [pVars, hx])) va hva
        split at hba
        · next b =>
          cases hba
          simp only [Result.Ok.injEq] at hv
          subst hv
          exact ⟨by simp [pevalE, ea], fun w hw => .inr ⟨_, hw.symm⟩⟩
        · cases hba
      · cases hba
      · cases hba
    · cases hv
    · cases hv
  | _ => intro hs; simp [pShape] at hs

/-- Where the variables of a predicate of `pShape` are integers in the environment that `ρ`
gives, it has the value that `pevalE` gives it. -/
theorem eval_pevalV {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)}
    (p : Expr) (hp : pShape p = true)
    (hρ : ∀ x ∈ pVars p, ∀ w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ∃ i, w = .IntV i) (v : Value) (hv : eval O P true fuel env p = .Ok v) :
    pevalE ρ p = some v ∧ ∀ w, v = w → (∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b :=
  eval_pevalVB p hp (fun x hx w hw => let h := hρ x hx w hw; ⟨h.1, .inl h.2⟩) v hv

/-- A predicate of `pShape` that holds partially evaluates to `true`, where its variables are
integers or Booleans. -/
theorem eval_pevalVB_holds {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ρ : List (Id × Value)} (p : Expr) (hp : pShape p = true)
    (hρ : ∀ x ∈ pVars p, ∀ w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b))
    {w : Value} (hev : eval O P true fuel env p = .Ok w)
    (hw : value_holds O P w = true) : pevalE ρ p = some (.BoolV true) := by
  have h := eval_pevalVB p hp hρ _ hev
  obtain rfl : w = .BoolV true := holds_true (fun a b hab => by
    rcases h.2 _ hab with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h') hw
  exact h.1

mutual
/-- The sort of a predicate that `pevalE` evaluates wherever its variables have values of their
sorts `σ`: `some true` for Booleans, `some false` for integers. It is of literals, variables,
comparisons, arithmetic, equalities of values of one sort, negations, implications,
conjunctions, disjunctions and conditionals. -/
def qSort (σ : Id → Option Bool) : Expr → Option Bool
  | .IntegerLiteral _ => some false
  | .BooleanLiteral _ => some true
  | .Variable x => σ x
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    if qSort σ a == some false && qSort σ b == some false then some true else none
  | .Plus a b | .Minus a b | .Times a b =>
    if qSort σ a == some false && qSort σ b == some false then some false else none
  | .Not a => if qSort σ a == some true then some true else none
  | .Implies a b => if qSort σ a == some true && qSort σ b == some true then some true else none
  | .Equals a b => match qSort σ a with
    | some s => if qSort σ b == some s then some true else none
    | none => none
  | .And es => if qSorts σ es then some true else none
  | .Or es => if qSorts σ es then some true else none
  | .IfExpr c a b => if qSort σ c == some true then
      match qSort σ a with
      | some s => if qSort σ b == some s then some s else none
      | none => none
    else none
  | _ => none

/-- Each of the predicates `es` is of Booleans (`qSort`). -/
def qSorts (σ : Id → Option Bool) : List Expr → Bool
  | [] => true
  | e :: es => qSort σ e == some true && qSorts σ es
end

/-- A value of the sort `s`: a Boolean where `s`, an integer otherwise. -/
def SortV : Bool → Value → Prop
  | true, v => ∃ b, v = .BoolV b
  | false, v => ∃ i, v = .IntV i

section
variable {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)}
  {σ : Id → Option Bool}

mutual
/-- Where the variables of sorts `σ` have values of their sorts in `ρ` and in the environment,
a predicate of a sort (`qSort`) has a value of that sort, the value that `pevalE` gives it. -/
theorem qSort_eval (hO : O.Sound)
    (hσ : ∀ x s, σ x = some s → ∃ w, ρ.lookup x = some w ∧ SortV s w ∧
      lookup_var (env_vars env) x = .Ok w) :
    ∀ (e : Expr) (s : Bool), qSort σ e = some s →
      ∃ v, pevalE ρ e = some v ∧ SortV s v ∧ eval O P true fuel env e = .Ok v
  | e, s, h => by
    cases e
    case IntegerLiteral i =>
      simp only [qSort, Option.some.injEq] at h; subst h
      exact ⟨_, by simp [pevalE], ⟨i, rfl⟩, by rw [eval]⟩
    case BooleanLiteral b =>
      simp only [qSort, Option.some.injEq] at h; subst h
      exact ⟨_, by simp [pevalE], ⟨b, rfl⟩, by rw [eval]⟩
    case Variable x =>
      simp only [qSort] at h
      obtain ⟨w, h1, h2, h3⟩ := hσ x s h
      exact ⟨w, by simp [pevalE, h1], h2, by rw [eval]; exact h3⟩
    case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
      simp only [qSort] at h
      split at h
      · next hab =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨va, pa, ⟨m, rfl⟩, ea⟩ := qSort_eval hO hσ a false hab.1
        obtain ⟨vb, pb, ⟨k, rfl⟩, eb⟩ := qSort_eval hO hσ b false hab.2
        exact ⟨_, by simp only [pevalE, pa, pb] ; rfl, ⟨_, rfl⟩,
          by rw [eval, ea, eb]; simp [arith_lt, arith_le]⟩
      · cases h
    case Plus a b | Minus a b | Times a b =>
      simp only [qSort] at h
      split at h
      · next hab =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨va, pa, ⟨m, rfl⟩, ea⟩ := qSort_eval hO hσ a false hab.1
        obtain ⟨vb, pb, ⟨k, rfl⟩, eb⟩ := qSort_eval hO hσ b false hab.2
        exact ⟨_, by simp only [pevalE, pa, pb] ; rfl, ⟨_, rfl⟩,
          by rw [eval, ea, eb]; simp [arith_plus, arith_minus, arith_times]⟩
      · cases h
    case Not a =>
      simp only [qSort] at h
      split at h
      · next ha =>
        simp only [beq_iff_eq] at ha
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨va, pa, ⟨c, rfl⟩, ea⟩ := qSort_eval hO hσ a true ha
        exact ⟨_, by simp only [pevalE, pa] ; rfl, ⟨_, rfl⟩, by rw [eval, Semantics.eval_bool, ea]⟩
      · cases h
    case Implies a b =>
      simp only [qSort] at h
      split at h
      · next hab =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨va, pa, ⟨c, rfl⟩, ea⟩ := qSort_eval hO hσ a true hab.1
        obtain ⟨vb, pb, ⟨d, rfl⟩, eb⟩ := qSort_eval hO hσ b true hab.2
        refine ⟨_, by simp only [pevalE, pa, pb] ; rfl, ⟨_, rfl⟩, ?_⟩
        rw [eval, Semantics.eval_bool, Semantics.eval_bool, ea, eb]
        cases c <;> simp
      · cases h
    case Equals a b =>
      simp only [qSort] at h
      split at h
      · next t ht =>
        split at h
        · next hb =>
          simp only [beq_iff_eq] at hb
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨va, pa, sa, ea⟩ := qSort_eval hO hσ a t ht
          obtain ⟨vb, pb, sb, eb⟩ := qSort_eval hO hσ b t hb
          cases t
          · obtain ⟨m, rfl⟩ := sa
            obtain ⟨k, rfl⟩ := sb
            exact ⟨_, by simp only [pevalE, pa, pb] ; rfl, ⟨_, rfl⟩, by rw [eval, ea, eb]; simp [hO.value_eq]⟩
          · obtain ⟨m, rfl⟩ := sa
            obtain ⟨k, rfl⟩ := sb
            refine ⟨_, by simp only [pevalE, pa, pb] ; rfl, ⟨_, rfl⟩, ?_⟩
            rw [eval, ea, eb]
            cases m <;> cases k <;> simp [hO.value_eq]
        · cases h
      · cases h
    case And es =>
      simp only [qSort] at h
      split at h
      · next hes =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨c, pc, ec⟩ := qSorts_evalAnd hO hσ es hes
        exact ⟨_, by simp [pevalE, pc], ⟨c, rfl⟩, by rw [eval]; exact ec⟩
      · cases h
    case Or es =>
      simp only [qSort] at h
      split at h
      · next hes =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨c, pc, ec⟩ := qSorts_evalOr hO hσ es hes
        exact ⟨_, by simp [pevalE, pc], ⟨c, rfl⟩, by rw [eval]; exact ec⟩
      · cases h
    case IfExpr c a b =>
      simp only [qSort] at h
      split at h
      · next hc =>
        simp only [beq_iff_eq] at hc
        split at h
        · next t ht =>
          split at h
          · next hb =>
            simp only [beq_iff_eq] at hb
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨vc, pc, ⟨d, rfl⟩, ec⟩ := qSort_eval hO hσ c true hc
            obtain ⟨va, pa, sa, ea⟩ := qSort_eval hO hσ a t ht
            obtain ⟨vb, pb, sb, eb⟩ := qSort_eval hO hσ b t hb
            cases d
            · exact ⟨vb, by simp [pevalE, pc, pb], sb,
                by rw [eval, Semantics.eval_bool, ec]; simpa using eb⟩
            · exact ⟨va, by simp [pevalE, pc, pa], sa,
                by rw [eval, Semantics.eval_bool, ec]; simpa using ea⟩
          · cases h
        · cases h
      · cases h
    all_goals simp [qSort] at h

/-- `qSort_eval` of conjunctions. -/
theorem qSorts_evalAnd (hO : O.Sound)
    (hσ : ∀ x s, σ x = some s → ∃ w, ρ.lookup x = some w ∧ SortV s w ∧
      lookup_var (env_vars env) x = .Ok w) :
    ∀ (es : List Expr), qSorts σ es = true →
      ∃ c, pevalAnd ρ es = some (.BoolV c) ∧ eval_and O P true fuel env es = .Ok (.BoolV c)
  | [], _ => ⟨true, by simp [pevalAnd], by rw [eval_and]⟩
  | e :: es, h => by
    simp only [qSorts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨va, pa, ⟨c, rfl⟩, ea⟩ := qSort_eval hO hσ e true h.1
    obtain ⟨d, pd, ed⟩ := qSorts_evalAnd hO hσ es h.2
    refine ⟨c && d, by simp [pevalAnd, pa, pd], ?_⟩
    rw [eval_and, Semantics.eval_bool, ea]
    cases c
    · simp
    · simpa using ed

/-- `qSort_eval` of disjunctions. -/
theorem qSorts_evalOr (hO : O.Sound)
    (hσ : ∀ x s, σ x = some s → ∃ w, ρ.lookup x = some w ∧ SortV s w ∧
      lookup_var (env_vars env) x = .Ok w) :
    ∀ (es : List Expr), qSorts σ es = true →
      ∃ c, pevalOr ρ es = some (.BoolV c) ∧ eval_or O P true fuel env es = .Ok (.BoolV c)
  | [], _ => ⟨false, by simp [pevalOr], by rw [eval_or]⟩
  | e :: es, h => by
    simp only [qSorts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨va, pa, ⟨c, rfl⟩, ea⟩ := qSort_eval hO hσ e true h.1
    obtain ⟨d, pd, ed⟩ := qSorts_evalOr hO hσ es h.2
    refine ⟨c || d, by simp [pevalOr, pa, pd], ?_⟩
    rw [eval_or, Semantics.eval_bool, ea]
    cases c
    · simpa using ed
    · simp
end

end

/-- The types of the parameters of a type of function values. -/
def paramTys : Ty → List Ty
  | .FunctionType Ts _ => Ts
  | .PiType ps _ => param_types ps
  | _ => []

/-- The type `T` of function values where the type parameters of `σ` are their types, also in its
refinements and dependent types and in the expressions these contain (`dsubst`), so that a predicate
of the type quantifies over the values of the types of `σ`. -/
def tyAt (σ : List (Id × Ty)) (T : Ty) : Ty := Inox.TypeSubst.dsubst (fun a => σ.lookup a) T

theorem tyAt_nil (T : Ty) : tyAt [] T = T := Inox.TypeSubst.dsubst_noS T

mutual
/-- Without its refinements, a type where the type parameters are replaced everywhere is the type
where they are replaced outside of the expressions of its refinements. -/
theorem erase_dsubst (σ : List (Id × Ty)) : ∀ T : Ty,
    erase (Inox.TypeSubst.dsubst (fun a => σ.lookup a) T) = erase (Inox.Simplified.substTy σ T)
  | .TypeParameter a => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy]
    cases σ.lookup a <;> rfl
  | .TupleType Ts => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_all_dsubsts σ Ts]
  | .SetType u => by simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_dsubst σ u]
  | .BagType u => by simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_dsubst σ u]
  | .MapType u w => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_dsubst σ u, erase_dsubst σ w]
  | .FunctionType Ts u => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_all_dsubsts σ Ts,
      erase_dsubst σ u]
  | .ADTType s Ts => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_all_dsubsts σ Ts]
  | .RefinementType x b p => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_dsubst σ b]
  | .PiType ps u => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_params_psubst σ ps,
      erase_dsubst σ u]
  | .SigmaType ps u => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy, erase, erase_params_psubst σ ps,
      erase_dsubst σ u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by
    simp only [Inox.TypeSubst.dsubst, Inox.Simplified.substTy]
theorem erase_all_dsubsts (σ : List (Id × Ty)) : ∀ Ts : List Ty,
    erase_all (Inox.TypeSubst.dsubsts (fun a => σ.lookup a) Ts) =
      erase_all (Inox.Simplified.substTys σ Ts)
  | [] => by simp only [Inox.TypeSubst.dsubsts, Inox.Simplified.substTys]
  | T :: Ts => by
    simp only [Inox.TypeSubst.dsubsts, Inox.Simplified.substTys, erase_all, erase_dsubst σ T,
      erase_all_dsubsts σ Ts]
theorem erase_params_psubst (σ : List (Id × Ty)) : ∀ ps : List Param,
    erase_params (Inox.TypeSubst.psubst (fun a => σ.lookup a) ps) =
      erase_params (Inox.Simplified.substPs σ ps)
  | [] => by simp only [Inox.TypeSubst.psubst, Inox.Simplified.substPs]
  | .Param x T :: ps => by
    simp only [Inox.TypeSubst.psubst, Inox.Simplified.substPs, erase_params, erase_dsubst σ T,
      erase_params_psubst σ ps]
end

/-- Without its refinements, the type at type arguments is that of `Simplified.substTy`. -/
theorem erase_tyAt (σ : List (Id × Ty)) (T : Ty) :
    erase (tyAt σ T) = erase (Inox.Simplified.substTy σ T) := erase_dsubst σ T

/-- The result `r` of a function value of the type `T` at the arguments `xs` is of the type of its
result, refinements included, where the parameters of a dependent type are bound to the arguments. -/
def ResultAt (O : Oracle) (R : InputRead) (T : Ty) (xs : List Value) (r : Value) : Prop :=
  match T with
  | .FunctionType _ U => O.has_type R.program (.Env [] []) r U = true
  | .PiType ps U => ∀ bs, bind_all (param_ids ps) xs = .Ok bs →
      O.has_type R.program (.Env [] (append_env bs [])) r U = true
  | _ => True

/-- The results of the function value `v` of the type `T` are of the type of its result, refinements
included, at all arguments of the types of its parameters without their refinements. -/
def ResultsRefined (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  ∀ xs, List.Forall₂ (ArgOf O R) xs (paramTys T) → ∀ n r,
    apply O R.program true n v xs = .Ok r → ResultAt O R T xs r

/-- The contracts of the functions of the input hold: at arguments of the types of the parameters,
refinements included, so where the precondition holds, a value of the body, before the check of the
result, is of the type of the result, refinements included. So the precondition implies the
postcondition, which the front-end checks for each function on its own, and the solver assumes of
the calls. This is at the type arguments `R.contractArgs`, which are all of them for an input.

Under partial functions, the function may diverge or get stuck at such arguments. Under total ones,
as under `--assume-checked`, the body has a value there, where the precondition holds, which is then a
refinement of the last parameter.

This is what the closure of the body, of the type of the function, gives of these arguments
(`contractsHold_of_typed`): its typing also asks for its results at the arguments of the types
without refinements, and for its congruence, which no use of the contracts needs. -/
def InputRead.ContractsHold (O : Oracle) (R : InputRead) : Prop :=
  ∀ c ∈ R.contracts, ∀ θ, c.tparams.length = θ.length → R.contractArgs θ = true →
    ∀ vs bs, ParamsTyped O R.program (.Env (bind_types c.tparams θ []) []) vs c.ps →
      bind_all (param_ids c.ps) vs = .Ok bs →
      (∀ n r, eval O R.program true n (.Env (bind_types c.tparams θ []) bs) c.body = .Ok r →
        O.has_type R.program (.Env (bind_types c.tparams θ []) bs) r c.U = true) ∧
      (R.total = true →
        ∃ n r, eval O R.program true n (.Env (bind_types c.tparams θ []) bs) c.body = .Ok r)

/-- `InputRead.InterpsTyped`, where the results of the interpretations of the functions of `ok` are refined at all
arguments. -/
def InputRead.InterpsTypedAt (O : Oracle) (R : InputRead) (ok : Id → Prop) : Prop :=
  R.ContractsHold O ∧ (∀ f T, (f, [], T) ∈ R.unintTys →
      ∃ ps pts r b, Interpretation.Interpretation f [] ps pts r b ∈ R.interps) ∧
  ∀ f tparams T, (f, tparams, T) ∈ R.unintTys → ∀ tps ps pts r b,
    Interpretation.Interpretation f tps ps pts r b ∈ R.interps → tparams.length = tps.length →
      let T' := tyAt (tparams.zip tps) T
      FunTyped O R T' (interpClosure T' ps b) ∧
        O.has_type R.program (.Env [] []) (interpClosure T' ps b) T' = true ∧
        (ok f → ResultsRefined O R T' (interpClosure T' ps b))

/-- The interpretations of the uninterpreted functions that the definitions call are function
values of their types, at the type arguments of the interpretation: their results are of the
type of the result, refinements included, as those of the variables of function values are,
where they have results; those without type parameters have interpretations.

Under total functions, their results are of the type of the result also where the arguments don't
have the refinements of the parameters (`ResultsRefined`): Logos assumes this of every call, whose
arguments the encoding doesn't guard in that mode. Where the front-end has checked every call, this
loses nothing: what an interpretation does outside the domain of its function changes no evaluation,
and it may have no result there. So are those of the functions that the input says check the
refinements of their results (`InputRead.refinedAt`), whatever the functions.

The contracts of the functions of the input hold too (`ContractsHold`). -/
def InputRead.InterpsTyped (O : Oracle) (R : InputRead) : Prop :=
  R.InterpsTypedAt O (fun f => R.refinedAt f = true)

/-- A value of a type without its refinements is one of the type. -/
theorem ofTy_of_base {cs : List Constructor} {ss : List ADTSort} {x : Value} :
    ∀ T : Ty, OfTy cs ss (baseTy T) x → OfTy cs ss T x
  | .RefinementType _ B _, h => .refine (ofTy_of_base B h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => h

theorem isFnTy_baseTy : ∀ U, isFnTy (baseTy U) = isFnTy U
  | .RefinementType _ B _ => by simp only [baseTy, isFnTy]; exact isFnTy_baseTy B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [baseTy]

/-- The type of function values without its refinements and dependencies, at any nesting
(`erase`), so that function values among the parameters and the results are of types of functions
too. The other types are kept: their values are typed with their refinements. -/
def plainTy : Ty → Ty
  | .FunctionType Ts U => .FunctionType (erase_all Ts) (erase U)
  | .PiType ps U => .FunctionType (erase_params ps) (erase U)
  | T => T

/-- The plain type of a type of function values erases to it. -/
theorem erase_plainTy : ∀ T : Ty, erase (plainTy T) = erase T
  | .FunctionType Ts U => erase_erase (.FunctionType Ts U)
  | .PiType ps U => erase_erase (.PiType ps U)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _ | .RefinementType _ _ _ | .PropType
  | .SigmaType _ _ => rfl

theorem baseTy_baseTy : ∀ U, baseTy (baseTy U) = baseTy U
  | .RefinementType _ B _ => baseTy_baseTy B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [baseTy]

theorem funTyped_plain {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] {T : Ty} {v : Value}
    {E : List Binding} (h : FunTypedE O R E T v) : FunPlain O R (plainTy T) v := by
  have hf := funTyped_funPlain hO h
  refine funPlain_erase hf ?_ (erase_plainTy T)
  have := hf.1
  cases T <;> simp_all [isArrow, plainTy]

theorem param_types_len : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_types, param_types_len ps]

/-- A sort without type parameters and without an invariant. -/
def sortPlain (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ [] none _) => true
  | _ => false

/-- The types of the fields of the datatypes that `OfTy` and Inox type alike: the integers, the
Booleans and the datatypes of `sortPlain`. -/
def fieldPlain (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s [] => sortPlain ss s
  | _ => false

/-- The fields of the constructors of the sorts of `sortPlain` are of `fieldPlain`. -/
def ctorsPlain (cs : List Constructor) (ss : List ADTSort) : Bool :=
  cs.all fun | .Constructor _ s fs => !sortPlain ss s || fs.all fun | .Param _ T => fieldPlain ss T

/-- The sorts of `ss` that stay when those that `bad` names are left out, again and again until it
names none, at most `n` times. -/
def sortsFix (bad : List ADTSort → List Id) : Nat → List ADTSort → List ADTSort
  | 0, ss => ss
  | n + 1, ss =>
    let b := bad ss
    if b.isEmpty then ss else
      sortsFix bad n (ss.filter fun q => match q with | .Sort s _ _ _ => !b.contains s)

theorem sortsFix_nil {bad : List ADTSort → List Id} {ss : List ADTSort} (h : bad ss = []) :
    ∀ n, sortsFix bad n ss = ss
  | 0 => rfl
  | n + 1 => by simp [sortsFix, h]

/-- A sort of a name that is left out is not found. -/
theorem lookup_sort_out {b : List Id} {s : Id} (hb : b.contains s = true) {d : ADTSort} :
    ∀ ss : List ADTSort, lookup_sort (ss.filter fun q => match q with
      | .Sort s _ _ _ => !b.contains s) s ≠ .Ok d
  | [] => by simp [lookup_sort]
  | .Sort s' tps inv eq :: ss => by
    have ih := lookup_sort_out hb (d := d) ss
    by_cases hs : s' = s
    · subst hs
      rw [List.filter_cons_of_neg (by simpa using hb)]; exact ih
    · by_cases hb' : b.contains s' = true
      · rw [List.filter_cons_of_neg (by simpa using hb')]; exact ih
      · rw [List.filter_cons_of_pos (by simpa using hb')]
        simpa [lookup_sort, hs, Ne.symm hs] using ih

theorem lookup_sort_filter {b : List Id} {s : Id} {d : ADTSort} : ∀ {ss : List ADTSort},
    lookup_sort (ss.filter fun q => match q with | .Sort s _ _ _ => !b.contains s) s = .Ok d →
      lookup_sort ss s = .Ok d
  | [], h => h
  | .Sort s' tps inv eq :: ss, h => by
    by_cases hb : b.contains s' = true
    · by_cases hs : s' = s
      · subst hs; exact absurd h (lookup_sort_out hb _)
      · rw [List.filter_cons_of_neg (by simpa using hb)] at h
        simpa [lookup_sort, hs, Ne.symm hs] using lookup_sort_filter h
    · rw [List.filter_cons_of_pos (by simpa using hb)] at h
      by_cases hs : s' = s
      · subst hs; simpa [lookup_sort] using h
      · have : lookup_sort (ss.filter fun q => match q with
            | .Sort s _ _ _ => !b.contains s) s = .Ok d := by simpa [lookup_sort, hs, Ne.symm hs] using h
        simpa [lookup_sort, hs, Ne.symm hs] using lookup_sort_filter this

/-- The sorts of `sortsFix` are found as in the list. -/
theorem lookup_sortsFix {bad : List ADTSort → List Id} {s : Id} {d : ADTSort} :
    ∀ {n : Nat} {ss : List ADTSort}, lookup_sort (sortsFix bad n ss) s = .Ok d →
      lookup_sort ss s = .Ok d
  | 0, _, h => h
  | n + 1, ss, h => by
    simp only [sortsFix] at h
    split at h
    · exact h
    · exact lookup_sort_filter (lookup_sortsFix h)

/-- The sorts of `ss` but for those that `ctorsPlain` fails for, and those with fields of them in
turn: other datatypes of the input, such as one that holds a function value, don't matter to what
the values of these are. -/
def plainSorts (cs : List Constructor) (ss : List ADTSort) : List ADTSort :=
  sortsFix (fun ss => cs.filterMap fun
    | .Constructor _ s fs =>
      if sortPlain ss s && !(fs.all fun | .Param _ T => fieldPlain ss T) then some s else none)
    ss.length ss

theorem plainSorts_eq {cs : List Constructor} {ss : List ADTSort} (h : ctorsPlain cs ss = true) :
    plainSorts cs ss = ss := by
  unfold plainSorts
  apply sortsFix_nil
  refine List.filterMap_eq_nil_iff.mpr fun c hc => ?_
  have := List.all_eq_true.mp h c hc
  cases c with | Constructor _ s fs =>
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h | h <;> simp [h]

/-- A sort without an invariant, of `n` type parameters. -/
def sortPlainG (ss : List ADTSort) (s : Id) (n : Nat) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tps none _) => tps.length == n
  | _ => false

mutual
/-- The types of fields of generic sorts that `OfTy` and Inox type alike, where the type
parameters `tps` of the sort are bound: the integers, the Booleans, the type parameters of
`tps`, and the sorts of `sortPlainG` of type arguments of these in turn. -/
def fieldOk (ss : List ADTSort) (tps : List Id) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .TypeParameter a => decide (a ∈ tps)
  | .ADTType s args => sortPlainG ss s args.length && fieldsOk ss tps args
  | _ => false
def fieldsOk (ss : List ADTSort) (tps : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => fieldOk ss tps T && fieldsOk ss tps Ts
end

/-- The fields of the constructors of the sorts without invariants are of `fieldOk`. -/
def ctorsPlainG (cs : List Constructor) (ss : List ADTSort) : Bool :=
  cs.all fun
    | .Constructor _ s fs =>
      match lookup_sort ss s with
      | .Ok (.Sort _ tps none _) => fs.all fun | .Param _ T => fieldOk ss tps T
      | _ => true

/-- The sorts of `ss` but for those that `ctorsPlainG` fails for, and those with fields of them in
turn, as `plainSorts`. -/
def plainSortsG (cs : List Constructor) (ss : List ADTSort) : List ADTSort :=
  sortsFix (fun ss => cs.filterMap fun
    | .Constructor _ s fs =>
      match lookup_sort ss s with
      | .Ok (.Sort _ tps none _) =>
        if fs.all fun | .Param _ T => fieldOk ss tps T then none else some s
      | _ => none) ss.length ss

mutual
/-- The types of the integers, the Booleans, the type parameters and the sorts of `sortPlainG`:
without type parameters where the environment of types binds none. -/
def groundOk (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ => true
  | .ADTType s args => sortPlainG ss s args.length && groundsOk ss args
  | _ => false
def groundsOk (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => groundOk ss T && groundsOk ss Ts
end

mutual
/-- `T` is, in the environment of types `tenv`, the type `G`, whose type parameters `tenv`
does not bind. -/
inductive GR (ss : List ADTSort) : List TypeBinding → Ty → Ty → Prop where
  | int (tenv : List TypeBinding) : GR ss tenv .IntegerType .IntegerType
  | bool (tenv : List TypeBinding) : GR ss tenv .BooleanType .BooleanType
  | tp {tenv uenv : List TypeBinding} {a b : Id} {u G : Ty}
      (hl : lookup_type tenv a = some (.TypeBinding b u uenv)) (h : GR ss uenv u G) :
      GR ss tenv (.TypeParameter a) G
  | free {tenv : List TypeBinding} {a : Id} (hl : lookup_type tenv a = none) :
      GR ss tenv (.TypeParameter a) (.TypeParameter a)
  | adt {tenv : List TypeBinding} {s : Id} {args Gs : List Ty}
      (hs : sortPlainG ss s args.length = true) (h : GRs ss tenv args Gs) :
      GR ss tenv (.ADTType s args) (.ADTType s Gs)
inductive GRs (ss : List ADTSort) : List TypeBinding → List Ty → List Ty → Prop where
  | nil (tenv : List TypeBinding) : GRs ss tenv [] []
  | cons {tenv : List TypeBinding} {T G : Ty} {Ts Gs : List Ty} (h : GR ss tenv T G)
      (hr : GRs ss tenv Ts Gs) : GRs ss tenv (T :: Ts) (G :: Gs)
end

mutual
theorem gr_ground (ss : List ADTSort) (tenv : List TypeBinding)
    (hT : ∀ a, lookup_type tenv a = none) :
    ∀ T : Ty, groundOk ss T = true → GR ss tenv T T
  | .IntegerType, _ => .int _
  | .BooleanType, _ => .bool _
  | .TypeParameter a, _ => .free (hT a)
  | .ADTType s args, h => by
    simp only [groundOk, Bool.and_eq_true] at h
    exact .adt h.1 (grs_ground ss tenv hT args h.2)
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [groundOk] at h
theorem grs_ground (ss : List ADTSort) (tenv : List TypeBinding)
    (hT : ∀ a, lookup_type tenv a = none) :
    ∀ Ts : List Ty, groundsOk ss Ts = true → GRs ss tenv Ts Ts
  | [], _ => .nil _
  | T :: Ts, h => by
    simp only [groundsOk, Bool.and_eq_true] at h
    exact .cons (gr_ground ss tenv hT T h.1) (grs_ground ss tenv hT Ts h.2)
end

mutual
theorem erase_ground (ss : List ADTSort) : ∀ T : Ty, groundOk ss T = true → erase T = T
  | .IntegerType, _ | .BooleanType, _ | .TypeParameter _, _ => by simp [erase]
  | .ADTType s args, h => by
    simp only [groundOk, Bool.and_eq_true] at h
    simp only [erase, erase_all_ground ss args h.2]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [groundOk] at h
theorem erase_all_ground (ss : List ADTSort) : ∀ Ts : List Ty, groundsOk ss Ts = true →
    erase_all Ts = Ts
  | [], _ => by simp [erase_all]
  | T :: Ts, h => by
    simp only [groundsOk, Bool.and_eq_true] at h
    simp only [erase_all, erase_ground ss T h.1, erase_all_ground ss Ts h.2]
end

mutual
/-- Inox resolves a type to the type without type parameters that it is. -/
theorem gr_resolve {O : Oracle} (hO : O.Sound) {ss : List ADTSort} :
    ∀ {tenv : List TypeBinding} {T G : Ty}, GR ss tenv T G → O.resolve tenv T = G
  | _, _, _, .int _ => by rw [hO.resolve]
  | _, _, _, .bool _ => by rw [hO.resolve]
  | _, _, _, .tp hl h => by rw [hO.resolve]; simp only [hl]; exact gr_resolve hO h
  | _, _, _, .free hl => by rw [hO.resolve]; simp only [hl]
  | _, _, _, .adt _ h => by rw [hO.resolve]; simp only [grs_resolve hO h]
theorem grs_resolve {O : Oracle} (hO : O.Sound) {ss : List ADTSort} :
    ∀ {tenv : List TypeBinding} {Ts Gs : List Ty}, GRs ss tenv Ts Gs → O.resolve_all tenv Ts = Gs
  | _, _, _, .nil _ => by rw [hO.resolve_all]
  | _, _, _, .cons h hr => by rw [hO.resolve_all]; simp only [gr_resolve hO h, grs_resolve hO hr]
end


theorem bind_lookup {ss : List ADTSort} {tenv : List TypeBinding} {a : Id} :
    ∀ {tps : List Id} {args Gs : List Ty}, GRs ss tenv args Gs → tps.length = args.length →
      a ∈ tps → ∃ u G, lookup_type (bind_types tps args tenv) a = some (.TypeBinding a u tenv) ∧
        (tps.zip Gs).lookup a = some G ∧ GR ss tenv u G
  | [], _, _, _, _, hm => by simp at hm
  | b :: tps, [], _, _, hl, _ => by simp at hl
  | b :: tps, T :: args, G :: Gs, .cons hT hr, hl, hm => by
    by_cases hab : a = b
    · subst hab
      exact ⟨T, G, by simp [bind_types, lookup_type], by simp, hT⟩
    · have hm' : a ∈ tps := by simpa [hab] using hm
      obtain ⟨u, G', h1, h2, h3⟩ := bind_lookup hr (by simpa using hl) hm'
      refine ⟨u, G', ?_, ?_, h3⟩
      · simp [bind_types, lookup_type, hab, h1]
      · have : (a == b) = false := by simpa using hab
        simp [List.lookup, this, h2]

mutual
theorem gr_subst {ss : List ADTSort} {tenv : List TypeBinding} {tps : List Id}
    {args Gs : List Ty} (hG : GRs ss tenv args Gs) (hl : tps.length = args.length) :
    ∀ F : Ty, fieldOk ss tps F = true →
      GR ss (bind_types tps args tenv) F (substTy (tps.zip Gs) F)
  | .IntegerType, _ => by simp only [substTy]; exact .int _
  | .BooleanType, _ => by simp only [substTy]; exact .bool _
  | .TypeParameter a, h => by
    simp only [fieldOk, decide_eq_true_eq] at h
    obtain ⟨u, G, h1, h2, h3⟩ := bind_lookup hG hl h
    simp only [substTy, h2, Option.getD_some]
    exact .tp h1 h3
  | .ADTType s args', h => by
    simp only [fieldOk, Bool.and_eq_true] at h
    simp only [substTy]
    exact .adt h.1 (grs_subst hG hl args' h.2)
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [fieldOk] at h
theorem grs_subst {ss : List ADTSort} {tenv : List TypeBinding} {tps : List Id}
    {args Gs : List Ty} (hG : GRs ss tenv args Gs) (hl : tps.length = args.length) :
    ∀ Fs : List Ty, fieldsOk ss tps Fs = true →
      GRs ss (bind_types tps args tenv) Fs (substTys (tps.zip Gs) Fs)
  | [], _ => by simp only [substTys]; exact .nil _
  | F :: Fs, h => by
    simp only [fieldsOk, Bool.and_eq_true] at h
    simp only [substTys]
    exact .cons (gr_subst hG hl F h.1) (grs_subst hG hl Fs h.2)
end

theorem pht_g {O : Oracle} {fns cs ss ps is eqs ft} {tenv : List TypeBinding}
    {tps : List Id} {args Gs : List Ty} (hG : GRs ps tenv args Gs) (hl : tps.length = args.length)
    {vs : List Value}
    (ih : ∀ (v : Value) (T G : Ty) (vars : List Binding), v ∈ vs →
      GR ps (bind_types tps args tenv) T G → OfTy cs ss G v →
      O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) v T) true) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldOk ps tps T = true) →
      OfTys cs ss (substParams (tps.zip Gs) fs) vs →
      O.Det (.params_have_types (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) vs
        fs) true := by
  induction vs with
  | nil =>
    intro fs vars _ h
    cases fs with
    | nil => exact Oracle.Det.params_nil
    | cons p fs => cases p; simp only [substParams] at h; cases h
  | cons v vs ihv =>
    intro fs vars hf h
    cases fs with
    | nil => simp only [substParams] at h; cases h
    | cons p fs =>
    cases p with
    | Param f T =>
    simp only [substParams] at h
    cases h with
    | cons h1 hr =>
    exact Oracle.Det.params_cons (ih v _ _ _ (.head _) (gr_subst hG hl T (hf f T (.head _))) h1)
      (ihv (fun w U G e hw => ih w U G e (.tail _ hw)) fs _
        (fun g U hq => hf g U (.tail _ hq)) hr)

mutual
/-- The values that `OfTy` gives a type without type parameters are of the types that are it
in an environment of types, for Inox. -/
theorem has_type_gr {O : Oracle} (hO : O.Sound) {fns cs ss ps is eqs ft}
    (hP : ∀ {s d}, lookup_sort ps s = .Ok d → lookup_sort ss s = .Ok d)
    (hC : ctorsPlainG cs ps = true) (k : Nat)
    (ih : ∀ (v : Value) (T G : Ty) (tenv : List TypeBinding) (vars : List Binding),
      sizeOf v < k → GR ps tenv T G → OfTy cs ss G v →
      O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T) true) :
    ∀ {tenv : List TypeBinding} {T G : Ty}, GR ps tenv T G → ∀ (v : Value) (vars : List Binding),
      sizeOf v < k + 1 → OfTy cs ss G v →
      O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T) true
  | _, _, _, .int _, _, _, _, hv => by cases hv; exact Oracle.Det.int
  | _, _, _, .bool _, _, _, _, hv => by cases hv; exact Oracle.Det.bool
  | _, _, _, .tp hl h, v, _, hk, hv =>
    Oracle.Det.tparam (by simp only [env_types]; exact hl) (has_type_gr hO hP hC k ih h v [] hk hv)
  | _, _, _, .free hl, v, _, _, hv => by
    cases hv
    exact Oracle.Det.leaf fun qa _ => by
      rw [Oracle.rhsWith_tparam_none qa (by simp only [env_types]; exact hl)]; simp
  | tenv, _, _, @GR.adt _ _ s args Gs hs h, v, vars, hk, hv => by
    cases hv with
    | @adt c _ _ fs vs tparams inv eq hc hsort hl hvs vtps he =>
    subst he
    simp only [sortPlainG] at hs
    split at hs <;> try (cases hs)
    next heq =>
    cases hsort.symm.trans (hP heq)
    have hl' : tparams.length = args.length := by simpa using hs
    have hfs : ∀ f T, Param.Param f T ∈ fs → fieldOk ps tparams T = true := by
      have hm := (lookup_ctor_mem hc).1
      have := List.all_eq_true.mp hC _ hm
      simp only [heq, List.all_eq_true] at this
      intro f T hp
      exact this _ hp
    refine Oracle.Det.adt hc hsort (by simp only [env_types, grs_resolve hO h]) ?_
      (fun f hf => by cases hf)
    refine pht_g h hl' (fun w U G e hw hU hwt => ih w U G _ e ?_ hU hwt) fs _ hfs hvs
    have := List.sizeOf_lt_of_mem hw
    simp only [Value.ADTV.sizeOf_spec] at hk
    omega
theorem has_type_grs {ps : List ADTSort} :
    ∀ {tenv : List TypeBinding} {Ts Gs : List Ty}, GRs ps tenv Ts Gs → True
  | _, _, _, .nil _ => trivial
  | _, _, _, .cons _ hr => has_type_grs hr
end

theorem has_type_gr_all {O : Oracle} (hO : O.Sound) {fns cs ss ps is eqs ft}
    (hP : ∀ {s d}, lookup_sort ps s = .Ok d → lookup_sort ss s = .Ok d)
    (hC : ctorsPlainG cs ps = true) : ∀ (k : Nat) (v : Value) (T G : Ty)
      (tenv : List TypeBinding) (vars : List Binding), sizeOf v < k → GR ps tenv T G →
      OfTy cs ss G v → O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T) true
  | 0, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, _, _, _, vars, hk, h, hv =>
    has_type_gr hO hP hC k (has_type_gr_all hO hP hC k) h v vars hk hv

/-- The types of arguments that `OfTy` and Inox type alike where no type argument binds the
type parameters: the integers, the Booleans, the type parameters, the datatypes without
type parameters nor invariants whose fields are of them in turn, and the datatypes without
invariants of type arguments without type parameters (`groundOk`) whose fields are of
`fieldOk`. -/
def argTyOk0 (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ | .RealType | .CharType | .UnitType
  | .FPType _ _ | .RoundingModeType | .StringType => true
  | .BVType _ w => decide (0 < w)
  | .ADTType s [] => sortPlain (plainSorts cs ss) s && ctorsPlain cs (plainSorts cs ss)
  | .ADTType s args =>
    groundOk (plainSortsG cs ss) (.ADTType s args) && ctorsPlainG cs (plainSortsG cs ss)
  | _ => false

/-- `argTyOk0`, and the tuples of its types. -/
def argTyOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => Ts.all (argTyOk0 cs ss)
  | T => argTyOk0 cs ss T

theorem pht_plain {O : Oracle} {fns cs ss ps is eqs} {vs : List Value}
    (ih : ∀ (v : Value) (T : Ty) (vars : List Binding), v ∈ vs → fieldPlain ps T = true →
      OfTy cs ss T v → O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T) true) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldPlain ps T = true) → OfTys cs ss fs vs →
      O.Det (.params_have_types (.Program fns cs ss is eqs ft) (.Env [] vars) vs fs) true := by
  induction vs with
  | nil =>
    intro fs vars _ h
    cases h
    exact Oracle.Det.params_nil
  | cons v vs ihv =>
    intro fs vars hf h
    cases h with
    | cons h1 hr =>
      exact Oracle.Det.params_cons (ih v _ _ (.head _) (hf _ _ (.head _)) h1)
        (ihv (fun w U e hw => ih w U e (.tail _ hw)) _ _ (fun f U hq => hf f U (.tail _ hq)) hr)

theorem has_type_plain {O : Oracle} (hO : O.Sound) {fns cs ss ps is eqs}
    (hP : ∀ {s d}, lookup_sort ps s = .Ok d → lookup_sort ss s = .Ok d)
    (hC : ctorsPlain cs ps = true) : ∀ (k : Nat) (v : Value) (T : Ty) (vars : List Binding),
      sizeOf v < k → fieldPlain ps T = true → OfTy cs ss T v →
      O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T) true
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, T, vars, hk, hT, h => by
    cases T with
    | IntegerType => cases h; exact Oracle.Det.int
    | BooleanType => cases h; exact Oracle.Det.bool
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [fieldPlain] at hT
      | nil =>
      cases h with
      | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
      simp only [fieldPlain, sortPlain] at hT
      split at hT <;> try (cases hT; done)
      next heq =>
      cases hs.symm.trans (hP heq)
      subst he
      have hfs : ∀ f T, Param.Param f T ∈ fs → fieldPlain ps T = true := by
        have hm := (lookup_ctor_mem hc).1
        have := List.all_eq_true.mp hC _ hm
        simp only [sortPlain, heq, Bool.not_true, Bool.false_or, List.all_eq_true] at this
        intro f T hp
        exact this _ hp
      refine Oracle.Det.adt hc hs (by simp only [env_types, hO.resolve_all, erase_all]) ?_
        (fun f hf => by cases hf)
      simp only [List.zip_nil_left, Inox.Simplified.substParams_nil] at hvs
      simp only [bind_types]
      refine pht_plain (fun w U e hw hU hwt => has_type_plain hO hP hC k w U e ?_ hU hwt)
        fs _ hfs hvs
      have := List.sizeOf_lt_of_mem hw
      simp only [Value.ADTV.sizeOf_spec] at hk
      omega
    | _ => simp [fieldPlain] at hT

theorem pow2_eq_toNat (w : Int) : pow2 w = 2 ^ w.toNat := by
  by_cases hw : 0 ≤ w
  · exact pow2_eq hw
  · unfold pow2; rw [dite_eq_left (by omega)]; simp [show w.toNat = 0 by omega]

theorem det_has_type_arg0 {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding}
    {x : Value} {T : Ty}
    (h : OfTy cs ss T x) (hT : argTyOk0 cs ss T = true) :
    O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) x T) true := by
  cases T with
  | IntegerType => cases h; exact Oracle.Det.int
  | BooleanType => cases h; exact Oracle.Det.bool
  | TypeParameter a =>
    cases h
    exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, env_types, lookup_type]
  | RealType =>
    cases h with
    | real hq =>
    obtain ⟨q, rfl, rfl⟩ := hq
    have hc := rat_canon q
    exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type, hc, q.den_pos]
  | BVType sg w =>
    cases h with
    | bv hb =>
    exact Oracle.Det.leaf fun _ _ => by
      simp [Oracle.rhsWith, prim_has_type, pow2_eq (le_of_lt hb.1)]; omega
  | CharType =>
    cases h with
    | char hc => exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]; omega
  | UnitType => cases h; exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]
  | FPType e s =>
    cases h with
    | fp hb hc =>
    exact Oracle.Det.leaf fun _ _ => by
      simp only [Oracle.rhsWith, prim_has_type, pow2_eq_toNat, hc]; simp; omega
  | RoundingModeType =>
    cases h; exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]
  | StringType =>
    cases h with
    | str hc =>
    exact Oracle.Det.leaf fun _ _ => by
      simp only [Oracle.rhsWith, prim_has_type]; exact (valid_chars_iff _).mpr hc
  | ADTType s args =>
    cases args with
    | cons a as =>
      simp only [argTyOk0, Bool.and_eq_true] at hT
      exact has_type_gr_all (ps := plainSortsG cs ss) hO lookup_sortsFix hT.2 _ x _ _ [] vars (Nat.lt_succ_self _)
        (gr_ground _ [] (fun _ => rfl) _ hT.1) h
    | nil =>
    simp only [argTyOk0, Bool.and_eq_true] at hT
    exact has_type_plain (ps := plainSorts cs ss) hO lookup_sortsFix hT.2 _ x _ vars (Nat.lt_succ_self _) (by simp [fieldPlain, hT.1]) h
  | _ => simp [argTyOk0] at hT

theorem det_have_types_tup0 {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding} :
    ∀ {xs : List Value} {Ts : List Ty}, OfTys cs ss (Ts.map (Param.Param "")) xs →
      (∀ T ∈ Ts, argTyOk0 cs ss T = true) →
      O.Det (.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs Ts) true
  | [], [], _, _ => Oracle.Det.have_types_nil
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | _ :: _, T :: Ts, h, hT => by
    cases h with
    | cons h0 hs =>
    exact Oracle.Det.have_types_cons (det_has_type_arg0 hO h0 (hT T List.mem_cons_self))
      (det_have_types_tup0 hO hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

theorem det_has_type_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding}
    {x : Value} {T : Ty}
    (h : OfTy cs ss T x) (hT : argTyOk cs ss T = true) :
    O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) x T) true := by
  cases T with
  | TupleType Ts =>
    simp only [argTyOk, List.all_eq_true] at hT
    cases h with
    | tuple h =>
    have hd := det_have_types_tup0 (ft := ft) (fns := fns) (is := is) (eqs := eqs) (vars := vars) hO h hT
    exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
  | _ => exact det_has_type_arg0 hO h (by simpa [argTyOk] using hT)

theorem has_type_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (_hTW : O.Answered) {vars : List Binding}
    {x : Value} {T : Ty}
    (h : OfTy cs ss T x) (hT : argTyOk cs ss T = true) :
    O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) x T = true :=
  hO.det (det_has_type_arg hO h hT)

theorem det_have_types_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ Ts, argTyOk cs ss T = true) →
      O.Det (.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs Ts) true
  | [], [], .nil, _ => Oracle.Det.have_types_nil
  | _ :: _, T :: _Ts, .cons h hs, hT =>
    Oracle.Det.have_types_cons (det_has_type_arg hO h (hT T List.mem_cons_self))
      (det_have_types_arg hO hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

theorem have_types_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (_hTW : O.Answered) {vars : List Binding}
    {xs : List Value} {Ts : List Ty} (h : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts)
    (hT : ∀ T ∈ Ts, argTyOk cs ss T = true) :
    O.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs Ts = true :=
  hO.det (det_have_types_arg hO h hT)

/-- The equality of the semantics finds a value of `eqPrim` in a list of such values only where
it is one of them. -/
theorem not_mem_of_set_contains {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {v : Value} (hv : eqPrim v = true) :
    ∀ {xs : List Value}, (∀ x ∈ xs, eqPrim x = true) → O.set_contains P fuel xs v = .Ok false →
      v ∉ xs
  | [], _, _ => by simp
  | x :: xs, hx, h => by
    rw [hO.set_contains] at h
    dsimp only at h
    have hvv : O.value_eq P fuel v v = .Ok true := by
      rw [hO.value_eq]; cases v <;> simp_all [eqPrim]
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · rw [← he, hvv] at h; simp at h
    · cases hq : O.value_eq P fuel x v with
      | Ok same =>
        rw [hq] at h
        cases same
        · exact not_mem_of_set_contains hO hv (fun y hy => hx y (List.mem_cons_of_mem _ hy))
            (by simpa using h) hm
        · simp at h
      | Stuck => rw [hq] at h; cases h
      | OutOfFuel => rw [hq] at h; cases h

/-- Values of `eqPrim` that the semantics finds distinct are distinct. -/
theorem nodup_of_distinct_values {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} :
    ∀ {xs : List Value}, distinct_values O P fuel xs = .Ok true →
      (∀ x ∈ xs, eqPrim x = true) → xs.Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, h, hx => by
    unfold distinct_values at h
    have hc : ∀ y : Value, eqPrim y = true → contains_function y = false := fun y hy => by
      cases y <;> simp_all [eqPrim, contains_function]
    rw [dite_eq_right (by simp [hc x (hx x List.mem_cons_self)]),
      without_functions_eq fun y hy => hc y (hx y (List.mem_cons_of_mem _ hy))] at h
    split at h
    · next b hb =>
      split at h
      · cases h
      · have hb' : b = false := by simpa using ‹¬b = true›
        subst hb'
        exact List.nodup_cons.mpr ⟨not_mem_of_set_contains hO (hx x List.mem_cons_self)
          (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hb,
          nodup_of_distinct_values hO h (fun y hy => hx y (List.mem_cons_of_mem _ hy))⟩
    · cases h
    · cases h

/-! ## The shapes of arguments

The types of fields of constructors of sorts without type parameters whose fields are integers,
Booleans, or such sorts (`fieldShape`, `ctorsShape`), where `OfTy` and the syntactic type check
agree (`TypePreservation.tcv_ofTy`). -/

theorem ofTy_baseTy {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → OfTy cs ss (baseTy T) v
  | .RefinementType _ _ _, _, h => by
    cases h with
    | refine h0 => simp only [baseTy]; exact ofTy_baseTy h0
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h
  | .BagType _, _, h | .MapType _ _, _, h | .FunctionType _ _, _, h | .ADTType _ _, _, h
  | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => h

/-- A function value that Inox gives a type of function values is of it as `FunTyped` types it. -/
theorem funTyped_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.Answered) {T : Ty} {v : Value}
    (hT : isArrow T = true) {E : List Binding}
    (h : O.has_type R.program (Env.Env [] E) v T = true) :
    FunTypedE O R E T v := by
  cases T <;> try (cases hT; done)
  · next Ts U =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      simp only [env_types, Inox.Bridge.resolve_empty hO] at hadm
      have hP := funPlain_of_admitted hO.toSoundRest (R := R) rfl hadm
      refine ⟨hadm, ⟨ps, b, e, rfl, hps⟩, fun xs hxs qa hqa n r ha => ?_⟩
      have F := fht_with hO hTW hf hqa ha
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO] at F
      exact ⟨(funPlain_res hO hP hxs qa hqa n r ha).1, fun hht => F.2 hht⟩
    | _ => simp at h
  · next qs U =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      simp only [env_types, Inox.Bridge.resolve_empty hO] at hadm
      have hP := funPlain_of_admitted hO.toSoundRest (R := R) rfl hadm
      refine ⟨hadm, ⟨ps, b, e, rfl, hps⟩, fun xs hxs qa hqa n r ha => ?_⟩
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) xs (by
        rw [Inox.Simplified.param_ids_length, ← param_types_len, hxs.length_eq])
      exact ⟨(funPlain_res_pi hO hP hxs qa hqa n r ha).1, fun hpt => ⟨bs, hbs, by
        have := (pht_with hO hTW hf hqa hbs ha).2 hpt
        simpa only [env_types, env_vars] using this⟩⟩
    | _ => simp at h

/-- The type `T` of a field where the type parameters are the types of `σ`, as `ctorTys`
instantiates fields (`esubst`): without refinements and dependency. -/
def arrowAt (σ : List (Id × Ty)) (T : Ty) : Ty := esubst (fun x => σ.lookup x) T

/-- A field is of function values at the types of `σ` where its instantiated type is one of
function values: as its own type is, or a type parameter that stands for one. -/
theorem isFnTy_arrowAt (σ : List (Id × Ty)) : ∀ T : Ty,
    isFnTy (arrowAt σ T) = isFnTy (Inox.Simplified.substTy σ T)
  | .RefinementType _ B _ => by
    simp only [Inox.Simplified.substTy, isFnTy, ← isFnTy_arrowAt σ B, arrowAt, esubst,
      erase_refinement]
  | .TypeParameter a => by
    simp only [arrowAt, esubst, erase, Inox.Local.tsubst, Inox.Simplified.substTy]
    cases σ.lookup a <;> rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => by
    simp [arrowAt, esubst, erase, Inox.Local.tsubst, Inox.Simplified.substTy, isFnTy]

/-- The refinements of the types of `σ` don't change which types are of function values. -/
theorem isFnTy_substTy_erase (tps : List Id) (Us : List Ty) : ∀ T : Ty,
    isFnTy (Inox.Simplified.substTy (tps.zip (erase_all Us)) T) =
      isFnTy (Inox.Simplified.substTy (tps.zip Us) T)
  | .RefinementType _ B _ => by
    simp only [Inox.Simplified.substTy, isFnTy]; exact isFnTy_substTy_erase tps Us B
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy]
    have : ∀ (tps : List Id) (Us : List Ty), (tps.zip (erase_all Us)).lookup a =
        ((tps.zip Us).lookup a).map erase := by
      intro tps
      induction tps with
      | nil => intro Us; simp
      | cons x tps ih =>
        intro Us
        cases Us with
        | nil => simp [erase_all]
        | cons U Us =>
          simp only [erase_all, List.zip_cons_cons, List.lookup_cons, ih]
          split <;> rfl
    rw [this]
    cases (tps.zip Us).lookup a <;> simp [isFnTy_erase_eq]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => by simp [Inox.Simplified.substTy, isFnTy]

/-- A closure is of the shape of each type of function values. -/
theorem ofTy_closure {cs : List Constructor} {ss : List ADTSort} {ps : List Param} {b : Expr} {e : Env} :
    ∀ {T : Ty}, isFnTy T = true → Inox.Simplified.OfTy cs ss T (.ClosureV ps b e)
  | .FunctionType _ _, _ => .fn
  | .PiType _ _, _ => .pi
  | .RefinementType _ B _, h => .refine (ofTy_closure (T := B) h)

/-- The type of the function values of a field of the type `T` of function values: the type
without its refinements and dependencies (`plainTy`). -/
def fnFieldTy (T : Ty) : Ty := plainTy T

theorem erase_fnFieldTy (T : Ty) : erase (fnFieldTy T) = erase T := erase_plainTy T

mutual
/-- The types whose values are of them as their shape says, whatever the program: those of
primitive values, type parameters, and tuples, sets, bags and maps of such types. -/
def detTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType Ts => detTys Ts
  | .SetType T | .BagType T => detTy T
  | .MapType K V => detTy K && detTy V
  | _ => false
/-- `detTy` of each type. -/
def detTys : List Ty → Bool
  | [] => true
  | T :: Ts => detTy T && detTys Ts
end

/-- The types of function values, possibly refined, whose parameters have no refinements (and are
of `detTy`, or of `D`, where they are dependent): under total functions, their typing gives the
termination of their values at their erasure, where the typings at the types of `D` are determined. -/
def totalFnTy (D : Ty → Bool) : Ty → Bool
  | .RefinementType _ B _ => totalFnTy D B
  | .FunctionType As _ => As.all fun A => tyEq 100 (erase A) A
  | .PiType qs _ => (param_types qs).all fun A => detTy A || D A
  | _ => false

/-- The types of the parameters of dependent types of function values whose typings the program
of the input decides (`detParamTy`), such as those of the data of its bags. -/
def InputRead.detTy (R : InputRead) (T : Ty) : Bool := detParamTy R.program T

/-- Under total functions, the function values of the type `T` terminate at its erasure (`totalFnTy`),
or are of those that needn't (`InputRead.loose`). -/
def InputRead.fnOk (R : InputRead) (T : Ty) : Bool := !R.total || totalFnTy R.detTy T || R.loose T

theorem fnOk_spec {R : InputRead} {T : Ty} (h : R.fnOk T = true) (hl : R.loose T = false) :
    R.total = true → totalFnTy R.detTy T = true := by
  intro ht
  simpa [InputRead.fnOk, ht, hl] using h

/-- The typing of Inox gives the function values of a field of the type `T` of a datatype, where
the type parameters of the sort are the types of `σ`, the type that `FieldFns` gives them: a type
of function values, of values that under total functions terminate at its erasure, or are of those that
needn't (`InputRead.fnOk`), as where the type arguments may have refinements
(`InputRead.looseArgs`). -/
def fnFieldOk (R : InputRead) (σ : List (Id × Ty)) (T : Ty) : Bool :=
  (match fnFieldTy (arrowAt σ T) with
    | .FunctionType _ _ => true
    | _ => false) &&
  R.fnOk (Inox.TypeSubst.dsubst (fun x => σ.lookup x) T) &&
  (!R.looseArgs || !R.total || R.loose (fnFieldTy (arrowAt σ T)))

/-- A function value `w` of the type `T` of function values is of each type of function values of
the erasure of `T`, as `FunPlain` types them, and Inox types it at that erasure, unless the function
values of `T` needn't terminate there (`InputRead.loose`). -/
def FnPlainAt (O : Oracle) (R : InputRead) (T : Ty) (w : Value) : Prop :=
  ∀ Ts U, erase (.FunctionType Ts U) = erase T →
    FunPlain O R (.FunctionType Ts U) w ∧ (R.loose T = false →
      ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true)

mutual
/-- The function values of the components of a value of a type of tuples, at any nesting, are of
the types of `FnPlainAt` of the types of their components. -/
def CompFn (O : Oracle) (R : InputRead) : Ty → Value → Prop
  | .TupleType Ts, .TupleV vs => CompFns O R Ts vs
  | .FunctionType As W, w => FnPlainAt O R (.FunctionType As W) w
  | .PiType qs W, w => FnPlainAt O R (.PiType qs W) w
  | .RefinementType _ T _, w => CompFn O R T w
  | _, _ => True
/-- `CompFn` of each component. -/
def CompFns (O : Oracle) (R : InputRead) : List Ty → List Value → Prop
  | T :: Ts, v :: vs => CompFn O R T v ∧ CompFns O R Ts vs
  | _, _ => True
end

/-- Inox types the value `v` of a datatype of the type `T`, of type arguments that mention no variable,
and so the function values inside of it; and those of the components of a value of a type of tuples
are of `CompFns`. The typing of the input gives this of its variables (`fieldFns_vars`). -/
def FieldFns (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  match T, v with
  | .ADTType s Us, v => (∀ U ∈ Us, closedIn 99 [] U = true) ∧
    ∃ E, O.has_type R.program (.Env [] E) v (.ADTType s Us) = true
  | .TupleType Ts, .TupleV vs => CompFns O R Ts vs
  | _, _ => True

/-- The variables in which a value of the type `T` of function values is typed: none where its
refinements mention no variable of the input (`closedIn`), and those of the input, `bs`,
otherwise. -/
def tyEnv (T : Ty) (bs : List Binding) : List Binding :=
  if closedIn 100 [] T then [] else bs

/-- The variables of the input with the values `vs`. -/
def InputRead.bindsOf (R : InputRead) (vs : List Value) : List Binding :=
  match bind_all (R.vars.map Prod.fst) vs with
  | .Ok bs => bs
  | _ => []

theorem bindsOf_eq {R : InputRead} {vs : List Value} {bs : List Binding}
    (h : bind_all (R.vars.map Prod.fst) vs = .Ok bs) : R.bindsOf vs = bs := by
  simp [InputRead.bindsOf, h]

theorem bind_all_mem : ∀ {xs : List Id} {as : List Value} {bs : List Binding} {x : Id},
    bind_all xs as = .Ok bs → x ∈ xs → ∃ w, lookup_var bs x = .Ok w
  | [], _, _, _, _, hx => by cases hx
  | _ :: _, [], _, _, h, _ => by simp [bind_all] at h
  | y :: xs, a :: as, bs, x, h, hx => by
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      simp only [Result.Ok.injEq] at h
      subst h
      rw [lookup_var]
      split
      · exact ⟨_, rfl⟩
      · next hne =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd rfl hne
        · exact bind_all_mem hbs hx
    · cases h
    · cases h

/-- A type without its refinements and those of the elements, the keys and the values of its sets, bags
and maps, at any nesting. -/
def setPlain : Ty → Ty
  | .RefinementType _ T _ => setPlain T
  | .SetType A => .SetType (setPlain A)
  | .BagType A => .BagType (setPlain A)
  | .MapType K V => .MapType (setPlain K) (setPlain V)
  | T => T

mutual
/-- The type of tuples of the components of a dependent tuple, at any nesting, each without its
refinements, nor those inside of its sets, bags and maps (`setPlain`), and of the type of `plainTy`
where it is a type of function values. -/
def sigComp : Ty → Ty
  | .RefinementType _ T _ => sigComp T
  | .SetType A => setPlain (.SetType A)
  | .BagType A => setPlain (.BagType A)
  | .MapType K V => setPlain (.MapType K V)
  | .SigmaType ps U => .TupleType (sigComps ps ++ [sigComp U])
  | .TupleType Ts => .TupleType (sigCompAll Ts)
  | T => plainTy T
/-- `sigComp` of the types of parameters. -/
def sigComps : List Param → List Ty
  | [] => []
  | .Param _ T :: ps => sigComp T :: sigComps ps
/-- `sigComp` of each type. -/
def sigCompAll : List Ty → List Ty
  | [] => []
  | T :: Ts => sigComp T :: sigCompAll Ts
end

/-- `setPlain` has the erasure of the type. -/
theorem erase_setPlain : ∀ T : Ty, erase (setPlain T) = erase T
  | .RefinementType _ T _ => by simp only [setPlain, erase, erase_setPlain T]
  | .SetType A => by simp only [setPlain, erase, erase_setPlain A]
  | .BagType A => by simp only [setPlain, erase, erase_setPlain A]
  | .MapType K V => by simp only [setPlain, erase, erase_setPlain K, erase_setPlain V]
  | .TypeParameter _ | .ADTType _ _ | .TupleType _
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .FunctionType _ _ | .PiType _ _
  | .SigmaType _ _ => rfl

/-- A value of a type is of the type without the refinements of the elements of its sets. -/
theorem ofTy_setPlain {cs : List Constructor} {ss : List ADTSort} :
    ∀ (T : Ty) {v : Value}, OfTy cs ss T v → OfTy cs ss (setPlain T) v
  | .RefinementType _ T _, _, .refine h => by simp only [setPlain]; exact ofTy_setPlain T h
  | .SetType A, _, .set h he hn => by
    simp only [setPlain]
    exact .set (fun x hx => ofTy_setPlain A (h x hx)) (he.trans (erase_setPlain A).symm) hn
  | .BagType A, _, .bag h => by
    simp only [setPlain]
    exact .bag fun x k hx => ofTy_setPlain A (h x k hx)
  | .MapType K V, _, .map hk hw hd hek hew hn => by
    simp only [setPlain]
    exact .map (fun k w h => ofTy_setPlain K (hk k w h)) (fun k w h => ofTy_setPlain V (hw k w h))
      (ofTy_setPlain V hd) (hek.trans (erase_setPlain K).symm) (hew.trans (erase_setPlain V).symm) hn
  | .TypeParameter _, _, h | .ADTType _ _, _, h
  | .TupleType _, _, h | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h
  | .CharType, _, h | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .PropType, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h => by simpa only [setPlain] using h

/-- `ofTy_setPlain` of the typing of the semantics. -/
theorem has_type_setPlain {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} {E : List Binding} : ∀ (T : Ty) {v : Value},
    O.has_type P (Env.Env [] E) v T = true → O.has_type P (Env.Env [] E) v (setPlain T) = true
  | .RefinementType _ T _, _, h => by
    simp only [setPlain]; exact has_type_setPlain hO hTW T ((has_type_ref hO hTW).1 h).1
  | .SetType A, _, h => by
    simp only [setPlain]
    obtain ⟨b, xs, rfl, he, hx, hd⟩ := (has_type_set hO hTW).1 h
    refine (has_type_set hO hTW).2
      ⟨b, xs, rfl, ?_, fun x hm => has_type_setPlain hO hTW A (hx x hm), hd⟩
    rw [env_types, resolve_empty hO] at he ⊢
    rw [he, erase_setPlain]
  | .BagType A, _, h => by
    simp only [setPlain]
    obtain ⟨b, xs, rfl, he, hx, hd⟩ := (has_type_bag hO hTW).1 h
    refine (has_type_bag hO hTW).2
      ⟨b, xs, rfl, ?_, fun x n hm => ⟨(hx x n hm).1, has_type_setPlain hO hTW A (hx x n hm).2⟩, hd⟩
    rw [env_types, resolve_empty hO] at he ⊢
    rw [he, erase_setPlain]
  | .MapType K V, _, h => by
    simp only [setPlain]
    obtain ⟨kt, vt, xs, d, rfl, hk, hv, hd, hx, hn⟩ := (has_type_map hO hTW).1 h
    refine (has_type_map hO hTW).2 ⟨kt, vt, xs, d, rfl, ?_, ?_, has_type_setPlain hO hTW V hd,
      fun a b hm => ⟨has_type_setPlain hO hTW K (hx a b hm).1,
        has_type_setPlain hO hTW V (hx a b hm).2⟩, hn⟩
    · rw [env_types, resolve_empty hO] at hk ⊢
      rw [hk, erase_setPlain]
    · rw [env_types, resolve_empty hO] at hv ⊢
      rw [hv, erase_setPlain]
  | .TypeParameter _, _, h | .ADTType _ _, _, h
  | .TupleType _, _, h | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h
  | .CharType, _, h | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .PropType, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h => by simpa only [setPlain] using h

/-- The type of a variable of the input of the type `T` as the checker reads it: `sigComp` of
a dependent tuple, the type of a set without the refinements of its elements, that of the values
that a refinement refines, and `plainTy` otherwise. -/
def varTy : Ty → Ty
  | .RefinementType _ B _ => varTy B
  | .SigmaType ps U => sigComp (.SigmaType ps U)
  | .SetType A => .SetType (setPlain A)
  | T => plainTy T

/-- The type that a value of the type `T` is typed at by `OfTy`: `sigComp` of a dependent tuple,
whose components are read without their refinements, and `T` otherwise. -/
def sigPlain : Ty → Ty
  | .SigmaType ps U => sigComp (.SigmaType ps U)
  | T => T

mutual
/-- A value of the type `T`, as Inox types it without variables, at each component of a type of
tuples, at any nesting, other than one of function values. -/
def HasNA (O : Oracle) (P : Program) : Ty → Value → Prop
  | .TupleType Ts, .TupleV vs => HasNAs O P Ts vs
  | T, v => isArrow T = true ∨ O.has_type P (Env.Env [] []) v T = true
/-- `HasNA` of each component. -/
def HasNAs (O : Oracle) (P : Program) : List Ty → List Value → Prop
  | [], [] => True
  | T :: Ts, v :: vs => HasNA O P T v ∧ HasNAs O P Ts vs
  | _, _ => False
end

theorem hasNA_of_not_tuple {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (hT : ∀ Ts, T ≠ .TupleType Ts) :
    HasNA O P T v ↔ (isArrow T = true ∨ O.has_type P (Env.Env [] []) v T = true) := by
  cases T <;> first | exact absurd rfl (hT _) | (cases v <;> simp [HasNA])

theorem hasNA_has {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (hT : ∀ Ts, T ≠ .TupleType Ts) (hA : isArrow T = false) (h : HasNA O P T v) :
    O.has_type P (Env.Env [] []) v T = true :=
  ((hasNA_of_not_tuple hT).1 h).resolve_left (by simp [hA])

mutual
theorem hasNA_of_has_type {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} : ∀ (T : Ty) {v : Value}, O.has_type P (Env.Env [] []) v T = true → HasNA O P T v
  | .TupleType Ts, v, h => by
    obtain ⟨vs, rfl, hs⟩ := (has_type_tuple hO hTW).1 h
    simp only [HasNA]
    exact hasNAs_of_have_types hO hTW Ts hs
  | .FunctionType _ _, _, h | .PiType _ _, _, h | .RefinementType _ _ _, _, h
  | .SigmaType _ _, _, h | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h
  | .CharType, _, h | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h
  | .FPType _ _, _, h | .RoundingModeType, _, h | .TypeParameter _, _, h | .SetType _, _, h
  | .BagType _, _, h | .MapType _ _, _, h | .ADTType _ _, _, h | .PropType, _, h =>
    (hasNA_of_not_tuple (by simp)).2 (.inr h)
theorem hasNAs_of_have_types {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} : ∀ (Ts : List Ty) {vs : List Value},
    List.Forall₂ (fun v t => O.has_type P (Env.Env [] []) v t = true) vs Ts → HasNAs O P Ts vs
  | [], [], _ => trivial
  | T :: Ts, _ :: _, .cons h hs =>
    ⟨hasNA_of_has_type hO hTW T h, hasNAs_of_have_types hO hTW Ts hs⟩
end

/-- A type other than one of dependent tuples that mentions no variable (`closedIn`). -/
def varClosed : Ty → Bool
  | .SigmaType _ _ => false
  | T => closedIn 100 [] T

theorem varClosed_spec {T : Ty} (h : varClosed T = true) :
    closedIn 100 [] T = true ∧ sigPlain T = T := by
  cases T <;> first | exact ⟨h, rfl⟩ | cases h

mutual
/-- A value of a type is of the type of its components without their refinements. -/
theorem ofTy_sigComp {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → OfTy cs ss (sigComp T) v
  | _, _, .refine h => by simp only [sigComp]; exact ofTy_sigComp h
  | _, _, .sigma h => by simp only [sigComp]; exact .tuple (ofTys_sigComps h)
  | _, _, .tuple h => by simp only [sigComp]; exact .tuple (ofTys_sigCompAll h)
  | _, _, .fn | _, _, .pi => by simp only [sigComp, plainTy]; exact .fn
  | _, _, h@(.int _) | _, _, h@(.bool _) | _, _, h@(.real _) | _, _, h@(.adt ..)
  | _, _, h@(.bv _) | _, _, h@(.char _) | _, _, h@.unit | _, _, h@(.fp ..) | _, _, h@(.rm _)
  | _, _, h@(.str _) | _, _, h@(.tparam ..) | _, _, h@.prop => by simpa only [sigComp, plainTy] using h
  | _, _, h@(.set ..) | _, _, h@(.map ..) | _, _, h@(.bag _) => by
    simp only [sigComp]; exact ofTy_setPlain _ h
/-- `ofTy_sigComp` of the components of a dependent tuple. -/
theorem ofTys_sigComps {cs : List Constructor} {ss : List ADTSort} :
    ∀ {ps : List Param} {U : Ty} {vs : List Value}, OfTys cs ss (ps ++ [.Param "" U]) vs →
      OfTys cs ss ((sigComps ps ++ [sigComp U]).map (Param.Param "")) vs
  | [], _, _, .cons h .nil => .cons (ofTy_sigComp h) .nil
  | .Param _ _ :: ps, _, _, .cons h hr => .cons (ofTy_sigComp h) (ofTys_sigComps (ps := ps) hr)
/-- `ofTy_sigComp` of the components of a tuple. -/
theorem ofTys_sigCompAll {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {vs : List Value}, OfTys cs ss (Ts.map (Param.Param "")) vs →
      OfTys cs ss ((sigCompAll Ts).map (Param.Param "")) vs
  | [], _, .nil => .nil
  | _ :: Ts, _, .cons h hr => .cons (ofTy_sigComp h) (ofTys_sigCompAll (Ts := Ts) hr)
end

/-- A value of a type is of its `sigPlain`. -/
theorem ofTy_sigPlain {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) : OfTy cs ss (sigPlain T) v := by
  cases T <;> first | exact h | exact ofTy_sigComp h

set_option maxHeartbeats 1000000 in
mutual
/-- A value of a type, in an environment of variables, is of `HasNA` of its `sigComp` where that
mentions no variable. -/
theorem hasNA_sigComp {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} : ∀ (T : Ty) {n : Nat} {E : List Binding} {v : Value},
    O.has_type P (Env.Env [] E) v T = true → closedIn n [] (sigComp T) = true →
    HasNA O P (sigComp T) v
  | .RefinementType _ B _, _, _, _, h, hc => by
    rw [sigComp] at hc ⊢
    exact hasNA_sigComp hO hTW B ((has_type_ref hO hTW).1 h).1 hc
  | .SigmaType ps U, n + 1, E, v, h, hc => by
    obtain ⟨vs, rfl, hs⟩ := (has_type_sigma hO hTW).1 h
    simp only [sigComp, closedIn, List.all_eq_true] at hc ⊢
    simp only [HasNA]
    exact hasNAs_sigComps hO hTW ps U hs hc
  | .SigmaType _ _, 0, _, _, _, hc => by simp [closedIn] at hc
  | .TupleType Ts, n + 1, E, v, h, hc => by
    obtain ⟨vs, rfl, hs⟩ := (has_type_tuple hO hTW).1 h
    simp only [sigComp, closedIn, List.all_eq_true] at hc ⊢
    simp only [HasNA]
    exact hasNAs_sigCompAll hO hTW Ts hs hc
  | .TupleType _, 0, _, _, _, hc => by simp [closedIn] at hc
  | .FunctionType _ _, _, _, _, _, _ | .PiType _ _, _, _, _, _, _ =>
    (hasNA_of_not_tuple (by simp [sigComp, plainTy])).2 (.inl (by simp [sigComp, plainTy, isArrow]))
  | .IntegerType, _, _, _, h, hc | .BooleanType, _, _, _, h, hc | .UnitType, _, _, _, h, hc
  | .CharType, _, _, _, h, hc | .RealType, _, _, _, h, hc | .StringType, _, _, _, h, hc
  | .BVType _ _, _, _, _, h, hc | .FPType _ _, _, _, _, h, hc | .RoundingModeType, _, _, _, h, hc
  | .TypeParameter _, _, _, _, h, hc | .ADTType _ _, _, _, _, h, hc | .PropType, _, _, _, h, hc => by
    simp only [sigComp, plainTy] at hc ⊢
    exact (hasNA_of_not_tuple (by simp)).2 (.inr (has_type_closedC hTW hc h))
  | .SetType _, _, _, _, h, hc | .BagType _, _, _, _, h, hc | .MapType _ _, _, _, _, h, hc => by
    simp only [sigComp] at hc ⊢
    exact (hasNA_of_not_tuple (by simp [setPlain])).2
      (.inr (has_type_closedC hTW hc (has_type_setPlain hO hTW _ h)))
theorem hasNAs_sigComps {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} : ∀ (ps : List Param) (U : Ty) {n : Nat} {E : List Binding} {vs : List Value},
    Inox.Lowered.SigmaTyped O P (Env.Env [] E) vs ps U → (∀ T ∈ sigComps ps ++ [sigComp U], closedIn n [] T = true) →
    HasNAs O P (sigComps ps ++ [sigComp U]) vs
  | [], U, _, _, [v], h, hc => by
    simp only [sigComps, List.nil_append, HasNAs, and_true]
    exact hasNA_sigComp hO hTW U h (hc _ (by simp [sigComps]))
  | [], _, _, _, [], h, _ | [], _, _, _, _ :: _ :: _, h, _ | _ :: _, _, _, _, [], h, _ => by
    simp [Inox.Lowered.SigmaTyped] at h
  | .Param _ t :: ps, U, _, _, v :: vs, h, hc => by
    simp only [Inox.Lowered.SigmaTyped, env_bind] at h
    simp only [sigComps, List.cons_append, HasNAs]
    exact ⟨hasNA_sigComp hO hTW t h.1 (hc _ (by simp [sigComps])),
      hasNAs_sigComps hO hTW ps U h.2 fun T hT => hc T (by simp [sigComps] at hT ⊢; tauto)⟩
theorem hasNAs_sigCompAll {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} : ∀ (Ts : List Ty) {n : Nat} {E : List Binding} {vs : List Value},
    List.Forall₂ (fun v t => O.has_type P (Env.Env [] E) v t = true) vs Ts →
    (∀ T ∈ sigCompAll Ts, closedIn n [] T = true) → HasNAs O P (sigCompAll Ts) vs
  | [], _, _, [], _, _ => trivial
  | T :: Ts, _, _, v :: vs, .cons h hs, hc =>
    ⟨hasNA_sigComp hO hTW T h (hc _ (by simp [sigCompAll])),
      hasNAs_sigCompAll hO hTW Ts hs fun T hT => hc T (by simp [sigCompAll, hT])⟩
end

mutual
/-- Whether the function values of the components of a type, at any nesting of dependent tuples and
tuples, are of types of `InputRead.fnOk`. -/
def InputRead.compOk (R : InputRead) : Ty → Bool
  | .RefinementType _ T _ => R.compOk T
  | .SigmaType ps U => R.compsOk ps && R.compOk U
  | .TupleType Ts => R.compOkAll Ts
  | T => !isFnTy T || R.fnOk T
/-- `compOk` of the types of parameters. -/
def InputRead.compsOk (R : InputRead) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => R.compOk T && R.compsOk ps
/-- `compOk` of each type. -/
def InputRead.compOkAll (R : InputRead) : List Ty → Bool
  | [] => true
  | T :: Ts => R.compOk T && R.compOkAll Ts
end

mutual
/-- `sigComp` has the erasure of the type. -/
theorem erase_sigComp : ∀ T : Ty, erase (sigComp T) = erase T
  | .RefinementType _ T _ => by simp only [sigComp, erase, erase_sigComp T]
  | .SigmaType ps U => by
    simp only [sigComp, erase, erase_sigComps ps, erase_all, erase_sigComp U]
  | .TupleType Ts => by simp only [sigComp, erase, erase_sigCompAll Ts]
  | .FunctionType Ts U => by simp only [sigComp, erase_plainTy]
  | .PiType ps U => by simp only [sigComp, erase_plainTy]
  | .SetType _ | .BagType _ | .MapType _ _ => by simp only [sigComp, erase_setPlain]
  | .TypeParameter _ | .ADTType _ _
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem erase_sigComps : ∀ (ps : List Param) {Us : List Ty},
    erase_all (sigComps ps ++ Us) = append_types (erase_params ps) (erase_all Us)
  | [], _ => rfl
  | .Param _ T :: ps, _ => by
    simp only [sigComps, List.cons_append, erase_all, erase_params, append_types, erase_sigComp T,
      erase_sigComps ps]
theorem erase_sigCompAll : ∀ Ts : List Ty, erase_all (sigCompAll Ts) = erase_all Ts
  | [] => rfl
  | T :: Ts => by simp only [sigCompAll, erase_all, erase_sigComp T, erase_sigCompAll Ts]
end

/-- `varTy` has the erasure of the type. -/
theorem erase_varTy : ∀ T : Ty, erase (varTy T) = erase T
  | .RefinementType _ B _ => by simpa only [varTy, erase] using erase_varTy B
  | .SigmaType _ _ => erase_sigComp (.SigmaType _ _)
  | .SetType _ => erase_setPlain (.SetType _)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .BagType _ | .MapType _ _ | .ADTType _ _ | .PropType | .FunctionType _ _ | .PiType _ _ =>
    erase_plainTy _

/-- The type that the refinements of a type refine. -/
def peelRefTy : Ty → Ty
  | .RefinementType _ B _ => peelRefTy B
  | T => T

theorem peel_self {T : Ty} (h : ∀ y B p, T = .RefinementType y B p → False) : peelRefTy T = T := by
  cases T <;> first | rfl | exact (h _ _ _ rfl).elim

theorem varTy_peel (T : Ty) : varTy (peelRefTy T) = varTy T := by
  induction T using peelRefTy.induct with
  | case1 _ B _ ih => simpa only [varTy, peelRefTy] using ih
  | case2 T h => rw [peel_self h]

theorem peel_not_ref (T : Ty) {y : Id} {B : Ty} {p : Expr} : peelRefTy T ≠ .RefinementType y B p := by
  induction T using peelRefTy.induct with
  | case1 _ B _ ih => simpa only [peelRefTy] using ih
  | case2 T h => rw [peel_self h]; exact fun e => h _ _ _ e

theorem isFnTy_peel (T : Ty) : isFnTy (peelRefTy T) = isFnTy T := by
  induction T using peelRefTy.induct with
  | case1 _ B _ ih => simpa only [isFnTy, peelRefTy] using ih
  | case2 T h => rw [peel_self h]

theorem compOk_peel (R : InputRead) (T : Ty) : R.compOk (peelRefTy T) = R.compOk T := by
  induction T using peelRefTy.induct with
  | case1 _ B _ ih => simpa only [InputRead.compOk, peelRefTy] using ih
  | case2 T h => rw [peel_self h]

theorem ofTy_peel {cs : List Constructor} {ss : List ADTSort} (T : Ty) {v : Value}
    (h : OfTy cs ss T v) : OfTy cs ss (peelRefTy T) v := by
  induction T using peelRefTy.induct with
  | case1 _ B _ ih => cases h with | refine h => simpa only [peelRefTy] using ih h
  | case2 T hT => rw [peel_self hT]; exact h

/-- A value of a refined type is of the type that it refines. -/
theorem has_type_peel {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {P : Program}
    {E : List Binding} {v : Value} (T : Ty) (h : O.has_type P (Env.Env [] E) v T = true) :
    O.has_type P (Env.Env [] E) v (peelRefTy T) = true := by
  induction T using peelRefTy.induct with
  | case1 _ B _ ih => simpa only [peelRefTy] using ih ((has_type_ref hO hTW).1 h).1
  | case2 T hT => rw [peel_self hT]; exact h

/-- A value of a type whose refinements mention no variable of the input in the environment
of the variables is of it in the one without variables. -/
theorem has_type_closed {O : Oracle} (_hO : O.Sound) (hTW : O.Answered) {E : List Binding} {v : Value}
    {T : Ty} (h : closedIn 100 [] T = true) (ht : O.has_type P (.Env [] E) v T = true) :
    O.has_type P (.Env [] []) v T = true :=
  has_type_closedC hTW h ht

/-- Values of the variables of the input, of their types, that make all its constraints hold
in its program. A value is of its type as Inox types it (`has_type`), in the
environment of the values of the solution, which the refinements of the type may mention. A
value other than a function value is of its type as `OfTy` types it too, a value of a dependent
tuple as a tuple of its components (`sigPlain`). -/
def InputSolution (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
    (R.vars.map fun p => R.tyOf p.1 p.2) ∧
    ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.query, ∃ n, ftruth noGraph O R.program n (Env.Env [] bs) q = .Ok true

theorem erase_all_of_all : ∀ {As : List Ty}, (As.all fun A => tyEq 100 (erase A) A) = true →
    erase_all As = As
  | [], _ => rfl
  | A :: As, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [erase_all, Inox.Lowered.tyEq_eq _ _ _ h.1, erase_all_of_all h.2]

theorem totalFnTy_mono {D D' : Ty → Bool} (hD : ∀ A, D A = true → D' A = true) :
    ∀ {T : Ty}, totalFnTy D T = true → totalFnTy D' T = true
  | .RefinementType _ B _, h => by simp only [totalFnTy] at h ⊢; exact totalFnTy_mono hD h
  | .FunctionType _ _, h => h
  | .PiType _ _, h => by
    simp only [totalFnTy, List.all_eq_true, Bool.or_eq_true] at h ⊢
    exact fun A hA => (h A hA).imp_right (hD A)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .ADTType _ _, h | .PropType, h | .SigmaType _ _, h => by simp [totalFnTy] at h

theorem totalFnTy_spec {D : Ty → Bool} : ∀ {T : Ty}, totalFnTy D T = true →
    (∃ As W, baseTy T = .FunctionType As W ∧ erase_all As = As) ∨
      ∃ qs W, baseTy T = .PiType qs W ∧ ∀ A ∈ param_types qs, detTy A = true ∨ D A = true
  | .RefinementType _ B _, h => by
    simp only [totalFnTy] at h; simp only [baseTy]; exact totalFnTy_spec h
  | .FunctionType As W, h => .inl ⟨As, W, rfl, erase_all_of_all h⟩
  | .PiType qs W, h => .inr ⟨qs, W, rfl, fun A hA => by
      simpa only [Bool.or_eq_true] using List.all_eq_true.mp h A hA⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .ADTType _ _, h | .PropType, h | .SigmaType _ _, h => by
    simp [totalFnTy] at h

/-- The types of `vars` are those of `funTys` as the checker reads them (`varTy`): without their
refinements (`plainTy`, `setPlain`), also where the type is a refinement, and a dependent tuple as a
tuple of its components (`sigComp`); those of function values are types of functions, and the others mention no variable. The function values of the
variables and of the components of tuples are of types of `InputRead.fnOk`. -/
def InputRead.funTysOk (R : InputRead) : Bool :=
  (R.vars.all fun (x, T) => match R.funTys.lookup x with
    | some T' => tyEq 100 (varTy T') T && (!(T' matches .SetType _ | .RefinementType _ _ _) || closedIn 100 [] T')
    | none => true) &&
  (R.vars.all fun (x, T) => (!isFnTy (R.tyOf x T) || isArrow (R.tyOf x T)) &&
    R.compOk (R.tyOf x T)) &&
  R.vars.all fun (x, T) => isFnTy (R.tyOf x T) || varClosed T

/-- Values of the types of the variables of the input in an environment of variables are of
them in the one of `tyEnv`: the one without variables where their refinements mention no
variable of the input (`closedIn`). -/
theorem closed_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {B : List Binding} :
    ∀ (Ts : List Ty) (vs : List Value),
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = true)) vs Ts →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (tyEnv T B)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (tyEnv T B)) v T = true ∧ isFnTy T = true)) vs Ts
  | [], _, h => by simpa using h
  | T :: Ts, v :: vs, .cons h hs => by
    refine .cons ?_ (closed_vars hO hTW Ts vs hs)
    have hE : O.has_type R.program (Env.Env [] B) v T = true →
        O.has_type R.program (Env.Env [] (tyEnv T B)) v T = true := fun ht => by
      unfold tyEnv
      split
      · next hc => exact has_type_closed hO hTW hc ht
      · exact ht
    exact h.imp (fun h => ⟨h.1, hE h.2.1, h.2.2⟩) (fun h => ⟨hE h.1, h.2⟩)

/-- The function values of the variables of the input, of their types as Inox types them, are of
them as `FunTyped` types them (`funTysOk`). -/
theorem funTyped_vars {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.Answered) (hR : R.funTysOk = true)
    {E : Ty → List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = false) ∨
      FunTypedE O R (E T) T v) vs
      (ps.map fun p => R.tyOf p.1 p.2)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (funTyped_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).2 (x, T) (hm (x, T) (by simp)))).1
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hx
    rcases h with h | ⟨ht, hf⟩
    · exact .inl h
    · exact .inr (funTyped_of_has_type hO hTW (hx.resolve_left (by simp [hf])) ht)

theorem varTy_of_not_sigma {T : Ty} (h : ∀ qs W, T ≠ .SigmaType qs W) (hs : ∀ A, T ≠ .SetType A)
    (hr : ∀ y B p, T ≠ .RefinementType y B p) :
    varTy T = plainTy T ∧ sigPlain T = T := by
  cases T <;> first | exact absurd rfl (h _ _) | exact absurd rfl (hs _) | exact absurd rfl (hr _ _ _) | exact ⟨rfl, rfl⟩

theorem not_ofTy_fun {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) (hT : plainTy T ≠ T) (hf : isFnTy T = false) : False := by
  cases h <;> simp_all [plainTy, isFnTy]

/-- A value of a type, in the environment without variables where it is a type of sets, is of the
type as the checker reads it, whose refinements mention no variable. -/
theorem typed_varTy {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {E : List Binding} {v : Value} {T : Ty} (hr : ∀ y B p, T ≠ .RefinementType y B p)
    (hE : (∀ A, T = .SetType A → E = []) ∧ (closedIn 100 [] T = true → E = []))
    (hc : closedIn 100 [] (varTy T) = true) (ho : OfTy R.ctors R.sorts (sigPlain T) v)
    (ht : O.has_type R.program (Env.Env [] E) v T = true) (hf : isFnTy T = false) :
    OfTy R.ctors R.sorts (varTy T) v ∧ HasNA O R.program (varTy T) v ∧ isFnTy (varTy T) = false := by
  by_cases hσ : ∃ qs W, T = .SigmaType qs W
  · obtain ⟨qs, W, rfl⟩ := hσ
    refine ⟨ho, hasNA_sigComp hO hTW _ ht hc, ?_⟩
    simp [varTy, sigComp, isFnTy]
  by_cases hS : ∃ A, T = .SetType A
  · obtain ⟨A, rfl⟩ := hS
    rw [hE.1 A rfl] at ht
    exact ⟨ofTy_setPlain (.SetType A) ho,
      hasNA_of_has_type hO hTW _ (has_type_setPlain hO hTW (.SetType A) ht), rfl⟩
  obtain ⟨h1, h2⟩ := varTy_of_not_sigma (fun qs W h => hσ ⟨qs, W, h⟩) (fun A h => hS ⟨A, h⟩) hr
  rw [h1] at hc ⊢
  rw [h2] at ho
  by_cases hp : plainTy T = T
  · rw [hp] at hc ⊢
    rw [hE.2 hc] at ht
    exact ⟨ho, hasNA_of_has_type hO hTW _ ht, hf⟩
  · exact absurd ho (fun h1 => not_ofTy_fun h1 hp hf)

/-- Values of the types of the variables of the input are values of the types of `vars`: those
other than function values as `HasNA` types them, where the environment of the types that
mention no variable, `E`, is the one without variables. -/
theorem typed_vars {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.Answered) (hR : R.funTysOk = true)
    {E : Ty → List Binding} (hE : ∀ T, closedIn 100 [] T = true → E T = []) :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = false) ∨
      FunTypedE O R (E T) T v) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧
      isFnTy T = false) ∨ FunPlain O R T v) vs
      (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (typed_vars hO hTW hR hE ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hR' := hR
    unfold InputRead.funTysOk at hR'
    simp only [Bool.and_eq_true] at hR'
    have hx := List.all_eq_true.mp hR'.1.1 (x, T) (hm (x, T) (by simp))
    have h3 := List.all_eq_true.mp hR'.2 (x, T) (hm (x, T) (by simp))
    simp only [Bool.or_eq_true] at h3
    change (OfTy R.ctors R.sorts (sigPlain (R.tyOf x T)) v ∧
      O.has_type R.program (Env.Env [] (E (R.tyOf x T))) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = false) ∨ FunTypedE O R (E (R.tyOf x T)) (R.tyOf x T) v at h
    change (OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false) ∨
      FunPlain O R T v
    unfold InputRead.tyOf at h h3
    cases hl : R.funTys.lookup x with
    | none =>
      rw [hl, Option.getD_none] at h h3
      rcases h with ⟨ho, ht, hf⟩ | h
      · have hc := h3.resolve_left (by simp [hf])
        rw [(varClosed_spec hc).2] at ho
        rw [hE T (varClosed_spec hc).1] at ht
        exact .inl ⟨ho, hasNA_of_has_type hO hTW T ht, hf⟩
      · exact .inr (funTyped_funPlain hO h)
    | some T' =>
      rw [hl, Option.getD_some] at h h3
      simp only [hl, Bool.and_eq_true] at hx
      have he := Inox.Lowered.tyEq_eq _ _ _ hx.1
      subst he
      rcases h with ⟨ho, ht, hf⟩ | h
      · have hc := (varClosed_spec (h3.resolve_left (by simp [hf]))).1
        by_cases hr : ∃ y B p, T' = .RefinementType y B p
        · obtain ⟨y, B, p, rfl⟩ := hr
          have hcl : closedIn 100 [] (.RefinementType y B p) = true := by simpa using hx.2
          rw [hE _ hcl] at ht
          rw [← varTy_peel] at hc ⊢
          exact .inl (typed_varTy hO hTW (fun _ _ _ => peel_not_ref _) ⟨fun _ _ => rfl, fun _ => rfl⟩ hc
            (ofTy_sigPlain (ofTy_peel _ ho)) (has_type_peel hO hTW _ ht) (by rw [isFnTy_peel]; exact hf))
        · exact .inl (typed_varTy hO hTW (fun y B p h => hr ⟨y, B, p, h⟩)
            ⟨fun A h => by subst h; exact hE _ (by simpa using hx.2), hE _⟩ hc ho ht hf)
      · cases T' with
        | SigmaType _ _ => simp [FunTypedE] at h
        | SetType _ => simp [FunTypedE] at h
        | RefinementType _ _ _ => simp [FunTypedE] at h
        | _ => exact .inr (funTyped_plain hO h)

/-- Whether `v` is of a proposition: one itself, or a call of a function whose body is one. -/
def InputRead.propValue (R : InputRead) (v : Expr) : Bool :=
  Inox.PropRead.isPropE v || match v with
    | .FunctionInvocation f _ _ =>
      R.funs.any fun | .FunDef g _ _ _ _ b => g == f && Inox.PropRead.isPropE b
    | _ => false

/-- The constraint `q` with the propositions that its lets name in the places of the names, and the
lambdas of the lets whose names are only compared. -/
def InputRead.inlineLets (R : InputRead) (q : Expr) : Expr :=
  Inox.PropLets.inlineProps (fun v => R.propValue v || v matches .Lambda _ _) (fun _ => false) 1000 q

/-- The variables of the input whose values are of type-checked closures, with their types: the
steps inside of the arguments of calls know these. -/
def InputRead.ctx (R : InputRead) : List (Id × Ty) :=
  R.vars.filterMap fun p => (R.vars.lookup p.1).bind fun T =>
    if ctxTy R.funs R.ctors R.sorts (R.tyOf p.1 T) then some (p.1, R.tyOf p.1 T) else none

/-- The instances of the functions that `e` calls (`gtOfU`), those of uninterpreted functions included, at
the types that the input declares. The steps of simplifications read the types of calls in them. -/
def InputRead.stepGt (R : InputRead) (e : Expr) : List (Callee × List Ty × List Ty × Ty) :=
  gtOfU R.unintTys R.funs R.ctors R.sorts e

/-- The entries of the constant lambdas from and to scalar types of the quantifiers of the constraints that
simplifications start from (`constEntriesOf`): where the oracle admits their closures, the quantifier steps drop
parameters of these types (`truthCheckX`). -/
def InputRead.constEntries (R : InputRead) : List (List Param × Expr × List Param) :=
  constEntriesOf (R.simps.map Prod.fst)

/-- The proposition `e` after the step `s`: a step in the operands of an extensional equality (`extStep`), one at any
position of a Boolean term, with the same results of functions (`boolStep`), or one to the literal that `e` is
wherever it is decided (`sameOperands`, or `Inox.ClosedEval.extDec` where the oracle has no opaque closures), whatever
the variables are. -/
def InputRead.stepEv (R : InputRead) (Γ : List (Id × Ty)) (s : Step) (e : Expr) : Option Expr :=
  ((((extStep R.ctors R.sorts R.stepGt R.funs Γ s e).or (boolStep R.ctors R.sorts R.stepGt R.funs Γ s e)).or
    (match s.pos, s.result with
      | [], .BooleanLiteral b =>
        if b && sameOperands R.ctors R.sorts R.stepGt R.funs R.extEq Γ e ||
            !R.exact && Inox.ClosedEval.extDec R.total R.extEq R.stepGt R.funs R.ctors R.sorts 100 .nil e == some b then
          some (.BooleanLiteral b) else none
      | _, _ => none)).or
    -- the quantifier steps over parameters of function types whose results have values, whose
    -- constant closures the oracle admits where it has no opaque closures (`truthCheckA`)
    (if !R.exact && truthCheckA R.ctors R.sorts 20 R.total s.rule [] e s.result then some s.result else none)).or
    -- those over parameters of functions from and to scalar types whose constant lambdas the oracle
    -- admits also where it has opaque closures (`truthCheckX`, `InputRead.constEntries`)
    (if truthCheckX (constOk R.constEntries) R.ctors R.sorts 20 R.total s.rule [] e s.result then some s.result else none)

theorem stepEv_refines {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hR : O.Respects) (R : InputRead)
    [Follow.AsmsSim R.program]
    (hTW : O.TypingWF R.program) (hNF : R.exact = false → O.NoOpaque R.program)
    (hL : ¬ O.NoOpaque R.program → O.AdmitsLams R.program R.constEntries) (hG : ∀ e, GTSub R.program (R.stepGt e)) (Γ : List (Id × Ty)) (s : Step)
    (e e' : Expr) (h : R.stepEv Γ s e = some e') (Fs : List Fact) :
    Inox.Closures.RefinesH O R.program (CtxH O R.program Γ) Fs e e' := by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  swap
  · split at h
    · next hc =>
      cases h
      intro fuel env r _ ⟨vars, henv, _⟩ ht
      exact truthCheckX_refines (P := R.program) hO hTW.toAnswered (admitsConstsAt_of hO hTW hL)
        (fun h => by simp [InputRead.program, h, partialFns]) hc fuel env r (fun _ h => nomatch h)
        (by subst henv; rfl) ht
    · cases h
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  swap
  · split at h
    · next hc =>
      cases h
      obtain ⟨hx, hc⟩ := (Bool.and_eq_true _ _).mp hc
      intro fuel env r _ ⟨vars, henv, _⟩ ht
      exact truthCheckA_refines (P := R.program) hO hTW (hNF (by simpa using hx))
        (fun h => by simp [InputRead.program, h, partialFns]) hc fuel env r (fun _ h => nomatch h)
        (by subst henv; rfl) ht
    · cases h
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact extStep_refines (P := R.program) hO hR hTW.toAnswered hG h Fs
    · exact boolStep_refines (P := R.program) hO hR hTW.toAnswered hG h Fs
  split at h
  swap
  · cases h
  next b _ _ =>
  split at h
  swap
  · cases h
  next h' =>
  cases h
  rcases Bool.or_eq_true _ _ ▸ h' with h | h
  · obtain ⟨rfl, h⟩ := (Bool.and_eq_true _ _).mp h
    exact sameOperands_true (P := R.program) hO hTW.toAnswered hEC hG
      (fun h => by simp [InputRead.program, h, IsExt]) h Fs
  obtain ⟨hx, h⟩ := (Bool.and_eq_true _ _).mp h
  rintro n _ r - ⟨vs, rfl, -⟩ hr
  cases Inox.ClosedEval.extDec_sound hO hR hTW.toAnswered hEC (hTW.admitsConsts (hNF (by simpa using hx))) (P := R.program) (tot := R.total) (fe := R.extEq)
    (by cases h : R.total <;> simp [InputRead.program, h, partialFns])
    (fun h => by simp [InputRead.program, h, IsExt]) hG 100 .nil e b (beq_iff_eq.mp h) n vs r
    (by simp [Inox.ClosedEval.RepE]) hr
  exact ⟨n, Inox.FMono.ftruth_of_bool (by rw [fevalA])⟩

/-- The constraint `q` with the values of the lets that a quantifier mentions in the places of their variables, and
without these lets (`openLetsAt`). The others stay: the query states the value of a let that nothing reads. -/
def InputRead.openLets (R : InputRead) (q : Expr) : Expr :=
  openLetsAt R.ctors R.sorts R.stepGt R.funs R.total R.ctx [] q

/-- The constraint `q` after the steps `ss` that keep where it holds and fails (`truthStepC`), each taken in `q`
or, failing that, where the lets that quantifiers mention are open (`openLetsAt`); the others are left out. -/
def InputRead.truthSteps (R : InputRead) (ss : List Inox.Simplified.Step) (q : Expr) : Expr :=
  ss.foldl (fun e s => match truthStepC R.funs R.ctors R.sorts R.total (s.pos.length + 1) s e with
    | some e' => e'
    | none => (truthStepC R.funs R.ctors R.sorts R.total (s.pos.length + 1) s
        (openLetsAt R.ctors R.sorts R.stepGt R.funs R.total R.ctx R.facts e)).getD e) q

/-- What the constraint `q` is after the steps of its simplification, if they hold, with the
propositions that its lets name in the places of the names, and the values of the lets that quantifiers
mention in theirs. Where the functions assume something about function values, as simplified code gives
function values that are only equivalent (`AsmsSim`), the steps only keep where it holds and fails
(`truthSteps`). -/
def InputRead.finalOf (R : InputRead) (q : Expr) : Expr :=
  R.inlineLets <| R.openLets (match R.simps.find? (fun p => exprEq 1000 p.1 q) with
    | some (_, ss) =>
      if asmsInvsFixed R.program then
        (stepsBodyXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.facts ss q).getD q
      else R.truthSteps ss q
    | none => q)

/-- The constraints after their simplifications, with the bodies of the calls of propositions with type
parameters in their places (`inlineCalls`). -/
def InputRead.final (R : InputRead) : List Expr := R.query.map fun q => inlineCalls R.funs (R.finalOf q)

/-- The constraints with the propositions that their lets name in the places of the names, before
their simplifications and after them. -/
def InputRead.queryProps (R : InputRead) : List Expr := R.query.flatMap fun q =>
  let q' := inlineCalls R.funs (R.finalOf q)
  if exprEq 1000 (R.inlineLets q) q' then [R.inlineLets q] else [R.inlineLets q, q']

/-- The propositions of `queryProps` hold where the constraints do, before their simplifications
and after them. -/
theorem queryProps_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {P : Program} {env : Env}
    (h : ∀ q ∈ R.query, ∃ n, ftruth noGraph O P n env q = .Ok true)
    (hf : ∀ q ∈ R.final, ∃ n, ftruth noGraph O P n env q = .Ok true) :
    ∀ q ∈ R.queryProps, ∃ n, ftruth noGraph O P n env q = .Ok true := by
  intro q hq
  obtain ⟨q0, hq0, hq⟩ := List.mem_flatMap.mp hq
  dsimp only at hq
  have h0 : ∃ n, ftruth noGraph O P n env (R.inlineLets q0) = .Ok true := by
    obtain ⟨n, hn⟩ := h q0 hq0
    exact ⟨n, Inox.PropLets.inlineProps_sound hO Inox.FLocal.asmC_local _ 1000 q0 env true hn⟩
  split at hq
  · rw [List.mem_singleton.mp hq]; exact h0
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact h0
    · rw [List.mem_singleton.mp hq]; exact hf _ (List.mem_map_of_mem hq0)

theorem openLets_refines {O : Oracle} (hO : O.Sound) (R : InputRead)
    (hTW : O.TypingWF R.program) (hG : ∀ e, GTSub R.program (R.stepGt e)) (q : Expr) :
    Inox.Closures.RefinesH O R.program (CtxH O R.program R.ctx) R.facts q (R.openLets q) := by
  exact fun fuel env r _ hH h => openLetsAt_refines (P := R.program) hO hTW hG
    (fun h => by simp [InputRead.program, h, partialFns]) R.ctx [] q fuel env r (by simp) hH h

theorem truthSteps_refines {O : Oracle} (hO : O.Sound) (hR : O.Respects) (R : InputRead)
    (hTW : O.TypingWF R.program) (hG : ∀ e, GTSub R.program (R.stepGt e)) :
    ∀ (ss : List Inox.Simplified.Step) (q : Expr),
      Inox.Closures.RefinesH O R.program (CtxH O R.program R.ctx) R.facts q (R.truthSteps ss q) := by
  have hC : ∀ {n s e e'}, truthStepC R.funs R.ctors R.sorts R.total n s e = some e' →
      Inox.Closures.RefinesH O R.program (CtxH O R.program R.ctx) R.facts e e' := fun h fuel env r _ _ hr =>
    truthStepC_ok (is := R.interps) (ft := if R.total then .TotalFunctions else .PartialFunctions) hO hR hTW.toAnswered
      (fun h => by simp [h]) _ _ _ _ h [] fuel env r (by simp) (by simp) hr
  intro ss
  induction ss with
  | nil => exact fun q => Inox.Closures.refinesH_of Inox.Closures.refinesT_refl
  | cons s ss ih =>
    intro q
    unfold InputRead.truthSteps
    rw [List.foldl_cons]
    refine refinesH_trans hO ?_ (ih _)
    split
    · next e' h => exact hC h
    · cases h : truthStepC R.funs R.ctors R.sorts R.total (s.pos.length + 1) s
          (openLetsAt R.ctors R.sorts R.stepGt R.funs R.total R.ctx R.facts q) with
      | none => exact Inox.Closures.refinesH_of Inox.Closures.refinesT_refl
      | some e' =>
        simp only [Option.getD_some]
        exact refinesH_trans hO (openLetsAt_refines (P := R.program) hO hTW hG
          (fun h => by simp [InputRead.program, h, partialFns]) R.ctx R.facts q) (hC h)

theorem finalOf_refines {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hR : O.Respects) (R : InputRead)
    (hTW : O.TypingWF R.program) (hNF : R.exact = false → O.NoOpaque R.program)
    (hL : ¬ O.NoOpaque R.program → O.AdmitsLams R.program R.constEntries) (hG : ∀ e, GTSub R.program (R.stepGt e)) (q : Expr) :
    Inox.Closures.RefinesH O R.program (CtxH O R.program R.ctx) R.facts q (R.finalOf q) := by
  unfold InputRead.finalOf
  refine refinesH_trans hO (refinesH_trans hO ?_ (openLets_refines hO R hTW hG _)) fun fuel env r _ _ h =>
    ⟨fuel, Inox.PropLets.inlineProps_sound hO Inox.FLocal.asmC_local _ 1000 _ env r h⟩
  split
  · next ss _ =>
    split
    swap
    · exact truthSteps_refines hO hR R hTW hG ss q
    next hfix =>
    have := Follow.asmsSim_of_fixed hfix
    cases h : stepsBodyXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.facts ss q with
    | none => exact Inox.Closures.refinesH_of Inox.Closures.refinesT_refl
    | some e =>
      simp only [Option.getD_some]
      exact stepsBodyXC_refines (P := R.program) hO hTW hR rfl
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, h, partialFns]) hG (stepEv_refines hO hEC hR R hTW hNF hL hG)
        R.ctx R.facts ss q e h
  · exact Inox.Closures.refinesH_of Inox.Closures.refinesT_refl

/-- The first step that `e` takes, outside the bodies of binders, to have no lets and no selections
of constructions, in at most `n` nested expressions: the let of a value for its variable, or the
argument that the selection gives. -/
def relaxStep (cs : List Constructor) : Nat → Expr → Option Inox.Simplified.Step
  | 0, _ => none
  | n + 1, e =>
    let kids := (List.range 12).firstM fun i => ((Inox.Closures.subAt [i] e).bind (relaxStep cs n)).map
      fun s => { s with pos := i :: s.pos }
    match e with
    | .Lambda _ _ | .Forall _ _ => none
    | .Let x v b => (Inox.Simplified.subst x v 1000 b).map fun _ =>
        ⟨"logic", [], Inox.Simplified.unlet 100 e⟩
    | .TupleSelect (.Tuple args) i => (Inox.Lowered.nthE args i).map fun a => ⟨"select", [], a⟩
    | .ADTSelector (.ADT c _ args) f => (match lookup_ctor cs c with
        | .Ok (.Constructor _ _ fields) =>
          (Inox.Lowered.pick fields args f).map fun a => ⟨"select", [], a⟩
        | _ => none) <|> kids
    | _ => kids

/-- `e` after at most `n` of the steps of `relaxStep`: it has the values that `e` has, but it may have
some where `e` gets stuck on a value that it doesn't read. -/
def relax (cs : List Constructor) (ss : List ADTSort) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match relaxStep cs 1000 e with
    | some s => match Inox.Simplified.stepsApply cs ss [] [s] e with
      | some e' => relax cs ss n e'
      | none => e
    | none => e

theorem relax_refines {O : Oracle} (hO : O.Sound) (R : InputRead) :
    ∀ (n : Nat) (e : Expr), Inox.Closures.RefinesT O R.program [] e (relax R.ctors R.sorts n e)
  | 0, _ => Inox.Closures.refinesT_refl
  | n + 1, e => by
    unfold relax
    split
    · split
      · next e' h =>
        exact Inox.Closures.refinesT_trans hO
          (Inox.Closures.refinesT_of (S := false) hO (Inox.Closures.refinesX_of
            (Inox.Simplified.stepsApply_refines (P := R.program) hO Inox.FLocal.asmC_local ⟨_, _, _, _, rfl⟩ [] _ e e' h))) (relax_refines hO R n e')
      · exact Inox.Closures.refinesT_refl
    · exact Inox.Closures.refinesT_refl

/-- The constraints after their simplifications (`final`), and, under partial functions, each of
them without its lets and its selections of constructions (`relax`) too, where the lowering of a
constraint keeps the values that may get stuck though only its truth matters. -/
def InputRead.finals (R : InputRead) : List Expr :=
  R.final ++ if R.total then [] else R.final.filterMap fun q =>
    (relaxStep R.ctors 1000 q).map fun _ => relax R.ctors R.sorts 100 q

/-- The constraints of `finals` hold where those of `final` do. -/
theorem finals_hold {O : Oracle} (hO : O.Sound) {R : InputRead} {env : Env}
    (h : ∀ e ∈ R.final, ∃ m, ftruth noGraph O R.program m env e = .Ok true) :
    ∀ e ∈ R.finals, ∃ m, ftruth noGraph O R.program m env e = .Ok true := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  split at he
  · cases he
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp he
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨m, hm⟩ := h q hq
  exact relax_refines hO R 100 q m env true (by simp) hm

/-- What the constraint `q` is after the steps of its simplification that hold, each where those
before it that hold have been taken, with the facts of the types of the variables. -/
def InputRead.partialOf (R : InputRead) (q : Expr) : Expr :=
  match R.simps.find? (fun p => exprEq 1000 p.1 q) with
  | some (_, ss) => if asmsInvsFixed R.program then
      stepsPartialXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.varFacts ss q else q
  | none => q

/-- The types of sets of a refinement whose predicate is `false`, whose only value is the empty
set. -/
def emptySetTy : Ty → Bool
  | .SetType (.RefinementType _ _ (.BooleanLiteral false)) => true
  | _ => false

/-- Whether the constraint `q` is that a variable of the input, of a type of `emptySetTy`, isn't
the empty set. -/
def InputRead.neEmpty (R : InputRead) : Expr → Bool
  | .Not (.Equals (.Variable x) (.FiniteSet [] _)) =>
    match R.vars.lookup x with
    | some T => emptySetTy (R.tyOf x T)
    | none => false
  | _ => false

/-- Whether a constraint of the input is, after the steps of its simplification that hold, one
that never evaluates to `true`, or one of `neEmpty`. -/
def InputRead.isFalse (R : InputRead) : Bool :=
  R.query.any fun q => neverIs R.total R.funs R.ctors R.sorts 1000 true (R.partialOf q) || R.neEmpty q

theorem bind_all_lookup : ∀ {xs : List Id} {as : List Value} {bs : List Binding} {x : Id}
    {w : Value}, bind_all xs as = .Ok bs → lookup_var bs x = .Ok w →
      (xs.zip as).lookup x = some w ∧ x ∈ xs ∧ w ∈ as
  | [], [], bs, x, w, h, hl => by
    simp only [bind_all, Result.Ok.injEq] at h; subst h; simp [lookup_var] at hl
  | [], _ :: _, _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, _, h, _ => by simp [bind_all] at h
  | y :: xs, a :: as, bs, x, w, h, hl => by
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      simp only [Result.Ok.injEq] at h
      subst h
      rw [lookup_var] at hl
      split at hl
      · next hx =>
        subst hx
        simp only [Result.Ok.injEq] at hl
        subst hl
        simp
      · next hx =>
        obtain ⟨h1, h2, h3⟩ := bind_all_lookup hbs hl
        refine ⟨?_, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
        simp only [List.zip_cons_cons, List.lookup_cons]
        rw [show (x == y) = false from by simpa using hx]
        exact h1
    · cases h
    · cases h

theorem empty_of_has_type {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {env : Env} {v : Value}
    {T : Ty} (hT : emptySetTy T = true) (h : O.has_type P env v T = true) :
    ∃ A, v = .SetV A [] := by
  match T, hT with
  | .SetType (.RefinementType y U (.BooleanLiteral false)), _ =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | SetV A xs =>
      cases xs with
      | nil => exact ⟨A, rfl⟩
      | cons x xs =>
        simp only [Bool.and_eq_true] at h
        have h1 := h.2.1
        (rw [(hTW.so hO).all_have_type] at h1 <;> try twf)
        simp only [Bool.and_eq_true] at h1
        have h2 := h1.1
        (rw [(hTW.so hO).has_type] at h2 <;> try twf)
        simp only [Bool.and_eq_true] at h2
        have h3 := h2.2
        rw [(hTW.so hO).holds _ _ _ (hTW.wf h3)] at h3
        simp [eval, value_holds] at h3
    | _ => simp at h

theorem forall₂_lookup {Q : Value → Ty → Prop} {f : Id × Ty → Ty} {x : Id} {w : Value} :
    ∀ {vars : List (Id × Ty)} {vs : List Value}, List.Forall₂ Q vs (vars.map f) →
      ((vars.map Prod.fst).zip vs).lookup x = some w →
        ∃ T, vars.lookup x = some T ∧ Q w (f (x, T))
  | [], [], _, h => by simp at h
  | (y, T) :: vars, v :: vs, hf, h => by
    simp only [List.map_cons, List.forall₂_cons] at hf
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h ⊢
    by_cases hx : x = y
    · subst hx
      simp only [beq_self_eq_true, Option.some.injEq] at h ⊢
      subst h
      exact ⟨T, rfl, hf.1⟩
    · rw [show (x == y) = false from by simpa using hx] at h ⊢
      exact forall₂_lookup hf.2 h

theorem emptySet_not_fn {T : Ty} (h : emptySetTy T = true) : isFnTy T = false := by
  cases T <;> simp [emptySetTy] at h; rfl

/-- A constraint of `neEmpty` doesn't evaluate to `true` where the variables have values of
their types. -/
theorem neEmpty_sound {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered) {vs : List Value}
    {bs : List Binding} {fuel : Int} {q : Expr} (hq : R.neEmpty q = true)
    {E : Ty → List Binding}
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2))
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    feval noGraph O R.program fuel (Env.Env [] bs) q ≠ .Ok (.BoolV true) := by
  match q, hq with
  | .Not (.Equals (.Variable x) (.FiniteSet [] B)), hq =>
    simp only [InputRead.neEmpty] at hq
    intro hv
    simp only [fevalA, feval_boolA, env_vars] at hv
    split at hv
    · next b hb =>
      split at hb
      · next u hu =>
        split at hu
        · next a ha =>
          obtain ⟨hz, -, -⟩ := bind_all_lookup hbs ha
          obtain ⟨T, hT, hw⟩ := forall₂_lookup hvs hz
          rw [hT] at hq
          simp only at hq
          rcases hw with hw | hw
          · obtain ⟨A, rfl⟩ := empty_of_has_type hO hTW hq hw.2.1
            simp only [feval_listA, set_insert_all] at hu
            rw [hO.value_eq] at hu
            simp only [hO.subset] at hu
            simp at hu
            subst hu
            simp at hb
            subst hb
            simp at hv
          · rw [emptySet_not_fn hq] at hw
            simp at hw
        · cases hu
        · cases hu
      · cases hb
      · cases hb
    · cases hv
    · cases hv

/-- The facts of `varFacts` hold where the variables have values of their types. -/
theorem varFacts_hold {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {vs : List Value} {bs : List Binding} {E : Ty → List Binding}
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2))
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) (n : Int) :
    ∀ f ∈ R.varFacts, f.Holds O R.program n (.Env [] bs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · exact Inox.Steps.Exact.boolFns_hold n _ f hf
  obtain ⟨p, -, hf⟩ := List.mem_flatMap.mp hf
  cases hT : R.vars.lookup p.1 with
  | none => simp [hT] at hf
  | some T =>
    simp only [hT, Option.map_some, Option.getD_some] at hf
    obtain ⟨v, hv, h⟩ := bind_lookup_typed (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs
      (by rw [List.map_map]; exact hbs) (by rw [List.map_map]; exact hvs) p.1 (R.tyOf p.1 T)
      (by rw [lookup_map_snd, hT]; rfl)
    have ht : O.has_type R.program (Env.Env [] (E (R.tyOf p.1 T))) v (R.tyOf p.1 T) = true :=
      h.elim (·.2.1) (·.1)
    refine Inox.Closures.tyFacts_hold (vars := E (R.tyOf p.1 T)) hO hTW (fun _ => rfl) ?_ hv f hf
    simp only [openAns, decide_eq_true_eq]
    intro hd
    exact absurd ((hTW.detC _ _ hd).symm.trans ht) (by simp)

/-- The variables of `ctx` have values of type-checked closures where they have values of their
types. -/
theorem ctx_hold {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {vs : List Value} {bs : List Binding} {E : Ty → List Binding}
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2))
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) : CtxH O R.program R.ctx (.Env [] bs) := by
  refine ⟨_, rfl, fun x U hx => ?_⟩
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp (ibVarTy_pair hx)
  obtain ⟨T, hT, hp⟩ := Option.bind_eq_some_iff.mp hp
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨hc, rfl, rfl⟩ := hp
  obtain ⟨v, hv, h⟩ := bind_lookup_typed (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs
    (by rw [List.map_map]; exact hbs) (by rw [List.map_map]; exact hvs) p.1 (R.tyOf p.1 T)
    (by rw [lookup_map_snd, hT]; rfl)
  have ht : O.has_type R.program (Env.Env [] (E (R.tyOf p.1 T))) v (R.tyOf p.1 T) = true :=
    h.elim (·.2.1) (·.1)
  refine ⟨v, hv, tcv_of_ctxTy (P := R.program) hO hTW hc (E := E (R.tyOf p.1 T)) ?_⟩
  simp only [openAns, decide_eq_true_eq]
  intro hd
  exact absurd ((hTW.detC _ _ hd).symm.trans ht) (by simp)

/-- The input has no solution where a constraint of it is, after the steps of its simplification
that hold, one that never evaluates to `true`: the steps keep the values of the constraints up to
closures, so at a Boolean they keep them; or where one is that a variable of a type of
`emptySetTy` isn't the empty set. -/
theorem no_input_solution_of_false {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hR : O.Respects)
    {R : InputRead} (hTW : O.TypingFull R.program) (hG : ∀ e, GTSub R.program (R.stepGt e))
    (hC : O.AdmitsConsts R.program)
    (h : R.isFalse = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs ⟨hvs, bs, hbs, hsol⟩
  obtain ⟨q, hq, hn⟩ := List.any_eq_true.mp h
  obtain ⟨n, hv⟩ := hsol q hq
  rw [Bool.or_eq_true] at hn
  rcases hn with hn | hn
  swap
  · refine neEmpty_sound hO hTW hn hvs hbs (Inox.FMono.ftruth_bool hv fun v hv => ?_)
    match q, hn with
    | .Not _, _ =>
      simp only [fevalA] at hv
      split at hv <;> first | (cases hv; exact ⟨_, rfl⟩) | cases hv
  have hr : Inox.Closures.RefinesH O R.program (CtxH O R.program R.ctx) R.varFacts q
      (R.partialOf q) := by
    unfold InputRead.partialOf
    split
    · split
      swap
      · exact Inox.Closures.refinesH_of Inox.Closures.refinesT_refl
      next hfix =>
      have := Follow.asmsSim_of_fixed hfix
      exact stepsPartialXC_refines (P := R.program) hO hTW hR rfl
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, h, partialFns]) hG (stepEv_refines hO hEC hR R hTW (fun _ => hTW.noOpaque) (fun h => absurd hTW.noOpaque h) hG)
        R.ctx R.varFacts _ q
    · exact Inox.Closures.refinesH_of Inox.Closures.refinesT_refl
  obtain ⟨m, hm⟩ := hr _ _ _ (varFacts_hold hO hTW hvs hbs _) (ctx_hold hO hTW hvs hbs) hv
  exact neverIs_sound hO hTW hC (P := R.program) (tot := R.total)
    (by cases h : R.total <;> simp [InputRead.program, h, partialFns]) 1000 true _ hn m bs hm

/-- The expression that a source expression of the simplifications assumes the typing of its
free variables of, and how many of them it assumes. -/
def untyped : Nat → Sexp → Nat × Sexp
  | n + 1, s@(.expr [.atom "assume", .expr [.expr [.atom "as", .atom ty, _], _, _], b]) =>
    if ty.startsWith "typing" then
      let (k, e) := untyped n b
      (k + 1, e)
    else (0, s)
  | _, e => (0, e)

/-- The position of a step, as a list of numbers. -/
def readPos : Sexp → Option (List Nat)
  | .expr ps => ps.mapM fun | .atom a => a.toNat? | _ => none
  | _ => none

/-- The steps of a source expression that the solver simplified, with positions in it under the
`k` assumptions of the typing of its variables, or nothing if one isn't read. -/
def readSteps (c : Ctx) (k : Nat) (steps : List Sexp) : Option (List Step) :=
  steps.mapM fun
    | .expr [.atom rule, pos, sub] => do
      let p ← readPos pos
      if p.take k != List.replicate k 2 then none
      let e ← (readExpr c 1000 sub).toOption
      pure ⟨rule, p.drop k, e⟩
    | _ => none

/-- The uninterpreted functions of the input without type parameters: their names, with the
sorts of their parameters and of their results. -/
def unintsOf (definitions : List Sexp) : List (String × List Sexp × Sexp) :=
  definitions.filterMap fun
    | .expr [.atom "declare-fun", .atom f, .expr ps, ret] => some (f, ps, ret)
    | _ => none

/-- `s`, `n` deep, where the calls of the uninterpreted functions `us` are applications of
variables of function values, which is how they are read: an uninterpreted function of the
input is a variable of the type of function values of its sorts, so that the solutions of the
input are of all its function values, and among them those of every interpretation of it. -/
def unintApps (us : List String) : Nat → Sexp → Sexp
  | 0, s => s
  | n + 1, .expr [.atom "as", .atom f, srt] =>
    if us.contains f then .atom f else .expr [.atom "as", .atom f, unintApps us n srt]
  | n + 1, .expr (.atom f :: a :: args) =>
    let args' := (a :: args).map (unintApps us n)
    if us.contains f then .expr (.expr [.atom "as", .atom "@", .atom "_"] :: .atom f :: args')
    else .expr (.atom f :: args')
  -- a function with type parameters, at its type arguments: a call `((as f S) args)`, or a constant
  -- `(as f S)`
  | n + 1, .expr (.expr [.atom "as", .atom f, srt] :: a :: args) =>
    if us.contains f then
      .expr (.expr [.atom "as", .atom "@", .atom "_"] :: .atom f :: (a :: args).map (unintApps us n))
    else .expr ((.expr [.atom "as", .atom f, srt] :: a :: args).map (unintApps us n))
  | n + 1, .expr items => .expr (items.map (unintApps us n))
  | _, s => s

/-- `s`, `n` deep, has the atom `a`. -/
def atomIn (a : String) : Nat → Sexp → Bool
  | 0, _ => false
  | _, .atom b => a == b
  | n + 1, .expr es => es.any (atomIn a n)

/-- The names that the refinements and the named components of the sort `s`, `n` deep, bind, in
order. -/
def sortBinders : Nat → Sexp → List String
  | 0, _ => []
  | n + 1, .expr (.atom "!" :: base :: .atom ":var" :: .atom y :: rest) =>
    sortBinders n base ++ [y] ++ rest.flatMap (sortBinders n)
  | n + 1, .expr items => items.flatMap (sortBinders n)
  | _, _ => []

/-- `s`, `n` deep, with the atoms of `xs` renamed by their positions. -/
def renameAtoms (xs : List String) : Nat → Sexp → Sexp
  | 0, s => s
  | _ + 1, .atom a => match xs.idxOf? a with
    | some i => .atom s!"$b{i}"
    | none => .atom a
  | n + 1, .expr items => .expr (items.map (renameAtoms xs n))

/-- The sorts are the same up to the names that they bind (`sortBinders`), which Inox gives anew at
each occurrence of a sort. -/
def sortEqv (s t : Sexp) : Bool :=
  renameAtoms (sortBinders 100 s) 100 s == renameAtoms (sortBinders 100 t) 100 t

/-- The sort `s`, `n` deep, without the names and the refinements of its parts: that of the type
that it erases to. -/
def eraseSort : Nat → Sexp → Sexp
  | 0, s => s
  | n + 1, .expr [.atom "!", base, .atom ":var", .atom _, .atom ":restrict", _]
  | n + 1, .expr [.atom "!", base, .atom ":var", .atom _] => eraseSort n base
  | n + 1, .expr items => .expr (items.map (eraseSort n))
  | _, s => s

/-- `vars`, inside of a `let` of the bindings `bs`, where `sortOf` gives the sorts of their values:
a variable that is bound to a value of no known sort has none. -/
def bindLetSorts (sortOf : Sexp → Option Sexp) (bs : List Sexp) (vars : List (String × Sexp)) :
    List (String × Sexp) :=
  (bs.filterMap fun
    | .expr [.atom x, v] => (sortOf v).map ((x, ·))
    | _ => none) ++
  vars.filter fun (y, _) => !bs.any fun
    | .expr [.atom x, _] => x == y
    | _ => false

/-- The sort of the term `s`, `n` deep, up to its erasure (`eraseSort`), where it can be told
without typing it: `vars` gives those of the variables, and of the results of the functions. -/
def sortOfTerm (vars : List (String × Sexp)) : Nat → Sexp → Option Sexp
  | 0, _ => none
  | _ + 1, .atom x => vars.lookup x
  | _ + 1, .expr [.atom "error", s, _] => some s
  | n + 1, .expr [.atom "ite", _, a, _] => sortOfTerm vars n a
  | n + 1, .expr [.atom "assume", _, a] => sortOfTerm vars n a
  | n + 1, .expr [.atom "let", .expr bs, a] =>
    sortOfTerm (bindLetSorts (sortOfTerm vars n) bs vars) n a
  -- a component of a tuple, whose sort the selection names
  | n + 1, .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], T], _] =>
    match eraseSort n T with
    | .expr (.atom "Tuple" :: cs) => i.toNat?.bind (cs[·]?)
    | _ => none
  -- a call of a function at its type parameters, at the sort of its result, which it names
  | _ + 1, .expr (.expr [.atom "as", .atom f, R] :: _) => (vars.lookup f).map fun _ => R
  | _ + 1, .expr (.atom f :: _ :: _) => vars.lookup f
  | _ + 1, _ => none

/-- The variables that the bindings `bs` of a quantifier bind, with their sorts. -/
def boundSorts (bs : List Sexp) : List (String × Sexp) :=
  bs.filterMap fun | .expr [.atom x, s] => some (x, s) | _ => none

/-- `s`, `n` deep, where the subterms of the left sides of `ps` are their right sides. -/
def sexpReplace (ps : List (Sexp × Sexp)) : Nat → Sexp → Sexp
  | 0, s => s
  | n + 1, s => match ps.lookup s with
    | some s' => s'
    | none => match s with
      | .expr items => .expr (items.map (sexpReplace ps n))
      | s => s

/-- Every mention of `f` in `s`, `n` deep, is at its type parameters `tps` themselves: it is
`(as f tps)`, or, as Inox writes the calls of uninterpreted functions with type parameters, under
the sort of its result, which is then `ret` itself (up to the names that it binds): a constant
`(as f ret)`, where each of `tps` is in `ret`, or a call `((as f ret) args)` whose arguments are of
the sorts `ps` of its parameters up to their erasures, as `vars` and the binders around it give them
for its variables, where each of `tps` is in `ret` or in `ps`. -/
def parUsesOk (f : String) (tps : List Sexp) (ps : List Sexp) (ret : Sexp)
    (vars : List (String × Sexp)) : Nat → Sexp → Bool
  | 0, _ => false
  | _, .atom a => a != f
  | n + 1, .expr [.atom "as", .atom g, .expr S] =>
    if g == f then (S.length == tps.length && (S.zip tps).all fun
        | (.atom a, .atom b) => a == b
        | _ => false) || (sortEqv (.expr S) ret && tps.all fun
          | .atom a => atomIn a 1000 ret
          | _ => false)
      else S.all (parUsesOk f tps ps ret vars n)
  | n + 1, .expr [.atom "as", .atom g, R] =>
    if g == f then sortEqv R ret && tps.all fun
        | .atom a => atomIn a 1000 ret
        | _ => false
      else parUsesOk f tps ps ret vars n R
  | n + 1, .expr [.atom q, .expr bs, b] =>
    if q == "forall" || q == "exists" || q == "lambda" then
      bs.all (parUsesOk f tps ps ret vars n) && parUsesOk f tps ps ret (boundSorts bs ++ vars) n b
    else if q == "let" then
      bs.all (parUsesOk f tps ps ret vars n) &&
        parUsesOk f tps ps ret (bindLetSorts (sortOfTerm vars 100) bs vars) n b
    else [.atom q, .expr bs, b].all (parUsesOk f tps ps ret vars n)
  | n + 1, .expr (.expr [.atom "as", .atom g, R] :: args) =>
    let atParams := args.length == ps.length && (args.zip ps).all fun (a, s) =>
      (sortOfTerm vars 100 a).any fun t => sortEqv (eraseSort 100 t) (eraseSort 100 s)
    let own := tps.all fun
      | .atom a => (ret :: ps).any (atomIn a 1000)
      | _ => false
    if g == f && atParams && own && sortEqv R ret then args.all (parUsesOk f tps ps ret vars n)
    else parUsesOk f tps ps ret vars n (.expr [.atom "as", .atom g, R]) &&
      args.all (parUsesOk f tps ps ret vars n)
  | n + 1, .expr items => items.all (parUsesOk f tps ps ret vars n)

/-- `s`, `n` deep, where the calls `((as f R) args)` in the predicates of refinements of an
uninterpreted function `f` with type parameters `tps`, on arguments of the sorts `ps` of its
parameters, name these type parameters: `((as f tps) args)`, the call at themselves. `gens` gives
the functions, and `vars` the sorts of the variables of the refinements around `s`. -/
def atTypeParams (gens : List (String × List Sexp × List Sexp)) :
    Nat → List (String × Sexp) → Sexp → Sexp
  | 0, _, s => s
  | n + 1, vars, .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] =>
    .expr [.atom "!", atTypeParams gens n vars base, .atom ":var", .atom y, .atom ":restrict",
      atTypeParams gens n ((y, base) :: vars) p]
  | n + 1, vars, .expr (.expr [.atom "as", .atom g, .atom R] :: args) =>
    let args' := args.map (atTypeParams gens n vars)
    let srt := match gens.lookup g with
      | some (tps, ps) =>
        if args.length == ps.length && (args.zip ps).all (fun (a, s) =>
              (sortOfTerm vars 100 a).any (· == s)) &&
            tps.all (fun t => ps.any (· == t)) then .expr tps else .atom R
      | none => .atom R
    .expr (.expr [.atom "as", .atom g, srt] :: args')
  | n + 1, vars, .expr items => .expr (items.map (atTypeParams gens n vars))
  | _, _, s => s

/-- The part of a certificate that its input is read from, with the calls that the table of the
input is about (`Table.oneInstance`): the other sections speak of the script. -/
def inputPart (certificate : Sexp) : Sexp :=
  .expr (["input", "simplifications", "source-symbols", "source-definitions"].flatMap
    (sectionOf certificate))

/-- The symbols, but those of the uninterpreted functions `us`, which are read as variables. -/
def unintTable (certificate : Sexp) (us : List String) (symbols : List Sexp) : Table :=
  (Table.of (symbols.filter fun | .expr (.atom a :: _) => !us.contains a | _ => true)).oneInstance
    (inputPart certificate)

/-- The pairs of the subterms where `a` and `b` differ, `n` deep: the outermost subterms at the
same position that aren't the same, where those around them have the same heads and as many
operands. -/
def sexpDiff : Nat → Sexp → Sexp → List (Sexp × Sexp)
  | n + 1, .expr (h :: xs), .expr (h' :: ys) =>
    if h == h' && xs.length == ys.length then
      (xs.zip ys).flatMap fun (x, y) => sexpDiff n x y
    else [(.expr (h :: xs), .expr (h' :: ys))]
  | _, a, b => if a == b then [] else [(a, b)]

/-- The variables that the quantifiers, lambdas and lets of `e` bind, with the types of the
parameters, `n` deep. -/
def binders : Nat → Expr → List (Id × Ty)
  | 0, _ => []
  | n + 1, e =>
    let go := binders n
    let goL (es : List Expr) := es.flatMap go
    let goP (es : List ExprPair) := es.flatMap fun | .ExprPair a b => go a ++ go b
    match e with
    | .Forall ps b | .Lambda ps b => ps.map (fun | .Param x T => (x, T)) ++ go b
    | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b
    | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b
    | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b
    | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b
    | .FPMax a b | .FPMin a b | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
    | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
    | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
    | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
    | .BagUnion a b | .BagDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b
    | .PropAssume a b | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b => go a ++ go b
    | .Application a es => go a ++ goL es
    | .UninterpretedCall _ _ es | .FunctionInvocation _ _ es | .ADT _ _ es | .And es | .Or es
    | .Tuple es | .FiniteSet es _ | .PropAnd es | .PropOr es => goL es
    | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c
    | .FPDiv a b c | .MapUpdated a b c | .MapMerge a b c | .PropIf a b c => go a ++ go b ++ go c
    | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
    | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
    | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
    | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
    | .FPIsNormal a | .FPIsSubnormal a | .TupleSelect a _ | .PropNot a =>
      go a
    | .FPFMA a b c d => go a ++ go b ++ go c ++ go d
    | .FiniteBag es _ => goP es
    | .FiniteMap es a _ _ => goP es ++ go a
    | _ => []

mutual
/-- The function types that occur in a type, and whether a datatype of it is at type arguments with
refinements. -/
def fnTysIn : Ty → List Ty × Bool
  | .RefinementType _ T _ | .SetType T | .BagType T => fnTysIn T
  | .MapType K V => (fnTysIn K).1 ++ (fnTysIn V).1 |> (·, (fnTysIn K).2 || (fnTysIn V).2)
  | .TupleType Ts => fnTysInL Ts
  | .ADTType _ Ts => ((fnTysInL Ts).1, (fnTysInL Ts).2 || !Inox.Lowered.tysEqB (erase_all Ts) Ts)
  | .FunctionType Ts U =>
    (.FunctionType Ts U :: (fnTysInL Ts).1 ++ (fnTysIn U).1, (fnTysInL Ts).2 || (fnTysIn U).2)
  | .PiType ps U =>
    (.PiType ps U :: (fnTysInP ps).1 ++ (fnTysIn U).1, (fnTysInP ps).2 || (fnTysIn U).2)
  | .SigmaType ps U => ((fnTysInP ps).1 ++ (fnTysIn U).1, (fnTysInP ps).2 || (fnTysIn U).2)
  | _ => ([], false)
/-- `fnTysIn` of each type. -/
def fnTysInL : List Ty → List Ty × Bool
  | [] => ([], false)
  | T :: Ts => ((fnTysIn T).1 ++ (fnTysInL Ts).1, (fnTysIn T).2 || (fnTysInL Ts).2)
/-- `fnTysIn` of the types of parameters. -/
def fnTysInP : List Param → List Ty × Bool
  | [] => ([], false)
  | .Param _ T :: ps => ((fnTysIn T).1 ++ (fnTysInP ps).1, (fnTysIn T).2 || (fnTysInP ps).2)
end

/-- The types that the expression `e` names: those of the variables that it binds, and, as a type of
their name, the calls and the constructors at their type arguments. -/
def tysNamed : Nat → Expr → List Ty
  | 0, _ => []
  | n + 1, e =>
    let go := tysNamed n
    match e with
    | .Forall ps b | .Lambda ps b => param_types ps ++ go b
    | .Let _ a b | .ExtEquals a b | .PropImplies a b | .PropAssume a b | .PropEquals a b => go a ++ go b
    | .PropNot a => go a
    | .PropIf c a b => go c ++ go a ++ go b
    | .PropAnd es | .PropOr es => es.flatMap go
    | .FunctionInvocation f tps es | .UninterpretedCall f tps es | .ADT f tps es =>
      .ADTType f tps :: es.flatMap go
    | .Application f es => go f ++ es.flatMap go
    | e => ((Inox.Halts.subs e).getD []).flatMap go

/-- Whether a type parameter occurs in a type of functions. -/
def hasTyVar (T : Ty) : Bool :=
  !tyEq 100 (Inox.TypeSubst.dsubst (fun _ => some .IntegerType) (erase T)) (erase T)

/-- The input `R` with `loosePats` and `looseArgs` of the types that occur in it, where functions are
total. -/
def InputRead.withLoose (R : InputRead) : InputRead :=
  if !R.total then R else
  let bodies := R.query ++ R.funs.map fun | .FunDef _ _ _ _ _ b => b
  let tys := R.vars.map (fun (x, T) => R.tyOf x T) ++ R.unintTys.map (·.2.2) ++
    (R.ctors.flatMap fun | .Constructor _ _ ps => param_types ps) ++
    (R.contracts.flatMap fun c => c.U :: param_types c.ps) ++ bodies.flatMap (tysNamed 1000)
  let (fns, args) := fnTysInL tys
  { R with
    looseArgs := args
    loosePats := (fns.filter fun T => !totalFnTy R.detTy T || args && hasTyVar T).map erase |>.foldl
      (fun Ts T => if Ts.any (tyEq 100 T) then Ts else Ts ++ [T]) [] }

/-- The position `p` in `s`, `n` deep, where `s` is read with the calls of the uninterpreted
functions `us` as applications (`unintApps`): an operand of such a call is one further, after the
function value that it applies. A sum or a product of more than two operands is read nested to the right. -/
def shiftPos (us : List String) : Nat → Sexp → List Nat → List Nat
  | n + 1, .expr xs, i :: p =>
    let is' := match xs with
      | .atom f :: _ | .expr [.atom "as", .atom f, _] :: _ =>
        if us.contains f && 1 ≤ i then [i + 1]
        else if ["+", "*", "bvadd", "bvmul"].contains f && 3 < xs.length && 1 ≤ i then
          List.replicate (i - 1) 2 ++ if i + 1 == xs.length then [] else [1]
        else [i]
      | _ => [i]
    is' ++ shiftPos us n (xs.getD i (.atom "")) p
  | _, _, p => p

/-- The step `s` of the simplification of `original`, with its position in `original` read with
the calls of the uninterpreted functions `us` as applications (`shiftPos`). -/
def shiftStep (us : List String) (original : Sexp) : Sexp → Sexp
  | .expr [rule, pos, sub] => match readPos pos with
    | some p => .expr [rule, .expr ((shiftPos us 1000 original p).map fun i => .atom (toString i)), sub]
    | none => .expr [rule, pos, sub]
  | s => s

/-- What the body of the function `f` is read with, among the definitions `defs`: as `c`, or, where
`f` has a type parameter, with it as the type of the elements, as `Inox.Input.funsOf` reads the
body in the definition. -/
def funCtx (defs : List Sexp) (c : Ctx) (f : String) : Ctx :=
  match defs.findSome? fun
    | .expr [.atom _, .expr [.atom "par", .expr [.atom a], .expr (.atom g :: .expr ps :: _)]] =>
      if g == f then some (a, ps) else none
    | _ => none with
  | some (a, ps) =>
    let sorts := ps.filterMap fun | .expr [.atom p, sort] => some (p, sort) | _ => none
    { c with table := { c.table with sorts := sorts ++ c.table.sorts }, params := a :: c.params,
             elem := some (.TypeParameter a) }
  | none => c

/-- `s` with `sub` at the position `p`. -/
def putAt (sub : Sexp) : List Nat → Sexp → Sexp
  | i :: p, .expr xs => .expr (xs.modify i (putAt sub p))
  | _ :: _, s => s
  | [], _ => sub

/-- The subterm of `s` at the position `p`. -/
def getAt : List Nat → Sexp → Sexp
  | i :: p, .expr xs => getAt p (xs.getD i (.atom ""))
  | _, s => s

/-- The position `p` in `s`, up to the first quantifier or lambda whose parameters it is in, or the first let whose
variable it is. -/
def exprPos : List Nat → Sexp → List Nat
  | i :: p, .expr xs =>
    match xs with
    | .atom "forall" :: _ | .atom "lambda" :: _ => if i == 1 then [] else i :: exprPos p (xs.getD i (.atom ""))
    | .atom "let" :: _ => match i, p with
      | 1, [_, 0] => []
      | _, _ => i :: exprPos p (xs.getD i (.atom ""))
    | _ => i :: exprPos p (xs.getD i (.atom ""))
  | p, _ => p

/-- The first conditional on `true` or `false` in `s`, `n` deep, with its position and the branch that it is. -/
def litIteIn : Nat → Sexp → Option (List Nat × Sexp)
  | 0, _ => none
  | _ + 1, .expr [.atom "ite", .atom "true", a, _] | _ + 1, .expr [.atom "ite", .atom "false", _, a] => some ([], a)
  | n + 1, .expr xs => (xs.zipIdx.findSome? fun (x, i) => (litIteIn n x).map fun q => (i :: q.1, q.2))
  | _, _ => none

/-- The steps, at most `n`, that make each conditional on `true` or `false` in the subterm `t` at the position `p`, but `t`
itself, the branch that it is. -/
def litIteSteps (p : List Nat) : Nat → Sexp → List (List Nat × Sexp)
  | 0, _ => []
  | n + 1, t => match litIteIn 1000 t with
    | some (i :: q, a) => (p ++ i :: q, a) :: litIteSteps p n (putAt a (i :: q) t)
    | _ => []

/-- The steps of the simplification of `s`. A step of the operands of a sum or a product may make conditionals on `true` or
`false` among them their branches as it groups them: these are steps of their own (`litIteSteps`). A step has the smallest subterm that it changes, which is
no expression where it only changes the parameters of a quantifier or the name of a let: it is then a step of
these. -/
def widenSteps : Sexp → List Sexp → List Sexp
  | s, .expr [rule, pos, sub] :: steps =>
    match readPos pos with
    | some p =>
      let s' := putAt sub p s
      let q := exprPos p s
      let pre := match getAt p s, sub with
        | .expr (.atom f :: xs), .expr (.atom g :: _) =>
          if f == g && ["+", "*", "bvadd", "bvmul"].contains f && (litIteIn 1000 sub).isNone then litIteSteps p 100 (.expr (.atom f :: xs)) else []
        | _, _ => []
      pre.map (fun q => .expr [rule, .expr (q.1.map fun i => .atom (toString i)), q.2]) ++ (if q.length < p.length then .expr [rule, .expr (q.map fun i => .atom (toString i)), getAt q s']
        else .expr [rule, pos, sub]) :: widenSteps s' steps
    | none => .expr [rule, pos, sub] :: widenSteps s steps
  | s, st :: steps => st :: widenSteps s steps
  | _, [] => []

/-- The steps `steps` of the simplification of `s`, with their positions read with the calls of
the uninterpreted functions `us` as applications (`shiftStep`), each in the expression that the
steps before it make of `s`: an earlier step can turn such a call into another position. -/
def shiftSteps (us : List String) : Sexp → List Sexp → List Sexp
  | s, .expr [rule, pos, sub] :: steps =>
    match readPos pos with
    | some p => shiftStep us s (.expr [rule, pos, sub]) :: shiftSteps us (putAt sub p s) steps
    | none => .expr [rule, pos, sub] :: shiftSteps us s steps
  | s, st :: steps => st :: shiftSteps us s steps
  | _, [] => []

/-- What the source expressions of the simplifications are read with. The sorts that `cIn` reads as type
parameters of the input are read as those here too, also those that no symbol of the sources declares. -/
def simpCtx (certificate : Sexp) (us : List String) (cIn : Ctx) : Ctx :=
  let st := unintTable certificate us (sectionOf certificate "source-symbols")
  let usorts := cIn.table.rows.filter fun (a, k, _) => k == "usort" && st.kind a == ""
  ⟨{ st with rows := (st.rows.map fun (a, k, d) =>
      if k == "sort" && cIn.table.kind a == "usort" then (a, "usort", d) else (a, k, d)) ++ usorts },
    [], some .IntegerType, fun _ => none⟩

/-- The source expressions of the simplifications, with their steps, whose symbols are those of
the sources. The names that the solver gives their subterms don't matter, since the steps are
checked on the expressions as they are read.

Where a source expression is the encoding of a constraint of the input (`encs`, pairs of the
encoded constraint and the constraint), as where an encoder rewrites a construct into a call of
a function of its own, it is also the constraint, read with the symbols of the input (`cIn`),
and the subterms of its steps where the encoding differs from the constraint are those of the
constraint: the steps rewrite the constraint as they rewrite its encoding, which they check.

The bodies of the functions, with the steps of their simplifications, are among them. -/
def readSimps (certificate : Sexp) (us : List String) (cIn : Ctx)
    (encs : List (Sexp × Sexp) := []) : List (Expr × List Step) :=
  let c := simpCtx certificate us cIn
  (sectionOf certificate "simplifications").flatMap fun
    | .expr [.atom "expression", _, original, .expr (.atom "names" :: _),
        .expr (.atom "steps" :: ss)] =>
      let ss := (shiftSteps us original (widenSteps original ss)).map (unintApps us 1000)
      let original := unintApps us 1000 original
      let (k, body) := untyped 100 original
      let read := match (readExpr c 1000 body).toOption, readSteps c k ss with
        | some e, some steps => [(e, steps)]
        | _, _ => []
      let transported := match encs.find? (fun (enc, q) => enc == body && enc != q) with
        | some (enc, q) =>
          let ps := sexpDiff 1000 enc q
          let ss := ss.map (sexpReplace ps 1000)
          match (readExpr cIn 1000 q).toOption, readSteps cIn k ss with
          | some e, some steps => [(e, steps)]
          | _, _ => []
        | none => []
      read ++ transported
    -- the body of a function, whose parameters have no typings around it
    | .expr (.atom "function" :: .atom f :: original :: rest) => rest.flatMap fun
      | .expr (.atom "steps" :: ss) =>
        let c := funCtx (sectionOf certificate "source-definitions") c f
        let ss := (shiftSteps us original (widenSteps original ss)).map (unintApps us 1000)
        match (readExpr c 1000 (unintApps us 1000 original)).toOption, readSteps c 0 ss with
        | some e, some steps => [(e, steps)]
        | _, _ => []
      | _ => []
    | _ => []

/-- The type of the sort `s`, `n` deep, where the predicate of a refinement may call functions
of the input, which `readSortTy` doesn't read. -/
def readRefSort (c : Ctx) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s => (Inox.Input.readSortTy c [] 100 s).orElse fun _ => match s with
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
      pure (.RefinementType y (← readRefSort c n base) (← (readExpr c 1000 p).toOption))
    | _ => none

/-- The type of a variable of the input of an uninterpreted sort, a symbol without a declaration,
which Inox reads as a type parameter, or of function values over those and primitive sorts. -/
def uninterpTy (t : Table) (s : Sexp) : Option Ty :=
  let un (a : String) : Bool := a.contains '!' && (t.kind a == "" || t.kind a == "usort")
  let base : Sexp → Option Ty := fun
    | .atom a => if un a then some (.TypeParameter a) else primTy (.atom a)
    | s => primTy s
  match s with
  | .atom a => if un a then some (.TypeParameter a) else none
  | .expr (.atom "->" :: xs) => do
    let Ts ← xs.mapM base
    match Ts.reverse with
    | U :: rest => pure (.FunctionType rest.reverse U)
    | [] => none
  | .expr [.atom "Array", k, v] => do pure (.MapType (← base k) (← base v))
  | .expr [.atom "Set", e] => do pure (.SetType (← base e))
  | _ => none

def orThrow {α : Type} (o : Option α) (why : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error why

/-- The predicate mentions no variable other than those of `xs` (`pureIn`), nor do the type
arguments of its calls. -/
def ownOnly (xs : List Id) (p : Expr) : Bool := pureIn xs p && argsNoRef p

/-- The sort `s`, without its refinements, is one of function values, of maps or of tuples. -/
def compSort (s : Sexp) : Bool :=
  match (peelRefs 100 s).1 with
  | .expr (.atom h :: _) => ["->", "Array", "Tuple"].contains h
  | _ => false

/-- The predicates of the refinements that `s` mentions, `n` deep. -/
def restrictions : Nat → Sexp → List Sexp
  | 0, _ => []
  | n + 1, .expr [.atom "!", base, .atom ":var", .atom _, .atom ":restrict", p] =>
    p :: restrictions n base
  | n + 1, .expr items => items.flatMap (restrictions n)
  | _, .atom _ => []

/-- Whether the function `f` is one of the program that the input is read as: the definitions
`definitions` of the input call it, or it is an uninterpreted function whose result is refined, or holds
refined values, as the calls of a variable of function values say nothing of the refinement, or one that takes or gives
function values, maps or tuples, as the variables of function values that are read don't. One that takes or gives
sets is read as a variable of function values, whose type the table of the solver's symbols gives (`fnHints`). One
with type parameters is one of these last two only where `par` holds: its interpretation isn't
linked, so that it is read as a variable of its type, whatever its result, where the input mentions it
at its type parameters only. -/
def calledIn (definitions : List Sexp) (f : String) (par : Bool := true) : Bool :=
  let rec mentions (f : String) : Nat → Sexp → Bool
    | 0, _ => true
    | _ + 1, .atom a => a == f
    | n + 1, .expr items => items.any (mentions f n)
  let refined : Sexp → Bool := fun s => !(restrictions 1000 s).isEmpty
  definitions.any fun d => match d with
    | .expr [.atom "declare-fun", .atom g, .expr ps@(_ :: _), ret] =>
      g == f && (refined ret || (ret :: ps).any compSort)
    | .expr [.atom "declare-fun", .expr [.atom "par", _, .expr [.atom g, .expr ps@(_ :: _), ret]]] =>
      g == f && par && (refined ret || (ret :: ps).any compSort)
    | .expr (.atom "declare-fun" :: _) => false
    | d => mentions f 1000 d

/-- The uninterpreted functions of the input that are read as variables, with the sorts of their
parameters and of their results: those that no definition calls (`calledIn`), as those that definitions
call are called in the program, where they have interpretations, since a body doesn't bind variables.
One with type parameters is read so, also where it takes or gives function values, where the input only
mentions it at these type parameters themselves (`parUsesOk`), which are then sorts of the input that no definition declares: it is the
function of these sorts. An instance of it that the input declares under another name is a use of it too, where the
instance is a function of the program. -/
def varUnints (input definitions : List Sexp) : List (String × List Sexp × Sexp) :=
  -- a function that a refinement calls is called in the program too
  let called := fun f => calledIn (definitions ++ input.flatMap (restrictions 1000)) f
  let constraints := input.filter fun | .expr (.atom "constraint" :: _) => true | _ => false
  -- the variables of the input, with their sorts
  let vars := input.flatMap fun
    | .expr (.atom "symbols" :: rows) => rows.filterMap fun
      | .expr [.atom x, .atom "variable", _, _, sort] => some (x, sort)
      | _ => none
    | _ => []
  -- and the sorts of the results of the functions
  let rets := definitions.filterMap fun
    | .expr [.atom "declare-fun", .expr [.atom "par", _, .expr [.atom f, _, ret]]]
    | .expr [.atom "declare-fun", .atom f, _, ret]
    | .expr (.atom "define-fun" :: .atom f :: .expr _ :: ret :: _) => some (f, ret)
    | _ => none
  let t := Table.of (input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => [])
  let calledInst (f : String) : Bool :=
    (unintsOf definitions).any fun (g, _, _) => g != f && t.id g == t.id f && called g
  (unintsOf definitions).filter (fun (f, _, _) => !called f) ++ definitions.filterMap fun
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps, .expr [.atom f, .expr ps, ret]]] =>
      if !calledIn (definitions ++ input.flatMap (restrictions 1000)) f false && !calledInst f &&
          constraints.all (parUsesOk f tps ps ret (vars ++ rets) 1000) then
        some (f, ps, ret) else none
    | _ => none

/-- The body that `n` checks of refinements of its value wrap, with their variables and predicates,
innermost first. -/
def peelPost : Nat → Expr → Option (Expr × List (Id × Expr))
  | 0, b => some (b, [])
  | n + 1, .Let y b (.Assume q (.Variable z)) | n + 1, .Let y b (.PropAssume q (.Variable z)) =>
    if y = z then (peelPost n b).map fun (b, qs) => (b, qs ++ [(y, q)]) else none
  | _, _ => none

/-- The parameters `ps`, the last of which is of its type where `p` holds of them. -/
def refineLast : List Param → Expr → Option (List Param)
  | [], _ => none
  | [.Param x T], p => some [.Param x (.RefinementType x T p)]
  | q :: ps, p => (refineLast ps p).map (q :: ·)

/-- The parameters `ps` of a function of the body `b`, at the arguments where its precondition holds:
only there does the body have a value. -/
def preParams (ps : List Param) : Expr → Option (List Param)
  | .Assume p _ | .PropAssume p _ => refineLast ps p
  | _ => some ps

/-- The refinements of the type mention no variable other than their own, or, in a dependent tuple, also
those of the components before them: a sort of function values whose refinements mention the variable of
a parameter is a dependent type, which this type doesn't say. -/
def closedRefs : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .RefinementType y B p => ownOnly [y] p && closedRefs n B
    | .FunctionType Ts U => Ts.all (closedRefs n) && closedRefs n U
    | .TupleType Ts => Ts.all (closedRefs n)
    | .SetType A | .BagType A => closedRefs n A
    | .MapType K V => closedRefs n K && closedRefs n V
    | .ADTType _ Ts => Ts.all (closedRefs n)
    -- a dependent tuple whose refinements of components mention those before them only
    | .SigmaType ps U =>
      let top (xs : List Id) (A : Ty) : Bool := match A with
        | .RefinementType y B p => ownOnly (y :: xs) p && closedRefs n B
        | A => closedRefs n A
      let (ok, xs) := ps.foldl (fun (ok, xs) (.Param x A) => (ok && top xs A, x :: xs)) (true, [])
      ok && top xs U
    | .PiType _ _ => false
    | _ => true

/-- The predicate of a refinement mentions the variables `xs` only: as `ownOnly`, with selections, and
with equalities, also those that sets and maps ask of their elements, where `eqs` says that those of function
values aren't propositions. The types of its literals mention no other variables (`closedRefs`). -/
def predIn (eqs : Bool) (xs : List Id) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .IntegerLiteral _ | .BooleanLiteral _ | .CharLiteral _ | .BVLiteral _ _ _ | .FractionLiteral _ _
    | .FPLiteral _ _ _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven | .RoundNearestTiesToAway
    | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
    | .Variable z => xs.contains z
    | .Not a | .UMinus a | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _ | .StringLength a
    | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
    | .BVToInt a | .IntToBV _ _ a =>
      predIn eqs xs n a
    | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .Implies a b | .Assume a b
    | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
    | .BVLShiftRight a b | .MapApply a b
    | .MultiplicityInBag a b | .BagAdd a b | .BagUnion a b | .BagIntersection a b | .BagDifference a b
    | .SetAdd a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b =>
      predIn eqs xs n a && predIn eqs xs n b
    | .Equals a b | .ElementOfSet a b | .SubsetOf a b => eqs && predIn eqs xs n a && predIn eqs xs n b
    | .IfExpr a b c | .SubString a b c | .MapUpdated a b c | .MapMerge a b c =>
      predIn eqs xs n a && predIn eqs xs n b && predIn eqs xs n c
    | .And es | .Or es | .Tuple es | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es =>
      es.all (predIn eqs xs n)
    | .ADT _ Ts es => Ts.all (closedRefs n) && es.all (predIn eqs xs n)
    | .FiniteSet es A => closedRefs n A && es.all (predIn eqs xs n)
    | .FiniteBag es A => closedRefs n A && es.all fun | .ExprPair a b => predIn eqs xs n a && predIn eqs xs n b
    | .FiniteMap es d K V => closedRefs n K && closedRefs n V && predIn eqs xs n d &&
      es.all fun | .ExprPair a b => predIn eqs xs n a && predIn eqs xs n b
    | .Application f es => predIn eqs xs n f && es.all (predIn eqs xs n)
    | .Let y a b => predIn eqs xs n a && predIn eqs (y :: xs) n b
    | .Forall ps b | .Lambda ps b => ps.all (fun | .Param _ A => closedRefs n A) &&
      predIn eqs (param_ids ps ++ xs) n b
    | _ => false

/-- The refinements of the type mention the variables `xs`, their own and those of the parameters
before them only (`predIn`). -/
def refsIn (eqs : Bool) : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, xs, T => match T with
    | .RefinementType y B p => refsIn eqs n xs B && predIn eqs (y :: xs) 100 p
    | .FunctionType Ts U => Ts.all (refsIn eqs n xs) && refsIn eqs n xs U
    | .PiType ps U | .SigmaType ps U =>
      let (ok, xs') := ps.foldl (fun (ok, xs) (.Param x A) => (ok && refsIn eqs n xs A, x :: xs))
        (true, xs)
      ok && refsIn eqs n xs' U
    | .TupleType Ts | .ADTType _ Ts => Ts.all (refsIn eqs n xs)
    | .SetType A | .BagType A => refsIn eqs n xs A
    | .MapType K V => refsIn eqs n xs K && refsIn eqs n xs V
    | _ => true

/-- The types of parameters of the dependent types that `readPiSort` reads: those that are not
tuples of function values. -/
def piParamTy (T : Ty) : Option Ty :=
  match T with
  | .TupleType Ts => if Ts.any isFnTy then none else some T
  | _ => some T

/-- The dependent type of function values that a sort `(-> P ... U)` reads as, where the
refinement of its result mentions the variables of its parameters: a parameter
`(! Int :var x :restrict q)` is the parameter `x`, an integer refined by `q`, which mentions `x`,
the parameters before it and the integer variables `outs` of the input only, `(! Int :var x)`
the parameter `x`, an integer, and a parameter `Int` is one of a name that no predicate mentions;
parameters of other sorts are read alike, where their predicates may select components of
variables (`ownOnly`). The names are distinct, and none is one of `outs`; the refinement of the result mentions them,
its own variable and `outs` only. -/
def readPiSort (c : Ctx) (outs : List Id) : Sexp → Option Ty
  | .expr (.atom "->" :: xs) => do
    let (ps, u) ← match xs.reverse with
      | u :: rest => some (rest.reverse, u)
      | [] => none
    let params ← ps.zipIdx.mapM fun
      | (.atom "Int", i) => some (Param.Param s!"$arg{i}" .IntegerType)
      | (.expr [.atom "!", .atom "Int", .atom ":var", .atom x], _) =>
        if outs.contains x then none else some (Param.Param x .IntegerType)
      | (.expr [.atom "!", .atom "Int", .atom ":var", .atom x, .atom ":restrict", q], i) => do
        let q' ← Inox.Input.readPure c (Inox.Input.readSortTy c [] 100) 100 q
        -- the parameters before it
        let before := (ps.take i).filterMap fun
          | .expr (.atom "!" :: _ :: .atom ":var" :: .atom z :: _) => some z
          | _ => none
        if ownOnly (x :: before ++ outs) q' then
          some (Param.Param x (.RefinementType x .IntegerType q'))
        else none
      -- parameters of other sorts, such as tuples of integers, whose refinements may select
      -- their components
      | (.expr [.atom "!", s, .atom ":var", .atom x, .atom ":restrict", q], i) => do
        let T ← piParamTy (← Inox.Input.readSortTy c [] 100 s)
        let q' ← Inox.Input.readPure c (Inox.Input.readSortTy c [] 100) 100 q
        let before := (ps.take i).filterMap fun
          | .expr (.atom "!" :: _ :: .atom ":var" :: .atom z :: _) => some z
          | _ => none
        if ownOnly (x :: before ++ outs) q' then
          some (Param.Param x (.RefinementType x T q'))
        else none
      | (.expr [.atom "!", s, .atom ":var", .atom x], _) => do
        let T ← piParamTy (← Inox.Input.readSortTy c [] 100 s)
        if outs.contains x then none else some (Param.Param x T)
      | (s, i) => do
        let T ← piParamTy (← Inox.Input.readSortTy c [] 100 s)
        some (Param.Param s!"$arg{i}" T)
    let U ← Inox.Input.readSortTy c [] 100 u
    match U with
    | .RefinementType y .IntegerType p =>
      if ownOnly (y :: param_ids params ++ outs) p && (y :: param_ids params).Nodup &&
          outs.all (fun o => !(y :: param_ids params).contains o) then
        some (.PiType params U)
      else none
    | _ => none
  | _ => none

/-- The kind of a sort of a tuple of the input, where it has the kinds of its components: the
integers, the Booleans and the reals, the sorts `isSort` holds of, named by `id`, and tuples of
these. -/
def tupSortKinds (isSort : String → Bool) (id : String → Id) (genData : Bool := false) :
    Nat → Sexp → Option LK
  | 0, _ => none
  | n + 1, s => match primTy s, s with
    | some .IntegerType, _ => some .int
    | some .BooleanType, _ | some .RealType, _ => some .prim
    | some _, _ => none
    | none, .atom a => if isSort a then some (.data (id a)) else none
    | none, .expr (.atom "Tuple" :: xs@(_ :: _)) =>
      (xs.mapM (tupSortKinds isSort id genData n)).map .tuple
    -- a datatype of type arguments, as `kindOf` reads it where `genData`
    | none, .expr (.atom a :: _ :: _) =>
      if genData && isSort a then some (.data (id a)) else none
    | none, _ => none

/-- The sort `(Bag A)` where Inox's bags are the datatype `b` of the encoder. -/
def renameBag (b : String) : Nat → Sexp → Sexp
  | 0, s => s
  | n + 1, .expr [.atom "Bag", a] => .expr [.atom b, renameBag b n a]
  | n + 1, .expr items => .expr (items.map (renameBag b n))
  | _, s => s

/-- The s-expressions of `text`, with the atoms that `names` renames. -/
def sexpsOf (names : List (String × String)) (text : String) : List Sexp :=
  match Logos.Sexp.Parser.sexp.run ("(" ++ text ++ ")") with
  | .ok (.expr items) =>
    items.map (sexpReplace (names.map fun (a, b) => (.atom a, .atom b)) 100)
  | _ => []

/-- The sort `s` is a datatype of the encoder's bags: a datatype of one type parameter whose one
constructor has one field, of a datatype of that type parameter. The equalities of the sources may be
those of quotients too. -/
def bagSortIn (sdefs : List Sexp) (s : String) : Bool :=
  sdefs.any fun
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom s', _]],
        .expr [.expr [.atom "par", .expr [.atom t],
          .expr [.expr [.atom _, .expr [.atom _, .expr [.atom _, .atom t']]]]]]] => s' == s && t' == t
    | _ => false

/-- The sort with an equality that is a datatype of the encoder's bags (`bagSortIn`). -/
def bagEqSort (sdefs : List Sexp) : Option String :=
  sdefs.findSome? fun
    | .expr [.atom "datatype-equality", .atom s, _] => if bagSortIn sdefs s then some s else none
    | _ => none

/-- The definitions of the encoder of bags that the definitions `sdefs` of the sources leave out,
since the script doesn't use them, with their symbols: the function of the invariant of the
datatype of the trees, and the datatype of the bags with its equality. They are of the first
datatype and the first recursive function, and nothing relies on this choice:
`Inox.BagInput.check` checks the definitions that it is given. -/
def missingBagDefinitions (sdefs : List Sexp) : List Sexp × List Sexp :=
  let tree := sdefs.findSome? fun
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom tree, _]],
        .expr [.expr [.atom "par", _, .expr [
          .expr (.atom node :: _ :: .expr (.atom left :: _) :: .expr (.atom right :: _) :: _),
          .expr (.atom elem :: .expr (.atom key :: _) :: .expr (.atom value :: _) :: _), _]]]] =>
      some [("Tree", tree), ("Node", node), ("left", left), ("right", right), ("Elem", elem),
        ("key", key), ("value", value)]
    | _ => none
  let get := sdefs.findSome? fun
    | .expr [.atom "define-fun-rec", .expr [.atom "par", _, .expr (.atom f :: .expr [_, _] :: _)]] =>
      some f
    | _ => none
  match tree, get with
  | some names, some get =>
    let names := ("get", get) :: names
    let inv := if sdefs.any fun
        | .expr [.atom "datatype-invariant", .atom _, .atom _] => true
        | _ => false
      then ([], [])
      else (sexpsOf names "
        (define-fun (par (T) (inv!bag ((b!inv (Tree T))) Bool
          (or (not ((as (_ is Elem) (Tree T)) b!inv)) (>= ((as value (Tree T)) b!inv) 0)))))
        (datatype-invariant Tree inv!bag)",
        sexpsOf [] "(inv!bag function \"inv!bag\" \"T\")")
    let bag := if (bagEqSort sdefs).isSome then ([], [])
      else (sexpsOf names "
        (declare-datatypes ((Bag!bag 1)) ((par (T) ((Of!bag (tree!bag (Tree T)))))))
        (define-fun-rec (par (T) (sameOn!bag
            ((keys!bag (Tree T)) (c1!bag (Tree T)) (c2!bag (Tree T))) Bool
          (ite ((as (_ is Node) (Tree T)) keys!bag)
            (and
              ((as sameOn!bag (T)) ((as left (Tree T)) keys!bag) c1!bag c2!bag)
              ((as sameOn!bag (T)) ((as right (Tree T)) keys!bag) c1!bag c2!bag))
            (ite ((as (_ is Elem) (Tree T)) keys!bag)
              (=
                ((as get (T)) ((as key (Tree T)) keys!bag) c1!bag)
                ((as get (T)) ((as key (Tree T)) keys!bag) c2!bag))
              true)))))
        (define-fun (par (T) (equals!bag ((b1!bag (Tree T)) (b2!bag (Tree T))) Bool
          (and
            ((as sameOn!bag (T)) b1!bag b1!bag b2!bag)
            ((as sameOn!bag (T)) b2!bag b1!bag b2!bag)))))
        (datatype-equality Bag!bag equals!bag)",
        sexpsOf [] "
        (Bag!bag sort \"Bag!bag\")
        (Of!bag constructor \"Of!bag\" \"Bag!bag\")
        (tree!bag selector \"Of!bag\" \"Bag!bag\" \"0\")
        (sameOn!bag function \"sameOn!bag\" \"T\")
        (equals!bag function \"equals!bag\" \"T\")")
    (inv.1 ++ bag.1, inv.2 ++ bag.2)
  | _, _ => ([], [])

/-- The certificate whose input is what the encoders make of it: the definitions of the sources
of the script, among which the datatypes and the functions of the encoder of bags, with those that
the script leaves out (`missingBagDefinitions`), the encoded constraints, and the sorts, constructors, selectors and functions of the sources. -/
def encodedInput (certificate : Sexp) : Sexp :=
  match certificate with
  | .expr sections =>
    let sdefs := sectionOf certificate "source-definitions"
    let ssyms := (sectionOf certificate "source-symbols").filter fun
      | .expr (_ :: .atom k :: _) =>
        k == "sort" || k == "constructor" || k == "selector" || k == "function" || k == "tester" ||
          k == "uninterpreted"
      | _ => false
    -- the type parameters of the definitions, which the input binds without a symbol
    let names (l : List Sexp) : List String := l.filterMap fun | .atom a => some a | _ => none
    let bound : List String := sdefs.flatMap fun
      | .expr (_ :: .expr (.atom "par" :: .expr tps :: _) :: _) => names tps
      | .expr [.atom "declare-datatypes", _, .expr ds] => ds.flatMap fun
        | .expr (.atom "par" :: .expr tps :: _) => names tps
        | _ => []
      | _ => []
    let ssyms := ssyms.filter fun
      | .expr (.atom a :: .atom "sort" :: _) => !bound.contains a
      | _ => true
    -- the bodies of the functions as the encoders make them, before their simplifications
    let bodies : List (String × Sexp) := (sectionOf certificate "input").filterMap fun
      | .expr [.atom "function", .expr (.expr [.atom "as", .atom f, _] :: _), .expr [.atom "encoded", e]]
      | .expr [.atom "function", .expr (.atom f :: _), .expr [.atom "encoded", e]] => some (f, e)
      | _ => none
    -- the encoders' own functions (those that the definitions of the input don't define) don't
    -- check the refinements of their results: `Inox.BagInput.check` relates their bodies, as they
    -- are, to the operations of the input
    let inputDefs : List Sexp := sections.foldr (init := []) fun
      | .expr (.atom "input" :: items), acc => items.foldr (init := acc) fun
        | .expr (.atom "definitions" :: ds), acc => ds ++ acc
        | _, acc => acc
      | _, acc => acc
    let ofInput (f : String) : Bool := inputDefs.any fun
      | .expr [_, .expr [.atom "par", _, .expr (.atom g :: _)]] => g == f
      | .expr (_ :: .atom g :: _) => g == f
      | _ => false
    let ret (f : String) (r : Sexp) : Sexp := if ofInput f then r else (peelRefs 100 r).1
    let withBody : Sexp → Sexp := fun
      | .expr [.atom d, .expr [.atom "par", tps, .expr [.atom f, ps, r, b]]] =>
        .expr [.atom d, .expr [.atom "par", tps,
          .expr [.atom f, ps, ret f r, (bodies.lookup f).getD b]]]
      | .expr [.atom d, .atom f, ps, r, b] =>
        if d == "define-fun" || d == "define-fun-rec" then
          .expr [.atom d, .atom f, ps, ret f r, (bodies.lookup f).getD b]
        else .expr [.atom d, .atom f, ps, r, b]
      | d => d
    let sdefs := sdefs.map withBody
    -- the definitions of the encoders of one type parameter name it as their first datatype of one does,
    -- which renames a bound name only. Those of the input keep the names that the input gives them
    let made := Inox.Input.encoderSymbols certificate
    let tp0 : Option Sexp := sdefs.findSome? fun (d : Sexp) => match d with
      | .expr [.atom "declare-datatypes", .expr [.expr [.atom s, _]],
          .expr [.expr [.atom "par", .expr [t], _]]] => if made.contains s then some t else none
      | _ => none
    let ofEncoder : Sexp → Bool := fun
      | .expr [.atom "declare-datatypes", .expr [.expr [.atom s, _]], _]
      | .expr [.atom _, .expr [.atom "par", _, .atom _, .expr (.atom s :: _), _]]
      | .expr [.atom _, .expr [.atom "par", _, .expr (.atom s :: _)]] => made.contains s
      | _ => false
    let rename (t0 : Sexp) (d : Sexp) : Sexp := match d with
      | .expr [.atom "declare-datatypes", sorts, .expr [.expr [.atom "par", .expr [t], ctors]]] =>
        if t == t0 then d else
        .expr [.atom "declare-datatypes", sorts,
          .expr [.expr [.atom "par", .expr [t0], sexpReplace [(t, t0)] 100 ctors]]]
      | .expr [.atom k, .expr (.atom "par" :: .expr [t] :: rest)] =>
        if t == t0 then d else
        .expr [.atom k, .expr (.atom "par" :: .expr [t0] :: rest.map (sexpReplace [(t, t0)] 100))]
      | d => d
    let sdefs := match tp0 with
      | some t0 => sdefs.map fun d => if ofEncoder d then rename t0 d else d
      | none => sdefs
    -- the invariant of a datatype of an encoder that is a function of one parameter of the same body. Those
    -- of the datatypes of the input are read as they are in the input
    let sdefs := sdefs.map fun
      | d@(.expr [.atom "datatype-invariant",
          .expr [.atom "par", tps, .atom p, .expr (.atom sort :: _), body]]) =>
        if !made.contains sort then d else
        match sdefs.findSome? (fun
          | .expr [.atom _, .expr [.atom "par", tps', .expr [.atom f, .expr [.expr [.atom p', _]], _, b]]] =>
            if tps' == tps && p' == p && b == body then some f else none
          | _ => none) with
        | some f => .expr [.atom "datatype-invariant", .atom sort, .atom f]
        | none => d
      | d => d
    -- the uninterpreted functions with type parameters at type arguments, which the printer of the
    -- sources declares for the steps of the script (`Inox.Input.instInput`), where neither the encoded
    -- constraints nor the other definitions mention them: the encoded input doesn't have them
    let encs : List Sexp := (sectionOf certificate "input").filterMap fun
      | .expr [.atom "constraint", _, .expr [.atom "encoded", e]] => some e
      | _ => none
    let atInst (f : String) : Bool := (sectionOf certificate "source-symbols").any fun
      | .expr [.atom g, .atom "uninterpreted", _, .expr (_ :: _)] => g == f
      | _ => false
    let sdefs := sdefs.filter fun d => match d with
      | .expr [.atom "declare-fun", .atom f, _, _] =>
        !atInst f || encs.any (atomIn f 1000) || sdefs.any fun d' => d' != d && atomIn f 1000 d'
      | _ => true
    let (missing, symbols) := missingBagDefinitions sdefs
    let sdefs := sdefs ++ (match tp0 with
      | some t0 => missing.map (rename t0)
      | none => missing)
    let ssyms := ssyms ++ symbols
    -- the datatype of the bags is the one with an equality of the encoder's bags
    let b := (bagEqSort sdefs).getD "Bag"
    .expr (sections.map fun
      | .expr (.atom "input" :: items) => .expr (.atom "input" :: items.map fun
        | .expr (.atom "definitions" :: _) => .expr (.atom "definitions" :: sdefs)
        | .expr [.atom "constraint", _, .expr [.atom "encoded", e]] =>
          .expr [.atom "constraint", e, .expr [.atom "encoded", e]]
        | .expr (.atom "symbols" :: rows) =>
          .expr (.atom "symbols" :: ssyms ++ rows.map fun row =>
            -- the predicates of the types of the variables are encoded as the sources give them
            match row with
            | .expr [.atom x, .atom "variable", n, d, _] =>
              match (sectionOf certificate "source-symbols").findSome? (fun
                | .expr [.atom y, .atom "variable", _, _, s] => if y == x then some s else none
                | _ => none) with
              | some s => if Lowering.Tables.mentionsAtom ":restrict" s then .expr [.atom x, .atom "variable", n, d, s]
                else renameBag b 100 row
              | none => renameBag b 100 row
            | _ => renameBag b 100 row)
        | s => s)
      | s => s)
  | s => s

/-- The type of the sort `s0` of the elements of a set or a map, without its refinements, with the
type parameter of an uninterpreted sort for one that `ekOf` has no kind for: datatypes of `t` not
bound in `B`, and tuples, sets and maps. -/
def elemOfSexp (t : Table) (B : List Id) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s0 =>
    let s := (peelRefs 100 s0).1
    match Inox.Input.fpSortTy s with
    | some T => some T
    | none => match primTy s, s with
    | some T, _ => some T
    | none, .atom "Char" => some .CharType
    | none, .atom "UnitTuple" => some .UnitType
    | none, .atom "String" => some .StringType
    | none, .atom a =>
      if !B.contains a && t.kind a == "sort" then some (.ADTType (t.id a) []) else none
    | none, .expr [.atom "Set", a] => (elemOfSexp t B n a).map .SetType
    | none, .expr [.atom "Array", a, b] => do
      pure (.MapType (← elemOfSexp t B n a) (← elemOfSexp t B n b))
    | none, .expr (.atom "Tuple" :: xs) => (xs.mapM (elemOfSexp t B n)).map .TupleType
    | none, _ => none

/-- The kinds of the parameters and the results of the functions of an input (`InputRead.sigs`),
as `readInputKinds` gives them: with `setKinds`, those of the functions of sets and maps are the
kinds of sets and maps, and with `genData`, those
of the instances of datatypes with type parameters are the kinds of their datatypes. -/
abbrev SigsAt := Bool → Bool → Except String (List (Id × List LK × LK))

/-- The name and the sort of a parameter `(x s)` of an uninterpreted function, where it is named:
`x` is neither the constructor of a sort of collections nor a sort of the input, whose
applications to a type, such as `(Set Int)`, are of the same shape. -/
def namedParam (t : Inox.Input.Table) : Sexp → Option (String × Sexp)
  | .expr [.atom x, s] =>
    if x.contains '!' && (t.kind x == "" || t.kind x == "variable") then some (x, s) else none
  | _ => none

/-- The parameters of an uninterpreted function of the result `ret`, by their names, where its
type is a dependent one: where all of them are named, or where the result is refined and none is,
which its refinement then doesn't mention and which are of names that no input has. -/
def namedParams (t : Inox.Input.Table) (ps : List Sexp) (ret : Sexp) :
    Option (List (String × Sexp)) :=
  match ps.mapM (namedParam t), ret with
  | some nps, _ => some nps
  | none, .expr (.atom "!" :: _) =>
    if ps.all fun p => (namedParam t p).isNone then
      some (ps.zipIdx.map fun (s, i) => (s!"$arg{i}", s))
    else none
  | none, _ => none

/-- The symbols of a sort that may name sorts, `n` deep: those of its applications and its
operands, and of the base of a refinement, whose predicate names variables. -/
def sortAtoms : Nat → Sexp → List String
  | 0, _ => []
  | _ + 1, .atom a => [a]
  | n + 1, .expr (.atom "!" :: base :: _) => sortAtoms n base
  | n + 1, .expr l => l.flatMap (sortAtoms n)

/-- The sorts of the parameters of the quantifiers in `s`, `n` deep. -/
def binderSorts : Nat → Sexp → List String
  | 0, _ => []
  | n + 1, .expr [.atom q, .expr ps, b] =>
    (if q == "forall" || q == "exists" then ps.flatMap fun
      | .expr [_, srt] => sortAtoms 100 srt
      | _ => []
    else []) ++ (ps.flatMap (binderSorts n)) ++ binderSorts n b
  | n + 1, .expr l => l.flatMap (binderSorts n)
  | _, _ => []

/-- The sorts that the variables and the functions of the input are of and that no symbol of
the table declares, such as those of `(declare-sort S 0)`: Inox reads them as type parameters
that no definition binds, of the variables (`uninterpTy`) as of the parameters and results of
the functions and of the uninterpreted functions `unints` that are variables, and of the
parameters of the quantifiers of the constraints `cs`, such as `T` of `(declare-type-var T)` in
`(exists ((c (Box T))) ...)`. The type parameters of a function are its own. -/
def undeclaredSorts (t : Table) (symbols definitions : List Sexp)
    (unints : List (String × List Sexp × Sexp)) (cs : List Sexp := []) : List String :=
  let ofVars := symbols.flatMap fun
    | .expr [.atom _, .atom "variable", _, _, s] => sortAtoms 100 s
    | _ => []
  let ofVars := ofVars ++ cs.flatMap (binderSorts 1000)
  let ofFuns := (Inox.Input.funsOf ⟨t, [], some .IntegerType, fun _ => none⟩ definitions).flatMap fun f =>
    ((f.ret :: f.sorts).flatMap (sortAtoms 100)).filter (!f.tparams.contains ·)
  let ofUnints := unints.flatMap fun (_, ps, ret) => (ret :: ps).flatMap (sortAtoms 100)
  ((ofVars ++ ofFuns ++ ofUnints).filter fun a => a.contains '!' && t.kind a == "").eraseDups

/-- The sorts of the fields of the datatypes of the input that no symbol of the table declares, but the type
parameters of the datatypes: uninterpreted sorts, as those of `undeclaredSorts`. -/
def undeclaredFields (t : Table) (definitions : List Sexp) : List String :=
  let ofCtors (cs : List Sexp) : List String := cs.flatMap fun
    | .expr (_ :: fields) => fields.flatMap fun
      | .expr [_, s] => sortAtoms 100 s
      | _ => []
    | _ => []
  let atoms := definitions.flatMap fun
    | .expr [.atom "declare-datatypes", _, .expr ds] => ds.flatMap fun
      | .expr [.atom "par", .expr tps, .expr cs] =>
        (ofCtors cs).filter fun a => tps.all fun | .atom b => a != b | _ => true
      | .expr cs => ofCtors cs
      | _ => []
    | _ => []
  (atoms.filter fun a => a.contains '!' && t.kind a == "").eraseDups

/-- The name of the variable that says that the uninterpreted function `c` without parameters has no value. -/
def failsName (c : String) : String := c ++ "$fails"

/-- The atoms of `s` that are of `cs` read under the assumption that their functions have values. -/
partial def assumeValues (cs : List String) : Sexp → Sexp
  | .atom a => if cs.contains a then .expr [.atom "assume", .expr [.atom "not", .atom (failsName a)], .atom a] else .atom a
  | .expr es => .expr (es.map (assumeValues cs))

/-- The uninterpreted functions without parameters of the input whose calls may have no value, those that its
constraints call: where functions are partial, their interpretations may get stuck or diverge. -/
def failingConsts (certificate : Sexp) : List String :=
  if (sectionOf certificate "simplifications").contains (.expr [.atom "function-types", .atom "total"]) then [] else
  let input := sectionOf certificate "input"
  let consts := input.flatMap fun
    | .expr (.atom "definitions" :: ds) => ds.filterMap fun
      | .expr [.atom "declare-fun", .atom c, .expr [], _] => some c
      | _ => none
    | _ => []
  if consts.isEmpty then [] else
  let atoms : Std.HashSet String := Std.HashSet.ofList <| input.flatMap fun
    | .expr (.atom "constraint" :: es) => es.flatMap atomsS
    | _ => []
  consts.filter atoms.contains

/-- The certificate that the input is read from, where the constraints call each function `c` of `failingConsts` as
`(assume (not c$fails) c)`, of a variable `c$fails` of its own. An uninterpreted function without parameters is read as a variable of its
type (`varUnints`), which has a value: with this one, which is true where the interpretation of `c` has none, the solutions of the
input are those of its constraints at all interpretations. Where a definition calls `c`, its interpretation is that
of the program, and `c$fails` is false in the solutions that this gives. The steps of the simplifications of
the constraints rewrite these calls as they rewrite the constraints. -/
def guardConstants (certificate : Sexp) : Sexp :=
  let cs := failingConsts certificate
  if cs.isEmpty then certificate else
  let rows : List Sexp := cs.map fun c =>
    let d := .atom ("\"" ++ failsName c ++ "\"")
    .expr [.atom (failsName c), .atom "variable", d, .atom "\"Boolean\"", .atom "Bool"]
  match certificate with
  | .expr sections => .expr (sections.map fun
    | .expr (.atom "input" :: items) => .expr (.atom "input" :: items.map fun
      | .expr (.atom "constraint" :: es) => .expr (.atom "constraint" :: es.map (assumeValues cs))
      | .expr (.atom "symbols" :: ss) => .expr (.atom "symbols" :: rows ++ ss)
      | item => item)
    | .expr (.atom "source-symbols" :: ss) => .expr (.atom "source-symbols" :: rows ++ ss)
    | .expr (.atom "simplifications" :: items) => .expr (.atom "simplifications" :: items.map fun
      | .expr (.atom "expression" :: es) => .expr (.atom "expression" :: es.map (assumeValues cs))
      | item => item)
    | section_ => section_)
  | s => s

/-- An uninterpreted function with parameters, as a variable of function values, of its type. -/
def readUnintFunTy (certificate : Sexp) (t : Table) (c : Ctx) (q : String × List Sexp × Sexp) :
    Except String (Option (Id × Ty)) :=
  match q with
  | (f, ps, ret) => do
    if ps.isEmpty then return none
    let why := s!"the uninterpreted function {f} is of sorts that aren't read"
    let named := namedParams t ps ret
    -- a sort of the input that no definition declares is a type parameter (`uninterpTy`)
    let sortTy (s : Sexp) : Option Ty := (readRefSort c 100 s).orElse fun _ =>
      match s with
      -- the unit type, whose value is lowered to the empty tuple
      | .atom "UnitTuple" => some .UnitType
      | .atom _ => uninterpTy t s
      -- a tuple with components of sorts that no definition declares
      | .expr (.atom "Tuple" :: _) => Inox.Input.readSortTy c
          ((sortAtoms 100 s).filter fun a => a.contains '!' && t.kind a == "") 100 s
      | _ => none
    let U ← orThrow (sortTy ret) why
    let T ← match named with
      | some nps => do
        let ts ← orThrow (nps.mapM fun (x, s) => (sortTy s).map (Param.Param x)) why
        pure (Ty.PiType ts U)
      | none => do
        let T := Ty.FunctionType (← orThrow (ps.mapM sortTy) why) U
        -- or, as the sorts of the variables of function values are (`varFunTys`), one whose
        -- refinements mention their own variables and those of the components before them, such
        -- as a dependent tuple
        let eqs := !(sectionOf certificate "simplifications").contains
          (.expr [.atom "function-equality", .atom "none"])
        if closedRefs 100 T || refsIn eqs 100 [] T then pure T else throw why
    pure (some (f, T))

/-- The uninterpreted functions with parameters, as variables of function values, of their types (`funTys` of
`readInputKindsRaw`). -/
def readUnintFunTys (certificate : Sexp) (t : Table) (c : Ctx) (unints : List (String × List Sexp × Sexp)) :
    Except String (List (Id × Ty)) :=
  unints.filterMapM (readUnintFunTy certificate t c)

/-- An uninterpreted function without parameters, as a variable of the sort of its result. -/
def readUnintVar (q : String × List Sexp × Sexp) : Option (String × Sexp) :=
  match q with
  | (f, ps, ret) => if ps.isEmpty then some (f, ret) else none

/-- The uninterpreted functions without parameters, as variables of the sorts of their results. -/
def readUnintVars (unints : List (String × List Sexp × Sexp)) : List (String × Sexp) :=
  unints.filterMap readUnintVar

/-- A variable of function values, of its type, where its sort is one of function values. -/
def readVarFunTy (c : Ctx) (extEqs : Bool) (intVars : List Id) (funTys : List (Id × Ty)) (p : String × Sexp) :
    Option (Id × Ty) :=
  match p with
  | (x, s) =>
    -- of a refinement of a sort of function values, that sort, whose refinements `refinedVars`
    -- reads as constraints
    let s := (peelRefs 100 s).1
    -- the type as it is written, where its refinements mention the integer variables of the input
    -- and the uninterpreted functions that are read as variables of function values (`funTys`)
    let written (T : Ty) : Option (Id × Ty) :=
      if refsIn (!extEqs) 100 (intVars ++ funTys.map (·.1)) T then some (x, T) else none
    match primTy s, Inox.Input.readSortTy c [] 100 s with
    | none, some (.FunctionType Ts U) =>
      if closedRefs 100 (.FunctionType Ts U) then some (x, .FunctionType Ts U)
      -- as the typing symbols of its sort read it, and not as a dependent type
      else (written (.FunctionType Ts U)).orElse fun _ => (readPiSort c intVars s).map fun T => (x, T)
    | none, some (.PiType ps U) =>
      ((readPiSort c intVars s).map fun T => (x, T)).orElse fun _ => written (.PiType ps U)
    | _, _ => none

/-- The types of the variables of function values, whose results may be refined (`varFunTys` of
`readInputKindsRaw`). -/
def readVarFunTys (c : Ctx) (extEqs : Bool) (intVars : List Id) (funTys : List (Id × Ty))
    (declared : List (String × Sexp)) : List (Id × Ty) :=
  declared.filterMap (readVarFunTy c extEqs intVars funTys)

/-- A variable of a refined sort, of the type that the checker reads it at, and its refinements as a constraint,
whose predicates may also mention the other variables `outs` of the input, which the constraint reads as it reads
them elsewhere. -/
def readRefinedVar (c : Ctx) (t : Table) (extEqs : Bool) (outs : List Id) (p : String × Sexp) :
    Option (String × Ty × Expr) :=
  match p with
  | (x, s) => do
    -- a function that is a component of a tuple is of its type, where the refinements in it don't mention other
    -- components, as those of tuples without refined components are
    let fnTy (T : Ty) : Ty := match s with
      | .expr (.atom "Tuple" :: _) => if refsIn (!extEqs) 100 [] T then T else plainTy T
      | _ => plainTy T
    let baseTy (b : Sexp) : Option Ty := match Inox.Input.readSortTy c [] 100 b with
      | some (.ADTType a tps) => some (.ADTType a tps)
      | some (.BagType A) => some (.BagType A)
      | some (.SetType A) => some (.SetType A)
      | some (.MapType K V) => some (.MapType K V)
      | some (.TupleType Ts) => some (.TupleType Ts)
      | some (.FunctionType Ts U) => some (fnTy (.FunctionType Ts U))
      | some (.PiType ps U) => some (fnTy (.PiType ps U))
      -- the other sorts that the variables below read
      | some .CharType => some .CharType
      | some .UnitType => some .UnitType
      | some .StringType => some .StringType
      | some .RoundingModeType => some .RoundingModeType
      | some (.FPType e w) => some (.FPType e w)
      | some (.TypeParameter a) => some (.TypeParameter a)
      | _ => uninterpTy t b
    let (T, rs, mk) ← varRefs baseTy x s
    -- the predicate of a component of a tuple may mention the components before it
    let scope (i : Nat) (y : String) : List Id := match s with
      | .expr (.atom "Tuple" :: _) => (rs.take (i + 1)).map (·.1)
      | _ => [y]
    let es : List Expr ← rs.zipIdx.mapM fun ((y, p), i) => do
      let e ← (readExpr c 1000 p).toOption
      if ownOnly (scope i y ++ outs) e then some e else none
    -- but a set of no elements, whose predicate is `false`, which `neEmpty` reads as the empty set
    match s, es with
    | .expr [.atom "Set", .expr (.atom "!" :: _)], [.BooleanLiteral false] => none
    | _, _ => some (x, T, mk es)

/-- The variables of refined sorts that are read as variables of the sorts, with their refinements as
constraints (`refinedVars` of `readInputKindsRaw`), which may mention the other variables that the input declares. -/
def readRefinedVars (c : Ctx) (t : Table) (extEqs : Bool) (declared : List (String × Sexp)) :
    List (String × Ty × Expr) :=
  declared.filterMap (readRefinedVar c t extEqs (declared.map Prod.fst))

/-- The type at which the checker reads a variable of the input. -/
def readVar (c : Ctx) (t : Table) (refinedVars : List (String × Ty × Expr)) (p : String × Sexp) :
    Except String (Id × Ty) :=
  match p with
  | (x, s) =>
      match primTy s, s with
      | some T, _ => pure (x, T)
      -- characters and the value of the unit type, lowered to bit-vectors of 16 bits and to
      -- the empty tuple
      | none, .atom "Char" => pure (x, .CharType)
      | none, .atom "UnitTuple" => pure (x, .UnitType)
      -- floating-point numbers and rounding modes, lowered to the bit-vectors of their bits and
      -- of their codes
      | none, s@(.atom "RoundingMode") | none, s@(.expr [.atom "_", .atom "FloatingPoint", _, _])
      | none, s@(.atom "Float16") | none, s@(.atom "Float32") | none, s@(.atom "Float64")
      | none, s@(.atom "Float128") => match Inox.Input.fpSortTy s with
        | some T => pure (x, T)
        | none => throw s!"the variable {x} is of a sort that isn't read"
      | none, .atom "String" => pure (x, .StringType)
      | none, _ => match refinedVars.lookup x with
      | some (T, _) => pure (x, T)
      | none =>
        match Inox.Input.readSortTy c [] 100 s with
        | some (.ADTType a tps) => pure (x, .ADTType a tps)
        | some (.SetType A) => pure (x, .SetType A)
        | some (.BagType A) => pure (x, .BagType A)
        | some (.MapType K V) => pure (x, .MapType K V)
        | some (.TupleType Ts) => pure (x, .TupleType Ts)
        -- a function of other parameters or results than `isFunArrow` reads, such as a function
        -- that takes functions: the links don't relate it to the query, whose lowering is then
        -- trusted
        | some (.FunctionType Ts U) => pure (x, plainTy (.FunctionType Ts U))
        -- and a dependent function, whose refinements `readPiSort` reads where it can
        | some (.PiType ps U) => pure (x, plainTy (.PiType ps U))
        -- a dependent tuple is a tuple of the base types of its components, without their
        -- refinements and at any nesting (`sigComp`); its variable is of the dependent tuple
        -- (`sigVarTys`)
        | some (.SigmaType ps U) => pure (x, sigComp (.SigmaType ps U))
        | _ => match uninterpTy t s with
          | some T => pure (x, T)
          | none => throw s!"the variable {x} is of a sort that isn't read"

/-- The types at which the checker reads the variables `vs` of the input (`vars` of `readInputKindsRaw`). -/
def readVars (c : Ctx) (t : Table) (refinedVars : List (String × Ty × Expr))
    (vs : List (String × Sexp)) : Except String (List (Id × Ty)) :=
  vs.mapM (readVar c t refinedVars)

/-- A variable of a dependent tuple, of its type. -/
def readSigVarTy (c : Ctx) (refinedVars : List (String × Ty × Expr)) (p : String × Sexp) :
    Option (Id × Ty) :=
  match p with
  | (x, s) =>
    match primTy s, Inox.Input.readSortTy c [] 100 s with
    | none, some (.SigmaType ps U) =>
      if (refinedVars.lookup x).all fun (T, _) => tyEq 100 (sigComp (.SigmaType ps U)) T then
        some (x, .SigmaType ps U) else none
    | _, _ => none

/-- The variables of dependent tuples, of their types (`sigVarTys` of `readInputKindsRaw`). -/
def readSigVarTys (c : Ctx) (refinedVars : List (String × Ty × Expr)) (vs : List (String × Sexp)) :
    List (Id × Ty) :=
  vs.filterMap (readSigVarTy c refinedVars)

/-- A variable of a set of refined elements, of its type. -/
def readSetVarTy (c : Ctx) (refinedVars : List (String × Ty × Expr)) (p : String × Sexp) :
    Option (Id × Ty) :=
  match p with
  | (x, s) =>
    match refinedVars.lookup x, Inox.Input.readSortTy c [] 100 s with
    | some (T, _), some (.SetType A) =>
      if tyEq 100 (varTy (.SetType A)) T && closedIn 100 [] (.SetType A) then some (x, .SetType A)
      else none
    | _, _ => none

/-- The variables of sets of refined elements, of their types (`setVarTys` of `readInputKindsRaw`). -/
def readSetVarTys (c : Ctx) (refinedVars : List (String × Ty × Expr)) (declared : List (String × Sexp)) :
    List (Id × Ty) :=
  declared.filterMap (readSetVarTy c refinedVars)

/-- A variable of a refinement, of its type. -/
def readRefVarTy (c : Ctx) (refinedVars : List (String × Ty × Expr)) (p : String × Sexp) :
    Option (Id × Ty) :=
  match p with
  | (x, s) =>
    match refinedVars.lookup x, readRefSort c 100 s with
    | some (T, _), some (.RefinementType y B p) =>
      let T' := Ty.RefinementType y B p
      if tyEq 100 (varTy T') T && !isFnTy T && closedIn 100 [] T' then some (x, T') else none
    | _, _ => none

/-- The variables of refinements, of their types (`refVarTys` of `readInputKindsRaw`). -/
def readRefVarTys (c : Ctx) (refinedVars : List (String × Ty × Expr)) (declared : List (String × Sexp)) :
    List (Id × Ty) :=
  declared.filterMap (readRefVarTy c refinedVars)

/-- The certificate, with its instances and its constants guarded (`Inox.Input.instInput`,
`guardConstants`). -/
def inputCertificate (certificate0 : Sexp) : Sexp :=
  guardConstants (Inox.Input.instInput certificate0)

/-- The input of the certificate, with the calls of generic functions in refinements at their type
parameters (`atTypeParams`). -/
def inputOf (certificate0 : Sexp) : List Sexp :=
  let written := sectionOf (inputCertificate certificate0) "input"
  let gens : List (String × List Sexp × List Sexp) := (written.flatMap fun
      | .expr (.atom "definitions" :: ds) => ds
      | _ => []).filterMap fun
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps, .expr [.atom f, .expr ps, _]]] =>
      some (f, tps, ps)
    | _ => none
  if gens.isEmpty then written else written.map (atTypeParams gens 1000 [])

/-- The symbols of the input. -/
def inputSymbols (certificate0 : Sexp) : List Sexp :=
  (inputOf certificate0).flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []

/-- The definitions of the input, as they are written. -/
def inputDefinitions (certificate0 : Sexp) : List Sexp :=
  (inputOf certificate0).flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []

/-- The uninterpreted functions of the input (`varUnints`): their names, the sorts of their
parameters and the sort of their result. -/
def inputUnints (certificate0 : Sexp) : List (String × List Sexp × Sexp) :=
  varUnints (inputOf certificate0) (inputDefinitions certificate0)

/-- The variables that the symbols of the input declare, of their sorts, where the calls of the
uninterpreted functions that are read as variables (`unintApps`), such as those of the refinements of
their parameters, are applications, as in the constraints. -/
def inputDeclared (certificate0 : Sexp) : List (String × Sexp) :=
  (inputSymbols certificate0).filterMap fun
    | .expr [.atom x, .atom "variable", _, _, sort] =>
      some (x, unintApps ((inputUnints certificate0).map (·.1)) 1000 sort)
    | _ => none

/-- The input of the certificate, or why it isn't read: every definition is that of a function
over the sorts that are read, that of a datatype or that of the invariant of a datatype, which
is the function `s$inv` of the datatype `s`, and every constraint is read. The input has the
kinds of its default reading, and comes with the kinds of the other readings (`SigsAt`), which
change nothing else of it, and with the steps of its simplifications as they are written. The
uninterpreted functions that are declared at type arguments are functions of their own
(`Inox.Input.instInput`), and those without parameters may have no value where functions are partial (`guardConstants`).
The input reads the steps with extensional equalities as the constraints are, so that they rewrite
the constraints that compare functions; as they are written, they rewrite only the others. -/
def readInputKindsRaw (certificate0 : Sexp) :
    Except String (InputRead × SigsAt × List (Expr × List Step)) := do
  let certificate := inputCertificate certificate0
  let input := inputOf certificate0
  let symbols := inputSymbols certificate0
  let definitions := inputDefinitions certificate0
  -- the uninterpreted functions, which are read as variables of function values
  -- (`varUnints`)
  let unints := inputUnints certificate0
  let called := fun f => calledIn (definitions ++ input.flatMap (restrictions 1000)) f &&
    unints.all (·.1 != f)
  let us := unints.map (·.1)
  -- the declarations of functions and constants, which nothing of the program reads: the printer of
  -- the sources declares the parameters of the simplifications of total programs, and the
  -- uninterpreted functions at their instances, among them
  let decls := (definitions.filter fun
    | .expr (.atom "declare-fun" :: _) | .expr (.atom "declare-const" :: _) => true
    | _ => false).length
  let definitions0 := definitions
  let definitions := (definitions.map (unintApps us 1000)).flatMap fun d => (Inox.Input.splitDatatypes d).flatMap Inox.Input.splitFuns
  -- the bags of one element, which Inox prints without the sort of the element, with the sort that the
  -- encoding gives (`Inox.Input.annotate`), as the coverage of the bags reads them
  let tinA := (Table.of symbols).oneInstance (inputPart certificate)
  let toutA := (Table.of (sectionOf certificate "source-symbols")).oneInstance (inputPart certificate)
  let annotate := Inox.Input.annotate (Inox.Input.namesOf toutA (Inox.Input.encoderSymbols certificate)) tinA toutA
  let constraints := input.filterMap fun
    | .expr [.atom "constraint", i, .expr [.atom "encoded", e]] => some (unintApps us 1000 (annotate i e))
    | .expr (.atom "constraint" :: i :: _) => some (unintApps us 1000 i)
    | _ => none
  -- the encodings of the constraints, with the constraints
  let encs := input.filterMap fun
    | .expr [.atom "constraint", i, .expr [.atom "encoded", e]] =>
      some (unintApps us 1000 e, unintApps us 1000 i)
    | _ => none
  -- the sorts that no definition declares are uninterpreted sorts, which are type parameters
  let t0 := unintTable certificate us symbols
  let t0 : Table := { t0 with rows := t0.rows ++ (undeclaredFields t0 definitions).map fun a => (a, "usort", []) }
  let dts := (Inox.Input.sortsOf ⟨t0, [], none, fun _ => none⟩ definitions).map (·.1)
  let t : Table := { t0 with rows := t0.rows.map fun (a, k, d) =>
    if k == "sort" && !dts.contains (t0.id a) then (a, "usort", d) else (a, k, d) }
  -- and so are the sorts that no symbol declares (`undeclaredSorts`)
  let t : Table := { t with rows := t.rows ++
    (undeclaredSorts t symbols definitions unints (constraints ++ encs.map (·.2))).map fun a => (a, "usort", []) }
  let c : Ctx := ⟨t, [], some .IntegerType, fun _ => none⟩
  let fs := funsOf c definitions
  let sorts := Inox.Input.sortsOf c definitions
  -- the invariants of the datatypes: the datatype, the parameter and the body
  let invs := definitions.filterMap fun
    | .expr [.atom "datatype-invariant", .atom p, .atom sort, body] =>
      some (t.id sort, ([] : List Id), p, body)
    -- of a sort with type parameters, a function of these type parameters
    | .expr [.atom "datatype-invariant",
        .expr [.atom "par", .expr tps, .atom p, .expr (.atom sort :: _), body]] =>
      some (t.id sort, tps.filterMap (fun | .atom a => some a | _ => none), p, body)
    | _ => none
  -- the invariants of the datatypes that are functions of the input: the datatype and the function
  let invRefs := definitions.filterMap fun
    | .expr [.atom "datatype-invariant", .atom sort, .atom f] => some (t.id sort, t.id f)
    | _ => none
  -- the equalities of their own of the datatypes: the datatype and the function
  let eqs := definitions.filterMap fun
    | .expr [.atom "datatype-equality", .atom sort, .atom f] => some (t.id sort, t.id f)
    | _ => none
  if fs.length + sorts.length + invs.length + invRefs.length + eqs.length + decls !=
      definitions.length then
    throw "a definition of the input is not that of a function or a datatype that is read"
  -- the kind of a sort of sets or maps: that of its type, without the refinements of the types of
  -- its elements, which the program of the semantics doesn't type, as for the kinds of parameters
  -- and results
  let collOf (B : List Id) (s : Sexp) : LK :=
    ((elemOfSexp t B 100 s).bind (ekOf [] { has := fun _ => true })).getD .any
  -- the kind of a sort: that of its type, or of the values of a datatype
  let kindOf (setKinds genData : Bool) (B : List Id) (s : Sexp) : Option LK :=
    -- floating-point numbers and rounding modes, of the kinds of their bits and of their codes
    match Inox.Input.fpSortTy s with
    | some (.FPType e w) => some (.fp e w)
    | some _ => some .rm
    | none => match primTy s, s with
    -- a signed bit-vector is a parameter or a result of the kind of its unsigned bits
    | some (.BVType true w), _ => some (.sbv w)
    | some T, _ => some (sigKindOfTy setKinds T)
    | none, .atom "Char" => some .char
    | none, .atom "UnitTuple" => some .unit
    | none, .atom "String" => some .str
    | none, .atom a =>
      if B.contains a || t.kind a == "usort" then some .any
      else if t.kind a == "sort" then some (.data (t.id a)) else none
    | none, .expr (.atom "->" :: _) => some .any
    | none, .expr [.atom "Set", _] | none, .expr [.atom "Array", _, _] =>
      some (if setKinds then collOf B s else .any)
    | none, .expr [.atom "Bag", _] => some .any
    | none, .expr (.atom "Tuple" :: xs@(_ :: _)) =>
      -- a tuple of integers, Booleans, reals and values of datatypes has the kinds of its
      -- components, and so has a tuple of these
      some ((tupSortKinds (fun a => t.kind a == "sort" && !B.contains a) t.id genData 100
        (.expr (.atom "Tuple" :: xs))).getD (if setKinds then collOf B s else .any))
    | none, .expr (.atom a :: _ :: _) =>
      if t.kind a == "sort" then some (if genData then .data (t.id a) else .any) else none
    | none, _ => none
  let read ← fs.mapM fun f => do
    let body ← (readExpr f.ctx 1000 f.body).mapError
      (s!"the body of {f.name} has `{·}`")
    -- a call checks that its result is of the refinements of the result sort: the body binds
    -- the result to the variable of each refinement, innermost first, and assumes its predicate
    let refs := (peelRefs 100 f.ret).2
    let body ← refs.foldlM (init := body) fun b (y, p) => do
      let q ← (readExpr f.ctx 1000 p).mapError
        (s!"the refinement of the result of {f.name} has `{·}`")
      pure (Expr.Let y b (.Assume q (.Variable y)))
    -- the declared types of the parameters and the result; a sort that isn't read declares the
    -- unit type, at which the body of the function doesn't type check
    let ty := Inox.Input.readSortTy f.ctx f.tparams 100
    let pts := ((f.params.zip f.sorts).map (·.2)).map fun s => (ty s).getD .UnitType
    pure (FunDef.FunDef f.name f.tparams f.params pts ((ty f.ret).getD .UnitType) body)
  -- a refined parameter or result has the kind of its base: the program of the semantics
  -- doesn't type its functions. The refinements of a result are checked by the calls (the body
  -- assumes them of its result, above), and those of a parameter are facts about the calls that
  -- the encoders state (the typing of a call), which the link doesn't derive from the program
  let preds := read.filterMap fun
    | .FunDef f _ _ _ _ b => if Inox.FMono.propForm b then some f else none
  -- a function on bags has no kinds: only its encoding is lowered (`Inox.BagInput.check`)
  let sigsAt : SigsAt := fun setKinds genData => do
    let sigs ← (fs.filter fun f => !(f.ret :: f.sorts).any (Lowering.Tables.mentionsAtom "Bag")).mapM fun f => do
      let ks ← f.sorts.mapM fun s =>
        orThrow (kindOf setKinds genData f.tparams (peelRefs 100 s).1)
          s!"a parameter of {f.name} is of a sort that isn't read"
      -- a predicate, whose body is a proposition, gives propositions, which are of the kind of
      -- any value
      let k ← if preds.contains f.name then pure .any else
        orThrow (kindOf setKinds genData f.tparams (peelRefs 100 f.ret).1)
          s!"{f.name} is of a sort that isn't read"
      pure (f.name, ks, k)
    pure (sigs ++ invs.map fun (s, _, _, _) => (s ++ "$inv", [.data s], kindOfTy .BooleanType))
  let sigs ← sigsAt false false
  -- the invariant of the datatype `s` is the function `s$inv`, of no other name
  let invFuns ← invs.mapM fun (s, tps, p, body) => do
    if fs.any (·.name == s ++ "$inv") || (invs.filter (·.1 == s)).length != 1 then
      throw s!"the invariant of {s} has the name of another function"
    let b ← (readExpr c 1000 body).mapError (s!"the invariant of {s} has `{·}`")
    pure (FunDef.FunDef (s ++ "$inv") tps [p] [.ADTType s (tps.map .TypeParameter)] .BooleanType b)
  let query ← constraints.mapM fun i =>
    (readExpr c 1000 i).mapError (s!"a constraint has `{·}`")
  -- the sorts of the variables, where the calls of the uninterpreted functions that are read as
  -- variables (`unintApps`), such as those of the refinements of their parameters, are
  -- applications, as in the constraints
  let declared := inputDeclared certificate0
  -- the uninterpreted functions without parameters are variables of the sorts of their results
  let unintVars := readUnintVars unints
  -- those with parameters are variables of function values, whose results may be refined, and
  -- refined by their parameters where those are named
  let funTys ← readUnintFunTys certificate t c unints
  -- the types of the variables of function values, whose results may be refined
  let intVars : List Id := declared.filterMap fun (o, s) => match primTy s with
    | some .IntegerType => some o
    | _ => none
  let extEqs := Inox.PropRead.extensional (sectionOf certificate "simplifications")
  let varFunTys := readVarFunTys c extEqs intVars funTys declared
  -- a variable of a refined sort whose predicates mention their own variables and the variables of the
  -- input only, or also those of the components before them in a tuple, is read as a variable of the sort,
  -- and its refinements as a constraint of the input (`varRefs`)
  let refinedVars := readRefinedVars c t extEqs declared
  let vars ← readVars c t refinedVars (declared ++ unintVars)
  -- the variables of dependent tuples, of their types, which `vars` reads as tuples (`sigComp`), also
  -- where `refinedVars` reads their refinements as constraints: the query may assume their typings
  let sigVarTys := readSigVarTys c refinedVars (declared ++ unintVars)
  -- the variables of sets of refined elements, of their types, which `vars` reads as sets of the
  -- base sort (`setPlain`)
  let setVarTys := readSetVarTys c refinedVars declared
  -- the variables of refinements, of their types, which `vars` reads as variables of what these refine
  let refVarTys := readRefVarTys c refinedVars declared
  -- the types of the uninterpreted functions that definitions call, where they are read, with the
  -- calls of those that are read as variables as applications (`unintApps`), as in the constraints
  let unintTys : List (Id × List Id × Ty) := (definitions0.map (unintApps us 1000)).filterMap fun d => do
    let (f, tps, ps, ret) ← match d with
      | .expr [.atom "declare-fun", .atom f, .expr ps, ret] => some (f, [], ps, ret)
      | .expr [.atom "declare-fun",
          .expr [.atom "par", .expr tps, .expr [.atom f, .expr ps, ret]]] =>
        some (f, tps.filterMap (fun | .atom a => some a | _ => none), ps, ret)
      | _ => none
    if !called f then none
    -- a refinement of the result may call the functions of the input
    let U ← match ret with
      | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
        pure (.RefinementType y (← Inox.Input.readSortTy c tps 100 base)
          (← (readExpr c 1000 p).toOption))
      | _ => Inox.Input.readSortTy c tps 100 ret
    -- (one without parameters whose values are refined is of a dependent type, as the functions of refined
    -- results are)
    let named := if ps.isEmpty then (if U matches .RefinementType _ _ _ then some [] else none)
      else namedParams t ps ret
    let T ← match named with
      | some nps => (nps.mapM fun (x, s) =>
          (Inox.Input.readSortTy c tps 100 s).map (Param.Param x)).map (Ty.PiType · U)
      | none => (ps.mapM (Inox.Input.readSortTy c tps 100)).map (Ty.FunctionType · U)
    pure (t.id f, tps, T)
  -- the printer of the sources of total programs also declares a function with type parameters at
  -- the types of its instances, which are not functions of their own
  let unintTys := unintTys.filter fun (f, tps, _) =>
    !tps.isEmpty || !unintTys.any fun (g, tps', _) => g == f && !tps'.isEmpty
  -- the values of function types are total where the certificate says so
  let total := (sectionOf certificate "simplifications").contains
    (.expr [.atom "function-types", .atom "total"])
  let ctors : List Constructor := sorts.flatMap fun (s, _, cs) => cs.map fun (c, ps) => .Constructor c s ps
  -- the types of the expressions are inferred from those of the constructors, the functions and
  -- the uninterpreted functions, at the type arguments of their uses
  let tySig : Inox.PropRead.TySig := {
    ctors
    sorts := sorts.map fun (s, tps, _) => (s, tps)
    fns := fs.filterMap (fun f =>
        (Inox.Input.readSortTy f.ctx f.tparams 100 f.ret).map (f.name, f.tparams, ·)) ++
      unintTys.filterMap fun (f, tps, T) => match T with
        | .FunctionType _ U | .PiType _ U => some (f, tps, U)
        | _ => none }
  -- the parameters of the functions, of their types
  let paramTys (ps : List Id) (f : Inox.Input.Fun) : List (Id × Ty) :=
    ps.zip f.sorts |>.filterMap fun (x, s) => (Inox.Input.readSortTy f.ctx f.tparams 100 s).map (x, ·)
  -- the functions whose bodies are propositions, whose calls are then propositions too, where
  -- equalities of values of types that contain functions are extensional or not (`ext`)
  let propsWith (ext : Bool) := Inox.PropRead.propFuns ext eqs tySig
    ((read.zip fs).map fun (d, f) => match d with
      | .FunDef g _ ps _ _ b => (g, paramTys ps f, b)) (fs.length + 1) []
  let Γq := vars ++ funTys.map fun (f, T) => (f, plainTy T)
  -- where the solver compares functions by their values, an equality of values of a type that
  -- contains functions is extensional, a proposition (`Inox.PropRead.propify`). Where it compares
  -- them as they are written (`function-equality intensional`), by a relation that implies their
  -- extensional equality, it is read so too where the bodies of the functions have no
  -- comparisons and the constraints have them only in positive positions
  -- (`Inox.Polarity.positiveOnly`): a reading of these comparisons by relations that imply them
  -- has no solution where the extensional one has none (`Inox.Polarity.strengthen_fails`)
  let simplifications := sectionOf certificate "simplifications"
  let positive : Bool :=
    simplifications.contains (.expr [.atom "function-equality", .atom "intensional"]) &&
      !simplifications.contains (.expr [.atom "function-equality", .atom "none"]) &&
      (let props := propsWith true
       (read.zip fs).all (fun (d, f) => match d with
          | .FunDef _ _ ps _ _ b =>
            Inox.Polarity.cmpFree 1000 (Inox.PropRead.propify true eqs tySig props 1000 (paramTys ps f) b)) &&
        (query ++ refinedVars.map (·.2.2)).all fun q =>
          Inox.Polarity.positiveOnly 1000 (Inox.PropRead.propify true eqs tySig props 1000 Γq q))
  let extEq := Inox.PropRead.extensional simplifications || positive
  let props := propsWith extEq
  -- every expression is read with the connectives over propositions as propositional ones, and
  -- with extensional equalities where `extEq`
  let prop (Γ : List (Id × Ty)) (e : Expr) : Expr :=
    Inox.PropRead.propify extEq eqs tySig props 1000 Γ e
  let read := (read.zip fs).map fun (d, f) => match d with
    | .FunDef g tps ps pts r b =>
      -- the equality of a sort that is declared Boolean and whose body is a proposition gives propositions
      let r := if eqs.any (·.2 == g) && props.contains g && r matches .BooleanType then .PropType else r
      FunDef.FunDef g tps ps pts r (prop (paramTys ps f) b)
  -- the comparisons that the semantics can't make as Inox does, of values with functions where
  -- functions aren't compared by their values, or of values whose types aren't known, are refused
  let bodies := (read.zip fs).map fun (d, f) => match d with
    | .FunDef g tps ps _ _ b => (g, tps, paramTys ps f, b)
  -- the quotients whose equivalences are propositions, whose values `value_eq` is stuck on too
  let pq : Id → Bool := fun s => eqs.any fun (s', f) => s' == s && props.contains f
  let cmp := Inox.PropRead.cmpFuns tySig pq bodies (fs.length + 1) []
  let gaps := bodies.flatMap (fun (_, _, Γ, b) => Inox.PropRead.gaps tySig pq cmp false 1000 Γ b) ++
    (query ++ refinedVars.map (·.2.2)).flatMap fun q =>
      Inox.PropRead.gaps tySig pq cmp false 1000 Γq (prop Γq q)
  if !gaps.isEmpty then
    throw "a comparison of the input is of values whose types aren't known, or that contain functions where functions aren't compared by their values"
  -- the functions whose results are of refined types, whose refinements are those that the bodies
  -- check, and under total functions all of them: their bodies have values where their preconditions
  -- hold
  let contracts : List Contract := (read.zip fs).filterMap fun (d, f) => match d with
    | FunDef.FunDef g tps xs _ _ b => do
      let (base, refs) := peelRefs 100 f.ret
      let (b, qs) ← peelPost refs.length b
      -- a predicate gives propositions, which aren't of the type of the Booleans
      let U := qs.foldl (fun T (y, q) => Ty.RefinementType y T q)
        (← if props.contains g then some .PropType else Inox.Input.readSortTy f.ctx f.tparams 100 base)
      if tyEq 100 (erase U) U && !total then none
      let ps ← (xs.zip f.sorts).mapM fun (x, s) =>
        (Inox.Input.readSortTy f.ctx f.tparams 100 s).map (Param.Param x)
      let ps ← if total then preParams ps b else some ps
      pure ⟨g, tps, ps, U, b⟩
  -- the steps of a simplification are read as the constraint is, the variables that their
  -- quantifiers and lambdas bind of the types of their parameters
  let propSimp : Expr × List Step → Expr × List Step := fun (e, ss) =>
    let Γs := Γq ++ (e :: ss.map (·.result)).flatMap (binders 1000)
    (prop Γq e, ss.map fun s => { s with result := prop Γs s.result })
  -- the sorts that no symbol of the sources declares, such as the type parameters of
  -- `declare-type-var`, are the uninterpreted sorts of the input, as there
  let st := unintTable certificate us (sectionOf certificate "source-symbols")
  let src : Inox.Input.Ctx :=
    ⟨{ st with rows := st.rows.map (fun (a, k, d) => if t.kind a == "usort" then (a, "usort", d)
        else (a, k, d)) ++ t.rows.filter fun (a, k, _) => k == "usort" && st.kind a == "" },
      [], some .IntegerType, fun _ => none⟩
  let R := InputRead.withLoose {
      funs := read ++ invFuns,
      query := (query ++ refinedVars.map (·.2.2)).map (prop Γq), unintTys
      contracts
      ptps := fs.map fun f =>
        let tp : Sexp → Option Id := fun
          | .atom a => if f.tparams.contains a then some a else none
          | _ => none
        (f.name, f.sorts.map tp, tp f.ret)
      vars := vars ++ funTys.map fun (f, T) => (f, plainTy T)
      sigs
      ctors := sorts.flatMap fun (s, _, cs) => cs.map fun (c, ps) => .Constructor c s ps
      sorts := sorts.map fun (s, tps, _) =>
        .Sort s tps (match invRefs.lookup s with
          | some f => some f
          | none => if invs.any (·.1 == s) then some (s ++ "$inv") else none) (eqs.lookup s)
      extEq
      props
      simps := (readSimps certificate us c encs).map propSimp
      funTys := (funTys ++ varFunTys ++ sigVarTys ++ setVarTys ++ refVarTys).filter fun (_, T) => !tyEq 100 (varTy T) T
      -- the types of the typing symbols of the query are those of the sources, whose sorts
      -- are named as the source symbols name them, with their calls of the uninterpreted functions
      -- read as those of the input
      sortTy := fun s0 =>
        let s := unintApps us 1000 s0
        -- those that the input doesn't name either are the type parameters that they are inside of
        let ps := (sortAtoms 100 s).filter fun a =>
          a.contains '!' && (st.kind a == "" || st.kind a == "usort")
        ((readRefSort c 100 s).orElse fun _ =>
          (Inox.Input.readSortTy src [] 100 s).orElse fun _ =>
            Inox.Input.readSortTy src ps 100 s).orElse
        -- an uninterpreted sort, which Inox reads as a type parameter, as the variables of
        -- the input are read
        fun _ => uninterpTy t s
      total }
  pure ({ R with
      propAsm := R.hasE true false
      keepStuck := R.hasE false true || !R.contracts.isEmpty }, sigsAt, readSimps certificate us c encs)

/-- `readInputKindsRaw`, which says of no function that its results are refined at all arguments
(`InputRead.refined`): only the encoded inputs whose interpretations check them do (`Inox.BagInput.refinedIn`). -/
def readInputKinds (certificate0 : Sexp) :
    Except String (InputRead × SigsAt × List (Expr × List Step)) :=
  (readInputKindsRaw certificate0).map fun (R, sigsAt, simps) => ({ R with refined := [] }, sigsAt, simps)

/-- The input of the certificate (`readInputKinds`), with the kinds of the reading `setKinds`,
`genData` (`SigsAt`), and, without `propSteps`, the steps of its simplifications as they
are written. -/
def readInput (certificate : Sexp) (setKinds : Bool := false) (genData : Bool := false) (propSteps : Bool := true) : Except String InputRead := do
  let (R, sigsAt, plain) ← readInputKinds certificate
  let R := if propSteps then R else { R with simps := plain }
  if setKinds || genData then
    let sigs ← sigsAt setKinds genData
    pure { R with sigs, reading := (setKinds, genData) }
  else pure R

theorem readInputKinds_refined {certificate : Sexp} {R : InputRead} {sigsAt : SigsAt}
    {simps : List (Expr × List Step)} (h : readInputKinds certificate = .ok (R, sigsAt, simps)) : R.refined = [] := by
  unfold readInputKinds at h
  cases e : readInputKindsRaw certificate with
  | error _ => rw [e] at h; cases h
  | ok a =>
    rw [e] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rfl

/-- The input of a certificate says of no function that its results are refined at all arguments. -/
theorem readInput_refined {certificate : Sexp} {setKinds genData propSteps : Bool} {R : InputRead}
    (h : readInput certificate setKinds genData propSteps = .ok R) : R.refined = [] := by
  unfold readInput at h
  cases e : readInputKinds certificate with
  | error _ => rw [e] at h; cases h
  | ok a =>
    obtain ⟨R0, sigsAt, simps⟩ := a
    have h0 := readInputKinds_refined e
    rw [e] at h
    simp only [bind, Except.bind] at h
    split at h
    · split at h
      · cases h
      · next hs =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        split <;> exact h0
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      split <;> exact h0

end Inox.Joined
