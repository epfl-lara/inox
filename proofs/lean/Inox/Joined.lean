/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached
import Inox.Input
import Inox.Lowered
import Inox.MergeFn
import Inox.Simplified
import Inox.Closures
import Inox.Countable

/-!
# The input has no solution

`no_solution_of_reached` (`Inox/Reached.lean`) is about the program and the query that Logos
reads from the certificate. This module joins it to the input of the certificate, as
`Inox/Input.lean` reads it, where the input is lowered to them: its functions, and its
constraints after the steps of their simplifications (`Inox/Simplified.lean`), are lowered
(`Inox/Lowered.lean`) to the functions and the expressions of the query that Logos reads, up to
the names of their symbols, which the check matches (`linkCheck`). Then no values of the
variables of the input make all its constraints evaluate to `true` in its program
(`no_input_solution`).

The input is read where it is first-order, and its variables are integers, booleans, reals,
signed bit-vectors or values of datatypes, of their types (`InputSolution`), where the type
parameters of a datatype are its type arguments. A variable of a signed bit-vector is unsigned
in the query, whose signed view is the variable of the input. A variable of a datatype is in
the query where its type is lowered to a datatype of Logos, without type parameters, whose
constructors are those of its sort, of fields of the types that those of the sort are lowered
to (`dataMapOk`): its value in the query is then its value, with the constructors of Logos
(`lowerV`).

A constraint is lowered to an expression of the query, or, where the query assumes that it holds,
to the assumption of that expression, conjunct by conjunct (`holdsCheck`). The query may also
assume Boolean variables of its own, which no variable of the input is matched with, and that
values of the variables of the query make true (`litOk`). The functions that the query calls and
that no equation defines are those of the input that they are matched with: the theorem of
`no_solution_of_reached` holds whatever their bodies are, so it holds of the bodies that those of
the input are lowered to (`freeBodies`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality}

/-! ## The input -/

/-- The type of a sort of a variable or of a function of the input that is read. -/
def primTy : Sexp → Option Ty
  | .atom "Int" => some .IntegerType
  | .atom "Bool" => some .BooleanType
  | .atom "Real" => some .RealType
  | .expr [.atom "_", .atom "BitVec", .atom n] =>
    if !n.isEmpty && n.all Char.isDigit && n.toNat! > 0 then some (.BVType true n.toNat!)
    else none
  | .expr [.atom "!", .expr [.atom "_", .atom "BitVec", .atom n], .atom ":unsigned"] =>
    if !n.isEmpty && n.all Char.isDigit && n.toNat! > 0 then some (.BVType false n.toNat!)
    else none
  | _ => none

/-- The types that are read: bit-vectors are signed, as Inox reads them by default, or
unsigned. -/
def isPrimTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ => true
  | _ => false

/-- The type of a variable of the query is that of the variable of the input, where Logos
reads a signed bit-vector as an unsigned one. -/
def primEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType => true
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

/-- The constructor of the datatype of Logos that wraps the integers of the type parameter `T`,
where `τ` matches it with one. -/
def wrapTy (τ : List (Id × Id)) : Ty → Option Id
  | .TypeParameter a => τ.lookup a
  | _ => none

/-- The kind of the elements of a set, or of the keys or the values of a map, of the type `A`:
the integers and the Booleans, the wrappers of a type parameter that `τ` matches with a
constructor, or the values of a datatype without type parameters of `ds`. -/
def ekOf (τ : List (Id × Id)) (ds : Id → Bool) : Ty → Option EK
  | .IntegerType | .BooleanType => some .prim
  | .TypeParameter a => (τ.lookup a).map .wrap
  | .ADTType s [] => if ds s then some (.data s) else none
  | _ => none

/-- The kind of a variable of a type of sets or maps of elements of `ekOf`. -/
def smKind (τ : List (Id × Id)) (ds : Id → Bool) : Ty → Option LK
  | .SetType A => (ekOf τ ds A).map .set
  | .MapType A B => match ekOf τ ds A, ekOf τ ds B with
    | some k, some w => some (.map k w)
    | _, _ => none
  | _ => none

/-- An element of the kind `e`, as Logos reads it: a value of a type parameter is wrapped. -/
def wrapE : EK → Value → Value
  | .wrap c, .IntV i => .ADTV c [] [.IntV i]
  | _, v => v

/-- An entry of a map of keys of the kind `k` and values of the kind `w`, as Logos reads it. -/
def wrapEntry (k w : EK) : MapEntry → MapEntry
  | .MapEntry a b => .MapEntry (wrapE k a) (wrapE w b)

/-- The datatype of Logos that `M` matches the datatype `s` of the input with, or `s`. -/
def lowData (M : List (Ty × Id)) (s : Id) : Id :=
  match M.find? (fun p => Inox.Lowered.tyEq 100 p.1 (.ADTType s [])) with
  | some (_, s') => s'
  | none => s

/-- The type of elements `A` of Logos: a type parameter is its wrapper's datatype that `τs`
matches it with, and a datatype is the one of Logos that `M` matches it with. -/
def lowTy (τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Ty
  | .TypeParameter a => match τs.lookup a with
    | some s => .ADTType s []
    | none => .TypeParameter a
  | .ADTType s [] => .ADTType (lowData M s) []
  | T => T

/-- The type of sets or maps of Logos of a type of the input. -/
def smTy (τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Ty
  | .SetType A => .SetType (lowTy τs M A)
  | .MapType A B => .MapType (lowTy τs M A) (lowTy τs M B)
  | T => T

/-- `c` is the constructor of the datatype `s` of `D` of a single integer field. -/
def wrapOk (D : List Data) (c s : Id) : Bool :=
  match findCtor D c with
  | some (d, _, [(_, .IntegerType)]) => d.name == s
  | _ => false

/-- The kind of the values of a type. -/
def kindOfTy : Ty → LK
  | .IntegerType => .int
  | .ADTType _ _ | .SetType _ | .MapType _ _ | .TupleType _ => .any
  | .RefinementType _ T _ => kindOfTy T
  | _ => .prim

/-- A type of function values, not dependent and not refined. -/
def isArrow : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- A type of function values, possibly refined. -/
def isFnTy : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ T _ => isFnTy T
  | _ => false

/-- The integers or the Booleans. -/
def intOrBool : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- A type of function values of integers and Booleans to function values of integers and
Booleans to integers or Booleans. -/
def isCurried : Ty → Bool
  | .FunctionType Ts (.FunctionType Ts' U) => Ts.all intOrBool && Ts'.all intOrBool && intOrBool U
  | _ => false

/-- The type of function values that are read: of parameters that are integers, of datatypes
or of type parameters, and of an integer, Boolean, type parameter or datatype without type
arguments result, or curried (`isCurried`). -/
def isFunTy : Ty → Bool
  | .FunctionType Ts U =>
    Ts.all (fun T => T matches .IntegerType || T matches .BooleanType ||
      T matches .ADTType _ _ || T matches .TypeParameter _) &&
      (U matches .IntegerType || U matches .BooleanType || U matches .TypeParameter _ ||
        U matches .ADTType _ []) || isCurried (.FunctionType Ts U)
  | _ => false

/-- The code of a value: an even integer, by `valueCode`, an injection of the values into the
integers. -/
noncomputable def vcode (v : Value) : Int := 2 * Inox.Countable.valueCode v

theorem vcode_inj {v u : Value} (h : vcode v = vcode u) : v = u :=
  Inox.Countable.valueCode_inj (by simp only [vcode] at h; omega)

mutual
/-- The value of the query of a value of the input: its constructors are those that `K` matches
them with, without type arguments, its bit-vectors are unsigned, as Logos reads them, its
function values are their codes, and its tuples are the tuples of the values of the query of
their components. -/
noncomputable def lowerV (K : Id → Option Id) : Value → Value
  | .BVV _ w x => .BVV false w x
  | .CharV c => .BVV false 16 c
  | .UnitV => .TupleV []
  | .ADTV c _ vs => .ADTV ((K c).getD c) [] (lowerVs K vs)
  | .ClosureV ps b e => .IntV (vcode (.ClosureV ps b e))
  | .TupleV vs => .TupleV (lowerVs K vs)
  | v => v
/-- `lowerV` of each value. -/
noncomputable def lowerVs (K : Id → Option Id) : List Value → List Value
  | [] => []
  | v :: vs => lowerV K v :: lowerVs K vs
end

/-- The value of the query of a value of the input of the type `T`: the wrapper of an integer
of a type parameter that `τ` matches, or as `lowerV` lowers it. -/
noncomputable def lowerIn (K : Id → Option Id) (τ : List (Id × Id)) (T : Ty) (v : Value) :
    Value :=
  match wrapTy τ T, v with
  | some c, .IntV i => .ADTV c [] [.IntV i]
  | _, _ => lowerV K v

theorem wrapOk_hasV {D : List Data} {c s : Id} (h : wrapOk D c s = true) (i : Int) :
    HasV D (.ADTV c [] [.IntV i]) (.ADTType s []) := by
  unfold wrapOk at h
  split at h
  · next d k f hf =>
    simp only [beq_iff_eq] at h
    exact ⟨rfl, d, k, _, hf, h, by simp [HasVs, HasV]⟩
  · cases h

theorem lowerIn_none {K : Id → Option Id} {τ : List (Id × Id)} {T : Ty} (h : wrapTy τ T = none)
    (v : Value) : lowerIn K τ T v = lowerV K v := by
  simp [lowerIn, h]

/-- An element of the kind `e`, as Logos reads it: a value of a type parameter is wrapped
(`wrapE`), and a value of a datatype is lowered as values are (`lowerV`). -/
noncomputable def lowE (K : Id → Option Id) : EK → Value → Value
  | .data _, v => lowerV K v
  | e, v => wrapE e v

/-- An entry of a map of keys of the kind `k` and values of the kind `w`, as Logos reads it. -/
noncomputable def lowEntry (K : Id → Option Id) (k w : EK) : MapEntry → MapEntry
  | .MapEntry a b => .MapEntry (lowE K k a) (lowE K w b)

theorem lowE_key {K : Id → Option Id} {e : EK} (h : e.key = true) (v : Value) :
    lowE K e v = wrapE e v := by
  cases e <;> simp_all [EK.key, lowE]

/-- The value of the query of a value of the input of the type `T`: a set or a map of elements
of `ekOf` has its elements as Logos reads them (`lowE`), and the others are as `lowerIn` has
them. -/
noncomputable def lowerQ (K : Id → Option Id) (τ τs : List (Id × Id)) (ds : Id → Bool)
    (M : List (Ty × Id)) (T : Ty) (v : Value) : Value :=
  match smKind τ ds T, T, v with
  | some (.set e), .SetType A, .SetV _ xs => .SetV (lowTy τs M A) (xs.map (lowE K e))
  | some (.map k w), .MapType A B, .MapV _ _ es d =>
    .MapV (lowTy τs M A) (lowTy τs M B) (es.map (lowEntry K k w)) (lowE K w d)
  | _, _, _ => lowerIn K τ T v

theorem lowerQ_none {K : Id → Option Id} {τ τs : List (Id × Id)} {ds : Id → Bool}
    {M : List (Ty × Id)} {T : Ty} (h : smKind τ ds T = none)
    (v : Value) : lowerQ K τ τs ds M T v = lowerIn K τ T v := by
  simp only [lowerQ, h]

/-- The sort of a type of a datatype. -/
def sortOfTy : Ty → Option Id
  | .ADTType s _ => some s
  | _ => none

/-- A field of the type `T` of the input is lowered to a field of the type `T'` of Logos: they
are the same type of integers, booleans or reals, or `M` matches the type of a datatype `T`
with the datatype `T'`, or `T` refines a type that is lowered to `T'`. -/
def fieldTyOk (M : List (Ty × Id)) (T T' : Ty) : Bool :=
  match T, T' with
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType => true
  | .ADTType _ _, .ADTType s' [] => M.any fun (U, t) => tyEq 100 U T && t == s'
  | .RefinementType _ U _, T' => fieldTyOk M U T'
  | _, _ => false

/-- The elements of the type `A` of the input are lowered to values of Logos of their type: a
type parameter has a wrapper of a datatype of `D` of an integer, and a datatype is lowered to
the one of `D` that `M` matches it with. -/
def ekTyOk (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .TypeParameter a => match τ.lookup a, τs.lookup a with
    | some c, some s => wrapOk D c s && (findData D s).isSome
    | _, _ => false
  | .ADTType s [] => (findData D (lowData M s)).isSome
  | _ => false

/-- A variable of the input of a type of sets or maps is lowered to a variable of the query of
the type `T`: its elements are of `ekTyOk`, and the keys of a map are infinite. -/
def smTyOk (D : List Data) (τ τs : List (Id × Id)) (ds : Id → Bool) (M : List (Ty × Id))
    (T' T : Ty) : Bool :=
  (smKind τ ds T').isSome && Inox.Lowered.tyEq 100 (smTy τs M T') T &&
  match T' with
  | .SetType A => ekTyOk D τ τs M A
  | .MapType A B => ekTyOk D τ τs M A && ekTyOk D τ τs M B && infSort (trT D (lowTy τs M A))
  | _ => false

/-- The type of a parameter. -/
def paramTy : Param → Ty
  | .Param _ T => T

theorem map_paramTy (Ts : List Ty) : (Ts.map (Param.Param "")).map paramTy = Ts := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, paramTy, List.cons.injEq, true_and]; exact ih

mutual
/-- A variable of the input of the type of tuples `T` is lowered to a variable of Logos of the
type of tuples `T'`: their components are of types that `fieldTyOk` lowers, or tuples of such
types, position by position, and `D` has a datatype for the tuples of `T'`. -/
def tupTyOk (D : List Data) (M : List (Ty × Id)) : Ty → Ty → Bool
  | .TupleType Ts, .TupleType Ts' => tupTysOk D M Ts Ts' && (findTuple D (trTs D Ts')).isSome
  | _, _ => false
/-- `tupTyOk` of the components, position by position. -/
def tupTysOk (D : List Data) (M : List (Ty × Id)) : List Ty → List Ty → Bool
  | [], [] => true
  | T :: Ts, T' :: Ts' => (fieldTyOk M T T' || tupTyOk D M T T') && tupTysOk D M Ts Ts'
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
arguments, that are lowered to theirs. -/
def dataMapOk (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id) (D : List Data)
    (M : List (Ty × Id)) : Bool :=
  M.all fun (T, s') => match T with
    | .ADTType s tps => match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => cs.all fun
        | .Constructor c s1 fs => s1 != s || match K c with
          | some c' => match findCtor D c' with
            | some (d, _, fs') =>
              d.name == s' && fieldsMatch M (substParams (tparams.zip tps) fs) fs'
            | none => false
          | none => false
      | _ => false
    | _ => false

/-- The types of datatypes of the fields of the constructors of the types of `M` with the
datatypes of the fields of the constructors that `K` matches them with, added to `M`, `n`
times. -/
def tyClosure (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id) (D : List Data) :
    Nat → List (Ty × Id) → List (Ty × Id)
  | 0, M => M
  | n + 1, M =>
    let more := M.flatMap fun (T, _) => match T with
      | .ADTType s tps => match lookup_sort ss s with
        | .Ok (.Sort _ tparams _ _) => cs.flatMap fun
          | .Constructor c s1 fs => if s1 != s then [] else match K c with
            | some c' => match findCtor D c' with
              | some (_, _, fs') => ((substParams (tparams.zip tps) fs).zip fs').filterMap fun
                | (.Param _ U, (_, .ADTType t' [])) => (sortOfTy U).map fun _ => (U, t')
                | _ => none
              | none => []
            | none => []
        | _ => []
      | _ => []
    let new := more.foldl (fun acc (U, t) =>
      if (M ++ acc).any fun (V, u) => tyEq 100 V U && u == t then acc else acc ++ [(U, t)]) []
    if new.isEmpty then M else tyClosure cs ss K D n (M ++ new)

/-- The constructors of the sort `s` of the input with those of the datatype `s'` of `D`,
position by position. -/
def sortPairs (cs : List Constructor) (D : List Data) (s s' : Id) : List (Id × Id) :=
  match findData D s' with
  | some d => (cs.filterMap fun
      | .Constructor c s0 _ => if s0 == s then some c else none).zip (d.ctors.map (·.1))
  | none => []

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

/-- The kind of a field of the type `T`: integers, other primitive values, values of a
datatype, or any value. -/
def fieldKindOfTy : Ty → LK
  | .IntegerType => .int
  | .BooleanType | .RealType => .prim
  | .ADTType s _ => .data s
  | .RefinementType _ T _ => fieldKindOfTy T
  | _ => .any

/-- The kind of a field. -/
def fieldKindOf : Param → LK
  | .Param _ T => fieldKindOfTy T

/-- The kind of a parameter of the type `T` of a function value: the wrapper of a type parameter
that `τ` matches with one, or that of a field. -/
def paramKind (τ : List (Id × Id)) (T : Ty) : LK :=
  match wrapTy τ T with
  | some c => .wrap c
  | none => match T with
    | .BooleanType => .bool
    | T => fieldKindOfTy T

/-- The kind of the result of the type `U` of a function value: the wrapper of a type parameter
that `τ` matches with one, or that of its values. -/
def resKind (τ : List (Id × Id)) (U : Ty) : LK :=
  match wrapTy τ U with
  | some c => .wrap c
  | none => kindOfTy U

/-- The kinds of the parameters and of the result of a type of function values. -/
def funKinds (τ : List (Id × Id)) : Ty → Option (List LK × LK)
  | .FunctionType Ts U => some (Ts.map (paramKind τ), resKind τ U)
  | _ => none

/-- A type of a field of a sort of `S`: the integers, a sort `s` of `S` at the type arguments
`A s`, or a refinement of one of those. -/
def plainField (S : List Id) (A : Id → List Ty) : Ty → Bool
  | .IntegerType => true
  | .ADTType s Us => S.contains s && tysEqB Us (A s)
  | .RefinementType _ T _ => plainField S A T
  | _ => false

/-- The sort `s` of the input has as many type parameters as the type arguments `A s`, which
have no refinements, and the fields of its constructors, at these type arguments, are of the
types `plainField S A`. -/
def plainSort (cs : List Constructor) (ss : List ADTSort) (S : List Id) (A : Id → List Ty)
    (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort s' tparams _ _) => s' == s && tparams.length == (A s).length &&
    tysEqB (erase_all (A s)) (A s) &&
    cs.all fun
      | .Constructor _ s0 fs => s0 != s ||
        (Inox.Simplified.substParams (tparams.zip (A s)) fs).all fun
          | .Param _ T => plainField S A T
  | _ => false

/-- The fields `fs` of a constructor of the sort `s` at the type arguments `A s`. -/
def instFieldsA (ss : List ADTSort) (A : Id → List Ty) (s : Id) (fs : List Param) :
    List Param :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => Inox.Simplified.substParams (tparams.zip (A s)) fs
  | _ => fs

theorem instFieldsA_of {ss : List ADTSort} {A : Id → List Ty} {s s' : Id} {tparams : List Id}
    {inv eq : Option Id} (h : lookup_sort ss s = .Ok (.Sort s' tparams inv eq)) (fs : List Param) :
    instFieldsA ss A s fs = Inox.Simplified.substParams (tparams.zip (A s)) fs := by
  simp [instFieldsA, h]

theorem plainSort_spec {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} {s : Id} (h : plainSort cs ss S A s = true) :
    ∃ tparams inv eq, lookup_sort ss s = .Ok (.Sort s tparams inv eq) ∧
      tparams.length = (A s).length ∧ erase_all (A s) = A s ∧
      ∀ c s0 fs, Constructor.Constructor c s0 fs ∈ cs → s0 = s →
        ((Inox.Simplified.substParams (tparams.zip (A s)) fs).all fun
          | .Param _ T => plainField S A T) = true := by
  unfold plainSort at h
  split at h
  · next s' tparams inv eq hls =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, hl⟩, he⟩, hcs⟩ := h
    refine ⟨tparams, inv, eq, hls, hl, tysEqB_eq he, fun c s0 fs hm hs => ?_⟩
    have := hcs _ hm
    subst hs
    simpa using this
  · cases h

/-- The sorts of `S` that remain where those that `plainSort` doesn't hold of are left out, at
most `n` times. -/
def plainOf (cs : List Constructor) (ss : List ADTSort) (A : Id → List Ty) :
    Nat → List Id → List Id
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter (plainSort cs ss S A)
    if S'.length == S.length then S else plainOf cs ss A n S'

/-- A type of a field of a datatype of `S` of Logos: the integers, the Booleans, or a datatype of
`S`. -/
def plainQField (S : List Id) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s [] => S.contains s
  | _ => false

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

/-- The name of a field. -/
def paramName : Param → Id
  | .Param f _ => f

/-- Two kinds that are the same, other than of tuples. -/
def kindEq : LK → LK → Bool
  | .int, .int | .prim, .prim | .any, .any => true
  | .data s, .data s' => s == s'
  | .code g, .code g' => g == g'
  | _, _ => false

theorem kindEq_eq {a b : LK} (h : kindEq a b = true) : a = b := by
  unfold kindEq at h
  split at h <;> simp_all

/-- `F` gives the field `p` the datatype `s` and its kind. -/
def fieldKindOk (F : Id → Option (Id × LK)) (K : Param → LK) (s : Id) (p : Param) : Bool :=
  match F (paramName p) with
  | some (s', k) => s' == s && kindEq k (K p)
  | none => false

theorem fieldKindOk_eq {F : Id → Option (Id × LK)} {K : Param → LK} {s : Id} {p : Param}
    (h : fieldKindOk F K s p = true) : F (paramName p) = some (s, K p) := by
  unfold fieldKindOk at h
  split at h
  · next s' k he =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [he, h.1, kindEq_eq h.2]
  · cases h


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
  /-- the functions, with the type parameters that their parameters and their results are, if
  they are type parameters -/
  ptps : List (Id × List (Option Id) × Option Id) := []

/-- The type of the variable `x` of the input, of the type `T` in `vars`. -/
def InputRead.tyOf (R : InputRead) (x : Id) (T : Ty) : Ty := (R.funTys.lookup x).getD T

/-- The equality of functions of the input. -/
def InputRead.funEq (R : InputRead) : FunctionEquality :=
  if R.extEq then .ExtensionalEquality else .NoFunctionEquality

/-- The program of the input. -/
def InputRead.program (R : InputRead) : Program :=
  .Program R.funs R.ctors R.sorts R.interps
    (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .PartialFunctions

/-- A program with the datatypes of the input only, which is all that the checks of the link
read of it: unlike `InputRead.program`, it doesn't depend on the interpretations. -/
def InputRead.sorted (R : InputRead) : Program :=
  .Program [] R.ctors R.sorts [] .NoFunctionEquality .PartialFunctions

/-- The facts that hold of the variables of the input: they have values of their types, and
those of primitive types have primitive values. -/
def InputRead.facts (R : InputRead) : List Fact :=
  R.vars.filterMap (fun p => (R.vars.lookup p.1).bind fun T =>
      if isFunTy T then none else some (.typed p.1 T)) ++
    R.vars.filterMap fun p => (R.vars.lookup p.1).bind fun T =>
      if isPrimTy T then some (.prim p.1) else none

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

theorem lookup_sort_name : ∀ {ss : List ADTSort} {s t : Id} {tps : List Id} {inv eq : Option Id},
    lookup_sort ss s = .Ok (.Sort t tps inv eq) → t = s
  | [], _, _, _, _, _, h => by simp [lookup_sort] at h
  | .Sort u a b c :: ss, s, t, tps, inv, eq, h => by
    rw [lookup_sort] at h
    split at h
    · next hs => cases h; exact hs.symm
    · exact lookup_sort_name h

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

theorem kindOfTy_plain (T : Ty) : (kindOfTy T).plain = true := by
  cases T with
  | RefinementType _ T _ => rw [kindOfTy]; exact kindOfTy_plain T
  | _ => rfl

theorem fieldKindOfTy_plain (T : Ty) : (fieldKindOfTy T).plain = true := by
  cases T with
  | RefinementType _ T _ => rw [fieldKindOfTy]; exact fieldKindOfTy_plain T
  | ADTType s args => cases args <;> rfl
  | _ => rfl

theorem ofTys_of_pht {O : Oracle} (hO : O.Sound) {fns cs ss is eqs}
    (ih : ∀ (v : Value) (T : Ty) (env : Env), v ∈ vs → monoTy T = true →
      O.has_type (.Program fns cs ss is eqs ft) env v T = true → OfTy cs ss T v) :
    ∀ (fs : List Param) (env : Env), (∀ f T, Param.Param f T ∈ fs → monoTy T = true) →
      O.params_have_types (.Program fns cs ss is eqs ft) env vs fs = true → OfTys cs ss fs vs := by
  induction vs with
  | nil =>
    intro fs env _ h
    cases fs with
    | nil => exact .nil
    | cons _ _ => rw [hO.params_have_types] at h; simp at h
  | cons v vs ihv =>
    intro fs env hf h
    cases fs with
    | nil => rw [hO.params_have_types] at h; simp at h
    | cons p fs =>
      cases p with
      | Param x T =>
      rw [hO.params_have_types] at h
      simp only [Bool.and_eq_true] at h
      exact .cons (ih v T env (.head _) (hf x T (.head _)) h.1)
        (ihv (fun w U e hw => ih w U e (.tail _ hw)) fs _ (fun f U hq => hf f U (.tail _ hq)) h.2)

/-- A value that Inox gives a type of `monoTy` is of it for `OfTy`, in datatypes of
`MonoSorts`. -/
theorem ofTy_of_has_type {O : Oracle} (hO : O.Sound) {fns cs ss is eqs}
    (hm : MonoSorts cs ss) : ∀ (k : Nat) (v : Value) (T : Ty) (env : Env), sizeOf v < k →
      monoTy T = true → O.has_type (.Program fns cs ss is eqs ft) env v T = true → OfTy cs ss T v
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, T, env, hk, hT, h => by
    cases T <;> simp only [monoTy] at hT <;> try cases hT
    · rw [hO.has_type] at h; cases v <;> simp at h; exact .int _
    · rw [hO.has_type] at h; cases v <;> simp at h; exact .bool _
    · rename_i s args
      cases args with
      | cons _ _ => simp at hT
      | nil =>
      rw [hO.has_type] at h
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c' s2 fs hc =>
          split at h
          · next s' tparams inv eq hs =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, hO.resolve_all] at h
            obtain ⟨⟨rfl, rfl⟩, hp, _⟩ := h
            obtain ⟨hf, ht⟩ := hm c c' s fs hc
            have h0 := ht s' tparams inv eq hs
            subst h0
            obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hc
            cases hk
            obtain rfl := lookup_sort_name hs
            refine OfTy.adt (tps := []) hc hs rfl ?_
            rw [List.zip_nil_left, Simplified.substParams_nil]
            refine ofTys_of_pht hO
                (fun w U e hw hU hwt => ofTy_of_has_type hO hm k w U e ?_ hU hwt)
                fs _ hf hp
            have := List.sizeOf_lt_of_mem hw
            simp only [Value.ADTV.sizeOf_spec] at hk
            omega
          · simp at h
        · simp at h
      | _ => simp at h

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
the lowering reads it: `(f x)`. -/
def invVarTyping (x f : Id) : Expr :=
  .FunctionInvocation f [] [.Variable x]

/-- The invariants of the variables of the input of datatypes without type parameters, and those
of the fields of the variables of datatypes without type parameters and with one constructor,
which hold of the values of their types. -/
def typings (R : InputRead) : List Expr :=
  R.vars.flatMap fun p => (match R.vars.lookup p.1 with
    | some (.ADTType s []) => match lookup_sort R.sorts s with
      | .Ok (.Sort _ [] (some f) _) => [invVarTyping p.1 f]
      | _ => []
    | _ => []) ++ match R.vars.lookup p.1 with
    | some (.ADTType s []) => match lookup_sort R.sorts s, onlyCtor R.ctors s with
      | .Ok (.Sort _ [] _ _), some (.Constructor _ _ fs) =>
        (fieldNames fs).filterMap fun sel => match fieldTy fs sel with
          | some (.ADTType s' []) => match lookup_sort R.sorts s' with
            | .Ok (.Sort _ _ (some f) _) => some (invTyping p.1 sel f)
            | _ => none
          | _ => none
      | _, _ => []
    | _ => []

theorem select_typed {O : Oracle} (hO : O.Sound) {P : Program} {sel : Id} {U : Ty} :
    ∀ (fs : List Param) (vs : List Value) (env : Env),
      O.params_have_types P env vs fs = true → fieldTy fs sel = some U →
      ∃ w env', select_field fs vs sel = .Ok w ∧ O.has_type P env' w U = true ∧
        env_types env' = env_types env
  | [], _, _, _, hU => by simp [fieldTy] at hU
  | .Param f T :: fs, vs, env, h, hU => by
    rw [hO.params_have_types] at h
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [Bool.and_eq_true] at h
      simp only [fieldTy] at hU
      by_cases hf : f = sel
      · simp only [hf, if_true, Option.some.injEq] at hU
        subst hU
        exact ⟨v, env, by simp [select_field, hf], h.1, rfl⟩
      · simp only [hf, if_false] at hU
        obtain ⟨w, env', hw, ht, he⟩ := select_typed hO fs vs _ h.2 hU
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
theorem typing_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {bs : List Binding}
    {x s sel f s0 c0 s1 s' s'0 : Id} {inv eq eq' : Option Id} {tp' : List Id} {fs : List Param}
    {v : Value} (hx : lookup_var bs x = .Ok v)
    (hv : O.has_type R.program (.Env [] []) v (.ADTType s []) = true)
    (hs : lookup_sort R.sorts s = .Ok (.Sort s0 [] inv eq))
    (hc : onlyCtor R.ctors s = some (.Constructor c0 s1 fs))
    (hU : fieldTy fs sel = some (.ADTType s' []))
    (hs' : lookup_sort R.sorts s' = .Ok (.Sort s'0 tp' (some f) eq')) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) (invTyping x sel f) = .Ok (.BoolV true) := by
  simp only [InputRead.program] at hv ⊢
  rw [hO.has_type] at hv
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
      obtain ⟨w, env', hw, hwt, hwe⟩ := select_typed hO fs vs _ hp hU
      rw [hO.has_type] at hwt
      cases w with
      | ADTV d tps' ws =>
        simp only at hwt
        split at hwt
        · next _ _ _ _ =>
          rw [hs'] at hwt
          simp only [Bool.and_eq_true, hO.invariant_holds, decide_eq_true_eq] at hwt
          obtain ⟨_, _, N, hN⟩ := hwt
          rw [hwe] at hN
          simp only [env_types, bind_types] at hN
          refine ⟨N, fun m hm => ?_⟩
          rw [Inox.FMono.feval_none hO]
          have hcall := (Inox.FMono.fcall_mono_all (G := noGraph) (O := O)
            (P := .Program R.funs R.ctors R.sorts R.interps
              (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .PartialFunctions) hm f []
            [] [.ADTV d tps' ws]).ok (by rw [Inox.FMono.fcall_none hO]; exact hN)
          rw [Inox.FMono.fcall_none hO] at hcall
          simp [invTyping, eval, eval_bool, eval_list, lookup_var, hx, hc', hw, hcall, env_types,
            env_vars]
        · simp at hwt
      | _ => simp at hwt
    · simp at hv
  | _ => simp at hv

/-- The invariant of a variable of a datatype holds of a value of its type, with enough
fuel. -/
theorem var_typing_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {bs : List Binding}
    {x s f s0 : Id} {eq : Option Id} {v : Value} (hx : lookup_var bs x = .Ok v)
    (hv : O.has_type R.program (.Env [] []) v (.ADTType s []) = true)
    (hs : lookup_sort R.sorts s = .Ok (.Sort s0 [] (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) (invVarTyping x f) = .Ok (.BoolV true) := by
  simp only [InputRead.program] at hv ⊢
  rw [hO.has_type] at hv
  cases v with
  | ADTV c tps vs =>
    simp only at hv
    split at hv
    · next c' s2 fs2 hc' =>
      rw [hs] at hv
      simp only [Bool.and_eq_true, hO.invariant_holds, decide_eq_true_eq] at hv
      obtain ⟨_, _, N, hN⟩ := hv
      simp only [env_types] at hN
      refine ⟨N, fun m hm => ?_⟩
      rw [Inox.FMono.feval_none hO]
      have hcall := (Inox.FMono.fcall_mono_all (G := noGraph) (O := O)
        (P := .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .PartialFunctions) hm f []
        [] [.ADTV c tps vs]).ok (by rw [Inox.FMono.fcall_none hO]; exact hN)
      rw [Inox.FMono.fcall_none hO] at hcall
      simp [invVarTyping, eval, eval_list, lookup_var, hx, hcall, env_types, env_vars]
    · simp at hv
  | _ => simp at hv

/-- The type `T` without its refinements. -/
def baseTy : Ty → Ty
  | .RefinementType _ U _ => baseTy U
  | T => T

/-- The refinements of the type `U` hold of the value `r` in the environment `env`, as Inox
checks them where it types `r` (`has_type`). -/
def RefHolds (O : Oracle) (R : InputRead) (env : Env) : Ty → Value → Prop
  | .RefinementType y B p, r => O.holds R.program (env_bind env y r) p = true ∧ RefHolds O R env B r
  | _, _ => True

/-- The value `v` is a function value of the type `T` of function values: a closure whose
parameters have the types of those of `T`, up to their refinements, that, applied to values of the types of its
parameters, as `OfTy` types them without their refinements, has values of the type of its
result, as `OfTy` types them without its refinements; and where the arguments are of the types
of the parameters as Inox types them (`have_types`, `params_have_types`), refinements included,
the results are of the type of the result as Inox types them (`has_type`), refinements included,
those nested in it too, where those of a dependent type of function values have the parameters
bound to the arguments. -/
def FunTypedE (O : Oracle) (R : InputRead) (E : List Binding) (T : Ty) (v : Value) : Prop :=
  match T with
  | .FunctionType Ts U => (∃ ps b e, v = .ClosureV ps b e ∧
      erase_all (param_types ps) = erase_all Ts) ∧
    ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → ∀ n r,
      apply O R.program n v xs = .Ok r →
        OfTy R.ctors R.sorts (baseTy U) r ∧
          (O.have_types R.program (Env.Env [] E) xs Ts = true →
            O.has_type R.program (Env.Env [] E) r U = true)
  | .PiType ps U => (∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (param_types qs) = erase_params ps) ∧
    ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs (param_types ps) → ∀ n r,
      apply O R.program n v xs = .Ok r →
        OfTy R.ctors R.sorts (baseTy U) r ∧
          (O.params_have_types R.program (Env.Env [] E) xs ps = true →
            ∃ bs, bind_all (param_ids ps) xs = .Ok bs ∧
              O.has_type R.program (Env.Env [] (append_env bs E)) r U = true)
  | _ => False

/-- `FunTypedE` in the environment without variables. -/
abbrev FunTyped (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop := FunTypedE O R [] T v

/-- The value `r` of the result type `U` of a type of function values of integers and Booleans
is, where `U` is a type of function values of integers and Booleans to integers or Booleans, a
function value whose applications to values of the types of its parameters have values of the
type of its result, as `OfTy` types them without its refinements. -/
def FunInner (O : Oracle) (R : InputRead) : Ty → Value → Prop
  | .FunctionType Ts U, r => (∀ T ∈ Ts, intOrBool T = true) → intOrBool (baseTy U) = true →
    ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → ∀ n r',
      apply O R.program n r xs = .Ok r' → OfTy R.ctors R.sorts (baseTy U) r'
  | _, _ => True

/-- The value `v` is a function value of the type `T` of function values without refinements:
a closure that, applied to values of the types of its parameters, has values of the type of its
result, as `OfTy` types them, which, where the parameters are integers or Booleans, are
function values of their type as `FunInner` types them. -/
def FunPlain (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  match T with
  | .FunctionType Ts U => (∃ ps b e, v = .ClosureV ps b e) ∧
    ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → ∀ n r,
      apply O R.program n v xs = .Ok r → OfTy R.ctors R.sorts (baseTy U) r ∧
        ((∀ T ∈ Ts, intOrBool T = true) → FunInner O R U r)
  | .PiType ps U => (∃ ps b e, v = .ClosureV ps b e) ∧
    ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs (param_types ps) → ∀ n r,
      apply O R.program n v xs = .Ok r → OfTy R.ctors R.sorts (baseTy U) r
  | _ => False

/-- A value that Inox gives a type gives it the type without its refinements. -/
theorem has_type_base {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {r : Value} :
    ∀ U, O.has_type P env r U = true → O.has_type P env r (baseTy U) = true
  | .RefinementType _ B _, h => by
    rw [hO.has_type] at h
    simp only [Bool.and_eq_true] at h
    exact has_type_base hO B h.1
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => h

/-- The integers or the Booleans that Inox gives a type of them are of it for `OfTy`. -/
theorem ofTy_intOrBool {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {r : Value} :
    ∀ U, intOrBool (baseTy U) = true → O.has_type P env r U = true → OfTy cs ss (baseTy U) r
  | .RefinementType _ B _, hb, h => by
    rw [hO.has_type] at h
    simp only [Bool.and_eq_true] at h
    exact ofTy_intOrBool hO B hb h.1
  | .IntegerType, _, h => by rw [hO.has_type] at h; cases r <;> simp at h; exact .int _
  | .BooleanType, _, h => by rw [hO.has_type] at h; cases r <;> simp at h; exact .bool _
  | .UnitType, hb, _ | .CharType, hb, _ | .RealType, hb, _
  | .StringType, hb, _ | .BVType _ _, hb, _ | .FPType _ _, hb, _ | .RoundingModeType, hb, _
  | .TypeParameter _, hb, _ | .TupleType _, hb, _ | .SetType _, hb, _ | .BagType _, hb, _
  | .MapType _ _, hb, _ | .FunctionType _ _, hb, _ | .ADTType _ _, hb, _ | .PropType, hb, _
  | .PiType _ _, hb, _ | .SigmaType _ _, hb, _ => by simp [baseTy, intOrBool] at hb

/-- Integers and Booleans of types of integers and Booleans are of them as Inox types them. -/
theorem have_types_intOrBool {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ Ts, intOrBool T = true) → O.have_types P env xs Ts = true
  | [], [], .nil, _ => by rw [hO.have_types]
  | _ :: _, T :: Ts, .cons h hs, hT => by
    rw [hO.have_types]
    simp only [Bool.and_eq_true]
    refine ⟨?_, have_types_intOrBool hO hs fun U hU => hT U (List.mem_cons_of_mem _ hU)⟩
    have h1 := hT T List.mem_cons_self
    rw [hO.has_type]
    cases T <;> simp [intOrBool] at h1 <;> cases h <;> rfl

/-- Integers and Booleans of parameters of integers and Booleans are of them as Inox types
them. -/
theorem params_have_types_intOrBool {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {ps : List Param},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types ps) →
      (∀ T ∈ param_types ps, intOrBool T = true) → O.params_have_types P env xs ps = true
  | [], [], .nil, _ => by rw [hO.params_have_types]
  | [], .Param _ _ :: _, h, _ => by simp [param_types] at h
  | _ :: _, .Param x T :: ps, .cons h hs, hT => by
    rw [hO.params_have_types]
    simp only [Bool.and_eq_true]
    refine ⟨?_, params_have_types_intOrBool hO hs fun U hU =>
      hT U (by simp [param_types, hU])⟩
    have h1 := hT T (by simp [param_types])
    rw [hO.has_type]
    cases T <;> simp [intOrBool] at h1 <;> cases h <;> rfl

/-- A function value of a type of function values has, on arguments of the types of its
parameters, values of the type of its result. -/
theorem fht_typed {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {f : Value}
    {Ts : List Ty} {U : Ty} (h : O.function_has_type P env f Ts U = true) {vs : List Value}
    {fuel : Int} {r : Value} (hvs : O.have_types P env vs Ts = true)
    (ha : apply O P fuel f vs = .Ok r) : O.has_type P env r U = true := by
  rw [hO.function_has_type] at h
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r
  simp only [ha, hvs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this.2

/-- A function value of a dependent type of function values has, on arguments of the types of
its parameters, values of the type of its result where the parameters are the arguments. -/
theorem pht_typed {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {f : Value}
    {ps : List Param} {U : Ty} (h : O.pi_has_type P env f ps U = true) {vs : List Value}
    {fuel : Int} {r : Value} {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs)
    (hvs : O.params_have_types P env vs ps = true) (ha : apply O P fuel f vs = .Ok r) :
    O.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U = true := by
  rw [hO.pi_has_type] at h
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r bs
  simp only [ha, hbs, hvs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at this
  exact this.2

/-- A value that Inox gives its type is of it as `FunInner` types it. -/
theorem funInner_of {O : Oracle} (hO : O.Sound) {R : InputRead} {env : Env} {U : Ty}
    {r : Value} (hr : O.has_type R.program env r U = true) : FunInner O R U r := by
  cases U with
  | FunctionType Ts' U' =>
    intro hTs' hU' ys hys n r' ha
    rw [hO.has_type] at hr
    cases r with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true] at hr
      exact ofTy_intOrBool hO U' hU'
        (fht_typed hO hr.1.2 (have_types_intOrBool hO hys hTs') ha)
    | _ => simp at hr
  | _ => trivial

theorem closure_of_typed {v : Value} {p : List Param → Prop}
    (h : ∃ ps b e, v = .ClosureV ps b e ∧ p ps) : ∃ ps b e, v = .ClosureV ps b e :=
  let ⟨ps, b, e, hv, _⟩ := h; ⟨ps, b, e, hv⟩

theorem funTyped_funPlain {O : Oracle} (hO : O.Sound) {R : InputRead} {T : Ty} {v : Value}
    {E : List Binding} (h : FunTypedE O R E T v) : FunPlain O R T v := by
  unfold FunTypedE at h; unfold FunPlain
  split at h
  · exact ⟨closure_of_typed h.1, fun xs hxs n r ha => ⟨(h.2 xs hxs n r ha).1,
      fun hTs => funInner_of hO ((h.2 xs hxs n r ha).2 (have_types_intOrBool hO hxs hTs))⟩⟩
  · exact ⟨closure_of_typed h.1, fun xs hxs n r ha => (h.2 xs hxs n r ha).1⟩
  · exact h.elim

/-- The refinements of a type that Inox gives a value hold of it. -/
theorem refHolds_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} {env : Env}
    {r : Value} : ∀ U, O.has_type R.program env r U = true → RefHolds O R env U r
  | .RefinementType y B p, h => by
    rw [hO.has_type] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.2, refHolds_of_has_type hO B h.1⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .ADTType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp [RefHolds]

/-- Integers are of parameters of integers. -/
theorem params_have_types_ints {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ (ps : List Param) (xs : List Value) (env : Env),
      (∀ T ∈ param_types ps, T = .IntegerType) → (∀ a ∈ xs, ∃ i, a = .IntV i) →
        xs.length = ps.length → O.params_have_types P env xs ps = true
  | [], [], _, _, _, _ => by rw [hO.params_have_types]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | .Param x T :: ps, a :: xs, env, hT, ha, hl => by
    rw [hO.params_have_types]
    have hT0 : T = .IntegerType := hT T (by simp [param_types])
    obtain ⟨i, rfl⟩ := ha a (by simp)
    subst hT0
    simp only [Bool.and_eq_true]
    refine ⟨by rw [hO.has_type], params_have_types_ints hO ps xs _
      (fun T h => hT T (by simp [param_types, h])) (fun a h => ha a (by simp [h]))
      (by simpa using hl)⟩

/-- The parameters `ps`, of the types `Ts` position by position, where there are types. -/
def interpParams : List Id → List Ty → List Param
  | [], _ => []
  | x :: ps, [] => .Param x .UnitType :: interpParams ps []
  | x :: ps, T :: Ts => .Param x T :: interpParams ps Ts

/-- The closure that the interpretation of an uninterpreted function of the type `T`, of the
parameters `ps` and the body `b`, is: its calls evaluate `b` where `ps` are the arguments. -/
def interpClosure (T : Ty) (ps : List Id) (b : Expr) : Value :=
  let Ts := match T with
    | .FunctionType Ts _ => Ts
    | .PiType qs _ => param_types qs
    | _ => []
  .ClosureV (interpParams ps Ts) b (.Env [] [])

theorem param_ids_interpParams : ∀ (ps : List Id) (Ts : List Ty),
    param_ids (interpParams ps Ts) = ps
  | [], _ => by simp [interpParams, param_ids]
  | x :: ps, [] => by simp [interpParams, param_ids, param_ids_interpParams ps []]
  | x :: ps, _ :: Ts => by simp [interpParams, param_ids, param_ids_interpParams ps Ts]

theorem append_env_nil : ∀ bs : List Binding, append_env bs [] = bs
  | [] => by simp [append_env]
  | _ :: bs => by simp [append_env, append_env_nil bs]

/-- The interpretation that `lookup_interpretation` finds is in the list, of its name and its
type arguments. -/
theorem lookup_interpretation_mem : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {i : Interpretation}, lookup_interpretation is f tps = .Ok i →
      i ∈ is ∧ ∃ ps b, i = .Interpretation f tps ps b
  | [], _, _, _, h => by simp [lookup_interpretation] at h
  | .Interpretation g us ps b :: is, f, tps, i, h => by
    rw [lookup_interpretation] at h
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact ⟨List.mem_cons_self, ps, b, rfl⟩
    · obtain ⟨hm, hi⟩ := lookup_interpretation_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hi⟩

/-- An application of the closure of an interpretation is its call. -/
theorem fapply_interp {O : Oracle} {P : Program} {fuel : Int} {T : Ty} {ps : List Id}
    {b : Expr} {vs : List Value} {bs : List Binding} (hpos : ¬ fuel ≤ 0)
    (hbs : bind_all ps vs = .Ok bs) :
    fapply noGraph O P fuel (interpClosure T ps b) vs =
      feval noGraph O P (fuel - 1) (.Env [] bs) b := by
  simp only [interpClosure]
  rw [fapply]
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

/-- Where the variables of a predicate of `pShape` are integers in the environment that `ρ`
gives, it has the value that `pevalE` gives it. -/
theorem eval_pevalV {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)} :
    ∀ p, pShape p = true →
      (∀ x ∈ pVars p, ∀ w, lookup_var (env_vars env) x = .Ok w →
        ρ.lookup x = some w ∧ ∃ i, w = .IntV i) →
      ∀ v, eval O P fuel env p = .Ok v →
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
    obtain ⟨h1, i, rfl⟩ := hρ x (by simp [pVars]) v hv
    exact ⟨h1, fun w hw => .inl ⟨i, hw.symm⟩⟩
  | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    intro hs hρ v hv
    have iha := ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl
    have ihb := ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [eval] at hv
    split at hv
    · next va hva =>
      split at hv
      · next vb hvb =>
        obtain ⟨ea, ta⟩ := iha hs.1 (fun x hx => hρ x (by simp [pVars, hx])) va hva
        obtain ⟨eb, tb⟩ := ihb hs.2 (fun x hx => hρ x (by simp [pVars, hx])) vb hvb
        rcases ta va rfl with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases tb vb rfl with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          simp [arith_lt, arith_le] at hv <;> subst hv <;>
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

/-- Where the variables of the environment are integers that `ρ` gives, a predicate of `pShape`
has the value that `pevalE` gives it. -/
theorem eval_pevalE {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)}
    (hρ : ∀ x w, lookup_var (env_vars env) x = .Ok w → ρ.lookup x = some w ∧ ∃ i, w = .IntV i) :
    ∀ p, pShape p = true → ∀ v, eval O P fuel env p = .Ok v →
      pevalE ρ p = some v ∧ ∀ w, v = w → (∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b :=
  fun p hp => eval_pevalV p hp fun x _ => hρ x

/-- The types of the parameters of a type of function values. -/
def paramTys : Ty → List Ty
  | .FunctionType Ts _ => Ts
  | .PiType ps _ => param_types ps
  | _ => []

/-- The type `T` of function values where the type parameters of `σ` are their types. -/
def tyAt (σ : List (Id × Ty)) : Ty → Ty
  | .FunctionType Ts U =>
    .FunctionType (Inox.Simplified.substTys σ Ts) (Inox.Simplified.substTy σ U)
  | .PiType ps U => .PiType (Inox.Simplified.substParams σ ps) (Inox.Simplified.substTy σ U)
  | T => Inox.Simplified.substTy σ T

theorem tyAt_nil (T : Ty) : tyAt [] T = T := by
  cases T <;> simp [tyAt, Inox.Simplified.substTy_nil, Inox.Simplified.substTys_nil,
    Inox.Simplified.substParams_nil]

/-- The interpretations of the uninterpreted functions that the definitions call are function
values of their types, at the type arguments of the interpretation: their results are of the
type of the result, refinements included, as those of the variables of function values are,
where they have results; those without type parameters have interpretations. -/
def InputRead.InterpsTyped (O : Oracle) (R : InputRead) : Prop :=
  (∀ f T, (f, [], T) ∈ R.unintTys → ∃ ps b, Interpretation.Interpretation f [] ps b ∈ R.interps) ∧
  ∀ f tparams T, (f, tparams, T) ∈ R.unintTys → ∀ tps ps b,
    Interpretation.Interpretation f tps ps b ∈ R.interps → tparams.length = tps.length →
      let T' := tyAt (tparams.zip tps) T
      FunTyped O R T' (interpClosure T' ps b)

/-- The type of the result of a type of function values without its refinements, and without
those of its own result where it is a type of function values. -/
def plainRes (U : Ty) : Ty :=
  match baseTy U with
  | .FunctionType Ts U' => .FunctionType Ts (baseTy U')
  | B => B

/-- A value of a type without its refinements is one of the type. -/
theorem ofTy_of_base {cs : List Constructor} {ss : List ADTSort} {x : Value} :
    ∀ T : Ty, OfTy cs ss (baseTy T) x → OfTy cs ss T x
  | .RefinementType _ B _, h => .refine (ofTy_of_base B h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => h

theorem ofTys_of_base {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs (Ts.map baseTy) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts
  | [], [], _ => .nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, T :: _, .cons h hs => .cons (ofTy_of_base T h) (ofTys_of_base hs)

/-- The type of function values without the refinements of its result, without the dependency
of its result on its parameters, and, where its result is not a function value, without the
refinements of its parameters. -/
def plainTy : Ty → Ty
  | .FunctionType Ts U =>
    .FunctionType (if isArrow (baseTy U) then Ts else Ts.map baseTy) (plainRes U)
  | .PiType ps U =>
    .FunctionType (if isArrow (baseTy U) then param_types ps else (param_types ps).map baseTy)
      (baseTy U)
  | T => T

/-- The dependent type of function values of parameters without refinements is lowered with
their types. -/
theorem plainTy_pi_base {ps : List Param} {U : Ty} (h : ∀ T ∈ param_types ps, baseTy T = T) :
    plainTy (.PiType ps U) = .FunctionType (param_types ps) (baseTy U) := by
  simp only [plainTy]
  split
  · rfl
  · rw [List.map_congr_left h]; simp

theorem refHolds_base {O : Oracle} {R : InputRead} {env : Env} {r : Value} :
    ∀ U, RefHolds O R env (baseTy U) r
  | .RefinementType _ B _ => refHolds_base B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [baseTy, RefHolds]

theorem baseTy_baseTy : ∀ U, baseTy (baseTy U) = baseTy U
  | .RefinementType _ B _ => baseTy_baseTy B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [baseTy]

/-- A function value of a type is one of the type without refinements or dependency. -/
theorem plainRes_of {O : Oracle} {R : InputRead} {U : Ty} {r : Value}
    (h1 : OfTy R.ctors R.sorts (baseTy U) r) :
    OfTy R.ctors R.sorts (baseTy (plainRes U)) r ∧
      (FunInner O R (baseTy U) r → FunInner O R (plainRes U) r) := by
  unfold plainRes
  split
  · next Ts U' hb =>
    rw [hb] at h1 ⊢
    cases h1
    refine ⟨.fn, fun h2 hTs hU ys hys n r' ha => ?_⟩
    rw [baseTy_baseTy] at hU ⊢
    exact h2 hTs hU ys hys n r' ha
  · exact ⟨by rw [baseTy_baseTy]; exact h1, id⟩

theorem funTyped_plain {O : Oracle} (hO : O.Sound) {R : InputRead} {T : Ty} {v : Value}
    {E : List Binding} (h : FunTypedE O R E T v) : FunPlain O R (plainTy T) v := by
  cases T
  case FunctionType Ts U =>
    refine ⟨closure_of_typed h.1, fun xs hxs n r ha => ?_⟩
    by_cases hA : isArrow (baseTy U) = true
    · simp only [hA, if_true] at hxs ⊢
      have h1 := plainRes_of (O := O) (h.2 xs hxs n r ha).1
      exact ⟨h1.1, fun hTs => h1.2 (funInner_of hO
        (has_type_base hO U ((h.2 xs hxs n r ha).2 (have_types_intOrBool hO hxs hTs))))⟩
    · simp only [hA] at hxs ⊢
      have h1 := plainRes_of (O := O) (h.2 xs (ofTys_of_base hxs) n r ha).1
      refine ⟨h1.1, fun _ => ?_⟩
      unfold plainRes
      revert hA
      cases baseTy U <;> simp [isArrow, FunInner]
  all_goals first | (simp [FunTyped, FunTypedE] at h; done) | skip
  next ps U =>
    refine ⟨closure_of_typed h.1, fun xs hxs n r ha => ?_⟩
    by_cases hA : isArrow (baseTy U) = true
    · simp only [hA, if_true] at hxs ⊢
      refine ⟨by rw [baseTy_baseTy]; exact (h.2 xs hxs n r ha).1, fun hTs => ?_⟩
      obtain ⟨bs, -, ht⟩ := (h.2 xs hxs n r ha).2 (params_have_types_intOrBool hO hxs hTs)
      exact funInner_of hO (has_type_base hO U ht)
    · simp only [hA] at hxs ⊢
      refine ⟨by rw [baseTy_baseTy]; exact (h.2 xs (ofTys_of_base hxs) n r ha).1, fun _ => ?_⟩
      revert hA
      cases baseTy U <;> simp [isArrow, FunInner]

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

mutual
/-- The types without type parameters of the integers, the Booleans and the sorts of
`sortPlainG`. -/
def groundOk (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s args => sortPlainG ss s args.length && groundsOk ss args
  | _ => false
def groundsOk (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => groundOk ss T && groundsOk ss Ts
end

mutual
/-- `T` is, in the environment of types `tenv`, the type without type parameters `G`. -/
inductive GR (ss : List ADTSort) : List TypeBinding → Ty → Ty → Prop where
  | int (tenv : List TypeBinding) : GR ss tenv .IntegerType .IntegerType
  | bool (tenv : List TypeBinding) : GR ss tenv .BooleanType .BooleanType
  | tp {tenv uenv : List TypeBinding} {a b : Id} {u G : Ty}
      (hl : lookup_type tenv a = some (.TypeBinding b u uenv)) (h : GR ss uenv u G) :
      GR ss tenv (.TypeParameter a) G
  | adt {tenv : List TypeBinding} {s : Id} {args Gs : List Ty}
      (hs : sortPlainG ss s args.length = true) (h : GRs ss tenv args Gs) :
      GR ss tenv (.ADTType s args) (.ADTType s Gs)
inductive GRs (ss : List ADTSort) : List TypeBinding → List Ty → List Ty → Prop where
  | nil (tenv : List TypeBinding) : GRs ss tenv [] []
  | cons {tenv : List TypeBinding} {T G : Ty} {Ts Gs : List Ty} (h : GR ss tenv T G)
      (hr : GRs ss tenv Ts Gs) : GRs ss tenv (T :: Ts) (G :: Gs)
end

mutual
theorem gr_ground (ss : List ADTSort) (tenv : List TypeBinding) :
    ∀ T : Ty, groundOk ss T = true → GR ss tenv T T
  | .IntegerType, _ => .int _
  | .BooleanType, _ => .bool _
  | .ADTType s args, h => by
    simp only [groundOk, Bool.and_eq_true] at h
    exact .adt h.1 (grs_ground ss tenv args h.2)
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [groundOk] at h
theorem grs_ground (ss : List ADTSort) (tenv : List TypeBinding) :
    ∀ Ts : List Ty, groundsOk ss Ts = true → GRs ss tenv Ts Ts
  | [], _ => .nil _
  | T :: Ts, h => by
    simp only [groundsOk, Bool.and_eq_true] at h
    exact .cons (gr_ground ss tenv T h.1) (grs_ground ss tenv Ts h.2)
end

mutual
theorem erase_ground (ss : List ADTSort) : ∀ T : Ty, groundOk ss T = true → erase T = T
  | .IntegerType, _ | .BooleanType, _ => by simp [erase]
  | .ADTType s args, h => by
    simp only [groundOk, Bool.and_eq_true] at h
    simp only [erase, erase_all_ground ss args h.2]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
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
      exact ⟨T, G, by simp [bind_types, lookup_type], by simp [List.lookup], hT⟩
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

theorem grs_length {ss : List ADTSort} {tenv : List TypeBinding} :
    ∀ {Ts Gs : List Ty}, GRs ss tenv Ts Gs → Ts.length = Gs.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ hr => by simp [grs_length hr]

theorem pht_g {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft} {tenv : List TypeBinding}
    {tps : List Id} {args Gs : List Ty} (hG : GRs ss tenv args Gs) (hl : tps.length = args.length)
    {vs : List Value}
    (ih : ∀ (v : Value) (T G : Ty) (vars : List Binding), v ∈ vs →
      GR ss (bind_types tps args tenv) T G → OfTy cs ss G v →
      O.has_type (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) v T = true) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldOk ss tps T = true) →
      OfTys cs ss (substParams (tps.zip Gs) fs) vs →
      O.params_have_types (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) vs
        fs = true := by
  induction vs with
  | nil =>
    intro fs vars _ h
    cases fs with
    | nil => rw [hO.params_have_types]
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
    rw [hO.params_have_types]
    simp only [Bool.and_eq_true, env_bind]
    exact ⟨ih v _ _ _ (.head _) (gr_subst hG hl T (hf f T (.head _))) h1,
      ihv (fun w U G e hw => ih w U G e (.tail _ hw)) fs _
        (fun g U hq => hf g U (.tail _ hq)) hr⟩

mutual
/-- The values that `OfTy` gives a type without type parameters are of the types that are it
in an environment of types, for Inox. -/
theorem has_type_gr {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hC : ctorsPlainG cs ss = true) (k : Nat)
    (ih : ∀ (v : Value) (T G : Ty) (tenv : List TypeBinding) (vars : List Binding),
      sizeOf v < k → GR ss tenv T G → OfTy cs ss G v →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true) :
    ∀ {tenv : List TypeBinding} {T G : Ty}, GR ss tenv T G → ∀ (v : Value) (vars : List Binding),
      sizeOf v < k + 1 → OfTy cs ss G v →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true
  | _, _, _, .int _, _, _, _, hv => by cases hv; rw [hO.has_type]
  | _, _, _, .bool _, _, _, _, hv => by cases hv; rw [hO.has_type]
  | _, _, _, .tp hl h, v, _, hk, hv => by
    rw [hO.has_type]
    simp only [env_types, hl]
    exact has_type_gr hO hC k ih h v [] hk hv
  | tenv, _, _, @GR.adt _ _ s args Gs hs h, v, vars, hk, hv => by
    cases hv with
    | @adt c _ _ fs vs tparams inv eq hc hsort hl hvs vtps he =>
    subst he
    simp only [sortPlainG, hsort] at hs
    split at hs <;> try (cases hs; done)
    next heq =>
    cases heq
    have hl' : tparams.length = args.length := by simpa using hs
    have hfs : ∀ f T, Param.Param f T ∈ fs → fieldOk ss tparams T = true := by
      have hm := (lookup_ctor_mem hc).1
      have := List.all_eq_true.mp hC _ hm
      simp only [hsort, List.all_eq_true] at this
      intro f T hp
      exact this _ hp
    rw [hO.has_type]
    simp only [hc, hsort, decide_true, Bool.true_and, Bool.and_true, env_types,
      grs_resolve hO h]
    refine pht_g hO h hl' (fun w U G e hw hU hwt => ih w U G _ e ?_ hU hwt) fs _ hfs hvs
    have := List.sizeOf_lt_of_mem hw
    simp only [Value.ADTV.sizeOf_spec] at hk
    omega
theorem has_type_grs {ss : List ADTSort} :
    ∀ {tenv : List TypeBinding} {Ts Gs : List Ty}, GRs ss tenv Ts Gs → True
  | _, _, _, .nil _ => trivial
  | _, _, _, .cons _ hr => has_type_grs hr
end

theorem has_type_gr_all {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hC : ctorsPlainG cs ss = true) : ∀ (k : Nat) (v : Value) (T G : Ty)
      (tenv : List TypeBinding) (vars : List Binding), sizeOf v < k → GR ss tenv T G →
      OfTy cs ss G v → O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true
  | 0, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, _, _, _, vars, hk, h, hv =>
    has_type_gr hO hC k (has_type_gr_all hO hC k) h v vars hk hv

/-- The types of arguments that `OfTy` and Inox type alike where no type argument binds the
type parameters: the integers, the Booleans, the type parameters, the datatypes without
type parameters nor invariants whose fields are of them in turn, and the datatypes without
invariants of type arguments without type parameters (`groundOk`) whose fields are of
`fieldOk`. -/
def argTyOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ => true
  | .ADTType s [] => sortPlain ss s && ctorsPlain cs ss
  | .ADTType s args => groundOk ss (.ADTType s args) && ctorsPlainG cs ss
  | _ => false

theorem pht_plain {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vs : List Value}
    (ih : ∀ (v : Value) (T : Ty) (vars : List Binding), v ∈ vs → fieldPlain ss T = true →
      OfTy cs ss T v → O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T = true) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldPlain ss T = true) → OfTys cs ss fs vs →
      O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] vars) vs fs = true := by
  induction vs with
  | nil =>
    intro fs vars _ h
    cases h
    rw [hO.params_have_types]
  | cons v vs ihv =>
    intro fs vars hf h
    cases h with
    | cons h1 hr =>
      rw [hO.params_have_types]
      simp only [Bool.and_eq_true, env_bind]
      exact ⟨ih v _ _ (.head _) (hf _ _ (.head _)) h1,
        ihv (fun w U e hw => ih w U e (.tail _ hw)) _ _ (fun f U hq => hf f U (.tail _ hq)) hr⟩

theorem has_type_plain {O : Oracle} (hO : O.Sound) {fns cs ss is eqs}
    (hC : ctorsPlain cs ss = true) : ∀ (k : Nat) (v : Value) (T : Ty) (vars : List Binding),
      sizeOf v < k → fieldPlain ss T = true → OfTy cs ss T v →
      O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T = true
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, T, vars, hk, hT, h => by
    cases T with
    | IntegerType => cases h; rw [hO.has_type]
    | BooleanType => cases h; rw [hO.has_type]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [fieldPlain] at hT
      | nil =>
      cases h with
      | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
      simp only [fieldPlain, sortPlain, hs] at hT
      split at hT <;> try (cases hT; done)
      next heq =>
      cases heq
      subst he
      have hfs : ∀ f T, Param.Param f T ∈ fs → fieldPlain ss T = true := by
        have hm := (lookup_ctor_mem hc).1
        have := List.all_eq_true.mp hC _ hm
        simp only [sortPlain, hs, Bool.not_true, Bool.false_or, List.all_eq_true] at this
        intro f T hp
        exact this _ hp
      rw [hO.has_type]
      simp only [hc, hs, decide_true, Bool.true_and, Bool.and_true, env_types, bind_types,
        hO.resolve_all, erase_all]
      simp only [List.zip_nil_left, Inox.Simplified.substParams_nil] at hvs
      refine pht_plain hO (fun w U e hw hU hwt => has_type_plain hO hC k w U e ?_ hU hwt)
        fs _ hfs hvs
      have := List.sizeOf_lt_of_mem hw
      simp only [Value.ADTV.sizeOf_spec] at hk
      omega
    | _ => simp [fieldPlain] at hT

theorem has_type_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding}
    {x : Value} {T : Ty}
    (h : OfTy cs ss T x) (hT : argTyOk cs ss T = true) :
    O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) x T = true := by
  cases T with
  | IntegerType => cases h; rw [hO.has_type]
  | BooleanType => cases h; rw [hO.has_type]
  | TypeParameter a => cases h; rw [hO.has_type]; simp [env_types, lookup_type]
  | ADTType s args =>
    cases args with
    | cons a as =>
      simp only [argTyOk, Bool.and_eq_true] at hT
      exact has_type_gr_all hO hT.2 _ x _ _ [] vars (Nat.lt_succ_self _)
        (gr_ground ss [] _ hT.1) h
    | nil =>
    simp only [argTyOk, Bool.and_eq_true] at hT
    exact has_type_plain hO hT.2 _ x _ vars (Nat.lt_succ_self _) (by simp [fieldPlain, hT.1]) h
  | _ => simp [argTyOk] at hT

theorem have_types_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ Ts, argTyOk cs ss T = true) →
      O.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs Ts = true
  | [], [], .nil, _ => by rw [hO.have_types]
  | _ :: _, T :: Ts, .cons h hs, hT => by
    rw [hO.have_types]
    simp only [Bool.and_eq_true]
    exact ⟨has_type_arg hO h (hT T List.mem_cons_self),
      have_types_arg hO hs fun U hU => hT U (List.mem_cons_of_mem _ hU)⟩

theorem params_have_types_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} :
    ∀ {xs : List Value} {ps : List Param} {vars : List Binding},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types ps) →
      (∀ T ∈ param_types ps, argTyOk cs ss T = true) →
      O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs ps = true
  | [], [], _, .nil, _ => by rw [hO.params_have_types]
  | [], .Param _ _ :: _, _, h, _ => by simp [param_types] at h
  | _ :: _, .Param x T :: ps, _, .cons h hs, hT => by
    rw [hO.params_have_types]
    simp only [Bool.and_eq_true, env_bind]
    exact ⟨has_type_arg hO h (hT T (by simp [param_types])),
      params_have_types_arg hO hs fun U hU => hT U (by simp [param_types, hU])⟩

theorem ofTy_tparam {O : Oracle} (hO : O.Sound) {P : Program} {vars : List Binding}
    {cs : List Constructor} {ss : List ADTSort} {r : Value} {a : Id}
    (h : O.has_type P (.Env [] vars) r (.TypeParameter a) = true) :
    OfTy cs ss (.TypeParameter a) r := by
  rw [hO.has_type] at h
  cases r <;> simp [env_types, lookup_type] at h
  exact .tparam _ _

/-- The types of results of which the values that Inox types are of their types for `OfTy`:
integers, Booleans, type parameters and function values, under refinements. -/
def resTyOk (U : Ty) : Bool :=
  match baseTy U with
  | .IntegerType | .BooleanType | .FunctionType _ _ | .TypeParameter _ => true
  | _ => false

/-- The types of `argTyOk`, and their refinements: `OfTy` and Inox type the values of the types
they refine alike. -/
def argTyOkR (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .RefinementType _ T _ => argTyOk cs ss T
  | T => argTyOk cs ss T

/-- A type of `argTyOk` has no refinements. -/
theorem erase_arg {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argTyOk cs ss T = true) : erase T = T := by
  cases T with
  | ADTType s args =>
    cases args with
    | nil => simp [erase, erase_all]
    | cons a as =>
      simp only [argTyOk, Bool.and_eq_true] at h
      exact erase_ground ss _ h.1
  | _ => first | (simp [erase]; done) | simp [argTyOk] at h

theorem has_type_argE {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding}
    {x : Value} {T : Ty}
    (h : OfTy cs ss T x) (hT : argTyOkR cs ss T = true) :
    O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) x (erase T) = true := by
  cases T with
  | RefinementType y T0 q =>
    simp only [argTyOkR] at hT
    cases h with
    | refine h0 =>
    rw [erase, erase_arg hT]
    exact has_type_arg hO h0 hT
  | _ =>
    simp only [argTyOkR] at hT
    rw [erase_arg hT]
    exact has_type_arg hO h hT

theorem have_types_argE {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ Ts, argTyOkR cs ss T = true) →
      O.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs (erase_all Ts) = true
  | [], [], .nil, _ => by simp only [erase_all]; rw [hO.have_types]
  | _ :: _, T :: Ts, .cons h hs, hT => by
    simp only [erase_all]
    rw [hO.have_types]
    simp only [Bool.and_eq_true]
    exact ⟨has_type_argE hO h (hT T List.mem_cons_self),
      have_types_argE hO hs fun U hU => hT U (List.mem_cons_of_mem _ hU)⟩

/-- The refinements of a type are those of the type it refines and its own. -/
theorem erase_baseTy : ∀ U : Ty, erase U = erase (baseTy U)
  | .RefinementType _ B _ => by rw [erase, baseTy]; exact erase_baseTy B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType
  | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => rfl

/-- A function value of a type of function values has, on arguments of the types of its
parameters without their refinements, values of the type of its result without its
refinements. -/
theorem fht_erased {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {f : Value}
    {Ts : List Ty} {U : Ty} (h : O.function_has_type P env f Ts U = true) {vs : List Value}
    {fuel : Int} {r : Value} (hvs : O.have_types P env vs (erase_all Ts) = true)
    (ha : apply O P fuel f vs = .Ok r) : O.has_type P env r (erase U) = true := by
  rw [hO.function_has_type] at h
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r
  simp only [ha, hvs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this.1

theorem erase_params_types : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => by simp [erase_params, erase_all, param_types]
  | .Param _ _ :: ps => by simp [erase_params, erase_all, param_types, erase_params_types ps]

/-- A function value of a dependent type of function values has, on arguments of the types of
its parameters without their refinements, values of the type of its result without its
refinements. -/
theorem pht_erased {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {f : Value}
    {ps : List Param} {U : Ty} (h : O.pi_has_type P env f ps U = true) {vs : List Value}
    {fuel : Int} {r : Value} {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs)
    (hvs : O.have_types P env vs (erase_params ps) = true) (ha : apply O P fuel f vs = .Ok r) :
    O.has_type P env r (erase U) = true := by
  rw [hO.pi_has_type] at h
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r bs
  simp only [ha, hbs, hvs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at this
  exact this.1

/-- The types of function values of which `OfTy` and Inox give the arguments the same types:
of parameters of `argTyOk`, which a type of function values may refine, and of a result of
`resTyOk`. -/
def fnTyOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (argTyOkR cs ss) && resTyOk U
  | .PiType ps U => (param_types ps).all (argTyOkR cs ss) && resTyOk U
  | _ => false

theorem ofTy_res {O : Oracle} (hO : O.Sound) {R : InputRead} {vars : List Binding} {r : Value}
    {U : Ty} (hU : resTyOk U = true) (h : O.has_type R.program (.Env [] vars) r U = true) :
    OfTy R.ctors R.sorts (baseTy U) r := by
  have hb := has_type_base hO U h
  unfold resTyOk at hU
  split at hU
  · next he => exact ofTy_intOrBool hO U (by rw [he]; rfl) h
  · next he => exact ofTy_intOrBool hO U (by rw [he]; rfl) h
  · next Ts U' he =>
    rw [he] at hb ⊢
    rw [hO.has_type] at hb
    cases r <;> simp at hb
    exact .fn
  · next a he =>
    rw [he] at hb ⊢
    exact ofTy_tparam hO hb
  · cases hU

theorem ofTy_resE {O : Oracle} (hO : O.Sound) {R : InputRead} {vars : List Binding} {r : Value}
    {U : Ty} (hU : resTyOk U = true)
    (h : O.has_type R.program (.Env [] vars) r (erase U) = true) :
    OfTy R.ctors R.sorts (baseTy U) r := by
  rw [erase_baseTy] at h
  unfold resTyOk at hU
  split at hU
  · next he =>
    rw [he] at h ⊢
    simp only [erase] at h
    rw [hO.has_type] at h
    cases r <;> simp at h
    exact .int _
  · next he =>
    rw [he] at h ⊢
    simp only [erase] at h
    rw [hO.has_type] at h
    cases r <;> simp at h
    exact .bool _
  · next Ts U' he =>
    rw [he] at h ⊢
    rw [erase, hO.has_type] at h
    cases r <;> simp at h
    exact .fn
  · next a he =>
    rw [he] at h ⊢
    simp only [erase] at h
    exact ofTy_tparam hO h
  · cases hU

/-- A function value that Inox gives a type of `fnTyOk` is of it as `FunTyped` types it. -/
theorem funTyped_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} {T : Ty} {v : Value}
    (hT : fnTyOk R.ctors R.sorts T = true) {E : List Binding}
    (h : O.has_type R.program (Env.Env [] E) v T = true) :
    FunTypedE O R E T v := by
  cases T <;> simp only [fnTyOk, Bool.and_eq_true, List.all_eq_true] at hT <;>
    first | (cases hT; done) | skip
  · next Ts U =>
    obtain ⟨hTs, hU⟩ := hT
    rw [hO.has_type] at h
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -⟩ := h
      refine ⟨⟨ps, b, e, rfl, hps⟩, fun xs hxs n r ha => ?_⟩
      exact ⟨ofTy_resE hO hU (fht_erased hO hf (have_types_argE hO hxs hTs) ha),
        fun hht => fht_typed hO hf hht ha⟩
    | _ => simp at h
  · next qs U =>
    obtain ⟨hTs, hU⟩ := hT
    rw [hO.has_type] at h
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -⟩ := h
      refine ⟨⟨ps, b, e, rfl, hps⟩, fun xs hxs n r ha => ?_⟩
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) xs (by
        rw [Inox.Simplified.param_ids_length, ← param_types_len, hxs.length_eq])
      have he := pht_erased hO hf hbs (by
        rw [erase_params_types]; exact have_types_argE hO hxs hTs) ha
      exact ⟨ofTy_resE hO hU he, fun hpt => ⟨bs, hbs, by
        have := pht_typed hO hf hbs hpt ha
        simpa only [env_types, env_vars] using this⟩⟩
    | _ => simp at h

/-- The type of function values `T` where the type parameters are the types of `σ`. -/
def arrowAt (σ : List (Id × Ty)) : Ty → Ty
  | .FunctionType Ts U =>
    .FunctionType (Inox.Simplified.substTys σ Ts) (Inox.Simplified.substTy σ U)
  | T => T

/-- The function values of the fields of the value `v` of a datatype of the type `T` are of the
types of their fields, where the type parameters of the sort are the type arguments of `T`
without their refinements, as `FunPlain` types them. -/
def FieldFns (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  match T, v with
  | .ADTType s Us, .ADTV c _ vs =>
    ∀ fs tparams inv eq, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      lookup_sort R.sorts s = .Ok (.Sort s tparams inv eq) →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true →
          FunPlain O R (arrowAt (tparams.zip (erase_all Us)) T0) w) fs vs
  | _, _ => True

/-- The predicate mentions no variable other than those of `xs`. -/
def pureIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Variable z => xs.contains z
  | .Not a => pureIn xs a
  | .Plus a b | .Minus a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => pureIn xs a && pureIn xs b
  | _ => false

/-- The refinements of the type mention their own variables, those of the parameters of the
dependent types of function values they are in, and `xs` only. -/
def closedIn : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, xs, T => match T with
    | .RefinementType y B p => pureIn (y :: xs) p && closedIn n xs B
    | .FunctionType Ts U => Ts.all (closedIn n xs) && closedIn n xs U
    | .PiType [] U => closedIn n xs U
    | .PiType (.Param x T :: ps) U => closedIn n xs T && closedIn n (x :: xs) (.PiType ps U)
    | .TupleType Ts => Ts.all (closedIn n xs)
    | .SetType A | .BagType A => closedIn n xs A
    | .MapType K V => closedIn n xs K && closedIn n xs V
    | .ADTType _ Ts => Ts.all (closedIn n xs)
    | .SigmaType _ _ => false
    | _ => true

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

/-- A predicate of `pureIn` has the same value in environments that have the same values of its
variables. -/
theorem eval_agree {O : Oracle} {P : Program} {fuel : Int} {xs : List Id} {env1 env2 : Env}
    (h : ∀ x ∈ xs, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x) :
    ∀ e, pureIn xs e = true → eval O P fuel env1 e = eval O P fuel env2 e := by
  intro e
  induction hn : sizeOf e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  cases e with
  | IntegerLiteral _ => intro _; simp only [eval]
  | BooleanLiteral _ => intro _; simp only [eval]
  | Variable z =>
    intro hp
    simp only [pureIn, List.contains_iff_mem] at hp
    simp only [eval, h z hp]
  | Not a =>
    intro hp
    simp only [pureIn] at hp
    simp only [eval, eval_bool, ih _ (by subst hn; simp) a rfl hp]
  | Plus a b | Minus a b | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    intro hp
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl hp.2]
  | _ => intro hp; simp [pureIn] at hp

theorem have_types_congr {O : Oracle} (hO : O.Sound) {P : Program} {env1 env2 : Env} :
    ∀ (Ts : List Ty) (vs : List Value),
      (∀ T ∈ Ts, ∀ v, O.has_type P env1 v T = O.has_type P env2 v T) →
      O.have_types P env1 vs Ts = O.have_types P env2 vs Ts
  | [], [], _ => by rw [hO.have_types P env1, hO.have_types P env2]
  | [], _ :: _, _ => by rw [hO.have_types P env1, hO.have_types P env2]
  | _ :: _, [], _ => by rw [hO.have_types P env1, hO.have_types P env2]
  | T :: Ts, v :: vs, h => by
    rw [hO.have_types P env1 (v :: vs), hO.have_types P env2 (v :: vs)]
    simp only [h T List.mem_cons_self v,
      have_types_congr hO Ts vs fun T' hT' => h T' (List.mem_cons_of_mem _ hT')]

theorem all_have_type_congr {O : Oracle} (hO : O.Sound) {P : Program} {env1 env2 : Env} {T : Ty}
    (h : ∀ v, O.has_type P env1 v T = O.has_type P env2 v T) :
    ∀ vs : List Value, O.all_have_type P env1 vs T = O.all_have_type P env2 vs T
  | [] => by rw [hO.all_have_type P env1, hO.all_have_type P env2]
  | v :: vs => by
    rw [hO.all_have_type P env1 (v :: vs), hO.all_have_type P env2 (v :: vs)]
    simp only [h v, all_have_type_congr hO h vs]

theorem bag_has_type_congr {O : Oracle} (hO : O.Sound) {P : Program} {env1 env2 : Env} {T : Ty}
    (h : ∀ v, O.has_type P env1 v T = O.has_type P env2 v T) :
    ∀ xs : List BagEntry, O.bag_has_type P env1 xs T = O.bag_has_type P env2 xs T
  | [] => by rw [hO.bag_has_type P env1, hO.bag_has_type P env2]
  | .BagEntry x n :: xs => by
    rw [hO.bag_has_type P env1 (_ :: xs), hO.bag_has_type P env2 (_ :: xs)]
    simp only [h x, bag_has_type_congr hO h xs]

theorem map_has_type_congr {O : Oracle} (hO : O.Sound) {P : Program} {env1 env2 : Env}
    {T U : Ty} (h : ∀ v, O.has_type P env1 v T = O.has_type P env2 v T)
    (h' : ∀ v, O.has_type P env1 v U = O.has_type P env2 v U) :
    ∀ xs : List MapEntry, O.map_has_type P env1 xs T U = O.map_has_type P env2 xs T U
  | [] => by rw [hO.map_has_type P env1, hO.map_has_type P env2]
  | .MapEntry k v :: xs => by
    rw [hO.map_has_type P env1 (_ :: xs), hO.map_has_type P env2 (_ :: xs)]
    simp only [h k, h' v, map_has_type_congr hO h h' xs]

theorem append_types_eq : ∀ a b : List Ty, append_types a b = a ++ b
  | [], _ => by simp [append_types]
  | _ :: a, b => by simp [append_types, append_types_eq a b]

mutual
/-- A value is of a type without its refinements whatever the values of the variables. -/
theorem erased_indep {O : Oracle} (hO : O.Sound) {P : Program} {tys : List TypeBinding}
    {vars1 vars2 : List Binding} : ∀ (T : Ty) (v : Value),
      O.has_type P (.Env tys vars1) v (erase T) = O.has_type P (.Env tys vars2) v (erase T)
  | .TupleType ts, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    cases v with
    | TupleV vs => exact have_types_congr hO _ vs (erased_all_indep hO ts)
    | _ => rfl
  | .SetType u, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    cases v with
    | SetV _ xs =>
      show (_ && _) = (_ && _)
      rw [all_have_type_congr hO (erased_indep hO u) xs]
    | _ => rfl
  | .BagType u, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    cases v with
    | BagV _ xs =>
      show (_ && _) = (_ && _)
      rw [bag_has_type_congr hO (erased_indep hO u) xs]
    | _ => rfl
  | .MapType u w, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    cases v with
    | MapV _ _ xs d =>
      show (_ && (_ && _)) = (_ && (_ && _))
      rw [erased_indep hO w d, map_has_type_congr hO (erased_indep hO u) (erased_indep hO w) xs]
    | _ => rfl
  | .FunctionType ts u, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    cases v with
    | ClosureV ps b e =>
      show ((_ && _) && _) = ((_ && _) && _)
      rw [hO.function_has_type P (.Env tys vars1), hO.function_has_type P (.Env tys vars2),
        hO.function_terminates P (.Env tys vars1), hO.function_terminates P (.Env tys vars2)]
      have h1 : ∀ vs, O.have_types P (.Env tys vars1) vs (erase_all ts) =
          O.have_types P (.Env tys vars2) vs (erase_all ts) :=
        fun vs => have_types_congr hO _ vs (erased_all_indep hO ts)
      have h2 := erased_indep (vars1 := vars1) (vars2 := vars2) (tys := tys) (P := P) hO u
      congr 1
      · congr 1
        refine decide_eq_decide.mpr (forall_congr' fun vs => forall_congr' fun fuel =>
          forall_congr' fun r => ?_)
        rw [erase_all_erase_all, erase_erase, h1 vs, h2 r]
      · rcases P with ⟨_, _, _, _, _, _ | _⟩
        · rfl
        · exact decide_eq_decide.mpr (forall_congr' fun vs => by rw [h1 vs])
    | _ => rfl
  | .ADTType s ts, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    rfl
  | .RefinementType x u p, v => by
    simp only [erase]
    exact erased_indep hO u v
  | .PiType qs u, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    cases v with
    | ClosureV ps b e =>
      show ((_ && _) && _) = ((_ && _) && _)
      rw [hO.function_has_type P (.Env tys vars1), hO.function_has_type P (.Env tys vars2),
        hO.function_terminates P (.Env tys vars1), hO.function_terminates P (.Env tys vars2)]
      have h1 : ∀ vs, O.have_types P (.Env tys vars1) vs (erase_params qs) =
          O.have_types P (.Env tys vars2) vs (erase_params qs) :=
        fun vs => have_types_congr hO _ vs (erased_params_indep hO qs)
      have h2 := erased_indep (vars1 := vars1) (vars2 := vars2) (tys := tys) (P := P) hO u
      congr 1
      · congr 1
        refine decide_eq_decide.mpr (forall_congr' fun vs => forall_congr' fun fuel =>
          forall_congr' fun r => ?_)
        rw [erase_all_erase_params, erase_erase, h1 vs, h2 r]
      · rcases P with ⟨_, _, _, _, _, _ | _⟩
        · rfl
        · exact decide_eq_decide.mpr (forall_congr' fun vs => by rw [h1 vs])
    | _ => rfl
  | .SigmaType qs u, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
    cases v with
    | TupleV vs =>
      refine have_types_congr hO _ vs fun T hT => ?_
      rw [append_types_eq] at hT
      rcases List.mem_append.mp hT with hT | hT
      · exact erased_params_indep hO qs T hT
      · simp only [List.mem_singleton] at hT
        subst hT
        exact erased_indep hO u
    | _ => rfl
  | .TypeParameter x, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)] <;> rfl
  | .IntegerType, v | .BooleanType, v | .UnitType, v | .CharType, v | .RealType, v
  | .StringType, v | .BVType _ _, v | .FPType _ _, v | .RoundingModeType, v | .PropType, v => by
    simp only [erase]
    rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
theorem erased_all_indep {O : Oracle} (hO : O.Sound) {P : Program} {tys : List TypeBinding}
    {vars1 vars2 : List Binding} : ∀ (ts : List Ty), ∀ T ∈ erase_all ts, ∀ v,
      O.has_type P (.Env tys vars1) v T = O.has_type P (.Env tys vars2) v T
  | [] => by intro T h; simp [erase_all] at h
  | t :: ts => by
    intro T h
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact erased_indep hO t
    · exact erased_all_indep hO ts T h
theorem erased_params_indep {O : Oracle} (hO : O.Sound) {P : Program} {tys : List TypeBinding}
    {vars1 vars2 : List Binding} : ∀ (ps : List Param), ∀ T ∈ erase_params ps, ∀ v,
      O.has_type P (.Env tys vars1) v T = O.has_type P (.Env tys vars2) v T
  | [] => by intro T h; simp [erase_params] at h
  | .Param x t :: ps => by
    intro T h
    simp only [erase_params, List.mem_cons] at h
    rcases h with rfl | h
    · exact erased_indep hO t
    · exact erased_params_indep hO ps T h
end

theorem lookup_cons_agree {vars1 vars2 : List Binding} {xs : List Id} {y : Id} {v : Value}
    (h : ∀ x ∈ xs, lookup_var vars1 x = lookup_var vars2 x) :
    ∀ x ∈ y :: xs, lookup_var (.Binding y v :: vars1) x = lookup_var (.Binding y v :: vars2) x := by
  intro x hx
  rw [lookup_var, lookup_var]
  split
  · rfl
  · next hne => exact h x ((List.mem_cons.mp hx).resolve_left hne)

theorem lookup_append_agree {vars1 vars2 : List Binding} : ∀ (bs : List Binding) (x : Id),
    (lookup_var vars1 x = lookup_var vars2 x ∨ ∃ w, lookup_var bs x = .Ok w) →
    lookup_var (append_env bs vars1) x = lookup_var (append_env bs vars2) x
  | [], x, h => by
    simp only [append_env]
    rcases h with h | ⟨w, hw⟩
    · exact h
    · simp [lookup_var] at hw
  | .Binding y u :: bs, x, h => by
    simp only [append_env]
    rw [lookup_var, lookup_var]
    split
    · rfl
    · next hne =>
      refine lookup_append_agree bs x (h.imp_right fun ⟨w, hw⟩ => ⟨w, ?_⟩)
      rw [lookup_var] at hw
      simpa only [hne, ↓reduceDIte] using hw

/-- A value is of a type whose refinements mention the variables `xs` only (`closedIn`) in
environments that give those variables the same values. -/
theorem closed_indep {O : Oracle} (hO : O.Sound) {P : Program} {tys : List TypeBinding} :
    ∀ n, (∀ xs T, closedIn n xs T = true → ∀ vars1 vars2,
        (∀ x ∈ xs, lookup_var vars1 x = lookup_var vars2 x) → ∀ v,
        O.has_type P (.Env tys vars1) v T = O.has_type P (.Env tys vars2) v T) ∧
      (∀ xs ps U, closedIn n xs (.PiType ps U) = true →
        (∀ vars1 vars2, (∀ x ∈ xs, lookup_var vars1 x = lookup_var vars2 x) → ∀ vs,
          O.params_have_types P (.Env tys vars1) vs ps =
            O.params_have_types P (.Env tys vars2) vs ps) ∧
        (∀ vars1 vars2, (∀ x, x ∈ param_ids ps ∨ x ∈ xs →
            lookup_var vars1 x = lookup_var vars2 x) → ∀ r,
          O.has_type P (.Env tys vars1) r U = O.has_type P (.Env tys vars2) r U))
  | 0 => ⟨fun _ _ h => by simp [closedIn] at h, fun _ _ _ h => by simp [closedIn] at h⟩
  | n + 1 => by
    obtain ⟨ihM, ihA⟩ := closed_indep hO (P := P) (tys := tys) n
    have hA : ∀ xs ps U, closedIn (n + 1) xs (.PiType ps U) = true →
        (∀ vars1 vars2, (∀ x ∈ xs, lookup_var vars1 x = lookup_var vars2 x) → ∀ vs,
          O.params_have_types P (.Env tys vars1) vs ps =
            O.params_have_types P (.Env tys vars2) vs ps) ∧
        (∀ vars1 vars2, (∀ x, x ∈ param_ids ps ∨ x ∈ xs →
            lookup_var vars1 x = lookup_var vars2 x) → ∀ r,
          O.has_type P (.Env tys vars1) r U = O.has_type P (.Env tys vars2) r U) := by
      intro xs ps U h
      cases ps with
      | nil =>
        simp only [closedIn] at h
        refine ⟨fun vars1 vars2 _ vs => ?_, fun vars1 vars2 hag r =>
          ihM xs U h vars1 vars2 (fun x hx => hag x (.inr hx)) r⟩
        rw [hO.params_have_types P (.Env tys vars1), hO.params_have_types P (.Env tys vars2)]
      | cons q ps =>
        obtain ⟨x, T⟩ := q
        simp only [closedIn, Bool.and_eq_true] at h
        obtain ⟨hT, hrest⟩ := h
        obtain ⟨hp, hr⟩ := ihA (x :: xs) ps U hrest
        refine ⟨fun vars1 vars2 hag vs => ?_, fun vars1 vars2 hag r =>
          hr vars1 vars2 (fun x' hx' => hag x' ?_) r⟩
        · rw [hO.params_have_types P (.Env tys vars1), hO.params_have_types P (.Env tys vars2)]
          cases vs with
          | nil => rfl
          | cons v rest =>
            show (_ && _) = (_ && _)
            rw [ihM xs T hT vars1 vars2 hag v]
            congr 1
            exact hp _ _ (lookup_cons_agree hag) rest
        · simp only [param_ids, List.mem_cons] at hx' ⊢
          rcases hx' with h | h | h
          · exact .inl (.inr h)
          · exact .inl (.inl h)
          · exact .inr h
    refine ⟨?_, hA⟩
    intro xs T h vars1 vars2 hag v
    have hPi : ∀ ps U, closedIn (n + 1) xs (.PiType ps U) = true →
        O.has_type P (.Env tys vars1) v (.PiType ps U) =
          O.has_type P (.Env tys vars2) v (.PiType ps U) := by
      intro ps U h
      obtain ⟨hp, hr⟩ := hA xs ps U h
      rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
      cases v with
      | ClosureV qs b e =>
        show ((_ && _) && _) = ((_ && _) && _)
        rw [hO.pi_has_type P (.Env tys vars1), hO.pi_has_type P (.Env tys vars2)]
        have h1 : ∀ vs, O.have_types P (.Env tys vars1) vs (erase_params ps) =
            O.have_types P (.Env tys vars2) vs (erase_params ps) :=
          fun vs => have_types_congr hO _ vs (erased_params_indep hO ps)
        have h2 := erased_indep (vars1 := vars1) (vars2 := vars2) (tys := tys) (P := P) hO U
        have h3 := hp vars1 vars2 hag
        rw [Inox.Typing.pi_terminates_congr hO (fun vs => h3 vs)]
        congr 1
        show (_ && _) = (_ && _)
        congr 1
        refine decide_eq_decide.mpr ?_
        refine forall_congr' fun vs => forall_congr' fun fuel => forall_congr' fun r =>
          forall_congr' fun bs => ?_
        rw [h1 vs, h2 r, h3 vs]
        by_cases hb : bind_all (param_ids ps) vs = .Ok bs
        · have h4 : O.has_type P (.Env (env_types (.Env tys vars1))
              (append_env bs (env_vars (.Env tys vars1)))) r U =
              O.has_type P (.Env (env_types (.Env tys vars2))
                (append_env bs (env_vars (.Env tys vars2)))) r U :=
            hr _ _ (fun x hx => lookup_append_agree bs x (by
              rcases hx with hx | hx
              · exact .inr (bind_all_mem hb hx)
              · exact .inl (hag x hx))) r
          rw [h4]
        · simp [hb]
      | _ => rfl
    cases T with
    | RefinementType y B p =>
      simp only [closedIn, Bool.and_eq_true] at h
      rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
      show (_ && _) = (_ && _)
      rw [ihM xs B h.2 vars1 vars2 hag v, hO.holds, hO.holds]
      have he : ∀ fuel, eval O P fuel (env_bind (.Env tys vars1) y v) p =
          eval O P fuel (env_bind (.Env tys vars2) y v) p :=
        fun fuel => eval_agree (xs := y :: xs) (lookup_cons_agree hag) p h.1
      congr 1
      refine decide_eq_decide.mpr (exists_congr fun fuel => ?_)
      rw [he fuel]
    | FunctionType Ts U =>
      simp only [closedIn, Bool.and_eq_true, List.all_eq_true] at h
      rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
      cases v with
      | ClosureV ps b e =>
        show ((_ && _) && _) = ((_ && _) && _)
        rw [hO.function_has_type P (.Env tys vars1), hO.function_has_type P (.Env tys vars2)]
        have h1 : ∀ vs, O.have_types P (.Env tys vars1) vs (erase_all Ts) =
            O.have_types P (.Env tys vars2) vs (erase_all Ts) :=
          fun vs => have_types_congr hO _ vs (erased_all_indep hO Ts)
        have h2 := erased_indep (vars1 := vars1) (vars2 := vars2) (tys := tys) (P := P) hO U
        have h3 : ∀ vs, O.have_types P (.Env tys vars1) vs Ts =
            O.have_types P (.Env tys vars2) vs Ts :=
          fun vs => have_types_congr hO _ vs fun T hT => ihM xs T (h.1 T hT) vars1 vars2 hag
        have h4 := ihM xs U h.2 vars1 vars2 hag
        rw [Inox.Typing.function_terminates_congr hO h3]
        congr 1
        show (_ && _) = (_ && _)
        congr 1
        refine decide_eq_decide.mpr (forall_congr' fun vs => forall_congr' fun fuel =>
          forall_congr' fun r => ?_)
        rw [h1 vs, h2 r, h3 vs, h4 r]
      | _ => rfl
    | TupleType Ts =>
      simp only [closedIn, List.all_eq_true] at h
      rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
      cases v with
      | TupleV vs =>
        exact have_types_congr hO _ vs fun T hT => ihM xs T (h T hT) vars1 vars2 hag
      | _ => rfl
    | SetType A =>
      simp only [closedIn] at h
      rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
      cases v with
      | SetV _ ws =>
        show (_ && _) = (_ && _)
        rw [all_have_type_congr hO (ihM xs A h vars1 vars2 hag) ws]
      | _ => rfl
    | BagType A =>
      simp only [closedIn] at h
      rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
      cases v with
      | BagV _ ws =>
        show (_ && _) = (_ && _)
        rw [bag_has_type_congr hO (ihM xs A h vars1 vars2 hag) ws]
      | _ => rfl
    | MapType K V =>
      simp only [closedIn, Bool.and_eq_true] at h
      rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)]
      cases v with
      | MapV _ _ ws d =>
        show (_ && (_ && _)) = (_ && (_ && _))
        rw [ihM xs V h.2 vars1 vars2 hag d, map_has_type_congr hO (ihM xs K h.1 vars1 vars2 hag)
          (ihM xs V h.2 vars1 vars2 hag) ws]
      | _ => rfl
    | SigmaType _ _ => simp [closedIn] at h
    | _ =>
      first
        | exact hPi _ _ h
        | (rw [hO.has_type P (.Env tys vars1), hO.has_type P (.Env tys vars2)] <;> rfl)

/-- A value is of a type whose refinements mention no variable of the input in the environment
of the variables where it is of it in the one without variables. -/
theorem has_type_closed {O : Oracle} (hO : O.Sound) {P : Program} {E : List Binding} {v : Value}
    {T : Ty} (h : closedIn 100 [] T = true) :
    O.has_type P (.Env [] E) v T = O.has_type P (.Env [] []) v T :=
  (closed_indep hO 100).1 [] T h E [] (fun _ hx => by cases hx) v


/-- Values of the variables of the input, of their types, that make all its constraints evaluate
to `true` in its program. A value is of its type as Inox types it (`has_type`), in the
environment of the values of the solution, which the refinements of the type may mention. A
value other than a function value is of its type as `OfTy` types it too, and the function values
of the fields of the values of datatypes are of their types as `FunPlain` types them
(`FieldFns`). -/
def InputSolution (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
    (R.vars.map fun p => R.tyOf p.1 p.2) ∧
    List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd) ∧
    ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.query, ∃ n, eval O R.program n (Env.Env [] bs) q = .Ok (.BoolV true)

/-- The types of `vars` are those of `funTys` without their refinements (`plainTy`). -/
def InputRead.funTysOk (R : InputRead) : Bool :=
  (R.vars.all fun (x, T) => match R.funTys.lookup x with
    | some T' => tyEq 100 (plainTy T') T
    | none => true) &&
  (R.vars.all fun (x, T) => !isFnTy (R.tyOf x T) || fnTyOk R.ctors R.sorts (R.tyOf x T)) &&
  R.vars.all fun (x, T) => isFnTy (R.tyOf x T) || closedIn 100 [] (R.tyOf x T)

/-- Values of the types of the variables of the input in an environment of variables are of
them in the one without variables, where their refinements mention no variable of it
(`closedIn`), as those of the types of the values other than function values do
(`funTysOk`). -/
theorem closed_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hR : R.funTysOk = true)
    {B : List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (tyEnv T B)) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (closed_vars hO hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hR).2 (x, T) (hm (x, T) (by simp))
    simp only [Bool.or_eq_true] at hx
    rcases h with ⟨ho, ht, hf⟩ | ⟨ht, hf⟩
    · refine .inl ⟨ho, ?_, hf⟩
      rw [← has_type_closed hO (hx.resolve_left (by simp [hf]))]
      exact ht
    · refine .inr ⟨?_, hf⟩
      unfold tyEnv
      split
      · next hc =>
        rw [has_type_closed hO hc] at ht
        exact ht
      · exact ht

/-- The function values of the variables of the input, of their types as Inox types them, are of
them as `FunTyped` types them, where the types are of `fnTyOk` (`funTysOk`). -/
theorem funTyped_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hR : R.funTysOk = true)
    {E : Ty → List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      FunTypedE O R (E T) T v) vs
      (ps.map fun p => R.tyOf p.1 p.2)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (funTyped_vars hO hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).2 (x, T)
      (hm (x, T) (by simp))
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hx
    rcases h with h | ⟨ht, hf⟩
    · exact .inl h
    · exact .inr (funTyped_of_has_type hO (hx.resolve_left (by simp [hf])) ht)

theorem not_ofTy_fun {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) (hT : plainTy T ≠ T) (hf : isFnTy T = false) : False := by
  cases h <;> simp_all [plainTy, isFnTy]

/-- Values of the types of the variables of the input are values of the types of `vars`. -/
theorem typed_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hR : R.funTysOk = true)
    {E : Ty → List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      FunTypedE O R (E T) T v) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      FunPlain O R T v) vs
      (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (typed_vars hO hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).1 (x, T)
      (hm (x, T) (by simp))
    change (OfTy R.ctors R.sorts (R.tyOf x T) v ∧
      O.has_type R.program (Env.Env [] []) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = false) ∨ FunTypedE O R (E (R.tyOf x T)) (R.tyOf x T) v at h
    change (OfTy R.ctors R.sorts T v ∧ O.has_type R.program (Env.Env [] []) v T = true ∧
      isFnTy T = false) ∨ FunPlain O R T v
    unfold InputRead.tyOf at h
    cases hl : R.funTys.lookup x with
    | none =>
      rw [hl, Option.getD_none] at h
      exact h.imp id (funTyped_funPlain hO)
    | some T' =>
      rw [hl, Option.getD_some] at h
      simp only [hl] at hx
      have he := Inox.Lowered.tyEq_eq _ _ _ hx
      subst he
      rcases h with h | h
      · by_cases hp : plainTy T' = T'
        · rw [hp]; exact .inl h
        · exact absurd h.1 (fun h1 => not_ofTy_fun h1 hp h.2.2)
      · exact .inr (funTyped_plain hO h)

/-- What the constraint `q` is after the steps of its simplification, if they hold. -/
def InputRead.finalOf (R : InputRead) (q : Expr) : Expr :=
  match R.simps.find? (fun p => exprEq 1000 p.1 q) with
  | some (_, ss) => (Inox.Closures.stepsApplyX R.ctors R.sorts R.funs R.extEq R.facts ss q).getD q
  | none => q

/-- The constraints after their simplifications. -/
def InputRead.final (R : InputRead) : List Expr := R.query.map R.finalOf

theorem finalOf_refines {O : Oracle} (hO : O.Sound) (R : InputRead) (q : Expr) :
    Inox.Closures.RefinesX (O := O) (P := R.program) R.facts q (R.finalOf q) := by
  unfold InputRead.finalOf
  split
  · next ss _ =>
    cases h : Inox.Closures.stepsApplyX R.ctors R.sorts R.funs R.extEq R.facts ss q with
    | none => exact Inox.Closures.refinesX_of Inox.Simplified.refines_refl
    | some e =>
      simp only [Option.getD_some]
      exact Inox.Closures.stepsApplyX_refines (P := R.program) hO rfl
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h]) R.facts ss q e h
  · exact Inox.Closures.refinesX_of Inox.Simplified.refines_refl

/-- What the constraint `q` is after the steps of its simplification that hold, each where those
before it that hold have been taken, without the facts of the variables. -/
def InputRead.partialOf (R : InputRead) (q : Expr) : Expr :=
  match R.simps.find? (fun p => exprEq 1000 p.1 q) with
  | some (_, ss) => Inox.Closures.stepsPartialX R.ctors R.sorts R.funs R.extEq [] ss q
  | none => q

/-- The types of integers, booleans, and the type parameters, which no type argument binds at the
top level of a constraint, such as the uninterpreted sorts of the input, whose values are the
integers. -/
def baseInhabited : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ => true
  | _ => false

mutual
/-- The types whose values `inhabitant` gives, at the top level of a constraint: those of
`baseInhabited`, the types of function values, which all have values, as a function value
is typed only where it has a value, and the tuples of such types. -/
def inhabited : Ty → Bool
  | .FunctionType _ _ => true
  | .TupleType Ts => inhabitedAll Ts
  | .IntegerType | .BooleanType | .TypeParameter _ => true
  | _ => false
/-- Whether all the types are `inhabited`. -/
def inhabitedAll : List Ty → Bool
  | [] => true
  | T :: Ts => inhabited T && inhabitedAll Ts
end

/-- The literal of a value of a type of `baseInhabited`. -/
def literalOf : Ty → Expr
  | .BooleanType => .BooleanLiteral false
  | _ => .IntegerLiteral 0

/-- The body of the lambda whose value `inhabitant` gives of a type of function values of the
result type `U`: a literal of `U`, or an error where `U` has none, which has no value. -/
def bodyOf (U : Ty) : Expr := if baseInhabited U then literalOf U else .Error

mutual
/-- A value of an `inhabited` type: a function value is that of a lambda whose body is a
literal, or an error, and a tuple is that of such values. -/
def inhabitant : Ty → Value
  | .BooleanType => .BoolV false
  | .FunctionType Ts U => .ClosureV (Ts.map (.Param "$x")) (bodyOf U) (.Env [] [])
  | .TupleType Ts => .TupleV (inhabitants Ts)
  | _ => .IntV 0
/-- The values that `inhabitant` gives of the types. -/
def inhabitants : List Ty → List Value
  | [] => []
  | T :: Ts => inhabitant T :: inhabitants Ts
end

theorem param_types_map (Ts : List Ty) : param_types (Ts.map (.Param "$x")) = Ts := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, param_types, ih]

theorem param_ids_map_length (Ts : List Ty) :
    (param_ids (Ts.map (.Param "$x"))).length = Ts.length := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, param_ids, List.length_cons, ih]

/-- The value of the literal of a type of `baseInhabited` is of that type, where no type argument
binds the type parameters. -/
theorem literalOf_typed {O : Oracle} (hO : O.Sound) {P : Program} {U : Ty}
    (hU : baseInhabited U = true) :
    ∃ r, (∀ fuel vars, eval O P fuel (.Env [] vars) (literalOf U) = .Ok r) ∧
      ∀ vars, O.has_type P (.Env [] vars) r U = true := by
  cases U <;> simp [baseInhabited] at hU <;>
    simp [literalOf, eval, hO.has_type, env_types, lookup_type]

mutual
/-- The value that `inhabitant` gives of an `inhabited` type is of that type, where no type
argument binds the type parameters. -/
theorem inhabitant_typed {O : Oracle} (hO : O.Sound) {P : Program}
    (hPf : Inox.Typing.PartialFns P) {T : Ty} (hT : inhabited T = true) (vars : List Binding) :
    O.has_type P (.Env [] vars) (inhabitant T) T = true := by
  cases T with
  | FunctionType Ts U =>
    rw [hO.has_type]
    simp only [inhabitant, param_types_map, decide_true, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, Inox.Typing.function_terminates_of_partial hO hPf⟩
    rw [hO.function_has_type]
    simp only [decide_eq_true_eq]
    intro vs fuel r'
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases ha : apply O P fuel (.ClosureV (Ts.map (.Param "$x")) (bodyOf U) (.Env [] []))
        vs = .Ok r'
    · right
      simp only [apply] at ha
      split at ha
      · cases ha
      · split at ha
        · by_cases hU : baseInhabited U = true
          · obtain ⟨r, hr, ht⟩ := literalOf_typed hO (P := P) hU
            simp only [bodyOf, hU, ↓reduceIte] at ha
            rw [hr] at ha
            cases ha
            have hpl : erase U = U := by
              cases U <;> simp [baseInhabited] at hU <;> first | rfl | simp [erase]
            rw [hpl]
            exact ⟨.inr (ht vars), .inr (ht vars)⟩
          · simp only [bodyOf, hU, Bool.false_eq_true, ↓reduceIte, eval] at ha
            cases ha
        · cases ha
        · cases ha
    · left; exact ha
  | TupleType Ts =>
    rw [hO.has_type]
    simp only [inhabited] at hT
    simpa only [inhabitant] using inhabitants_typed hO hPf hT vars
  | _ =>
    rw [hO.has_type]
    simp_all [inhabited, inhabitant, env_types, lookup_type]
/-- The values that `inhabitants` gives of `inhabited` types are of those types. -/
theorem inhabitants_typed {O : Oracle} (hO : O.Sound) {P : Program}
    (hPf : Inox.Typing.PartialFns P) {Ts : List Ty} (hT : inhabitedAll Ts = true)
    (vars : List Binding) :
    O.have_types P (.Env [] vars) (inhabitants Ts) Ts = true := by
  cases Ts with
  | nil => rw [hO.have_types]; simp [inhabitants]
  | cons T Ts =>
    simp only [inhabitedAll, Bool.and_eq_true] at hT
    rw [hO.have_types]
    simp only [inhabitants, Bool.and_eq_true]
    exact ⟨inhabitant_typed hO hPf hT.1 vars, inhabitants_typed hO hPf hT.2 vars⟩
end


/-- Whether a constraint never evaluates to `true` at the top level, where no type argument binds
type parameters: as `never` finds, or it is a conjunction or an assumption of one that doesn't,
or a universal quantifier over inhabited types of a body that is never `true`. -/
def neverTop : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => Inox.Closures.never 1000 true e ||
    match e with
    | .And es => es.any (neverTop n)
    | .Assume _ a => neverTop n a
    | .Forall ps body => ps.all (fun | .Param _ T => inhabited T) &&
      Inox.Closures.never 1000 true body
    | _ => false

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
  R.query.any fun q => neverTop 1000 (R.partialOf q) || R.neEmpty q

theorem pht_inhabitants {O : Oracle} (hO : O.Sound) {P : Program}
    (hPf : Inox.Typing.PartialFns P) :
    ∀ (ps : List Param) (vars : List Binding),
      ps.all (fun | .Param _ T => inhabited T) = true →
      O.params_have_types P (.Env [] vars) (ps.map fun | .Param _ T => inhabitant T) ps = true
  | [], _, _ => by rw [hO.params_have_types]; rfl
  | .Param x T :: ps, vars, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [hO.params_have_types]
    simp only [List.map_cons, Bool.and_eq_true]
    refine ⟨?_, by simpa [env_bind] using pht_inhabitants hO hPf ps _ h.2⟩
    exact inhabitant_typed hO hPf h.1 _

open Classical in
/-- The body of a universal quantifier that is `true` is `true` at the values `vs` of the types
of its parameters. -/
theorem forall_inst_true {O : Oracle} {P : Program} {fuel : Int} {vars : List Binding}
    {ps : List Param} {body : Expr} {vs : List Value}
    (h : feval noGraph O P fuel (.Env [] vars) (.Forall ps body) = .Ok (.BoolV true))
    (hvs : O.params_have_types P (.Env [] vars) vs ps = true) :
    ∃ bs, feval noGraph O P fuel (.Env [] (append_env bs vars)) body = .Ok (.BoolV true) := by
  simp only [feval] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · next hx =>
        have := of_decide_eq_true hx vs
        simp only [hvs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
        simp only [finstance] at this
        split at this
        · next bs _ => exact ⟨bs, this⟩
        · cases this
        · cases this
      · cases h

theorem neverTop_sound {O : Oracle} (hO : O.Sound) {P : Program}
    (hPf : Inox.Typing.PartialFns P) {fuel : Int} :
    ∀ (n : Nat) (vars : List Binding) (e : Expr), neverTop n e = true →
      eval O P fuel (.Env [] vars) e ≠ .Ok (.BoolV true)
  | 0, _, _, h => by simp [neverTop] at h
  | n + 1, vars, e, h => by
    unfold neverTop at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact Inox.Closures.never_sound 1000 true e h
    · intro hv
      split at h
      · next es =>
        obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp h
        simp only [eval] at hv
        exact neverTop_sound hO hPf n vars x hn (Inox.Closures.eval_and_true hv x hx)
      · next q a =>
        simp only [eval] at hv
        cases hq : eval_bool O P fuel (.Env [] vars) q with
        | Ok b =>
          rw [hq] at hv
          simp only at hv
          split at hv
          · exact neverTop_sound hO hPf n vars a h hv
          · cases hv
        | _ => rw [hq] at hv; cases hv
      · next ps body =>
        simp only [Bool.and_eq_true] at h
        rw [← Inox.FMono.feval_none hO] at hv
        obtain ⟨bs, hb⟩ := forall_inst_true hv (pht_inhabitants hO hPf ps vars h.1)
        rw [Inox.FMono.feval_none hO] at hb
        exact Inox.Closures.never_sound 1000 true body h.2 hb
      · cases h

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

theorem empty_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {v : Value}
    {T : Ty} (hT : emptySetTy T = true) (h : O.has_type P env v T = true) :
    ∃ A, v = .SetV A [] := by
  match T, hT with
  | .SetType (.RefinementType y U (.BooleanLiteral false)), _ =>
    rw [hO.has_type] at h
    cases v with
    | SetV A xs =>
      cases xs with
      | nil => exact ⟨A, rfl⟩
      | cons x xs =>
        simp only [Bool.and_eq_true] at h
        have h1 := h.1
        rw [hO.all_have_type] at h1
        simp only [Bool.and_eq_true] at h1
        have h2 := h1.1
        rw [hO.has_type] at h2
        simp only [Bool.and_eq_true] at h2
        have h3 := h2.2
        rw [hO.holds] at h3
        simp [eval] at h3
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
  cases T <;> simp [emptySetTy] at h <;> rfl

/-- A constraint of `neEmpty` doesn't evaluate to `true` where the variables have values of
their types. -/
theorem neEmpty_sound {O : Oracle} (hO : O.Sound) {R : InputRead} {vs : List Value}
    {bs : List Binding} {fuel : Int} {q : Expr} (hq : R.neEmpty q = true)
    {E : Ty → List Binding}
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2))
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    eval O R.program fuel (Env.Env [] bs) q ≠ .Ok (.BoolV true) := by
  match q, hq with
  | .Not (.Equals (.Variable x) (.FiniteSet [] B)), hq =>
    simp only [InputRead.neEmpty] at hq
    intro hv
    simp only [eval, eval_bool, env_vars] at hv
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
          · obtain ⟨A, rfl⟩ := empty_of_has_type hO hq hw.2.1
            simp only [eval_list, set_insert_all] at hu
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

/-- The input has no solution where a constraint of it is, after the steps of its simplification
that hold, one that never evaluates to `true`: the steps keep the values of the constraints up to
closures, so at a Boolean they keep them; or where one is that a variable of a type of
`emptySetTy` isn't the empty set. -/
theorem no_input_solution_of_false {O : Oracle} (hO : O.Sound) {R : InputRead}
    (h : R.isFalse = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs ⟨hvs, _, bs, hbs, hsol⟩
  obtain ⟨q, hq, hn⟩ := List.any_eq_true.mp h
  obtain ⟨n, hv⟩ := hsol q hq
  rw [Bool.or_eq_true] at hn
  rcases hn with hn | hn
  swap
  · exact neEmpty_sound hO hn hvs hbs hv
  have hr : Inox.Closures.RefinesX (O := O) (P := R.program) [] q (R.partialOf q) := by
    unfold InputRead.partialOf
    split
    · exact Inox.Closures.stepsPartialX_refines (P := R.program) hO rfl
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h]) [] _ q
    · exact Inox.Closures.refinesX_of Inox.Simplified.refines_refl
  obtain ⟨v', hv', hx⟩ := hr n _ _ (fun _ h => by simp at h) hv
  rw [Inox.Closures.ext_bool hx] at hv'
  exact neverTop_sound hO (P := R.program) rfl 1000 bs _ hn hv'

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
  | n + 1, .expr (.atom f :: a :: args) =>
    let args' := (a :: args).map (unintApps us n)
    if us.contains f then .expr (.expr [.atom "as", .atom "@", .atom "_"] :: .atom f :: args')
    else .expr (.atom f :: args')
  | n + 1, .expr items => .expr (items.map (unintApps us n))
  | _, s => s

/-- The declarations of the datatypes of a declaration of mutually recursive ones, one by one,
which are the same sorts of the program. -/
def splitDatatypes : Sexp → List Sexp
  | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
    if sorts.length == decls.length && sorts.length > 1 then
      (sorts.zip decls).map fun (s, d) =>
        .expr [.atom "declare-datatypes", .expr [s], .expr [d]]
    else [.expr [.atom "declare-datatypes", .expr sorts, .expr decls]]
  | d => [d]

/-- The symbols, but those of the uninterpreted functions `us`, which are read as variables. -/
def unintTable (us : List String) (symbols : List Sexp) : Table :=
  Table.of (symbols.filter fun | .expr (.atom a :: _) => !us.contains a | _ => true)

/-- The pairs of the subterms where `a` and `b` differ, `n` deep: the outermost subterms at the
same position that aren't the same, where those around them have the same heads and as many
operands. -/
def sexpDiff : Nat → Sexp → Sexp → List (Sexp × Sexp)
  | n + 1, .expr (h :: xs), .expr (h' :: ys) =>
    if h == h' && xs.length == ys.length then
      (xs.zip ys).flatMap fun (x, y) => sexpDiff n x y
    else [(.expr (h :: xs), .expr (h' :: ys))]
  | _, a, b => if a == b then [] else [(a, b)]

/-- `s`, `n` deep, where the subterms of the left sides of `ps` are their right sides. -/
def sexpReplace (ps : List (Sexp × Sexp)) : Nat → Sexp → Sexp
  | 0, s => s
  | n + 1, s => match ps.lookup s with
    | some s' => s'
    | none => match s with
      | .expr items => .expr (items.map (sexpReplace ps n))
      | s => s

/-- The source expressions of the simplifications, with their steps, whose symbols are those of
the sources. The names that the solver gives their subterms don't matter, since the steps are
checked on the expressions as they are read.

Where a source expression is the encoding of a constraint of the input (`encs`, pairs of the
encoded constraint and the constraint), as where an encoder rewrites a construct into a call of
a function of its own, it is also the constraint, read with the symbols of the input (`cIn`),
and the subterms of its steps where the encoding differs from the constraint are those of the
constraint: the steps rewrite the constraint as they rewrite its encoding, which they check. -/
def readSimps (certificate : Sexp) (us : List String) (cIn : Ctx)
    (encs : List (Sexp × Sexp) := []) : List (Expr × List Step) :=
  let c : Ctx := ⟨unintTable us (sectionOf certificate "source-symbols"), "Int", true, []⟩
  (sectionOf certificate "simplifications").flatMap fun
    | .expr [.atom "expression", _, original, .expr (.atom "names" :: _),
        .expr (.atom "steps" :: ss)] =>
      let original := unintApps us 1000 original
      let ss := ss.map (unintApps us 1000)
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
    | _ => []

/-- The type of a variable of the input of an uninterpreted sort, a symbol without a declaration,
which Inox reads as a type parameter, or of function values over those and primitive sorts. -/
def uninterpTy (t : Table) (s : Sexp) : Option Ty :=
  let un (a : String) : Bool := a.contains '!' && t.kind a == ""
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

/-- Whether the definitions `definitions` of the input call the function `f`. -/
def calledIn (definitions : List Sexp) (f : String) : Bool :=
  let rec mentions (f : String) : Nat → Sexp → Bool
    | 0, _ => true
    | _ + 1, .atom a => a == f
    | n + 1, .expr items => items.any (mentions f n)
  definitions.any fun d => match d with
    | .expr (.atom "declare-fun" :: _) => false
    | d => mentions f 1000 d

/-- The predicate mentions no variable other than `x`. -/
def pureOver (x : Id) : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Variable z => z == x
  | .Not a => pureOver x a
  | .Plus a b | .Minus a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => pureOver x a && pureOver x b
  | _ => false

/-- The refinements of the type mention no variable other than their own: a sort of function
values whose refinements mention the variable of a parameter is a dependent type, which this
type doesn't say. -/
def closedRefs : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .RefinementType y B p => pureOver y p && closedRefs n B
    | .FunctionType Ts U => Ts.all (closedRefs n) && closedRefs n U
    | .TupleType Ts => Ts.all (closedRefs n)
    | .SetType A | .BagType A => closedRefs n A
    | .MapType K V => closedRefs n K && closedRefs n V
    | .ADTType _ Ts => Ts.all (closedRefs n)
    | .PiType _ _ | .SigmaType _ _ => false
    | _ => true

/-- The dependent type of function values that a sort `(-> P ... U)` reads as, where the
refinement of its result mentions the variables of its parameters: a parameter
`(! Int :var x :restrict q)` is the parameter `x`, an integer refined by `q`, which mentions `x`
and the integer variables `outs` of the input only, and a parameter `Int` is one of a name that
no predicate mentions. The names are distinct, and none is one of `outs`; the refinement of the
result mentions them, its own variable and `outs` only. -/
def readPiSort (c : Ctx) (outs : List Id) : Sexp → Option Ty
  | .expr (.atom "->" :: xs) => do
    let (ps, u) ← match xs.reverse with
      | u :: rest => some (rest.reverse, u)
      | [] => none
    let params ← ps.zipIdx.mapM fun
      | (.atom "Int", i) => some (Param.Param s!"$arg{i}" .IntegerType)
      | (.expr [.atom "!", .atom "Int", .atom ":var", .atom x, .atom ":restrict", q], _) => do
        let q' ← Inox.Input.readPure 100 q
        if pureIn (x :: outs) q' then some (Param.Param x (.RefinementType x .IntegerType q'))
        else none
      | _ => none
    let U ← Inox.Input.readSortTy c [] 100 u
    match U with
    | .RefinementType y .IntegerType p =>
      if pureIn (y :: param_ids params ++ outs) p && (y :: param_ids params).Nodup &&
          outs.all (fun o => !(y :: param_ids params).contains o) then
        some (.PiType params U)
      else none
    | _ => none
  | _ => none

/-- The kind of a sort of a tuple of the input, where it has the kinds of its components: the
integers, the Booleans and the reals, the sorts `isSort` holds of, named by `id`, and tuples of
these. -/
def tupSortKinds (isSort : String → Bool) (id : String → Id) : Nat → Sexp → Option LK
  | 0, _ => none
  | n + 1, s => match primTy s, s with
    | some .IntegerType, _ => some .int
    | some .BooleanType, _ | some .RealType, _ => some .prim
    | some _, _ => none
    | none, .atom a => if isSort a then some (.data (id a)) else none
    | none, .expr (.atom "Tuple" :: xs@(_ :: _)) =>
      (xs.mapM (tupSortKinds isSort id n)).map .tuple
    | none, _ => none

/-- The input of the certificate, or why it isn't read: every definition is that of a function
over the sorts that are read, that of a datatype or that of the invariant of a datatype, which
is the function `s$inv` of the datatype `s`, and every constraint is read. With `setKinds`, the
parameters and the results of the functions of sets and maps have the kinds of sets and maps,
of sets related member by member with `msets`. -/
def readInput (certificate : Sexp) (setKinds : Bool := false) (msets : Bool := false) :
    Except String InputRead := do
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []
  -- the uninterpreted functions, which are read as variables of function values
  -- the uninterpreted functions that no definition calls, without type parameters: those
  -- that definitions call are called in the program, where they have interpretations, since
  -- a body doesn't bind variables
  let called := calledIn definitions
  let unints := (unintsOf definitions).filter fun (f, _, _) => !called f
  let us := unints.map (·.1)
  let decls := (definitions.filter fun | .expr (.atom "declare-fun" :: _) => true | _ => false).length
  let definitions0 := definitions
  let definitions := (definitions.map (unintApps us 1000)).flatMap splitDatatypes
  let constraints := input.filterMap fun
    | .expr (.atom "constraint" :: i :: _) => some (unintApps us 1000 i)
    | _ => none
  -- the encodings of the constraints, with the constraints
  let encs := input.filterMap fun
    | .expr [.atom "constraint", i, .expr [.atom "encoded", e]] =>
      some (unintApps us 1000 e, unintApps us 1000 i)
    | _ => none
  -- the sorts that no definition declares are uninterpreted sorts, which are type parameters
  let t0 := unintTable us symbols
  let dts := (Inox.Input.sortsOf t0 true "Int" definitions).map (·.1)
  let t : Table := { t0 with rows := t0.rows.map fun (a, k, d) =>
    if k == "sort" && !dts.contains (t0.id a) then (a, "usort", d) else (a, k, d) }
  let c : Ctx := ⟨t, "Int", true, []⟩
  let fs := funsOf t true "Int" definitions
  let sorts := Inox.Input.sortsOf t true "Int" definitions
  -- the invariants of the datatypes: the datatype, the parameter and the body
  let invs := definitions.filterMap fun
    | .expr [.atom "datatype-invariant", .atom p, .atom sort, body] => some (t.id sort, p, body)
    | _ => none
  if fs.length + sorts.length + invs.length + decls != definitions.length then
    throw "a definition of the input is not that of a function or a datatype that is read"
  -- the kind of the elements of a sort: that of its type, or of the values of a datatype
  let elemOf (B : List Id) (s : Sexp) : Option EK := match (primTy s).bind (ekOf [] fun _ => false), s with
    | some e, _ => some e
    | none, .atom a =>
      if !B.contains a && t.kind a == "sort" then some (.data (t.id a)) else none
    | none, _ => none
  -- the kind of a sort: that of its type, or of the values of a datatype
  let kindOf (B : List Id) (s : Sexp) : Option LK := match primTy s, s with
    | some T, _ => some (kindOfTy T)
    | none, .atom a =>
      if B.contains a || t.kind a == "usort" then some .any
      else if t.kind a == "sort" then some (.data (t.id a)) else none
    | none, .expr (.atom "->" :: _) => some .any
    | none, .expr [.atom "Set", a] =>
      if setKinds then some ((elemOf B a).elim .any (if msets then .mset else .set))
      else some .any
    | none, .expr (.atom "Tuple" :: xs@(_ :: _)) =>
      -- a tuple of integers, Booleans, reals and values of datatypes has the kinds of its
      -- components, and so has a tuple of these
      some ((tupSortKinds (fun a => t.kind a == "sort" && !B.contains a) t.id 100
        (.expr (.atom "Tuple" :: xs))).getD .any)
    | none, .expr [.atom "Array", a, b] =>
      if setKinds then
        match elemOf B a, elemOf B b with
        | some k, some w => some (.map k w)
        | _, _ => some .any
      else some .any
    | none, .expr (.atom a :: _ :: _) => if t.kind a == "sort" then some .any else none
    | none, _ => none
  let read ← fs.mapM fun f => do
    let body ← (readExpr f.ctx 1000 f.body).mapError (s!"the body of {f.name} has `{·}`")
    let ks ← f.sorts.mapM fun s =>
      orThrow (kindOf f.tparams s) s!"a parameter of {f.name} is of a sort that isn't read"
    let k ← orThrow (kindOf f.tparams f.ret) s!"{f.name} is of a sort that isn't read"
    pure (FunDef.FunDef f.name f.tparams f.params body, (f.name, ks, k))
  -- the invariant of the datatype `s` is the function `s$inv`, of no other name
  let invFuns ← invs.mapM fun (s, p, body) => do
    if fs.any (·.name == s ++ "$inv") || (invs.filter (·.1 == s)).length != 1 then
      throw s!"the invariant of {s} has the name of another function"
    let b ← (readExpr c 1000 body).mapError (s!"the invariant of {s} has `{·}`")
    pure (FunDef.FunDef (s ++ "$inv") [] [p] b)
  let query ← constraints.mapM fun i =>
    (readExpr c 1000 i).mapError (s!"a constraint has `{·}`")
  let declared : List (String × Sexp) := symbols.filterMap fun
    | .expr [.atom x, .atom "variable", _, _, sort] => some (x, sort)
    | _ => none
  -- the uninterpreted functions without parameters are variables of the sorts of their results
  let unintVars : List (String × Sexp) := unints.filterMap fun (f, ps, ret) =>
    if ps.isEmpty then some (f, ret) else none
  -- those with parameters are variables of function values, whose results may be refined, and
  -- refined by their parameters where those are named
  let funTys ← unints.filterMapM fun ((f, ps, ret) : String × List Sexp × Sexp) => do
    if ps.isEmpty then return none
    let why := s!"the uninterpreted function {f} is of sorts that aren't read"
    let named : Option (List (String × Sexp)) := ps.mapM fun
      | .expr [.atom x, s] => some (x, s)
      | _ => none
    let U ← orThrow (Inox.Input.readSortTy c [] 100 ret) why
    let T ← match named with
      | some nps => do
        let ts ← orThrow (nps.mapM fun (x, s) =>
          (Inox.Input.readSortTy c [] 100 s).map (Param.Param x)) why
        pure (Ty.PiType ts U)
      | none => do
        let T := Ty.FunctionType (← orThrow (ps.mapM (Inox.Input.readSortTy c [] 100)) why) U
        if closedRefs 100 T then pure T else throw why
    match plainTy T with
    | .FunctionType Ts U' =>
      if U' :: Ts |>.all fun T => isPrimTy T || isDataTy T then pure (some (f, T))
      else throw why
    | _ => throw why
  -- the types of the variables of function values, whose results may be refined
  let varFunTys : List (Id × Ty) := declared.filterMap fun (x, s) =>
    match primTy s, Inox.Input.readSortTy c [] 100 s with
    | none, some (.FunctionType Ts U) =>
      if closedRefs 100 (.FunctionType Ts U) then some (x, .FunctionType Ts U)
      else (readPiSort c (declared.filterMap fun (o, s') => match primTy s' with
        | some .IntegerType => some o
        | _ => none) s).map fun T => (x, T)
    | _, _ => none
  -- a variable of a refinement of a primitive sort whose predicate mentions its own variable only
  -- is read as a variable of the sort, and its refinement as a constraint of the input,
  -- `(let y x p)`: the values of the refined sort are those of the sort where the constraint holds
  let refinedVars : List (String × Ty × Expr) := declared.filterMap fun (x, s) => match s with
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] =>
      match primTy base, (readExpr c 1000 p).toOption with
      | some T, some e => if pureOver y e then some (x, T, .Let y (.Variable x) e) else none
      | _, _ => none
    -- a set of such elements, as a set of the base sort whose members satisfy the predicate,
    -- `(forall ((y B)) (=> (member y x) p))`
    | .expr [.atom "Set", .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]] =>
      match primTy base, (readExpr c 1000 p).toOption with
      -- but where the predicate is `false`, which `neEmpty` reads as the empty set
      | some T, some e => if pureOver y e && !(e matches .BooleanLiteral false) then
          some (x, .SetType T, .Forall [.Param y T]
          (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)) else none
      | _, _ => none
    | _ => none
  let vars ← (declared ++ unintVars).mapM fun (x, s) =>
      match primTy s, s with
      | some T, _ => pure (x, T)
      -- characters and the value of the unit type, lowered to bit-vectors of 16 bits and to
      -- the empty tuple
      | none, .atom "Char" => pure (x, .CharType)
      | none, .atom "UnitTuple" => pure (x, .UnitType)
      | none, _ => match refinedVars.lookup x with
      | some (T, _) => pure (x, T)
      | none =>
        match Inox.Input.readSortTy c [] 100 s with
        | some (.ADTType a tps) => pure (x, .ADTType a tps)
        | some (.SetType A) => pure (x, .SetType A)
        | some (.MapType K V) => pure (x, .MapType K V)
        | some (.TupleType Ts) => pure (x, .TupleType Ts)
        -- a function of other parameters or results than `isFunTy` reads, such as a function
        -- that takes functions: the links don't relate it to the query, whose lowering is then
        -- trusted
        | some (.FunctionType Ts U) => pure (x, plainTy (.FunctionType Ts U))
        | _ => match uninterpTy t s with
          | some T => pure (x, T)
          | none => throw s!"the variable {x} is of a sort that isn't read"
  -- the types of the uninterpreted functions that definitions call, where they are read
  let unintTys : List (Id × List Id × Ty) := definitions0.filterMap fun d => do
    let (f, tps, ps, ret) ← match d with
      | .expr [.atom "declare-fun", .atom f, .expr ps, ret] => some (f, [], ps, ret)
      | .expr [.atom "declare-fun",
          .expr [.atom "par", .expr tps, .expr [.atom f, .expr ps, ret]]] =>
        some (f, tps.filterMap (fun | .atom a => some a | _ => none), ps, ret)
      | _ => none
    if ps.isEmpty || !called f then none
    -- a refinement of the result may call the functions of the input
    let U ← match ret with
      | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
        pure (.RefinementType y (← Inox.Input.readSortTy c tps 100 base)
          (← (readExpr c 1000 p).toOption))
      | _ => Inox.Input.readSortTy c tps 100 ret
    let named : Option (List (String × Sexp)) := ps.mapM fun
      | .expr [.atom x, s] => some (x, s)
      | _ => none
    let T ← match named with
      | some nps => (nps.mapM fun (x, s) =>
          (Inox.Input.readSortTy c tps 100 s).map (Param.Param x)).map (Ty.PiType · U)
      | none => (ps.mapM (Inox.Input.readSortTy c tps 100)).map (Ty.FunctionType · U)
    pure (t.id f, tps, T)
  pure
    { funs := read.map (·.1) ++ invFuns, query := query ++ refinedVars.map (·.2.2), unintTys
      ptps := fs.map fun f =>
        let tp : Sexp → Option Id := fun
          | .atom a => if f.tparams.contains a then some a else none
          | _ => none
        (f.name, f.sorts.map tp, tp f.ret)
      vars := vars ++ funTys.map fun (f, T) => (f, plainTy T)
      sigs := read.map (·.2) ++ invs.map fun (s, _, _) =>
        (s ++ "$inv", [.data s], kindOfTy .BooleanType)
      ctors := sorts.flatMap fun (s, _, cs) => cs.map fun (c, ps) => .Constructor c s ps
      sorts := sorts.map fun (s, tps, _) =>
        .Sort s tps (if invs.any (·.1 == s) then some (s ++ "$inv") else none) none
      extEq := !(sectionOf certificate "simplifications").contains
        (.expr [.atom "function-equality", .atom "none"])
      simps := readSimps certificate us c encs
      funTys := (funTys ++ varFunTys).filter fun (_, T) => !tyEq 100 (plainTy T) T }

/-! ## Matching the names -/

/-- The names of the input matched with those of the lowered expressions: of variables, of
functions, of constructors and of fields. -/
structure Names where
  vars : List (Id × Id) := []
  funs : List (Id × Id) := []
  ctors : List (Id × Id) := []
  fields : List (Id × Id) := []
  /-- the variables of function values, with the functions that their applications call -/
  apps : List (Id × Id) := []
  /-- the uninterpreted functions, with the functions of no parameters that give the codes of
  their interpretations -/
  unints : List (Id × Id) := []
  /-- the variables of curried function values, with the functions that the applications of
  the results of their applications call -/
  rapps : List (Id × Id) := []

def Names.app (a b : Names) : Names :=
  ⟨a.vars ++ b.vars, a.funs ++ b.funs, a.ctors ++ b.ctors, a.fields ++ b.fields,
    a.apps ++ b.apps, a.unints ++ b.unints, a.rapps ++ b.rapps⟩

/-- The expressions that hold where `q` does: the conjuncts of a conjunction, and the premise
and the negation of the conclusion of the negation of an implication, `n` deep. -/
def conjs : Nat → Expr → List Expr
  | 0, q => [q]
  | n + 1, .And qs => qs.flatMap (conjs n)
  | n + 1, .Not (.Implies a b) => conjs n a ++ conjs n (.Not b)
  | _ + 1, q => [q]

/-- Whether there are no names. -/
def Names.isEmpty (N : Names) : Bool :=
  N.vars.isEmpty && N.funs.isEmpty && N.ctors.isEmpty && N.fields.isEmpty && N.apps.isEmpty &&
    N.unints.isEmpty && N.rapps.isEmpty

/-- The names of the expressions `es'` with those of `es` that `pr` gives, where each of `es'`
is matched with the first of `es` after the previous match that gives names. -/
def alignBy (pr : Expr → Expr → Names) : List Expr → List Expr → Names
  | [], _ | _, [] => {}
  | a :: as, a' :: as' =>
    let p := pr a a'
    if p.isEmpty then alignBy pr as (a' :: as') else p.app (alignBy pr as as')

/-- The names of `e` with those of `e'` at the same positions. They are only candidates, which
the check checks. A call of a function that `I` inlines, which isn't lowered to a call, is
inlined: its parameters are then its arguments. -/
def pairsI (I : Id → Option (List Id × Expr)) : Nat → Expr → Expr → Names
  | 0, _, _ => {}
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Names :=
      (es.zip es').foldl (fun acc (a, a') => acc.app (pairsI I n a a')) {}
    match e, e' with
    | .Variable x, .Variable y => { vars := [(x, y)] }
    | .Let x a b, e' =>
      match findVar x 1000 b e', e' with
      | some a', _ => (pairsI I n b e').app (pairsI I n a a')
      | none, .And [.Equals a1 _, b'] => (pairsI I n a a1).app (pairsI I n b b')
      | none, _ => pairsI I n b e'
    | .FunctionInvocation f _ es, .FunctionInvocation g _ es' =>
      ({ funs := [(f, g)] } : Names).app (all es es')
    | .FunctionInvocation f [] es, e' => match I f with
      | some (ps, b) =>
        let N := pairsI I n b e'
        let rn (l : List (Id × Id)) : List (Id × Id) := l.filterMap fun (x, y) =>
          match (ps.zip es).lookup x with
          | some (.Variable z) => some (z, y)
          | some _ => none
          | none => some (x, y)
        { N with vars := rn N.vars, apps := rn N.apps, rapps := rn N.rapps }
      | none => {}
    | .UninterpretedCall f _ es, .FunctionInvocation g _ (.FunctionInvocation c _ [] :: es') =>
      ({ apps := [(f, g)], unints := [(f, c)] } : Names).app (all es es')
    | .UninterpretedCall f _ es,
        .Assume _ (.FunctionInvocation g _ (.FunctionInvocation c _ [] :: es')) =>
      ({ apps := [(f, g)], unints := [(f, c)] } : Names).app (all es es')
    | .Application (.Variable x) es, .FunctionInvocation g _ (.Variable y :: es') =>
      ({ vars := [(x, y)], apps := [(x, g)] } : Names).app (all es es')
    | .Application (.Application (.Variable x) es1) es2,
        .FunctionInvocation g0 _ (.FunctionInvocation g1 _ (.Variable y :: es1') :: es2') =>
      ({ vars := [(x, y)], apps := [(x, g1)], rapps := [(x, g0)] } : Names).app
        ((all es1 es1').app (all es2 es2'))
    | .Application (.ADTSelector a f) es, .FunctionInvocation g _ (.ADTSelector a' f' :: es') =>
      ({ fields := [(f, f')], apps := [(f, g)] } : Names).app ((pairsI I n a a').app (all es es'))
    | .ADT c _ es, .ADT c' _ es' => ({ ctors := [(c, c')] } : Names).app (all es es')
    | .ADT c _ es, .Assume _ (.ADT c' _ es') => ({ ctors := [(c, c')] } : Names).app (all es es')
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => pairsI I n a a'
    | .BVUnsignedToSigned a, e' => pairsI I n a e'
    | .BVSignedToUnsigned a, e' => pairsI I n a e'
    | .IsConstructor a c, .IsConstructor a' c' =>
      ({ ctors := [(c, c')] } : Names).app (pairsI I n a a')
    | .ADTSelector a f, .ADTSelector a' f' =>
      ({ fields := [(f, f')] } : Names).app (pairsI I n a a')
    | .Plus a b, .Plus a' (.Plus b' (.IntegerLiteral 0)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.IntegerLiteral 1)) => all [a, b] [a', b']
    | .Forall _ b, .Forall _ b' => pairsI I n b b'
    | e, .Assume p (.BooleanLiteral true) => pairsI I n e p
    | .Forall _ b, e' => pairsI I n b e'
    | .Not (.Implies a b), .And [a', b'] => all [a, .Not b] [a', b']
    | .Not (.Implies a b), .And qs' => alignBy (pairsI I n) (conjs 1000 (.Not (.Implies a b))) qs'
    | .Not (.Forall [.Param _ (.RefinementType _ _ _)] b), .Not (.Implies _ b') => pairsI I n b b'
    | .Not (.Forall _ b), .Not b' => pairsI I n b b'
    | .Not (.Not a), e' => pairsI I n a e'
    | .Implies a b, .Implies (.BooleanLiteral true) (.Or [na, b']) => all [.Not a, b] [na, b']
    | .Implies a b, .Or [na, b'] => all [.Not a, b] [na, b']
    | .Not a, .Implies (.BooleanLiteral true) a' => pairsI I n (.Not a) a'
    | .Not (.And es), .Or es' => all (es.map .Not) es'
    | .Not (.GreaterThan a b), .LessEquals a' b' => all [a, b] [a', b']
    | .Not (.GreaterEquals a b), .LessThan a' b' => all [a, b] [a', b']
    | .Not (.LessThan a b), .GreaterEquals a' b' => all [a, b] [a', b']
    | .Not (.LessEquals a b), .GreaterThan a' b' => all [a, b] [a', b']
    | e, .Implies (.BooleanLiteral true) e' => pairsI I n e e'
    | e, e' =>
      match kids e, kids e' with
      | some (i, es), some (j, es') => if i == j then all es es' else {}
      | _, _ => {}

/-- `pairsI` without inlining. -/
def pairs : Nat → Expr → Expr → Names := pairsI fun _ => none

/-- The functions of the input with those that they are lowered to: those that the constraints
call, and those that their bodies call, `n` calls deep. -/
def funPairs (R : InputRead) (P : List FunDef) : Nat → Names → Names
  | 0, N => N
  | n + 1, N =>
    let more := N.funs.map fun (f, g) =>
      match lookup_fun R.funs f, lookup_fun P g with
      | .Ok (.FunDef _ _ _ b), .Ok (.FunDef _ _ _ b') => pairs 1000 b b'
      | _, _ => {}
    let N' := more.foldl Names.app N
    let φ' := N'.funs.eraseDups
    if φ'.length == N.funs.eraseDups.length then N' else funPairs R P n N'

/-- The fields of the constructor `c` of the constructors `cs`. -/
def fieldsOf (cs : List Constructor) (c : Id) : List Id :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ _ fs) => fieldNames fs
  | _ => []

/-- The matching of the names of the input with those of the query of Logos. -/
structure Link where
  /-- the variables of the input, with those of the query -/
  ρ : List (Id × Id)
  /-- the functions of the input, with those of the program of Logos -/
  φ : List (Id × Id)
  /-- the constructors of the input, with those of the program of Logos -/
  κ : List (Id × Id)
  /-- the fields of the input, with those of the program of Logos -/
  σ : List (Id × Id)
  /-- the types of datatypes of the input, with the datatypes of Logos -/
  μ : List (Ty × Id)
  /-- the variables of function values of the input, with the functions of Logos that their
  applications call -/
  ψ : List (Id × Id)
  /-- the parameters of the quantifiers of the input, with the variables of the query that
  witness them -/
  ω : List (Id × Id)
  /-- the type parameters of the input, with the constructors of Logos that wrap their values -/
  τ : List (Id × Id)
  /-- the type parameters of the input, with the datatypes of Logos of their wrappers -/
  τs : List (Id × Id)
  /-- the uninterpreted functions that definitions call, with the functions of no parameters of
  Logos that give the codes of their interpretations -/
  υ : List (Id × Id) := []
  /-- the uninterpreted functions with type parameters, and the functions with type parameters
  whose bodies call them with type arguments, with the type arguments of the one instance of
  each that the lowering lowers -/
  θs : List (Id × List Ty) := []
  /-- the uninterpreted functions without type parameters whose results are refined, which the
  lowering assumes of their calls, with the parameters, the result and the refinement -/
  ur : List (Id × List Id × Id × Expr) := []
  /-- the functions of `φ` whose bodies are lowered without assuming refinements of results of
  calls -/
  rf : List Id := []
  /-- the variables of curried function values of the input, with the functions of Logos that
  the applications of the results of their applications call -/
  ψr : List (Id × Id) := []
  /-- the functions of the equations that merge maps (`Inox.MergeFn.mergeBody`), with the free
  functions whose results their bodies constrain and the free functions of no parameters of
  the codes that they pass them -/
  mg : List (Id × Id × Id) := []
  /-- the free functions that the constant maps of the input are lowered to calls of, which Logos
  reads where it doesn't read constant arrays, with the types of the keys and of the values of
  their maps, whose graph is the constant map of their argument (`Inox.Lowered.constG`) -/
  cs : List (Id × Ty × Ty) := []

/-- The type parameter that a type is. -/
def tpOf : Ty → Option Id
  | .TypeParameter a => some a
  | _ => none

/-- Whether `e` calls an uninterpreted function with type arguments, `n` deep. -/
def hasUnintT : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .UninterpretedCall _ (_ :: _) _ => true
    | .UninterpretedCall _ [] es | .FunctionInvocation _ _ es => es.any (hasUnintT n)
    | .Let _ a b => hasUnintT n a || hasUnintT n b
    | e => match Inox.Lowered.kids e with
      | some (_, es) => es.any (hasUnintT n)
      | none => false

/-- The types of the type parameters `tps`, the integers or the Booleans, of the parameters of
`pos` that are type parameters, which are those of `Ts'` at the same positions. -/
def instOf (tps : List Id) (pos : List (Option Id)) (Ts' : List Ty) : Option (List Ty) :=
  tps.mapM fun a => ((pos.zip Ts').find? (·.1 == some a)).bind fun (_, T) =>
    if Inox.Lowered.atomTy T then some T else none

/-- Whether an expression of the query is a Boolean variable or its negation, which the solver
may assume of its own, or `true`. -/
def litShape : Expr → Bool
  | .Variable _ | .Not (.Variable _) | .BooleanLiteral true => true
  | _ => false

/-- The names of the input that `pairs` matches with those of the query, position by position,
and those that the bodies of the functions that they match call. -/
def Link.found (R : InputRead) (r : TermSteps) : Names :=
  let P := r.equations.map funOf
  let Qt := queryOf r.tuples (appIds r) r.query
  -- the expressions of the query that are those of the constraints, position by position
  let Qc := if Qt.length == R.final.length then Qt else Qt.filter (!litShape ·)
  -- under an assumption that is not `true`, the names of `typings`, which it may assume
  let under (q q' : Expr) : Names := match q' with
    | .Assume _ (.BooleanLiteral true) => {}
    | .Assume p b' =>
      (typings R).foldl (fun acc e => acc.app (pairs 1000 e p)) (pairs 1000 q b')
    | _ => {}
  -- the functions of the input, which a constraint may call where the query has their bodies
  let I : Id → Option (List Id × Expr) := fun f => match lookup_fun R.funs f with
    | .Ok (.FunDef f0 _ ps b) => if f0 = f then some (ps, b) else none
    | _ => none
  let N0 := ((R.final.zip Qc).map fun (q, q') => (pairsI I 1000 q q').app (under q q')).foldl
    Names.app {}
  funPairs R P (R.funs.length + 1) N0

/-- The types of datatypes of the components of a type of tuples of the input, with the
datatypes of Logos of the components of the type of tuples `T'`, position by position. -/
def tupPairs : Nat → Ty → Ty → List (Ty × Id)
  | 0, _, _ => []
  | _ + 1, .ADTType s tps, .ADTType s' [] => [(.ADTType s tps, s')]
  | n + 1, .TupleType Ts, .TupleType Ts' => (Ts.zip Ts').flatMap fun (T, T') => tupPairs n T T'
  | _, _, _ => []

/-- The link of the names `N` of the input with those of the query: the names themselves, and
what follows from them, the constructors of the sorts of the variables and of their fields, the
fields of the constructors, the datatypes of the types of the variables and the wrappers of the
type parameters. -/
def Link.ofNames (R : InputRead) (r : TermSteps) (N : Names) : Link :=
  let D := dataOf r
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let cs := D.flatMap ctorsOfData
  -- the constructor of a field
  let ctorOfField (cs : List Constructor) (f : Id) : Option (Id × Id) := cs.findSome? fun
    | .Constructor c s fs => if (fieldNames fs).contains f then some (c, s) else none
  -- the constructors of the sorts of the variables of the query, of their fields, and of the
  -- fields that are matched
  let κ0 := N.ctors ++ (N.fields.filterMap fun (f, f') =>
      match ctorOfField R.ctors f, ctorOfField cs f' with
      | some (c, _), some (c', _) => some (c, c')
      | _, _ => none) ++ N.vars.flatMap fun (x, y) =>
    match (R.vars.lookup x).bind sortOfTy, (Γt.lookup y).bind sortOfTy with
    | some s, some s' => sortPairs R.ctors D s s'
    | _, _ => []
  let κ1 := ctorClosure R.ctors D (R.ctors.length + 1) κ0.eraseDups
  -- the parameters of quantifiers, which are not variables of the input, are left out
  let ρ := N.vars.eraseDups.filter fun (x, _) => (R.vars.lookup x).isSome
  -- the types of the datatypes of the variables of the query, and of their fields, and the sorts
  -- without type parameters of the fields that are matched
  -- (and of the elements of sets and the keys and values of maps of datatypes)
  let dataOfEl (A A' : Ty) : List (Ty × Id) := match A, A' with
    | .ADTType s [], .ADTType s' [] => [(.ADTType s [], s')]
    | _, _ => []
  let μ0 := (Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => match R.vars.lookup x, T' with
      | some (.ADTType s tps), .ADTType s' [] => [(.ADTType s tps, s')]
      | some (.SetType A), .SetType A' => dataOfEl A A'
      | some (.MapType A B), .MapType A' B' => dataOfEl A A' ++ dataOfEl B B'
      | _, _ => []
    | none => []) ++ (Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => match R.vars.lookup x with
      | some (.TupleType Ts) => tupPairs 100 (.TupleType Ts) T'
      | _ => []
    | none => []) ++ N.fields.filterMap fun (f, f') =>
      match ctorOfField R.ctors f, ctorOfField cs f' with
      | some (_, s), some (_, s') => match lookup_sort R.sorts s with
        | .Ok (.Sort _ [] _ _) => some (.ADTType s [], s')
        | _ => none
      | _, _ => none
  let μ1 := tyClosure R.ctors R.sorts (fun c => κ1.lookup c) D (R.ctors.length + 1) μ0
  -- the constructors of the sorts of the types of `μ1`, and of their fields
  let κ := ctorClosure R.ctors D (R.ctors.length + 1) (κ1 ++ μ1.flatMap fun
    | (.ADTType s _, s') => sortPairs R.ctors D s s'
    | _ => []).eraseDups
  let μ := tyClosure R.ctors R.sorts (fun c => κ.lookup c) D (R.ctors.length + 1) μ0
  -- the fields of the constructors, position by position
  let σ := (N.fields ++
    κ.flatMap fun (c, c') => (fieldsOf R.ctors c).zip (fieldsOf cs c')).eraseDups
  -- the wrappers of the type parameters: of the variables of the query, and of the parameters
  -- and the results of the functions that applications of function values call
  let wrapOf (T T' : Ty) : Option (Id × Id × Id) := match T, T' with
    | .TypeParameter a, .ADTType s [] => (findData D s).bind fun d => match d.ctors with
      | [(c, [(_, .IntegerType)])] => some (a, c, s)
      | _ => none
    | _, _ => none
  -- (and of the elements of sets and the keys and values of maps)
  let wrapsOf (T T' : Ty) : List (Id × Id × Id) := match T, T' with
    | .SetType A, .SetType A' => (wrapOf A A').toList
    | .MapType A B, .MapType A' B' => (wrapOf A A').toList ++ (wrapOf B B').toList
    | T, T' => (wrapOf T T').toList
  let τv := Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => ((R.vars.lookup x).map (wrapsOf · T')).getD []
    | none => []
  -- the instances of the uninterpreted functions with type parameters, and of the functions
  -- with type parameters whose bodies call them with type arguments, of the types of the
  -- parameters of the functions of Logos that they are matched with
  let θu := N.unints.eraseDups.filterMap fun (f, _) =>
    match R.unintTys.find? (·.1 == f), N.apps.lookup f with
    | some (_, tps@(_ :: _), T), some g => match (freeSigs r).find? (·.name == g) with
      | some s =>
        (instOf tps ((paramTys T).map tpOf) ((s.params.map Prod.snd).drop 1)).map (f, ·)
      | none => none
    | _, _ => none
  let θf := N.funs.eraseDups.filterMap fun (f, g) =>
    match lookup_fun R.funs f, R.ptps.lookup f with
    | .Ok (.FunDef _ tps@(_ :: _) _ b), some (pos, _) =>
      if hasUnintT 1000 b then match (sigsR r).find? (·.name == g) with
        | some s => (instOf tps pos (s.params.map Prod.snd)).map (f, ·)
        | none => none
      else none
    | _, _ => none
  let τf := N.apps.eraseDups.flatMap fun (x, g) => match R.vars.lookup x with
    | some (.FunctionType Ts U) => match (freeSigs r).find? (·.name == g) with
      | some s => ((U :: Ts).zip (s.ret :: (s.params.map Prod.snd).drop 1)).filterMap
          fun (T, T') => wrapOf T T'
      | none => []
    | _ => []
  ⟨ρ, N.funs.eraseDups, κ, σ, μ, N.apps.eraseDups,
    N.vars.eraseDups, ((τv ++ τf).eraseDups).map (fun (a, c, _) => (a, c)),
    ((τv ++ τf).eraseDups).map (fun (a, _, s) => (a, s)), N.unints.eraseDups, θu ++ θf, [], [],
    N.rapps.eraseDups, [], []⟩

/-- The link of the input with the query that `pairs` finds. -/
def Link.of (R : InputRead) (r : TermSteps) : Link := Link.ofNames R r (Link.found R r)

/-- The names that Logos reads the symbols `ss` of the session with, after the declarations of
the certificate `checked`, as the equations are read: a constructor or a selector by its position in its datatype
(`ctorName`, `fieldName`), and a constant as what Logos reads it as, in an `assume` of its
equality with itself. A symbol that Logos doesn't read is left out. -/
def logosNames (checked : Checked) (ss : List String) : List (String × Id) :=
  -- as the equations are read (`equationText`): the declarations of the clauses, then those of
  -- the templates' script that declare other names
  let decls0 := declarations checked
  let names : Std.HashSet String :=
    Std.HashSet.ofList (decls0.flatMap fun c => (declaredNames c).getD [])
  let decls := decls0 ++ checked.templateScript.filter fun c => match declaredNames c with
    | some ns => !ns.isEmpty && ns.all (!names.contains ·)
    | none => false
  let ofData : List (String × Id) := decls.flatMap fun
    | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] =>
      (sorts.zip bodies).flatMap fun
        | (.expr (.atom d :: _), .expr cs) => cs.zipIdx.flatMap fun
          | (.expr (.atom c :: fs), i) =>
            (c, d ++ "#" ++ toString i) :: fs.zipIdx.filterMap fun
              | (.expr [.atom f, _], j) => some (f, d ++ "#" ++ toString i ++ "." ++ toString j)
              | _ => none
          | (.atom c, i) => [(c, d ++ "#" ++ toString i)]
          | _ => []
        | _ => []
    | _ => []
  let consts := ss.filter fun x => !ofData.any (·.1 == x)
  let probes := consts.zipIdx.map fun (x, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.witness.{i}", .expr [.atom "=", .atom x, .atom x]]
  match Eo.parseProof ("\n".intercalate ((decls ++ probes).map text) ++ "\n") with
  | .ok (terms, _) =>
    if terms.length != consts.length then ofData else
    ofData ++ (consts.zip terms).filterMap fun (x, t) => match back [] {} (__eo_to_smt t) with
      | .Equals (.Variable y) _ => some (x, y)
      | .Equals (.FunctionInvocation y _ []) _ => some (x, y)
      | _ => none
  | .error _ => ofData

/-- The names `N` with the names of the query that `ρ` gives for theirs, without those that it
gives none for. -/
def Names.rename (N : Names) (ρ : List (String × Id)) : Names :=
  let r (ps : List (Id × String)) : List (Id × Id) :=
    ps.filterMap fun (a, b) => (ρ.lookup b).map (a, ·)
  ⟨r N.vars, r N.funs, r N.ctors, r N.fields, r N.apps, r N.unints, r N.rapps⟩

/-- The names of the lowering witness of a certificate (the section `lowering`, which Inox
prints), as the names of the input are read (`readInput`): the identifiers of its functions and
constructors, the fields of its selectors, and its variables, among which the uninterpreted
functions that no definition calls, with the names that Logos reads the symbols of the session
with (`logosNames`); none when the certificate has no witness. -/
def readLowering (certificate : Sexp) (checked : Checked) : Option Names :=
  let rows := sectionOf certificate "lowering"
  if rows.isEmpty then none else
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []
  let us := ((unintsOf definitions).filter fun (f, _, _) => !calledIn definitions f).map (·.1)
  let t := unintTable us symbols
  let pairsOf (name : String) : List (String × String) := rows.flatMap fun
    | .expr (.atom n :: ps) =>
      if n == name then ps.filterMap fun | .expr [.atom a, .atom b] => some (a, b) | _ => none
      else []
    | _ => []
  let names := pairsOf "names"
  let ofKind (k : String) := names.filter fun (a, _) => t.kind a == k
  -- an uninterpreted function that no definition calls is read as a variable
  let asVar (a : String) : Bool := us.contains a || t.kind a == "variable"
  let W : Names := {
    vars := ofKind "variable" ++ (pairsOf "interpretations").filter (asVar ·.1)
    -- the invariant of the sort `s` is read as the function `s$inv`
    funs := (ofKind "function").map (fun (a, b) => (t.id a, b)) ++
      (pairsOf "invariants").map fun (a, b) => (t.id a ++ "$inv", b)
    ctors := (ofKind "constructor").map fun (a, b) => (t.id a, b)
    fields := (ofKind "selector").map fun (a, b) => (t.field a, b)
    apps := (pairsOf "dispatchers").map fun (a, b) =>
      (if asVar a then a else if t.kind a == "selector" then t.field a else t.id a, b)
    unints := ((pairsOf "interpretations").filter (!asVar ·.1)).map fun (a, b) => (t.id a, b) }
  let session := (W.vars ++ W.funs ++ W.ctors ++ W.fields ++ W.apps ++ W.unints).map (·.2)
  some (W.rename (logosNames checked session.eraseDups))

/-- The witnesses that the certificate gives of the parameters of the quantifiers of the input,
with the variables of the query that witness them. A source abstracts a quantifier to the
literal of its instances, whose meaning its `where` gives: the quantifier, with the parameters
of the input. The source of a counterexample instance's template defines the literal, `(= l e)`,
with the parameters of its template after the first in place of those of the quantifier, in
order, and the `Instance` rule of kind `counterexample` binds them to variables of the query, which
Logos reads as `logosNames` gives. The link is a guess, which the checks refute if it is wrong
(`no_input_solution`), so that nothing here is trusted. -/
def readWitnesses (certificate : Sexp) (checked : Checked) : List (Id × Id) :=
  let templates := (sectionOf certificate "templates").filterMap fun
    | .expr (.atom i :: .expr (.atom "params" :: ps) :: s :: _) =>
      match i.toNat?, Lowering.Source.ofSexp s with
      | some i, some s => some (i, ps, s)
      | _, _ => none
    | _ => none
  let meanings : List (Sexp × Sexp) := templates.flatMap fun (_, _, s) => match s with
    | .function _ _ ms | .definition _ _ ms | .expression _ ms => ms
  -- the parameters of the quantifier that the literal `l` means
  let quantified (l : Sexp) : List String := match meanings.lookup l with
    | some (.expr [.atom "forall", .expr ps, _]) => ps.filterMap fun
      | .expr [.atom p, _] => some p
      | _ => none
    | _ => []
  -- the parameters of the quantifier of the template `i`, with those of the template
  let paramsOf (i : Nat) : List (String × String) :=
    match templates.find? (·.1 == i) with
    | some (_, _ :: ps, .expression (.expr [.atom "=", l, _]) _) =>
      let qs := quantified l
      if qs.length == ps.length then
        qs.zip (ps.filterMap fun | .atom p => some p | _ => none)
      else []
    | _ => []
  let witnesses := (sectionOf certificate "rules").flatMap fun
    | .expr (.atom "Instance" :: .expr [.atom "args", .expr (.atom "counterexample" :: _)] ::
        .expr (.atom "instance" :: .atom i :: .expr binding :: _) :: _) =>
      let binding := binding.filterMap fun | .expr [.atom a, .atom b] => some (a, b) | _ => none
      match i.toNat? with
      | some i => (paramsOf i).filterMap fun (q, p) => (binding.lookup p).map (q, ·)
      | none => []
    | _ => []
  let names := logosNames checked (witnesses.map (·.2)).eraseDups
  (witnesses.filterMap fun (q, x) => (names.lookup x).map (q, ·)).eraseDups

/-- The link of the input with the query of the lowering witness `W`: its names, and what the
witness doesn't name, which `pairs` matches: the parameters of the quantifiers of the input, with
variables of the query, the fields of function values of types with type parameters, with the
functions of Logos that the applications of the instances that the query selects them from
call, the codes of the results of the applications of curried variables, and the uninterpreted
functions that the session interprets with a variable of a function type rather than with a
function, as a polymorphic one is. -/
def Link.ofWitness (R : InputRead) (r : TermSteps) (W : Names)
    (F : Names := Link.found R r) : Link :=
  Link.ofNames R r { W with
    vars := W.vars ++ F.vars
    apps := W.apps ++ F.apps.filter fun (x, _) => W.apps.all (·.1 != x)
    rapps := W.rapps ++ F.rapps.filter fun (x, _) => W.rapps.all (·.1 != x)
    unints := W.unints ++ F.unints.filter fun (x, _) => W.unints.all (·.1 != x) }

/-- The type of the function value `x` that the input applies: that of the variable `x`, or that
of the uninterpreted function `x` without type parameters, without the refinements and the
dependency of its result. -/
def InputRead.fvTy (R : InputRead) (x : Id) : Option Ty :=
  match R.vars.lookup x with
  | some T => some T
  | none => match R.unintTys.find? (·.1 == x) with
    | some (_, [], T) => some (plainTy T)
    | _ => none

theorem fvTy_var {R : InputRead} {x : Id} {T : Ty} (h : R.vars.lookup x = some T) :
    R.fvTy x = some T := by simp [InputRead.fvTy, h]

theorem fvTy_unint {R : InputRead} {f f' : Id} {T : Ty} (hv : R.vars.lookup f = none)
    (h : R.unintTys.find? (·.1 == f) = some (f', [], T)) : R.fvTy f = some (plainTy T) := by
  simp [InputRead.fvTy, hv, h]

mutual
/-- A type argument of a sort of the input that is matched with a sort of Logos: the integers,
the Booleans, refinements of them, and sorts of such type arguments. -/
def argTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType _ Ts => argTys Ts
  | .RefinementType _ T _ => intOrBool T
  | _ => false
/-- `argTy` of each type. -/
def argTys : List Ty → Bool
  | [] => true
  | T :: Ts => argTy T && argTys Ts
end

/-- The sorts of the input, of their type arguments, that `μ` matches with datatypes of Logos. -/
def Link.sortPairs (L : Link) : List (Id × List Ty × Id) :=
  L.μ.filterMap fun
    | (.ADTType s Ts, s') => if argTys Ts then some (s, Ts, s') else none
    | _ => none

/-- The type arguments of the instance of the sort `s` of the input that `μ` matches with a
datatype of Logos, or none. -/
def Link.sortTargs (L : Link) (s : Id) : List Ty :=
  match L.sortPairs.find? (·.1 == s) with
  | some (_, Ts, _) => Ts
  | none => []

/-- The type arguments, without their refinements, of the values of the sort `s` of the input
that are lowered to the datatype of Logos that `μ` matches with it: none for a sort without type
parameters. -/
def Link.instTargs (L : Link) (R : InputRead) (s : Id) : List Ty :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ tps _ _) => if tps.isEmpty then [] else erase_all (L.sortTargs s)
  | _ => []

/-- The fields `fs` of a constructor of the sort `s` of the input, at the type arguments of the
instance of `s` that is matched, without their refinements. -/
def Link.instFields (L : Link) (R : InputRead) (s : Id) (fs : List Param) : List Param :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ tps _ _) => Inox.Simplified.substParams (tps.zip (erase_all (L.sortTargs s))) fs
  | _ => fs

/-- The type of function values `T` of a field of the sort `s`, at the type arguments of the
instance of `s` that is matched. -/
def Link.instArrow (L : Link) (R : InputRead) (s : Id) (T : Ty) : Ty :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ tps _ _) => arrowAt (tps.zip (erase_all (L.sortTargs s))) T
  | _ => T

/-- The type of the field `f` of the input of function values, at the type arguments of the
instance of its sort that is matched, where `f` is not a variable or an uninterpreted
function. -/
def Link.fieldFnTy (L : Link) (R : InputRead) (f : Id) : Option Ty :=
  if (R.fvTy f).isSome then none else
  R.ctors.findSome? fun
    | .Constructor _ s fs => ((L.instFields R s fs).find? (paramName · == f)).bind fun
      | .Param _ T => if isArrow T then some (L.instArrow R s T) else none

/-- The type of the uninterpreted function `f` with type parameters at its instance, without
the refinements and the dependency of its result. -/
def Link.unintAtTy (L : Link) (R : InputRead) (f : Id) : Option Ty :=
  match L.θs.lookup f, R.unintTys.find? (·.1 == f) with
  | some θ, some (_, tps, T) => some (plainTy (tyAt (tps.zip θ) T))
  | _, _ => none

/-- The type of the function values `x` that the input applies: of the variable or the
uninterpreted function `x` (`InputRead.fvTy`), of the field `x` (`Link.fieldFnTy`), or of the
uninterpreted function `x` at its instance (`Link.unintAtTy`). -/
def Link.xTy (L : Link) (R : InputRead) (x : Id) : Option Ty :=
  match R.fvTy x with
  | some T => some T
  | none => match L.fieldFnTy R x with
    | some T => some T
    | none => L.unintAtTy R x

theorem xTy_fv {L : Link} {R : InputRead} {x : Id} {T : Ty} (h : R.fvTy x = some T) :
    L.xTy R x = some T := by simp [Link.xTy, h]

/-- The type of the result of a type of function values. -/
def resTyOf : Ty → Option Ty
  | .FunctionType _ U => some U
  | _ => none

/-- The type of the function values whose applications call `g`: that of the first function
value that `ψ` matches with it, or the type of the results of the applications of the first that
`ψr` matches with it. -/
def Link.appTy (L : Link) (R : InputRead) (g : Id) : Option Ty :=
  match L.ψ.find? (·.2 == g) with
  | some (x, _) => L.xTy R x
  | none => (L.ψr.find? (·.2 == g)).bind fun (x, _) => (L.xTy R x).bind resTyOf

/-- The applications that call `g` are of function values of the type of `x`. -/
def Link.sameApp (L : Link) (R : InputRead) (g x : Id) : Bool :=
  match L.appTy R g, L.xTy R x with
  | some A, some B => tyEq 100 A B
  | _, _ => false

theorem sameApp_appTy {L : Link} {R : InputRead} {g x : Id} {T : Ty}
    (h : L.sameApp R g x = true) (hx : L.xTy R x = some T) : L.appTy R g = some T := by
  unfold Link.sameApp at h
  split at h
  · next A B hA hB =>
    rw [hx] at hB
    cases hB
    rw [hA, Inox.Lowered.tyEq_eq _ _ _ h]
  · cases h

/-- The function that the applications of the results of the applications that call `g`
call: that which `ψr` matches with the first function value that `ψ` matches with `g`. -/
def Link.resCode (L : Link) (g : Id) : Option Id :=
  (L.ψ.find? (·.2 == g)).bind fun (x, _) => L.ψr.lookup x

theorem appTy_cases {L : Link} {R : InputRead} {g : Id} {T : Ty} (h : L.appTy R g = some T) :
    (∃ x, L.ψ.find? (·.2 == g) = some (x, g) ∧ L.xTy R x = some T) ∨
      (L.ψ.find? (·.2 == g) = none ∧ ∃ x T0, L.ψr.find? (·.2 == g) = some (x, g) ∧
        L.xTy R x = some T0 ∧ resTyOf T0 = some T) := by
  unfold Link.appTy at h
  split at h
  · next x g' hf =>
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    subst he
    exact .inl ⟨x, hf, h⟩
  · next hf =>
    obtain ⟨⟨x, g'⟩, hf', h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨T0, h1, h2⟩ := Option.bind_eq_some_iff.mp h'
    have he := List.find?_some hf'
    simp only [beq_iff_eq] at he
    subst he
    exact .inr ⟨hf, x, T0, hf', h1, h2⟩

theorem appTy_none {L : Link} {R : InputRead} {g : Id} (h1 : ∀ p ∈ L.ψ, p.2 ≠ g)
    (h2 : ∀ p ∈ L.ψr, p.2 ≠ g) : L.appTy R g = none := by
  unfold Link.appTy
  rw [List.find?_eq_none.mpr fun q hq he => h1 q hq (by simpa using he),
    List.find?_eq_none.mpr fun q hq he => h2 q hq (by simpa using he)]
  rfl

/-- The kind of a field of the input, at the type arguments of the instance of its sort that is
matched: the code kind of the function that `ψ` matches with it, for a field of function values
that is not a variable or an uninterpreted function, or that of its type. -/
def Link.fieldKind (L : Link) (R : InputRead) : Param → LK
  | .Param f T =>
    if isArrow T && (R.fvTy f).isNone then
      match L.ψ.lookup f with
      | some g => .code g
      | none => fieldKindOfTy T
    else fieldKindOfTy T

theorem fieldKind_nfn (L : Link) (R : InputRead) {f : Id} {T : Ty}
    (h : isArrow T = false) : L.fieldKind R (.Param f T) = fieldKindOf (.Param f T) := by
  simp [Link.fieldKind, h, fieldKindOf]

/-- The fields have no function types. -/
def noFnParams (ps : List Param) : Prop := ∀ f T, Param.Param f T ∈ ps → isArrow T = false

theorem fieldKinds_nfn (L : Link) (R : InputRead) : ∀ {ps : List Param}, noFnParams ps →
    ps.map (L.fieldKind R) = ps.map fieldKindOf
  | [], _ => rfl
  | .Param f T :: ps, h => by
    simp only [List.map_cons]
    rw [fieldKind_nfn L R (h f T (by simp)),
      fieldKinds_nfn L R (ps := ps) fun g U hm => h g U (by simp [hm])]

/-- The kinds `ks` of the parameters and `k` of the result of the function `f`, at its instance,
if it has one: those of the types of the instance where they are type parameters. -/
def Link.instKinds (L : Link) (R : InputRead) (f : Id) (ks : List LK) (k : LK) :
    List LK × LK :=
  match L.θs.lookup f, R.ptps.lookup f, lookup_fun R.funs f with
  | some θ, some (pos, pk), .Ok (.FunDef _ tps _ _) =>
    let atK (k : LK) : Option Id → LK := fun
      | some a => (((tps.zip θ).lookup a).map kindOfTy).getD k
      | none => k
    ((ks.zip pos).map (fun (k, o) => atK k o), atK k pk)
  | _, _, _ => (ks, k)

/-- The fields of the constructors of the datatypes of `l` that are matched are of the kinds
whose equality the lowering keeps, where the equality of the datatypes of `E` is kept. -/
def Link.eqFields (L : Link) (R : InputRead) (E : Id → Bool) (l : Id → Bool) : Bool :=
  L.κ.all fun (c, _) => match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s fs) =>
      !l s || ((L.instFields R s fs).map (L.fieldKind R)).all (eqKind E)
    | _ => true

/-- The datatypes of the input whose values the lowering keeps the equality of: the largest
set of datatypes whose fields are integers, primitive values, Booleans or values of these
datatypes, found by removing the others as many times as there are sorts, and none unless
the result is such a set and no sort has an equality of its own. -/
def Link.eqList (L : Link) (R : InputRead) : List Id :=
  let step := fun (l : List Id) => l.filter fun s => L.eqFields R (l.contains ·) (· == s)
  let l := Nat.iterate step R.sorts.length (R.sorts.map fun | .Sort s _ _ _ => s)
  if R.sorts.all (fun | .Sort _ _ _ eq => eq.isNone) && L.eqFields R (l.contains ·) (l.contains ·)
  then l else []

/-- The signature of the names of the input that are matched. -/
def Link.sig (L : Link) (R : InputRead) : LSig where
  eqSorts s := (L.eqList R).contains s
  funs f := match L.φ.lookup f, R.sigs.lookup f with
    | some g, some (ks, k) => some (g, L.instKinds R f ks k)
    | _, _ => none
  finst f := L.θs.lookup f
  merges g := L.mg.any (·.1 == g)
  consts g := L.cs.any (·.1 == g)
  ctors c := L.κ.lookup c
  fields f := L.σ.lookup f
  kinds c := match L.κ.lookup c, lookup_ctor R.ctors c with
    | some _, .Ok (.Constructor _ s fs) =>
      some (s, L.instTargs R s, (L.instFields R s fs).map (L.fieldKind R))
    | _, _ => none
  wraps a := match L.τ.lookup a, L.τs.lookup a with
    | some c, some s => some (c, s)
    | _, _ => none
  fieldKinds f := R.ctors.findSome? fun
    | .Constructor _ s fs =>
      ((L.instFields R s fs).find? (paramName · == f)).map fun p => (s, L.fieldKind R p)
  invs c := match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s fs) => match lookup_sort R.sorts s with
      | .Ok (.Sort _ _ (some inv) _) => match lookup_fun R.funs inv with
        | .Ok (.FunDef g _ [p] B) => if g = inv then some (p, fs, B) else none
        | _ => none
      | _ => none
    | _ => none
  apps g := (L.appTy R g).bind fun T => (funKinds L.τ T).map fun (ks, k) =>
    (ks, ((L.resCode g).map LK.code).getD k)
  unints f := match L.υ.lookup f, L.ψ.lookup f, L.θs.lookup f with
    | some c, some g, none => some (c, g)
    | _, _, _ => none
  unintsT f := match L.υ.lookup f, L.ψ.lookup f, L.θs.lookup f with
    | some c, some g, some θ => some (θ, c, g)
    | _, _, _ => none
  inl f := match lookup_fun R.funs f with
    | .Ok (.FunDef f0 _ ps b) => if f0 = f then some (ps, b) else none
    | _ => none
  urefs := L.ur
  rfuns f := match L.rf.contains f, L.φ.lookup f, R.sigs.lookup f with
    | true, some g, some (ks, k) => some (g, L.instKinds R f ks k)
    | _, _, _ => none

/-- The uninterpreted functions of the input without type parameters whose results are refined,
of parameters of integers and Booleans, that have codes: their parameters, the result and the
refinement. -/
def Link.refsOf (L : Link) (R : InputRead) : List (Id × List Id × Id × Expr) :=
  L.υ.filterMap fun (f, _) => match R.unintTys.find? (·.1 == f) with
    | some (_, [], .PiType ps (.RefinementType r _ pred)) =>
      if (L.θs.lookup f).isNone &&
          (param_types ps).all (fun T => T matches .IntegerType | .BooleanType) then
        some (f, param_ids ps, r, pred)
      else none
    | _ => none

theorem refsOf_spec {L : Link} {R : InputRead} {f : Id} {xs : List Id} {y : Id} {pred : Expr}
    (h : (L.refsOf R).lookup f = some (xs, y, pred)) :
    ∃ f' ps B, R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps (.RefinementType y B pred)) ∧
      xs = param_ids ps ∧
      (param_types ps).all (fun T => T matches .IntegerType | .BooleanType) = true := by
  have hm := Inox.Lowered.mem_of_lookup h
  simp only [Link.refsOf, List.mem_filterMap] at hm
  obtain ⟨⟨f0, c0⟩, -, he⟩ := hm
  split at he
  · next f1 ps y0 B pred0 hfd =>
    split at he
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp only [Bool.and_eq_true] at hc
      exact ⟨f1, ps, B, hfd, rfl, hc.2⟩
    · cases he
  · cases he

/-- The kind of a variable of the input of the type `T`: that of the values of `T`, and for a
bit-vector its signedness and its width. -/
def varKindOfTy : Ty → LK
  | .BVType s w => .bv s w
  | .CharType => .char
  | .UnitType => .unit
  | T => kindOfTy T

/-- The types of the characters and of the unit type, whose values are lowered to others. -/
def isConvTy : Ty → Bool
  | .CharType | .UnitType => true
  | _ => false

theorem varKindOfTy_plain {T : Ty} (h : isConvTy T = false) : (varKindOfTy T).plain = true := by
  cases T <;> first | rfl | exact kindOfTy_plain _ | simp [isConvTy] at h

/-- A variable of the input of the type `T` of characters or of the unit type is lowered to a
variable of Logos of the type `T'`: bit-vectors of 16 bits for the characters, and the empty
tuple for the unit type. -/
def convEq (D : List Data) (M : List (Ty × Id)) : Ty → Ty → Bool
  | .CharType, .BVType s w => !s && w == 16
  | .UnitType, T => tupTyOk D M (.TupleType []) T
  | _, _ => false

theorem convEq_conv {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : convEq D M T T' = true) : isConvTy T = true := by
  cases T <;> simp_all [convEq, isConvTy]

/-- What a variable of the input of the type `T` is lowered to, where it is matched with the
variable `y` of the query, with its kind: the signed view of `y` for a signed bit-vector. -/
def ctxOf (y : Id) (T : Ty) : Expr × LK :=
  if isSignedTy T then (.BVUnsignedToSigned (.Variable y), varKindOfTy T)
  else (.Variable y, varKindOfTy T)

/-- The variable of the query in what a variable of the input is lowered to. -/
def ctxVar : Expr → Option Id
  | .Variable y => some y
  | .BVUnsignedToSigned (.Variable y) => some y
  | _ => none

theorem ctxVar_ctxOf (y : Id) (T : Ty) : ctxVar (ctxOf y T).1 = some y := by
  unfold ctxOf; split <;> rfl

/-- The sorts of the input whose values, at the type arguments of the instance that is matched,
are integers and values of such sorts. -/
def Link.plainSorts (L : Link) (R : InputRead) : List Id :=
  plainOf R.ctors R.sorts (L.instTargs R) (R.sorts.length + 1)
    (R.sorts.map fun | .Sort s _ _ _ => s)

/-- The plain sorts of the input whose constructors `κ` all matches, and whose fields are of
such sorts. -/
def Link.dataSorts (L : Link) (R : InputRead) : List Id :=
  let ok := fun s => R.ctors.all fun
    | .Constructor c s0 _ => s0 != s || (L.κ.lookup c).isSome
  plainOf R.ctors R.sorts (L.instTargs R) (R.sorts.length + 1) ((L.plainSorts R).filter ok)

/-- The sort `s` of the input is one of the sorts `dataSorts`, which `plainSort` holds of, and
whose constructors `κ` all matches. -/
def Link.dataKind (L : Link) (R : InputRead) (s : Id) : Bool :=
  let S := L.dataSorts R
  S.contains s && S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
  R.ctors.all fun | .Constructor c s0 _ => !S.contains s0 || (L.κ.lookup c).isSome

/-- The sort `s` of the input is not one of `dataSorts` but has fields of function values: its
constructors are those that `κ` matches, and their fields, at the type arguments of the instance
that is matched, are of the types of `plainField` of the sorts of `dataSorts`, as `dataKind`
checks them, or of function values of the code kinds of functions of Logos. -/
def Link.fnSort (L : Link) (R : InputRead) (s : Id) : Bool :=
  let S := L.dataSorts R
  S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
  R.ctors.all (fun | .Constructor c s0 _ => !S.contains s0 || (L.κ.lookup c).isSome) &&
  (match lookup_sort R.sorts s with
    | .Ok (.Sort s' tps _ _) => s' == s && tps.length == (L.instTargs R s).length &&
      tysEqB (erase_all (L.instTargs R s)) (L.instTargs R s)
    | _ => false) &&
  R.ctors.all fun
    | .Constructor c s0 fs => s0 != s || (L.κ.lookup c).isSome &&
      (L.instFields R s fs).all fun
        | .Param f T => plainField S (L.instTargs R) T ||
          isArrow T && (L.fieldKind R (.Param f T) matches .code _) &&
            match L.fieldFnTy R f with
            | some U => tyEq 100 U (L.instArrow R s T)
            | none => false

/-- The sorts of `dataKind`, at the type arguments of the instance that is matched. -/
def Link.dataArg (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : Bool :=
  L.dataKind R s && tysEqB (erase_all Us) (L.instTargs R s)

mutual
/-- The kind of a component of a variable of a type of tuples: the integers, the Booleans and
the reals, the values of a sort that `dk` holds of at its type arguments, and tuples of these. -/
def compKind (dk : Id → List Ty → Bool) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType | .RealType => some .prim
  | .ADTType s Us => if dk s Us then some (.data s) else none
  | .TupleType Ts => (compKinds dk Ts).map .tuple
  | _ => none
/-- `compKind` of each component. -/
def compKinds (dk : Id → List Ty → Bool) : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match compKind dk T, compKinds dk Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

/-- What a variable of the input of the type `T` is lowered to, where it is matched with the
variable `y` of the query: of the kind of the values of its sort for a sort of `dataKind` or of
`fnSort`, and of the kinds of its components for a type of tuples of `compKind`. -/
def Link.ctxD (L : Link) (R : InputRead) (y : Id) (T : Ty) : Expr × LK :=
  match T with
  | .ADTType s Us =>
    if (L.dataKind R s || L.fnSort R s) && tysEqB (erase_all Us) (L.instTargs R s) then
      (.Variable y, .data s)
    else ctxOf y T
  | .TupleType Ts => match compKinds (L.dataArg R) Ts with
    | some ks => (.Variable y, .tuple ks)
    | none => ctxOf y T
  | _ => ctxOf y T

theorem ctxVar_ctxD (L : Link) (R : InputRead) (y : Id) (T : Ty) :
    ctxVar (L.ctxD R y T).1 = some y := by
  unfold Link.ctxD; split
  · split
    · rfl
    · exact ctxVar_ctxOf _ _
  · split
    · rfl
    · exact ctxVar_ctxOf _ _
  · exact ctxVar_ctxOf _ _

theorem ctxD_cases (L : Link) (R : InputRead) (y : Id) (T : Ty) :
    L.ctxD R y T = ctxOf y T ∨
      (∃ s Us, T = .ADTType s Us ∧ (L.dataKind R s || L.fnSort R s) = true ∧
        tysEqB (erase_all Us) (L.instTargs R s) = true ∧
        L.ctxD R y T = (.Variable y, .data s)) ∨
      ∃ Ts ks, T = .TupleType Ts ∧ compKinds (L.dataArg R) Ts = some ks ∧
        L.ctxD R y T = (.Variable y, .tuple ks) := by
  unfold Link.ctxD; split
  · split
    · next h =>
      simp only [Bool.and_eq_true] at h
      exact .inr (.inl ⟨_, _, rfl, h.1, h.2, rfl⟩)
    · exact .inl rfl
  · split
    · next ks h => exact .inr (.inr ⟨_, _, rfl, h, rfl⟩)
    · exact .inl rfl
  · exact .inl rfl

/-- The datatypes whose values are elements of the sets and the maps of the variables of the input
that are read at their kinds: those of `dataKind` without type parameters whose equality the
lowering keeps (`eqList`), and that `μ` matches with a datatype of Logos. -/
def Link.elemData (L : Link) (R : InputRead) (s : Id) : Bool :=
  L.dataKind R s && (L.instTargs R s).isEmpty && (L.eqList R).contains s &&
    fieldTyOk L.μ (.ADTType s []) (.ADTType (lowData L.μ s) [])

theorem elemData_spec {L : Link} {R : InputRead} {s : Id} (h : L.elemData R s = true) :
    (L.dataKind R s = true ∧ L.instTargs R s = []) ∧ (L.sig R).eqSorts s = true ∧
      fieldTyOk L.μ (.ADTType s []) (.ADTType (lowData L.μ s) []) = true := by
  simp only [Link.elemData, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The variables of the input that are matched, with their kinds. -/
def Link.ctx (L : Link) (R : InputRead) : Id → Option (Expr × LK) := fun x =>
  match L.ρ.lookup x, R.vars.lookup x with
  | some y, some T =>
    if isFunTy T then (L.ψ.lookup x).map fun g => (.Variable y, .code g) else
      match smKind L.τ (L.elemData R) T with
      | some k => some (.Variable y, k)
      | none => match wrapTy L.τ T with
        | some c => some (.Variable y, .wrap c)
        | none => some (L.ctxD R y T)
  | _, _ => none

/-- The results of the type `U` of function values are lowered to those of the type `T'` of
Logos: they are the integers or the Booleans, or the wrappers of a type parameter, or values of
a sort without type parameters that `M` matches with the datatype `T'`. -/
def resOk (D : List Data) (M : List (Ty × Id)) (τ : List (Id × Id)) (U T' : Ty) : Bool :=
  match wrapTy τ U with
  | some c => match T' with
    | .ADTType d [] => wrapOk D c d
    | _ => false
  | none => tyEq 100 T' U && (U matches .IntegerType || U matches .BooleanType) ||
    (U matches .ADTType _ []) && fieldTyOk M U T'

theorem baseTy_of_resOk {D : List Data} {M : List (Ty × Id)} {τ : List (Id × Id)} {U T' : Ty}
    (h : resOk D M τ U T' = true) : baseTy U = U := by
  unfold resOk at h
  cases U <;> simp_all [wrapTy, baseTy]

/-- The variable of the input that is matched with the variable `y` of the query. -/
def Link.pre (L : Link) (y : Id) : Option Id := (L.ρ.find? (·.2 == y)).map (·.1)

/-- The applications of the variable `x` of the input call the function `g` of Logos: `x` is of
the type of function values of `g`, and `g` is a function that no equation defines and that
the lowering doesn't call otherwise, whose parameters are the code of the function value, an
integer, and its arguments, and whose result is of the type of the result of the function value.
The arguments are integers or values of sorts whose values are integers and values of such sorts,
and so are the parameters of `g` after the first, with Booleans also, so that values of them
that are the same SMT values are the same. -/
def appCheck (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunTy T && tyEq 100 T T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) &&
    match T with
    | .FunctionType Ts U =>
      let S := L.plainSorts R
      let SD := plainDatas (dataOf r)
      S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
      Ts.all (fun T => plainField S (L.instTargs R) T || (wrapTy L.τ T).isSome ||
        T matches .BooleanType) &&
      SD.all (plainData (dataOf r) SD) &&
      (freeSigs r).any fun s => s.name == g &&
        (match L.resCode g with
          | some _ => (s.ret matches .IntegerType)
          | none => resOk (dataOf r) L.μ L.τ U s.ret) &&
        match s.params.map Prod.snd with
        | .IntegerType :: Ts' => Ts'.all (plainQField SD)
        | _ => false
    | _ => false
  | _, _ => false

/-- The applications of the results of the applications of the curried function value `x` call
the function `g` of Logos: the results are of the type of function values of `g`, and `g` is
a function that no equation defines and that the lowering doesn't call otherwise, whose
parameters are the code of the function value, an integer, and its arguments, and whose result
is of the type of the result of the function value, as `appCheck` checks. -/
def rappCheck (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T@(.FunctionType _ (.FunctionType Ts U)), some T' => isCurried T &&
    tyEq 100 (.FunctionType Ts U) T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) && L.ψ.all (·.2 != g) &&
    let S := L.plainSorts R
    let SD := plainDatas (dataOf r)
    S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
    SD.all (plainData (dataOf r) SD) &&
    (freeSigs r).any fun s => s.name == g && resOk (dataOf r) L.μ L.τ U s.ret &&
      match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts'.all (plainQField SD)
      | _ => false
  | _, _ => false

/-! ## Values of datatypes of the query, and the values of the input they lower -/

/-- The constructor of the input that `κ` matches with the constructor `c'` of Logos. -/
def Link.ctorPre (L : Link) (c' : Id) : Option Id := (L.κ.find? (·.2 == c')).map (·.1)

mutual
/-- The value of the input that is lowered to the value `v` of the query: its constructors are
those that `κ` matches with those of `v`, of the type arguments that `A` gives of them. -/
def upV (L : Link) (A : Id → List Ty) : Value → Value
  | .ADTV c' _ vs => .ADTV ((L.ctorPre c').getD c') (erase_all (A c')) (upVs L A vs)
  | v => v
/-- `upV` of each value. -/
def upVs (L : Link) (A : Id → List Ty) : List Value → List Value
  | [] => []
  | v :: vs => upV L A v :: upVs L A vs
end

mutual
/-- The type of a field of a sort of the input that is matched with a sort of Logos, of which the
type parameters are not yet the type arguments: the integers, the Booleans, a type parameter,
refinements of the integers or the Booleans, and sorts of such type arguments. -/
def instTy : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ => true
  | .ADTType _ Ts => instTys Ts
  | .RefinementType _ T _ => intOrBool T
  | _ => false
/-- `instTy` of each type. -/
def instTys : List Ty → Bool
  | [] => true
  | T :: Ts => instTy T && instTys Ts
end

/-- The type `T` of a field of the input, of which the type parameters are the type arguments, and
the type `T'` of the field of Logos it is matched with: both the integers or the Booleans, a sort
of type arguments and a sort that `M` matches, or refinements of the integers or the Booleans by
the same predicate on the value alone. -/
def fieldPair (M : List (Id × List Ty × Id)) : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | .ADTType s Ts, .ADTType s' [] =>
    M.any fun (a, Us, b) => a == s && tyEq 100 (.ADTType s Ts) (.ADTType a Us) && b == s'
  | .RefinementType y T p, .RefinementType y' T' p' =>
    y == y' && Inox.Lowered.exprEq 100 p p' && Inox.Input.pureExprCheck y p &&
      (T matches .IntegerType || T matches .BooleanType) && fieldPair M T T'
  | _, _ => false

/-- The type arguments of the value of the input that is lowered to a value of the constructor
`c'` of Logos: those of the first sort of the input that `μ` matches with a datatype of Logos, of
the constructor that `κ` matches with `c'`. -/
def Link.targs (L : Link) (R : InputRead) (c' : Id) : List Ty :=
  match L.ctorPre c' with
  | some c => match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s _) => match L.sortPairs.find? (·.1 == s) with
      | some (_, Ts, _) => Ts
      | none => []
    | _ => []
  | none => []

/-- The constructors of the datatype `s'` of the program `P` of Logos are the constructor `c`, of a
single integer field. -/
def wrapCtorsOk (P : Program) (c s' : Id) : Bool :=
  (Inox.Simplified.ctorsOf P).all fun
    | .Constructor c1 s1 fs => s1 != s' || (c1 == c && fs matches [.Param _ .IntegerType])

/-- The datatypes of the wrappers of the type parameters of the input have only these wrappers
as constructors. -/
def wrapLinkCheck (L : Link) (P : Program) : Bool :=
  L.τ.all fun (a, c) => match L.τs.lookup a with
    | some s' => wrapCtorsOk P c s'
    | none => true

/-- The sorts of the input that `M` matches with sorts of the program `P` of Logos, at type
arguments of `argTys`, have as many type parameters and no invariants, those of `P` have no type
parameters, and each constructor of a sort of `P` is matched by `κ` with a constructor of the
sort of the input, of these type arguments (`targs`), with fields of the types that `fieldPair`
matches with theirs once the type parameters are the type arguments. -/
def dataLinkCheck (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    Bool :=
  M.all fun (s, Ts, s') =>
    argTys Ts &&
    (match lookup_sort (Inox.Simplified.sortsOf P) s' with
      | .Ok (.Sort s0 tps _ _) => s0 == s' && tps.isEmpty
      | _ => false) &&
    match lookup_sort R.sorts s with
    | .Ok (.Sort s0 tps none _) => s0 == s && tps.length == Ts.length &&
      (Inox.Simplified.ctorsOf P).all fun
        | .Constructor c'' s2 fs' => s2 != s' || match L.ctorPre c'' with
          | some c => L.κ.lookup c == some c'' &&
            tyEq 100 (.ADTType s (L.targs R c'')) (.ADTType s Ts) &&
            match lookup_ctor R.ctors c with
            | .Ok (.Constructor c0 s0 fs) => c0 == c && s0 == s && fs.length == fs'.length &&
              (fs.zip fs').all fun
                | (.Param _ T, .Param _ T') =>
                  instTy T && fieldPair M (Inox.Simplified.substTy (tps.zip Ts) T) T'
            | _ => false
          | none => false
    | _ => false

theorem argTy_erase_nfn : ∀ {V : Ty}, argTy V = true → isArrow (erase V) = false
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType _ _, _ => by simp [erase_adt, isArrow]
  | .RefinementType _ T _, h => by
    rw [erase_refinement]
    cases T <;> simp_all [argTy, intOrBool, erase, isArrow]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [argTy] at h

theorem erase_all_mem : ∀ {Vs : List Ty} {U : Ty}, U ∈ erase_all Vs → ∃ V ∈ Vs, U = erase V
  | [], _, h => by simp [erase_all] at h
  | V :: Vs, U, h => by
    rw [erase_all] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨V, by simp, rfl⟩
    · obtain ⟨W, hW, rfl⟩ := erase_all_mem h
      exact ⟨W, by simp [hW], rfl⟩

theorem argTys_mem : ∀ {Vs : List Ty} {V : Ty}, argTys Vs = true → V ∈ Vs → argTy V = true
  | [], _, _, h => by simp at h
  | W :: Vs, V, h, hm => by
    simp only [argTys, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact argTys_mem h.2 hm

theorem sortTargs_argTys (L : Link) (s : Id) : argTys (L.sortTargs s) = true := by
  unfold Link.sortTargs
  split
  · next a Ts b hf =>
    have hm := List.mem_of_find?_eq_some hf
    unfold Link.sortPairs at hm
    obtain ⟨⟨T, s'⟩, _, he⟩ := List.mem_filterMap.mp hm
    split at he
    · split at he
      · next h => cases he; exact h
      · cases he
    · cases he
  · rfl

theorem lookup_zip_mem' : ∀ {tps : List Id} {Us : List Ty} {a : Id} {U : Ty},
    (tps.zip Us).lookup a = some U → U ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b :: tps, V :: Us, a, U, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (lookup_zip_mem' h)

theorem instTy_of_zip {X : Ty → Ty → Bool} : ∀ {fs fs' : List Param}, fs.length = fs'.length →
    ((fs.zip fs').all fun
      | (.Param _ T, .Param _ T') => instTy T && X T T') = true →
    ∀ f T, Param.Param f T ∈ fs → instTy T = true
  | [], _, _, _, f, T, hm => by simp at hm
  | .Param g U :: fs, .Param _ _ :: fs', hl, h, f, T, hm => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1.1
    · exact instTy_of_zip (by simpa using hl) h.2 f T hm
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- The fields of types of `instTy`, where the type parameters are types other than of function
values, have no function types. -/
theorem subst_nfn {tps : List Id} {Us : List Ty} (hU : ∀ U ∈ Us, isArrow U = false) :
    ∀ {fs : List Param}, (∀ f T, Param.Param f T ∈ fs → instTy T = true) →
      noFnParams (Inox.Simplified.substParams (tps.zip Us) fs)
  | [], _ => by intro f T hm; simp [Inox.Simplified.substParams] at hm
  | .Param g T0 :: fs, hfs => by
    intro f T hm
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · have hi := hfs f T0 (by simp)
      cases T0 with
      | TypeParameter a =>
        simp only [Inox.Simplified.substTy]
        cases hl : (tps.zip Us).lookup a with
        | none => rfl
        | some U => exact hU U (lookup_zip_mem' hl)
      | _ => first | rfl | simp [instTy] at hi
    · exact subst_nfn hU (fun f T h => hfs f T (by simp [h])) f T hm

theorem instTargs_nfn (L : Link) (s : Id) :
    ∀ U ∈ erase_all (L.sortTargs s), isArrow U = false := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := erase_all_mem hU
  exact argTy_erase_nfn (argTys_mem (sortTargs_argTys L s) hV)

section Up
variable {O : Oracle} {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)}
  {C : Codes} {Cd : Id → Value → Prop}

theorem upV_prim {A : Id → List Ty} {v : Value} (h : IsPrim v = true) : upV L A v = v := by
  cases v <;> simp_all [IsPrim, upV]

theorem fieldPair_adt {s : Id} {Ts : List Ty} {T' : Ty}
    (h : fieldPair M (.ADTType s Ts) T' = true) : ∃ s', T' = .ADTType s' [] ∧ (s, Ts, s') ∈ M := by
  cases T' with
  | ADTType s' args =>
    cases args with
    | nil =>
      simp only [fieldPair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨a, Us, b⟩, hm, ⟨rfl, he⟩, rfl⟩ := h
      have := Inox.Lowered.tyEq_eq _ _ _ he
      simp only [Ty.ADTType.injEq] at this
      obtain ⟨-, rfl⟩ := this
      exact ⟨_, rfl, hm⟩
    | cons _ _ => simp [fieldPair] at h
  | _ => simp [fieldPair] at h

mutual
theorem resolve_argTy (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {T : Ty}, argTy T = true → O.resolve tenv T = T
  | .IntegerType, _ | .BooleanType, _ => by rw [hO.resolve]
  | .ADTType s Ts, h => by
    rw [hO.resolve]
    simp only [argTy] at h
    simp only [resolve_argTys hO tenv h]
  | .RefinementType x T p, h => by
    rw [hO.resolve]
    simp only [argTy] at h
    cases T <;> simp [intOrBool] at h <;> simp [hO.resolve]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [argTy] at h
theorem resolve_argTys (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, argTys Ts = true → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    simp only [argTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [resolve_argTy hO tenv h.1, resolve_argTys hO tenv h.2]
end

theorem lookup_bind (hO : O.Sound) (tenv : List TypeBinding) (a : Id) :
    ∀ (tps : List Id) (args : List Ty),
      (match lookup_type (bind_types tps args tenv) a with
        | some (.TypeBinding _ u uenv) => O.resolve uenv u
        | none => .TypeParameter a) =
      ((tps.zip (O.resolve_all tenv args)).lookup a).getD (.TypeParameter a)
  | [], _ => by simp [bind_types, lookup_type]
  | _ :: _, [] => by simp [bind_types, lookup_type, hO.resolve_all]
  | x :: xs, t :: ts => by
    rw [hO.resolve_all]
    simp only [bind_types, lookup_type, List.zip_cons_cons, List.lookup]
    by_cases hx : a = x
    · subst hx
      simp
    · have : (a == x) = false := by simpa using hx
      simp only [hx, ↓reduceDIte, this]
      exact lookup_bind hO tenv a xs ts

mutual
/-- A type of a field, in the environment that binds the type parameters `tps` to `args`, resolves
to the type where they are the types that `args` resolve to. -/
theorem resolve_inst (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ {T : Ty}, instTy T = true →
      O.resolve (bind_types tps args tenv) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T
  | .IntegerType, _ | .BooleanType, _ => by rw [hO.resolve]; rfl
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    exact lookup_bind hO tenv a tps args
  | .ADTType s Ts, h => by
    rw [hO.resolve]
    simp only [instTy] at h
    simp only [Inox.Simplified.substTy, resolve_insts hO tps args tenv h]
  | .RefinementType x T p, h => by
    rw [hO.resolve]
    simp only [instTy] at h
    cases T <;> simp [intOrBool] at h <;> simp [hO.resolve, Inox.Simplified.substTy]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [instTy] at h
theorem resolve_insts (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, instTys Ts = true →
      O.resolve_all (bind_types tps args tenv) Ts =
        Inox.Simplified.substTys (tps.zip (O.resolve_all tenv args)) Ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | T :: Ts, h => by
    simp only [instTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [resolve_inst hO tps args tenv h.1, resolve_insts hO tps args tenv h.2]
    rfl
end

theorem lookup_type_size2 : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
      sizeOf u + sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_type_size2 h
      simp only [List.cons.sizeOf_spec] at *
      omega

/-- The kind of a field, of its type resolved in `tenv`. -/
def fieldKindIn (O : Oracle) (tenv : List TypeBinding) : Param → LK
  | .Param _ T => fieldKindOfTy (O.resolve tenv T)

theorem fieldKindOfTy_erase : ∀ U : Ty, fieldKindOfTy (erase U) = fieldKindOfTy U
  | .RefinementType x u p => by
    simp only [erase_refinement, fieldKindOfTy]
    exact fieldKindOfTy_erase u
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .TypeParameter _ | .ADTType _ _ => rfl

theorem lookup_zip_erase : ∀ (tps : List Id) (Ts : List Ty) (a : Id),
    (tps.zip (erase_all Ts)).lookup a = ((tps.zip Ts).lookup a).map erase
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: tps, T :: Ts, a => by
    simp only [erase_all_cons, List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_zip_erase tps Ts a

theorem fieldKindOfTy_subst_erase (tps : List Id) (Ts : List Ty) (T : Ty) :
    fieldKindOfTy (Inox.Simplified.substTy (tps.zip (erase_all Ts)) T) =
      fieldKindOfTy (Inox.Simplified.substTy (tps.zip Ts) T) := by
  cases T <;> simp only [Inox.Simplified.substTy, fieldKindOfTy]
  next a =>
    rw [lookup_zip_erase]
    cases (tps.zip Ts).lookup a <;> simp [fieldKindOfTy_erase]

/-- The kinds of the fields `fs`, of types of `instTy`, in the environment that binds the type
parameters `tps` to `args`, are those of the fields at the type arguments that `args` resolve to,
without their refinements. -/
theorem fieldKinds_inst (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding)
    {X : Ty → Ty → Bool} :
    ∀ (fs fs' : List Param), fs.length = fs'.length →
      ((fs.zip fs').all fun
        | (.Param _ T, .Param _ T') => instTy T && X T T') = true →
      fs.map (fieldKindIn O (bind_types tps args tenv)) =
        (Inox.Simplified.substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
          fieldKindOf
  | [], _, _, _ => rfl
  | .Param f T :: fs, .Param _ _ :: fs', hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, Inox.Simplified.substParams, fieldKindIn, fieldKindOf,
      resolve_inst hO tps args tenv h.1.1, fieldKindOfTy_subst_erase]
    rw [fieldKinds_inst hO tps args tenv fs fs' (by simpa using hl) h.2]
  | _ :: _, [], hl, _ => by simp at hl

/-- The induction hypothesis of `up_field`: values of the query of smaller sizes of a sort that
`M` matches are lowered from their `upV`, of the sort of the input at the type arguments. -/
def UpIH (O : Oracle) (R : InputRead) (L : Link) (M : List (Id × List Ty × Id))
    (C : Codes) (Cd : Id → Value → Prop) (Q : Program) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ s Ts s' E E' args, (s, Ts, s') ∈ M →
    O.resolve_all (env_types E) args = Ts → O.has_type Q E' v (.ADTType s' []) = true →
      O.has_type R.program E (upV L (L.targs R) v) (.ADTType s args) = true ∧
      VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
      Has (L.sig R).kinds Cd (fieldKindOfTy (.ADTType s args)) (upV L (L.targs R) v)

theorem up_field (hO : O.Sound) {Q : Program} {n : Nat} (ih : UpIH O R L M C Cd Q n) :
    ∀ (m : Nat) (T T' : Ty) (v : Value) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
      sizeOf v < n → fieldPair M (O.resolve (env_types E) T) T' = true →
      O.has_type Q E' v T' = true →
        O.has_type R.program E (upV L (L.targs R) v) T = true ∧
          VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
          Has (L.sig R).kinds Cd (fieldKindOfTy (O.resolve (env_types E) T)) (upV L (L.targs R) v)
  | 0, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, T', v, E, E', hm, hsz, hp, h => by
    rw [hO.resolve] at hp
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldPair] at hp
      rw [hO.has_type] at h
      cases v <;> simp at h
      exact ⟨by rw [hO.has_type]; rfl, .prim rfl, by rw [hO.resolve]; exact .int _⟩
    | BooleanType =>
      cases T' <;> simp [fieldPair] at hp
      rw [hO.has_type] at h
      cases v <;> simp at h
      exact ⟨by rw [hO.has_type]; rfl, .prim rfl, by rw [hO.resolve]; exact .prim rfl⟩
    | TypeParameter a =>
      simp only at hp
      split at hp
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        obtain ⟨h1, h2, h3⟩ := up_field hO ih m u T' v (.Env uenv []) E'
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) hsz hp h
        refine ⟨?_, h2, by rw [hO.resolve]; simp only [hl]; exact h3⟩
        rw [hO.has_type]
        simp only [hl]
        exact h1
      · cases T' <;> simp [fieldPair] at hp
    | ADTType s args =>
      simp only at hp
      obtain ⟨s', rfl, hmem⟩ := fieldPair_adt hp
      obtain ⟨a, c, d⟩ := ih v hsz s _ s' E E' args hmem rfl h
      exact ⟨a, c, by rw [hO.resolve]; simpa only [fieldKindOfTy] using d⟩
    | RefinementType y U p =>
      simp only at hp
      cases T' with
      | RefinementType y' T'' p' =>
        simp only [fieldPair, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hp
        obtain ⟨⟨⟨⟨rfl, he⟩, hpure⟩, hU⟩, hp⟩ := hp
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        rw [hO.has_type] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨a, c, d⟩ := up_field hO ih m U T'' v E E'
          (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hp h1
        have hprim : IsPrim v = true := by
          have key : ∀ U0 T0,
              ((U0 matches .IntegerType) = true ∨ (U0 matches .BooleanType) = true) →
              fieldPair M U0 T0 = true → T0 = .IntegerType ∨ T0 = .BooleanType := by
            intro U0 T0 hU hp
            cases U0 <;> cases T0 <;> simp_all [fieldPair]
          rw [hO.has_type] at h1
          rcases key _ _ hU hp with rfl | rfl <;> cases v <;> simp_all [IsPrim]
        rw [upV_prim hprim] at a c d ⊢
        refine ⟨?_, c, by rw [hO.resolve, fieldKindOfTy]; exact d⟩
        rw [hO.has_type]
        simp only [a, Bool.true_and]
        rw [hO.holds] at h2 ⊢
        simp only [decide_eq_true_eq] at h2 ⊢
        obtain ⟨fuel, hf⟩ := h2
        refine ⟨fuel, ?_⟩
        cases E with
        | Env t vs =>
        cases E' with
        | Env t' vs' =>
        simp only [env_bind] at hf ⊢
        rw [Inox.Typing.eval_pure (Q' := Q) (Inox.Input.pureExprCheck_sound hpure) fuel t t' vs vs']
        exact hf
      | _ => simp [fieldPair] at hp
    | _ => cases T' <;> simp [fieldPair] at hp

theorem up_fields (hO : O.Sound) {Q : Program} {n : Nat} (ih : UpIH O R L M C Cd Q n) :
    ∀ (fs fs' : List Param) (vs : List Value) (E E' : Env), (∀ v ∈ vs, sizeOf v < n) →
      fs.length = fs'.length →
      ((fs.zip fs').all fun
        | (.Param _ T, .Param _ T') => fieldPair M (O.resolve (env_types E) T) T') = true →
      O.params_have_types Q E' vs fs' = true →
        O.params_have_types R.program E (upVs L (L.targs R) vs) fs = true ∧
        VRs (fun c => L.κ.lookup c) C (upVs L (L.targs R) vs) vs ∧
        Has (L.sig R).kinds Cd (.tuple (fs.map (fieldKindIn O (env_types E))))
          (.TupleV (upVs L (L.targs R) vs))
  | [], [], [], _, _, _, _, _, _ => by
    refine ⟨?_, .nil, .tupleNil⟩
    simp only [upVs]
    rw [hO.params_have_types]
  | [], [], _ :: _, _, _, _, _, _, h => by rw [hO.params_have_types] at h; simp at h
  | .Param f T :: fs, .Param f' T' :: fs', v :: vs, E, E', hsz, hl, hp, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hp
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, c, d⟩ := up_field hO ih (sizeOf (env_types E) + sizeOf T + 1) T T' v E E'
      (by omega) (hsz v (by simp)) hp.1 h.1
    obtain ⟨a', c', d'⟩ := up_fields hO ih fs fs' vs (env_bind E f (upV L (L.targs R) v))
      (env_bind E' f' v) (fun w hw => hsz w (by simp [hw])) (by simpa using hl)
      (by simpa only [Inox.Simplified.env_types_bind] using hp.2) h.2
    rw [Inox.Simplified.env_types_bind] at d'
    refine ⟨?_, .cons c c', .tupleCons d d'⟩
    simp only [upVs]
    rw [hO.params_have_types]
    simp [a, a']
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, _, h => by
    rw [hO.params_have_types] at h; simp at h
  | [], _ :: _, _, _, _, _, hl, _, _ | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl

/-- A value of the datatype `s'` whose only constructor is `c`, of an integer field, wraps an
integer. -/
theorem wrap_typed {O : Oracle} (hO : O.Sound) {Q : Program} {c s' : Id}
    (hc : wrapCtorsOk Q c s' = true) {E : Env} {v : Value}
    (h : O.has_type Q E v (.ADTType s' []) = true) : ∃ i, v = .ADTV c [] [.IntV i] := by
  cases Q with
  | Program fns cs ss is eqs ft =>
  rw [hO.has_type] at h
  cases v with
  | ADTV c'' tps vs =>
    simp only at h
    split at h
    · next c1 s2 fields' hlc =>
      split at h
      · next s3 tparams inv eq hls =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
        obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
        cases hk
        have hcc := List.all_eq_true.mp hc _ hmem
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hcc
        obtain ⟨rfl, hfs⟩ := hcc
        split at hfs
        · rw [hO.params_have_types] at hpv
          cases vs with
          | nil => simp at hpv
          | cons w ws =>
            cases ws with
            | cons _ _ =>
              simp only [Bool.and_eq_true] at hpv
              have h2 := hpv.2
              rw [hO.params_have_types] at h2
              simp at h2
            | nil =>
              simp only [Bool.and_eq_true] at hpv
              have hw := hpv.1
              rw [hO.has_type] at hw
              cases w <;> simp at hw
              next i => exact ⟨i, by simp [hO.resolve_all]⟩
        · cases hfs
      · cases h
    · cases h
  | _ => simp at h

/-- A value of a sort of the program of Logos that its program types is lowered from its `upV`,
which is of the sort of the input that `M` matches with it, at type arguments that resolve to
those that `M` gives. -/
theorem up_typed (hO : O.Sound) {Q : Program} (hM : dataLinkCheck R L Q M = true) :
    ∀ n, UpIH O R L M C Cd Q n
  | 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, s, Ts, s', E, E', args, hm, hres, h => by
    have hc := List.all_eq_true.mp hM _ hm
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨-, hsQ⟩, hsI⟩ := hc
    cases Q with
    | Program fns cs ss is eqs ft =>
    rw [hO.has_type] at h
    cases v with
    | ADTV c'' tps' vs =>
      simp only at h
      split at h
      · next c1 s2 fields' hlc =>
        split at h
        · next s3 tparams inv eq hls =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
          simp only [Inox.Simplified.sortsOf, hls, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at hsQ
          obtain ⟨-, rfl⟩ := hsQ
          obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
          cases hk
          split at hsI
          · next s4 tps4 eq4 hls4 =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsI
            obtain ⟨⟨rfl, hlen⟩, hcs⟩ := hsI
            have hcc := hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · next c hpre =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              obtain ⟨⟨hκ, hA⟩, hcc⟩ := hcc
              have hA' := Inox.Lowered.tyEq_eq _ _ _ hA
              simp only [Ty.ADTType.injEq, true_and] at hA'
              split at hcc
              · next c0 s0 fs hlc0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, hfs⟩ := hcc
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                have hfs' : ((fs.zip fields').all fun
                    | (.Param _ T, .Param _ T') =>
                      fieldPair M (O.resolve (env_types
                        (.Env (bind_types tps4 args (env_types E)) [])) T) T') = true := by
                  rw [List.all_eq_true]
                  intro p hp
                  have := List.all_eq_true.mp hfs p hp
                  obtain ⟨⟨_, T⟩, ⟨_, T'⟩⟩ := p
                  simp only [Bool.and_eq_true] at this ⊢
                  show fieldPair M (O.resolve (bind_types tps4 args (env_types E)) T) T' = true
                  rw [resolve_inst hO tps4 args (env_types E) this.1, hres]
                  exact this.2
                obtain ⟨a, c, d⟩ := up_fields hO (Q := .Program fns cs ss is eqs ft)
                  (up_typed hO hM n) fs fields' vs
                  (.Env (bind_types tps4 args (env_types E)) []) (.Env [] [])
                  hvs (by simpa using hl) hfs'
                  (by simpa [bind_types] using hpv)
                simp only [upV, hpre, Option.getD_some]
                refine ⟨?_, .adt hκ c, ?_⟩
                · rw [hO.has_type]
                  simp only [InputRead.program] at a
                  simp [InputRead.program, hlc0, hls4, hA', hres, a]
                · have hT : L.sortTargs s0 = Ts := by
                    rw [← hA']
                    simp [Link.targs, Link.sortTargs, hpre, hlc0]
                  have hK : (L.sig R).kinds c0 = some (s0, erase_all Ts,
                      (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs).map
                        fieldKindOf) := by
                    have hn : noFnParams
                        (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs) :=
                      subst_nfn (by rw [← hT]; exact instTargs_nfn L s0)
                        (instTy_of_zip (by simpa using hl) hfs)
                    simp only [Link.sig, hκ, hlc0, Link.instTargs, Link.instFields, hls4, hT]
                    rw [← fieldKinds_nfn L R hn]
                    cases tps4 with
                    | nil =>
                      cases Ts with
                      | nil => rfl
                      | cons => simp at hlen
                    | cons => rfl
                  rw [show env_types (Env.Env (bind_types tps4 args (env_types E)) []) =
                      bind_types tps4 args (env_types E) from rfl,
                    fieldKinds_inst hO tps4 args (env_types E) fs fields' (by simpa using hl) hfs,
                    hres] at d
                  rw [hA']
                  exact .data hK d
              · cases hcc
            · cases hcc
          · cases hsI
        · cases h
      · cases h
    | _ => simp at h
end Up

/-! ## Witnesses of existentials -/

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness: the integers or the Booleans. -/
def witKind : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .prim
  | _ => none

/-- The kind of the values of a parameter of a quantifier that a variable of the query may
witness, which is of the value that the witness is lowered to: the integers, the Booleans, or any
values, those of a sort of closed type arguments. -/
def ewitKind : Ty → Option LK
  | .ADTType _ tps => if closedTys tps then some .any else none
  | T => witKind T

theorem ewitKind_of {T : Ty} {k : LK} (h : witKind T = some k) : ewitKind T = some k := by
  unfold ewitKind
  split
  · simp [witKind] at h
  · exact h

/-- The variable of the query that `ω` matches with the parameter `x` of the type `T`, where it
may witness it, with its kind: that of the type that `T` refines, if it is a refinement. -/
def witVar (ω : List (Id × Id)) (x : Id) (T : Ty) : Option (Id × LK) :=
  match ω.lookup x, ewitKind (baseTy T) with
  | some y, some k => some (y, k)
  | _, _ => none

/-- `Γ` under the parameters `ps` of a quantifier: each is the variable of the query that
witnesses it, or isn't lowered. -/
def wctx (Γ : Id → Option (Expr × LK)) (ω : List (Id × Id)) :
    List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (wctx Γ ω ps) x ((witVar ω x T).map fun (y, k) => (.Variable y, k))

/-- The variables of the query that witness the parameters `ps`, with the values `vs`. -/
def named (ω : List (Id × Id)) : List Param → List Value → List (Id × Value)
  | .Param x T :: ps, v :: vs =>
    ((witVar ω x T).map fun (y, _) => (y, v)).toList ++ named ω ps vs
  | _, _ => []

/-- The variables of the query that witness the parameters `ps`, with their types. -/
def keysOf (ω : List (Id × Id)) : List Param → List (Id × Ty)
  | .Param x T :: ps => ((witVar ω x T).map fun (y, _) => (y, baseTy T)).toList ++ keysOf ω ps
  | [] => []

/-- All the variables of the query that `ω` matches with `x`, the first of which is the one of
`ω.lookup`. -/
def lookAll (x : Id) : List (Id × Id) → List Id
  | [] => []
  | (a, b) :: ω => match x == a with
    | true => b :: lookAll x ω
    | false => lookAll x ω

theorem lookAll_head (x : Id) : ∀ ω : List (Id × Id), (lookAll x ω).head? = ω.lookup x
  | [] => rfl
  | (a, b) :: ω => by
    simp only [lookAll, List.lookup]
    split <;> simp [*, lookAll_head x ω]

/-- The variables of the query after the first that `ω` matches with the one parameter of a
quantifier, with its value `v`: where the body of the quantifier is a conjunction that the
generator splits, a variable witnesses the parameter in each conjunct, and all are of the value
of the one witness of the quantifier. -/
def more (ω : List (Id × Id)) : List Param → List Value → List (Id × Value)
  | [.Param x T], [v] => match witKind (baseTy T) with
    | some _ => (lookAll x ω).tail.map fun y => (y, v)
    | none => []
  | _, _ => []

/-- The variables of `more`, with their types. -/
def moreKeys (ω : List (Id × Id)) : List Param → List (Id × Ty)
  | [.Param x T] => match witKind (baseTy T) with
    | some _ => (lookAll x ω).tail.map fun y => (y, baseTy T)
    | none => []
  | _ => []

/-- The environment `env` where the parameters `ps` are of the values `vs`. -/
def extEnv (env : Env) (ps : List Param) (vs : List Value) : Env :=
  match env, bind_all (param_ids ps) vs with
  | .Env tys vars, .Ok bs => .Env tys (append_env bs vars)
  | e, _ => e

open Classical in
/-- Values of the parameters `ps` that make `body` false, with the least fuel where some do. -/
noncomputable def witness (O : Oracle) (P : Program) (env : Env) (ps : List Param)
    (body : Expr) : List Value :=
  if h : ∃ n : Nat, ∃ vs, O.params_have_types P env vs ps = true ∧
      finstance noGraph O P n env ps vs body = .Ok (.BoolV false) then
    Classical.choose (Nat.find_spec h)
  else []

/-- The variables of the query that witness the parameters of the quantifiers of `e`, with
their values: those of `e`, a quantifier, and those of its body, where it is false, under
double negations. -/
noncomputable def wits (O : Oracle) (P : Program) (ω : List (Id × Id)) :
    Env → Expr → List (Id × Value)
  | env, .Forall ps body =>
    named ω ps (witness O P env ps body) ++ (more ω ps (witness O P env ps body) ++
      wits O P ω (extEnv env ps (witness O P env ps body)) body)
  | env, .Not (.Not e) => wits O P ω env e
  | _, _ => []

/-- The variables of the query that witness the parameters of the quantifiers of `e`, with
their types. -/
def witKeys (ω : List (Id × Id)) : Expr → List (Id × Ty)
  | .Forall ps body => keysOf ω ps ++ (moreKeys ω ps ++ witKeys ω body)
  | .Not (.Not e) => witKeys ω e
  | _ => []

open Classical in
/-- The values of the arguments `es`, where they have some with some fuel. -/
noncomputable def argVals (O : Oracle) (P : Program) (env : Env) (es : List Expr) : List Value :=
  if h : ∃ n : Nat, ∃ vs, feval noGraph O P n env (.Tuple es) = .Ok (.TupleV vs) then
    Classical.choose (Classical.choose_spec h)
  else []

/-- `wits`, where a call of a function of `P` is its body, where its parameters are the values of
its arguments. -/
noncomputable def witsC (O : Oracle) (P : Program) (ω : List (Id × Id)) (env : Env) :
    Expr → List (Id × Value)
  | .FunctionInvocation f tps es => match P with
    | .Program fns _ _ _ _ _ => match lookup_fun fns f with
      | .Ok (.FunDef _ tparams ps body) => match bind_all ps (argVals O P env es) with
        | .Ok bs => wits O P ω (.Env (bind_types tparams tps (env_types env)) bs) body
        | _ => []
      | _ => []
  | e => wits O P ω env e

/-- `witKeys`, where a call of a function of `fns` is its body. -/
def witKeysC (fns : List FunDef) (ω : List (Id × Id)) : Expr → List (Id × Ty)
  | .FunctionInvocation f _ _ => match lookup_fun fns f with
    | .Ok (.FunDef _ _ _ body) => witKeys ω body
    | _ => []
  | e => witKeys ω e

/-- `e` without the double negations around it. -/
def stripNN : Nat → Expr → Expr
  | n + 1, .Not (.Not e) => stripNN n e
  | _, e => e

/-- The refinements of the type `T`, the innermost first: the variable, the type that is refined
and the predicate of each. -/
def refsOf : Nat → Ty → List (Id × Ty × Expr)
  | n + 1, .RefinementType y U p => refsOf n U ++ [(y, U, p)]
  | _, _ => []

/-- Whether the predicates of the refinements `rs`, of the variable `k` of the query, are
lowered to the expressions `τs`, in order. -/
def typsCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) :
    List (Id × Ty × Expr) → List Expr → Bool
  | [], [] => true
  | (y, U, p) :: rs, t :: τs =>
    lowersCheck S 1000 (wctx Γ [(y, k)] [.Param y U]) p t .any && typsCheck S Γ k rs τs
  | _, _ => false

/-- Whether `τ` is what the typing of the variable `k` of the query at the type `T` is lowered
to: the predicate of its refinement, or the conjunction of those of its refinements, the
innermost first. -/
def typCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (k : Id) (T : Ty) (τ : Expr) : Bool :=
  typsCheck S Γ k (refsOf 100 T) [τ] ||
    match τ with
    | .And τs => typsCheck S Γ k (refsOf 100 T) τs
    | _ => false

/-- Whether the conjunct `c` of the body of a quantifier of the parameter `x` of the type `T` is
lowered to `b`, where the variable `k` of the query witnesses `x`: under the typing of `k`, if
`T` is refined. -/
def pairCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) (k : Id) (c b : Expr) :
    Bool :=
  match refsOf 100 T with
  | [] => lowersCheck S 1000 (wctx Γ [(x, k)] [.Param x T]) c b .any
  | _ :: _ => match b with
    | .Implies τ b'' =>
      typCheck S Γ k T τ && lowersCheck S 1000 (wctx Γ [(x, k)] [.Param x T]) c b'' .any
    | _ => false

/-- Whether the conjuncts `cs` of the body of a quantifier of the parameter `x` are lowered to
`bs`, each where the variable of `ks` at its position witnesses `x`: the generator makes a
quantifier of each conjunct, whose counterexample has a variable of its own. -/
def splitCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) :
    List Id → List Expr → List Expr → Bool
  | [], [], [] => true
  | k :: ks, c :: cs, b :: bs => pairCheck S Γ x T k c b && splitCheck S Γ x T ks cs bs
  | _, _, _ => false

/-- The constructors of the sort `s` of the constructors `cs`, with their fields, as
`lookup_ctor` finds them. -/
def sortCtors (cs : List Constructor) (s : Id) : List (Id × List Param) :=
  cs.filterMap fun
    | .Constructor c _ _ => match lookup_ctor cs c with
      | .Ok (.Constructor _ s' fs) => if s' = s then some (c, fs) else none
      | _ => none

/-- The type parameters of the sort `s` of the sorts `ss` with the type arguments `tps`. -/
def sortSub (ss : List ADTSort) (s : Id) (tps : List Ty) : List (Id × Ty) :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.zip tps
  | _ => []

/-- The variable and the predicate of the refinement of the integers that the type `T` of a field
is, or the type argument of `σ` of its type parameter. -/
def fieldRef (σ : List (Id × Ty)) : Option Ty → Option (Id × Expr)
  | some (.RefinementType y .IntegerType q) => some (y, q)
  | some (.TypeParameter a) => match σ.lookup a with
    | some (.RefinementType y .IntegerType q) => some (y, q)
    | _ => none
  | _ => none

/-- What the conjunct `a` of the typing of a variable of the query, of the field `f` of the
fields `fs` where the type parameters are those of `σ`, is lowered from: `true`, or the
refinement of the field, of the integers by a predicate of `pIntKind`, where its variable is the
selection of the field of `x`. -/
def fieldIn (x : Id) (σ : List (Id × Ty)) (fs : List Param) (f : Id) : Expr → Option Expr
  | .BooleanLiteral true => some (.BooleanLiteral true)
  | _ => match fieldRef σ (fieldTy fs f) with
    | some (y, q) =>
      if pIntKind y q = some false then some (.Let y (.ADTSelector (.Variable x) f) q) else none
    | none => none

/-- What the typing `a` of the fields `fs` of a constructor, of a variable of the query, is
lowered from: the conjunction of `fieldIn` of each field, or that of the one field. -/
def bodyIn (x : Id) (σ : List (Id × Ty)) (fs : List Param) : Expr → Option Expr
  | .And as => if as.length = fs.length then
      ((fs.zip as).mapM fun (p, a) => fieldIn x σ fs (paramName p) a).map .And
    else none
  | a => match fs with
    | [p] => fieldIn x σ fs (paramName p) a
    | _ => none

/-- What the typing `τ` of a variable of the query of what the variable `x` of the sort `s` of
the type arguments `tps` is lowered to is lowered from: the conditional on the constructors of
`x` whose fields are refined, which `K` matches with those of `τ`, of `bodyIn` of their fields,
or of those of the one constructor of `s`. -/
def typIn (K : Id → Option Id) (cs : List Constructor) (ss : List ADTSort) (x s : Id)
    (tps : List Ty) : Nat → Expr → Option Expr
  | _, .BooleanLiteral true => some (.BooleanLiteral true)
  | n + 1, .IfExpr (.IsConstructor _ c') a r =>
    match (sortCtors cs s).find? (fun (c, _) => K c == some c') with
    | some (c, fs) => (bodyIn x (sortSub ss s tps) fs a).bind fun a' =>
        (typIn K cs ss x s tps n r).map fun r' => .IfExpr (.IsConstructor (.Variable x) c) a' r'
    | none => none
  | _, .IfExpr (.BooleanLiteral true) a (.BooleanLiteral true) =>
    match sortCtors cs s with
    | [(_, fs)] => (bodyIn x (sortSub ss s tps) fs a).map fun a' =>
        .IfExpr (.BooleanLiteral true) a' (.BooleanLiteral true)
    | _ => none
  | _, _ => none

/-- Whether `e`, where it is false, is lowered to `b'`, which is then false, where the
parameters of its quantifiers are the variables of the query that witness them. An implication
from `true` is false where its conclusion is, and one from the typing of a variable of the query
that witnesses a parameter of a sort, of the program `Pi` of the input, where its conclusion is
(`typIn`). -/
def falseCheck (S : LSig) (Pi : Program) (ω : List (Id × Id)) :
    Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => lowersCheck S 1000 Γ e b' .any ||
    (match e with
    | .Forall ps body => falseCheck S Pi ω n (wctx Γ ω ps) body b'
    | .Not (.Not e) => falseCheck S Pi ω n Γ e b'
    | _ => false) ||
    (match e, b' with
    | .Forall [.Param x (.RefinementType y U p)] body, .Implies τ b'' =>
      match witVar ω x (.RefinementType y U p) with
      | some (k, _) => lowersCheck S 1000 (wctx Γ [(y, k)] [.Param y U]) p τ .any &&
          falseCheck S Pi ω n (wctx Γ ω [.Param x (.RefinementType y U p)]) body b''
      | none => false
    | .Forall [.Param x T] body, .And bs =>
      match stripNN 1000 body with
      | .And cs => (witKind (baseTy T)).isSome && splitCheck S Γ x T (lookAll x ω) cs bs
      | _ => false
    | _, _ => false) ||
    (match b' with
    | .Implies (.BooleanLiteral true) b'' => falseCheck S Pi ω n Γ e b''
    | _ => false) ||
    match e, b' with
    | .Forall [.Param x (.ADTType s tps)] body, .Implies τ b'' =>
      (match typIn S.ctors (Inox.Simplified.ctorsOf Pi) (Inox.Simplified.sortsOf Pi) x s tps 100 τ with
        | some τi => lowersCheck S 1000 (wctx Γ ω [.Param x (.ADTType s tps)]) τi τ .any
        | none => false) &&
      falseCheck S Pi ω n (wctx Γ ω [.Param x (.ADTType s tps)]) body b''
    | _, _ => false

theorem finstance_mono {G : Graph} {O : Oracle} {P : Program} {n m : Int} (h : n ≤ m)
    (env : Env) (ps : List Param) (vs : List Value) (body : Expr) :
    Inox.Bridge.Le (finstance G O P n env ps vs body) (finstance G O P m env ps vs body) := by
  cases env with
  | Env tys vars =>
    simp only [finstance]
    split
    · exact Inox.FMono.feval_mono_all h _ _
    · exact Inox.Bridge.Le.refl _
    · exact Inox.Bridge.Le.refl _

theorem finst_ok {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {vs : List Value} {body : Expr} {r : Value}
    (h : finstance G O P fuel env ps vs body = .Ok r) :
    feval G O P fuel (extEnv env ps vs) body = .Ok r ∧
      ∃ tys vars bs, env = .Env tys vars ∧ bind_all (param_ids ps) vs = .Ok bs ∧
        extEnv env ps vs = .Env tys (append_env bs vars) := by
  cases env with
  | Env tys vars =>
    simp only [finstance] at h
    split at h
    · next bs hbs =>
      simp only [extEnv, hbs]
      exact ⟨h, tys, vars, bs, rfl, rfl, rfl⟩
    · cases h
    · cases h

open Classical in
theorem witness_spec {O : Oracle} {P : Program} {env : Env} {ps : List Param} {body : Expr}
    {fuel : Int} (h0 : 0 ≤ fuel)
    (h : ∃ vs, O.params_have_types P env vs ps = true ∧
      finstance noGraph O P fuel env ps vs body = .Ok (.BoolV false)) :
    O.params_have_types P env (witness O P env ps body) ps = true ∧
      finstance noGraph O P fuel env ps (witness O P env ps body) body = .Ok (.BoolV false) := by
  have h' : ∃ n : Nat, ∃ vs, O.params_have_types P env vs ps = true ∧
      finstance noGraph O P n env ps vs body = .Ok (.BoolV false) :=
    ⟨fuel.toNat, by rwa [Int.toNat_of_nonneg h0]⟩
  unfold witness
  rw [dif_pos h']
  have hs := Classical.choose_spec (Nat.find_spec h')
  refine ⟨hs.1, ?_⟩
  have hmin : Nat.find h' ≤ fuel.toNat := Nat.find_min' h' (by rwa [Int.toNat_of_nonneg h0])
  exact (finstance_mono (by omega) _ _ _ _).ok hs.2

theorem forall_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr}
    (h : feval G O P fuel env (.Forall ps body) = .Ok (.BoolV false)) :
    ∃ vs, O.params_have_types P env vs ps = true ∧
      finstance G O P fuel env ps vs body = .Ok (.BoolV false) := by
  simp only [feval] at h
  split at h
  · next hx => simpa using hx
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h

theorem named_sub (ω : List (Id × Id)) : ∀ (ps : List Param) (vs : List Value),
    List.Sublist ((named ω ps vs).map Prod.fst) ((keysOf ω ps).map Prod.fst)
  | [], _ => by simp [named]
  | .Param _ _ :: ps, [] => by simp [named]
  | .Param x T :: ps, v :: vs => by
    simp only [named, keysOf, List.map_append]
    refine List.Sublist.append ?_ (named_sub ω ps vs)
    cases witVar ω x T <;> simp

/-- The values of the witnesses of parameters of the integers or the Booleans. -/
def WitV : Value → Ty → Prop
  | .IntV _, .IntegerType => True
  | .BoolV _, .BooleanType => True
  | _, _ => False

/-- The values of the witnesses: of the integers or the Booleans, or of a sort of closed type
arguments, in some environment. -/
def AWitV (O : Oracle) (Q : Program) (v : Value) (T : Ty) : Prop :=
  WitV v T ∨ ∃ s tps E, T = .ADTType s tps ∧ closedTys tps = true ∧ O.has_type Q E v T = true

theorem ewitKind_awit {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {T : Ty} {k : LK}
    {v : Value} (hk : ewitKind T = some k) (ht : O.has_type Q E v T = true) : AWitV O Q v T := by
  unfold ewitKind at hk
  split at hk
  · split at hk
    · exact .inr ⟨_, _, E, rfl, ‹_›, ht⟩
    · cases hk
  · left
    cases T <;> simp [witKind] at hk <;> rw [hO.has_type] at ht <;> cases v <;> simp_all [WitV]

theorem awit_witV {O : Oracle} {Q : Program} {v : Value} {T : Ty} (h : AWitV O Q v T)
    (hT : T = .IntegerType ∨ T = .BooleanType) : WitV v T := by
  rcases h with h | ⟨s, tps, E, rfl, _⟩
  · exact h
  · rcases hT with h | h <;> cases h

/-- The variable `p.1` of the query is of a value that the value `p.2` of the input is lowered
to. -/
def WitL (K : Id → Option Id) (C : Codes) (env' : Env) (p : Id × Value) : Prop :=
  ∃ v', lookup_var (env_vars env') p.1 = .Ok v' ∧ VR K C p.2 v'

theorem witL_of_eq {K : Id → Option Id} {C : Codes} {env' : Env} {p : Id × Value}
    (h : lookup_var (env_vars env') p.1 = .Ok p.2) (hp : IsPrim p.2 = true) : WitL K C env' p :=
  ⟨p.2, h, .prim hp⟩

/-- The kind of a witness relates it as `VR` does to the value of the variable of the query. -/
theorem ewitKind_has {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {T : Ty} {k : LK}
    {v : Value} {Kt : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    (hk : ewitKind T = some k) (ht : O.has_type Q E v T = true) :
    Has Kt Cd k v ∧ k.plain = true := by
  unfold ewitKind at hk
  split at hk
  · split at hk
    · cases hk; exact ⟨.any v, rfl⟩
    · cases hk
  · cases T <;> simp [witKind] at hk <;> subst hk <;> rw [hO.has_type] at ht <;> cases v <;>
      simp at ht
    · exact ⟨.int _, rfl⟩
    · exact ⟨.prim rfl, rfl⟩

/-- A witness of a parameter of the integers or the Booleans is a primitive value. -/
theorem witKind_prim {O : Oracle} (hO : O.Sound) {Q : Program} {E : Env} {T : Ty} {k : LK}
    {v : Value} (hk : witKind (baseTy T) = some k) (ht : O.has_type Q E v T = true) :
    IsPrim v = true := by
  have hb := has_type_base hO _ ht
  cases hT : baseTy T <;> rw [hT] at hk hb <;> simp [witKind] at hk <;> rw [hO.has_type] at hb <;>
    cases v <;> simp_all [IsPrim]

theorem named_ty {O : Oracle} {Q : Program} (hO : O.Sound) (ω : List (Id × Id)) :
    ∀ {ps : List Param} {vs : List Value} {E : Env}, O.params_have_types Q E vs ps = true →
      ∀ p ∈ named ω ps vs, ∃ T, (p.1, T) ∈ keysOf ω ps ∧ AWitV O Q p.2 T
  | [], _, _, _, _, hp => by simp [named] at hp
  | .Param _ _ :: _, [], _, _, _, hp => by simp [named] at hp
  | .Param x T :: ps, v :: vs, E, h, p, hp => by
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    simp only [named, List.mem_append] at hp
    rcases hp with hp | hp
    · unfold witVar at hp
      split at hp
      · next y k _ hk =>
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hp
        subst hp
        refine ⟨baseTy T, ?_, ?_⟩
        · simp [keysOf, witVar, *]
        · exact ewitKind_awit hO hk (has_type_base hO _ h.1)
      · simp at hp
    · obtain ⟨U, hU, hw⟩ := named_ty hO ω h.2 p hp
      exact ⟨U, by simp [keysOf, hU], hw⟩

theorem envOk_wctx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} {O' : Oracle} {Q : Program}
    (hO : O'.Sound) :
    ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding} {E : Env},
    EnvOk G O P K C T Cd B Γ (.Env tys vars) env' →
    O'.params_have_types Q E vs ps = true → bind_all (param_ids ps) vs = .Ok bs →
    (∀ p ∈ named ω ps vs, WitL K C env' p) →
    EnvOk G O P K C T Cd B (wctx Γ ω ps) (.Env tys (append_env bs vars)) env'
  | [], [], bs, vars, _, h, _, hb, _ => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at hb
    subst hb
    exact h
  | [], _ :: _, _, _, _, _, hp, _, _ => by rw [hO.params_have_types] at hp; simp at hp
  | .Param _ _ :: _, [], _, _, _, _, hp, _, _ => by rw [hO.params_have_types] at hp; simp at hp
  | .Param x U :: ps, v :: vs, bs, vars, E, h, hp, hb, hn => by
    rw [hO.params_have_types] at hp
    simp only [Bool.and_eq_true] at hp
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      have ih := envOk_wctx hO h hp.2 hbs' (fun p hp' => hn p (by
        simp only [named, List.mem_append]; exact .inr hp'))
      intro z y k hz
      simp only [wctx, bindCtx] at hz
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true] at hz
        obtain ⟨⟨y0, k0⟩, hw, he⟩ := Option.map_eq_some_iff.mp hz
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hl := hn (y0, v) (by simp [named, hw])
        have ht := has_type_base hO _ hp.1
        unfold witVar at hw
        split at hw
        · next y1 k1 _ hk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          obtain ⟨hk', hpl⟩ := ewitKind_has (Kt := T) (Cd := Cd) hO hk ht
          obtain ⟨v', hl, hr⟩ := hl
          exact ⟨v, by simp [env_vars, append_env, lookup_var], hk', v', vk_of_vr hpl hr,
            fun _ _ => by simp only [feval]; exact hl⟩
        · cases hw
      · simp only [hzx, ite_false] at hz
        obtain ⟨w, h1, h2, w', h3, h4⟩ := ih z y k hz
        refine ⟨w, ?_, h2, w', h3, h4⟩
        simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
        exact h1
    · cases hb
    · cases hb

theorem not_not_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e : Expr}
    (h : feval G O P fuel env (.Not (.Not e)) = .Ok (.BoolV false)) :
    feval G O P fuel env e = .Ok (.BoolV false) := by
  obtain ⟨b, hb, hv⟩ := not_ok h
  obtain ⟨c, hc, hc'⟩ := not_ok hb
  cases hc'
  cases c <;> simp_all

theorem implies_false_of {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a b : Expr} (ha : feval G O P f env a = .Ok (.BoolV true))
    (hb : feval G O P f env b = .Ok (.BoolV false)) :
    feval G O P f env (.Implies a b) = .Ok (.BoolV false) := by
  simp [feval, feval_bool, ha, hb]

theorem one_param {O : Oracle} (hO : O.Sound) {Q : Program} {env : Env} {vs : List Value}
    {x : Id} {T : Ty} (h : O.params_have_types Q env vs [.Param x T] = true) :
    ∃ v, vs = [v] ∧ O.has_type Q env v T = true := by
  rw [hO.params_have_types] at h
  match vs, h with
  | [], h => simp at h
  | [v], h =>
    simp only [hO.params_have_types, Bool.and_true] at h
    exact ⟨v, rfl, h⟩
  | _ :: _ :: _, h => simp [hO.params_have_types] at h

theorem stripNN_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (n : Nat) (e : Expr), feval G O P fuel env e = .Ok (.BoolV false) →
      feval G O P fuel env (stripNN n e) = .Ok (.BoolV false)
  | 0, e, h => by simpa [stripNN] using h
  | n + 1, e, h => by
    unfold stripNN
    split
    · exact stripNN_false _ _ (not_not_false h)
    · exact h

theorem and_all_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P f env e = .Ok (.BoolV true)) →
      feval_and G O P f env es = .Ok (.BoolV true)
  | [], _ => by simp [feval_and]
  | e :: es, h => by
    rw [feval_and]
    simp only [feval_bool, h e List.mem_cons_self]
    simpa using and_all_true fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem implies_of_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {a b : Expr} {β : Bool} (ha : feval G O P f env a = .Ok (.BoolV true))
    (hb : feval G O P f env b = .Ok (.BoolV β)) :
    feval G O P f env (.Implies a b) = .Ok (.BoolV β) := by
  simp [feval, feval_bool, ha, hb]

/-- A value of a type satisfies the predicates of its refinements. -/
theorem refs_spec {O : Oracle} (hO : O.Sound) {Ps : Program} {tys : List TypeBinding}
    {vars : List Binding} {v : Value} :
    ∀ (n : Nat) (T : Ty), O.has_type Ps (.Env tys vars) v T = true →
      ∀ r ∈ refsOf n T, O.has_type Ps (.Env tys vars) v r.2.1 = true ∧
        ∃ f0 : Int, feval noGraph O Ps f0 (.Env tys (.Binding r.1 v :: vars)) r.2.2 =
          .Ok (.BoolV true)
  | 0, _, _, r, hr => by simp [refsOf] at hr
  | n + 1, T, h, r, hr => by
    unfold refsOf at hr
    split at hr
    · rw [hO.has_type] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hU, hp⟩ := h
      rcases List.mem_append.mp hr with hr | hr
      · exact refs_spec hO _ _ hU r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        refine ⟨hU, ?_⟩
        rw [hO.holds] at hp
        simp only [decide_eq_true_eq] at hp
        obtain ⟨f0, hf0⟩ := hp
        rw [← Inox.FMono.feval_none hO] at hf0
        exact ⟨f0, by simpa [env_bind] using hf0⟩
    · simp at hr

section Split
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {env' : Env}
  {tys : List TypeBinding} {vars : List Binding} {Γ : Id → Option (Expr × LK)}
  {Good : (Id → Option (Expr × LK)) → Env → Prop} {v : Value}

/-- Where the predicates of the refinements `rs` hold of `v`, what `typsCheck` lowers them to
holds. -/
theorem typs_sound
    (hL : ∀ Γ0 env0 e t (fl : Int) (β : Bool), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .any = true → feval noGraph O Ps fl env0 e = .Ok (.BoolV β) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {k : Id} (hk : lookup_var (env_vars env') k = .Ok v) :
    ∀ (rs : List (Id × Ty × Expr)) (τs : List Expr), typsCheck S Γ k rs τs = true →
      (∀ r ∈ rs, O.has_type Ps (.Env tys vars) v r.2.1 = true ∧
        ∃ f0 : Int, feval noGraph O Ps f0 (.Env tys (.Binding r.1 v :: vars)) r.2.2 =
          .Ok (.BoolV true)) →
      ∃ B' : Int, ∀ f, B' ≤ f → ∀ t ∈ τs, feval G O P f env' t = .Ok (.BoolV true)
  | [], [], _, _ => ⟨0, by simp⟩
  | (y, U, p) :: rs, t :: τs, hc, hr => by
    simp only [typsCheck, Bool.and_eq_true] at hc
    obtain ⟨hU, f0, hf0⟩ := hr (y, U, p) List.mem_cons_self
    obtain ⟨B1, h1⟩ := hL _ _ p t f0 true (hX y k U hU hk) hc.1 hf0
    obtain ⟨B2, h2⟩ := typs_sound hL hX hk rs τs hc.2 fun r hr' => hr r (List.mem_cons_of_mem _ hr')
    refine ⟨max B1 B2, fun f hf t' ht' => ?_⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact h1 f (le_trans (le_max_left _ _) hf)
    · exact h2 f (le_trans (le_max_right _ _) hf) t' ht'
  | [], _ :: _, hc, _ => by simp [typsCheck] at hc
  | _ :: _, [], hc, _ => by simp [typsCheck] at hc

/-- What `typCheck` lowers the typing of a value of the type `T` to holds. -/
theorem typ_sound (hO : O.Sound)
    (hL : ∀ Γ0 env0 e t (fl : Int) (β : Bool), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .any = true → feval noGraph O Ps fl env0 e = .Ok (.BoolV β) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {k : Id} (hk : lookup_var (env_vars env') k = .Ok v) {T : Ty} {τ : Expr}
    (hT : O.has_type Ps (.Env tys vars) v T = true) (hc : typCheck S Γ k T τ = true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' τ = .Ok (.BoolV true) := by
  unfold typCheck at hc
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · obtain ⟨B', h⟩ := typs_sound hL hX hk _ _ hc (refs_spec hO 100 T hT)
    exact ⟨B', fun f hf => h f hf τ List.mem_cons_self⟩
  · split at hc
    · next τs =>
      obtain ⟨B', h⟩ := typs_sound hL hX hk _ _ hc (refs_spec hO 100 T hT)
      exact ⟨B', fun f hf => by rw [feval]; exact and_all_true (h f hf)⟩
    · cases hc

/-- A conjunct of the body of a quantifier has, at the witness `v` of its parameter, the value
of what `pairCheck` lowers it to. -/
theorem pair_sound (hO : O.Sound)
    (hL : ∀ Γ0 env0 e t (fl : Int) (β : Bool), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .any = true → feval noGraph O Ps fl env0 e = .Ok (.BoolV β) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {x k : Id} (hk : lookup_var (env_vars env') k = .Ok v) {T : Ty} {c b : Expr} {fuel : Int}
    {β : Bool} (hT : O.has_type Ps (.Env tys vars) v T = true)
    (hc : pairCheck S Γ x T k c b = true)
    (he : feval noGraph O Ps fuel (.Env tys (.Binding x v :: vars)) c = .Ok (.BoolV β)) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b = .Ok (.BoolV β) := by
  unfold pairCheck at hc
  split at hc
  · exact hL _ _ c b fuel β (hX x k T hT hk) hc he
  · split at hc
    · next τ b'' =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨B1, h1⟩ := typ_sound hO hL hX hk hT hc.1
      obtain ⟨B2, h2⟩ := hL _ _ c b'' fuel β (hX x k T hT hk) hc.2 he
      exact ⟨max B1 B2, fun f hf => implies_of_true (h1 f (le_trans (le_max_left _ _) hf))
        (h2 f (le_trans (le_max_right _ _) hf))⟩
    · cases hc

/-- Where the conjunction of `cs` is false at the witness `v` of the parameter `x`, the
conjunction of what `splitCheck` lowers them to is false, where the variables `ks` are of the
value `v`. -/
theorem split_sound (hO : O.Sound)
    (hL : ∀ Γ0 env0 e t (fl : Int) (β : Bool), Good Γ0 env0 →
      lowersCheck S 1000 Γ0 e t .any = true → feval noGraph O Ps fl env0 e = .Ok (.BoolV β) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β))
    (hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
      lookup_var (env_vars env') k = .Ok v →
      Good (wctx Γ [(z, k)] [.Param z U]) (.Env tys (.Binding z v :: vars)))
    {x : Id} {T : Ty} {fuel : Int} (hT : O.has_type Ps (.Env tys vars) v T = true) :
    ∀ (ks : List Id) (cs bs : List Expr),
      (∀ k ∈ ks, lookup_var (env_vars env') k = .Ok v) →
      splitCheck S Γ x T ks cs bs = true →
      feval_and noGraph O Ps fuel (.Env tys (.Binding x v :: vars)) cs = .Ok (.BoolV false) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval_and G O P f env' bs = .Ok (.BoolV false)
  | [], [], [], _, _, he => by simp [feval_and] at he
  | k :: ks, c :: cs, b :: bs, hk, hc, he => by
    simp only [splitCheck, Bool.and_eq_true] at hc
    rw [feval_and] at he
    ok_split he
    rename_i β hβ
    obtain ⟨B1, h1⟩ := pair_sound hO hL hX (hk k List.mem_cons_self) hT hc.1
      (Inox.Bridge.eval_bool_ok hβ)
    split at he
    · next hβt =>
      subst hβt
      obtain ⟨B2, h2⟩ := split_sound hO hL hX hT ks cs bs
        (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) hc.2 he
      refine ⟨max B1 B2, fun f hf => ?_⟩
      rw [feval_and]
      simp only [feval_bool, h1 f (le_trans (le_max_left _ _) hf)]
      simpa using h2 f (le_trans (le_max_right _ _) hf)
    · next hβf =>
      have hβ' : β = false := by simpa using hβf
      subst hβ'
      refine ⟨B1, fun f hf => ?_⟩
      rw [feval_and]
      simp [feval_bool, h1 f hf]
  | [], [], _ :: _, _, hc, _ => by simp [splitCheck] at hc
  | [], _ :: _, _, _, hc, _ => by simp [splitCheck] at hc
  | _ :: _, [], _, _, hc, _ => by simp [splitCheck] at hc
  | _ :: _, _ :: _, [], _, hc, _ => by simp [splitCheck] at hc

end Split

theorem sortCtors_mem {cs : List Constructor} {s c : Id} {fs : List Param}
    (h : (c, fs) ∈ sortCtors cs s) : lookup_ctor cs c = .Ok (.Constructor c s fs) := by
  unfold sortCtors at h
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp h
  cases k with
  | Constructor c0 s0 fs0 =>
    simp only at hk
    split at hk
    · next c1 s' fs' hl =>
      split at hk
      · next hs =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        subst hs
        obtain ⟨-, _, _, he⟩ := lookup_ctor_mem hl
        cases he
        exact hl
      · cases hk
    · cases hk

theorem sortCtors_of {cs : List Constructor} {s c c' : Id} {fs : List Param}
    (h : lookup_ctor cs c = .Ok (.Constructor c' s fs)) : (c, fs) ∈ sortCtors cs s := by
  obtain ⟨hm, _, _, he⟩ := lookup_ctor_mem h
  cases he
  unfold sortCtors
  exact List.mem_filterMap.mpr ⟨_, hm, by simp [h]⟩

/-- A value of a sort is a construction of a constructor of the sort, of fields of their types
where the type parameters of the sort are its type arguments. -/
theorem has_type_adt {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {E : Env} {v : Value}
    {s : Id} {tps : List Ty}
    (h : O.has_type (.Program fns cs ss is eqs ft) E v (.ADTType s tps) = true) :
    ∃ c vtps vs fs tparams, v = .ADTV c vtps vs ∧ lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      sortSub ss s tps = tparams.zip tps ∧
      O.params_have_types (.Program fns cs ss is eqs ft)
        (.Env (bind_types tparams tps (env_types E)) []) vs fs = true := by
  rw [hO.has_type] at h
  cases v with
  | ADTV c vtps vs =>
    simp only at h
    split at h
    · next c' s2 fs hc =>
      split at h
      · next s' tparams inv eq hs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hs2, -⟩, hp, -⟩ := h
        subst hs2
        obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hc
        cases hk
        exact ⟨c, vtps, vs, fs, tparams, rfl, hc, by simp [sortSub, hs], hp⟩
      · simp at h
    · simp at h
  | _ => simp at h

/-- The first field `f` of fields of the types of their parameters is of the type of its
parameter, in an environment of the same types. -/
theorem select_field_ty {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ {fs : List Param} {vs : List Value} {E : Env} {f : Id} {T : Ty},
    O.params_have_types P E vs fs = true → fieldTy fs f = some T →
    ∃ u E', select_field fs vs f = .Ok u ∧ env_types E' = env_types E ∧
      O.has_type P E' u T = true
  | [], _, _, _, _, _, h => by simp [fieldTy] at h
  | .Param g U :: fs, [], E, f, T, hp, _ => by rw [hO.params_have_types] at hp; simp at hp
  | .Param g U :: fs, w :: vs, E, f, T, hp, hf => by
    rw [hO.params_have_types] at hp
    simp only [Bool.and_eq_true] at hp
    simp only [fieldTy] at hf
    by_cases hg : g = f
    · subst hg
      simp only [ite_true, Option.some.injEq] at hf
      subst hf
      exact ⟨w, E, by simp [select_field], rfl, hp.1⟩
    · simp only [hg, ite_false] at hf
      obtain ⟨u, E', h1, h2, h3⟩ := select_field_ty hO hp.2 hf
      exact ⟨u, E', by simp [select_field, hg, h1], by
        rw [h2, Inox.Simplified.env_types_bind], h3⟩

/-- An integer of a refinement by a predicate of `pIntKind` makes the predicate true wherever
the variable of the refinement is that integer. -/
theorem ref_field_true {O : Oracle} (hO : O.Sound) {P : Program} {E env : Env} {u : Value}
    {y : Id} {q : Expr} (hq : pIntKind y q = some false)
    (hu : O.has_type P E u (.RefinementType y .IntegerType q) = true)
    (hy : lookup_var (env_vars env) y = .Ok u) (fuel : Int) :
    feval noGraph O P fuel env q = .Ok (.BoolV true) := by
  rw [hO.has_type] at hu
  simp only [Bool.and_eq_true] at hu
  obtain ⟨hi, hh⟩ := hu
  rw [hO.has_type] at hi
  cases u <;> simp at hi
  rename_i i
  obtain ⟨w, hw, -, hb⟩ := peval_of_kind y i q false hq
  obtain ⟨b, rfl⟩ := hb rfl
  rw [hO.holds] at hh
  simp only [decide_eq_true_eq] at hh
  obtain ⟨f0, hf0⟩ := hh
  have hyE : lookup_var (env_vars (env_bind E y (.IntV i))) y = .Ok (.IntV i) := by
    cases E; simp [env_bind, env_vars, lookup_var]
  have h1 := peval_sound (O := O) (P := P) (fuel := f0) hyE q hw
  rw [h1] at hf0
  cases hf0
  rw [Inox.FMono.feval_none hO]
  exact peval_sound hy q hw

theorem lookup_type_bind (tenv : List TypeBinding) : ∀ (tps : List Id) (args : List Ty) {a : Id}
    {T : Ty}, (tps.zip args).lookup a = some T →
      lookup_type (bind_types tps args tenv) a = some (.TypeBinding a T tenv)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, t :: ts, a, T, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    simp only [bind_types, lookup_type]
    by_cases hx : a = x
    · subst hx
      simp only [BEq.rfl] at h
      cases h
      simp
    · have : (a == x) = false := by simpa using hx
      simp only [this] at h
      simp only [hx, ↓reduceDIte]
      exact lookup_type_bind tenv xs ts h

/-- A value of a field type that `fieldRef` gives a refinement of, where the type parameters are
those of `σ`, is of that refinement. -/
theorem fieldRef_ty {O : Oracle} (hO : O.Sound) {P : Program} {E : Env} {u : Value}
    {tparams : List Id} {tps : List Ty} {tenv : List TypeBinding}
    (henv : env_types E = bind_types tparams tps tenv) {T : Ty} {y : Id} {q : Expr}
    (hr : fieldRef (tparams.zip tps) (some T) = some (y, q)) (hu : O.has_type P E u T = true) :
    ∃ E', O.has_type P E' u (.RefinementType y .IntegerType q) = true := by
  cases T with
  | RefinementType y' U q' =>
    cases U <;> simp [fieldRef] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨E, hu⟩
  | TypeParameter a =>
    simp only [fieldRef] at hr
    split at hr
    · next y' q' hl =>
      cases hr
      rw [hO.has_type] at hu
      simp only [henv, lookup_type_bind tenv tparams tps hl] at hu
      exact ⟨_, hu⟩
    · cases hr
  | _ => simp [fieldRef] at hr

/-- What `fieldIn` gives is true where `x` is a construction of fields `vs` of the types of the
fields `fs`, where the type parameters are those of `σ`. -/
theorem fieldIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    {f : Id} {a e : Expr} (h : fieldIn x (tparams.zip tps) fs f a = some e) (fuel : Int) :
    feval noGraph O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold fieldIn at h
  split at h
  · cases h; simp [feval]
  · split at h
    · next y q hr =>
      split at h
      · next hq =>
        cases h
        cases hft : fieldTy fs f with
        | none => rw [hft] at hr; simp [fieldRef] at hr
        | some T =>
        rw [hft] at hr
        obtain ⟨u, E'', hsel, he, hu⟩ := select_field_ty hO hp hft
        obtain ⟨E3, hu3⟩ := fieldRef_ty hO (he.trans henv) hr hu
        have hs : feval noGraph O (.Program fns cs ss is eqs ft) fuel env
            (.ADTSelector (.Variable x) f) = .Ok u := by
          simp only [feval, hx, hc]; exact hsel
        have hyu : lookup_var (env_vars (env_bind env y u)) y = .Ok u := by
          cases env; simp [env_bind, env_vars, lookup_var]
        rw [feval]
        simp only [hs]
        exact ref_field_true hO hq hu3 hyu fuel
      · cases h
    · cases h

theorem feval_and_true {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P fuel env e = .Ok (.BoolV true)) →
      feval_and G O P fuel env es = .Ok (.BoolV true)
  | [], _ => by rw [feval_and]
  | e :: es, h => by
    rw [feval_and]
    simp only [feval_bool, h e List.mem_cons_self, dite_true]
    exact feval_and_true fun e' he => h e' (List.mem_cons_of_mem _ he)

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h, b, hb => by simp at h; subst h; cases hb
  | a :: l, r, h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b0, h0, rs, hrs, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h0⟩
    · obtain ⟨a', ha', hf⟩ := mapM_some hrs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hf⟩

/-- What `bodyIn` gives is true where `x` is a construction of fields `vs` of the types of the
fields `fs`. -/
theorem bodyIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {env E' : Env} {x c s : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param} {tparams : List Id} {tps : List Ty}
    {tenv : List TypeBinding}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs))
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (henv : env_types E' = bind_types tparams tps tenv)
    (hp : O.params_have_types (.Program fns cs ss is eqs ft) E' vs fs = true)
    {a e : Expr} (h : bodyIn x (tparams.zip tps) fs a = some e) (fuel : Int) :
    feval noGraph O (.Program fns cs ss is eqs ft) fuel env e = .Ok (.BoolV true) := by
  unfold bodyIn at h
  split at h
  · next as =>
    split at h
    · obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [feval]
      refine feval_and_true fun e he => ?_
      obtain ⟨⟨p, a⟩, -, hf⟩ := mapM_some hes e he
      exact fieldIn_true hO hx hc henv hp hf fuel
    · cases h
  · split at h
    · exact fieldIn_true hO hx hc henv hp h fuel
    · cases h

/-- What `typIn` gives is true where `x` is of the sort `s` of the type arguments `tps`. -/
theorem typIn_true {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {K : Id → Option Id}
    {env : Env} {x s : Id} {tps : List Ty} {v : Value} (hx : lookup_var (env_vars env) x = .Ok v)
    {E : Env} (hv : O.has_type (.Program fns cs ss is eqs ft) E v (.ADTType s tps) = true) :
    ∀ (n : Nat) (τ τi : Expr), typIn K cs ss x s tps n τ = some τi → ∀ fuel,
      feval noGraph O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
  obtain ⟨c0, vtps, vs, fs0, tparams, rfl, hc0, hσ, hp⟩ := has_type_adt hO hv
  have hone : ∀ a τi fuel, (match sortCtors cs s with
      | [(_, fs)] => (bodyIn x (sortSub ss s tps) fs a).map fun a' =>
        Expr.IfExpr (.BooleanLiteral true) a' (.BooleanLiteral true)
      | _ => none) = some τi →
      feval noGraph O (.Program fns cs ss is eqs ft) fuel env τi = .Ok (.BoolV true) := by
    intro a τi fuel h
    have hm := sortCtors_of hc0
    split at h
    · next c1 fs hs =>
      obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hs] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      rw [hσ] at ha'
      rw [feval]
      simp only [feval_bool, feval, dite_true]
      exact bodyIn_true hO hx hc0 rfl hp ha' fuel
    · cases h
  intro n
  induction n with
  | zero =>
    intro τ τi h fuel
    unfold typIn at h
    split at h
    · cases h; simp [feval]
    · exfalso; omega
    · exact hone _ τi fuel h
    · cases h
  | succ n ih =>
    intro τ τi h fuel
    unfold typIn at h
    split at h
    · cases h; simp [feval]
    · next n' _ c' a r heq =>
      have hn : n' = n := by omega
      subst hn
      split at h
      · next c fs hf =>
        obtain ⟨a', ha', h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
        have hcond : feval_bool noGraph O (.Program fns cs ss is eqs ft) fuel env
            (.IsConstructor (.Variable x) c) = .Ok (decide (c = c0)) := by
          simp [feval_bool, feval, hx]
        rw [feval]
        simp only [hcond]
        by_cases hcc : c = c0
        · subst hcc
          have hm := sortCtors_mem (List.mem_of_find?_eq_some hf)
          rw [hc0] at hm
          cases hm
          rw [hσ] at ha'
          simp only [decide_true, dite_true]
          exact bodyIn_true hO hx hc0 rfl hp ha' fuel
        · simp only [hcc, decide_false]
          exact ih r r' hr' fuel
      · cases h
    · exact hone _ τi fuel h
    · cases h

/-- Where `e` is false, what `falseCheck` lowers it to is false, where the variables of the
query that witness the parameters of its quantifiers are of the values of their witnesses. -/
theorem false_sound {G : Graph} {O : Oracle} {Ps P Pc : Program} {S : LSig} (hO : O.Sound)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hS0 : S.tenv = []) (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps)
    {ω : List (Id × Id)} {B : Int} {env' : Env} :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      0 ≤ fuel → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
      falseCheck S Pc ω n Γ e b' = true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV false) →
      (∀ p ∈ wits O Ps ω env e, WitL S.ctors C env' p) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false)
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [falseCheck] at h
  | n + 1, Γ, env, e, b', fuel, h0, hE, h, he, hw => by
    unfold falseCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · obtain ⟨_, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat ((lowers_sound _
            1000).1 _ _ _
            _ h)
        B env env' hE fuel (Int.self_le_toNat fuel) _ he
      rw [vr_bool rv] at hm
      exact ⟨max fuel B', fun f hf => hm f hf⟩
    · split at h
      · next ps body =>
        obtain ⟨hp, hi⟩ := witness_spec h0 (forall_false he)
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
        simp only [wits, List.mem_append] at hw
        have hE' := envOk_wctx (ω := ω) hO hE hp hbs (fun p hp' => hw p (.inl hp'))
        rw [hx] at hb hw
        exact false_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc n _ _ body b' fuel h0 hE'
            h hb
          (fun p hp' => hw p (.inr (.inr hp')))
      · next e =>
        exact false_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc n _ _ e b' fuel h0 hE h
            (not_not_false he)
          (by simpa [wits] using hw)
      · cases h
    · split at h
      · next x y U p body τ b'' =>
        split at h
        · next k kd hk =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨hτ, hb''⟩ := h
          obtain ⟨hp, hi⟩ := witness_spec h0 (forall_false he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hE hp hbs (fun p hp' => hw p (.inl hp'))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hp
          have hkv : WitL S.ctors C env' (k, v) :=
            hw (k, v) (.inl (by rw [hvs]; simp [named, hk]))
          rw [hO.has_type] at hvt
          simp only [Bool.and_eq_true] at hvt
          obtain ⟨hvU, hvp⟩ := hvt
          rw [hO.holds] at hvp
          simp only [decide_eq_true_eq] at hvp
          obtain ⟨f0, hf0⟩ := hvp
          rw [← Inox.FMono.feval_none hO] at hf0
          have hEy := envOk_wctx (ω := [(y, k)]) (ps := [.Param y U]) (vs := [v])
            (bs := [.Binding y v]) (Q := Ps) (E := .Env tys vars) hO hE
            (by rw [hO.params_have_types]; simp [hvU, hO.params_have_types])
            (by simp [param_ids, bind_all])
            (fun q hq => by
              have hq' : q = (k, v) := by
                simp only [named, List.append_nil] at hq
                unfold witVar at hq
                split at hq
                · next k' _ hl _ =>
                  simp [List.lookup] at hl; subst hl; simpa using hq
                · simp at hq
              subst hq'; exact hkv)
          simp only [append_env] at hEy
          obtain ⟨_, v', rv, B', -, hm⟩ :=
            lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 f0.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ hτ) B _ env' hEy f0 (Int.self_le_toNat f0) _
              (by simpa [env_bind] using hf0)
          rw [vr_bool rv] at hm
          rw [hx] at hb hw
          obtain ⟨B1, h1⟩ := false_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc n _ _
            body b'' fuel h0 hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
          exact ⟨max (max f0 B') B1, fun f hf =>
            implies_false_of (hm f (by omega)) (h1 f (by omega))⟩
        · cases h
      · next x T body bs =>
        split at h
        · next cs hs =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨hkd, hsc⟩ := h
          obtain ⟨kd, hkd'⟩ := Option.isSome_iff_exists.mp hkd
          obtain ⟨hp, hi⟩ := witness_spec h0 (forall_false he)
          obtain ⟨hb, tys, vars, bs0, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          obtain ⟨v, hvs, hvt⟩ := one_param hO hp
          rw [hx] at hb
          rw [hvs] at hbs hw
          simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
          subst hbs
          simp only [append_env] at hb
          have hcs := stripNN_false 1000 body hb
          rw [hs, feval] at hcs
          have hks : ∀ k ∈ lookAll x ω, lookup_var (env_vars env') k = .Ok v := by
            intro k hk
            have hh := lookAll_head x ω
            cases hl : lookAll x ω with
            | nil => rw [hl] at hk; cases hk
            | cons k0 t =>
              rw [hl] at hk hh
              simp only [List.head?_cons] at hh
              have hpv := witKind_prim hO hkd' hvt
              rcases List.mem_cons.mp hk with rfl | hk
              · obtain ⟨v', h1, h2⟩ :=
                  hw (k, v) (.inl (by simp [named, witVar, ← hh, ewitKind_of hkd']))
                rw [vr_prim h2 hpv] at h1
                exact h1
              · obtain ⟨v', h1, h2⟩ := hw (k, v) (.inr (.inl (by simp [more, hkd', hl, hk])))
                rw [vr_prim h2 hpv] at h1
                exact h1
          have hL : ∀ Γ0 env0 e t (fl : Int) (β : Bool),
              EnvOk G O P S.ctors C S.kinds Cd B Γ0 env0 env' →
              lowersCheck S 1000 Γ0 e t .any = true →
              feval noGraph O Ps fl env0 e = .Ok (.BoolV β) →
              ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' t = .Ok (.BoolV β) := by
            intro Γ0 env0 e t fl β hE0 hc hev
            obtain ⟨_, v', rv, B', -, hm⟩ :=
              lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fl.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hc) B env0 env' hE0 fl (Int.self_le_toNat fl) _ hev
            rw [vr_bool rv] at hm
            exact ⟨max fl B', fun f hf => hm f hf⟩
          have hX : ∀ z k U, O.has_type Ps (.Env tys vars) v U = true →
              lookup_var (env_vars env') k = .Ok v →
              EnvOk G O P S.ctors C S.kinds Cd B (wctx Γ [(z, k)] [.Param z U])
                (.Env tys (.Binding z v :: vars)) env' := by
            intro z k U hU hkv
            have hEz := envOk_wctx (ω := [(z, k)]) (ps := [.Param z U]) (vs := [v])
              (bs := [.Binding z v]) (Q := Ps) (E := .Env tys vars) hO hE
              (by rw [hO.params_have_types]; simp [hU, hO.params_have_types])
              (by simp [param_ids, bind_all])
              (fun q hq => by
                have hq' : q = (k, v) := by
                  simp only [named, List.append_nil] at hq
                  unfold witVar at hq
                  split at hq
                  · next k' _ hl _ =>
                    simp [List.lookup] at hl; subst hl; simpa using hq
                  · simp at hq
                subst hq'; exact witL_of_eq hkv (witKind_prim hO hkd' hvt))
            simpa only [append_env] using hEz
          obtain ⟨B', hB'⟩ := split_sound
            (Good := fun Γ0 env0 => EnvOk G O P S.ctors C S.kinds Cd B Γ0 env0 env')
            hO hL hX hvt _ cs bs hks hsc hcs
          exact ⟨B', fun f hf => by rw [feval]; exact hB' f hf⟩
        · cases h
      · cases h
    · split at h
      · next b'' =>
        obtain ⟨B1, h1⟩ := false_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc n Γ env
          e b'' fuel h0 hE h he hw
        exact ⟨B1, fun f hf => implies_false_of (by simp [feval]) (h1 f hf)⟩
      · cases h
    · split at h
      · next x s tps body τ b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hτ, hb''⟩ := h
        split at hτ
        · next τi hti =>
          obtain ⟨hp, hi⟩ := witness_spec h0 (forall_false he)
          obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
          simp only [wits, List.mem_append] at hw
          have hE' := envOk_wctx (ω := ω) hO hE hp hbs (fun p hp' => hw p (.inl hp'))
          obtain ⟨v, hvs, hvt⟩ := one_param hO hp
          rw [hvs] at hbs
          simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
          subst hbs
          have hτi : ∀ f : Int, feval noGraph O Ps f (.Env tys (append_env [.Binding x v] vars)) τi =
              .Ok (.BoolV true) := by
            rw [hPc.1, hPc.2] at hti
            cases Ps with
            | Program fns cs ss is eqs ft =>
              exact typIn_true hO (by simp [env_vars, append_env, lookup_var]) hvt 100 τ τi hti
          obtain ⟨_, v', rv, B', -, hm⟩ :=
            lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ hτ) B _ env' hE' fuel (Int.self_le_toNat fuel) _
              (hτi fuel)
          rw [vr_bool rv] at hm
          rw [hx] at hb hw
          obtain ⟨B1, h1⟩ := false_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc n _ _
            body b'' fuel h0 hE' hb'' hb (fun p hp' => hw p (.inr (.inr hp')))
          exact ⟨max (max fuel B') B1, fun f hf =>
            implies_false_of (hm f (by omega)) (h1 f (by omega))⟩
        · cases hτ
      · cases h

/-! ## Universal quantifiers that hold -/

/-- Whether a witness of the type `T'` is of the type `T`. -/
def witTyEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | _, _ => false

theorem witTyEq_eq {T' T : Ty} (h : witTyEq T' T = true) :
    T' = T ∧ (T = .IntegerType ∨ T = .BooleanType) := by
  unfold witTyEq at h
  split at h <;> simp_all


/-- `Γ` where the variables `ys` of the query, which a quantifier of the query binds, are
shadowed. -/
def shadow (Γ : Id → Option (Expr × LK)) (ys : List Id) : Id → Option (Expr × LK) := fun z =>
  match Γ z with
  | some (.Variable y, k) => if y ∈ ys then none else some (.Variable y, k)
  | some (.IntegerLiteral i, k) => some (.IntegerLiteral i, k)
  | _ => none

/-- The name and the type of a parameter. -/
def pparam : Param → Id × Ty
  | .Param x T => (x, T)

/-- The kind of the values of a parameter of a universal quantifier that a variable of the query
may stand for: the integers, the Booleans, or a sort without type arguments. -/
def uwitKind : Ty → Option LK
  | .ADTType s [] => some (.data s)
  | T => witKind T

/-- The kind of the values of a parameter of the type `T` of a universal quantifier of the input
that a variable of the query may stand for: those of `uwitKind`, or the wrappers that `W` gives
of a type parameter. -/
def pwitKind (W : Id → Option (Id × Id)) : Ty → Option LK
  | .TypeParameter a => (W a).map fun (c, _) => .wrap c
  | .ADTType s (_ :: _) => some (.data s)
  | T => uwitKind T

/-- The variable of the query that `ω` matches with the parameter `x` of the type `T` of a
universal quantifier, where it may stand for it, with its kind. -/
def uwitVar (W : Id → Option (Id × Id)) (ω : List (Id × Id)) (x : Id) (T : Ty) :
    Option (Id × LK) :=
  match ω.lookup x, pwitKind W T with
  | some y, some k => some (y, k)
  | _, _ => none

/-- `Γ` under the parameters `ps` of a universal quantifier: each is the variable of the query
that stands for it, or isn't lowered. -/
def uwctx (Γ : Id → Option (Expr × LK)) (W : Id → Option (Id × Id)) (ω : List (Id × Id)) :
    List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (uwctx Γ W ω ps) x ((uwitVar W ω x T).map fun (y, k) => (.Variable y, k))

/-- Whether a variable of the query of the type `T'` may stand for a parameter of the type
parameter `T`: `T'` is the datatype that `W` gives of its wrappers. -/
def wrapTyOk (W : Id → Option (Id × Id)) : Ty → Ty → Bool
  | .ADTType s' [], .TypeParameter a => match W a with
    | some (_, s) => s == s'
    | none => false
  | _, _ => false

/-- The integer that a value of a wrapper wraps. -/
def unwrapV : Value → Value
  | .ADTV _ _ [v] => v
  | v => v

/-- Whether a variable of the query of the sort `T'` may stand for a parameter of the sort `T`:
`M` matches them. -/
def dataTyOk (M : List (Id × List Ty × Id)) : Ty → Ty → Bool
  | .ADTType s' [], .ADTType s Ts =>
    M.any fun (a, Us, b) => a == s && tyEq 100 (.ADTType s Ts) (.ADTType a Us) && b == s'
  | _, _ => false

/-- Whether a type that is looked up is that of a variable of the query that may stand for a
parameter of the type `T`: the same integers or Booleans, or a sort that `M` matches with it. -/
def tyOk (M : List (Id × List Ty × Id)) (W : Id → Option (Id × Id)) (o : Option Ty) (T : Ty) :
    Bool :=
  match o with
  | some T' => witTyEq T' T || dataTyOk M T' T || wrapTyOk W T' T
  | none => false

/-- A value of the type `T`, of the integers or the Booleans. -/
def dflt : Ty → Value
  | .IntegerType => .IntV 0
  | _ => .BoolV false

/-- The values of the parameters `ps` of a quantifier of the input: the values of the input that
`up` gives of the variables of the query that `ω` matches with them, in `vars`, or defaults. -/
def pick (up : Value → Value) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (vars : List Binding) : List Param → List Value
  | [] => []
  | .Param x T :: ps =>
    (match uwitVar W ω x T with
      | some (y, k) => match lookup_var vars y with
        | .Ok v => if k matches .wrap _ then unwrapV v else up v
        | _ => dflt T
      | none => dflt T) :: pick up W ω vars ps

/-- Whether the parameter `p` of a quantifier of the input is of the integers, the Booleans or a
sort, and matched with a variable of `tps` that may stand for it, which a parameter of a sort
must be. -/
def pickOk (M : List (Id × List Ty × Id)) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) (p : Param) : Bool :=
  (pwitKind W (pparam p).2).isSome && match uwitVar W ω (pparam p).1 (pparam p).2 with
    | some (y, _) => tyOk M W (tps.lookup y) (pparam p).2
    | none => (witKind (pparam p).2).isSome

/-- Whether `e`, where it holds, is lowered to `b'`, which then holds, where the variables `tps`
of the query, which its quantifiers bind, are the parameters of the quantifiers of `e` that `ω`
matches with them. A quantifier of one parameter may also be lowered to `(=> true b')`, where
`b'` is its body at a variable of `tps`, as Inox lowers a quantifier to its instance at a
skolem, and a call of a function without type arguments to what its body is lowered to. -/
def trueCheck (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => lowersCheck S 1000 Γ e b' .any ||
    (match e, b' with
      | .Forall [.Param x _] _, .Implies (.BooleanLiteral true) b'' =>
        tps.any fun (k, _) => trueCheck S M ((x, k) :: ω) tps n Γ e b''
      | .FunctionInvocation f [] es, b' => match S.inl f with
        | some (ps, body) => S.tenv.isEmpty && ps.length == es.length &&
          trueCheck S M ω tps n (inlineCtx Γ ps es) body b'
        | none => false
      | _, _ => false) ||
    match e, b' with
    | .Forall ps body, b' =>
      ps.all (pickOk M S.wraps ω tps) && trueCheck S M ω tps n (uwctx Γ S.wraps ω ps) body b'
    | .Implies p q, .Or [na, b''] =>
      lowersCheck S 1000 Γ (.Not p) na .any && trueCheck S M ω tps n Γ q b''
    | .Or [a, q], .Or [a', b''] =>
      lowersCheck S 1000 Γ a a' .any && trueCheck S M ω tps n Γ q b''
    | _, _ => false

open Classical in
theorem forall_true {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr}
    (h : feval G O P fuel env (.Forall ps body) = .Ok (.BoolV true)) :
    ∀ vs, O.params_have_types P env vs ps = true →
      finstance G O P fuel env ps vs body = .Ok (.BoolV true) := by
  simp only [feval] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · next hx =>
        intro vs hvs
        have := of_decide_eq_true hx vs
        simp only [hvs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
        exact this
      · cases h

open Classical in
theorem forall_of_all {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr}
    (h : ∀ vs, O.params_have_types P env vs ps = true →
      finstance G O P fuel env ps vs body = .Ok (.BoolV true)) :
    feval G O P fuel env (.Forall ps body) = .Ok (.BoolV true) := by
  simp only [feval]
  split
  · next hx =>
    obtain ⟨vs, hvs⟩ := of_decide_eq_true hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
    rw [h vs hvs.1] at hvs
    cases hvs.2
  · split
    · next hx =>
      obtain ⟨vs, hvs⟩ := of_decide_eq_true hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
      rw [h vs hvs.1] at hvs
      cases hvs.2
    · split
      · rfl
      · next hx =>
        exfalso
        apply hx
        apply decide_eq_true
        intro vs
        cases hp : O.params_have_types P env vs ps
        · rfl
        · simp [h vs hp]

theorem witV_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type Q E v T = true := by
  rw [hO.has_type]
  unfold WitV at h
  split at h <;> simp_all

theorem has_witV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (witKind T).isSome = true) : WitV v T := by
  rw [hO.has_type] at h
  cases T <;> simp [witKind] at hk <;> cases v <;> simp_all [WitV]

theorem dflt_witV {T : Ty} (hk : (witKind T).isSome = true) : WitV (dflt T) T := by
  cases T <;> simp [witKind] at hk <;> simp [dflt, WitV]

/-- A value of the type `T` of a variable of the query that a universal quantifier binds: of the
integers or the Booleans, or of a sort without type arguments that the program `Q` types it of. -/
def UWitV (O : Oracle) (Q : Program) (v : Value) (T : Ty) : Prop :=
  WitV v T ∨ ∃ s', T = .ADTType s' [] ∧ ∃ E, O.has_type Q E v T = true

/-- The values of the input that `up` gives of values of the query: primitive values are
themselves, and a value of a sort of the program `P` of the query that `M` matches with a sort of
the input is lowered from one of that sort, of its kind. -/
structure UpOk (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (up : Value → Value) (M : List (Id × List Ty × Id)) : Prop where
  prim : ∀ v, IsPrim v = true → up v = v
  data : ∀ v' s Ts s' E E', (s, Ts, s') ∈ M → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    O.has_type Ps E (up v') (.ADTType s Ts) = true ∧ VR S.ctors C (up v') v' ∧
      Has S.kinds Cd (fieldKindOfTy (.ADTType s Ts)) (up v')
  /-- a value of the query of the datatype of the wrappers of a type parameter wraps an
  integer -/
  wrap : ∀ v' a c s' E', S.wraps a = some (c, s') → O.has_type P E' v' (.ADTType s' []) = true →
    ∃ i, v' = .ADTV c [] [.IntV i]

/-- The values `vs` of the parameters `ps` are of the kinds of the variables of the query that
stand for them, in `vars`, and lowered to their values. -/
def UOk (K : Id → Option Id) (C : Codes) (T : Id → Option (Id × List Ty × List LK))
    (Cd : Id → Value → Prop) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (vars : List Binding) : List Param → List Value → Prop
  | .Param x U :: ps, v :: vs => (∀ y k, uwitVar W ω x U = some (y, k) → Has T Cd k v ∧
      ∃ v', VK K C k v v' ∧ lookup_var vars y = .Ok v') ∧ UOk K C T Cd W ω vars ps vs
  | _, _ => True

theorem pick_spec {O : Oracle} {Ps Q : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound)
    (hU : UpOk O Ps Q S C Cd up M) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T) :
    ∀ {ps : List Param} {E : Env}, env_types E = [] → ps.all (pickOk M S.wraps ω tps) = true →
      O.params_have_types Ps E (pick up S.wraps ω vars ps) ps = true ∧
        UOk S.ctors C S.kinds Cd S.wraps ω vars ps (pick up S.wraps ω vars ps)
  | [], E, _, _ => by
    rw [hO.params_have_types]
    exact ⟨rfl, by simp [pick, UOk]⟩
  | .Param x T :: ps, E, hty, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    simp only [pickOk, pparam, Bool.and_eq_true] at hp
    obtain ⟨-, hw⟩ := hp
    -- the value of the parameter, of its type, and what it stands for
    have hhead : ∃ v, pick up S.wraps ω vars (.Param x T :: ps) = v :: pick up S.wraps ω vars ps ∧
        O.has_type Ps E v T = true ∧ ∀ y k, uwitVar S.wraps ω x T = some (y, k) →
          Has S.kinds Cd k v ∧ ∃ v', VK S.ctors C k v v' ∧ lookup_var vars y = .Ok v' := by
      cases hv : uwitVar S.wraps ω x T with
      | none =>
        rw [hv] at hw
        exact ⟨dflt T, by simp [pick, hv], witV_has hO (dflt_witV hw), fun _ _ h => by cases h⟩
      | some yk =>
        obtain ⟨y, k⟩ := yk
        rw [hv] at hw
        have hvx := hv
        unfold uwitVar at hvx
        split at hvx
        · next y1 k1 hy1 hk1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hvx
          obtain ⟨rfl, rfl⟩ := hvx
          cases heq : tps.lookup y1 with
          | none => simp [tyOk, heq] at hw
          | some T' =>
          simp only [tyOk, heq, Bool.or_eq_true] at hw
          rcases hw with (hw | hw) | hw
          · obtain ⟨rfl, hT⟩ := witTyEq_eq hw
            obtain ⟨v, hl, hwv⟩ := htps y1 T' heq (by rcases hT with rfl | rfl <;> rfl)
            have hwv' : WitV v T' := by
              rcases hwv with hwv | ⟨s', he, _⟩
              · exact hwv
              · rcases hT with rfl | rfl <;> cases he
            have hp : IsPrim v = true := by
              rcases hT with rfl | rfl <;> cases v <;> simp [WitV] at hwv' <;> rfl
            have hk : k1 = .int ∨ k1 = .prim := by
              rcases hT with rfl | rfl <;> simp [pwitKind, uwitKind, witKind] at hk1 <;>
                simp [← hk1]
            refine ⟨v, ?_, witV_has hO hwv', fun y' k' h => ?_⟩
            · rcases hk with rfl | rfl <;> simp [pick, hv, hl, hU.prim v hp]
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rcases hT with rfl | rfl <;> simp [pwitKind, uwitKind, witKind] at hk1 <;> subst hk1 <;>
              cases v <;> simp [WitV] at hwv'
            · exact ⟨.int _, _, vk_of_vr rfl (.prim rfl), hl⟩
            · exact ⟨.prim rfl, _, vk_of_vr rfl (.prim rfl), hl⟩
          · unfold dataTyOk at hw
            split at hw
            · next s' s Ts =>
              obtain ⟨v, hl, hwv⟩ := htps y1 (.ADTType s' []) heq (by simp [uwitKind])
              rcases hwv with hwv | ⟨s'', he, E', ht⟩
              · cases v <;> simp [WitV] at hwv
              cases he
              have hm : (s, Ts, s') ∈ M := by
                simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
                obtain ⟨⟨a, Us, b⟩, hm, ⟨rfl, he⟩, rfl⟩ := hw
                have := Inox.Lowered.tyEq_eq _ _ _ he
                simp only [Ty.ADTType.injEq] at this
                obtain ⟨-, rfl⟩ := this
                exact hm
              obtain ⟨a, b, c⟩ := hU.data v s Ts s' E E' hm hty ht
              have hk : k1 = fieldKindOfTy (.ADTType s Ts) := by
                cases Ts <;> simp [pwitKind, uwitKind, fieldKindOfTy] at hk1 ⊢ <;> exact hk1.symm
              subst hk
              have hnw : ¬ (fieldKindOfTy (.ADTType s Ts) matches .wrap _) := by
                cases Ts <;> simp [fieldKindOfTy]
              refine ⟨up v, by simp [pick, hv, hl, hnw], a, fun y' k' h => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨c, v, vk_of_vr (fieldKindOfTy_plain _) b, hl⟩
            · cases hw
          · unfold wrapTyOk at hw
            split at hw
            · next s' a =>
              cases hW : S.wraps a with
              | none => simp [hW] at hw
              | some cs =>
                obtain ⟨c, s0⟩ := cs
                simp only [hW, beq_iff_eq] at hw
                subst hw
                simp only [pwitKind, hW, Option.map_some, Option.some.injEq] at hk1
                subst hk1
                obtain ⟨v, hl, hwv⟩ := htps y1 (.ADTType s0 []) heq (by simp [uwitKind])
                rcases hwv with hwv | ⟨s'', he, E', ht⟩
                · cases v <;> simp [WitV] at hwv
                cases he
                obtain ⟨i, rfl⟩ := hU.wrap _ a c s0 E' hW ht
                refine ⟨.IntV i, by simp [pick, hv, hl, unwrapV], ?_, fun y' k' h => ?_⟩
                · rw [hO.has_type]
                  simp [hty, lookup_type]
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨.wrap i, _, ⟨i, [], rfl, rfl⟩, hl⟩
            · cases hw
        · cases hvx
    obtain ⟨v, hpick, hv, hl⟩ := hhead
    obtain ⟨ih1, ih2⟩ := pick_spec (E := env_bind E x v) hO hU htps
      (by cases E; simpa [env_bind, env_types] using hty) hr
    rw [hpick]
    refine ⟨?_, hl, ih2⟩
    rw [hO.params_have_types]
    simp only [Bool.and_eq_true]
    exact ⟨hv, ih1⟩

theorem envOk_uwctx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {W : Id → Option (Id × Id)} {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} :
    ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding},
    EnvOk G O P K C T Cd B Γ (.Env tys vars) env' →
    bind_all (param_ids ps) vs = .Ok bs → UOk K C T Cd W ω (env_vars env') ps vs →
    EnvOk G O P K C T Cd B (uwctx Γ W ω ps) (.Env tys (append_env bs vars)) env'
  | [], vs, bs, vars, h, hb, _ => by
    cases vs with
    | nil =>
      simp only [param_ids, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact h
    | cons _ _ => simp [param_ids, bind_all] at hb
  | .Param _ _ :: _, [], _, _, _, hb, _ => by simp [param_ids, bind_all] at hb
  | .Param x U :: ps, v :: vs, bs, vars, h, hb, hn => by
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      have ih := envOk_uwctx h hbs' hn.2
      intro z y k hz
      simp only [uwctx, bindCtx] at hz
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true] at hz
        obtain ⟨⟨y0, k0⟩, hw, he⟩ := Option.map_eq_some_iff.mp hz
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hk, v', hvk, hl⟩ := hn.1 y0 _ hw
        exact ⟨v, by simp [env_vars, append_env, lookup_var], hk, v', hvk,
          fun _ _ => by simp only [feval]; exact hl⟩
      · simp only [hzx, ite_false] at hz
        obtain ⟨w, h1, h2, w', h3, h4⟩ := ih z y k hz
        refine ⟨w, ?_, h2, w', h3, h4⟩
        simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
        exact h1
    · cases hb
    · cases hb

theorem pht_len {O : Oracle} {Q : Program} (hO : O.Sound) :
    ∀ {ps : List Param} {ws : List Value} {E : Env}, O.params_have_types Q E ws ps = true →
      (param_ids ps).length = ws.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by rw [hO.params_have_types] at h; simp at h
  | .Param _ _ :: _, [], _, h => by rw [hO.params_have_types] at h; simp at h
  | .Param _ _ :: _, _ :: _, _, h => by
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    simp [param_ids, pht_len hO h.2]

theorem has_uwitV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (uwitKind T).isSome = true) : UWitV O Q v T := by
  cases T with
  | ADTType s args =>
    cases args with
    | nil => exact .inr ⟨s, rfl, E, h⟩
    | cons _ _ => simp [uwitKind, witKind] at hk
  | _ => exact .inl (has_witV hO h (by simpa [uwitKind] using hk))

theorem tps_spec {O : Oracle} {Q : Program} (hO : O.Sound) (vars : List Binding) :
    ∀ {ps : List Param} {ws : List Value} {bs : List Binding} {E : Env},
      O.params_have_types Q E ws ps = true → bind_all (param_ids ps) ws = .Ok bs →
      ∀ y T, (ps.map pparam).lookup y = some T → (uwitKind T).isSome = true →
        ∃ v, lookup_var (append_env bs vars) y = .Ok v ∧ UWitV O Q v T
  | [], _, _, _, _, _, y, T, h, _ => by simp at h
  | .Param _ _ :: _, [], _, _, h, _, _, _, _, _ => by rw [hO.params_have_types] at h; simp at h
  | .Param x U :: ps, w :: ws, bs, E, h, hb, y, T, hl, hk => by
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      by_cases hyx : y = x
      · subst hyx
        simp only [List.map_cons, pparam, List.lookup, beq_self_eq_true,
          Option.some.injEq] at hl
        subst hl
        exact ⟨w, by simp [append_env, lookup_var], has_uwitV hO h.1 hk⟩
      · have hl' : (ps.map pparam).lookup y = some T := by
          have hne : (y == x) = false := by simp [hyx]
          simp only [List.map_cons, pparam, List.lookup, hne] at hl
          exact hl
        obtain ⟨v, h1, h2⟩ := tps_spec hO vars h.2 hbs' y T hl' hk
        exact ⟨v, by simpa [append_env, lookup_var, hyx] using h1, h2⟩
    · cases hb
    · cases hb

theorem envOk_shadow {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)} {env : Env}
    {tys : List TypeBinding} {vars : List Binding} {ids : List Id} {ws : List Value}
    {bs : List Binding} (h : EnvOk G O P K C T Cd B Γ env (.Env tys vars))
    (hb : bind_all ids ws = .Ok bs) :
    EnvOk G O P K C T Cd B (shadow Γ ids) env (.Env tys (append_env bs vars)) := by
  intro z y k hz
  unfold shadow at hz
  split at hz
  · next y0 k0 hΓz =>
    split at hz
    · cases hz
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
      refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
      have := h4 f hf
      simp only [feval, env_vars] at this ⊢
      rw [lookup_bind_not vars hb hy]
      exact this
  · next i k0 hΓz =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
    refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
    have := h4 f hf
    simp only [feval] at this ⊢
    exact this
  · cases hz

/-- Where `e` holds, what `trueCheck` lowers it to holds, where the variables of the query that
its quantifiers bind are of values of their types. -/
theorem true_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hS0 : S.tenv = []) (hNR : S.urefs = [])
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk O Ps P S C Cd up M)
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      env_types env = [] → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
      trueCheck S M ω tps n Γ e b' = true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true) →
      ∀ f, max (max fuel 0 + 2) B ≤ f → feval G O P f env' b' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, h, _ => by simp [trueCheck] at h
  | n + 1, Γ, env, e, b', fuel, hty, hE, h, he => by
    unfold trueCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨_, v', rv, hm⟩ :=
        lowers_eval0U hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR fuel.toNat ((lowers_sound
            _ 1000).1 _ _ _
            _ h)
        B env env' hE fuel (Int.self_le_toNat fuel) _ he
      rw [vr_bool rv] at hm
      exact hm
    · split at h
      · next x T0 body0 b'' =>
        obtain ⟨⟨k, T1⟩, -, hk⟩ := List.any_eq_true.mp h
        have e2 := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU
          (ω := (x, k) :: ω) htps n Γ env _ b'' fuel hty hE hk he
        intro f hf
        simp [feval, feval_bool, e2 f hf]
      · next b0 f es =>
        split at h
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨h0, hl⟩, hb⟩ := h
          obtain ⟨tparams, hFS⟩ := hInl f ps body hinl
          simp only [feval] at he
          split at he
          · next vs hvs =>
            obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS he
            have hE' : EnvOk G O P S.ctors C S.kinds Cd B (inlineCtx Γ ps es)
                (Env.Env (bind_types tparams [] (env_types env)) bs) env' := by
              intro p y k' hp
              unfold inlineCtx at hp
              split at hp
              · next x hx =>
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hE x y k' hp
                simp only [feval, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
                simp only [feval, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
                  fun _ _ => by simp only [feval]⟩
              · cases hp
            have hty' : env_types (Env.Env (bind_types tparams [] (env_types env)) bs) = [] := by
              cases tparams <;> rfl
            intro f' hf'
            exact true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU
              (ω := ω) htps n _ _ body _ (fuel - 1) hty' hE' hb hbody f' (by omega)
          · cases he
          · cases he
        · cases h
      · cases h
    · split at h
      · next _ ps body =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hall, hr⟩ := h
        obtain ⟨hp, hn⟩ := pick_spec (E := env) hO hU htps hty hall
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok (forall_true he _ hp)
        have hE' := envOk_uwctx (ω := ω) hE hbs hn
        rw [hx] at hb
        exact true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps n _ _ body b'
            fuel
          (by simpa [env_types] using hty) hE' hr hb
      · next p q na b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hna, hq⟩ := h
        intro f hf
        simp only [feval] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, e1⟩ :=
            lowers_eval0U hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ hna)
            B env env' hE fuel (Int.self_le_toNat fuel) _ (not_of (Lowered.eval_bool_ok hc))
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            simp only [dite_true] at he
            split at he
            · next d hd =>
              cases he
              have e2 := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps n Γ
                  env q b'' fuel
                  hty hE hq
                (Lowered.eval_bool_ok hd) f hf
              simp only [feval]
              rw [feval_or, feval_or]
              simp [feval_bool, e1 f hf, e2]
            · cases he
            · cases he
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            simp only [feval]
            rw [feval_or]
            simp [feval_bool, e1 f hf]
        · cases he
        · cases he
      · next a q a' b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hq⟩ := h
        intro f hf
        simp only [feval] at he
        rw [feval_or] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, e1⟩ :=
            lowers_eval0U hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ ha)
            B env env' hE fuel (Int.self_le_toNat fuel) _ (Lowered.eval_bool_ok hc)
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            simp only [feval]
            rw [feval_or]
            simp [feval_bool, e1 f hf]
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            rw [feval_or] at he
            split at he
            · next d hd =>
              cases d with
              | true =>
                have e2 := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps n
                    Γ env q b'' fuel hty hE hq (Lowered.eval_bool_ok hd) f hf
                simp only [feval]
                rw [feval_or, feval_or]
                simp [feval_bool, e1 f hf, e2]
              | false =>
                simp only [Bool.false_eq_true, dite_false] at he
                rw [feval_or] at he
                cases he
            · cases he
            · cases he
        · cases he
        · cases he
      · cases h

/-- Whether the values of `e` are Booleans: a universal quantifier, or a call of a function
without type arguments that is inlined, whose body is one. -/
def boolShaped (S : LSig) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .Forall _ _ => true
  | n + 1, .FunctionInvocation f [] es => match S.inl f with
    | some (ps, body) => S.tenv.isEmpty && ps.length == es.length && boolShaped S n body
    | none => false
  | _ + 1, _ => false

theorem forall_bool {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr} {v : Value}
    (h : feval G O P fuel env (.Forall ps body) = .Ok v) : ∃ b, v = .BoolV b := by
  simp only [feval] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h

theorem boolShaped_bool {O : Oracle} {Ps : Program} {S : LSig}
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps) :
    ∀ (n : Nat) (env : Env) (e : Expr) (fuel : Int) (v : Value), boolShaped S n e = true →
      feval noGraph O Ps fuel env e = .Ok v → ∃ b, v = .BoolV b
  | 0, _, _, _, _, h, _ => by simp [boolShaped] at h
  | n + 1, env, e, fuel, v, h, he => by
    cases e with
    | Forall _ _ => exact forall_bool he
    | FunctionInvocation f tps es =>
      cases tps with
      | cons => simp [boolShaped] at h
      | nil =>
      simp only [boolShaped] at h
      cases hinl : S.inl f with
      | none => simp [hinl] at h
      | some pb =>
        obtain ⟨ps, body⟩ := pb
        simp only [hinl, Bool.and_eq_true] at h
        obtain ⟨tparams, hFS⟩ := hInl f ps body hinl
        simp only [feval] at he
        split at he
        · next vs hvs =>
          obtain ⟨-, bs, -, hbody⟩ := fcall_inv rfl hFS he
          exact boolShaped_bool hInl n _ body _ v h.2 hbody
        · cases he
        · cases he
    | _ => simp [boolShaped] at h

/-- The variables that are conjuncts of `qs`. -/
def varConjs (qs : List Expr) : List Id := qs.filterMap fun
  | .Variable y => some y
  | _ => none

/-- Whether the constraint `q`, where it holds, is lowered to `q'`, which then holds, through the
`let`s of `Δ`: a variable `x` of `Δ`, bound to `a` where `Γx` lowers the variables, is lowered to
what `trueCheck` lowers `a` to where `x` holds, as where it is a conjunct, and an equality of two
of them, one of which holds, as the variables `K`, which are conjuncts, do, to the equality of
what `trueCheck` lowers them to. -/
def letsCheck (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) :
    Nat → (Id → Option (Expr × LK)) → List (Id × (Id → Option (Expr × LK)) × Expr) →
      List Id → Expr → Expr → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, Γ, Δ, K, q, q' =>
    lowersCheck S 1000 Γ q q' .any ||
    match q, q' with
    | .Let x a b, q' =>
      letsCheck S M ω tps n (bindCtx Γ x none) ((x, Γ, a) :: Δ.filter (·.1 != x))
        (K.filter (· != x)) b q'
    | .And qs, .And qs' => qs.length == qs'.length &&
      (qs.zip qs').all fun (a, a') => letsCheck S M ω tps n Γ Δ (K ++ varConjs qs) a a'
    | .Variable x, q' => match Δ.find? (·.1 == x) with
      | some (_, Γx, a) => trueCheck S M ω tps 1000 Γx a q'
      | none => false
    | .Equals (.Variable x) (.Variable y), .Equals a' b' =>
      (K.contains x || K.contains y) && match Δ.find? (·.1 == x), Δ.find? (·.1 == y) with
        | some (_, Γx, ax), some (_, Γy, ay) =>
          boolShaped S 1000 ax && boolShaped S 1000 ay &&
            trueCheck S M ω tps 1000 Γx ax a' && trueCheck S M ω tps 1000 Γy ay b'
        | _, _ => false
    | _, _ => false

/-- The conjuncts of a conjunction. -/
def andArgs : Expr → Option (List Expr)
  | .And qs => some qs
  | _ => none

/-- Whether the constraint `q` of the input is lowered to the expression `q'` of the query where
it holds: as an expression (`lowersCheck`), as the assumption that it holds, `(assume q' true)`,
conjunct by conjunct, or, the negation of an implication, as the conjunction of its premise and
of the negation of its conclusion, or as a conjunction of what expressions that hold where it
does (`conjs`) are lowered to. A disjunction is lowered to a disjunction whose disjuncts before
the last are what those of `q` are lowered to, and whose last is lowered from the last of `q` where
it holds; anything that holds, a call of a function whose body is a quantifier among them, may be
lowered to a quantifier (`trueCheck`). The query may also assume what an expression of `T`, which
holds, is lowered to. -/
def holdsCheck (S : LSig) (Pi : Program) (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK))
    (T : List Expr) (ω : List (Id × Id)) (X : List Expr) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, q, q' =>
    lowersCheck S 1000 Γ q q' .any ||
    (andArgs q').any (fun qs' =>
      qs'.all fun a' => (conjs 1000 q).any fun a => holdsCheck S Pi M Γ T ω X n a a') ||
    match q, q' with
    | q, .Assume p (.BooleanLiteral true) => holdsCheck S Pi M Γ T ω X n q p
    | q, .Assume p b' =>
      holdsCheck S Pi M Γ T ω X n q b' && T.any fun e => lowersCheck S 1000 Γ e p .any
    | .And qs, .And qs' =>
      qs.length == qs'.length && (qs.zip qs').all fun (a, a') => holdsCheck S Pi M Γ T ω X n a a'
    | .Or [a], .Or [a'] => holdsCheck S Pi M Γ T ω X n a a'
    | .Or (a :: qs), .Or (a' :: qs') =>
      lowersCheck S 1000 Γ a a' .any && holdsCheck S Pi M Γ T ω X n (.Or qs) (.Or qs')
    | .Not (.Implies a b), .And [a', b'] =>
      holdsCheck S Pi M Γ T ω X n a a' && holdsCheck S Pi M Γ T ω X n (.Not b) b'
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S 1000 Γ c c' .any && holdsCheck S Pi M Γ T ω X n a a' &&
        holdsCheck S Pi M Γ T ω X n b b'
    | q, .Forall ps' b' =>
      S.urefs.isEmpty && ps'.all (fun p => (uwitKind (pparam p).2).isSome) &&
        trueCheck S M ω (ps'.map pparam) 1000 (shadow Γ (param_ids ps')) q b'
    | .Not (.Forall ps body), .Not b' =>
      X.any (Inox.Lowered.exprEq 1000 (.Forall ps body)) &&
        falseCheck S Pi ω 1000 Γ (.Forall ps body) b'
    | .Not (.FunctionInvocation f [] es), .Not b' =>
      X.any (Inox.Lowered.exprEq 1000 (.FunctionInvocation f [] es)) && match S.inl f with
        | some (ps, body) =>
          ps.length == es.length && falseCheck S Pi ω 1000 (inlineCtx Γ ps es) body b'
        | none => false
    | .Let x a b, .And [.Equals a1 a2, b'] =>
      (Inox.Simplified.subst x a 1000 b).any (Inox.Lowered.exprEq 1000 · b) &&
        Inox.Lowered.exprEq 1000 a1 a2 &&
        (lowersCheck S 1000 Γ a a1 .int || lowersCheck S 1000 Γ a a1 .prim) &&
        holdsCheck S Pi M Γ T ω X n b b'
    | _, _ => false

/-- The quantifiers of the constraint `q`, and the calls of functions, whose negations
`holdsCheck` may find where `q` holds. -/
def topEx : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, .And qs => qs.flatMap (topEx n)
  | n + 1, .Not (.Implies a b) => topEx n a ++ topEx n (.Not b)
  | n + 1, .IfExpr _ a b => topEx n a ++ topEx n b
  | n + 1, .Or qs => qs.flatMap (topEx n)
  | _ + 1, .Not (.Forall ps b) => [.Forall ps b]
  | _ + 1, .Not (.FunctionInvocation f tps es) => [.FunctionInvocation f tps es]
  | _ + 1, _ => []

/-- The quantifiers of the constraints of the input whose negations may hold. -/
def Link.exs (R : InputRead) : List Expr := R.final.flatMap (topEx 1000)

/-- The variables of the query that witness the parameters of those, with their types. -/
def Link.wkeys (L : Link) (R : InputRead) : List (Id × Ty) :=
  (Link.exs R).flatMap (witKeysC R.funs L.ω)

/-- Whether the variable `y` of the query, which witnesses a parameter of a sort, witnesses one
of a negated quantifier that is a constraint of the input, which then has a witness. -/
def adtWitOk (R : InputRead) (L : Link) (y : Id) : Bool :=
  R.final.any fun
    | .Not (.Forall ps _) => (keysOf L.ω ps).any (·.1 == y)
    | _ => false

/-- Whether the variable `y` of the query is negated in `Qt`. -/
def negated (Qt : List Expr) (y : Id) : Bool :=
  Qt.any fun | .Not (.Variable z) => z == y | _ => false

/-- An expression of the query that no constraint of the input is lowered to, but that values of
the variables of the query make true whatever the values of those of the input: `true`, or a
Boolean variable of the query that is matched with no variable of the input, or its negation,
when the variable isn't also negated, in which case it is false. -/
def litOk (L : Link) (W : List (Id × Ty)) (Γt : List (Id × Ty)) (Qt : List Expr) :
    Expr → Bool
  | .BooleanLiteral true => true
  | .Variable y => L.pre y == none && (W.lookup y).isNone && Γt.any (·.1 == y) && !negated Qt y &&
    (Γt.lookup y matches some .BooleanType)
  | .Not (.Variable y) => L.pre y == none && (W.lookup y).isNone && Γt.any (·.1 == y) &&
    (Γt.lookup y matches some .BooleanType)
  | _ => false

/-- The variables of the query of the integers that are matched with no variable of the input,
which may be the skolems of quantifiers of the input that hold (`letsCheck`). -/
def skolemVars (L : Link) (Γt : List (Id × Ty)) : List (Id × Ty) :=
  Γt.filter fun (y, T) => L.pre y == none && (T matches .IntegerType)

/-- The expression `e` of the input with the constructors, the fields and the functions that `κ`,
`σ` and `φ` match, `n` deep, and without type arguments. -/
def renameE (κ σ φ : List (Id × Id)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := renameE κ σ φ n
    match e with
    | .IsConstructor a c => .IsConstructor (r a) ((κ.lookup c).getD c)
    | .ADT c _ es => .ADT ((κ.lookup c).getD c) [] (es.map r)
    | .ADTSelector a f => .ADTSelector (r a) ((σ.lookup f).getD f)
    | .FunctionInvocation f _ es => .FunctionInvocation ((φ.lookup f).getD f) [] (es.map r)
    | .IfExpr c a b => .IfExpr (r c) (r a) (r b)
    | .Not a => .Not (r a)
    | .And es => .And (es.map r)
    | .Or es => .Or (es.map r)
    | .Implies a b => .Implies (r a) (r b)
    | .Equals a b => .Equals (r a) (r b)
    | .Let x a b => .Let x (r a) (r b)
    | .Plus a b => .Plus (r a) (r b)
    | .Minus a b => .Minus (r a) (r b)
    | .Times a b => .Times (r a) (r b)
    | .LessThan a b => .LessThan (r a) (r b)
    | .GreaterThan a b => .GreaterThan (r a) (r b)
    | .LessEquals a b => .LessEquals (r a) (r b)
    | .GreaterEquals a b => .GreaterEquals (r a) (r b)
    | e => e

/-- The body of the function of the program of Logos that the function `s` of the query, which
no equation defines, is: that of the function of the input that is matched with it, with the
parameters named after those of `s` and the names that `L` matches (`renameE`). -/
def freeBody (R : InputRead) (L : Link) (s : Sig) : Option Expr :=
  match L.φ.find? (·.2 == s.name) with
  | some (f, _) => match lookup_fun R.funs f with
    | .Ok (.FunDef _ _ ps b) =>
      if ps.length == s.params.length then
        ((ps.zip s.params).foldlM (m := Option)
          (fun e (x, y, _) => Inox.Simplified.subst x (.Variable y) 1000 e)
          b).map (renameE L.κ L.σ L.φ 1000)
      else none
    | _ => none
  | none => none

/-- The bodies of the functions of the query that no equation defines. -/
def freeBodies (R : InputRead) (r : TermSteps) (L : Link) : List Expr :=
  (freeSigs r).map fun s => ((freeBody R L s).getD (.BooleanLiteral true))

/-- The refinements of the fields of the constructors of Logos: those of the fields of the
constructors of the input that `κ` and `σ` match with them, at the type arguments of the values
that are lowered to them (`targs`). -/
def Link.refinements (L : Link) (R : InputRead) : List Refinement :=
  R.ctors.flatMap fun
    | .Constructor c s fs => match L.κ.lookup c with
      | some c' =>
        -- the fields at the type arguments of the values lowered to `c'`, whose refinements
        -- may come from the type arguments, as that of `head : A` at `A = {y | y > 0}`
        let tps := match lookup_sort R.sorts s with
          | .Ok (.Sort _ tps _ _) => tps
          | _ => []
        fs.filterMap fun
        | .Param f T => match Inox.Simplified.substTy (tps.zip (L.targs R c')) T with
          | .RefinementType y _ p => (L.σ.lookup f).map fun f' => (c', f', y, p)
          | _ => none
      | none => []

/-- The program of Logos, with the functions that no equation defines lowered from the input,
and the equality of functions of the input. -/
def linkProgram (R : InputRead) (r : TermSteps) (L : Link) : Program :=
  programWithR (dataOf r) (L.refinements R) r.equations
    (freeDefs (freeSigs r) (freeBodies R r L)) R.funEq

/-- The function `f` of the input is lowered to the function `g` of `P`. -/
def funCheck (S : LSig) (fs P : List FunDef) (f g : Id) (ks : List LK) (k : LK) : Bool :=
  match lookup_fun fs f, lookup_fun P g with
  | .Ok (.FunDef f0 tp ps b), .Ok (.FunDef g0 tp' ps' b') =>
    f0 == f && g0 == g && tp'.isEmpty && decide ps'.Nodup &&
      ps.length == ks.length && ps'.length == ks.length &&
      lowersCheck (S.scope f tp) 1000 (paramsCtx ps ps' ks) b b' k
  | _, _ => false

/-- The fields `fs'` are those of `F` of the fields `fs`, position by position. -/
def fieldsOkB (F : Id → Option Id) : List Id → List Id → Bool
  | [], [] => true
  | f :: fs, f' :: fs' => F f == some f' && fieldsOkB F fs fs'
  | _, _ => false

theorem fieldsOk_of {F : Id → Option Id} : ∀ {fs fs' : List Id}, fieldsOkB F fs fs' = true →
    FieldsOk F fs fs'
  | [], [], _ => trivial
  | f :: fs, f' :: fs', h => by
    simp only [fieldsOkB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, fieldsOk_of h.2⟩
  | [], _ :: _, h => by simp [fieldsOkB] at h
  | _ :: _, [], h => by simp [fieldsOkB] at h

/-- The sort `s` of the sorts `ss` has no invariant. -/
def noInv (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort s0 _ none _) => s0 == s
  | _ => false

/-- The constructor `c` of the input is the constructor `c'` of `cs'`, with the fields of `S`
at the same positions, both of sorts without invariants. -/
def ctorCheck (S : LSig) (cs : List Constructor) (ss : List ADTSort) (cs' : List Constructor)
    (ss' : List ADTSort) (c c' : Id) : Bool :=
  match lookup_ctor cs c, lookup_ctor cs' c' with
  | .Ok (.Constructor c0 s fs), .Ok (.Constructor c1 s' fs') =>
    c0 == c && c1 == c' && noInv ss' s' &&
      fieldsOkB S.fields (fieldNames fs) (fieldNames fs')
  | _, _ => false

theorem fieldKinds_of {F : Id → Option (Id × LK)} {K : Param → LK} {s : Id} :
    ∀ {fs : List Param}, fs.all (fieldKindOk F K s) = true → FieldKinds F s fs (fs.map K)
  | [], _ => trivial
  | .Param f T :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨fieldKindOk_eq h.1, fieldKinds_of h.2⟩

theorem fieldKinds_subst {F : Id → Option (Id × LK)} {s : Id} (σ : List (Id × Ty)) :
    ∀ {fs : List Param} {ks : List LK},
      FieldKinds F s (Inox.Simplified.substParams σ fs) ks → FieldKinds F s fs ks
  | [], [], _ => trivial
  | .Param _ _ :: _, _ :: _, h => ⟨h.1, fieldKinds_subst σ h.2⟩
  | [], _ :: _, h | .Param _ _ :: _, [], h => h.elim

theorem fieldKinds_instFields {L : Link} {R : InputRead} {F : Id → Option (Id × LK)} {s : Id}
    {fs : List Param} {ks : List LK} (h : FieldKinds F s (L.instFields R s fs) ks) :
    FieldKinds F s fs ks := by
  unfold Link.instFields at h
  split at h
  · exact fieldKinds_subst _ h
  · exact h

theorem ctorOf_of {cs : List Constructor} {ss : List ADTSort} {c s : Id} {fs : List Param}
    {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs)) (hs : noInv ss s = true) :
    CtorOf c fs (.Program fns cs ss is eqm ft) := by
  unfold noInv at hs
  split at hs
  · next s0 tps eq h =>
    simp only [beq_iff_eq] at hs
    subst hs
    exact ⟨s0, tps, eq, hc, h⟩
  · cases hs

/-- The uninterpreted functions that definitions call and the query calls, without type
parameters, have the functions of no parameters `υ` gives, distinct, which give integers, which
no equation defines and the lowering doesn't call otherwise, and the functions that `ψ` gives,
which `appCheck` checks. -/
def unintsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  decide (L.υ.map Prod.snd).Nodup &&
  L.υ.all fun (f, c) =>
    (R.unintTys.find? (·.1 == f)).any (fun (_, tps, _) => match L.θs.lookup f with
      | none => tps.isEmpty
      | some θ => θ.length == tps.length && (L.fieldFnTy R f).isNone) &&
    (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
    (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
    L.ψr.all (·.2 != c) &&
    (freeSigs r).any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType

/-- The link `L` without the variables that the query doesn't have, and without the constructors
and the uninterpreted functions that the check of their own entries refuses, which the input then
doesn't use: a witness names
every constructor and uninterpreted function of the input, which the constraints may not need. -/
def Link.prune (R : InputRead) (r : TermSteps) (L : Link) : Link :=
  let S := L.sig R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  { L with
    ρ := L.ρ.filter fun (_, y) => Γt.any (·.1 == y)
    κ := L.κ.filter fun (c, _) => match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true
    υ := L.υ.filter fun (f, c) =>
      (R.unintTys.find? (·.1 == f)).any (fun (_, tps, _) => match L.θs.lookup f with
        | none => tps.isEmpty
        | some θ => θ.length == tps.length && (L.fieldFnTy R f).isNone) &&
      (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
      (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
      (freeSigs r).any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType }

/-- The functions of the equations that merge maps, with the functions that their bodies call. -/
def mergesOf (r : TermSteps) : List (Id × Id × Id) :=
  (r.equations.map funOf).filterMap fun fd => match fd with
    | .FunDef g _ _ _ => (Inox.MergeFn.mergeShape fd).map fun (h, c, _) => (g, h, c)

/-- The function `g` of the equations merges maps, with `h` and `c`: its body is
`Inox.MergeFn.mergeBody`, the keys are of a datatype of wrapped integers, `h` is a free function
of a code, a set and two maps to a map of their types, `c` a free function of no parameters of
an integer, and nothing else gives them graphs or bodies. -/
def mergeCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Id × Id → Bool
  | (g, h, c) =>
  let D := dataOf r
  (sigsOf r.equations).any (·.name == g) &&
  (match lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) g with
   | .Ok (.FunDef g0 tps ps b) => g0 == g &&
     match Inox.MergeFn.mergeShape (.FunDef g0 tps ps b) with
     | some (h', c', p1, p2, p3, x, .ADTType k []) =>
       h' == h && c' == c && x != p1 && x != p2 && x != p3 && p1 != p2 && p1 != p3 && p2 != p3 &&
       D.all (fun d => d.name != k || d.ctors.all fun cf => cf.2 matches [(_, .IntegerType)]) &&
       (D.flatMap (ctorsOfDataR (L.refinements R))).all (fun
         | .Constructor _ s ps => s != k || ps matches [.Param _ .IntegerType]) &&
       (freeSigs r).any (fun s => s.name == h && match s.params.map Prod.snd, s.ret with
         | [.IntegerType, .SetType (.ADTType k1 []), .MapType (.ADTType k2 []) B1,
             .MapType (.ADTType k3 []) B2], .MapType (.ADTType k4 []) B3 =>
           k1 == k && k2 == k && k3 == k && k4 == k && Inox.Lowered.tyEq 100 B1 B3 &&
             Inox.Lowered.tyEq 100 B2 B3
         | _, _ => false)
     | _ => false
   | _ => false) &&
  (freeSigs r).any (fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType) &&
  h != c && (L.appTy R h).isNone && (L.appTy R c).isNone &&
  L.υ.all (fun p => p.2 != h && p.2 != c) && L.mg.all (·.2.1 != c) &&
  L.φ.all (fun p => p.2 != h && p.2 != c) &&
  (sigsOf r.equations).all (fun s => s.name != h && s.name != c)

/-- The free function `g` of the query is one that constant maps of keys of the type `K` and
values of the type `V` are lowered to calls of: a function of a value of `V` to a map of these
types, of the fragment, that nothing else gives a graph or a body. -/
def constCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Ty × Ty → Bool
  | (g, K, V) =>
  (freeSigs r).any (fun s => s.name == g &&
    (match s.params.map Prod.snd with
      | [V'] => Inox.Lowered.tyEq 100 V' V
      | _ => false) &&
    match s.ret with
    | .MapType K' V' => Inox.Lowered.tyEq 100 K' K && Inox.Lowered.tyEq 100 V' V
    | _ => false) &&
  (kind (dataOf r) (.MapType K V)).isSome && (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.2.1 != g && m.2.2 != g) && L.φ.all (·.2 != g) &&
  (sigsOf r.equations).all (·.name != g)

/-- The link that the checks are of: that of the certificate's lowering witness where it has
one, and the one that `pairs` finds otherwise, with the witnesses of the parameters of quantifiers
that the certificate gives (`readWitnesses`) in place of those that `pairs` finds. Any link will do for the theorem
(`no_input_solution`): a wrong one makes the checks fail. -/
def Link.choose (certificate : Sexp) (checked : Checked) (R : InputRead) (r : TermSteps) : Link :=
  -- the witnesses of the parameters of quantifiers that the certificate gives, before those that
  -- `pairs` finds
  let T := readWitnesses certificate checked
  let F := Link.found R r
  let F := { F with vars := T ++ F.vars.filter fun (x, _) => T.all (·.1 != x) }
  let L := match readLowering certificate checked with
    | some W => Link.prune R r (Link.ofWitness R r W F)
    | none => Link.ofNames R r F
  -- the free functions that Logos reads the constant arrays with
  let cs := (freeSigs r).filterMap fun s =>
    if (constFunNames checked).contains s.name then
      match s.params.map Prod.snd, s.ret with
      | [V], .MapType K _ => some (s.name, K, V)
      | _, _ => none
    else none
  -- the types of the datatypes of the variables of the query that witness parameters of sorts
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let μw := (L.wkeys R).filterMap fun (y, T) => match T, Γt.lookup y with
    | .ADTType s tps, some (.ADTType s' []) =>
      if L.μ.any (fun (U, _) => tyEq 100 U T) then none else some (.ADTType s tps, s')
    | _, _ => none
  -- the witnesses of parameters that are not variables of the query, as where the query leaves
  -- out the negated quantifier, are left out
  let gone := (L.wkeys R).filter fun (y, _) => !Γt.any (·.1 == y)
  let ω := L.ω.filter fun (_, y) => !gone.any (·.1 == y)
  { L with mg := mergesOf r, cs, μ := L.μ ++ μw, ω }

/-- The input is lowered to the program and the query that Logos reads from the certificate:
the equations define every function that the query calls, each expression of the query is what a
constraint is lowered to or one that the solver assumed of its own (`litOk`), the functions that
they call are lowered to those of the program, and each variable of the query is a variable of
the input of its type, matched with no other, or a Boolean. -/
def linkCheckAt (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  dataLinkCheck R L (linkProgram R r L) M &&
  ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => (S.apps s.name).isSome ||
    L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.2.1 == s.name || m.2.2 == s.name) ||
      L.cs.any (·.1 == s.name) ||
      (kind D s.ret).isSome && infer D (sigsR r) s.params b == kind D s.ret) &&
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
      (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2 || isConvTy p.2) &&
    Qt.all (fun q' => litOk L W Γt Qt q' ||
      R.final.any fun q => holdsCheck S R.sorted M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q q' ||
        S.urefs.isEmpty && letsCheck S M L.ω (skolemVars L Γt) 1000 Γ [] [] q q') &&
    L.φ.all (fun (f, _) => match S.funs f with
      | some (g, ks, k) => funCheck S R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true) &&
    Γt.all (fun (y, T) => match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => primEq T' T || fieldTyOk L.μ T' T ||
            (isFunTy T' && T matches .IntegerType) ||
            (match wrapTy L.τ T', T with
              | some c, .ADTType s [] => wrapOk D c s
              | _, _ => false) ||
            smTyOk D L.τ L.τs (L.elemData R) L.μ T' T || tupTyOk D L.μ T' T ||
            convEq D L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y)
        | none => (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | _ => (T matches .BooleanType))) &&
    L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γt.any (·.1 == y)
        | none => true
      | _ => true) &&
    L.κ.all (fun (c, _) => match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true) &&
    L.κ.all (fun (c, _) => L.κ.all fun (d, _) => !(S.ctors c == S.ctors d) || c == d) &&
    L.σ.all (fun (f, _) => L.σ.all fun (g, _) => !(S.fields f == S.fields g) || f == g) &&
    L.κ.all (fun (c, _) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ s fs) =>
        (L.instFields R s fs).all (fieldKindOk S.fieldKinds (L.fieldKind R) s)
      | _ => true) &&
    dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ &&
    L.ψ.all (fun (x, g) => appCheck R r L x g) &&
    L.ψr.all (fun (x, g) => rappCheck R r L x g) &&
    unintsCheck R r L &&
    decide (W.map Prod.fst).Nodup &&
    W.all (fun (y, _) => L.pre y == none && Γt.any (·.1 == y)) &&
    wrapLinkCheck L (linkProgram R r L) &&
    L.φ.all (fun (f, _) => match S.rfuns f with
      | some (g, ks, k) => funCheck S.base R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true) &&
    L.mg.all (mergeCheck R r L) &&
    L.cs.all (constCheck R r L)

/-- The functions of `φ` whose bodies are lowered without assuming refinements of results of
calls, where those of `rf` are: those that remain where the others are left out, `n` times. -/
def Link.rfreeOf (R : InputRead) (r : TermSteps) : Nat → Link → List Id
  | 0, L => L.rf
  | n + 1, L =>
    let S := L.sig R
    let rf := L.rf.filter fun f => match S.rfuns f with
      | some (g, ks, k) => funCheck S.base R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => false
    if rf.length == L.rf.length then rf else Link.rfreeOf R r n { L with rf }
/-- `L` where the lowering assumes the refinements of the results of calls of the uninterpreted
functions of `refsOf`. -/
def Link.withRefs (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let L0 := { L with ur := L.refsOf R, rf := L.φ.map Prod.fst }
  { L0 with rf := Link.rfreeOf R r (L.φ.length + 1) L0 }

theorem withRefs_refinements {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).refinements R = L.refinements R := rfl

theorem withRefs_ctors {R : InputRead} {r : TermSteps} (L : Link) :
    ((L.withRefs R r).sig R).ctors = (L.sig R).ctors := rfl

theorem withRefs_ur {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).ur = (L.withRefs R r).refsOf R := rfl

/-- `linkCheckAt` of the link `L`, or of it where the lowering assumes the refinements of results
of calls (`Link.withRefs`), which universal quantifiers can't be lowered with. -/
def linkCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckAt R r { L with ur := [] } || (!(L.refsOf R).isEmpty && linkCheckAt R r (L.withRefs R r))

/-! ## The theorem -/

theorem hasV_prim {D : List Data} {T : Ty} (hT : isPrimTy T = true) {v : Value}
    (h : HasV [] v T) : HasV D v T := by
  cases T <;> simp [isPrimTy] at hT <;> cases v <;> exact h

theorem hasV_of_typed {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : isPrimTy T = true) {v : Value}
    (h : OfTy cs ss T v) : HasV [] v T := by
  cases h <;> simp [isPrimTy] at hT <;> simp only [HasV]
  next h => exact h
  next h => exact ⟨trivial, trivial, h⟩

/-- The value of a variable of the query is of its type. -/
theorem hasV_query {cs : List Constructor} {ss : List ADTSort} {D : List Data} {T' T : Ty}
    {v : Value}
    (h : primEq T' T = true) (hv : OfTy cs ss T' v) : HasV D (unsignedOf v) T := by
  cases T' <;> cases T <;> simp [primEq] at h
  all_goals cases hv
  all_goals simp_all [unsignedOf, HasV]

theorem primValue_of_typed {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : isPrimTy T = true)
    {v : Value} (h : OfTy cs ss T v) : primValue v = true := by
  cases h <;> simp [isPrimTy] at hT <;> rfl

/-- The values of the variables, of their types, by their names. -/
theorem bind_lookup_typed {Q : Value → Ty → Prop} :
    ∀ (ps : List (Id × Ty)) (vs : List Value)
    (bs : List Binding), bind_all (ps.map Prod.fst) vs = .Ok bs →
    List.Forall₂ Q vs (ps.map Prod.snd) →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ Q v T
  | [], _, _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, v :: vs, bs, h, .cons hv hvs, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    split at h
    · next bs' hbs' =>
      cases h
      by_cases hxy : x = y
      · subst hxy
        simp only [List.lookup_cons_self, Option.some.injEq] at hx
        subst hx
        exact ⟨v, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hv⟩
      · have hx' : ps.lookup x = some T := by
          have hb : (x == y) = false := beq_false_of_ne hxy
          simp only [List.lookup, hb] at hx
          exact hx
        obtain ⟨w, hw, hwT⟩ := bind_lookup_typed ps vs bs' hbs' hvs x T hx'
        exact ⟨w, by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw, hwT⟩
    · cases h
    · cases h

theorem primValue_of_hasV {T : Ty} (hT : isPrimTy T = true) {v : Value} (h : HasV [] v T) :
    primValue v = true := by
  cases T <;> simp [isPrimTy] at hT <;> cases v <;> simp [HasV] at h <;> rfl

/-- A key of a list of pairs has a value in it, the first of the key. -/
theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {p : α × β}, p ∈ l → ∃ b, l.lookup p.1 = some b ∧ (p.1, b) ∈ l
  | (a, b) :: l, p, h => by
    by_cases hp : p.1 = a
    · refine ⟨b, ?_, ?_⟩
      · simp [List.lookup, hp]
      · rw [hp]; exact List.mem_cons_self
    · have h' : p ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [h]) hp
        · exact h
      obtain ⟨b', hb, hm⟩ := lookup_of_mem h'
      refine ⟨b', ?_, List.mem_cons_of_mem _ hm⟩
      simp only [List.lookup]
      split
      · next he => exact absurd (beq_iff_eq.mp he) hp
      · exact hb

theorem has_of_hasV {D : List Data} {K : Id → Option (Id × List Ty × List LK)} {T : Ty}
    (hT : isPrimTy T = true) {v : Value} (h : HasV D v T) : Has K Cd (kindOfTy T) v := by
  cases T <;> simp [isPrimTy] at hT <;> cases v <;> simp [HasV] at h
  · exact .int _
  · exact .prim rfl
  · exact .prim rfl
  · exact .prim rfl

theorem prim_of_kind {K : Id → Option (Id × List Ty × List LK)} {T : Ty} (hT : isPrimTy T = true)
    {v : Value} (h : Has K Cd (kindOfTy T) v) : IsPrim v = true := by
  cases T <;> simp [isPrimTy] at hT <;> simp only [kindOfTy] at h <;> cases h <;>
    first | rfl | assumption

/-- A value of a type has the kind of the type. -/
theorem has_of_typed {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} : ∀ {T : Ty} {v : Value}, OfTy cs ss T v → isFnTy T = false →
      Has K Cd (kindOfTy T) v
  | _, _, .int _, _ => .int _
  | _, _, .bool _, _ => .prim rfl
  | _, _, .real _, _ => .prim rfl
  | _, _, .adt _ _ _ _, _ => .any _
  | _, _, .bv _, _ => .prim rfl
  | _, _, .char _, _ => .prim rfl
  | _, _, .unit, _ => .prim rfl
  | _, _, .tparam _ _, _ => .prim rfl
  | _, _, .fn, hf => by simp [isFnTy] at hf
  | _, _, .set _, _ => .any _
  | _, _, .map _ _ _, _ => .any _
  | _, _, .tuple _, _ => .any _
  | _, _, .refine h, hf => by rw [kindOfTy]; exact has_of_typed h (by simpa [isFnTy] using hf)

/-- A value of a type has the kind of the variables of the type. -/
theorem has_var_of_typed {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {T : Ty} {v : Value} (hv : OfTy cs ss T v) (hf : isFnTy T = false) :
    Has K Cd (varKindOfTy T) v := by
  cases T with
  | BVType s w => cases hv with | bv h => exact .bv h
  | CharType => cases hv with | char h => exact .char h
  | UnitType => cases hv; exact .unit
  | _ => exact has_of_typed hv hf

theorem instFields_eq (L : Link) (R : InputRead) (s : Id) (fs : List Param) :
    L.instFields R s fs = instFieldsA R.sorts (L.instTargs R) s fs := by
  unfold Link.instFields instFieldsA Link.instTargs
  split
  · next tps _ _ h =>
    simp only [h]
    cases tps <;> simp
  · rfl

/-- The kinds of a constructor that `κ` matches are those of its fields at the type arguments
of the instance of its sort that is matched. -/
theorem sig_kinds {L : Link} {R : InputRead} {c s : Id} {fs : List Param}
    (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) (hκ : (L.κ.lookup c).isSome = true)
    (hn : noFnParams (instFieldsA R.sorts (L.instTargs R) s fs)) :
    (L.sig R).kinds c =
      some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map fieldKindOf) := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  rw [← fieldKinds_nfn L R hn]
  simp [Link.sig, hc', hc, instFields_eq]

theorem nfn_of_plainField {S : List Id} {A : Id → List Ty} {T : Ty}
    (h : plainField S A T = true) : isArrow T = false := by
  cases T <;> simp [isArrow] <;> simp [plainField] at h

theorem plain_noFn {cs : List Constructor} {ss : List ADTSort} {S : List Id} {A : Id → List Ty}
    {s c : Id} {fs : List Param} (hS : plainSort cs ss S A s = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs)) : noFnParams (instFieldsA ss A s fs) := by
  obtain ⟨tparams, inv, eq, hls, -, -, hcs⟩ := plainSort_spec hS
  obtain ⟨hmem, _⟩ := Inox.Simplified.lookup_ctor_mem hc
  rw [instFieldsA_of hls]
  intro f T hm
  exact nfn_of_plainField (List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hm)

/-- A type of a field of a sort of `S` whose type arguments, without their refinements, are
`A s`: the integers, such a sort, or a refinement of one of those. -/
def PlainFieldE (S : List Id) (A : Id → List Ty) : Ty → Prop
  | .IntegerType => True
  | .ADTType s Us => s ∈ S ∧ erase_all Us = A s
  | .RefinementType _ T _ => PlainFieldE S A T
  | _ => False

theorem plainFieldE_of {S : List Id} {A : Id → List Ty} (hA : ∀ s ∈ S, erase_all (A s) = A s) :
    ∀ {T : Ty}, plainField S A T = true → PlainFieldE S A T
  | .IntegerType, _ => trivial
  | .ADTType s Us, h => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true] at h
    cases tysEqB_eq h.2
    exact ⟨h.1, hA s h.1⟩
  | .RefinementType _ T _, h => plainFieldE_of hA (T := T) (by simpa [plainField] using h)
  | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [plainField] at h

theorem plainFieldE_erase {S : List Id} {A : Id → List Ty} :
    ∀ U : Ty, PlainFieldE S A (erase U) ↔ PlainFieldE S A U
  | .RefinementType x u p => by
    rw [erase_refinement]; exact plainFieldE_erase u
  | .ADTType s Us => by
    rw [erase_adt]; simp only [PlainFieldE, erase_all_erase_all]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .TypeParameter _ => Iff.rfl

mutual
theorem erase_subst (tps : List Id) (Us : List Ty) : ∀ T : Ty,
    erase (Inox.Simplified.substTy (tps.zip Us) T) =
      erase (Inox.Simplified.substTy (tps.zip (erase_all Us)) T)
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy]
    rw [lookup_zip_erase]
    cases (tps.zip Us).lookup a <;> simp [erase_erase]
  | .ADTType s Ts => by
    simp only [Inox.Simplified.substTy, erase_adt]
    rw [erase_substs tps Us Ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .RefinementType _ _ _ => rfl
theorem erase_substs (tps : List Id) (Us : List Ty) : ∀ Ts : List Ty,
    erase_all (Inox.Simplified.substTys (tps.zip Us) Ts) =
      erase_all (Inox.Simplified.substTys (tps.zip (erase_all Us)) Ts)
  | [] => rfl
  | T :: Ts => by
    simp only [Inox.Simplified.substTys, erase_all_cons, erase_subst tps Us T,
      erase_substs tps Us Ts]
end

theorem plainFieldE_subst {S : List Id} {A : Id → List Ty} (tps : List Id) (Us : List Ty) :
    ∀ T : Ty, PlainFieldE S A (Inox.Simplified.substTy (tps.zip Us) T) ↔
      PlainFieldE S A (Inox.Simplified.substTy (tps.zip (erase_all Us)) T)
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy]
    rw [lookup_zip_erase]
    cases (tps.zip Us).lookup a with
    | none => exact Iff.rfl
    | some U => exact (plainFieldE_erase U).symm
  | .ADTType s Ts => by
    simp only [Inox.Simplified.substTy, PlainFieldE]
    rw [erase_substs tps Us Ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .RefinementType _ _ _ => Iff.rfl

theorem mem_substParams {σ : List (Id × Ty)} : ∀ {fs : List Param} {f : Id} {T : Ty},
    Param.Param f T ∈ Inox.Simplified.substParams σ fs →
      ∃ T0, Param.Param f T0 ∈ fs ∧ T = Inox.Simplified.substTy σ T0
  | [], _, _, h => by simp [Inox.Simplified.substParams] at h
  | .Param g U :: fs, f, T, h => by
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨U, by simp, rfl⟩
    · obtain ⟨T0, hm, rfl⟩ := mem_substParams h
      exact ⟨T0, by simp [hm], rfl⟩

theorem substParams_mem {σ : List (Id × Ty)} : ∀ {fs : List Param} {f : Id} {T : Ty},
    Param.Param f T ∈ fs →
      Param.Param f (Inox.Simplified.substTy σ T) ∈ Inox.Simplified.substParams σ fs
  | [], _, _, h => by simp at h
  | .Param g U :: fs, f, T, h => by
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (substParams_mem h)

theorem fieldKinds_subst_erase (tps : List Id) (Ts : List Ty) : ∀ fs : List Param,
    (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map fieldKindOf =
      (Inox.Simplified.substParams (tps.zip Ts) fs).map fieldKindOf
  | [] => rfl
  | .Param f T :: fs => by
    simp only [Inox.Simplified.substParams, List.map_cons, fieldKindOf,
      fieldKindOfTy_subst_erase, fieldKinds_subst_erase tps Ts fs]

mutual
/-- A value of a field type of the sorts `S`, which `plainSort` holds of at the type arguments
`A`, is of the kind of the field, where the constructors of those sorts are of their fields'
kinds in `K`, whatever the refinements of the type arguments of the type. -/
theorem has_data_of_ofTy {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {S : List Id} {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA ss A s fs).map fieldKindOf)) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → PlainFieldE S A T →
      Has K Cd (fieldKindOfTy T) v
  | _, _, .int _, _ => .int _
  | _, _, .bool _, h => h.elim
  | _, _, .real _, h => h.elim
  | _, _, .bv _, h => h.elim
  | _, _, .char _, h => h.elim
  | _, _, .unit, h => h.elim
  | _, _, .tparam _ _, h => h.elim
  | _, _, .refine hv, h => by
    rw [fieldKindOfTy]; exact has_data_of_ofTy hS hK hv h
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, h => by
    obtain ⟨h, htp⟩ := h
    have hA : ∀ s ∈ S, erase_all (A s) = A s := fun s hs =>
      (plainSort_spec (List.all_eq_true.mp hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
    obtain ⟨tparams', inv', eq', hls, -, -, hcs⟩ := plainSort_spec (List.all_eq_true.mp hS s h)
    rw [hs] at hls
    cases hls
    rw [htp] at he
    subst he
    have hf := hcs _ _ _ (lookup_ctor_mem hc).1 rfl
    rw [fieldKindOfTy]
    have hk := hK c s fs hc h
    rw [instFieldsA_of hs, show (Inox.Simplified.substParams (tparams.zip (A s)) fs).map
      fieldKindOf = (Inox.Simplified.substParams (tparams.zip tps) fs).map fieldKindOf by
        rw [← htp, fieldKinds_subst_erase]] at hk
    refine .data hk (has_data_of_ofTys hS hK hvs fun f T hm => ?_)
    obtain ⟨T0, hm0, rfl⟩ := mem_substParams hm
    have := List.all_eq_true.mp hf _ (substParams_mem (σ := tparams.zip (A s)) hm0)
    rw [plainFieldE_subst, htp]
    exact plainFieldE_of hA this
/-- `has_data_of_ofTy` of each field. -/
theorem has_data_of_ofTys {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {S : List Id} {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA ss A s fs).map fieldKindOf)) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (∀ f T, Param.Param f T ∈ fs → PlainFieldE S A T) →
      Has K Cd (.tuple (fs.map fieldKindOf)) (.TupleV vs)
  | _, _, .nil, _ => .tupleNil
  | _, _, @OfTys.cons _ _ f T _ _ _ hv hr, h =>
    .tupleCons (has_data_of_ofTy hS hK hv (h f T (by simp)))
      (has_data_of_ofTys hS hK hr fun g U hm => h g U (by simp [hm]))
end

/-- A value of a primitive type is lowered to its unsigned view. -/
theorem lowerV_prim {K : Id → Option Id} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : isPrimTy T = true) {v : Value} (h : OfTy cs ss T v) : lowerV K v = unsignedOf v := by
  cases h <;> simp [isPrimTy] at hT <;> rfl

theorem fieldTyOk_adt {M : List (Ty × Id)} {s : Id} {tps : List Ty} {T' : Ty}
    (h : fieldTyOk M (.ADTType s tps) T' = true) :
    ∃ s', T' = .ADTType s' [] ∧ (Ty.ADTType s tps, s') ∈ M := by
  cases T' with
  | ADTType s' args =>
    cases args with
    | nil =>
      simp only [fieldTyOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨U, t⟩, hm, he, rfl⟩ := h
      have hU := Inox.Lowered.tyEq_eq _ _ _ he
      simp only at hU
      subst hU
      exact ⟨t, rfl, hm⟩
    | cons _ _ => simp [fieldTyOk] at h
  | _ => simp [fieldTyOk] at h

section
variable {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id} {D : List Data}
  {M : List (Ty × Id)}

mutual
/-- A value of a type of the input that is lowered to a type of Logos is related to its
lowering, which is of that type. -/
theorem lower_ty (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) :
    ∀ {T : Ty} {v : Value} {T' : Ty},
    OfTy cs ss T v → fieldTyOk M T T' = true → VR K C v (lowerV K v) ∧ HasV D (lowerV K v) T'
  | _, _, T', .int _, h => by
    cases T' <;> simp [fieldTyOk] at h
    exact ⟨.prim rfl, trivial⟩
  | _, _, T', .bool _, h => by
    cases T' <;> simp [fieldTyOk] at h
    exact ⟨.prim rfl, trivial⟩
  | _, _, T', .real hr, h => by
    cases T' <;> simp [fieldTyOk] at h
    exact ⟨.prim rfl, hr⟩
  | _, _, T', .bv _, h => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', .char _, h => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', .unit, h => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', .refine hv, h => lower_ty hM hC hv (by rw [fieldTyOk] at h; exact h)
  | _, _, T', @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs vtps he, h => by
    obtain ⟨s', rfl, hm⟩ := fieldTyOk_adt h
    have hd := List.all_eq_true.mp hM _ hm
    simp only [hs] at hd
    have hk := List.all_eq_true.mp hd _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or] at hk
    split at hk
    · next c' hK =>
      split at hk
      · next d i fs' hf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨hn, hfs⟩ := hk
        obtain ⟨hr, hv⟩ := lower_tys hM hC hvs hfs
        have hl : lowerV K (.ADTV c vtps vs) = .ADTV c' [] (lowerVs K vs) := by
          simp only [lowerV, hK, Option.getD_some]
        rw [hl]
        exact ⟨.adt hK hr, by simp only [HasV, true_and]; exact ⟨d, i, fs', hf, hn, hv⟩⟩
      · cases hk
    · cases hk
/-- `lower_ty` of each field. -/
theorem lower_tys (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) :
    ∀ {fs : List Param} {vs : List Value}
    {fs' : List (Id × Ty)}, OfTys cs ss fs vs → fieldsMatch M fs fs' = true →
    VRs K C vs (lowerVs K vs) ∧ HasVs D (lowerVs K vs) (fs'.map Prod.snd)
  | _, _, [], .nil, _ => ⟨.nil, by simp [lowerVs, HasVs]⟩
  | _, _, _ :: _, .nil, h => by simp [fieldsMatch] at h
  | _, _, [], .cons _ _, h => by simp [fieldsMatch] at h
  | _, _, (_, T') :: _, @OfTys.cons _ _ _ T _ _ _ hv hr, h => by
    simp only [fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h3, h4⟩ := lower_tys hM hC hr h.2
    rcases h.1 with h1 | h1
    · obtain ⟨h1, h2⟩ := lower_ty hM hC hv h1
      exact ⟨.cons h1 h3, by simp only [lowerVs, List.map_cons, HasVs]; exact ⟨h2, h4⟩⟩
    · obtain ⟨h1a, h1b⟩ := h1
      cases T <;> simp [isArrow] at h1a
      cases T' <;> simp at h1b
      cases hv
      refine ⟨.cons (.code (hC _).choose_spec.1 (hC _).choose_spec.2) h3, ?_⟩
      simp only [lowerVs, lowerV, List.map_cons, HasVs]
      exact ⟨trivial, h4⟩
end

theorem hasVs_fragTys : ∀ {vs : List Value} {Ts : List Ty}, HasVs D vs Ts → FragTys D Ts
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hasV_fragTy h.1, hasVs_fragTys h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

mutual
/-- A value of a type of tuples of the input that is lowered to a type of tuples of Logos is
related to its lowering, which is of that type. -/
theorem lower_tup (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) :
    ∀ {T : Ty} {v : Value} {T' : Ty},
    OfTy cs ss T v → tupTyOk D M T T' = true → VR K C v (lowerV K v) ∧ HasV D (lowerV K v) T'
  | _, _, _, @OfTy.tuple _ _ Ts vs h, hT => by
    obtain ⟨Ts0, Ts', he, rfl, hts, hf⟩ := tupTyOk_tup hT
    cases he
    rw [← map_paramTy Ts] at hts
    obtain ⟨hr, hv⟩ := lower_tups hM hC h hts
    refine ⟨.tuple hr, ?_⟩
    simp only [lowerV, HasV, FragTy]
    exact ⟨⟨hasVs_fragTys hv, hf⟩, hv⟩
  | _, _, _, .int .., hT | _, _, _, .bool .., hT | _, _, _, .real .., hT | _, _, _, .bv .., hT
  | _, _, _, .tparam .., hT | _, _, _, .refine .., hT | _, _, _, .fn .., hT
  | _, _, _, .set .., hT | _, _, _, .map .., hT | _, _, _, .adt .., hT
  | _, _, _, .char .., hT | _, _, _, .unit, hT => by
    simp [tupTyOk] at hT
/-- `lower_tup` of each component. -/
theorem lower_tups (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty}, OfTys cs ss fs vs →
      tupTysOk D M (fs.map paramTy) Ts' = true →
      VRs K C vs (lowerVs K vs) ∧ HasVs D (lowerVs K vs) Ts'
  | _, _, [], .nil, _ => ⟨.nil, by simp [lowerVs, HasVs]⟩
  | _, _, _ :: _, .nil, h => by simp [tupTysOk] at h
  | _, _, [], .cons _ _, h => by simp [tupTysOk] at h
  | _, _, _ :: _, .cons hv hr, h => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h3, h4⟩ := lower_tups hM hC hr h.2
    rcases h.1 with h1 | h1
    · obtain ⟨h1, h2⟩ := lower_ty hM hC hv h1
      exact ⟨.cons h1 h3, by simp only [lowerVs, HasVs]; exact ⟨h2, h4⟩⟩
    · obtain ⟨h1, h2⟩ := lower_tup hM hC hv h1
      exact ⟨.cons h1 h3, by simp only [lowerVs, HasVs]; exact ⟨h2, h4⟩⟩

end

/-- A character or the value of the unit type of the input, of a type that `convEq` lowers, is
lowered to a value of that type. -/
theorem conv_hasV {C : Codes} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) : HasV D (lowerV K v) T' := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [lowerV, HasV]
    exact ⟨trivial, trivial, by decide, hc.1, by simpa using hc.2⟩
  · have := (lower_tup (K := K) hM hC (.tuple (Ts := []) .nil) h).2
    simpa [lowerV, lowerVs] using this
end

/-! ## Values of the input lowered to values of the refined program of Logos -/

/-- The refinements `Rf` of the fields `fs'` of the constructor `c'` of Logos, position by
position: none, or that of the field of `fs` of the input where its type parameters are the
types of `σ`, a refinement of the integers or the Booleans by a predicate on the value alone;
and the fields of `fs` are of `instTy`. -/
def refPos (Rf : List Refinement) (c' : Id) (σ : List (Id × Ty)) :
    List Param → List (Id × Ty) → Bool
  | [], [] => true
  | .Param _ T :: fs, (f', _) :: fs' => (instTy T || isArrow T) &&
    (match Rf.find? (fun r => r.1 == c' && r.2.1 == f') with
      | none => true
      | some (_, _, y, q) => match Inox.Simplified.substTy σ T with
        | .RefinementType y' U p => y' == y && Inox.Lowered.exprEq 100 p q && intOrBool U &&
            Inox.Input.pureExprCheck y p
        | _ => false) && refPos Rf c' σ fs fs'
  | _, _ => false

/-- The constructors of the sorts of the input of the types of `M`, which `K` lowers, have fields
of `refPos` with those of Logos at the type arguments of the type. -/
def RefCtors (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id) (D : List Data)
    (Rf : List Refinement) (M : List (Ty × Id)) : Prop :=
  ∀ s Ts s', (Ty.ADTType s Ts, s') ∈ M → ∀ c fs c' d i fs' s0 tparams inv eq,
    lookup_ctor cs c = .Ok (.Constructor c s fs) → lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) →
    K c = some c' → findCtor D c' = some (d, i, fs') → refPos Rf c' (tparams.zip Ts) fs fs' = true

/-- `RefCtors`, as it is checked. -/
def refCtorsCheck (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id)
    (D : List Data) (Rf : List Refinement) (M : List (Ty × Id)) : Bool :=
  M.all fun
    | (.ADTType s Ts, _) => match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => cs.all fun
        | .Constructor c s1 fs => s1 != s || match K c with
          | some c' => match findCtor D c' with
            | some (_, _, fs') => refPos Rf c' (tparams.zip Ts) fs fs'
            | none => true
          | none => true
      | _ => true
    | _ => true

theorem refCtors_of {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {D : List Data} {Rf : List Refinement} {M : List (Ty × Id)}
    (h : refCtorsCheck cs ss K D Rf M = true) : RefCtors cs ss K D Rf M := by
  intro s Ts s' hm c fs c' d i fs' s0 tparams inv eq hc hs hK hf
  have h1 := List.all_eq_true.mp h _ hm
  simp only [hs] at h1
  have h2 := List.all_eq_true.mp h1 _ (lookup_ctor_mem hc).1
  simpa [hK, hf] using h2

/-- A value of a type that resolves to a refinement satisfies its predicate. -/
theorem has_type_refined {O : Oracle} (hO : O.Sound) {P : Program} {y : Id} {U : Ty}
    {p : Expr} : ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → O.resolve (env_types E) T = .RefinementType y U p →
        ∃ E2, O.holds P (env_bind E2 y v) p = true
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hr => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        rw [hO.has_type] at h
        simp only [hl] at h
        exact has_type_refined hO m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr
      · cases hr
    | RefinementType x u q =>
      simp only [Ty.RefinementType.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      rw [hO.has_type] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨E, h.2⟩
    | _ => simp at hr

/-- A type that Inox gives a function value is a type of function values, once resolved. -/
theorem closure_resolve {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param} {b : Expr}
    {e : Env} : ∀ (m : Nat) (T : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E (.ClosureV ps b e) T = true → isFnTy (O.resolve (env_types E) T) = true
  | 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, hm, h => by
    rw [hO.resolve]
    cases T with
    | TypeParameter a =>
      simp only
      rw [hO.has_type] at h
      split
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        simp only [hl] at h
        exact closure_resolve hO m u (.Env uenv []) (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h
      · next hl => simp [hl] at h
    | RefinementType x u q =>
      rw [hO.has_type, Bool.and_eq_true] at h
      simp only [isFnTy]
      exact closure_resolve hO m u E (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega)
        h.1
    | _ => first | (simp [isFnTy]; done) | (rw [hO.has_type] at h; simp at h)

/-- A value that Inox gives a type of function values is a closure. -/
theorem fn_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} {Ts : List Ty} {U : Ty} :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → O.resolve (env_types E) T = .FunctionType Ts U →
        ∃ ps b e, v = .ClosureV ps b e
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hr => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        rw [hO.has_type] at h
        simp only [hl] at h
        exact fn_of_has_type hO m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr
      · cases hr
    | FunctionType _ _ =>
      rw [hO.has_type] at h
      cases v <;> simp at h
      exact ⟨_, _, _, rfl⟩
    | _ => simp at hr

section Down
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {K : Id → Option Id} {D : List Data}
  {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}

/-- The induction hypothesis of `lower_fields`. -/
def DownIH (O : Oracle) (Pin Pout : Program) (K : Id → Option Id) (M : List (Ty × Id))
    (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    O.has_type Pout E' (lowerV K v) T' = true

theorem lower_fields (hO : O.Sound) {Pin : Program} {n : Nat}
    (ih : DownIH O Pin (programWithR D Rf eqs extra fe) K M n) {c' : Id} {tps : List Id}
    {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (fs' : List (Id × Ty)) (vs : List Value) (E E' : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      refPos Rf c' (tps.zip (O.resolve_all tenv args)) fs fs' = true →
      fieldsMatch M (Inox.Simplified.substParams (tps.zip (O.resolve_all tenv args)) fs) fs' =
        true →
      O.params_have_types Pin E vs fs = true →
      O.params_have_types (programWithR D Rf eqs extra fe) E' (lowerVs K vs) (refineParams Rf c' fs')
        = true
  | [], [], [], _, _, _, _, _, _, _ => by
    simp only [lowerVs, refineParams, List.map_nil]
    rw [hO.params_have_types]
  | [], [], _ :: _, _, _, _, _, _, _, h => by rw [hO.params_have_types] at h; simp at h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, h => by
    rw [hO.params_have_types] at h; simp at h
  | .Param f T :: fs, (f', T') :: fs', v :: vs, E, E', henv, hsz, hr, hm, h => by
    simp only [refPos, Bool.and_eq_true] at hr
    obtain ⟨⟨hinst, href⟩, hr⟩ := hr
    simp only [Inox.Simplified.substParams, fieldsMatch, Bool.and_eq_true] at hm
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    simp only [Bool.or_eq_true] at hm
    rcases Bool.or_eq_true_iff.mp hinst with hinst | harr
    swap
    · -- a field of function values, which is lowered to a field of integers
      cases T with
      | FunctionType Ts U =>
        have hsub : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args))
            (.FunctionType Ts U) = .FunctionType Ts U := rfl
        rw [hsub] at hm href
        obtain ⟨hm1 | hm1, hm2⟩ := hm
        · cases T' <;> simp [fieldTyOk] at hm1
        simp only [Bool.and_eq_true] at hm1
        cases T' <;> simp at hm1
        have hrest := lower_fields hO ih fs fs' vs (env_bind E f v)
          (env_bind E' f' (lowerV K v)) (by rw [Inox.Simplified.env_types_bind]; exact henv)
          (fun w hw => hsz w (by simp [hw])) hr hm2 hvs
        have hres : O.resolve (env_types E) (.FunctionType Ts U) =
            .FunctionType (O.resolve_all (env_types E) Ts) (O.resolve (env_types E) U) := by
          rw [hO.resolve]
        obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO
          (sizeOf (env_types E) + sizeOf (Ty.FunctionType Ts U) + 1) _ E v (by omega) hv hres
        simp only [lowerVs, refineParams, List.map_cons]
        rw [hO.params_have_types]
        simp only [refineParams] at hrest
        simp only [hrest, Bool.and_true]
        unfold refineTy
        split at href
        · next hf => simp only [hf]; rw [hO.has_type]; simp [lowerV]
        · next a b y q hf => simp at href
      | _ => simp [isArrow] at harr
    rcases hm with ⟨hm1 | hm1, hm2⟩
    swap
    · have hrest := lower_fields hO ih fs fs' vs (env_bind E f v)
        (env_bind E' f' (lowerV K v)) (by rw [Inox.Simplified.env_types_bind]; exact henv)
        (fun w hw => hsz w (by simp [hw])) hr hm2 hvs
      simp only [Bool.and_eq_true] at hm1
      obtain ⟨hm1, hm1'⟩ := hm1
      have hres := resolve_inst hO tps args tenv hinst
      rw [← henv] at hres
      generalize hsT : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = sT
        at hm1 hres
      cases sT <;> simp [isArrow] at hm1
      cases T' <;> simp at hm1'
      obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO (sizeOf (env_types E) + sizeOf T + 1) T E v
        (by omega) hv hres
      simp only [lowerVs, refineParams, List.map_cons]
      rw [hO.params_have_types]
      simp only [refineParams] at hrest
      simp only [hrest, Bool.and_true]
      unfold refineTy
      split at href
      · next hf => simp only [hf]; rw [hO.has_type]; simp [lowerV]
      · next a b y q hf =>
        split at href
        · next y' U p hsub => rw [hsub] at hsT; cases hsT
        · cases href
    have hm := And.intro hm1 hm2
    have hT : fieldTyOk M (O.resolve (env_types E) T) T' = true := by
      rw [henv, resolve_inst hO tps args tenv hinst]
      exact hm.1
    have hv' := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T T' E E'
      (by omega) hv hT
    have hrest := lower_fields hO ih fs fs' vs (env_bind E f v)
      (env_bind E' f' (lowerV K v)) (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun w hw => hsz w (by simp [hw])) hr hm.2 hvs
    simp only [lowerVs, refineParams, List.map_cons]
    rw [hO.params_have_types]
    simp only [refineParams] at hrest
    simp only [hrest, Bool.and_true]
    unfold refineTy
    split at href
    · next hf => simp only [hf]; exact hv'
    · next a b y q hf =>
      simp only [hf]
      split at href
      · next y' U p hsub =>
        simp only [Bool.and_eq_true, beq_iff_eq] at href
        obtain ⟨⟨⟨rfl, he⟩, hU⟩, hpure⟩ := href
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        have hres : O.resolve (env_types E) T = .RefinementType y' U p := by
          rw [henv, resolve_inst hO tps args tenv hinst, hsub]
        obtain ⟨E2, hv2⟩ := has_type_refined hO (sizeOf (env_types E) + sizeOf T + 1) T E v
          (by omega) hv hres
        rw [hres] at hT
        simp only [fieldTyOk] at hT
        have hprim : lowerV K v = v := by
          cases v with
          | ClosureV =>
            have := closure_resolve hO (sizeOf (env_types E) + sizeOf T + 1) T E (by omega) hv
            rw [hres] at this
            cases U <;> simp [intOrBool] at hU <;> simp [isFnTy] at this
          | _ =>
            cases U <;> simp [intOrBool] at hU <;> cases T' <;> simp [fieldTyOk] at hT <;>
              rw [hO.has_type] at hv' <;> simp_all [lowerV]
        rw [hO.has_type]
        simp only [hv', Bool.true_and]
        rw [hO.holds] at hv2 ⊢
        simp only [decide_eq_true_eq] at hv2 ⊢
        obtain ⟨fuel, hfu⟩ := hv2
        refine ⟨fuel, ?_⟩
        rw [hprim]
        cases E2 with
        | Env t vs0 =>
        cases E' with
        | Env t' vs0' =>
        simp only [env_bind] at hfu ⊢
        rw [Inox.Typing.eval_pure (Q' := Pin) (Inox.Input.pureExprCheck_sound hpure) fuel t' t vs0'
          vs0]
        exact hfu
      · cases href
  | [], _ :: _, _, _, _, _, _, _, hm, _ => by
    revert hm; simp [Inox.Simplified.substParams, fieldsMatch]
  | .Param _ _ :: _, [], _, _, _, _, _, _, hm, _ => by
    revert hm; simp [Inox.Simplified.substParams, fieldsMatch]

/-- A value of the input of its type, where the type is lowered to a type of Logos, is lowered
to a value of that type in the program of Logos with the refinements `Rf` of the fields of its
constructors, which are those of the fields of the input they are lowered from. -/
theorem lower_typed (hO : O.Sound) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) :
    ∀ n, DownIH O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K M n
  | 0, _, h, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, T', E, E', hm, h, hT => by
    rw [hO.resolve] at hT
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldTyOk] at hT
      rw [hO.has_type] at h ⊢
      cases v <;> simp_all [lowerV]
    | BooleanType =>
      cases T' <;> simp [fieldTyOk] at hT
      rw [hO.has_type] at h ⊢
      cases v <;> simp_all [lowerV]
    | RealType =>
      cases T' <;> simp [fieldTyOk] at hT
      rw [hO.has_type] at h ⊢
      cases v <;> simp_all [lowerV]
    | TypeParameter a =>
      simp only at hT
      split at hT
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        rw [hO.has_type] at h
        simp only [hl] at h
        exact lower_typed hO hM hRC (n + 1) v hsz m u T' (.Env uenv []) E'
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hT
      · cases T' <;> simp [fieldTyOk] at hT
    | RefinementType y U p =>
      simp only [fieldTyOk] at hT
      rw [hO.has_type] at h
      simp only [Bool.and_eq_true] at h
      exact lower_typed hO hM hRC (n + 1) v hsz m U T' E E'
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hT
    | ADTType s args =>
      simp only at hT
      obtain ⟨s', rfl, hmem⟩ := fieldTyOk_adt hT
      rw [hO.has_type] at h
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨hcm, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hd := List.all_eq_true.mp hM _ hmem
            simp only [hls] at hd
            have hk := List.all_eq_true.mp hd _ hcm
            simp only [bne_self_eq_false, Bool.false_or] at hk
            split at hk
            · next c' hK =>
              split at hk
              · next d i fs' hf =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hk
                obtain ⟨hn, hfs⟩ := hk
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                have hfl := lower_fields (Pin := .Program fns cs ss is eqm ft) hO
                  (lower_typed hO hM hRC n) (c' := c') (tps := tparams) (args := args)
                  (tenv := env_types E) fields fs' vs
                  (.Env (bind_types tparams args (env_types E)) []) (.Env [] []) rfl hvs
                  (hRC s _ s' hmem c fields c' d i fs' s3 tparams inv eq hlc hls hK hf) hfs hpv
                simp only [lowerV, hK, Option.getD_some]
                rw [hO.has_type]
                simp only [programWithR]
                rw [lookup_ctor_ofR Rf hf]
                simp only [← hn]
                rw [lookup_sort_of (findCtor_spec hf).1]
                simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all, bind_types]
                simpa [bind_types, programWithR] using hfl
              · cases hk
            · cases hk
          · cases h
        · cases h
      | _ => simp at h
    | _ => cases T' <;> simp [fieldTyOk] at hT
end Down

theorem real_hasV {D : List Data} {n d : Int} (h0 : 0 < d)
    (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) : HasV D (.RealV n d) .RealType := by
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, Inox.Bridge.gcd_nat] at hg
  have hc : Nat.Coprime n.natAbs d.toNat := by unfold Nat.Coprime; exact_mod_cast hg
  refine ⟨⟨n, d.toNat, by omega, hc⟩, rfl, ?_⟩
  simp only
  omega

section Vh
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {K : Id → Option Id} {D : List Data}
  {M : List (Ty × Id)} {Rf : List Refinement} {C : Codes}

/-- The induction hypothesis of `lower_vh`. -/
def VhIH (O : Oracle) (Pin : Program) (K : Id → Option Id) (C : Codes) (D : List Data)
    (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    VR K C v (lowerV K v) ∧ HasV D (lowerV K v) T'

theorem vh_fields (hO : O.Sound) {Pin : Program} {n : Nat}
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v)
    (ih : VhIH O Pin K C D M n) {c' : Id} {tps : List Id} {args : List Ty}
    {tenv : List TypeBinding} :
    ∀ (fs : List Param) (fs' : List (Id × Ty)) (vs : List Value) (E : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      refPos Rf c' (tps.zip (O.resolve_all tenv args)) fs fs' = true →
      fieldsMatch M (Inox.Simplified.substParams (tps.zip (O.resolve_all tenv args)) fs) fs' =
        true →
      O.params_have_types Pin E vs fs = true →
      VRs K C vs (lowerVs K vs) ∧ HasVs D (lowerVs K vs) (fs'.map Prod.snd)
  | [], [], [], _, _, _, _, _, _ => ⟨.nil, by simp [lowerVs, HasVs]⟩
  | [], [], _ :: _, _, _, _, _, _, h => by rw [hO.params_have_types] at h; simp at h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, h => by
    rw [hO.params_have_types] at h; simp at h
  | .Param f T :: fs, (f', T') :: fs', v :: vs, E, henv, hsz, hr, hm, h => by
    simp only [refPos, Bool.and_eq_true] at hr
    obtain ⟨⟨hinst, -⟩, hr⟩ := hr
    simp only [Inox.Simplified.substParams, fieldsMatch, Bool.and_eq_true] at hm
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    simp only [Bool.or_eq_true] at hm
    have hrest := vh_fields hO hC ih fs fs' vs (env_bind E f v)
      (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun w hw => hsz w (by simp [hw])) hr hm.2 hvs
    have hcode : ∀ ps b e, v = .ClosureV ps b e → T' = .IntegerType →
        VRs K C (v :: vs) (lowerVs K (v :: vs)) ∧
          HasVs D (lowerVs K (v :: vs)) (((f', T') :: fs').map Prod.snd) := by
      intro ps b e hv' hT'
      subst hv' hT'
      refine ⟨.cons (.code (hC _).choose_spec.1 (hC _).choose_spec.2) hrest.1, ?_⟩
      simp only [lowerVs, lowerV, List.map_cons, HasVs]
      exact ⟨trivial, hrest.2⟩
    rcases Bool.or_eq_true_iff.mp hinst with hinst | harr
    swap
    · cases T with
      | FunctionType Ts U =>
        have hsub : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args))
            (.FunctionType Ts U) = .FunctionType Ts U := rfl
        rw [hsub] at hm
        obtain ⟨hm1 | hm1, -⟩ := hm
        · cases T' <;> simp [fieldTyOk] at hm1
        simp only [Bool.and_eq_true] at hm1
        cases T' <;> simp at hm1
        have hres : O.resolve (env_types E) (.FunctionType Ts U) =
            .FunctionType (O.resolve_all (env_types E) Ts) (O.resolve (env_types E) U) := by
          rw [hO.resolve]
        obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO
          (sizeOf (env_types E) + sizeOf (Ty.FunctionType Ts U) + 1) _ E v (by omega) hv hres
        exact hcode ps b e rfl rfl
      | _ => simp [isArrow] at harr
    rcases hm with ⟨hm1 | hm1, -⟩
    swap
    · simp only [Bool.and_eq_true] at hm1
      obtain ⟨hm1, hm1'⟩ := hm1
      have hres := resolve_inst hO tps args tenv hinst
      rw [← henv] at hres
      generalize hsT : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = sT
        at hm1 hres
      cases sT <;> simp [isArrow] at hm1
      cases T' <;> simp at hm1'
      obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO (sizeOf (env_types E) + sizeOf T + 1) T E v
        (by omega) hv hres
      exact hcode ps b e rfl rfl
    have hT : fieldTyOk M (O.resolve (env_types E) T) T' = true := by
      rw [henv, resolve_inst hO tps args tenv hinst]
      exact hm1
    obtain ⟨h1, h2⟩ := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T T' E
      (by omega) hv hT
    exact ⟨.cons h1 hrest.1, by simp only [lowerVs, List.map_cons, HasVs]; exact ⟨h2, hrest.2⟩⟩
  | [], _ :: _, _, _, _, _, hr, _, _ => by simp [refPos] at hr
  | .Param _ _ :: _, [], _, _, _, _, hr, _, _ => by simp [refPos] at hr

/-- A value of the input of its type, where the type is lowered to a type of Logos, is related
to its lowering, which is of that type for `HasV`. -/
theorem lower_vh (hO : O.Sound) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) :
    ∀ n, VhIH O (.Program fns cs ss is eqm ft) K C D M n
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, T', E, hm, h, hT => by
    rw [hO.resolve] at hT
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldTyOk] at hT
      rw [hO.has_type] at h
      cases v <;> simp at h
      exact ⟨.prim rfl, trivial⟩
    | BooleanType =>
      cases T' <;> simp [fieldTyOk] at hT
      rw [hO.has_type] at h
      cases v <;> simp at h
      exact ⟨.prim rfl, trivial⟩
    | RealType =>
      cases T' <;> simp [fieldTyOk] at hT
      rw [hO.has_type] at h
      cases v <;> simp at h
      exact ⟨.prim rfl, real_hasV h.1 h.2⟩
    | TypeParameter a =>
      simp only at hT
      split at hT
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        rw [hO.has_type] at h
        simp only [hl] at h
        exact lower_vh hO hM hRC hC (n + 1) v hsz m u T' (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hT
      · cases T' <;> simp [fieldTyOk] at hT
    | RefinementType y U p =>
      simp only [fieldTyOk] at hT
      rw [hO.has_type] at h
      simp only [Bool.and_eq_true] at h
      exact lower_vh hO hM hRC hC (n + 1) v hsz m U T' E
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hT
    | ADTType s args =>
      simp only at hT
      obtain ⟨s', rfl, hmem⟩ := fieldTyOk_adt hT
      rw [hO.has_type] at h
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨hcm, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hd := List.all_eq_true.mp hM _ hmem
            simp only [hls] at hd
            have hk := List.all_eq_true.mp hd _ hcm
            simp only [bne_self_eq_false, Bool.false_or] at hk
            split at hk
            · next c' hK =>
              split at hk
              · next d i fs' hf =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hk
                obtain ⟨hn, hfs⟩ := hk
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                obtain ⟨hr, hv⟩ := vh_fields (Pin := .Program fns cs ss is eqm ft) hO hC
                  (lower_vh hO hM hRC hC n) (c' := c') (tps := tparams) (args := args)
                  (tenv := env_types E) fields fs' vs
                  (.Env (bind_types tparams args (env_types E)) []) rfl hvs
                  (hRC s _ s' hmem c fields c' d i fs' s3 tparams inv eq hlc hls hK hf) hfs hpv
                have hl : lowerV K (.ADTV c (erase_all (O.resolve_all (env_types E) args)) vs) =
                    .ADTV c' [] (lowerVs K vs) := by
                  simp only [lowerV, hK, Option.getD_some]
                rw [hl]
                exact ⟨.adt hK hr, by simp only [HasV, true_and]; exact ⟨d, i, fs', hf, hn, hv⟩⟩
              · cases hk
            · cases hk
          · cases h
        · cases h
      | _ => simp at h
    | _ => cases T' <;> simp [fieldTyOk] at hT
end Vh


/-- Binding the names `ys` to the values that `g` gives them. -/
theorem bind_map (g : Id → Value) : ∀ ys : List Id,
    ∃ bs, bind_all ys (ys.map g) = .Ok bs ∧ ∀ y ∈ ys, lookup_var bs y = .Ok (g y)
  | [] => ⟨[], by simp [bind_all], by simp⟩
  | y :: ys => by
    obtain ⟨bs, hbs, hl⟩ := bind_map g ys
    refine ⟨.Binding y (g y) :: bs, by simp [bind_all, hbs], fun x hx => ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp [lookup_var]
    · have hx' : x ∈ ys := by simpa [hxy] using hx
      simp [lookup_var, hxy, hl x hx']

theorem forall₂_map {D : List Data} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, HasV D (g p.1) p.2) →
      List.Forall₂ (HasV D) ((Γ.map Prod.fst).map g) (Γ.map Prod.snd)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (by simp)) (forall₂_map g fun q hq => h q (by simp [hq]))

theorem eval_and_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ es : List Expr, feval_and G O P f env es = .Ok (.BoolV true) ↔
      ∀ e ∈ es, feval G O P f env e = .Ok (.BoolV true)
  | [] => by rw [feval_and]; simp
  | e :: es => by
    rw [feval_and]
    have ih := eval_and_true (G := G) (O := O) (P := P) (f := f) (env := env) es
    unfold feval_bool
    cases he : feval G O P f env e with
    | Ok v =>
      cases v
      case BoolV b => cases b <;> simp [ih, he]
      all_goals simp [he]
    | Stuck => simp [he]
    | OutOfFuel => simp [he]

/-- A disjunction holds where its first disjunct does, or where it is false and the others
hold. -/
theorem or_cons_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true)) :
    feval G O P f env a = .Ok (.BoolV true) ∨
      (feval G O P f env a = .Ok (.BoolV false) ∧ feval G O P f env (.Or as) = .Ok (.BoolV true)) := by
  have h' : feval_or G O P f env (a :: as) = .Ok (.BoolV true) := by simpa only [feval] using h
  rw [feval_or] at h'
  unfold feval_bool at h'
  cases he : feval G O P f env a with
  | Ok v =>
    rw [he] at h'
    cases v
    case BoolV b =>
      cases b
      · exact .inr ⟨rfl, by simpa only [feval, Bool.false_eq_true, dite_false] using h'⟩
      · exact .inl rfl
    all_goals simp at h'
  | Stuck => rw [he] at h'; simp at h'
  | OutOfFuel => rw [he] at h'; simp at h'

theorem or_cons_of_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env a = .Ok (.BoolV true)) :
    feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true) := by
  simp only [feval]
  rw [feval_or]
  simp [feval_bool, h]

theorem or_cons_of_false {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env a = .Ok (.BoolV false))
    (hs : feval G O P f env (.Or as) = .Ok (.BoolV true)) :
    feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true) := by
  simp only [feval] at hs ⊢
  rw [feval_or]
  simp [feval_bool, h, hs]

theorem not_implies_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a b : Expr}
    (h : feval G O P f env (.Not (.Implies a b)) = .Ok (.BoolV true)) :
    feval G O P f env a = .Ok (.BoolV true) ∧ feval G O P f env (.Not b) = .Ok (.BoolV true) := by
  simp only [feval, feval_bool] at h ⊢
  revert h
  cases ha : feval G O P f env a with
  | Ok va =>
    cases va with
    | BoolV x =>
      cases x
      · simp
      · cases hb : feval G O P f env b with
        | Ok vb =>
          cases vb with
          | BoolV y => cases y <;> simp
          | _ => simp
        | _ => simp
    | _ => simp
  | _ => simp

theorem forall_zip_holds {α : Type} {p : α → α → Prop} {f : α → α → Bool} :
    ∀ {as bs : List α}, as.length = bs.length → (∀ x ∈ as.zip bs, f x.1 x.2 = true) →
      (∀ a b, f a b = true → p a b) → ∀ b ∈ bs, ∃ a ∈ as, p a b
  | [], [], _, _, _, b, hb => by simp at hb
  | a :: as, b' :: bs, hl, h, hp, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hp _ _ (h (a, b) List.mem_cons_self)⟩
    · obtain ⟨a', ha', hpa⟩ := forall_zip_holds (by simpa using hl)
        (fun x hx => h x (List.mem_cons_of_mem _ hx)) hp b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hpa⟩
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- The expressions of `typings` hold of values of the variables of the input of their types,
with enough fuel. -/
theorem typings_hold {O : Oracle} (hO : O.Sound) {R : InputRead} {vs : List Value}
    {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      FunPlain O R T v) vs
      (R.vars.map Prod.snd)) :
    ∀ e ∈ typings R, ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) e = .Ok (.BoolV true) := by
  intro e he
  simp only [typings, List.mem_flatMap, List.mem_append] at he
  obtain ⟨p, _, he | he⟩ := he
  · split at he
    · next s hT =>
      split at he
      · next s0 f eq hs =>
        simp only [List.mem_singleton] at he
        subst he
        obtain ⟨v, hx, hv⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 _ hT
        rcases hv with hv | hv
        · exact var_typing_holds hO hx hv.2.1 hs
        · simp [FunPlain] at hv
      · simp at he
    · simp at he
  split at he
  · next s hT =>
    split at he
    · next s0 inv eq c0 s1 fs hs hc =>
      obtain ⟨sel, _, he⟩ := List.mem_filterMap.mp he
      split at he
      · next s' hU =>
        split at he
        · next s'0 tp' f eq' hs' =>
          cases he
          obtain ⟨v, hx, hv⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 _ hT
          rcases hv with hv | hv
          · exact typing_holds hO hx hv.2.1 hs hc hU hs'
          · simp [FunPlain] at hv
        · cases he
      · cases he
    · simp at he
  · simp at he

/-- Fuel enough for each of a list of expressions is fuel enough for all. -/
theorem fuel_all {Q : Int → Expr → Prop} :
    ∀ (es : List Expr), (∀ e ∈ es, ∃ N : Int, ∀ m, N ≤ m → Q m e) →
      ∃ N : Int, ∀ e ∈ es, ∀ m, N ≤ m → Q m e
  | [], _ => ⟨0, by simp⟩
  | e :: es, h => by
    obtain ⟨N, hN⟩ := h e List.mem_cons_self
    obtain ⟨N', hN'⟩ := fuel_all es fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max N N', fun e' he' m hm => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hN m (le_trans (le_max_left _ _) hm)
    · exact hN' e' he' m (le_trans (le_max_right _ _) hm)

theorem more_nil (ω : List (Id × Id)) (ps : List Param) : more ω ps [] = [] := by
  unfold more
  split <;> simp_all

theorem more_sub (ω : List (Id × Id)) (ps : List Param) (vs : List Value) :
    List.Sublist ((more ω ps vs).map Prod.fst) ((moreKeys ω ps).map Prod.fst) := by
  unfold more
  split
  · next x T v =>
    simp only [moreKeys]
    cases witKind (baseTy T) <;> simp [List.map_map, Function.comp_def]
  · simp

theorem more_ty {O : Oracle} {Q : Program} (hO : O.Sound) (ω : List (Id × Id))
    {ps : List Param} {vs : List Value} {E : Env} (h : O.params_have_types Q E vs ps = true) :
    ∀ p ∈ more ω ps vs, ∃ T, (p.1, T) ∈ moreKeys ω ps ∧ WitV p.2 T := by
  intro p hp
  unfold more at hp
  split at hp
  · next x T v =>
    obtain ⟨v', hv', ht⟩ := one_param hO h
    cases hv'
    cases hk : witKind (baseTy T) with
    | none => simp [hk] at hp
    | some kd =>
      simp only [hk, List.mem_map] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      refine ⟨baseTy T, by simp only [moreKeys, hk]; exact List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
      have ht' := has_type_base hO _ ht
      cases hT : baseTy T <;> rw [hT] at hk ht' <;> rw [hO.has_type] at ht' <;>
        simp [witKind] at hk <;> cases v <;> simp_all [WitV]
  · cases hp

theorem wits_sub (O : Oracle) (P : Program) (ω : List (Id × Id)) (env : Env) (e : Expr) :
    List.Sublist ((wits O P ω env e).map Prod.fst) ((witKeys ω e).map Prod.fst) := by
  fun_induction wits O P ω env e
  next env ps body ih =>
    simp only [witKeys, List.map_append]
    exact (named_sub ω ps _).append ((more_sub ω ps _).append ih)
  next env e ih => simpa only [witKeys] using ih
  next => simp

open Classical in
theorem witness_cases (O : Oracle) (P : Program) (env : Env) (ps : List Param) (body : Expr) :
    O.params_have_types P env (witness O P env ps body) ps = true ∨
      witness O P env ps body = [] := by
  unfold witness
  split
  · next h => exact .inl (Classical.choose_spec (Nat.find_spec h)).1
  · exact .inr rfl

theorem named_nil (ω : List (Id × Id)) : ∀ ps : List Param, named ω ps [] = []
  | [] => rfl
  | .Param _ _ :: _ => rfl

theorem wits_ty {O : Oracle} {P : Program} (hO : O.Sound) (ω : List (Id × Id)) (env : Env)
    (e : Expr) : ∀ p ∈ wits O P ω env e, ∃ T, (p.1, T) ∈ witKeys ω e ∧ AWitV O P p.2 T := by
  fun_induction wits O P ω env e
  next env ps body ih =>
    intro p hp
    simp only [witKeys, List.mem_append] at hp ⊢
    rcases hp with hp | hp | hp
    · rcases witness_cases O P env ps body with h | h
      · obtain ⟨T, hT, hw⟩ := named_ty hO ω h p hp
        exact ⟨T, .inl hT, hw⟩
      · rw [h, named_nil] at hp
        cases hp
    · rcases witness_cases O P env ps body with h | h
      · obtain ⟨T, hT, hw⟩ := more_ty hO ω h p hp
        exact ⟨T, .inr (.inl hT), .inl hw⟩
      · rw [h, more_nil] at hp
        cases hp
    · obtain ⟨T, hT, hw⟩ := ih p hp
      exact ⟨T, .inr (.inr hT), hw⟩
  next env e ih => simpa only [witKeys] using ih
  next => simp

theorem witsC_sub (O : Oracle) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (ω : List (Id × Id))
    (env : Env) (e : Expr) :
    List.Sublist ((witsC O (.Program fns cs ss is eqs ft) ω env e).map Prod.fst)
      ((witKeysC fns ω e).map Prod.fst) := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witsC, witKeysC]
    cases lookup_fun fns f with
    | Ok d =>
      cases d with
      | FunDef _ tparams ps body =>
        simp only []
        cases bind_all ps (argVals O (.Program fns cs ss is eqs ft) env es) with
        | Ok bs => exact wits_sub O _ ω _ body
        | _ => simp
    | _ => simp
  all_goals exact wits_sub O _ ω env _

theorem witsC_ty {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (hO : O.Sound)
    (ω : List (Id × Id)) (env : Env) (e : Expr) :
    ∀ p ∈ witsC O (.Program fns cs ss is eqs ft) ω env e,
      ∃ T, (p.1, T) ∈ witKeysC fns ω e ∧ AWitV O (.Program fns cs ss is eqs ft) p.2 T := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witsC, witKeysC]
    cases lookup_fun fns f with
    | Ok d =>
      cases d with
      | FunDef _ tparams ps body =>
        simp only []
        cases bind_all ps (argVals O (.Program fns cs ss is eqs ft) env es) with
        | Ok bs => exact wits_ty hO ω _ body
        | _ => simp
    | _ => simp
  all_goals exact wits_ty hO ω env _

open Classical in
theorem argVals_eq {O : Oracle} {P : Program} {env : Env} {es : List Expr} {fuel : Int}
    {vs : List Value} (h0 : 0 ≤ fuel)
    (h : feval noGraph O P fuel env (.Tuple es) = .Ok (.TupleV vs)) : argVals O P env es = vs := by
  have h' : ∃ n : Nat, ∃ vs, feval noGraph O P n env (.Tuple es) = .Ok (.TupleV vs) :=
    ⟨fuel.toNat, vs, by rwa [Int.toNat_of_nonneg h0]⟩
  unfold argVals
  rw [dif_pos h']
  have hs := Classical.choose_spec (Classical.choose_spec h')
  have e1 := (Inox.FMono.feval_mono_all (le_max_left ((Classical.choose h' : Nat) : Int) fuel)
    _ _).ok hs
  have e2 := (Inox.FMono.feval_mono_all (le_max_right ((Classical.choose h' : Nat) : Int) fuel)
    _ _).ok h
  rw [e1] at e2
  simpa using e2

theorem flatMap_sub {α β γ : Type} {f : α → List (Id × β)} {g : α → List (Id × γ)} :
    ∀ {X : List α}, (∀ x ∈ X, List.Sublist ((f x).map Prod.fst) ((g x).map Prod.fst)) →
      List.Sublist ((X.flatMap f).map Prod.fst) ((X.flatMap g).map Prod.fst)
  | [], _ => by simp
  | x :: X, h => by
    simp only [List.flatMap_cons, List.map_append]
    exact (h x List.mem_cons_self).append (flatMap_sub fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem named_of_keys {O : Oracle} (hO : O.Sound) {Q : Program} (ω : List (Id × Id)) {y : Id} :
    ∀ {ps : List Param} {vs : List Value} {E : Env}, O.params_have_types Q E vs ps = true →
      y ∈ (keysOf ω ps).map Prod.fst → ∃ v, (y, v) ∈ named ω ps vs
  | [], _, _, _, h => by simp [keysOf] at h
  | .Param _ _ :: _, [], _, hp, _ => by rw [hO.params_have_types] at hp; simp at hp
  | .Param x T :: ps, v :: vs, E, hp, h => by
    rw [hO.params_have_types] at hp
    simp only [Bool.and_eq_true] at hp
    simp only [keysOf, List.map_append, List.mem_append] at h
    rcases h with h | h
    · cases hw : witVar ω x T with
      | none => simp [hw] at h
      | some yk =>
        simp only [hw, Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
          List.mem_singleton] at h
        subst h
        exact ⟨v, by simp [named, hw]⟩
    · obtain ⟨u, hu⟩ := named_of_keys hO ω hp.2 h
      exact ⟨u, by simp [named, hu]⟩

theorem witV_hasV {D : List Data} {v : Value} {T : Ty} (h : WitV v T) : HasV D v T := by
  unfold WitV at h
  split at h <;> simp_all [HasV]

theorem lookup_nodup {β : Type} {l : List (Id × β)} {p : Id × β}
    (hn : (l.map Prod.fst).Nodup) (h : p ∈ l) : l.lookup p.1 = some p.2 := by
  obtain ⟨b, hb, hm⟩ := lookup_of_mem h
  have := List.inj_on_of_nodup_map hn hm h rfl
  rw [hb, ← this]

/-- Where a constraint of the input holds, the expression of the query that it is lowered to
holds (`holdsCheck`). -/
theorem conjs_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ (n : Nat) (q : Expr), feval G O P f env q = .Ok (.BoolV true) →
      ∀ a ∈ conjs n q, feval G O P f env a = .Ok (.BoolV true)
  | 0, q, h, a, ha => by simp only [conjs, List.mem_singleton] at ha; subst ha; exact h
  | n + 1, q, h, a, ha => by
    unfold conjs at ha
    split at ha
    all_goals first
      | (simp only [List.mem_singleton] at ha; subst ha; exact h)
      | (obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
         simp only [feval] at h
         exact conjs_true _ e ((eval_and_true _).mp h e he) a hae)
      | (obtain ⟨h1, h2⟩ := not_implies_true h
         rcases List.mem_append.mp ha with ha | ha
         · exact conjs_true _ _ h1 a ha
         · exact conjs_true _ _ h2 a ha)

theorem lookup_bind_ne {env : Env} {x y : Id} {v : Value} (h : y ≠ x) :
    lookup_var (env_vars (env_bind env x v)) y = lookup_var (env_vars env) y := by
  cases env
  simp [env_bind, env_vars, lookup_var, h]

theorem lookup_bind_eq {env : Env} {x : Id} {v : Value} :
    lookup_var (env_vars (env_bind env x v)) x = .Ok v := by
  cases env
  simp [env_bind, env_vars, lookup_var]

theorem bool_of_eq {O : Oracle} (hO : O.Sound) {P : Program} {a b : Bool}
    (h : O.value_eq P (.BoolV a) (.BoolV b) = .Ok true) : a = b := by
  rw [hO.value_eq] at h
  simpa using h

/-- Where `q` holds, what `letsCheck` lowers it to holds. -/
theorem lets_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hS0 : S.tenv = []) (hNR : S.urefs = [])
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk O Ps P S C Cd up M)
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (Δ : List (Id × (Id → Option (Expr × LK)) × Expr))
      (K : List Id) (env : Env) (q q' : Expr) (fuel : Int), 0 ≤ fuel →
      env_types env = [] → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
      (∀ e ∈ Δ, ∃ envx v, env_types envx = [] ∧
        EnvOk G O P S.ctors C S.kinds Cd B e.2.1 envx env' ∧
        lookup_var (env_vars env) e.1 = .Ok v ∧ feval noGraph O Ps fuel envx e.2.2 = .Ok v) →
      (∀ x ∈ K, lookup_var (env_vars env) x = .Ok (.BoolV true)) →
      letsCheck S M ω tps n Γ Δ K q q' = true →
      feval noGraph O Ps fuel env q = .Ok (.BoolV true) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [letsCheck] at h
  | n + 1, Γ, Δ, K, env, q, q', fuel, h0, hty, hE, hΔ, hK, h, hq => by
    unfold letsCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨_, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ h)
        B env env' hE fuel (Int.self_le_toNat fuel) _ hq
      rw [vr_bool rv] at hm
      exact ⟨max fuel B', fun f hf => hm f hf⟩
    · split at h
      · next q'' x a b =>
        simp only [feval] at hq
        split at hq
        · next va hva =>
          refine lets_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps n _ _ _
            (env_bind env x va) b q' fuel h0 (by cases env; simpa [env_bind, env_types] using hty)
            (envOk_letDrop hE) ?_ ?_ h hq
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨env, va, hty, hE, lookup_bind_eq, hva⟩
            · obtain ⟨he, hne⟩ := List.mem_filter.mp he
              obtain ⟨envx, v, h1, h2, h3, h4⟩ := hΔ e he
              have hne : e.1 ≠ x := by simpa using hne
              exact ⟨envx, v, h1, h2, by rw [lookup_bind_ne hne]; exact h3, h4⟩
          · intro y hy
            obtain ⟨hy, hne⟩ := List.mem_filter.mp hy
            have hne : y ≠ x := by simpa using hne
            rw [lookup_bind_ne hne]
            exact hK y hy
        · cases hq
        · cases hq
      · next qs qs' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        simp only [feval] at hq
        rw [eval_and_true] at hq
        have hK' : ∀ y ∈ K ++ varConjs qs, lookup_var (env_vars env) y = .Ok (.BoolV true) := by
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hK y hy
          · simp only [varConjs, List.mem_filterMap] at hy
            obtain ⟨e, he, hey⟩ := hy
            split at hey
            · cases hey
              have := hq _ he
              simpa [feval] using this
            · cases hey
        obtain ⟨Bq, hBq⟩ := bound_all
          (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun e' he' => by
            obtain ⟨e, he, hh⟩ := forall_zip_holds h.1 h.2
              (fun a b hab => lets_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU
                htps n Γ Δ _ env a b fuel h0 hty hE hΔ hK' hab)
              e' he'
            exact hh (hq e he))
        refine ⟨Bq, fun f hf => ?_⟩
        simp only [feval]
        rw [eval_and_true]
        exact hBq f hf
      · next q'' x =>
        cases hf : Δ.find? (·.1 == x) with
        | none => simp [hf] at h
        | some e =>
          obtain ⟨x', Γx, a⟩ := e
          simp only [hf] at h
          have hmem := List.mem_of_find?_eq_some hf
          have hx : x' = x := by simpa using List.find?_some hf
          subst hx
          obtain ⟨envx, v, h1, h2, h3, h4⟩ := hΔ _ hmem
          simp only [feval] at hq
          simp only at h3
          rw [h3] at hq
          cases hq
          exact ⟨_, true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps
            1000 Γx envx a q' fuel h1 h2 h h4⟩
      · next x y a' b' =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
        obtain ⟨hxy, h⟩ := h
        cases hfx : Δ.find? (·.1 == x) with
        | none => simp [hfx] at h
        | some ex =>
          cases hfy : Δ.find? (·.1 == y) with
          | none => simp [hfx, hfy] at h
          | some ey =>
            obtain ⟨x', Γx, ax⟩ := ex
            obtain ⟨y', Γy, ay⟩ := ey
            simp only [hfx, hfy, Bool.and_eq_true] at h
            obtain ⟨⟨⟨hbx, hby⟩, htx⟩, hty'⟩ := h
            have hx : x' = x := by simpa using List.find?_some hfx
            have hy : y' = y := by simpa using List.find?_some hfy
            subst hx hy
            obtain ⟨envx, vx, h1, h2, h3, h4⟩ := hΔ _ (List.mem_of_find?_eq_some hfx)
            obtain ⟨envy, vy, k1, k2, k3, k4⟩ := hΔ _ (List.mem_of_find?_eq_some hfy)
            simp only at h3 k3
            obtain ⟨bx, rfl⟩ := boolShaped_bool hInl 1000 envx ax fuel vx hbx h4
            obtain ⟨by', rfl⟩ := boolShaped_bool hInl 1000 envy ay fuel vy hby k4
            simp only [feval, h3, k3] at hq
            split at hq
            · next same hsame =>
              cases hq
              have heq := bool_of_eq hO hsame
              subst heq
              have hbt : bx = true := by
                rcases hxy with hk | hk
                · have := hK _ hk
                  rw [h3] at this
                  simpa using this
                · have := hK _ hk
                  rw [k3] at this
                  simpa using this
              subst hbt
              have ex := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps
                1000 Γx envx ax a' fuel h1 h2 htx h4
              have ey := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps
                1000 Γy envy ay b' fuel k1 k2 hty' k4
              refine ⟨max (max fuel 0 + 2) B, fun f hf => ?_⟩
              have hv : O.value_eq P (.BoolV true) (.BoolV true) = .Ok true := by
                rw [hO.value_eq]; simp
              simp [feval, ex f hf, ey f hf, hv]
            · cases hq
            · cases hq
      · cases h

set_option maxHeartbeats 800000 in
theorem holds_sound {G : Graph} {O : Oracle} {Ps P Pc : Program} {S : LSig} (hO : O.Sound)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hS0 : S.tenv = []) (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps)
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk O Ps P S C Cd up M)
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} {T : List Expr}
    {ω : List (Id × Id)} {X : List Expr} (hty : env_types env = [])
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env')
    (hW : ∀ e ∈ X, ∀ p ∈ witsC O Ps ω env e, WitL S.ctors C env' p) :
    ∀ (n : Nat) (q q' : Expr) (fuel : Int), 0 ≤ fuel →
      (∀ e ∈ T, feval noGraph O Ps fuel env e = .Ok (.BoolV true)) →
      holdsCheck S Pc M Γ T ω X n q q' = true →
      feval noGraph O Ps fuel env q = .Ok (.BoolV true) →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, h, _ => by simp [holdsCheck] at h
  | n + 1, q, q', fuel, h0, hT, h, hq => by
    unfold holdsCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨_, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat ((lowers_sound _
            1000).1 _ _ _
            _ h)
        B env env' hE fuel (Int.self_le_toNat fuel) _ hq
      rw [vr_bool rv] at hm
      exact ⟨max fuel B', hm⟩
    · cases q' <;> simp only [andArgs, Option.any_none, Bool.false_eq_true,
        Option.any_some] at h
      next qs' =>
      obtain ⟨Bq, hBq⟩ := bound_all (l := qs')
        (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun a' ha' => by
          obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a' ha')
          exact holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE hW n a a' fuel
              h0 hT hh
            (conjs_true 1000 q hq a ha))
      refine ⟨Bq, fun f hf => ?_⟩
      simp only [feval]
      rw [eval_and_true]
      exact hBq f hf
    · split at h
      · next p =>
        obtain ⟨B1, h1⟩ :=
          holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE hW n q p fuel h0 hT
              h hq
        refine ⟨B1, fun f hf => ?_⟩
        have := h1 f hf
        simp only [feval, feval_bool, this, dite_true]
      · next p b' _ =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨hb, e, he, hep⟩ := h
        obtain ⟨_, v', rv, B1, -, hm⟩ :=
          lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat ((lowers_sound _
              1000).1 _ _
              _ _ hep)
          B env env' hE fuel (Int.self_le_toNat fuel) _ (hT e he)
        rw [vr_bool rv] at hm
        obtain ⟨B2, h2⟩ :=
          holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE hW n q b' fuel h0 hT
              hb hq
        refine ⟨max (max fuel B1) B2, fun f hf => ?_⟩
        have := h2 f (by omega)
        simp only [feval, feval_bool, hm f (by omega), this, dite_true]
      · next qs qs' _ =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        simp only [feval] at hq
        rw [eval_and_true] at hq
        obtain ⟨Bq, hBq⟩ := bound_all
          (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun e' he' => by
            obtain ⟨e, he, hh⟩ := forall_zip_holds h.1 h.2
              (fun a b hab => holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE
                  hW n a b
                  fuel h0 hT hab)
              e' he'
            exact hh (hq e he))
        refine ⟨Bq, fun f hf => ?_⟩
        simp only [feval]
        rw [eval_and_true]
        exact hBq f hf
      · next a a' =>
        rcases or_cons_true hq with hq1 | ⟨-, hn⟩
        · obtain ⟨B1, h1⟩ := holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE
              hW n a a' fuel h0 hT h hq1
          exact ⟨B1, fun f hf => or_cons_of_true (h1 f hf)⟩
        · simp [feval, feval_or] at hn
      · next a qs a' qs' _ =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hr⟩ := h
        rcases or_cons_true hq with hqa | ⟨hqa, hqr⟩
        · obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ ha) B env env' hE fuel (Int.self_le_toNat fuel) _ hqa
          rw [vr_bool rv] at hm
          exact ⟨max fuel B1, fun f hf => or_cons_of_true (hm f hf)⟩
        · obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ ha) B env env' hE fuel (Int.self_le_toNat fuel) _ hqa
          rw [vr_bool rv] at hm
          obtain ⟨B2, h2⟩ := holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE
              hW n _ _ fuel h0 hT hr hqr
          exact ⟨max (max fuel B1) B2, fun f hf =>
            or_cons_of_false (hm f (by omega)) (h2 f (by omega))⟩
      · next a b a' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := not_implies_true hq
        obtain ⟨B1, e1⟩ := holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE hW
            n _ _ fuel
            h0 hT h.1 h1
        obtain ⟨B2, e2⟩ := holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE hW
            n _ _ fuel
            h0 hT h.2 h2
        refine ⟨max B1 B2, fun f hf => ?_⟩
        simp only [feval, feval_and, feval_bool, e1 f (by omega), e2 f (by omega), dite_true]
      · next c a b c' a' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hc, ha⟩, hb⟩ := h
        simp only [feval] at hq
        split at hq
        · next bc hbc =>
          obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat ((lowers_sound _
                1000).1 _
                _ _ _ hc)
            B env env' hE fuel (Int.self_le_toNat fuel) _ (Lowered.eval_bool_ok hbc)
          rw [vr_bool rv] at hm
          cases bc
          · simp only [Bool.false_eq_true, dite_false] at hq
            obtain ⟨B2, h2⟩ := holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE
                hW n _ _
              fuel h0 hT hb hq
            refine ⟨max (max fuel B1) B2, fun f hf => ?_⟩
            have hc' : feval_bool G O P f env' c' = .Ok false := by
              simp [feval_bool, hm f (by omega)]
            simp only [feval]
            rw [hc']
            simp only [Bool.false_eq_true, dite_false]
            exact h2 f (by omega)
          · simp only [dite_true] at hq
            obtain ⟨B2, h2⟩ := holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE
                hW n _ _
              fuel h0 hT ha hq
            refine ⟨max (max fuel B1) B2, fun f hf => ?_⟩
            have hc' : feval_bool G O P f env' c' = .Ok true := by
              simp [feval_bool, hm f (by omega)]
            simp only [feval]
            rw [hc']
            simp only [dite_true]
            exact h2 f (by omega)
        · cases hq
        · cases hq
      · next ps' b' =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨hNR, hk⟩, ht⟩ := h
        refine ⟨max (max fuel 0 + 2) B, fun f hf => ?_⟩
        obtain ⟨tys', vars'⟩ := env'
        apply forall_of_all
        intro ws hws
        obtain ⟨bs, hbs⟩ := bind_all_ok (pht_len hO hws)
        have hE' := envOk_shadow hE hbs
        have htps := tps_spec hO vars' hws hbs
        have := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU
          (env' := .Env tys' (append_env bs vars'))
          (fun y T h1 h2 => by simpa only [env_vars] using htps y T h1 h2) 1000 _ env _ b' fuel
          hty hE' ht hq f (by omega)
        simp only [finstance, hbs]
        exact this
      · next ps body b' =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨⟨e, he, hee⟩, hf⟩ := h
        have hee := Inox.Lowered.exprEq_eq _ _ _ hee
        subst hee
        obtain ⟨c, hc, hcv⟩ := not_ok hq
        have hc' : feval noGraph O Ps fuel env (.Forall ps body) = .Ok (.BoolV false) := by
          cases c <;> simp_all
        obtain ⟨B1, h1⟩ :=
          false_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc 1000 Γ env _ b' fuel h0 hE hf
              hc'
            (fun p hp => hW _ he p hp)
        refine ⟨B1, fun f hf' => ?_⟩
        have := h1 f hf'
        simp [feval, feval_bool, this]
      · next f es b' =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨⟨e, he, hee⟩, hf⟩ := h
        have hee := Inox.Lowered.exprEq_eq _ _ _ hee
        subst hee
        split at hf
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hf
          obtain ⟨-, hfc⟩ := hf
          obtain ⟨c, hc, hcv⟩ := not_ok hq
          have hc' : feval noGraph O Ps fuel env (.FunctionInvocation f [] es) =
              .Ok (.BoolV false) := by
            cases c <;> simp_all
          obtain ⟨tparams, hFS⟩ := hInl f ps body hinl
          simp only [feval] at hc'
          split at hc'
          · next vs hvs =>
            obtain ⟨hpos, bs, hbs, hbody⟩ := Lowered.fcall_inv rfl hFS hc'
            have hE' : EnvOk G O P S.ctors C S.kinds Cd B (inlineCtx Γ ps es)
                (Env.Env (bind_types tparams [] (env_types env)) bs) env' := by
              intro p y k' hp
              unfold inlineCtx at hp
              split at hp
              · next x hx =>
                obtain ⟨w, hw1, hw2⟩ := Lowered.zip_lookup_eval ps es hvs hbs p _ hx
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hE x y k' hp
                simp only [feval, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := Lowered.zip_lookup_eval ps es hvs hbs p _ hx
                simp only [feval, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
                  fun _ _ => by simp only [feval]⟩
              · cases hp
            have hav : argVals O Ps env es = vs := argVals_eq h0 (by simp only [feval, hvs])
            have hw : ∀ p ∈ wits O Ps ω (Env.Env (bind_types tparams [] (env_types env)) bs) body,
                WitL S.ctors C env' p := by
              intro p hp
              apply hW _ he p
              revert hFS hav
              cases Ps with
              | Program fns cs ss is eqs ft =>
                intro hFS hav
                have hl' : lookup_fun fns f = .Ok (.FunDef f tparams ps body) := hFS
                simp only [witsC, hl', hav, hbs]
                exact hp
            obtain ⟨B1, h1⟩ :=
              false_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc 1000 _ _ body b'
                (fuel - 1) (by omega) hE' hfc hbody hw
            refine ⟨B1, fun f' hf' => ?_⟩
            have := h1 f' hf'
            simp [feval, feval_bool, this]
          · cases hc'
          · cases hc'
        · cases hf
      · next x a b a1 a2 b' =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at h
        obtain ⟨⟨⟨⟨b0, hs, hb0⟩, h12⟩, hk⟩, hb⟩ := h
        rw [Inox.Lowered.exprEq_eq _ _ _ hb0] at hs
        rw [← Inox.Lowered.exprEq_eq _ _ _ h12]
        simp only [feval] at hq
        split at hq
        · next va hva =>
          have hbq : feval noGraph O Ps fuel env b = .Ok (.BoolV true) := by
            rw [Inox.FMono.feval_none hO] at hq hva ⊢
            rw [← Inox.Simplified.subst_eval hva 1000 b b hs]
            exact hq
          obtain ⟨B2, e2⟩ := holds_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hPc hU hty hE
              hW n _ _
            fuel h0 hT hb hbq
          have hv : ∃ B1 : Int, ∃ v', ∀ f, B1 ≤ f →
              feval G O P f env' a1 = .Ok v' ∧ IsPrim v' = true := by
            rcases hk with hk | hk
            · obtain ⟨hh, v', rv, B1, -, hm⟩ :=
                lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat
                    ((lowers_sound _
                    1000).1 _ _ _ _ hk)
                B env env' hE fuel (Int.self_le_toNat fuel) _ hva
              cases hh
              exact ⟨max fuel B1, v', fun f hf => ⟨hm f hf, by rw [vr_prim rv rfl]; rfl⟩⟩
            · obtain ⟨hh, v', rv, B1, -, hm⟩ :=
                lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 fuel.toNat
                    ((lowers_sound _
                    1000).1 _ _ _ _ hk)
                B env env' hE fuel (Int.self_le_toNat fuel) _ hva
              cases hh with
              | prim hp =>
                exact ⟨max fuel B1, v', fun f hf => ⟨hm f hf, by rw [vr_prim rv hp]; exact hp⟩⟩
          obtain ⟨B1, v', hv⟩ := hv
          refine ⟨max B1 B2, fun f hf => ?_⟩
          obtain ⟨hv1, hv2⟩ := hv f (by omega)
          have heq : O.value_eq P v' v' = .Ok true := by
            clear hRef hMerge hBase
            rw [hO.value_eq]
            cases v' <;> simp_all [IsPrim]
          simp only [feval, feval_and, feval_bool, hv1, heq, e2 f (by omega), dite_true]
        · cases hq
        · cases hq
      · cases h

/-! ### Variables of sets and maps -/

/-- The values of the datatypes of `ds` are of their kinds and lowered as values are
(`lowerV`): what the elements of a set or a map of a variable need. -/
abbrev DataHas (Tk : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
    (K : Id → Option Id) (C : Codes) (cs : List Constructor) (ss : List ADTSort)
    (ds : Id → Bool) : Prop :=
  ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
    Has Tk Cd (.data s) x ∧ VR K C x (lowerV K x)

theorem ekOf_ve {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ : List (Id × Id)} {ds : Id → Bool} {A : Ty} (hD : DataHas Tk Cd K C cs ss ds)
    {e : EK} (he : ekOf τ ds A = some e) {x : Value} (hx : OfTy cs ss A x) :
    HE Tk Cd e x ∧ VE K C e x (lowE K e x) := by
  cases A with
  | IntegerType => cases he; cases hx; exact ⟨.prim rfl, rfl, rfl⟩
  | BooleanType => cases he; cases hx; exact ⟨.prim rfl, rfl, rfl⟩
  | TypeParameter a =>
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | tparam _ i => exact ⟨.wrap i, i, [], rfl, rfl⟩
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hD s hds x hx
      · cases he
    | cons _ _ => simp [ekOf] at he
  | _ => simp [ekOf] at he

theorem ekOf_ves {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ : List (Id × Id)} {ds : Id → Bool} {A : Ty} (hD : DataHas Tk Cd K C cs ss ds) {e : EK}
    (he : ekOf τ ds A = some e) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss A x) → VEs K C e xs (xs.map (lowE K e))
  | [], _ => trivial
  | x :: xs, h =>
    ⟨(ekOf_ve hD he (h x (.head _))).2, ekOf_ves hD he fun y hy => h y (.tail _ hy)⟩

theorem ekOf_ventries {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} {τ : List (Id × Id)} {ds : Id → Bool} {A B : Ty}
    (hD : DataHas Tk Cd K C cs ss ds)
    {k w : EK} (hk : ekOf τ ds A = some k) (hw : ekOf τ ds B = some w) :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss A a) →
      (∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss B b) →
      VEntries K C k w es (es.map (lowEntry K k w))
  | [], _, _ => trivial
  | .MapEntry a b :: es, h1, h2 =>
    ⟨(ekOf_ve hD hk (h1 a b (.head _))).2, (ekOf_ve hD hw (h2 a b (.head _))).2,
      ekOf_ventries hD hk hw (fun a' b' hm => h1 a' b' (.tail _ hm))
        (fun a' b' hm => h2 a' b' (.tail _ hm))⟩

/-- A variable of the input of a set or a map of elements of `ekOf` has the kind of its type,
and is lowered to its value of the query (`lowerQ`). -/
theorem sm_env {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)}
    (hD : DataHas Tk Cd K C cs ss ds) {T : Ty} {k : LK} (hs : smKind τ ds T = some k) {v : Value}
    (hv : OfTy cs ss T v) : Has Tk Cd k v ∧ VK K C k v (lowerQ K τ τs ds M T v) := by
  cases T with
  | SetType A =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
    cases hv with
    | @set _ A' xs h =>
      refine ⟨.set fun x hx => (ekOf_ve hD he (h x hx)).1, ?_⟩
      have hq : lowerQ K τ τs ds M (.SetType A) (.SetV A' xs) =
          .SetV (lowTy τs M A) (xs.map (lowE K e)) := by
        unfold lowerQ; simp [smKind, he]
      rw [hq]
      exact ekOf_ves hD he h
  | MapType A B =>
    simp only [smKind] at hs
    split at hs
    · next kk ww hk hw =>
      cases hs
      cases hv with
      | @map _ _ A' B' es d h1 h2 hd =>
        refine ⟨.map (fun a b hm => (ekOf_ve hD hk (h1 a b hm)).1)
          (fun a b hm => (ekOf_ve hD hw (h2 a b hm)).1)
          (ekOf_ve hD hw hd).1, ?_⟩
        have hq : lowerQ K τ τs ds M (.MapType A B) (.MapV A' B' es d) =
            .MapV (lowTy τs M A) (lowTy τs M B) (es.map (lowEntry K kk ww)) (lowE K ww d) := by
          unfold lowerQ; simp [smKind, hk, hw]
        rw [hq]
        exact ⟨ekOf_ventries hD hk hw h1 h2, (ekOf_ve hD hw hd).2⟩
    · cases hs
  | _ => simp [smKind] at hs

theorem ek_frag {D : List Data} {τ τs : List (Id × Id)} {M : List (Ty × Id)} {A : Ty}
    (hok : ekTyOk D τ τs M A = true) : FragTy D (lowTy τs M A) := by
  cases A with
  | IntegerType => trivial
  | BooleanType => trivial
  | TypeParameter a =>
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [lowTy, hs, FragTy]
      exact hok.2
    · cases hok
  | ADTType s Us =>
    cases Us with
    | nil => simp only [ekTyOk] at hok; simp only [lowTy, FragTy]; exact hok
    | cons _ _ => simp [ekTyOk] at hok
  | _ => simp [ekTyOk] at hok

theorem ek_hasV {D : List Data} {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)}
    {K : Id → Option Id} {A : Ty} {e : EK} {cs : List Constructor} {ss : List ADTSort}
    (hD : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      HasV D (lowerV K x) (.ADTType (lowData M s) []))
    (hok : ekTyOk D τ τs M A = true) (he : ekOf τ ds A = some e) {x : Value}
    (hx : OfTy cs ss A x) : HasV D (lowE K e x) (lowTy τs M A) := by
  cases A with
  | IntegerType => cases he; cases hx; trivial
  | BooleanType => cases he; cases hx; trivial
  | TypeParameter a =>
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [ekOf, hc, Option.map_some, Option.some.injEq] at he
      subst he
      cases hx with
      | tparam _ i =>
        simp only [lowE, wrapE, lowTy, hs]
        exact wrapOk_hasV hok.1 i
    · cases hok
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hD s hds x hx
      · cases he
    | cons _ _ => simp [ekOf] at he
  | _ => simp [ekOf] at he

theorem ek_eqTy {D : List Data} (hF : FoData D) {τ τs : List (Id × Id)} {M : List (Ty × Id)}
    {A : Ty} (hok : ekTyOk D τ τs M A = true) : EqTy D (lowTy τs M A) := by
  refine ⟨?_, .inr hF⟩
  cases A with
  | IntegerType => trivial
  | BooleanType => trivial
  | TypeParameter a =>
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs => simp only [lowTy, hs]; trivial
    · cases hok
  | ADTType s Us =>
    cases Us with
    | nil => simp only [lowTy]; trivial
    | cons _ _ => simp [ekTyOk] at hok
  | _ => simp [ekTyOk] at hok

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query. -/
theorem sm_hasV {D : List Data} (hF : FoData D) {τ τs : List (Id × Id)} {ds : Id → Bool}
    {M : List (Ty × Id)} {T' T : Ty} {K : Id → Option Id}
    {cs : List Constructor} {ss : List ADTSort}
    (hD : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      HasV D (lowerV K x) (.ADTType (lowData M s) []))
    (hT : smTyOk D τ τs ds M T' T = true) {v : Value} (hv : OfTy cs ss T' v) :
    HasV D (lowerQ K τ τs ds M T' v) T := by
  simp only [smTyOk, Bool.and_eq_true] at hT
  obtain ⟨⟨hk, hty⟩, hel⟩ := hT
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  cases T' with
  | SetType A =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (show (ekOf τ ds A).isSome = true by
      simpa [smKind] using hk)
    cases hv with
    | @set _ A' xs h =>
      have hq : lowerQ K τ τs ds M (.SetType A) (.SetV A' xs) =
          .SetV (lowTy τs M A) (xs.map (lowE K e)) := by
        unfold lowerQ; simp [smKind, he]
      rw [hq]
      simp only [smTy, HasV]
      refine ⟨trivial, ⟨ek_frag hel, .inl (ek_eqTy hF hel)⟩, hasVall_iff.mpr fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ek_hasV hD hel he (h y hy)
  | MapType A B =>
    simp only [Bool.and_eq_true] at hel
    obtain ⟨⟨hA, hB⟩, hinf⟩ := hel
    simp only [smKind] at hk
    split at hk
    · next kk ww hka hwb =>
      cases hv with
      | @map _ _ A' B' es d h1 h2 hd =>
        have hq : lowerQ K τ τs ds M (.MapType A B) (.MapV A' B' es d) =
            .MapV (lowTy τs M A) (lowTy τs M B) (es.map (lowEntry K kk ww)) (lowE K ww d) := by
          unfold lowerQ; simp [smKind, hka, hwb]
        rw [hq]
        simp only [smTy, HasV]
        refine ⟨trivial, trivial, ek_frag hA, ek_frag hB,
          ⟨infSort_finite hinf, ek_eqTy hF hA, ek_eqTy hF hB⟩, ek_hasV hD hB hwb hd,
          hasEs_iff.mpr fun en hen => ?_⟩
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hen
        exact ⟨ek_hasV hD hA hka (h1 a b hab), ek_hasV hD hB hwb (h2 a b hab)⟩
    · cases hk
  | _ => simp [smKind] at hk

theorem typed_of_sm {O : Oracle} {R : InputRead} {T : Ty} {v : Value} {τ : List (Id × Id)}
    {ds : Id → Bool} (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (smKind τ ds T).isSome = true) : OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [smKind, FunPlain]

theorem typed_of_not_fun {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (isPrimTy T || isDataTy T) = true) :
    OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [isPrimTy, isDataTy, FunPlain]

theorem funTyped_of {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : isFunTy T = true) :
    FunPlain O R T v := by
  rcases h with h | h
  · cases T <;> simp [isFunTy] at hT
    simp [isFnTy] at h
  · exact h

theorem nfn_of_prim {T : Ty} (h : (isPrimTy T || isDataTy T) = true) : isFnTy T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isFnTy]

theorem typed_of_not_fun' {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [isPrimTy, isDataTy, isTupTy, isConvTy, FunPlain]

theorem nfn_of_prim' {T : Ty} (h : (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    isFnTy T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isTupTy, isConvTy, isFnTy]

theorem not_fun_of_tup {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) : isFunTy T = false := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem smKind_tup {D : List Data} {M : List (Ty × Id)} {τ : List (Id × Id)} {ds : Id → Bool}
    {T T' : Ty} (h : tupTyOk D M T T' = true) : smKind τ ds T = none := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem wrapTy_tup {D : List Data} {M : List (Ty × Id)} {τ : List (Id × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) : wrapTy τ T = none := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem tup_of_tupTyOk {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) :
    (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem not_fun_of_prim {T : Ty} (h : (isPrimTy T || isDataTy T) = true) : isFunTy T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isFunTy]

theorem not_fun_of_field {M : List (Ty × Id)} {T T' : Ty} (h : fieldTyOk M T T' = true) :
    isFunTy T = false := by
  cases T <;> simp_all [fieldTyOk, isFunTy]

/-- The function values `u` and `v` behave the same: their applications to the same arguments
have the same values. -/
def Beh (O : Oracle) (P : Program) (u v : Value) : Prop :=
  ∀ xs r, (∃ n, apply O P n u xs = .Ok r) ↔ (∃ n, apply O P n v xs = .Ok r)

open Classical in
/-- The function values by their codes: the even code of a value stands for that value alone,
and the odd code that follows it for the function values that behave as it does. -/
noncomputable def codes (O : Oracle) (P : Program) (j : Int) : Option (Value → Prop) :=
  if h : ∃ v, vcode v = j then some (· = h.choose)
  else if h : ∃ v, vcode v + 1 = j then some fun u => Beh O P u h.choose
  else none

theorem codes_eq (O : Oracle) (P : Program) (v : Value) : codes O P (vcode v) = some (· = v) := by
  have h : ∃ w, vcode w = vcode v := ⟨v, rfl⟩
  simp only [codes, h, dite_true, Option.some.injEq]
  rw [vcode_inj h.choose_spec]

theorem codes_beh (O : Oracle) (P : Program) (v : Value) :
    codes O P (vcode v + 1) = some fun u => Beh O P u v := by
  have h0 : ¬ ∃ w, vcode w = vcode v + 1 := by
    rintro ⟨w, hw⟩; simp only [vcode] at hw; omega
  have h : ∃ w, vcode w + 1 = vcode v + 1 := ⟨v, rfl⟩
  simp only [codes, h0, h, dite_false, dite_true, Option.some.injEq]
  rw [vcode_inj (by have := h.choose_spec; omega : vcode h.choose = vcode v)]

theorem beh_refl (O : Oracle) (P : Program) (v : Value) : Beh O P v v := fun _ _ => Iff.rfl

theorem beh_symm {O : Oracle} {P : Program} {u v : Value} (h : Beh O P u v) : Beh O P v u :=
  fun xs r => (h xs r).symm

theorem beh_trans {O : Oracle} {P : Program} {u v w : Value} (h1 : Beh O P u v)
    (h2 : Beh O P v w) : Beh O P u w :=
  fun xs r => (h1 xs r).trans (h2 xs r)

/-- The code of the function values that behave as `v` does: the odd code that follows the code
of one of them, the same for all of them. -/
noncomputable def lcode (O : Oracle) (P : Program) (v : Value) : Int :=
  vcode (@Classical.epsilon Value ⟨.UnitV⟩ fun u => Beh O P u v) + 1

theorem lcode_eq {O : Oracle} {P : Program} {u v : Value} (h : Beh O P u v) :
    lcode O P u = lcode O P v := by
  have : (fun w => Beh O P w u) = (fun w => Beh O P w v) :=
    funext fun w => propext ⟨fun hw => beh_trans hw h, fun hw => beh_trans hw (beh_symm h)⟩
  simp only [lcode, this]

theorem codes_lcode (O : Oracle) (P : Program) (v : Value) :
    codes O P (lcode O P v) = some fun u => Beh O P u v := by
  have he : Beh O P (@Classical.epsilon Value ⟨.UnitV⟩ fun u => Beh O P u v) v :=
    @Classical.epsilon_spec Value (fun u => Beh O P u v) ⟨v, beh_refl O P v⟩
  rw [lcode, codes_beh]
  congr 1
  exact funext fun u => propext ⟨fun hu => beh_trans hu he, fun hu => beh_trans hu (beh_symm he)⟩

theorem codes_code (O : Oracle) (P : Program) (v : Value) :
    ∃ B, codes O P (vcode v) = some B ∧ B v :=
  ⟨_, codes_eq O P v, rfl⟩

/-- The applications of the members of the class of a code to the same arguments have the same
results. -/
theorem det_codes {O : Oracle} (hO : O.Sound) {P : Program} {j : Int} {B : Value → Prop}
    {w : Value} (hj : codes O P j = some B) (hbj : B w) {xs : List Value} {n : Int} {r : Value}
    (ha : apply O P n w xs = .Ok r) :
    ∀ w0 n0 r0, B w0 → apply O P n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 h h0
  unfold codes at hj
  split at hj
  · cases hj
    subst h hbj
    rw [← Inox.FMono.fapply_none hO] at ha h0
    exact Inox.FMono.fapply_ok_unique h0 ha
  · split at hj
    · cases hj
      obtain ⟨m, hm⟩ := (hbj xs r).mp ⟨n, ha⟩
      obtain ⟨m0, hm0⟩ := (h xs r0).mp ⟨n0, h0⟩
      rw [← Inox.FMono.fapply_none hO] at hm hm0
      exact Inox.FMono.fapply_ok_unique hm0 hm
    · cases hj

/-! ## Applications of function values over datatypes -/

theorem ofTy_field {R : InputRead} {S : List Id} {A : Id → List Ty} {k : LK} {v : Value}
    (h1 : ∀ s, k = .data s → s ∈ S → OfTy R.ctors R.sorts (.ADTType s (A s)) v)
    (h3 : k = .int → ∃ n, v = .IntV n) :
    ∀ T, plainField S A T = true → k = fieldKindOfTy T → OfTy R.ctors R.sorts T v := by
  intro T hp hk
  cases T with
  | IntegerType =>
    obtain ⟨n, rfl⟩ := h3 hk
    exact .int n
  | ADTType s args =>
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true] at hp
    cases tysEqB_eq hp.2
    exact h1 s hk hp.1
  | RefinementType x T p => exact .refine (ofTy_field h1 h3 T hp hk)
  | _ => simp [plainField] at hp

/-- A value of the kind of a sort of `S` is of the type of the sort, the values of the kinds of
fields of the types `plainField S` are of those types, and a value of the kind of the integers is
an integer. -/
theorem ofTy_of_has {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds Cd k v) :
    (∀ s, k = .data s → s ∈ S → OfTy R.ctors R.sorts (.ADTType s (L.instTargs R s)) v) ∧
    (∀ fs : List Param, k = .tuple (fs.map fieldKindOf) →
      (∀ f T, .Param f T ∈ fs → plainField S (L.instTargs R) T = true) →
        ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts fs vs) ∧
    (k = .int → ∃ n, v = .IntV n) := by
  induction h with
  | int n => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ => ⟨n, rfl⟩⟩
  | prim _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | any _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bool _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | set _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | mset _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | map _ _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bv _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | char _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | unit => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | tupleNil =>
    refine ⟨fun _ h => (by cases h), fun fs h _ => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons _ _ => simp at h
  | @tupleCons k ks v vs _ _ ih1 ihr =>
    refine ⟨fun _ h => (by cases h), fun fs h hp => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => simp at h
    | cons p fs =>
      simp only [List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      obtain ⟨ws, hws, hofs⟩ := ihr.2.1 fs (by rw [hks]) (fun f T hm => hp f T (by simp [hm]))
      cases hws
      obtain ⟨f, T⟩ := p
      have hpT := hp f T (by simp)
      refine ⟨v :: _, rfl, .cons ?_ hofs⟩
      exact ofTy_field ih1.1 ih1.2.2 T hpT hk
  | @data s c tps ks vs hc _ ih =>
    refine ⟨fun s0 hs0 hm => ?_, fun _ h => (by cases h), fun h => (by cases h)⟩
    cases hs0
    obtain ⟨fs, c0, hl, rfl, rfl⟩ : ∃ fs c0, lookup_ctor R.ctors c = .Ok (.Constructor c0 s fs) ∧
        tps = L.instTargs R s ∧ ks = (L.instFields R s fs).map (L.fieldKind R) := by
      revert hc
      simp only [Link.sig]
      split
      · intro hc
        cases hc
        exact ⟨_, _, by assumption, rfl, rfl⟩
      · intro hc
        cases hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, eq, hls, hlen, herase, hcs⟩ := plainSort_spec (List.all_eq_true.mp hS s hm)
    rw [instFields_eq, instFieldsA_of hls] at ih
    have hfs := hcs _ _ _ hmem rfl
    simp only [List.all_eq_true] at hfs
    rw [fieldKinds_nfn L R (fun f T hm => nfn_of_plainField (hfs (.Param f T) hm))] at ih
    obtain ⟨ws, hws, hofs⟩ := ih.2.1 _ rfl (fun f T hm => hfs (.Param f T) hm)
    cases hws
    exact .adt hl hls hlen hofs herase
  | wrap _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | code _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩

theorem ofTys_params {cs : List Constructor} {ss : List ADTSort} (x : Id) :
    ∀ {Ts : List Ty} {vs : List Value}, OfTys cs ss (Ts.map (.Param x)) vs →
      List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h (ofTys_params x hr)

/-- The arguments of the kinds of parameters of the types `plainField S` are of those types. -/
theorem args_of_has {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {Ts : List Ty}
    {xs : List Value} (hTs : ∀ T ∈ Ts, plainField S (L.instTargs R) T = true)
    (h : Has (L.sig R).kinds Cd (.tuple (Ts.map fieldKindOfTy)) (.TupleV xs)) :
    List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts := by
  have he : Ts.map fieldKindOfTy = (Ts.map (Param.Param "")).map fieldKindOf := by
    simp [List.map_map, Function.comp_def, fieldKindOf]
  rw [he] at h
  obtain ⟨ws, hws, hofs⟩ := (ofTy_of_has hS h).2.1 _ rfl (fun f T hm => by
    obtain ⟨T', hT', he'⟩ := List.mem_map.mp hm
    cases he'
    exact hTs T hT')
  cases hws
  exact ofTys_params "" hofs

/-- A closure of a type is of a type of function values. -/
theorem ofTy_closure_fn {cs : List Constructor} {ss : List ADTSort} {T : Ty} {ps : List Param}
    {b : Expr} {e : Env} (h : OfTy cs ss T (.ClosureV ps b e)) : isFnTy T = true := by
  cases h with
  | refine h => simpa [isFnTy] using ofTy_closure_fn h
  | fn => rfl

/-- A primitive value of a type is not of a type of function values. -/
theorem ofTy_prim_nfn {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → IsPrim v = true → isFnTy T = false
  | _, _, .refine h, hp => by simpa [isFnTy] using ofTy_prim_nfn h hp
  | _, _, .fn, hp => by simp [IsPrim] at hp
  | _, _, .int _, _ | _, _, .bool _, _ | _, _, .real _, _ | _, _, .bv _, _
  | _, _, .tparam _ _, _ | _, _, .adt _ _ _ _ _, _ | _, _, .char _, _ | _, _, .unit, _ => rfl

theorem vr_unique_prim {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} {T : Ty} {v u v' : Value} (hp : IsPrim v = true) (hv : OfTy cs ss T v)
    (hu : OfTy cs ss T u) (h1 : VR K C v v') (h2 : VR K C u v') : v = u := by
  have := vr_prim h1 hp
  subst this
  cases h2 with
  | prim _ => rfl
  | adt _ _ => simp [IsPrim] at hp
  | tuple _ => simp [IsPrim] at hp
  | code _ _ => exact absurd (ofTy_prim_nfn hv hp) (by simp [ofTy_closure_fn hu])

/-- A value without function values in it: a primitive value, or a construction of such
values. -/
inductive CloFree : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : CloFree v
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, CloFree x) :
      CloFree (.ADTV c tps vs)

theorem cloFree_adt {c : Id} {tps : List Ty} {vs : List Value}
    (h : CloFree (.ADTV c tps vs)) : ∀ x ∈ vs, CloFree x := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | adt h => exact h

theorem not_cloFree_closure {ps : List Param} {b : Expr} {e : Env} :
    ¬ CloFree (.ClosureV ps b e) := fun h => by
  cases h with
  | prim hp => simp [IsPrim] at hp

/-- The results of the applications of the members of a class of one function value to the same
arguments are the same. -/
theorem det_single {O : Oracle} (hO : O.Sound) {P : Program} {w : Value} {xs : List Value}
    {n : Int} {r : Value} (ha : apply O P n w xs = .Ok r) :
    ∀ w0 n0 r0, (fun u => u = w) w0 → apply O P n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 h h0
  subst h
  rw [← Inox.FMono.fapply_none hO] at ha h0
  exact Inox.FMono.fapply_ok_unique h0 ha

mutual
/-- A value of a type of `plainField S A` has no function values in it. -/
theorem cloFree_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → plainField S A T = true → CloFree v
  | _, _, .int _, _ => .prim rfl
  | _, _, .refine h, hp => cloFree_plain hS h (by simpa [plainField] using hp)
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs _ he, hp => by
    subst he
    simp only [plainField, Bool.and_eq_true, List.contains_iff_mem] at hp
    obtain ⟨hmem, htps⟩ := hp
    have htps' := tysEqB_eq htps
    have hps := List.all_eq_true.mp hS _ hmem
    simp only [plainSort, hs, Bool.and_eq_true] at hps
    have hcm := (Inox.Simplified.lookup_ctor_mem hc).1
    have hc' := List.all_eq_true.mp hps.2 _ hcm
    simp only [bne_self_eq_false, Bool.false_or] at hc'
    rw [← htps'] at hc'
    exact .adt (cloFrees_plain hS hvs hc')
  | _, _, .bool _, hp | _, _, .real _, hp | _, _, .bv _, hp | _, _, .tparam _ _, hp
  | _, _, .fn, hp | _, _, .set _, hp | _, _, .map _ _ _, hp => by simp [plainField] at hp
  | _, _, .char _, _ | _, _, .unit, _ => .prim rfl
/-- `cloFree_plain` of the fields. -/
theorem cloFrees_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (fs.all fun | .Param _ T => plainField S A T) = true → ∀ x ∈ vs, CloFree x
  | _, _, .nil, _ => fun _ h => by simp at h
  | _, _, .cons h hr, hp =>
    have hp' : _ ∧ _ := by simpa only [List.all_cons, Bool.and_eq_true] using hp
    have h1 := cloFree_plain hS h hp'.1
    have h2 := cloFrees_plain hS hr hp'.2
    fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h1, h2 x hx]
end

/-- Values of integer or Boolean types have no function values in them. -/
theorem cloFree_ib {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hT T List.mem_cons_self
      cases T <;> simp [intOrBool] at this <;> cases h <;> exact .prim rfl
    · exact cloFree_ib (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

/-- Values of the types of `plainField S A`, of type parameters that `τ` wraps, or Booleans
have no function values in them. -/
theorem cloFree_wrap {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ T = .BooleanType) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hT T List.mem_cons_self with hp | hp | rfl
      · exact cloFree_plain hS h hp
      · cases T <;> simp [wrapTy] at hp
        cases h; exact .prim rfl
      · cases h; exact .prim rfl
    · exact cloFree_wrap hS (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

mutual
/-- Values of a type, without function values in them, that are lowered to the same value are
the same, where `K` maps distinct constructors to distinct constructors. -/
theorem vr_unique {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {T : Ty} {v u v' : Value}, OfTy cs ss T v → OfTy cs ss T u → CloFree v → VR K C v v' →
      VR K C u v' → v = u
  | _, _, _, _, hv@(.int _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.bool _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.real _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.bv _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.char _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@.unit, hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.tparam _ _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, .refine h, hu, hf, h1, h2 => by
    cases hu with
    | refine hu => exact vr_unique hK h hu hf h1 h2
  | _, _, _, _, .fn, _, hf, _, _ => absurd hf not_cloFree_closure
  | _, _, _, _, .adt hc hs _ hvs he, hu, hf, h1, h2 => by
    have hf' := cloFree_adt (he ▸ hf)
    cases hu with
    | adt hc' hs' _ hus he' =>
      subst he he'
      rw [hs] at hs'
      cases hs'
      cases h1 with
      | prim hp => simp [IsPrim] at hp
      | adt hk hs1 =>
        cases h2 with
        | prim hp => simp [IsPrim] at hp
        | adt hk' hs2 =>
          have := hK _ _ _ hk hk'
          subst this
          rw [hc] at hc'
          cases hc'
          rw [vrs_unique hK hvs hus hf' hs1 hs2]
/-- `vr_unique` of the fields. -/
theorem vrs_unique {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {fs : List Param} {vs us vs' : List Value}, OfTys cs ss fs vs → OfTys cs ss fs us →
      (∀ x ∈ vs, CloFree x) → VRs K C vs vs' → VRs K C us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases h1 with
    | cons a as =>
      cases h2 with
      | cons b bs =>
        rw [vr_unique hK h h' (hf _ List.mem_cons_self) a b,
          vrs_unique hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) as bs]
end

theorem vrs_unique_tys {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {Ts : List Ty} {vs us vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts → (∀ x ∈ vs, CloFree x) →
      VRs K C vs vs' → VRs K C us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases h1 with
    | cons a as =>
      cases h2 with
      | cons b bs =>
        rw [vr_unique hK h h' (hf _ List.mem_cons_self) a b,
          vrs_unique_tys hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) as bs]

mutual
/-- Values of a type of `plainQField S` that are the same SMT values are the same. -/
theorem trV_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (v v' : Value) (T : Ty), plainQField S T = true → HasV D v T → HasV D v' T →
      trV D v = trV D v' → v = v'
  | v, v', T, hT, h1, h2, h => by
    cases T with
    | IntegerType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | BooleanType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [plainQField] at hT
      | nil =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i c tps vs c' tps' vs'
      obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
      obtain ⟨rfl, d', i', fs', hc', hd', hvs'⟩ := h2
      have hl := (hasVs_iff.mp hvs).length_eq
      have hl' := (hasVs_iff.mp hvs').length_eq
      simp only [List.length_map] at hl hl'
      obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc hc' hl hl').mp h
      rw [hc] at hc'
      cases hc'
      simp only [plainQField, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [plainData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        rw [trVs_inj_plain hD hS vs vs' (fs.map Prod.snd)
          (fun T hT => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
            exact hfs f hf) hvs hvs' hm]
      · cases hp
    | _ => simp [plainQField] at hT
/-- `trV_inj_plain` of lists. -/
theorem trVs_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, plainQField S T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) → vs = vs'
  | [], [], _, _, _, _, _ => rfl
  | v :: vs, v' :: vs', T :: Ts, hT, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    rw [trV_inj_plain hD hS v v' T (hT T (by simp)) h1.1 h2.1 h.1,
      trVs_inj_plain hD hS vs vs' Ts (fun U hU => hT U (by simp [hU])) h1.2 h2.2 h.2]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1
end

/-- The value `w` is a function value of the type of those whose applications call `g`. -/
def CodeTy (O : Oracle) (R : InputRead) (L : Link) (g : Id) (w : Value) : Prop :=
  ∃ T, L.appTy R g = some T ∧ FunPlain O R T w

theorem resOk_lower {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {τ : List (Id × Id)} {U T' : Ty}
    (hM : dataMapOk cs ss K D M = true) (h : resOk D M τ U T' = true) {r : Value}
    (hr : OfTy cs ss U r) : HasV D (lowerIn K τ U r) T' := by
  unfold resOk at h
  split at h
  · next c hw =>
    split at h
    · cases U <;> simp [wrapTy] at hw
      cases hr with
      | tparam _ i =>
        simp only [lowerIn, wrapTy, hw]
        exact wrapOk_hasV h i
    · cases h
  · next hw =>
    rw [lowerIn_none hw]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨he, hU⟩ | ⟨-, hf⟩
    · rw [Inox.Lowered.tyEq_eq _ _ _ he]
      rcases hU with hU | hU <;> cases U <;> simp at hU <;> cases hr <;> simp [lowerV, HasV]
    · exact (lower_ty (C := fun _ => some fun _ => True) hM (fun _ => ⟨_, rfl, trivial⟩) hr
        hf).2

/-- The result of an application of a function value is of the kind of the result of its type,
and is related by it to its lowering. -/
theorem resOk_vk {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} {U T' : Ty}
    (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v)
    (h : resOk D M τ U T' = true)
    {r : Value} (hr : OfTy cs ss U r) :
    Has T Cd (resKind τ U) r ∧ VK K C (resKind τ U) r (lowerIn K τ U r) := by
  unfold resOk at h
  split at h
  · next c hw =>
    simp only [resKind, hw]
    cases U <;> simp [wrapTy] at hw
    cases hr with
    | tparam _ i =>
      simp only [lowerIn, wrapTy, hw]
      exact ⟨.wrap i, i, [], rfl, rfl⟩
  · next hw =>
    simp only [resKind, hw, lowerIn_none hw]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hU, hf⟩
    · have hp : IsPrim r = true := by
        rcases h.2 with hU | hU <;> cases U <;> simp at hU <;> cases hr <;> rfl
      have hl : lowerV K r = r := by
        rcases h.2 with hU | hU <;> cases U <;> simp at hU <;> cases hr <;> rfl
      rw [hl]
      exact ⟨has_of_typed hr (by cases hr <;> simp_all [IsPrim, isFnTy]),
        vk_of_vr (kindOfTy_plain U) (.prim hp)⟩
    · cases U <;> try (simp at hU; done)
      exact ⟨.any r, (lower_ty hM hC hr hf).1⟩

/-- The arguments of the kinds of parameters of the types `plainField S`, or of type parameters
that `τ` matches with wrappers, are of those types. -/
theorem args_of_has_wrap {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, plainField S (L.instTargs R) T = true ∨ (wrapTy τ T).isSome = true ∨
        T = .BooleanType) →
      Has (L.sig R).kinds Cd (.tuple (Ts.map (paramKind τ))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | T :: Ts, xs, hT, h => by
    simp only [List.map_cons] at h
    cases h with
    | @tupleCons _ _ v0 _ h1 hr =>
      refine .cons ?_ (args_of_has_wrap hS (fun U hU => hT U (by simp [hU])) hr)
      cases hw : wrapTy τ T with
      | some c =>
        simp only [paramKind, hw] at h1
        cases T <;> simp [wrapTy] at hw
        cases h1
        exact .tparam _ _
      | none =>
        simp only [paramKind, hw] at h1
        rcases hT T (by simp) with hp | hp | rfl
        swap
        · simp [hw] at hp
        swap
        · cases h1; exact .bool _
        have h1' : Has (L.sig R).kinds Cd (fieldKindOfTy T) v0 := by
          cases T <;> first | exact h1 | simp [plainField] at hp
        have := args_of_has (L := L) hS (Ts := [T]) (fun U hU => by
          simp only [List.mem_singleton] at hU; subst hU; exact hp) (.tupleCons h1' .tupleNil)
        cases this with
        | cons h _ => exact h

/-- Values of the types `Ts` that are related to the same values by the kinds of the parameters
of these types are the same. -/
theorem vks_unique_tys {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {vs us vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts → (∀ x ∈ vs, CloFree x) →
      VKs K C (Ts.map (paramKind τ)) vs vs' → VKs K C (Ts.map (paramKind τ)) us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | T :: _, _ :: _, _ :: _, vs', .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases vs' with
    | nil => simp [VKs] at h1
    | cons v' vs' =>
      simp only [List.map_cons, VKs] at h1 h2
      rw [vks_unique_tys hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h1.2 h2.2]
      congr 1
      have a := h1.1
      have b := h2.1
      cases hw : wrapTy τ T with
      | some c =>
        simp only [paramKind, hw, VK] at a b
        obtain ⟨i, tps, rfl, rfl⟩ := a
        obtain ⟨j, tps', rfl, he⟩ := b
        cases he
        rfl
      | none =>
        simp only [paramKind, hw] at a b
        have hk : (match T with
          | .BooleanType => LK.bool
          | T => fieldKindOfTy T).plain = true := by
          cases T <;> first | rfl | exact fieldKindOfTy_plain _
        exact vr_unique hK h h' (hf _ List.mem_cons_self) (vr_of_vk hk a) (vr_of_vk hk b)

open Classical in
/-- The function that applications of function values of the parameter types `Ts` and of the
result type `U` call: of the code `j` of a function value and of arguments, the lowering of the
value of the application of the value of the code `j` to the values of the types `Ts` that are
related to the arguments by the kinds of the parameters, where it has one of the type `U`,
and none where it has none: an application without a value has none in Logos either. -/
noncomputable def appFun (O : Oracle) (R : InputRead) (K : Id → Option Id)
    (C : Codes) (τ : List (Id × Id)) (Ts : List Ty) (U : Ty) (vs : List Value) :
    Result Value :=
  match vs with
  | .IntV j :: xs' => match C j with
    | some B =>
      if h : ∃ r, ∃ xs, VKs K C (Ts.map (paramKind τ)) xs xs' ∧
          List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
          (∃ w n, B w ∧ apply O R.program n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r then
        .Ok (lowerIn K τ U h.choose)
      else .Stuck
    | none => .Stuck
  | _ => .Stuck

/-- The type of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTy (R : InputRead) (f : Id) : Ty :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.2)).getD .UnitType

/-- The closure of the interpretation of the uninterpreted function `f` without type
arguments, if it has one. -/
noncomputable def interpOf (R : InputRead) (f : Id) : Value :=
  match lookup_interpretation R.interps f [] with
  | .Ok (.Interpretation _ _ ps b) => interpClosure (R.unintTy f) ps b
  | _ => .UnitV

/-- The type parameters of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTparams (R : InputRead) (f : Id) : List Id :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.1)).getD []

/-- The closure of the interpretation of the uninterpreted function `f` at the type arguments
`θ`, if it has one. -/
noncomputable def interpAt (R : InputRead) (f : Id) (θ : List Ty) : Value :=
  match lookup_interpretation R.interps f θ with
  | .Ok (.Interpretation _ _ ps b) =>
    interpClosure (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)) ps b
  | _ => .UnitV

theorem interpAt_nil (R : InputRead) (f : Id) : interpAt R f [] = interpOf R f := by
  simp only [interpAt, interpOf, List.zip_nil_right, tyAt_nil]

/-- The graph of the free functions that the functions that merge maps call, the merge and a
code, and of those that constant maps are lowered to calls of, the constant map. -/
noncomputable def mergeGraph (L : Link) (g : Id) : Option (List Value → Result Value) :=
  if L.mg.any (·.2.1 == g) then some Inox.MergeFn.mergeG
  else if L.mg.any (·.2.2 == g) then some fun _ => .Ok (.IntV 0)
  else match L.cs.find? (·.1 == g) with
    | some (_, K, V) => some (Inox.Lowered.constG K V)
    | none => none

/-- The graph of the functions that applications of function values call, and of the functions
of no parameters that give the codes of the interpretations of uninterpreted functions. -/
noncomputable def appGraph (O : Oracle) (R : InputRead) (L : Link) (C : Codes) :
    Graph := fun g =>
  match L.appTy R g with
  | some (.FunctionType Ts U) => some (appFun O R (L.sig R).ctors C L.τ Ts U)
  | _ => match L.υ.find? (·.2 == g) with
    | some (f, _) => some fun _ =>
      .Ok (.IntV (vcode (interpAt R f ((L.θs.lookup f).getD []))))
    | none => mergeGraph L g

/-- The refinement of the results of the calls of the function `g` of Logos that the
applications of the code of the interpretation of the uninterpreted function `f`, the result of
`c`, call: that of the result of the type of `f`, a dependent type of integers to integers,
where the parameters of `g` are integers, the first one the code. -/
def unintRef (R : InputRead) (r : TermSteps) (f c g : Id) : Option ResultRef :=
  match R.unintTy f with
  | .PiType ps (.RefinementType y .IntegerType p) =>
    if (param_types ps).all (· matches .IntegerType) && pShape p && decide (y ∉ param_ids ps) &&
        decide ("$code" ∉ param_ids ps) && decide ("$code" ≠ y) &&
        (sigsR r).all (fun s => s.name != g || s.params.all (·.2 matches .IntegerType)) then
      some ⟨g, "$code" :: param_ids ps, y, some ("$code", c), p⟩
    else none
  | _ => none

/-- The refinements of the results of the calls of the functions of Logos that the applications
of the codes of the interpretations of the uninterpreted functions call. -/
def Link.resultRefs (L : Link) (R : InputRead) (r : TermSteps) : List ResultRef :=
  L.υ.filterMap fun (f, c) =>
    if (L.θs.lookup f).isNone then (L.ψ.lookup f).bind (unintRef R r f c) else none

/-- An integer of a predicate of the variables `xs`: a literal or one of them. -/
def pIntIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Variable z => decide (z ∈ xs)
  | _ => false

/-- A predicate of the integer variables `xs` that `pevalE` evaluates: comparisons of them and
of literals, their negations and literals. -/
def pBoolIn (xs : List Id) : Expr → Bool
  | .BooleanLiteral _ => true
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    pIntIn xs a && pIntIn xs b
  | .Not a => pBoolIn xs a
  | _ => false

theorem pIntIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ a, pIntIn xs a = true →
      ∃ k, pevalE ρ a = some (.IntV k) ∧ ∀ fuel, eval O P fuel env a = .Ok (.IntV k) := by
  intro a ha
  cases a with
  | IntegerLiteral k => exact ⟨k, rfl, fun _ => by simp [eval]⟩
  | Variable z =>
    simp only [pIntIn, decide_eq_true_eq] at ha
    obtain ⟨i, h1, h2⟩ := hρ z ha
    exact ⟨i, by simp [pevalE, h1], fun _ => by simp [eval, h2]⟩
  | _ => simp [pIntIn] at ha

/-- A predicate of `pBoolIn` has a Boolean value, the one `pevalE` gives it, where its variables
are integers. -/
theorem pBoolIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pBoolIn xs q = true →
      ∃ b, pevalE ρ q = some (.BoolV b) ∧ ∀ fuel, eval O P fuel env q = .Ok (.BoolV b)
  | .BooleanLiteral b, _ => ⟨b, rfl, fun _ => by simp [eval]⟩
  | .LessThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .GreaterThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .LessEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .GreaterEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .Not a, h => by
    simp only [pBoolIn] at h
    obtain ⟨b, hb, eb⟩ := pBoolIn_eval (O := O) (P := P) hρ a h
    exact ⟨!b, by simp [pevalE, hb], fun fuel => by simp [eval, eval_bool, eb fuel]⟩

/-- A predicate of the integer variable `x` that `pevalE` evaluates (`pBoolIn`). -/
def pBoolOf (x : Id) (q : Expr) : Bool := pBoolIn [x] q

theorem pBoolOf_eval {O : Oracle} {P : Program} {x : Id} {i : Int} {ρ : List (Id × Value)}
    (hρ : ρ.lookup x = some (.IntV i)) {env : Env}
    (henv : lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pBoolOf x q = true →
      ∃ b, pevalE ρ q = some (.BoolV b) ∧ ∀ fuel, eval O P fuel env q = .Ok (.BoolV b) :=
  pBoolIn_eval fun y hy => by
    simp only [List.mem_singleton] at hy
    subst hy
    exact ⟨i, hρ, henv⟩

theorem lookup_zip_none {xs : List Id} {as : List Value} {x : Id} (h : x ∉ xs) :
    (xs.zip as).lookup x = none := by
  induction xs generalizing as with
  | nil => simp
  | cons y xs ih =>
    cases as with
    | nil => simp
    | cons a as =>
      simp only [List.mem_cons, not_or] at h
      simp only [List.zip_cons_cons, List.lookup_cons, show (x == y) = false from by simpa using h.1]
      exact ih h.2

/-- A variable of the bindings `bs` before those of `E` has its value in them, or in `E` where
it has none in them. -/
theorem lookup_append_env : ∀ {bs E : List Binding} {x : Id} {w : Value},
    lookup_var (append_env bs E) x = .Ok w →
      lookup_var bs x = .Ok w ∨ ((∀ w', lookup_var bs x ≠ .Ok w') ∧ lookup_var E x = .Ok w)
  | [], E, x, w, h => .inr ⟨fun w' h' => by simp [lookup_var] at h', by simpa [append_env] using h⟩
  | .Binding y v :: bs, E, x, w, h => by
    simp only [append_env] at h
    rw [lookup_var] at h
    split at h
    · next hx =>
      left
      subst hx
      rw [lookup_var]
      simpa using h
    · next hx =>
      rcases lookup_append_env h with h' | ⟨h1, h2⟩
      · left
        rw [lookup_var]
        simp only [hx, ↓reduceDIte]
        exact h'
      · right
        refine ⟨fun w' hw' => ?_, h2⟩
        rw [lookup_var] at hw'
        simp only [hx, ↓reduceDIte] at hw'
        exact h1 w' hw'

/-- The values of the variables of the query that `os` names, where they are the integers that
the variables of the input have in `E`. -/
theorem outerV_of {env : Env} {E : List Binding} : ∀ (os : List (Id × Id)),
    (∀ q ∈ os, ∃ i, lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var E q.1 = .Ok (.IntV i)) →
    ∃ ρo, OuterV env os ρo ∧ ∀ o ∈ os.map Prod.fst, ∃ j,
      ρo.lookup o = some (.IntV j) ∧ lookup_var E o = .Ok (.IntV j)
  | [], _ => ⟨[], List.Forall₂.nil, fun _ h => by simp at h⟩
  | q :: os, h => by
    obtain ⟨i, h1, h2⟩ := h q List.mem_cons_self
    obtain ⟨ρo, hρ, hl⟩ := outerV_of os fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    refine ⟨(q.1, .IntV i) :: ρo, List.Forall₂.cons ⟨rfl, h1⟩ hρ, fun o ho => ?_⟩
    by_cases hoq : o = q.1
    · subst hoq
      exact ⟨i, by simp, h2⟩
    · simp only [List.map_cons, List.mem_cons] at ho
      obtain ⟨j, hj, hE⟩ := hl o (ho.resolve_left hoq)
      refine ⟨j, ?_, hE⟩
      simp only [List.lookup_cons, show (o == q.1) = false from by simpa using hoq]
      exact hj

/-- The names of the parameters of the types `Ts`, integers of which at most one is refined, by
a predicate of `pBoolOf` of its variable: the variable of the refined one, with its predicate,
and `$arg` for the others. -/
def refNames : List Ty → Option (List Id × Option (Id × Expr))
  | [] => some ([], none)
  | .IntegerType :: Ts => (refNames Ts).map fun nd => ("$arg" :: nd.1, nd.2)
  | .RefinementType x .IntegerType q :: Ts =>
    if Ts.all (· matches .IntegerType) && pBoolOf x q && decide (x ≠ "$arg") then
      some (x :: Ts.map (fun _ => "$arg"), some (x, q))
    else none
  | _ => none

theorem have_types_ints {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} :
    ∀ {as : List Value} {Ts : List Ty}, (∀ a ∈ as, ∃ i, a = .IntV i) →
      (∀ T ∈ Ts, T = .IntegerType) → as.length = Ts.length → O.have_types P env as Ts = true
  | [], [], _, _, _ => by rw [hO.have_types]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, T :: Ts, ha, hT, h => by
    obtain ⟨i, rfl⟩ := ha a List.mem_cons_self
    have hT0 := hT T List.mem_cons_self
    subst hT0
    rw [hO.have_types]
    simp only [Bool.and_eq_true]
    exact ⟨by rw [hO.has_type], have_types_ints hO (fun a h => ha a (List.mem_cons_of_mem _ h))
      (fun T h => hT T (List.mem_cons_of_mem _ h)) (by simpa using h)⟩

theorem all_int {l : List Ty} (h : l.all (· matches .IntegerType) = true) :
    ∀ T ∈ l, T = .IntegerType := by
  intro T hT
  have := List.all_eq_true.mp h T hT
  revert this; cases T <;> simp

/-- The types of `refNames` are integers, under their refinements, and have as many names. -/
theorem refNames_tys : ∀ {Ts : List Ty} {ns : List Id} {d : Option (Id × Expr)},
    refNames Ts = some (ns, d) → ns.length = Ts.length ∧ ∀ T ∈ Ts, baseTy T = .IntegerType
  | [], ns, d, h => by
    simp only [refNames, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, fun _ h => by cases h⟩
  | T :: Ts, ns, d, h => by
    unfold refNames at h
    split at h
    · rename_i heq; cases heq
    · next Ts0 heq =>
      cases heq
      cases hr : refNames Ts with
      | none => rw [hr] at h; cases h
      | some nd =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := refNames_tys (ns := nd.1) (d := nd.2) hr
        refine ⟨by simp [h1], fun T hT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · rfl
        · exact h2 T hT
    · next x q Ts0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨by simp, fun T hT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · rfl
        · rw [all_int hc.1.1 T hT]; rfl
      · cases h
    · cases h

/-- Integers are of the types of `refNames` where the predicate of the refined one holds of its
argument, which its name gives. -/
theorem refNames_spec {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ {Ts : List Ty} {ns : List Id} {d : Option (Id × Expr)} {as : List Value},
    refNames Ts = some (ns, d) → (∀ a ∈ as, ∃ i, a = .IntV i) → as.length = Ts.length →
      (d = none → O.have_types P (.Env [] []) as Ts = true) ∧
      ∀ x q, d = some (x, q) → x ≠ "$arg" ∧ pBoolOf x q = true ∧
        ∃ i, (ns.zip as).lookup x = some (.IntV i) ∧
          ((∃ fuel, eval O P fuel (env_bind (.Env [] []) x (.IntV i)) q = .Ok (.BoolV true)) →
            O.have_types P (.Env [] []) as Ts = true)
  | [], ns, d, as, h, _, hl => by
    simp only [refNames, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases as with
    | nil => exact ⟨fun _ => (by rw [hO.have_types]), fun _ _ h => (by cases h)⟩
    | cons _ _ => simp at hl
  | T :: Ts, ns, d, [], h, _, hl => by simp at hl
  | T :: Ts, ns, d, a :: as, h, ha, hl => by
    obtain ⟨i, rfl⟩ := ha _ List.mem_cons_self
    have ha' : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => ha a (List.mem_cons_of_mem _ h)
    have hl' : as.length = Ts.length := by simpa using hl
    unfold refNames at h
    split at h
    · rename_i heq; cases heq
    · next Ts0 heq =>
      cases heq
      cases hr : refNames Ts with
      | none => rw [hr] at h; cases h
      | some nd =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := refNames_spec hO (P := P) (ns := nd.1) (d := nd.2) hr ha' hl'
        have hcons : O.have_types P (.Env [] []) as Ts = true →
            O.have_types P (.Env [] []) (.IntV i :: as) (.IntegerType :: Ts) = true := by
          intro h
          rw [hO.have_types]
          simp only [Bool.and_eq_true]
          exact ⟨by rw [hO.has_type], h⟩
        refine ⟨fun hd => hcons (h1 hd), fun x q hd => ?_⟩
        obtain ⟨hx, hq, j, hj, hh⟩ := h2 x q hd
        refine ⟨hx, hq, j, ?_, fun he => hcons (hh he)⟩
        simp only [List.zip_cons_cons, List.lookup_cons]
        rw [show (x == "$arg") = false from by simpa using hx]
        exact hj
    · next x q Ts0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun h => (by cases h), fun x' q' hd => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        refine ⟨hc.2, hc.1.2, i, by simp, fun hex => ?_⟩
        obtain ⟨fuel, he⟩ := hex
        rw [hO.have_types]
        simp only [Bool.and_eq_true]
        refine ⟨?_, have_types_ints hO ha' (all_int hc.1.1) hl'⟩
        rw [hO.has_type]
        simp only [Bool.and_eq_true]
        refine ⟨by rw [hO.has_type], ?_⟩
        rw [hO.holds]
        simp only [decide_eq_true_eq]
        exact ⟨fuel, he⟩
      · cases h
    · cases h

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values, of integers to function values of integers to
refined integers: where the applications call the function of `ψ` of the variable, the
applications of their results call the function of `ψr`, whose parameters after the code are
integers, of the variable of the query of the variable. -/
def Link.appRefs2 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψr.filterMap fun (x, g0) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ψ.lookup x, L.ρ.lookup x with
    | some T'@(.FunctionType Ts (.FunctionType Ts' (.RefinementType y .IntegerType p))), some T,
        some g1, some z =>
      if closedIn 100 [] T' && tyEq 100 T (plainTy T') && Ts.all (· matches .IntegerType) &&
          Ts'.all (· matches .IntegerType) && pShape p && decide (y ≠ "$code") &&
          decide (y ≠ "$arg") && L.ψ.find? (·.2 == g1) == some (x, g1) &&
          L.ψr.find? (·.2 == g0) == some (x, g0) && L.ψ.all (·.2 != g0) &&
          (sigsR r).all (fun s => (s.name != g1 ||
            s.params.length == Ts.length + 1 && s.params.all (·.2 matches .IntegerType)) &&
            (s.name != g0 ||
              s.params.length == Ts'.length + 1 && s.params.all (·.2 matches .IntegerType))) then
        some ⟨g0, "$code" :: Ts'.map (fun _ => "$arg"), y, "$code", [g1], z, p, none, []⟩
      else none
    | _, _, _, _ => none

/-- The refinements of the results of the applications of the variables of function values, of
integers to refined integers: the applications call the function of `ψ` of the variable, whose
parameters after the code are integers, at the variable of the query of the variable. Where a
parameter is refined (`refNames`), they hold of the applications to arguments of which its
predicate holds. -/
def Link.appRefs1 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T'@(.FunctionType Ts (.RefinementType y .IntegerType p)), some T, some z =>
      match refNames Ts with
      | some (ns, d) =>
        if closedIn 100 [] T' && tyEq 100 T (plainTy T') && pShape p &&
            decide (y ≠ "$code") && decide (y ∉ ns) && decide ("$code" ∉ ns) &&
            L.sameApp R g1 x && L.ψ.lookup x == some g1 &&
            (sigsR r).all (fun s => s.name != g1 ||
              s.params.length == Ts.length + 1 && s.params.all (·.2 matches .IntegerType)) then
          some ⟨g1, "$code" :: ns, y, "$code", [], z, p, d.map (·.2), []⟩
        else none
      | none => none
    | _, _, _ => none

theorem lookup_zip_mem : ∀ {xs : List Id} {as : List Value} {x : Id} {w : Value},
    (xs.zip as).lookup x = some w → x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: xs, a :: as, x, w, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · next hx => simp only [beq_iff_eq] at hx; subst hx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_zip_mem h)

/-- The predicate of the refined one of the parameters `ps`, integers of which at most one is
refined, by a predicate of `pBoolIn` of its variable, which is its name, and of the variables
`outs`. -/
def piNames (outs : List Id) : List Param → Option (Option (Id × Expr))
  | [] => some none
  | .Param _ .IntegerType :: ps => piNames outs ps
  | .Param x (.RefinementType x' .IntegerType q) :: ps =>
    if x == x' && (param_types ps).all (· matches .IntegerType) && pBoolIn (x :: outs) q then
      some (some (x, q))
    else none
  | _ => none

/-- The parameters of `piNames` are integers, under their refinements. -/
theorem piNames_tys {outs : List Id} : ∀ {ps : List Param} {d : Option (Id × Expr)},
    piNames outs ps = some d → ∀ T ∈ param_types ps, baseTy T = .IntegerType
  | [], _, _ => fun _ h => by simp [param_types] at h
  | .Param z T :: ps, d, h => by
    unfold piNames at h
    split at h
    · rename_i heq; cases heq
    · next z0 ps0 heq =>
      cases heq
      intro T hT
      simp only [param_types, List.mem_cons] at hT
      rcases hT with rfl | hT
      · rfl
      · exact piNames_tys h T hT
    · next x x' q ps0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        intro T hT
        simp only [param_types, List.mem_cons] at hT
        rcases hT with rfl | hT
        · rfl
        · rw [all_int hc.1.2 T hT]; rfl
      · cases h
    · cases h

/-- Integers are of the parameters of `piNames` where the predicate of the refined one holds of
its argument, which its name gives, in the environments that have the variables other than the
parameters as the one of the typing. -/
theorem piNames_spec {O : Oracle} (hO : O.Sound) {P : Program} {outs : List Id} :
    ∀ {ps : List Param} {d : Option (Id × Expr)} {as : List Value},
    piNames outs ps = some d → (∀ a ∈ as, ∃ i, a = .IntV i) → as.length = ps.length →
    (param_ids ps).Nodup →
      (d = none → ∀ env, O.params_have_types P env as ps = true) ∧
      ∀ x q, d = some (x, q) → pBoolIn (x :: outs) q = true ∧
        ∃ i, ((param_ids ps).zip as).lookup x = some (.IntV i) ∧
          ∀ env, (∀ env', lookup_var (env_vars env') x = .Ok (.IntV i) →
              (∀ o, o ∉ param_ids ps →
                lookup_var (env_vars env') o = lookup_var (env_vars env) o) →
              ∃ fuel, eval O P fuel env' q = .Ok (.BoolV true)) →
            O.params_have_types P env as ps = true
  | [], d, as, h, _, hl, _ => by
    simp only [piNames, Option.some.injEq] at h
    subst h
    cases as with
    | nil =>
      exact ⟨fun _ _ => (by rw [hO.params_have_types]), fun _ _ h => (by cases h)⟩
    | cons _ _ => simp at hl
  | .Param z T :: ps, d, [], h, _, hl, _ => by simp at hl
  | .Param z T :: ps, d, a :: as, h, ha, hl, hnd => by
    obtain ⟨i, rfl⟩ := ha _ List.mem_cons_self
    have ha' : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => ha a (List.mem_cons_of_mem _ h)
    have hl' : as.length = ps.length := by simpa using hl
    simp only [param_ids, List.nodup_cons] at hnd
    unfold piNames at h
    split at h
    · rename_i heq; cases heq
    · next z0 ps0 heq =>
      cases heq
      obtain ⟨h1, h2⟩ := piNames_spec hO (P := P) h ha' hl' hnd.2
      refine ⟨fun hd env => ?_, fun x q hd => ?_⟩
      · rw [hO.params_have_types]
        simp only [Bool.and_eq_true]
        exact ⟨by rw [hO.has_type], h1 hd _⟩
      obtain ⟨hq, j, hj, hh⟩ := h2 x q hd
      have hx : (x == z) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        exact hnd.1 (lookup_zip_mem hj)
      refine ⟨hq, j, ?_, fun env hex => ?_⟩
      · simp only [param_ids, List.zip_cons_cons, List.lookup_cons, hx]
        exact hj
      rw [hO.params_have_types]
      simp only [Bool.and_eq_true]
      refine ⟨by rw [hO.has_type], hh _ fun env' hx' hag => hex env' hx' fun o ho => ?_⟩
      simp only [param_ids, List.mem_cons, not_or] at ho
      rw [hag o ho.2]
      cases env
      simp [env_bind, env_vars, lookup_var, ho.1]
    · next x x' q ps0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, hints⟩, hq⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨fun h => (by cases h), fun x' q' hd => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        refine ⟨hq, i, by simp [param_ids], fun env hex => ?_⟩
        rw [hO.params_have_types]
        simp only [Bool.and_eq_true]
        refine ⟨?_, params_have_types_ints hO ps as _ (all_int hints) ha' hl'⟩
        rw [hO.has_type]
        simp only [Bool.and_eq_true]
        refine ⟨by rw [hO.has_type], ?_⟩
        rw [hO.holds]
        simp only [decide_eq_true_eq]
        refine hex _ (by cases env; simp [env_bind, env_vars, lookup_var]) fun o ho => ?_
        simp only [param_ids, List.mem_cons, not_or] at ho
        cases env
        simp [env_bind, env_vars, lookup_var, ho.1]
      · cases h
    · cases h

/-- The integer variables of the input that the predicates of the type `T` of function values
may mention, with their variables of the query: none where its refinements mention no variable
of the input (`closedIn`), and those whose names aren't in `avoid` otherwise. -/
def Link.outerInts (L : Link) (R : InputRead) (T : Ty) (avoid : List Id) : List (Id × Id) :=
  if closedIn 100 [] T then [] else
    L.ρ.filter fun (o, z) => (R.vars.lookup o matches some .IntegerType) &&
      L.ρ.lookup o == some z && !decide (o ∈ avoid)

/-- The variables of `Link.outerInts` have the integers in the query that they have in the
environment of the typing. -/
theorem outerInts_spec {L : Link} {R : InputRead} {T : Ty} {avoid : List Id} {env : Env}
    {bs0 : List Binding}
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    ∀ q ∈ L.outerInts R T avoid, q.1 ∉ avoid ∧ ∃ i,
      lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var (tyEnv T bs0) q.1 = .Ok (.IntV i) := by
  intro q hq
  unfold Link.outerInts at hq
  split at hq
  · cases hq
  · next hcl =>
    obtain ⟨o, z⟩ := q
    obtain ⟨-, hc⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    obtain ⟨⟨hT, hz⟩, hav⟩ := hc
    have hT' : R.vars.lookup o = some .IntegerType := by
      revert hT
      cases R.vars.lookup o with
      | none => simp
      | some T => cases T <;> simp
    simp only [tyEnv, hcl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hav, ho o z hz hT'⟩

/-- The refinements of the results of the applications of the variables of function values of a
dependent type, of integers to refined integers, whose refinement may be of the parameters: the
applications call the function of `ψ` of the variable, whose parameters after the code are
integers, at the variable of the query of the variable. Where a parameter is refined
(`piNames`), they hold of the applications to arguments of which its predicate holds. The
predicates may mention integer variables of the input (`Link.outerInts`), which are those of
the query that the link gives them. -/
def Link.appRefsPi (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T'@(.PiType ps (.RefinementType y .IntegerType p)), some T, some z =>
      match piNames ((L.outerInts R T' ("$code" :: param_ids ps)).map (·.1)) ps with
      | some d =>
        if tyEq 100 T (plainTy T') && pShape p &&
            (pVars p).all (fun x => decide (x = y ∨ x ∈ param_ids ps ∨
              x ∈ (L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) &&
            decide (y ≠ "$code") && decide (y ∉ param_ids ps) &&
            decide ("$code" ∉ param_ids ps) && decide (param_ids ps).Nodup &&
            L.sameApp R g1 x && L.ψ.lookup x == some g1 &&
            (sigsR r).all (fun s => s.name != g1 ||
              s.params.length == ps.length + 1 && s.params.all (·.2 matches .IntegerType)) then
          some ⟨g1, "$code" :: param_ids ps, y, "$code", [], z, p, d.map (·.2),
            L.outerInts R T' ("$code" :: param_ids ps)⟩
        else none
      | none => none
    | _, _, _ => none

/-- The refinements of the results of the applications of the variables of function values
(`Link.appRefs1`, `Link.appRefsPi`) and of the applications of their results
(`Link.appRefs2`). -/
def Link.appRefs (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.appRefs1 R r ++ L.appRefsPi R r ++ L.appRefs2 R r

/-- `Link.appRefs` of the link of the input to the query. -/
def appRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List AppRef :=
  L.appRefs R r

theorem withRefs_appRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).appRefs R r = L.appRefs R r := rfl

theorem withRefs_resultRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).resultRefs R r = L.resultRefs R r := rfl

/-- `Link.resultRefs` of the link of the input to the query. -/
def resultRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List ResultRef :=
  L.resultRefs R r


theorem lookup_interpretation_some : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {ps : List Id} {b : Expr}, Interpretation.Interpretation f tps ps b ∈ is →
      ∃ i, lookup_interpretation is f tps = .Ok i
  | [], _, _, _, _, h => by cases h
  | .Interpretation g us ps' b' :: is, f, tps, ps, b, h => by
    rw [lookup_interpretation]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Interpretation.Interpretation.injEq] at h
        exact absurd ⟨h.1, h.2.1⟩ hne
      · exact lookup_interpretation_some h

theorem lookup_append_some {l l' : List (Id × Value)} {x : Id} {w : Value}
    (h : l.lookup x = some w) : (l ++ l').lookup x = some w := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simpa [List.lookup] using h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

theorem lookup_append_none {l l' : List (Id × Value)} {x : Id}
    (h : l.lookup x = none) : (l ++ l').lookup x = l'.lookup x := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simp [List.lookup] at h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

/-- Integers of integer types are values of them, and related to themselves as values of their
kinds. -/
theorem ints_typed {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} :
    ∀ {as : List Value} {Ts : List Ty}, (∀ a ∈ as, ∃ i, a = .IntV i) →
      (∀ T ∈ Ts, T = .IntegerType) → as.length = Ts.length →
      List.Forall₂ (fun x T => OfTy cs ss T x) as Ts ∧ VKs K C (Ts.map (paramKind τ)) as as
  | [], [], _, _, _ => ⟨.nil, trivial⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, T :: Ts, ha, hT, h => by
    obtain ⟨i, rfl⟩ := ha a List.mem_cons_self
    have hT0 := hT T List.mem_cons_self
    subst hT0
    obtain ⟨h1, h2⟩ := ints_typed (cs := cs) (ss := ss) (K := K) (C := C) (τ := τ)
      (fun a h => ha a (List.mem_cons_of_mem _ h)) (fun T h => hT T (List.mem_cons_of_mem _ h))
      (by simpa using h)
    exact ⟨.cons (.int i) h1, .prim rfl, h2⟩

theorem hasVs_ints {D : List Data} : ∀ {as : List Value} {Ts : List Ty},
    List.Forall₂ (HasV D) as Ts → (∀ T ∈ Ts, T = .IntegerType) → ∀ a ∈ as, ∃ i, a = .IntV i
  | [], _, _, _, a, h => by cases h
  | a :: as, T :: Ts, .cons h hs, hT, a', ha' => by
    rcases List.mem_cons.mp ha' with rfl | ha'
    · rw [hT T List.mem_cons_self] at h
      exact hasV_int h
    · exact hasVs_ints hs (fun T h => hT T (List.mem_cons_of_mem _ h)) a' ha'

theorem appFun_ty {O : Oracle} {R : InputRead} {D : List Data} {K : Id → Option Id}
    {C : Codes} {M : List (Ty × Id)} {τ : List (Id × Id)} {Ts : List Ty}
    {U T' : Ty}
    (hM : dataMapOk R.ctors R.sorts K D M = true)
    (hU : resOk D M τ U T' = true) (vs : List Value) (v : Value)
    (h : appFun O R K C τ Ts U vs = .Ok v) : HasV D v T' := by
  unfold appFun at h
  split at h
  · split at h
    · split at h
      · next hh =>
        cases h
        obtain ⟨_, _, _, _, hr⟩ := hh.choose_spec
        exact resOk_lower hM hU hr
      · cases h
    · cases h
  · cases h

/-- The applications of function values of results of function values have integers, the
codes of the results. -/
theorem appFun_fn {O : Oracle} {R : InputRead} {K : Id → Option Id} {C : Codes}
    {τ : List (Id × Id)} {Ts Ts1 : List Ty} {U1 : Ty} (vs : List Value) (v : Value)
    (h : appFun O R K C τ Ts (.FunctionType Ts1 U1) vs = .Ok v) : ∃ i, v = .IntV i := by
  unfold appFun at h
  split at h
  · split at h
    · split at h
      · next hh =>
        cases h
        obtain ⟨_, _, _, _, hr⟩ := hh.choose_spec
        generalize hh.choose = w at hr ⊢
        cases hr
        exact ⟨_, rfl⟩
      · cases h
    · cases h
  · cases h

/-- Where an application of function values of results of function values has a value, it is
that of the application of the value of the code to values related to the arguments. -/
theorem appFun_ok_fn {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} {Ts Ts1 : List Ty} {U1 : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    (h : appFun O R K C τ Ts (.FunctionType Ts1 U1) (.IntV j :: xs') = .Ok v) :
    ∃ B w r xs, C j = some B ∧ B w ∧ VKs K C (Ts.map (paramKind τ)) xs xs' ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program n w xs = .Ok r) := by
  simp only [appFun] at h
  split at h
  · next B hw =>
    split at h
    · next hh =>
      obtain ⟨xs, h1, h2, ⟨w, n, hbw, h3⟩, -⟩ := hh.choose_spec
      exact ⟨B, w, _, xs, hw, hbw, h1, h2, n, h3⟩
    · cases h
  · cases h

/-- Where an application of function values has a value, it is the lowering of that of the
application of a value of the code to values related to the arguments. -/
theorem appFun_ok {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    (h : appFun O R K C τ Ts U (.IntV j :: xs') = .Ok v) :
    ∃ B w r xs, C j = some B ∧ B w ∧ VKs K C (Ts.map (paramKind τ)) xs xs' ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r := by
  simp only [appFun] at h
  split at h
  · next B hw =>
    split at h
    · next hh =>
      obtain ⟨xs, h1, h2, ⟨w, n, hbw, h3⟩, h4⟩ := hh.choose_spec
      exact ⟨B, w, _, xs, hw, hbw, h1, h2, ⟨n, h3⟩, h4⟩
    · cases h
  · cases h

theorem appFun_app {O : Oracle} (hO : O.Sound) {R : InputRead}
    {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {C : Codes} {τ : List (Id × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : C j = some B) (hbw : B w)
    (hTs : ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → ∀ x ∈ xs, CloFree x)
    (hdet : ∀ w0 n0 r0, B w0 → apply O R.program n0 w0 xs = .Ok r0 → r0 = r)
    (hvr : VKs K C (Ts.map (paramKind τ)) xs xs')
    (hxs : List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts)
    (ha : apply O R.program n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun O R K C τ Ts U (.IntV j :: xs') = .Ok (lowerIn K τ U r) := by
  have h : ∃ r, ∃ xs, VKs K C (Ts.map (paramKind τ)) xs xs' ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ w n, B w ∧ apply O R.program n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r :=
    ⟨r, xs, hvr, hxs, ⟨w, n, hbw, ha⟩, hr⟩
  simp only [appFun, hw]
  rw [dite_cond_eq_true (eq_true h)]
  obtain ⟨xs0, hvr0, hxs0, ⟨w0, m, hb0, hm⟩, _⟩ := h.choose_spec
  have := vks_unique_tys hK hxs0 hxs (hTs _ hxs0) hvr0 hvr
  subst this
  rw [hdet w0 m _ hb0 hm]

theorem appGraph_ty {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {C : Codes} {s : Sig} {Ts Ts' : List Ty} {U : Ty} {SD : List Id}
    (hT : L.appTy R s.name = some (.FunctionType Ts U)) (hSD : SD.all (plainData D SD) = true)
    (hp : s.params.map Prod.snd = .IntegerType :: Ts') (hTs' : ∀ T ∈ Ts', plainQField SD T = true)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hr : resOk D L.μ L.τ U s.ret = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType) :
    GraphTy (appGraph O R L C) D s := by
  refine ⟨appFun O R (L.sig R).ctors C L.τ Ts U, by simp only [appGraph, hT],
    fun vs v hvs hv => ⟨?_, ?_⟩⟩
  · rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, hsr⟩
    · exact appFun_ty hM hr vs v hv
    · obtain ⟨i, rfl⟩ := appFun_fn vs v hv
      rw [hsr]; simp [HasV]
  · intro vs' v' hvs' he hv'
    rw [hp] at hvs hvs'
    have := trVs_inj_plain hD hSD vs vs' (.IntegerType :: Ts') (fun T hT' => by
      rcases List.mem_cons.mp hT' with rfl | h
      · rfl
      · exact hTs' T h) (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') he
    subst this
    rw [hv] at hv'
    cases hv'
    rfl

theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: l, hnd, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd he.symm (hnd.1 b hb')
    · exact absurd he (hnd.1 a ha')
    · exact eq_of_nodup_map hnd.2 ha' hb' he

/-- What `appCheck` checks. -/
theorem appCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheck R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      (∀ T ∈ Ts, plainField (L.plainSorts R) (L.instTargs R) T = true ∨
        (wrapTy L.τ T).isSome = true ∨ T = .BooleanType) ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧
        (L.resCode g = none → resOk (dataOf r) L.μ L.τ U s.ret = true) ∧
        (∀ g0, L.resCode g = some g0 → s.ret = .IntegerType) ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', plainQField (plainDatas (dataOf r)) T = true := by
  unfold appCheck at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      simp only [isFunTy, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hf
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨hS, hTs⟩, hSD⟩, s, hs', ⟨hn, hr⟩, hp⟩ := hm
      split at hp
      · next Ts' hps =>
        refine ⟨Ts, U, hx, hg, hS, fun T hT => by
            have := List.all_eq_true.mp hTs T hT
            simp only [Bool.or_eq_true] at this
            rcases this with (h | h) | h
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr (by cases T <;> simp_all)),
          fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hSD, s, hs', hn,
          fun h0 => by simpa [h0] using hr,
          fun g0 h0 => by revert hr; rw [h0]; cases s.ret <;> simp,
          Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
      · cases hp
    | _ => simp [isFunTy] at hf
  · cases h

/-- What `rappCheck` checks. -/
theorem rappCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) : ∃ Ts0 Ts U,
      L.xTy R x = some (.FunctionType Ts0 (.FunctionType Ts U)) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (∀ T ∈ Ts0, intOrBool T = true) ∧ (∀ T ∈ Ts, intOrBool T = true) ∧ intOrBool U = true ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ p ∈ L.ψ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧ resOk (dataOf r) L.μ L.τ U s.ret = true ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', plainQField (plainDatas (dataOf r)) T = true := by
  unfold rappCheck at h
  split at h
  · next Ts0 Ts U T' hx hg =>
    simp only [isCurried, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, he⟩, hs⟩, hφ⟩, hψ⟩, ⟨hS, hSD⟩, s, hs', ⟨hn, hr⟩, hp⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    split at hp
    · next Ts' hps =>
      exact ⟨Ts0, Ts, U, hx, hg, hc0, hc1, hc2, List.all_eq_true.mpr hS,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hψ, List.all_eq_true.mpr hSD, s, hs',
        hn, hr, Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
    · cases hp
  · cases h

theorem unintsCheck_spec {R : InputRead} {r : TermSteps} {L : Link}
    (h : unintsCheck R r L = true) : (L.υ.map Prod.snd).Nodup ∧ ∀ f c, (f, c) ∈ L.υ →
      (∃ f' tps T, R.unintTys.find? (·.1 == f) = some (f', tps, T) ∧
        (L.θs.lookup f = none → tps = []) ∧
        ∀ θ, L.θs.lookup f = some θ → θ.length = tps.length ∧ L.fieldFnTy R f = none) ∧
      R.vars.lookup f = none ∧
      (L.ψ.lookup f).isSome ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
      (∀ p ∈ L.ψ, p.2 ≠ c) ∧ (∀ p ∈ L.ψr, p.2 ≠ c) ∧
      ∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun f c hm => ?_⟩
  have h2 := h.2 _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Option.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨f', tps, T⟩, hfd, htps⟩, hv⟩, hψ⟩, he⟩, hφ⟩, hψ'⟩, hψr⟩, s, hs, ⟨hn, hp⟩,
    hr⟩ := h2
  refine ⟨⟨f', tps, T, hfd, fun h0 => by simpa [h0] using htps,
    fun θ h0 => by simpa [h0] using htps⟩, Option.isNone_iff_eq_none.mp hv, hψ,
    fun e he' => he _ (List.mem_map_of_mem he'), hφ, hψ', hψr, s, hs, hn, hp,
    ?_⟩
  revert hr; cases s.ret <;> simp

/-- What `mergeCheck` checks of a function that merges maps. -/
theorem mergeCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g h c : Id}
    (hm : mergeCheck R r L (g, h, c) = true) :
    (∃ e ∈ r.equations, (sigOf e).name = g) ∧
    (∃ p1 p2 p3 x k, FunIn g [] [p1, p2, p3]
        (Inox.MergeFn.mergeBody h c p1 p2 p3 x (.ADTType k [])) (linkProgram R r L) ∧
      x ≠ p1 ∧ x ≠ p2 ∧ x ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      Inox.MergeFn.WrapData (dataOf r) k ∧
      (∀ c' c0 ps, lookup_ctor ((dataOf r).flatMap (ctorsOfDataR (L.refinements R))) c' =
        .Ok (.Constructor c0 k ps) → ∃ y, ps = [.Param y .IntegerType]) ∧
      ∃ s ∈ freeSigs r, s.name = h ∧ ∃ B, s.params.map Prod.snd = [.IntegerType,
        .SetType (.ADTType k []), .MapType (.ADTType k []) B, .MapType (.ADTType k []) B] ∧
        s.ret = .MapType (.ADTType k []) B) ∧
    (∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType) ∧
    h ≠ c ∧ L.appTy R h = none ∧ L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ h ∧ p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.2.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ h ∧ p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ h ∧ (sigOf e).name ≠ c) := by
  unfold mergeCheck at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hb⟩, hc⟩, hhc⟩, hah⟩, hac⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hm
  refine ⟨?_, ?_, ?_, by simpa using hhc, by simpa using hah, by simpa using hac, ?_, ?_, ?_, ?_⟩
  · simp only [sigsOf, List.any_map, List.any_eq_true, Function.comp, beq_iff_eq] at hg
    exact hg
  · split at hb
    · next g0 tps ps b hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨rfl, hb⟩ := hb
      split at hb
      · next h' c' p1 p2 p3 x k hs =>
        obtain ⟨rfl, rfl, rfl⟩ := Inox.MergeFn.mergeShape_spec hs
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true,
          List.any_eq_true, Bool.or_eq_true] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hD⟩, hcs⟩, s, hs, hsn, hsh⟩ :=
          hb
        refine ⟨p1, p2, p3, x, k, hl, h1, h2, h3, h4, h5, h6, ?_, ?_, s, hs, hsn, ?_⟩
        · intro c0 d i fs hf hdn
          obtain ⟨hd, hi⟩ := findCtor_spec hf
          rcases hD d hd with hn | hall
          · exact absurd hdn hn
          · have := hall (c0, fs) (List.mem_of_getElem? hi)
            revert this
            simp only
            split
            · intro; exact ⟨_, rfl⟩
            · simp
        · intro c' c0 ps hl'
          obtain ⟨hmem, -⟩ := Inox.Simplified.lookup_ctor_mem hl'
          rcases hcs _ hmem with hn | hps
          · simp at hn
          · revert hps
            simp only
            split
            · intro; exact ⟨_, rfl⟩
            · simp
        · revert hsh
          split
          · next k1 k2 B1 k3 B2 k4 B3 hp hr =>
            simp only [Bool.and_eq_true, beq_iff_eq]
            rintro ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩
            cases Inox.Lowered.tyEq_eq _ _ _ h1
            cases Inox.Lowered.tyEq_eq _ _ _ h2
            exact ⟨B1, hp, hr⟩
          · simp
      · simp at hb
    · cases hb
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    obtain ⟨s, hs, ⟨hn, hp⟩, hr⟩ := hc
    refine ⟨s, hs, hn, hp, ?_⟩
    revert hr; cases s.ret <;> simp
  · simpa [List.all_eq_true] using hυ
  · simpa [List.all_eq_true] using hmg
  · simpa [List.all_eq_true] using hφ
  · simp only [sigsOf, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true,
      bne_iff_ne, ne_eq] at he
    exact he

/-- The graph of the functions that applications of function values call answers the calls of
the free function that a function that merges maps constrains with the merge. -/
theorem merge_graphH {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : Id × Id × Id} (hm : m ∈ L.mg) (hT : L.appTy R m.2.1 = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.2.1) :
    appGraph O R L C m.2.1 = some Inox.MergeFn.mergeG := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  rw [if_pos (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]

theorem merge_graphC {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : Id × Id × Id} (hm : m ∈ L.mg) (hT : L.appTy R m.2.2 = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.2.2) (hc : ∀ m' ∈ L.mg, m'.2.1 ≠ m.2.2) :
    appGraph O R L C m.2.2 = some fun _ => .Ok (.IntV 0) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have hn : L.mg.any (·.2.1 == m.2.2) = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨m', hm', he⟩ := List.any_eq_true.mp h'
    exact hc m' hm' (by simpa using he)
  rw [if_neg (by simp only [hn]; decide), if_pos (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]

theorem constCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {K V : Ty}
    (hc : constCheck R r L (g, K, V) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.params.map Prod.snd = [V] ∧ s.ret = .MapType K V) ∧
    (kind (dataOf r) (.MapType K V)).isSome = true ∧ L.appTy R g = none ∧
    (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.2.1 ≠ g ∧ m.2.2 ≠ g) ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold constCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨hs, hk⟩, hT⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hk, hT, hυ, fun m hm => ?_, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hp⟩, hr⟩ := h
    refine ⟨s, hs, hn, ?_, ?_⟩
    · split at hp
      · next V' hV => rw [hV, Inox.Lowered.tyEq_eq _ _ _ hp]
      · cases hp
    · split at hr
      · next K' V' hR =>
        simp only [Bool.and_eq_true] at hr
        rw [hR, Inox.Lowered.tyEq_eq _ _ _ hr.1, Inox.Lowered.tyEq_eq _ _ _ hr.2]
      · cases hr
  · exact hmg m hm
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that constant maps are lowered to calls of is the constant map
of its argument. -/
theorem const_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {c : Id × Ty × Ty} (hf : L.cs.find? (·.1 == g) = some c) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.2.1 ≠ g ∧ m.2.2 ≠ g) :
    appGraph O R L C g = some (Inox.Lowered.constG c.2.1 c.2.2) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.2.1 == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.2.2 == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [if_neg (by simp only [h1]; decide), if_neg (by simp only [h2]; decide), hf]

theorem instFields_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.instFields { R with interps := is } = L.instFields R := rfl

theorem fieldKind_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.fieldKind { R with interps := is } = L.fieldKind R := rfl

/-- The function of no parameters of the code of the interpretation of an uninterpreted
function gives the code. -/
theorem unint_graphAt {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) {f c : Id} (hm : (f, c) ∈ L.υ) :
    appGraph O R L (codes O R.program) c = some fun _ =>
      .Ok (.IntV (vcode (interpAt R f ((L.θs.lookup f).getD [])))) := by
  have hU := unintsCheck_spec hυ
  obtain ⟨-, -, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
  have hT : L.appTy R c = none := appTy_none hψc hψrc
  obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c) = some q := by
    rcases h' : L.υ.find? (·.2 == c) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, c) := by
    have hqm := List.mem_of_find?_eq_some hq
    have hqe : q.2 = c := by simpa using List.find?_some hq
    exact eq_of_nodup_map hU.1 hqm hm hqe
  subst hq1
  simp only [appGraph, hT, hq]

theorem unint_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) {f c : Id} (hm : (f, c) ∈ L.υ)
    (hθ : L.θs.lookup f = none) :
    appGraph O R L (codes O R.program) c =
      some fun _ => .Ok (.IntV (vcode (interpOf R f))) := by
  rw [unint_graphAt hυ hm, hθ, Option.getD_none, interpAt_nil]

/-- The refinements of the results of the calls of the functions of Logos that the
applications of the codes of the interpretations call hold where the interpretations are of
the types of the uninterpreted functions. -/
theorem rrOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {P : Program}
    (hO : O.Sound) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d) :
    RrOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) (L.resultRefs R r) := by
  have hU := unintsCheck_spec hυ
  intro e he s hs hse n vs v hvs hv hlen
  obtain ⟨⟨f, c⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  rename_i hθ
  have hθ' : L.θs.lookup f = none := Option.isNone_iff_eq_none.mp hθ
  obtain ⟨g, hg, he''⟩ := Option.bind_eq_some_iff.mp he'
  obtain ⟨⟨f', tps, T, hfd, htp, -⟩, hvn, -, -, -, -, -⟩ := hU.2 _ _ hm
  obtain rfl := htp hθ'
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = f := by simpa using List.find?_some hfd
  subst hff
  have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
  unfold unintRef at he''
  split at he''
  · next ps y p hT =>
    split at he''
    · next hc =>
      simp only [Option.some.injEq] at he''
      subst he''
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hpi, hp⟩, hy⟩, hk⟩, hky⟩, hsg⟩ := hc
      dsimp only at hse hlen ⊢
      rw [hty] at hT
      subst hT
      -- the parameters of `g` are integers
      have hsi : ∀ q ∈ s.params, q.2 = .IntegerType := by
        intro q hq
        rcases hsg s hs with h | h
        · exact absurd hse h
        · have := h q hq
          revert this; cases q.2 <;> simp
      obtain ⟨w0, args, rfl⟩ : ∃ w0 args, vs = w0 :: args := by
        cases vs with
        | nil => simp at hlen
        | cons w0 args => exact ⟨w0, args, rfl⟩
      have hvi : ∀ a ∈ w0 :: args, ∃ i, a = .IntV i :=
        hasVs_ints hvs (fun T hT => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
          exact hsi q hq)
      have hlen' : args.length = (param_types ps).length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [hlen, Inox.Encoded.param_ids_length, param_types_len]
      -- the interpretation of `f`
      obtain ⟨ps0, b0, hmi0⟩ := hit.1 f' _ hfm
      obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
      obtain ⟨hmi, ps', b', rfl⟩ := lookup_interpretation_mem hl
      have hw : interpOf R f' = interpClosure (.PiType ps (.RefinementType y .IntegerType p))
          ps' b' := by
        simp only [interpOf, hl, hty]
      have hit2 := hit.2 f' [] _ hfm [] ps' b' hmi rfl
      simp only [List.zip_nil_left, tyAt_nil] at hit2
      have hft := hit2
      -- the function of `g`
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
        have := hpi T h; revert this; cases T <;> simp [baseTy])] at hxT
      simp only [baseTy, Option.some.injEq, Ty.FunctionType.injEq] at hxT
      obtain ⟨rfl, rfl⟩ := hxT
      have hn : ¬ n ≤ 0 := by
        intro h0; rw [fcall, dif_pos h0] at hv; cases hv
      rw [fcall_graph (by simp only [appGraph, hgT]; rfl) hn] at hv
      refine ⟨⟨1, _, fcall_graph (unint_graph hυ hm hθ') (by omega) _ _ _⟩, ?_⟩
      intro m w hwm w' hw' htr
      have hm0 : ¬ m ≤ 0 := by
        intro h0; rw [fcall, dif_pos h0] at hwm; cases hwm
      rw [fcall_graph (unint_graph hυ hm hθ') hm0] at hwm
      cases hwm
      simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hw'
      subst hw'
      obtain ⟨i, rfl⟩ := hvi w0 List.mem_cons_self
      simp only [trV] at htr
      cases htr
      -- the application of the interpretation to the arguments
      have hai : ∀ a ∈ args, ∃ i, a = .IntV i := fun a h => hvi a (List.mem_cons_of_mem _ h)
      obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
        (C := (codes O R.program)) (τ := L.τ) hai
        (fun T h => by have := hpi T h; revert this; cases T <;> simp)
        hlen'
      obtain ⟨B2, w2, r0, xs2, hw2, hbw2, hvk2, hxs2, ⟨n', ha⟩, -⟩ := appFun_ok hv
      rw [codes_eq] at hw2
      cases hw2
      cases hbw2
      rw [vks_unique_tys hK hxs2 hxs (cloFree_ib (fun T h => by
        have := hpi T h; revert this; cases T <;> simp [intOrBool]) hxs2) hvk2 hvk] at ha
      rw [hw] at ha
      obtain ⟨hr0, hth⟩ := hft.2 args hxs n' r0 ha
      obtain ⟨bs, hbs, hht⟩ := hth (params_have_types_ints hO ps args _
        (fun T h => by have := hpi T h; revert this; cases T <;> simp) hai
        (hlen'.trans (param_types_len ps)))
      have hrh := refHolds_of_has_type hO _ hht
      simp only [baseTy] at hr0
      rw [← hw] at ha
      rw [appFun_app hO hK (codes_eq _ _ _) rfl
        (fun _ hx => cloFree_ib (fun T h => by
          have := hpi T h; revert this; cases T <;> simp [intOrBool]) hx)
        (det_single hO ha) hvk hxs ha hr0] at hv
      cases hr0 with
      | int k =>
      simp only [Result.Ok.injEq] at hv
      have hv' : v = .IntV k := by
        rw [← hv]; simp [lowerIn, wrapTy, lowerV]
      subst hv'
      simp only [RefHolds, and_true] at hrh
      rw [hO.holds] at hrh
      simp only [decide_eq_true_eq] at hrh
      obtain ⟨fuel, hev⟩ := hrh
      refine (eval_pevalE ?_ p hp _ hev).1
      intro x w hx
      simp only [env_bind, env_vars, append_env_nil] at hx
      rw [lookup_var] at hx
      split at hx
      · next hxy =>
        subst hxy
        simp only [Result.Ok.injEq] at hx
        subst hx
        refine ⟨?_, k, rfl⟩
        simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
        rw [show (x == "$code") = false from by simpa using fun h => hky h.symm]
        have hnone : (List.zip (param_ids ps) args).lookup x = none := by
          rcases h : (List.zip (param_ids ps) args).lookup x with _ | w
          · rfl
          · exact absurd (lookup_zip_mem h) hy
        rw [lookup_append_none hnone]
        simp
      · next hxy =>
        obtain ⟨h1, h2, h3⟩ := bind_all_lookup hbs hx
        refine ⟨?_, hai w h3⟩
        simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
        have hxk : x ≠ "$code" := fun h => hk (h ▸ h2)
        rw [show (x == "$code") = false from by simpa using hxk]
        exact lookup_append_some h1
    · cases he''
  · cases he''

/-- The applications of the function values of the codes have the values that the graph gives
them. -/
theorem app_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w →
      ∀ j B, (codes O R.program) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks)
        (.TupleV xs) → VKs (L.sig R).ctors (codes O R.program) ks xs xs' → ∀ fuel v,
          fapply noGraph O R.program fuel w xs = .Ok v →
            Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).ctors (codes O R.program) k v v' ∧ ∃ gg,
              appGraph O R L (codes O R.program) g' = some gg ∧
                gg (.IntV j :: xs') = .Ok v' := by
  intro g' ks k hk w ⟨T, hT, hw⟩ j B hj hbj xs xs' hxs hvr fuel v hv
  have hk' : (L.appTy R g').bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
      (ks, ((L.resCode g').map LK.code).getD k)) = some (ks, k) := hk
  rw [hT] at hk'
  rw [Inox.FMono.fapply_none hO] at hv
  -- the applications of the codes of function values of results that are not function values
  have plain : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) =
        true →
      (∀ T ∈ Ts, plainField (L.plainSorts R) (L.instTargs R) T = true ∨
        (wrapTy L.τ T).isSome = true ∨ T = .BooleanType) →
      (∃ s, resOk (dataOf r) L.μ L.τ U s = true) →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).ctors (codes O R.program) k v v' ∧ ∃ gg,
          appGraph O R L (codes O R.program) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U hTU hrc hS hTs ⟨s, hU⟩
    subst hTU
    simp only [Option.bind_some, funKinds, hrc, Option.map_none, Option.getD_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hxs1 := args_of_has_wrap hS hTs hxs
    have hr : OfTy R.ctors R.sorts U v := by
      rw [← baseTy_of_resOk hU]; exact (hw.2 xs hxs1 fuel v hv).1
    obtain ⟨hk1, hk2⟩ := resOk_vk (K := (L.sig R).ctors) (C := (codes O R.program))
      (T := (L.sig R).kinds)
      (Cd := CodeTy O R L) hdm (codes_code _ _) hU hr
    exact ⟨hk1, _, hk2, appFun O R (L.sig R).ctors (codes O R.program) L.τ Ts U,
      by simp only [appGraph, hT], appFun_app hO hK hj hbj (fun _ hx => cloFree_wrap hS hTs hx)
        (det_codes hO hj hbj hv) hvr hxs1 hv hr⟩
  have hib : ∀ Ts : List Ty, (∀ T ∈ Ts, intOrBool T = true) → ∀ T ∈ Ts,
      plainField (L.plainSorts R) (L.instTargs R) T = true ∨
        (wrapTy L.τ T).isSome = true ∨ T = .BooleanType := by
    intro Ts h T hT
    have := h T hT
    cases T <;> simp [intOrBool, plainField] at this ⊢
  rcases appTy_cases hT with ⟨x, hf, hx⟩ | ⟨hf0, x, T0, hf, hx, hres⟩
  · obtain ⟨Ts, U, hxT, hgT, hS, hTs, -, -, -, s0, -, -, hU, hUc, -⟩ :=
      appCheck_spec (hψ _ (List.mem_of_find?_eq_some hf))
    rw [hx] at hxT
    cases hxT
    cases hrc : L.resCode g' with
    | none => exact plain Ts U rfl hrc hS hTs ⟨_, hU hrc⟩
    | some g0 =>
      have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
      obtain ⟨Ts0, Ts1, U1, hxT', hgT0, hc0, hc1, hc2, -⟩ :=
        rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
      rw [hx] at hxT'
      simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
      obtain ⟨rfl, rfl⟩ := hxT'
      simp only [Option.bind_some, funKinds, hrc, Option.map_some, Option.getD_some,
        Option.some.injEq, Prod.mk.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      have hxs1 := args_of_has_wrap hS hTs hxs
      obtain ⟨hr1, hr2⟩ := hw.2 xs hxs1 fuel v hv
      have hbU : baseTy U1 = U1 := by cases U1 <;> simp [intOrBool] at hc2 <;> rfl
      have hr1' : OfTy R.ctors R.sorts (.FunctionType Ts1 U1) v := hr1
      cases hr1' with
      | @fn _ _ ps b e =>
      have hcd : CodeTy O R L g0 (.ClosureV ps b e) := by
        refine ⟨_, hgT0, ⟨ps, b, e, rfl⟩, fun ys hys n r' ha => ⟨?_, fun _ => ?_⟩⟩
        · exact hr2 hc0 hc1 (by rw [hbU]; exact hc2) ys hys n r' ha
        · cases U1 <;> simp [intOrBool] at hc2 <;> trivial
      refine ⟨.code hcd, _, .code (codes_eq _ _ _) rfl,
        appFun O R (L.sig R).ctors (codes O R.program) L.τ Ts (.FunctionType Ts1 U1),
        by simp only [appGraph, hT], ?_⟩
      rw [appFun_app hO hK hj hbj (fun _ hx => cloFree_wrap hS hTs hx) (det_codes hO hj hbj hv) hvr
        hxs1 hv .fn]
      simp [lowerIn, wrapTy, lowerV]
  · obtain ⟨Ts0, Ts1, U1, hxT, hgT0, hc0, hc1, hc2, hS, -, -, -, -, s0, -, -, hU, -⟩ :=
      rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
    rw [hgT0] at hT
    cases hT
    exact plain Ts1 U1 rfl (by simp [Link.resCode, hf0]) hS (hib Ts1 hc1) ⟨_, hU⟩

theorem isFunTy_of_curried {T : Ty} (h : isCurried T = true) : isFunTy T = true := by
  cases T with
  | FunctionType Ts U => simp only [isFunTy, h, Bool.or_true]
  | _ => simp [isCurried] at h

theorem isFnTy_of_curried {T : Ty} (h : isCurried (plainTy T) = true) : isFnTy T = true := by
  cases T <;> simp [plainTy, isCurried] at h <;> rfl

theorem lookup_map_snd {f : Id → Ty → Ty} :
    ∀ (l : List (Id × Ty)) (x : Id),
      (l.map fun p => (p.1, f p.1 p.2)).lookup x = (l.lookup x).map (f x)
  | [], _ => rfl
  | (y, T) :: l, x => by
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := beq_false_of_ne h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_snd l x

/-- The type of the curried variables of `Link.appRefs` without their refinements. -/
theorem plainTy_curried (Ts Ts' : List Ty) (y : Id) (p : Expr) :
    plainTy (.FunctionType Ts (.FunctionType Ts' (.RefinementType y .IntegerType p))) =
      .FunctionType Ts (.FunctionType Ts' .IntegerType) := by
  simp [plainTy, plainRes, baseTy, isArrow]

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values hold where the variables of the query of those of
the input are the codes of their values, of their types. -/
theorem raOk_link2 {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefs2 R r) := by
  intro e he
  obtain ⟨⟨x, g0⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' Ts Ts' y p T g1 z hfT hvT hg1 hzx =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcl, hTT⟩, hTs⟩, hTs'⟩, hp⟩, hy1⟩, hy2⟩, hf1⟩, hf0⟩, hψ0⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hint : ∀ (l : List Ty), (∀ T ∈ l, (T matches .IntegerType) = true) →
      ∀ T ∈ l, T = .IntegerType := by
    intro l h T hT; have := h T hT; revert this; cases T <;> simp
  have hcur : isCurried (plainTy
      (.FunctionType Ts (.FunctionType Ts' (.RefinementType y .IntegerType p)))) = true := by
    rw [plainTy_curried]
    simp only [isCurried, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun T hT => by rw [hint Ts hTs T hT]; rfl,
      fun T hT => by rw [hint Ts' hTs' T hT]; rfl⟩, rfl⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT (isFunTy_of_curried hcur) (isFnTy_of_curried hcur)
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  refine ⟨⟨_, hz0⟩, [], List.Forall₂.nil, ?_⟩
  simp only [List.append_nil]
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨sh, hsh, hshn, m, w0', ws, w, hws, hw, htr', w00, hw00, htr⟩ := hch
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).2.resolve_left (not_not.mpr hsn))
  obtain ⟨hlg1, hig1⟩ := ((hsg sh hsh).1.resolve_left (not_not.mpr hshn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hwsI := hasVs_ints hws (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig1 q hq; revert this; cases q.2 <;> simp)
  have hTsI := hint Ts hTs
  have hTsI' := hint Ts' hTs'
  -- the types of the function values whose applications call `g1` and `g0`
  have hxT : L.xTy R x = some (.FunctionType Ts (.FunctionType Ts' .IntegerType)) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_curried]
  have hg1T : L.appTy R g1 = some (.FunctionType Ts (.FunctionType Ts' .IntegerType)) := by
    simp only [Link.appTy, hf1]; exact hxT
  have hg0T : L.appTy R g0 = some (.FunctionType Ts' .IntegerType) := by
    unfold Link.appTy
    rw [List.find?_eq_none.mpr fun q hq he => hψ0 q hq (by simpa using he), hf0]
    simp [hxT, resTyOf]
  -- the application of the value of the variable
  have hm0 : ¬ m ≤ 0 := by
    intro h0; rw [fcall, dif_pos h0] at hw; cases hw
  rw [fcall_graph (by simp only [appGraph, hg1T]; rfl) hm0] at hw
  obtain ⟨i, rfl⟩ := hwsI w0' List.mem_cons_self
  simp only [trV] at htr
  cases htr
  have hwsl : ws.length = Ts.length := by
    have := hws.length_eq
    simp only [List.length_cons, List.length_map] at this
    omega
  obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) (fun a h => hwsI a (List.mem_cons_of_mem _ h)) hTsI hwsl
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  obtain ⟨B1, w1, r0, xs1, hw1, hbw1, hvk1, hxs1, n1, ha⟩ := appFun_ok_fn hw
  rw [codes_eq] at hw1
  cases hw1
  cases hbw1
  rw [vks_unique_tys hK hxs1 hxs (cloFree_ib (hib Ts hTsI) hxs1) hvk1 hvk] at ha
  obtain ⟨hr0, hth⟩ := hvt.2 ws hxs n1 r0 ha
  have hr0f : OfTy R.ctors R.sorts (.FunctionType Ts' (.RefinementType y .IntegerType p)) r0 :=
    hr0
  obtain ⟨ps0, b0, e0, rfl⟩ : ∃ ps b e, r0 = .ClosureV ps b e := by
    cases hr0f; exact ⟨_, _, _, rfl⟩
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib Ts hTsI) hx)
    (det_single hO ha) hvk hxs ha .fn] at hw
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hw
  subst hw
  -- the application of its result
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasl : as.length = Ts'.length := by simpa using hlen
  obtain ⟨hys, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) (fun a h => hvsI a (List.mem_cons_of_mem _ h))
    hTsI' hasl
  have ht0 := hth (have_types_intOrBool hO hxs (hib Ts hTsI))
  rw [hO.has_type] at ht0
  simp only [Bool.and_eq_true] at ht0
  have hf := ht0.1.2
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcall, dif_pos h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1⟩ := appFun_ok hv'
  rw [codes_eq] at hw2
  cases hw2
  cases hbw2
  rw [vks_unique_tys hK hxs2 hys (cloFree_ib (hib Ts' hTsI') hxs2) hvk2 hvk'] at ha1
  have ht1 := fht_typed hO hf (have_types_intOrBool hO hys (hib Ts' hTsI')) ha1
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib Ts' hTsI') hx)
    (det_single hO ha1) hvk' hys ha1 hr1] at hv'
  cases hr1 with
  | int k1 =>
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hv'
  subst hv'
  -- the refinement of the result
  have hrh := (refHolds_of_has_type hO _ ht1).1
  rw [hO.holds] at hrh
  simp only [decide_eq_true_eq] at hrh
  obtain ⟨fuel, hev⟩ := hrh
  refine ⟨fun q h => (by cases h), fun _ => (eval_pevalE ?_ p hp _ hev).1⟩
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, k1, rfl⟩
    simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    have hnone : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' = none := by
      rcases h : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' with _ | w
      · rfl
      · have := lookup_zip_mem h
        simp only [List.mem_map] at this
        obtain ⟨_, _, he⟩ := this
        exact absurd he.symm hy2
    rw [lookup_append_none hnone]
    simp
  · next hxy =>
    simp [lookup_var] at hx

theorem plainTy_refInt (Ts : List Ty) (y : Id) (p : Expr) :
    plainTy (.FunctionType Ts (.RefinementType y .IntegerType p)) =
      .FunctionType (Ts.map baseTy) .IntegerType := by
  simp [plainTy, plainRes, baseTy, isArrow]

/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types: an application that has a value has that of the application of the value of the
variable, which is of the type of its result. -/
theorem raOk_link1 {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefs1 R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' Ts' y p T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next ns d hns =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcl, hTT⟩, hp⟩, hy1⟩, hy2⟩, hcn⟩, hf1⟩, hg1⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  obtain ⟨hnl, hbase⟩ := refNames_tys hns
  have hTsI' : ∀ T ∈ Ts'.map baseTy, T = .IntegerType := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact hbase T0 hT0
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  have hfun : isFunTy (plainTy (.FunctionType Ts' (.RefinementType y .IntegerType p))) = true := by
    rw [plainTy_refInt]
    simp only [isFunTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    exact .inl ⟨fun T hT => by rw [hTsI' T hT]; simp, by simp⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  refine ⟨⟨_, hz0⟩, [], List.Forall₂.nil, ?_⟩
  simp only [List.append_nil]
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨w00, hw00, htr'⟩ := hch
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).resolve_left (not_not.mpr hsn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hxT : L.xTy R x = some (.FunctionType (Ts'.map baseTy) .IntegerType) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_refInt]
  have hg0T : L.appTy R g1 = some (.FunctionType (Ts'.map baseTy) .IntegerType) := by
    exact sameApp_appTy hf1 hxT
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasI : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => hvsI a (List.mem_cons_of_mem _ h)
  have hasl0 : as.length = Ts'.length := by
    have : as.length = ns.length := by simpa using hlen
    rw [this, hnl]
  have hasl : as.length = (Ts'.map baseTy).length := by rw [List.length_map]; exact hasl0
  obtain ⟨hysB, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) hasI hTsI' hasl
  have hys := ofTys_of_base hysB
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcall, dif_pos h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1⟩ := appFun_ok hv'
  rw [codes_eq] at hw2
  cases hw2
  cases hbw2
  rw [vks_unique_tys hK hxs2 hysB (cloFree_ib (hib _ hTsI') hxs2) hvk2 hvk'] at ha1
  have ht1 := (hvt.2 as hys fuel1 r1 ha1).2
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib _ hTsI') hx)
    (det_single hO ha1) hvk' hysB ha1 hr1] at hv'
  cases hr1 with
  | int k1 =>
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hv'
  subst hv'
  obtain ⟨hdn, hds⟩ := refNames_spec hO (P := R.program) hns hasI hasl0
  -- the value of the refined parameter, where there is one
  have hdx : ∀ x0 q, d = some (x0, q) → ∃ i b,
      (ns.zip as).lookup x0 = some (.IntV i) ∧
      pevalE (("$code", Value.IntV (vcode hv)) :: ns.zip as) q = some (.BoolV b) ∧
      ∀ fuel, eval O R.program fuel (env_bind (.Env [] []) x0 (.IntV i)) q = .Ok (.BoolV b) := by
    intro x0 q hd
    obtain ⟨-, hq, i, hi, -⟩ := hds x0 q hd
    have hx0 : (x0 == "$code") = false := by
      have := lookup_zip_mem hi
      simp only [beq_eq_false_iff_ne, ne_eq]
      rintro rfl
      exact hcn this
    obtain ⟨b, hb, eb⟩ := pBoolOf_eval (O := O) (P := R.program) (x := x0) (i := i)
      (ρ := ("$code", Value.IntV (vcode hv)) :: ns.zip as)
      (env := env_bind (.Env [] []) x0 (.IntV i))
      (by simp only [List.lookup_cons, hx0]; exact hi)
      (by simp [env_bind, env_vars, lookup_var]) q hq
    exact ⟨i, b, hi, hb, eb⟩
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain ⟨⟨x0, q0⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨i, b, -, hb, -⟩ := hdx x0 q0 hd
    exact ⟨b, hb⟩
  have hht : O.have_types R.program (.Env [] []) as Ts' = true := by
    cases hd : d with
    | none => exact hdn hd
    | some xq =>
      obtain ⟨x0, q0⟩ := xq
      obtain ⟨i, b, hi, hb, eb⟩ := hdx x0 q0 hd
      have hbt : pevalE (("$code", Value.IntV (vcode hv)) :: ns.zip as) q0 =
          some (.BoolV true) := hprem q0 (by rw [hd]; rfl)
      rw [hb] at hbt
      simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
      subst hbt
      obtain ⟨-, -, i', hi', hh⟩ := hds x0 q0 hd
      rw [hi] at hi'
      simp only [Option.some.injEq, Value.IntV.injEq] at hi'
      subst hi'
      exact hh ⟨0, eb 0⟩
  -- the refinement of the result
  have hrh := (refHolds_of_has_type hO _ (ht1 hht)).1
  rw [hO.holds] at hrh
  simp only [decide_eq_true_eq] at hrh
  obtain ⟨fuel, hev⟩ := hrh
  refine (eval_pevalE ?_ p hp _ hev).1
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, k1, rfl⟩
    simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    have hnone : (ns.zip as).lookup x' = none := by
      rcases h : (ns.zip as).lookup x' with _ | w
      · rfl
      · exact absurd (lookup_zip_mem h) hy2
    rw [lookup_append_none hnone]
    simp
  · next hxy =>
    simp [lookup_var] at hx

theorem plainTy_piInt (ps : List Param) (y : Id) (p : Expr) :
    plainTy (.PiType ps (.RefinementType y .IntegerType p)) =
      .FunctionType ((param_types ps).map baseTy) .IntegerType := by
  simp [plainTy, baseTy, isArrow]

/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types: an application that has a value has that of the application of the value of the
variable, which is of the type of its result. -/
theorem raOk_linkPi {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefsPi R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' ps0 y p T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next d hns =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hTT, hp⟩, hpv⟩, hy1⟩, hy2⟩, hcn⟩, hnd⟩, hf1⟩, hg1⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hbase := piNames_tys hns
  have hnl : (param_ids ps0).length = (param_types ps0).length := by
    rw [Inox.Simplified.param_ids_length, param_types_len]
  have hTsI' : ∀ T ∈ (param_types ps0).map baseTy, T = .IntegerType := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact hbase T0 hT0
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  have hfun : isFunTy (plainTy (.PiType ps0 (.RefinementType y .IntegerType p))) = true := by
    rw [plainTy_piInt]
    simp only [isFunTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    exact .inl ⟨fun T hT => by rw [hTsI' T hT]; simp, by simp⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  have hos := outerInts_spec (L := L) (R := R)
    (T := .PiType ps0 (.RefinementType y .IntegerType p)) (avoid := "$code" :: param_ids ps0) ho
  have hon : ∀ o ∈ (L.outerInts R (.PiType ps0 (.RefinementType y .IntegerType p))
      ("$code" :: param_ids ps0)).map (·.1), o ≠ "$code" ∧ o ∉ param_ids ps0 := by
    intro o ho'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho'
    have := (hos q hq).1
    simp only [List.mem_cons, not_or] at this
    exact this
  generalize tyEnv (.PiType ps0 (.RefinementType y .IntegerType p)) bs0 = E at hvt hos
  obtain ⟨ρo, hρo, hEo⟩ := outerV_of _ (fun q hq => (hos q hq).2)
  refine ⟨⟨_, hz0⟩, ρo, hρo, ?_⟩
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨w00, hw00, htr'⟩ := hch
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).resolve_left (not_not.mpr hsn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hxT : L.xTy R x = some (.FunctionType ((param_types ps0).map baseTy) .IntegerType) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_piInt]
  have hg0T : L.appTy R g1 = some (.FunctionType ((param_types ps0).map baseTy) .IntegerType) := by
    exact sameApp_appTy hf1 hxT
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasI : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => hvsI a (List.mem_cons_of_mem _ h)
  have hasl0 : as.length = (param_types ps0).length := by
    have : as.length = (param_ids ps0).length := by simpa using hlen
    rw [this, hnl]
  have hasl : as.length = ((param_types ps0).map baseTy).length := by rw [List.length_map]; exact hasl0
  obtain ⟨hysB, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) hasI hTsI' hasl
  have hys := ofTys_of_base hysB
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcall, dif_pos h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1⟩ := appFun_ok hv'
  rw [codes_eq] at hw2
  cases hw2
  cases hbw2
  rw [vks_unique_tys hK hxs2 hysB (cloFree_ib (hib _ hTsI') hxs2) hvk2 hvk'] at ha1
  have ht1 := (hvt.2 as hys fuel1 r1 ha1).2
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib _ hTsI') hx)
    (det_single hO ha1) hvk' hysB ha1 hr1] at hv'
  cases hr1 with
  | int k1 =>
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hv'
  subst hv'
  obtain ⟨hdn, hds⟩ := piNames_spec hO (P := R.program) hns hasI
    (by rw [hasl0, param_types_len]) hnd
  -- the values of the parameters and of the variables of the input in the predicates
  have hρx : ∀ x0 i, ((param_ids ps0).zip as).lookup x0 = some (.IntV i) →
      ∀ tl, (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ tl)).lookup x0 =
        some (.IntV i) := by
    intro x0 i hi tl
    have hx0 : (x0 == "$code") = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      rintro rfl
      exact hcn (lookup_zip_mem hi)
    simp only [List.lookup_cons, hx0]
    rw [List.lookup_append, hi]
    rfl
  have hρd : ∀ o ∈ (L.outerInts R (.PiType ps0 (.RefinementType y .IntegerType p))
      ("$code" :: param_ids ps0)).map (·.1), ∃ j,
      (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo)).lookup o =
        some (.IntV j) ∧ lookup_var E o = .Ok (.IntV j) := by
    intro o ho'
    obtain ⟨j, hj, hEj⟩ := hEo o ho'
    obtain ⟨h1, h2⟩ := hon o ho'
    refine ⟨j, ?_, hEj⟩
    simp only [List.lookup_cons, show (o == "$code") = false from by simpa using h1]
    rw [lookup_append_none (lookup_zip_none h2)]
    exact hj
  -- the value of the refined parameter, where there is one
  have hdx : ∀ x0 q, d = some (x0, q) → ∃ i b,
      ((param_ids ps0).zip as).lookup x0 = some (.IntV i) ∧
      pevalE (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo)) q =
        some (.BoolV b) ∧
      ∀ env', lookup_var (env_vars env') x0 = .Ok (.IntV i) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, eval O R.program fuel env' q = .Ok (.BoolV b) := by
    intro x0 q hd
    obtain ⟨hq, i, hi, -⟩ := hds x0 q hd
    have hin : ∀ env', lookup_var (env_vars env') x0 = .Ok (.IntV i) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ x ∈ x0 :: (L.outerInts R (.PiType ps0 (.RefinementType y .IntegerType p))
          ("$code" :: param_ids ps0)).map (·.1), ∃ j,
          (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo)).lookup x =
            some (.IntV j) ∧ lookup_var (env_vars env') x = .Ok (.IntV j) := by
      intro env' h1 h2 x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨i, hρx _ _ hi _, h1⟩
      · obtain ⟨j, hj, hEj⟩ := hρd x hx
        exact ⟨j, hj, by rw [h2 x (hon x hx).2]; exact hEj⟩
    have h0 := hin (env_bind (.Env [] E) x0 (.IntV i))
      (by simp [env_bind, env_vars, lookup_var])
      (fun o ho' => by
        have hne : o ≠ x0 := by rintro rfl; exact ho' (lookup_zip_mem hi)
        simp [env_bind, env_vars, lookup_var, hne])
    obtain ⟨b, hb, -⟩ := pBoolIn_eval (O := O) (P := R.program) h0 q hq
    refine ⟨i, b, hi, hb, fun env' h1 h2 => ?_⟩
    obtain ⟨b', hb', eb'⟩ := pBoolIn_eval (O := O) (P := R.program) (hin env' h1 h2) q hq
    rw [hb] at hb'
    simp only [Option.some.injEq, Value.BoolV.injEq] at hb'
    subst hb'
    exact eb'
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain ⟨⟨x0, q0⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨i, b, -, hb, -⟩ := hdx x0 q0 hd
    exact ⟨b, hb⟩
  have hht : O.params_have_types R.program (.Env [] E) as ps0 = true := by
    cases hd : d with
    | none => exact hdn hd _
    | some xq =>
      obtain ⟨x0, q0⟩ := xq
      obtain ⟨i, b, hi, hb, eb⟩ := hdx x0 q0 hd
      have hbt : pevalE (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo))
          q0 = some (.BoolV true) := hprem q0 (by rw [hd]; rfl)
      rw [hb] at hbt
      simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
      subst hbt
      obtain ⟨-, i', hi', hh⟩ := hds x0 q0 hd
      rw [hi] at hi'
      simp only [Option.some.injEq, Value.IntV.injEq] at hi'
      subst hi'
      exact hh _ (fun env' h1 h2 => ⟨0, eb env' h1 h2 0⟩)
  -- the refinement of the result
  obtain ⟨bs, hbs, htr⟩ := ht1 hht
  have hrh := (refHolds_of_has_type hO _ htr).1
  rw [hO.holds] at hrh
  simp only [decide_eq_true_eq] at hrh
  obtain ⟨fuel, hev⟩ := hrh
  refine (eval_pevalV p hp ?_ _ hev).1
  intro x' hx'v w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, k1, rfl⟩
    simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    rw [lookup_append_none (lookup_zip_none hy2)]
    simp
  · next hxy =>
    rcases lookup_append_env hx with hb | ⟨hnb, hE'⟩
    · obtain ⟨hl, hmem, hw⟩ := bind_all_lookup hbs hb
      refine ⟨?_, hasI w hw⟩
      simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
      rw [show (x' == "$code") = false from by
        simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact hcn hmem]
      rw [List.lookup_append, hl]
      rfl
    · have hnp : x' ∉ param_ids ps0 := fun hmem => by
        obtain ⟨w', hw'⟩ := bind_all_mem hbs hmem
        exact hnb w' hw'
      have hout := (hpv x' hx'v).resolve_left hxy |>.resolve_left hnp
      obtain ⟨j, hj, hEj⟩ := hEo x' hout
      rw [hEj] at hE'
      cases hE'
      refine ⟨?_, j, rfl⟩
      simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
      rw [show (x' == "$code") = false from by simpa using (hon x' hout).1]
      rw [lookup_append_none (lookup_zip_none hnp)]
      simp only [List.lookup_cons, show (x' == y) = false from by simpa using hxy]
      exact hj

/-- The refinements of the results of the applications of the variables of function values and
of the applications of their results hold where the variables of the query of those of the
input are the codes of their values, of their types. -/
theorem raOk_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i))
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefs R r) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h | h
    · exact raOk_link1 hO hK hz e h
    · exact raOk_linkPi hO hK hz ho e h
  · exact raOk_link2 hO hK hz e h

/-- The refinements of the fields of Logos, which the input gives the fields that they are
lowered from, are of the predicates of those fields at the type arguments of the instance that is
lowered (`RefCtors`), and the wrappers of type parameters have no refinements. -/
def typedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  refCtorsCheck R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) L.μ &&
    L.τ.all fun (_, c) => (L.refinements R).all (·.1 != c)

theorem forall₂_mapP {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, P (g p.1) p.2) → List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (by simp)) (forall₂_mapP g fun q hq => h q (by simp [hq]))

theorem forall₂_mapP_mem {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd) → ∀ p ∈ Γ, P (g p.1) p.2
  | [], _, p, hp => by simp at hp
  | q :: Γ, h, p, hp => by
    simp only [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact forall₂_mapP_mem g h2 p hp

mutual
theorem resolve_nil {O : Oracle} (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_nil hO u, resolve_nil hO w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_nil hO ts, resolve_nil hO u]
  | .ADTType s ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .RefinementType x u p => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .PiType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .SigmaType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .TypeParameter x => by rw [hO.resolve]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
theorem resolve_all_nil {O : Oracle} (hO : O.Sound) : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_nil hO t, resolve_all_nil hO ts]
theorem resolve_params_nil {O : Oracle} (hO : O.Sound) :
    ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]; simp only [resolve_nil hO t, resolve_params_nil hO ps]
end

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {K : Id → Option Id}
  {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation}
  {extra : List FunDef}

mutual
/-- A value of the input of a type of tuples, where the type is lowered to a type of tuples of
Logos, is lowered to a value of that type in the program of Logos. -/
theorem lower_tup_typed (hO : O.Sound) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v →
      O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v T = true →
      tupTyOk D M T T' = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K v) T' = true
  | _, _, _, @OfTy.tuple _ _ Ts vs hvs, h, hT => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    rw [hO.has_type] at h ⊢
    simp only [lowerV]
    simp only at h
    rw [← map_paramTy Ts] at hts h
    exact lower_tups_typed hO hM hRC hvs h hts
  | _, _, _, .int .., _, hT | _, _, _, .bool .., _, hT | _, _, _, .real .., _, hT
  | _, _, _, .bv .., _, hT | _, _, _, .tparam .., _, hT | _, _, _, .refine .., _, hT
  | _, _, _, .fn .., _, hT | _, _, _, .set .., _, hT | _, _, _, .map .., _, hT
  | _, _, _, .adt .., _, hT | _, _, _, .char .., _, hT | _, _, _, .unit, _, hT => by
    simp [tupTyOk] at hT
/-- `lower_tup_typed` of each component. -/
theorem lower_tups_typed (hO : O.Sound) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty}, OfTys cs ss fs vs →
      O.have_types (.Program fns cs ss is eqm ft) (.Env [] []) vs (fs.map paramTy) = true →
      tupTysOk D M (fs.map paramTy) Ts' = true →
      O.have_types (programWithR D Rf eqs extra fe) (.Env [] []) (lowerVs K vs) Ts' = true
  | _, _, [], .nil, _, _ => by rw [hO.have_types]; simp [lowerVs]
  | _, _, _ :: _, .nil, _, h => by simp [tupTysOk] at h
  | _, _, [], .cons _ _, _, h => by simp [tupTysOk] at h
  | _, _, T' :: Ts', @OfTys.cons _ _ f T _ v _ hv hr, ht, h => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    rw [hO.have_types] at ht ⊢
    simp only [List.map_cons, paramTy, Bool.and_eq_true] at ht
    simp only [lowerVs, Bool.and_eq_true]
    refine ⟨?_, lower_tups_typed hO hM hRC hr ht.2 h.2⟩
    rcases h.1 with h1 | h1
    · exact lower_typed hO hM hRC (sizeOf v + 1) v (by omega)
        (sizeOf (env_types (Env.Env [] [])) + sizeOf T + 1) T T' (.Env [] []) (.Env [] [])
        (by omega) ht.1
        (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact h1)
    · exact lower_tup_typed hO hM hRC hv ht.1 h1

end

/-- `conv_hasV` in the refined program of Logos. -/
theorem conv_typed (hO : O.Sound) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) :
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K v) T' = true := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hO.has_type]
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hc
  · obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup h
    cases he
    cases Ts' <;> simp [tupTysOk] at hts
    rw [hO.has_type]
    simp only [lowerV]
    try simp only
    rw [hO.have_types]
end

/-- A primitive value of the input is lowered to a value of its type in any program. -/
theorem prim_has_type {O : Oracle} (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {P : Program} {E : Env} {T' T : Ty} {v : Value} (h : primEq T' T = true)
    (hv : OfTy cs ss T' v) : O.has_type P E (unsignedOf v) T = true := by
  cases T' <;> cases T <;> simp [primEq] at h
  all_goals cases hv
  all_goals rw [hO.has_type]
  all_goals simp_all [unsignedOf]
  · next n d hq =>
    obtain ⟨q, rfl, rfl⟩ := hq
    refine ⟨by exact_mod_cast q.den_pos, ?_⟩
    have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    rw [ha, gcd_nat]
    exact_mod_cast q.reduced
  · next w x hw =>
    rw [pow2_eq (by omega)]
    exact hw.2.2

/-- A wrapper of an integer is of its datatype in a program of Logos where it has no
refinements. -/
theorem wrap_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {c s : Id} (hw : wrapOk D c s = true)
    (hR : Rf.all (·.1 != c) = true) (i : Int) (E : Env) :
    O.has_type (programWithR D Rf eqs extra fe) E (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
  unfold wrapOk at hw
  split at hw
  · next d k f hf =>
    simp only [beq_iff_eq] at hw
    subst hw
    have hn : Rf.find? (fun r => r.1 == c && r.2.1 == f) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp hR x hx
      simp_all
    rw [hO.has_type]
    simp only [programWithR]
    rw [lookup_ctor_ofR Rf hf, lookup_sort_of (findCtor_spec hf).1]
    simp only [refineParams, refineTy, hn, List.map_cons, List.map_nil]
    rw [hO.params_have_types]
    simp only
    rw [hO.has_type, hO.params_have_types]
    simp [hO.resolve_all]
  · cases hw

theorem all_have_type_of {O : Oracle} (hO : O.Sound) {P : Program} {E : Env} {t : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.has_type P E x t = true) → O.all_have_type P E xs t = true
  | [], _ => by rw [hO.all_have_type]
  | x :: xs, h => by
    rw [hO.all_have_type]
    simp only [h x (.head _), all_have_type_of hO (fun y hy => h y (.tail _ hy)), Bool.and_self]

theorem map_has_type_of {O : Oracle} (hO : O.Sound) {P : Program} {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es →
      O.has_type P E a t = true ∧ O.has_type P E b u = true) → O.map_has_type P E es t u = true
  | [], _ => by rw [hO.map_has_type]
  | .MapEntry a b :: es, h => by
    rw [hO.map_has_type]
    simp only [(h a b (.head _)).1, (h a b (.head _)).2,
      map_has_type_of hO (fun a' b' hm => h a' b' (.tail _ hm)), Bool.and_self]

theorem all_have_type_mem {O : Oracle} (hO : O.Sound) {P : Program} {E : Env} {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P E xs t = true → ∀ x ∈ xs, O.has_type P E x t = true
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    rw [hO.all_have_type] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_mem hO h.2 x hx

theorem map_has_type_mem {O : Oracle} (hO : O.Sound) {P : Program} {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, O.map_has_type P E es t u = true → ∀ a b,
      MapEntry.MapEntry a b ∈ es → O.has_type P E a t = true ∧ O.has_type P E b u = true
  | [], _, _, _, hm => by cases hm
  | .MapEntry a' b' :: es, h, a, b, hm => by
    rw [hO.map_has_type] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [MapEntry.MapEntry.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h.1.1, h.1.2⟩
    · exact map_has_type_mem hO h.2 a b hm

/-- An element of the input of a kind of `ekOf` is of the type of its lowering in the program of
Logos. -/
theorem ek_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds : Id → Bool}
    {M : List (Ty × Id)} {K : Id → Option Id} {A : Ty} {e : EK} {P : Program}
    {cs : List Constructor} {ss : List ADTSort}
    (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true)
    (hDt : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      O.has_type P (.Env [] []) x (.ADTType s []) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K x)
        (.ADTType (lowData M s) []) = true)
    (hok : ekTyOk D τ τs M A = true) (he : ekOf τ ds A = some e) {x : Value} (hx : OfTy cs ss A x)
    (ht : O.has_type P (.Env [] []) x A = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowE K e x) (lowTy τs M A) = true := by
  cases A with
  | IntegerType => cases he; cases hx; rw [hO.has_type]; rfl
  | BooleanType => cases he; cases hx; rw [hO.has_type]; rfl
  | TypeParameter a =>
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [ekOf, hc, Option.map_some, Option.some.injEq] at he
      subst he
      cases hx with
      | tparam _ i =>
        simp only [lowE, wrapE, lowTy, hs]
        exact wrap_has_type hO hok.1 (hR a c (Inox.Lowered.mem_of_lookup hc)) i _
    · cases hok
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hDt s hds x hx ht
      · cases he
    | cons _ _ => simp [ekOf] at he
  | _ => simp [ekOf] at he

/-- The kinds of `ekOf` keep their equality, where `E` holds of the datatypes of `ds`. -/
theorem ekOf_ok {τ : List (Id × Id)} {ds E : Id → Bool} {A : Ty} {e : EK}
    (hdE : ∀ s, ds s = true → E s = true) (he : ekOf τ ds A = some e) : e.ok E = true := by
  cases A with
  | IntegerType => cases he; rfl
  | BooleanType => cases he; rfl
  | TypeParameter a => obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp he; rfl
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds => cases he; exact hdE s hds
      · cases he
    | cons _ _ => simp [ekOf] at he
  | _ => simp [ekOf] at he

theorem ekOf_vhs {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ : List (Id × Id)} {ds : Id → Bool} {A : Ty} (hD : DataHas Tk Cd K C cs ss ds) {e : EK}
    (he : ekOf τ ds A = some e) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss A x) → Pw (VH Tk Cd K C e) xs (xs.map (lowE K e))
  | [], _ => trivial
  | x :: xs, h => ⟨ekOf_ve hD he (h x (.head _)), ekOf_vhs hD he fun y hy => h y (.tail _ hy)⟩

/-- Values related one by one by a relation that the equality of the semantics follows are
distinct where they are related to distinct values. -/
theorem distinct_pw {O : Oracle} (hO : O.Sound) {Ps P : Program} {Rr : Value → Value → Prop}
    (hq : EqOn O Ps P Rr) : ∀ {xs xs' : List Value}, Pw Rr xs xs' →
      distinct_values O Ps xs = distinct_values O P xs'
  | [], [], _ => by simp only [distinct_values]
  | x :: xs, x' :: xs', ⟨hx, hr⟩ => by
    simp only [distinct_values]
    rw [Inox.Lowered.set_contains_pw hO hq hx hr, distinct_pw hO hq hr]
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem map_keys_low (K : Id → Option Id) (k w : EK) : ∀ es : List MapEntry,
    map_keys (es.map (lowEntry K k w)) = (map_keys es).map (lowE K k)
  | [] => rfl
  | .MapEntry a b :: es => by
    simp only [List.map_cons, lowEntry, map_keys, map_keys_low K k w es]

theorem mem_map_keys {x : Value} : ∀ {es : List MapEntry}, x ∈ map_keys es →
    ∃ b, MapEntry.MapEntry x b ∈ es
  | [], h => by simp [map_keys] at h
  | .MapEntry a b :: es, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, .head _⟩
    · obtain ⟨b', hb⟩ := mem_map_keys h
      exact ⟨b', .tail _ hb⟩

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query in the program of Logos: its elements are, and they are distinct, since
the equality of the semantics compares the elements of the input as it compares what they are
lowered to (`hQ`). -/
theorem sm_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds E : Id → Bool}
    {M : List (Ty × Id)} {T' T : Ty} {K : Id → Option Id} {P : Program} {cs : List Constructor}
    {ss : List ADTSort} {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {C : Codes}
    (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true) (hD : DataHas Tk Cd K C cs ss ds)
    (hDt : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      O.has_type P (.Env [] []) x (.ADTType s []) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K x)
        (.ADTType (lowData M s) []) = true)
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O P (programWithR D Rf eqs extra fe) (VH Tk Cd K C e))
    (hdE : ∀ s, ds s = true → E s = true)
    (hT : smTyOk D τ τs ds M T' T = true) {v : Value} (hv : OfTy cs ss T' v)
    (ht : O.has_type P (.Env [] []) v T' = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerQ K τ τs ds M T' v) T = true := by
  simp only [smTyOk, Bool.and_eq_true] at hT
  obtain ⟨⟨hk, hty⟩, hel⟩ := hT
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  cases T' with
  | SetType A =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (show (ekOf τ ds A).isSome = true by
      simpa [smKind] using hk)
    cases hv with
    | @set _ A' xs h =>
      have hq : lowerQ K τ τs ds M (.SetType A) (.SetV A' xs) =
          .SetV (lowTy τs M A) (xs.map (lowE K e)) := by
        unfold lowerQ; simp [smKind, he]
      rw [hq]
      rw [hO.has_type] at ht ⊢
      simp only [smTy, Bool.and_eq_true] at ht ⊢
      refine ⟨all_have_type_of hO fun y hy => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact ek_has_type hO hR hDt hel he (h x hx) (all_have_type_mem hO ht.1 x hx)
      · rw [← distinct_pw hO (hQ (ekOf_ok hdE he)) (ekOf_vhs hD he h)]
        exact ht.2
  | MapType A B =>
    simp only [Bool.and_eq_true] at hel
    obtain ⟨⟨hA, hB⟩, -⟩ := hel
    simp only [smKind] at hk
    split at hk
    · next kk ww hka hwb =>
      cases hv with
      | @map _ _ A' B' es d h1 h2 hd =>
        have hq : lowerQ K τ τs ds M (.MapType A B) (.MapV A' B' es d) =
            .MapV (lowTy τs M A) (lowTy τs M B) (es.map (lowEntry K kk ww)) (lowE K ww d) := by
          unfold lowerQ; simp [smKind, hka, hwb]
        rw [hq]
        rw [hO.has_type] at ht ⊢
        simp only [smTy, Bool.and_eq_true] at ht ⊢
        obtain ⟨htd, htm, htk⟩ := ht
        refine ⟨ek_has_type hO hR hDt hB hwb hd htd, map_has_type_of hO fun a b hm => ?_, ?_⟩
        · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
          cases en with
          | MapEntry a' b' =>
          simp only [lowEntry, MapEntry.MapEntry.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have := map_has_type_mem hO htm a' b' hab
          exact ⟨ek_has_type hO hR hDt hA hka (h1 a' b' hab) this.1,
            ek_has_type hO hR hDt hB hwb (h2 a' b' hab) this.2⟩
        · rw [map_keys_low, ← distinct_pw hO (hQ (ekOf_ok hdE hka))
            (ekOf_vhs hD hka fun x hx => by
              obtain ⟨b, hb⟩ := mem_map_keys hx
              exact h1 x b hb)]
          exact htk
    · cases hk
  | _ => simp [smKind] at hk

theorem witV_has_type {O : Oracle} (hO : O.Sound) {P : Program} {E : Env} {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type P E v T = true := by
  unfold WitV at h
  split at h
  · rw [hO.has_type]
  · rw [hO.has_type]
  · exact h.elim

theorem awit_has {O : Oracle} (hO : O.Sound) {Q : Program} {v : Value} {T : Ty}
    (h : AWitV O Q v T) : ∃ E, O.has_type Q E v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩
  · exact ⟨.Env [] [], witV_has_type hO h⟩
  · exact ⟨E, ht⟩

theorem resolve_awit {O : Oracle} (hO : O.Sound) {Q : Program} {v : Value} {T : Ty}
    (tys : List TypeBinding) (h : AWitV O Q v T) : O.resolve tys T = T := by
  rcases h with h | ⟨s, tps, E, rfl, hcl, -⟩
  · unfold WitV at h
    split at h <;> first | (cases h; done) | simp [hO.resolve]
  · exact resolve_closed hO tys (by simpa [closedTy] using hcl)

/-- A witness, where the variable of the query of its type `T'` is of the type `T` (`linkCheck`),
is related to its lowering, which is of the type `T`. -/
theorem awit_vh {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {y : Id} {v : Value}
    {T' T : Ty} {K : Id → Option Id} {D : List Data} {Rf : List Refinement} {C : Codes}
    (hM : dataMapOk R.ctors R.sorts K D L.μ = true) (hRC : RefCtors R.ctors R.sorts K D Rf L.μ)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) (hw : AWitV O R.program v T')
    (hc : (witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y)) = true) :
    VR K C v (lowerV K v) ∧ HasV D (lowerV K v) T ∧ fieldTyOk L.μ T' T = true := by
  have hft : fieldTyOk L.μ T' T = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hc, -⟩
    · obtain ⟨rfl, hT⟩ := witTyEq_eq hc; rcases hT with rfl | rfl <;> rfl
    · exact hc
  obtain ⟨E, ht⟩ := awit_has hO hw
  obtain ⟨h1, h2⟩ := lower_vh (fns := R.funs) (is := R.interps) (eqm := _) hO hM hRC hC
    (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1) T' T E (by omega) ht
    (by rw [resolve_awit hO _ hw]; exact hft)
  exact ⟨h1, h2, hft⟩

theorem instTargs_nfn' (L : Link) (R : InputRead) (s : Id) :
    ∀ U ∈ L.instTargs R s, isArrow U = false := by
  intro U hU
  unfold Link.instTargs at hU
  split at hU
  · split at hU
    · simp at hU
    · exact instTargs_nfn L s U hU
  · simp at hU

theorem instArrow_eq {L : Link} {R : InputRead} {s s' : Id} {tparams : List Id}
    {inv eq : Option Id} (hs : lookup_sort R.sorts s = .Ok (.Sort s' tparams inv eq)) (T : Ty) :
    L.instArrow R s T = arrowAt (tparams.zip (L.instTargs R s)) T := by
  unfold Link.instArrow Link.instTargs
  simp only [hs]
  cases tparams <;> simp

/-- A type of function values once its type parameters are types other than of function values is
one already. -/
theorem arrow_of_subst {σ : List (Id × Ty)} (hσ : ∀ p ∈ σ, isArrow p.2 = false) :
    ∀ {T : Ty}, isArrow (Inox.Simplified.substTy σ T) = true →
      Inox.Simplified.substTy σ T = T ∧ isArrow T = true
  | .TypeParameter a, h => by
    simp only [Inox.Simplified.substTy] at h ⊢
    cases hl : σ.lookup a with
    | none => simp [hl, isArrow] at h
    | some U =>
      rw [hl] at h
      simp only [Option.getD_some] at h
      rw [hσ _ (Inox.Input.mem_of_lookup hl)] at h
      cases h
  | .FunctionType _ _, _ => ⟨rfl, rfl⟩
  | .ADTType _ _, h => by simp [Inox.Simplified.substTy, isArrow] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp [Inox.Simplified.substTy, isArrow] at h

theorem zip_snd_mem {tparams : List Id} {Us : List Ty} {p : Id × Ty} (h : p ∈ tparams.zip Us) :
    p.2 ∈ Us := (List.of_mem_zip h).2

/-- The fields of a value of a sort of `fnSort` are of the kinds of its fields: those of
`dataSorts` as `has_data_of_ofTy` gives them, and the function values as their codes, where
`FieldFns` gives their types. -/
theorem has_fn_fields {O : Oracle} {R : InputRead} {L : Link} {Cd : Id → Value → Prop}
    {S : List Id} {A : Id → List Ty} {K : Id → Option (Id × List Ty × List LK)}
    (hS : S.all (plainSort R.ctors R.sorts S A) = true)
    (hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA R.sorts A s fs).map fieldKindOf))
    (hA : ∀ s ∈ S, erase_all (A s) = A s) {tparams : List Id} {Us : List Ty}
    (hσ : ∀ p ∈ tparams.zip (erase_all Us), isArrow p.2 = false) :
    ∀ {fs : List Param} {vs : List Value},
      OfTys R.ctors R.sorts (Inox.Simplified.substParams (tparams.zip Us) fs) vs →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true →
          FunPlain O R (arrowAt (tparams.zip (erase_all Us)) T0) w) fs vs →
      (∀ f T0, Param.Param f T0 ∈ fs →
        plainField S A (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true ∨
        isArrow (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true ∧
          ∃ g, L.fieldKind R (.Param f T0) = .code g ∧
            ∀ w, FunPlain O R (arrowAt (tparams.zip (erase_all Us)) T0) w → Cd g w) →
      Has K Cd (.tuple ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
        (L.fieldKind R))) (.TupleV vs)
  | [], [], _, _, _ => by simpa [Inox.Simplified.substParams] using Has.tupleNil
  | .Param f T0 :: fs, w :: vs, hvs, .cons hw hws, hf => by
    simp only [Inox.Simplified.substParams] at hvs ⊢
    cases hvs with
    | cons hv hr =>
    simp only [List.map_cons]
    refine .tupleCons ?_ (has_fn_fields hS hK hA hσ hr hws fun g U hm => hf g U (by simp [hm]))
    rcases hf f T0 (by simp) with hp | ⟨harr, g, hg, hcd⟩
    · rw [fieldKind_nfn L R (nfn_of_plainField hp), fieldKindOf, fieldKindOfTy_subst_erase]
      refine has_data_of_ofTy hS hK hv ?_
      rw [plainFieldE_subst]
      exact plainFieldE_of hA hp
    · obtain ⟨hsub, harr0⟩ := arrow_of_subst hσ harr
      have hsub' : Inox.Simplified.substTy (tparams.zip Us) T0 = T0 := by
        cases T0 <;> simp [isArrow] at harr0
        rfl
      rw [hsub] 
      rw [hsub'] at hv
      rw [show L.fieldKind R (.Param f T0) = .code g from hg]
      exact .code (hcd w (hw harr0))
  | [], _ :: _, hvs, _, _ => by cases hvs
  | .Param _ _ :: _, [], hvs, _, _ => by simp only [Inox.Simplified.substParams] at hvs; cases hvs

/-- A value of a sort of `fnSort`, where the function values of its fields are of their types, is
of the kind of its sort. -/
theorem has_fnSort {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true) {s : Id} {Us : List Ty} {v : Value}
    (hfn : L.fnSort R s = true) (htp : tysEqB (erase_all Us) (L.instTargs R s) = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) (hF : FieldFns O R (.ADTType s Us) v) :
    Has (L.sig R).kinds (CodeTy O R L) (.data s) v := by
  have htp := tysEqB_eq htp
  cases hv with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
  subst he
  unfold Link.fnSort at hfn
  simp only [Bool.and_eq_true, List.all_eq_true] at hfn
  obtain ⟨⟨⟨hS, hκS⟩, -⟩, hcs⟩ := hfn
  have hc' := hcs _ (lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
  obtain ⟨hκ, hfs⟩ := hc'
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  have hA : ∀ s ∈ L.dataSorts R, erase_all (L.instTargs R s) = L.instTargs R s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκS _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  have hif : L.instFields R s fs =
      Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
    rw [instFields_eq, instFieldsA_of hs, htp]
  have hkc : (L.sig R).kinds c = some (s, erase_all Us,
      (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R)) := by
    rw [← hif, htp]
    simp [Link.sig, hc', hc]
  refine .data hkc (has_fn_fields (List.all_eq_true.mpr hS) hK hA
    (fun p hp => by rw [htp] at hp; exact instTargs_nfn' L R s p.2 (zip_snd_mem hp)) hvs
    (hF fs tparams inv eq hc hs) fun f T0 hm => ?_)
  have hm' := substParams_mem (σ := tparams.zip (erase_all Us)) hm
  rw [← hif] at hm'
  have := hfs _ hm'
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with hp | ⟨⟨harr, hk⟩, hty⟩
  · exact .inl hp
  refine .inr ⟨harr, ?_⟩
  have hσ : ∀ p ∈ tparams.zip (erase_all Us), isArrow p.2 = false := fun p hp => by
    rw [htp] at hp; exact instTargs_nfn' L R s p.2 (zip_snd_mem hp)
  obtain ⟨hsub, harr0⟩ := arrow_of_subst hσ harr
  rw [hsub] at hk hty
  -- the field is matched with the function `g` that its applications call
  generalize hfk : L.fieldKind R (.Param f T0) = k at hk
  cases k with
  | code g =>
    refine ⟨g, rfl, fun w hw => ?_⟩
    have hgf : (R.fvTy f).isNone = true ∧ L.ψ.lookup f = some g := by
      unfold Link.fieldKind at hfk
      simp only [harr0, Bool.true_and] at hfk
      split at hfk
      · next hnv =>
        split at hfk
        · next g' hg => cases hfk; exact ⟨hnv, hg⟩
        · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
      · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
    obtain ⟨hnv, hg⟩ := hgf
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
    simp only at hxT hgT
    split at hty
    · next U0 hU0 =>
      have hU := Inox.Lowered.tyEq_eq _ _ _ hty
      have hx : L.xTy R f = some U0 := by
        simp only [Option.isNone_iff_eq_none] at hnv
        simp [Link.xTy, hnv, hU0]
      rw [hx] at hxT
      cases hxT
      rw [hU, instArrow_eq hs, ← htp] at hgT
      exact ⟨_, hgT, hw⟩
    · cases hty
  | _ => simp at hk

/-- Values of the kinds of integers and Booleans are integers and Booleans. -/
theorem has_prims {K : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {τ : List (Id × Id)} : ∀ {Ts : List Ty} {vs : List Value},
    Ts.all (fun T => T matches .IntegerType | .BooleanType) = true →
    Has K Cd (.tuple (Ts.map (paramKind τ))) (.TupleV vs) →
    List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, v :: vs, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 h2 =>
      refine .cons ?_ (has_prims hT.2 h2)
      cases T <;> simp at hT
      · simp only [paramKind, wrapTy, fieldKindOfTy] at h1
        cases h1
        exact .inl ⟨rfl, _, rfl⟩
      · simp only [paramKind, wrapTy] at h1
        cases h1
        exact .inr ⟨rfl, _, rfl⟩

theorem ofTys_prims {cs : List Constructor} {ss : List ADTSort} : ∀ {vs : List Value}
    {Ts : List Ty}, List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts →
    List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => by
    refine .cons ?_ (ofTys_prims hr)
    rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, b, rfl⟩
    · exact .int _
    · exact .bool _

theorem pht_prims {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ (ps : List Param) (xs : List Value) (env : Env),
      List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
        (T = .BooleanType ∧ ∃ b, v = .BoolV b)) xs (param_types ps) →
      O.params_have_types P env xs ps = true
  | [], [], _, _ => by rw [hO.params_have_types]
  | [], _ :: _, _, h => by simp [param_types] at h
  | .Param _ _ :: _, [], _, h => by simp [param_types] at h
  | .Param x T :: ps, a :: xs, env, h => by
    simp only [param_types] at h
    obtain ⟨h, hr⟩ := List.forall₂_cons.mp h
    rw [hO.params_have_types]
    simp only [Bool.and_eq_true]
    refine ⟨?_, pht_prims hO ps xs _ hr⟩
    rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, b, rfl⟩ <;> rw [hO.has_type]

/-- The refinements of the results of the uninterpreted functions of `refsOf` hold of the
results of their interpretations, with some fuel, where their arguments are of the kinds of the
parameters of the functions that applications of their codes call. -/
theorem ref_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {Cd : Id → Value → Prop} (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true) :
    ∀ f xs y pred, (L.refsOf R).lookup f = some (xs, y, pred) → ∀ c g ks k,
      (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
          .Ok (.BoolV true) := by
  intro f xs y pred hr c g ks k hu hg fuel vs v hHas hv
  obtain ⟨f', ps, B, hfd, rfl, hpt⟩ := refsOf_spec hr
  simp only [Link.sig] at hu
  split at hu
  · next c0 g0 hc hgψ _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have hm := Inox.Lowered.mem_of_lookup hc
    obtain ⟨-, hvn, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
    have hff : f' = f := by simpa using List.find?_some hfd
    subst hff
    have hfm := List.mem_of_find?_eq_some hfd
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hgψ))
    rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
      have := List.all_eq_true.mp hpt T h; revert this; cases T <;> simp [baseTy])] at hxT
    simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT
    obtain ⟨rfl, rfl⟩ := hxT
    simp only [Link.sig, hgT, Option.bind_some, funKinds, Option.some.injEq,
      Prod.mk.injEq] at hg
    obtain ⟨rfl, -⟩ := hg
    have hpr := has_prims hpt hHas
    unfold unintEval at hv
    by_cases hpos : fuel ≤ 0
    · simp [hpos] at hv
    simp only [hpos, if_false, InputRead.program] at hv
    split at hv
    · next f0 tps0 ps' b hl =>
      obtain ⟨hmi, ps'', b', hi⟩ := lookup_interpretation_mem hl
      simp only [Interpretation.Interpretation.injEq] at hi
      obtain ⟨h1, h2, rfl, rfl⟩ := hi
      subst f0 tps0
      split at hv
      · next bs' hbs' =>
        have hft := hit.2 f' [] _ hfm [] ps' b hmi rfl
        simp only [List.zip_nil_left, tyAt_nil] at hft
        have happ : apply O R.program fuel
            (interpClosure (.PiType ps (.RefinementType y B pred)) ps' b) vs = .Ok v := by
          rw [← Inox.FMono.fapply_none hO, fapply_interp hpos hbs']; exact hv
        unfold FunTyped at hft
        obtain ⟨-, hty⟩ := hft.2 vs (ofTys_prims hpr) fuel v happ
        obtain ⟨bs, hbs, ht⟩ := hty (pht_prims hO ps vs _ hpr)
        have hh := (refHolds_of_has_type hO _ ht).1
        rw [hO.holds] at hh
        simp only [decide_eq_true_eq] at hh
        obtain ⟨fuel0, he⟩ := hh
        refine ⟨fuel0, bs, hbs, ?_⟩
        rw [Inox.FMono.feval_none hO]
        simpa [env_bind, append_env_nil] using he
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · cases hu

theorem rfuns_funs {L : Link} {R : InputRead} {f : Id} {x : Id × List LK × LK}
    (h : (L.sig R).rfuns f = some x) : (L.sig R).funs f = some x ∧ ∃ g, (f, g) ∈ L.φ := by
  simp only [Link.sig] at h ⊢
  split at h
  · next g ks k _ h1 h2 =>
    exact ⟨by simp only [h1, h2]; exact h, g, Inox.Lowered.mem_of_lookup h1⟩
  · cases h

/-- A value of a sort of `dataKind`, at the type arguments of the instance that is matched, is of
the kind of the values of the sort. -/
theorem has_dataKind {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {s : Id} {Us : List Ty}
    {v : Value} (hdk : L.dataKind R s = true)
    (htp : tysEqB (erase_all Us) (L.instTargs R s) = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) : Has (L.sig R).kinds Cd (.data s) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκc _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  exact has_data_of_ofTy (List.all_eq_true.mpr hS) hK hv ⟨by simpa using hsS, tysEqB_eq htp⟩

mutual
/-- A component of a tuple of a type of `compKind` is of its kind, and relates to the value it
is lowered to at that kind. -/
theorem comp_has_vk {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} : ∀ {T : Ty} {v v' : Value} {k : LK}, OfTy R.ctors R.sorts T v →
      compKind (L.dataArg R) T = some k → VR K C v v' → Has (L.sig R).kinds Cd k v ∧ VK K C k v v'
  | _, _, _, _, .int _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.int _, h⟩
  | _, _, _, _, .bool _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.prim rfl, h⟩
  | _, _, _, _, .real _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.prim rfl, h⟩
  | _, _, _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, hk, h => by
    simp only [compKind] at hk
    split at hk
    · next hd =>
      cases hk
      simp only [Link.dataArg, Bool.and_eq_true] at hd
      exact ⟨has_dataKind hd.1 hd.2 (OfTy.adt hc hs hl hvs he), h⟩
    · cases hk
  | _, _, _, _, @OfTy.tuple _ _ Ts vs hvs, hk, h => by
    simp only [compKind] at hk
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨vs', rfl, hr⟩ := vr_tuple_inv h
    rw [← map_paramTy Ts] at hks
    exact comps_has_vk hvs hks hr
  | _, _, _, _, .bv .., hk, _ | _, _, _, _, .tparam .., hk, _ | _, _, _, _, .refine .., hk, _
  | _, _, _, _, .fn .., hk, _ | _, _, _, _, .set .., hk, _ | _, _, _, _, .map .., hk, _
  | _, _, _, _, .char .., hk, _ | _, _, _, _, .unit, hk, _ => by
    simp [compKind] at hk
/-- `comp_has_vk` of each component. -/
theorem comps_has_vk {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} : ∀ {fs : List Param} {vs vs' : List Value} {ks : List LK},
      OfTys R.ctors R.sorts fs vs → compKinds (L.dataArg R) (fs.map paramTy) = some ks →
      VRs K C vs vs' →
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) ∧
        VK K C (.tuple ks) (.TupleV vs) (.TupleV vs')
  | _, _, _, _, .nil, hk, .nil => by
    simp only [List.map_nil, compKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.tupleNil, by simp [VK, VKs]⟩
  | _, _, _, _, .cons hv hr, hk, .cons h1 hs => by
    simp only [List.map_cons, paramTy, compKinds] at hk
    split at hk
    · next k ks' h1' h2' =>
      cases hk
      obtain ⟨ha, va⟩ := comp_has_vk hv h1' h1
      obtain ⟨hb, vb⟩ := comps_has_vk hr h2' hs
      refine ⟨.tupleCons ha hb, ?_⟩
      simp only [VK, VKs] at vb ⊢
      exact ⟨va, vb⟩
    · cases hk
end

/-- The integer variables of the query that the link gives any value: the skolems of the
quantifiers of the input that hold, which no variable of the input is lowered to and which are no
witnesses. -/
def cxVars (R : InputRead) (L : Link) (Γt : List (Id × Ty)) : List Id :=
  (Γt.map Prod.fst).filter fun y => L.pre y == none && ((L.wkeys R).lookup y).isNone &&
    (Γt.lookup y matches some .IntegerType)

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The base clauses are true in the models that agree with the values `bs` of the variables of
the query but for any integer value of one of `cxVars`. -/
def SkolemsFree (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (r : TermSteps)
    (L : Link) (bs : List Binding) : Prop :=
  ∀ y ∈ cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query), ∀ M, model_wf M →
    Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M → ∀ i,
    ∀ t ∈ r.base, __smtx_model_eval (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
      (__eo_to_smt t) = .Boolean true

/-- The sets of refined integers of the input: a variable `x` of a set of integers whose members
the input constrains, `(forall ((y Int)) (=> (member y x) e))` (`refinedVars` in `readInput`), with
`y` and the predicate `e` of `y` that `pevalE` evaluates (`pShape`, of no other variable). -/
def setPredsOf (R : InputRead) : List (Id × Id × Expr) :=
  R.query.filterMap fun q => match q with
    | .Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y') (.Variable x)) e) =>
      if decide (y' = y) && decide (x ≠ y) && pShape e && (pVars e).all (· == y) &&
          (R.vars.lookup x matches some (.SetType .IntegerType)) then some (x, y, e)
      else none
    | _ => none

/-- The variables `q` of the query `Γt` of sets of integers that the link matches with the sets of
refined integers of the input (`setPredsOf`), with the variable and the predicate of their
members. -/
def setQs (R : InputRead) (Γt : List (Id × Ty)) (L : Link) : List (Id × Id × Expr) :=
  (setPredsOf R).flatMap fun (x, y, e) => L.ρ.filterMap fun (x', q) =>
    if decide (x' = x) && decide (L.pre q = some x) &&
        (Γt.lookup q matches some (.SetType .IntegerType)) then some (q, y, e)
    else none

/-- The values `bs` of the variables of the query of `qs` are sets of integers whose members
satisfy their predicates. -/
def SetBsOk (bs : List Binding) (qs : List (Id × Id × Expr)) : Prop :=
  ∀ q y e, (q, y, e) ∈ qs → ∃ ws, lookup_var bs q = .Ok (.SetV .IntegerType ws) ∧
    ∀ w ∈ ws, (∃ i, w = .IntV i) ∧ pevalE [(y, w)] e = some (.BoolV true)

theorem setPredsOf_spec {R : InputRead} {x y : Id} {e : Expr} (h : (x, y, e) ∈ setPredsOf R) :
    Expr.Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)
      ∈ R.query ∧ x ≠ y ∧ pShape e = true ∧ (∀ z ∈ pVars e, z = y) ∧
      R.vars.lookup x = some (.SetType .IntegerType) := by
  simp only [setPredsOf, List.mem_filterMap] at h
  obtain ⟨qq, hq, hs⟩ := h
  split at hs
  · split at hs
    · next hl =>
      simp only [Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨rfl, hxy⟩, hsh⟩, hv⟩, rfl, rfl, rfl⟩ := hs
      exact ⟨hq, hxy, hsh, hv, hl⟩
    · simp at hs
  · cases hs

theorem setQs_spec {R : InputRead} {Γt : List (Id × Ty)} {L : Link} {q y : Id} {e : Expr}
    (h : (q, y, e) ∈ setQs R Γt L) : ∃ x, (x, y, e) ∈ setPredsOf R ∧ L.pre q = some x ∧
      Γt.lookup q = some (.SetType .IntegerType) := by
  simp only [setQs, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨x, y0, e0⟩, hp, ⟨x', q'⟩, -, hif⟩ := h
  split at hif
  · next hl =>
    simp only [Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
      Bool.and_eq_true, decide_eq_true_eq] at hif
    obtain ⟨⟨-, hpre⟩, rfl, rfl, rfl⟩ := hif
    exact ⟨x, hp, hpre, hl⟩
  · simp at hif

open Classical in
/-- Where the members of the set `x` are constrained, `(forall ((y Int)) (=> (member y x) e))`,
each integer member satisfies the predicate `e` of `y`. -/
theorem setForall_members {O : Oracle} (hO : O.Sound) {P : Program} {n : Int}
    {bs : List Binding} {x y : Id} {e : Expr} (hxy : x ≠ y) (hshape : pShape e = true)
    (hvars : ∀ z ∈ pVars e, z = y) {A : Ty} {xs : List Value}
    (hx : lookup_var bs x = .Ok (.SetV A xs)) (hints : ∀ w ∈ xs, ∃ a, w = .IntV a)
    (h : eval O P n (.Env [] bs) (.Forall [.Param y .IntegerType]
      (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)) = .Ok (.BoolV true)) :
    ∀ i, .IntV i ∈ xs → pevalE [(y, .IntV i)] e = some (.BoolV true) := by
  intro i hw
  rw [eval, hO.forall_result] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · next h3 =>
    have hi := of_decide_eq_true h3 [.IntV i]
    have hty : O.params_have_types P (.Env [] bs) [.IntV i] [.Param y .IntegerType] = true := by
      rw [(Inox.Bridge.pht_one hO P _ y .IntegerType [.IntV i])]
      refine ⟨.IntV i, rfl, ?_⟩
      rw [hO.has_type]
    simp only [hty, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hi
    simp only [instance_, param_ids, bind_all, append_env] at hi
    have hxl : lookup_var (Binding.Binding y (Value.IntV i) :: bs) x = .Ok (.SetV A xs) := by
      simp only [lookup_var, hxy, dite_false]; exact hx
    have hy : eval O P n (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable y) =
        .Ok (.IntV i) := by
      rw [eval]; simp [env_vars, lookup_var]
    have hxs : eval_set O P n (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable x) =
        .Ok (.SetV A xs) := by
      rw [eval_set, eval]; simp only [env_vars, hxl]
    have hm : eval_bool O P n (.Env [] (Binding.Binding y (Value.IntV i) :: bs))
        (.ElementOfSet (.Variable y) (.Variable x)) = O.set_contains P xs (.IntV i) := by
      rw [eval_bool, eval]; simp only [hy, hxs, set_elems]
      cases O.set_contains P xs (.IntV i) <;> rfl
    rw [eval] at hi
    rw [hm] at hi
    cases hc : O.set_contains P xs (.IntV i) with
    | Stuck => rw [hc] at hi; cases hi
    | OutOfFuel => rw [hc] at hi; cases hi
    | Ok b =>
      rw [hc] at hi
      have hb' := set_contains_ok (D := []) hO P (.IntV i) xs b (fun w hw c hc => by
        obtain ⟨a, rfl⟩ := hints w hw
        have h1 : O.value_eq P (.IntV a) (.IntV i) = .Ok (decide (a = i)) := by
          rw [hO.value_eq]; simp
        rw [h1] at hc
        cases hc
        simp [trV]) hc
      have hin : trV [] (.IntV i) ∈ xs.map (trV []) := List.mem_map.mpr ⟨_, hw, rfl⟩
      simp only [hin, decide_true] at hb'
      subst hb'
      simp only [dite_true] at hi
      split at hi
      · next c hc =>
        cases hi
        have he : eval O P n (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) e =
            .Ok (.BoolV true) := by
          simp only [eval_bool] at hc
          split at hc
          · next v hv =>
            split at hc
            · cases hc; exact hv
            · cases hc
          · cases hc
          · cases hc
        refine (eval_pevalV e hshape (fun z hz w hw' => ?_) _ he).1
        have := hvars z hz
        subst this
        simp only [env_vars, lookup_var, dite_true, Result.Ok.injEq] at hw'
        subst hw'
        exact ⟨by simp, i, rfl⟩
      · cases hi
      · cases hi
  · cases h

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The facts that the check doesn't cover hold in the models that agree with the evaluation of
the values that a solution of the input is lowered to, in the graph of the function values of the
input, for a matching of names that the check holds of: a trusted assumption, which holds where
the check covers every fact. The values are those at which the base clauses hold whatever the
values of `cxVars` (`SkolemsFree`). -/
def InputTrusted (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) : Prop :=
  ∀ L, linkCheckAt R r L = true → ∀ bs,
    SkolemsFree (appGraph O R L (codes O R.program)) O (linkProgram R r L0) R r L0 bs →
    SetBsOk bs (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0) →
    FactsHoldExcept (fun M => Agrees (appGraph O R L (codes O R.program)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
      ∀ st ∈ r.fresh, st.Only M)
    (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) true (appRefsOf R r L0))
    (extend r.base r.fresh) r.facts

theorem inputTrusted_of_trusted {O : Oracle} {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : ∀ L, linkCheckAt R r L = true → TrustedFacts (appGraph O R L (codes O R.program)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) true (appRefsOf R r L0))) :
    InputTrusted O R r L0 :=
  fun L hL bs _ _ => h L hL bs

set_option maxHeartbeats 800000 in
/-- `no_input_solution_at`, where the facts that the check doesn't cover are trusted
(`InputTrusted`). -/
theorem no_input_solution_atTr {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (htrustF : InputTrusted O R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hit : R.InterpsTyped O) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs ⟨hvsT, hff, bs, hbs, hsol⟩
  replace hvsT := closed_vars hO hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := funTyped_vars hO hft R.vars vs (fun _ h => h) hvsT
  have hvsI := typed_vars hO hft R.vars vs (fun _ h => h) hvsT
  have hvs := hvsI.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  -- the link that the check holds of: `L0`, or it with refinements of
  -- results of calls assumed, which differ in nothing else
  obtain ⟨L, hlink, hLrefs, hLc, hLμ, hLτ, hLrr, hLur, hLar, hLp0, hFb0, hLcx, hLρ⟩ : ∃ L,
      linkCheckAt R r L = true ∧
      L0.refinements R = L.refinements R ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧ L0.μ = L.μ ∧
      L0.τ = L.τ ∧ L0.resultRefs R r = L.resultRefs R r ∧
      (L.ur = [] ∨ L.ur = L.refsOf R) ∧ L0.appRefs R r = L.appRefs R r ∧
      linkProgram R r L0 = linkProgram R r L ∧ freeBodies R r L0 = freeBodies R r L ∧
      cxVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ∧
      L0.ρ = L.ρ := by
    unfold linkCheck at hlink
    rcases Bool.or_eq_true_iff.mp hlink with h | h
    · exact ⟨_, h, rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, (Bool.and_eq_true_iff.mp h).2, (withRefs_refinements _).symm,
        (withRefs_ctors _).symm, rfl, rfl, (withRefs_resultRefs _).symm, .inr (withRefs_ur _),
        (withRefs_appRefs _).symm, rfl, rfl, rfl, rfl⟩
  have hlinkL := hlink
  unfold linkCheckAt at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk⟩, hwl⟩, hrfuns⟩, hmgc⟩, hcsc⟩ := hlink
  have hF : Funs R.program (linkProgram R r L0) (L.sig R) := by
    intro f g ks k hf
    have hf' := hf
    simp only [Link.sig] at hf'
    split at hf'
    · next g0 ks0 k0 h1 h2 =>
      have hg0 := (Prod.mk.inj (Option.some.inj hf')).1
      subst g0
      have hc := hfuns (f, g) (Inox.Lowered.mem_of_lookup h1)
      simp only [hf] at hc
      unfold funCheck at hc
      split at hc
      · next f0 tp ps b g1 tp' ps' b' hb hb' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
        exact ⟨tp, ps, ps', b, b', hb, hb', hnd, hl1, hl2, (lowers_sound _ 1000).1 _ _ _ _ hl⟩
      · cases hc
    · cases hf'
  have hFb : Funs R.program (linkProgram R r L0) (L.sig R).base := by
    intro f g ks k hf
    obtain ⟨-, g', hg'⟩ := rfuns_funs (L := L) (R := R) hf
    have hc := hrfuns (f, g') hg'
    simp only [show (L.sig R).rfuns f = some (g, ks, k) from hf] at hc
    unfold funCheck at hc
    split at hc
    · next f0 tp ps b g1 tp' ps' b' hb hb' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
      exact ⟨tp, ps, ps', b, b', hb, hb', hnd, hl1, hl2, (lowers_sound _ 1000).1 _ _ _ _ hl⟩
    · cases hc
  clear hrfuns
  have hC : Ctors R.program (linkProgram R r L0) (L.sig R) := by
    refine ⟨fun c c' hc => ?_, fun c d c' hc hd => ?_, fun f g f' hf hg => ?_,
      fun c s tps ks hk => ?_, fun c p fs B hv => ?_, sortEq_programWithR _ _ _ _,
      fun c s tps ks hk hs => ?_, fun s hs c => ?_⟩
    rotate_left 5
    · have hl : (L.eqList R).contains s = true := hs
      have hne : L.eqList R ≠ [] := by intro h; rw [h] at hl; cases hl
      unfold Link.eqList at hne
      dsimp only at hne
      split at hne
      · next hok =>
        simp only [Bool.and_eq_true] at hok
        have hE : (L.sig R).eqSorts = ((L.eqList R).contains ·) := rfl
        rw [hE]
        have hl' := hl
        unfold Link.eqList at hl' ⊢
        dsimp only at hl' ⊢
        rw [if_pos (by simp only [Bool.and_eq_true]; exact hok)] at hl' ⊢
        simp only [Link.sig] at hk
        split at hk
        · next c' c0 s0 fs h1 h2 =>
          cases hk
          have := List.all_eq_true.mp hok.2 (c, c') (Inox.Lowered.mem_of_lookup h1)
          simp only [h2, hl', Bool.not_true, Bool.false_or] at this
          exact this
        · cases hk
      · exact absurd rfl hne
    · have hl : (L.eqList R).contains s = true := hs
      have hne : L.eqList R ≠ [] := by intro h; rw [h] at hl; cases hl
      unfold Link.eqList at hne
      dsimp only at hne
      split at hne
      · next hok =>
        simp only [Bool.and_eq_true] at hok
        simp only [sort_equality, InputRead.program]
        split
        · split
          · next h2 =>
            have := List.all_eq_true.mp hok.1 _ (Inox.Simplified.lookup_sort_mem h2)
            simpa using this
          · rfl
        · rfl
      · exact absurd rfl hne
    · have hk := hctors (c, c') (Inox.Lowered.mem_of_lookup hc)
      simp only [show (L.sig R).ctors c = some c' from hc] at hk
      unfold ctorCheck at hk
      split at hk
      · next c0 s fs c1 s' fs' h1 h2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨⟨rfl, rfl⟩, hs'⟩, hfs⟩ := hk
        rw [← hLrefs] at h2
        exact ⟨fs, fs', ⟨s, h1⟩, ctorOf_of h2 hs', fieldsOk_of hfs⟩
      · cases hk
    · have hk := hκ (c, c') (Inox.Lowered.mem_of_lookup hc) (d, c')
        (Inox.Lowered.mem_of_lookup hd)
      simp only [show (L.sig R).ctors c = some c' from hc,
        show (L.sig R).ctors d = some c' from hd] at hk
      simpa using hk
    · have hk := hσ (f, f') (Inox.Lowered.mem_of_lookup hf) (g, f')
        (Inox.Lowered.mem_of_lookup hg)
      simp only [show (L.sig R).fields f = some f' from hf,
        show (L.sig R).fields g = some f' from hg] at hk
      simpa using hk
    · have hk' := hk
      simp only [Link.sig] at hk'
      split at hk'
      · next c' c0 s0 fs h1 h2 =>
        cases hk'
        have hf := hfk (c, c') (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hf
        have hc := hctors (c, c') (Inox.Lowered.mem_of_lookup h1)
        simp only [show (L.sig R).ctors c = some c' from h1] at hc
        unfold ctorCheck at hc
        rw [h2] at hc
        split at hc
        · next c2 s2 fs2 c1 s' fs' he _ =>
          cases he
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hc
          exact ⟨fs, ⟨_, h2⟩, fieldKinds_instFields (fieldKinds_of hf)⟩
        · cases hc
      · cases hk'
    · simp only [Link.sig] at hv
      split at hv
      · next c0 s fs0 h1 =>
        split at hv
        · next s0 tps inv eq h2 =>
          split at hv
          · next g tps' p0 B0 h3 =>
            split at hv
            · next hg =>
              subst hg
              simp only [Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl, rfl⟩ := hv
              exact ⟨_, _, _, _, _, _, c0, s, s0, tps, eq, g, tps', rfl, h1, h2, h3⟩
            · cases hv
          · cases hv
        · cases hv
      · cases hv
  -- the function values of the variables of the input, by their codes, and the graph of the
  -- functions that their applications call
  have hU := unintsCheck_spec hυ
  have hGsome : ∀ g', appGraph O R L (codes O R.program) g' ≠ none →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.2.1 = g' ∨ m.2.2 = g') ∨ ∃ c ∈ L.cs, c.1 = g' := by
    intro g' h
    unfold appGraph at h
    split at h
    · next Ts U hT =>
      rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩
      · exact .inl ⟨x, List.mem_of_find?_eq_some hf⟩
      · exact .inr (.inl ⟨x, List.mem_of_find?_eq_some hf⟩)
    · split at h
      · next f c hf =>
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        subst he
        exact .inr (.inr (.inl ⟨f, hm⟩))
      · simp only [mergeGraph] at h
        split at h
        · next hm =>
          obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
          exact .inr (.inr (.inr (.inl ⟨m, hm, .inl (by simpa using he)⟩)))
        · split at h
          · next hm =>
            obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
            exact .inr (.inr (.inr (.inl ⟨m, hm, .inr (by simpa using he)⟩)))
          · split at h
            · next c K V hc =>
              exact .inr (.inr (.inr (.inr ⟨_, List.mem_of_find?_eq_some hc,
                by simpa using List.find?_some hc⟩)))
            · exact absurd rfl h
  have hGf : ∀ f g' ks k, (L.sig R).funs f = some (g', ks, k) →
      appGraph O R L (codes O R.program) g' = none := by
    intro f g' ks k hf
    by_contra hne
    simp only [Link.sig] at hf
    split at hf
    · next g0 ks0 k0 h1 _ =>
      have hg0 := (Prod.mk.inj (Option.some.inj hf)).1
      subst g0
      rcases hGsome _ hne with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | hcs'
      · obtain ⟨-, -, -, -, -, -, -, hφ, -⟩ := appCheck_spec (hψ _ hx)
        exact hφ _ (Inox.Lowered.mem_of_lookup h1) rfl
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, hφ, -⟩ := rappCheck_spec (hψr _ hx)
        exact hφ _ (Inox.Lowered.mem_of_lookup h1) rfl
      · exact (hU.2 _ _ hf').2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
      · obtain ⟨⟨g, h, c⟩, hm, hmg⟩ := hf'
        have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1)
        rcases hmg with hmg | hmg <;> simp only at hmg <;> subst hmg
        exacts [this.1 rfl, this.2 rfl]
      · obtain ⟨⟨c, K, V⟩, hm, hc⟩ := hcs'
        simp only at hc
        subst hc
        exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
    · cases hf
  have hGe : ∀ e ∈ r.equations,
      appGraph O R L (codes O R.program) (sigOf e).name = none := by
    intro e he
    by_contra hne
    rcases hGsome _ hne with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨⟨c, K, V⟩, hm, hc⟩
    · obtain ⟨-, -, -, -, -, -, heq, -⟩ := appCheck_spec (hψ _ hx)
      exact heq e he rfl
    · obtain ⟨-, -, -, -, -, -, -, -, -, heq, -⟩ := rappCheck_spec (hψr _ hx)
      exact heq e he rfl
    · exact (hU.2 _ _ hf').2.2.2.1 e he rfl
    · obtain ⟨⟨g, h, c⟩, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.2 e he
      rcases hmg with hmg | hmg <;> simp only at hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.2 e he rfl
  -- the applications of the function values of the codes have the values that the graph
  -- gives them
  have hApp := app_link hO hdm hψ hψr hC.ctorInj
  -- the values of the input of sorts that the values of the query of their datatypes are
  -- lowered from
  have hUp : UpOk O R.program (linkProgram R r L0) (L.sig R) (codes O R.program) (CodeTy O R L)
      (upV L (L.targs R))
      (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else []) := by
    refine ⟨fun v hv => upV_prim hv, fun v' s Ts s' E E' hm hE h => ?_,
      fun v' a c s' E' hw h => ?_⟩
    · have hc := List.all_eq_true.mp hdl _ hm
      simp only [Bool.and_eq_true] at hc
      exact up_typed (C := (codes O R.program)) (Cd := CodeTy O R L) hO hdl
        (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hm
        (by rw [hE]; exact resolve_argTys hO [] hc.1.1) h
    · simp only [Link.sig] at hw
      split at hw
      · next c0 s0 h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hc := List.all_eq_true.mp hwl _ (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hc
        exact wrap_typed hO hc h
      · cases hw
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program := by
    intro f ps b h
    simp only [Link.sig] at h
    split at h
    · next f0 tps ps0 b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, hl⟩
      · cases h
    · cases h
  -- the values of the variables of the query: those of the variables of the input, as Logos
  -- reads them, and the codes of the function values
  -- and the values of the witnesses of the quantifiers that are false
  let AW := (Link.exs R).flatMap (witsC O R.program L.ω (Env.Env [] bs))
  let gS : (Id → Int) → Id → Value := fun sk y => match L.pre y with
    | some x => match R.vars.lookup x, lookup_var bs x with
      | some T, .Ok v =>
        if isFunTy T then .IntV (vcode v)
        else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v
      | _, _ => .UnitV
    | none => match AW.lookup y with
      | some v => lowerV (L.sig R).ctors v
      | none => match (L.wkeys R).lookup y with
        | some .IntegerType => .IntV 0
        | some _ => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
        | none => match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | some .IntegerType => .IntV (sk y)
          | _ => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
  have key : ∀ sk : Id → Int, ∃ bs',
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk)) = .Ok bs' ∧
      (∀ y ∈ ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst), lookup_var bs' y = .Ok (gS sk y)) ∧
      List.Forall₂ (HasV (dataOf r)) (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      RaOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) ∧
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval (appGraph O R L (codes O R.program)) O
        (linkProgram R r L0) n (Env.Env [] bs') q = .Ok (.BoolV true)) ∧
      FreeOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (freeSigs r) ∧
      RrOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) := by
    intro sk
    let g : Id → Value := fun y => match L.pre y with
      | some x => match R.vars.lookup x, lookup_var bs x with
        | some T, .Ok v =>
          if isFunTy T then .IntV (vcode v)
          else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v
        | _, _ => .UnitV
      | none => match AW.lookup y with
        | some v => lowerV (L.sig R).ctors v
        | none => match (L.wkeys R).lookup y with
          | some .IntegerType => .IntV 0
          | some _ => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
          | none => match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
            | some .IntegerType => .IntV (sk y)
            | _ => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
    have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧
          ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v) ∧
          g y = if isFunTy T then .IntV (vcode v)
            else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
      exact ⟨v, hv1, hv2, by simp only [g, hy, hx, hv1]⟩
    -- the values of the datatypes of the elements of the sets and the maps of the variables
    have hDH : DataHas (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors (codes O R.program)
        R.ctors R.sorts (L.elemData R) := by
      intro s hs x hx
      obtain ⟨⟨hdk, hinst⟩, -, hft⟩ := elemData_spec hs
      simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
      obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
      have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
          s ∈ L.dataSorts R → (L.sig R).kinds c =
            some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
              fieldKindOf) := by
        intro c s fs hc hs
        have := hκc _ (lookup_ctor_mem hc).1
        simp [hs, Option.isSome_iff_exists] at this
        obtain ⟨c', hc'⟩ := this
        exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
      exact ⟨has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hx
          ⟨by simpa using hsS, by rw [hinst]; rfl⟩,
        (lower_ty hdm (codes_code _ _) hx hft).1⟩
    have hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
        smKind L.τ (L.elemData R) T = none →
        (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
      intro x T hx hf hs
      have := hprim _ (Inox.Lowered.mem_of_lookup hx)
      simp only [hf, hs, Bool.or_false, Option.isSome_none] at this
      exact this
    obtain ⟨bs', hbs', hl'⟩ := bind_map g ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    have hEnv : EnvOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0)
        (L.sig R).ctors (codes O R.program) (L.sig R).kinds (CodeTy O R L) 0
        (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') := by
      intro x y k hx
      have hx' := hx
      unfold Link.ctx at hx'
      split at hx'
      · next y0 T h1 h2 =>
        have hc := hρ (x, y0) (Inox.Lowered.mem_of_lookup h1)
        split at hx'
        · next hft =>
          obtain ⟨gn, hgn, hyk⟩ := Option.map_eq_some_iff.mp hx'
          simp only [Prod.mk.injEq] at hyk
          obtain ⟨rfl, rfl⟩ := hyk
          simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
          simp only [hft, ↓reduceIte] at hgv
          have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
          have hft' := funTyped_of hv2 hft
          obtain ⟨Ts, U, hxT, hgT, -⟩ :=
            appCheck_spec (hψ (x, gn) (Inox.Lowered.mem_of_lookup hgn))
          rw [xTy_fv (fvTy_var h2)] at hxT
          cases hxT
          obtain ⟨⟨ps, b, e, rfl, -⟩, _⟩ := hft'
          refine ⟨_, hv1, .code ⟨_, hgT, funTyped_of hv2 hft⟩, .IntV (vcode _),
            .code (codes_eq _ _ _) rfl, fun _ _ => ?_⟩
          simp only [feval, env_vars, hl, hgv]
        · next hft =>
         cases hsk : smKind L.τ (L.elemData R) T with
         | some k0 =>
          simp only [hsk] at hx'
          cases hx'
          simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
          simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
          have hv2 := typed_of_sm (τ := L.τ) (ds := L.elemData R) hv2 (by simp [hsk])
          have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
          obtain ⟨hh, hvk⟩ := sm_env (τs := L.τs) (M := L.μ) hDH hsk hv2
          exact ⟨v, hv1, hh, _, hvk, fun _ _ => by simp only [feval, env_vars, hl, hgv]⟩
         | none =>
         simp only [hsk] at hx'
         split at hx'
         · next c hw =>
          cases hx'
          simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
          simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
          have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
          rw [lowerQ_none hsk] at hgv
          have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
          cases T <;> simp [wrapTy] at hw
          cases hv2 with
          | tparam _ i =>
            simp only [lowerIn, wrapTy, hw] at hgv
            refine ⟨_, hv1, .wrap i, _, ⟨i, [], rfl, rfl⟩, fun _ _ => ?_⟩
            simp only [feval, env_vars, hl, hgv]
         · next hw =>
          have hyk : L.ctxD R y0 T = (y, k) := Option.some.inj hx'
          have hyv : ctxVar y = some y0 := by
            rw [show y = (L.ctxD R y0 T).1 by rw [hyk]]; exact ctxVar_ctxD L R y0 T
          simp only [hx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
          simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
          have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
          rw [lowerQ_none hsk] at hgv
          have hc' := hvars y1 hy1
          rw [hy, hpre] at hc'
          simp only [h2, Bool.and_eq_true, Bool.or_eq_true] at hc'
          have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
          refine ⟨v, hv1, ?_⟩
          have hlv : lookup_var (env_vars (Env.Env [] bs')) y0 =
              .Ok (lowerV (L.sig R).ctors v) := by
            rw [← lowerIn_none hw, ← hgv]; exact hl
          have hk := has_of_typed (K := (L.sig R).kinds) (Cd := CodeTy O R L) hv2
            (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk))
          have hvr : isSignedTy T = false → isConvTy T = false →
              VR (L.sig R).ctors (codes O R.program) v (lowerV (L.sig R).ctors v) := by
            intro hs hcf
            clear hU hGsome
            rcases hc'.1 with (((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv
            · have hTp := primEq_prim hp
              have hu : lowerV (L.sig R).ctors v = v := by
                rw [lowerV_prim hTp hv2]
                cases hv2 <;> simp_all [isSignedTy, unsignedOf, isPrimTy]
              rw [hu]
              exact .prim (prim_of_kind hTp hk)
            · exact (lower_ty hdm (codes_code _ _) hv2 hd).1
            · revert hfn; simp [hft]
            · simp [hw] at hwr
            · simp [smTyOk, hsk] at hsm
            · exact (lower_tup hdm (codes_code _ _) hv2 htu).1
            · simp [convEq_conv hcv] at hcf
          rcases ctxD_cases L R y0 T with he | ⟨s, Us, rfl, hdk, htp, he⟩ |
            ⟨Ts, ks, rfl, hks, he⟩
          · rw [he] at hyk
            unfold ctxOf at hyk
            split at hyk
            · next hs =>
              cases hyk
              cases hv2 <;> simp [isSignedTy] at hs
              subst hs
              rename_i hbits
              refine ⟨.bv hbits, _, .prim rfl, fun _ _ => ?_⟩
              simp only [feval, hlv, lowerV]
            · next hs =>
              cases hyk
              refine ⟨has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk)),
                lowerV (L.sig R).ctors v, ?_, fun _ _ => by simp only [feval, hlv]⟩
              cases hcf : isConvTy T
              · exact vk_of_vr (varKindOfTy_plain hcf) (hvr (by simpa using hs) hcf)
              · cases hv2 <;> simp [isConvTy] at hcf
                · exact ⟨_, rfl, rfl⟩
                · exact ⟨rfl, rfl⟩
          · rw [he] at hyk
            cases hyk
            rcases Bool.or_eq_true_iff.mp hdk with hdk | hfn
            swap
            · -- a variable of a sort with fields of function values
              obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
              rw [hv1] at hv1'
              cases hv1'
              exact ⟨has_fnSort hψ hfn htp hv2 hF, lowerV (L.sig R).ctors v,
                vk_of_vr rfl (hvr rfl rfl),
                fun _ _ => by simp only [feval, hlv]⟩
            simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
            obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
            have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
                s ∈ L.dataSorts R → (L.sig R).kinds c =
                  some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
                    fieldKindOf) := by
              intro c s fs hc hs
              have := hκc _ (lookup_ctor_mem hc).1
              simp [hs, Option.isSome_iff_exists] at this
              obtain ⟨c', hc'⟩ := this
              exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
            have hd := has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hv2
              ⟨by simpa using hsS, tysEqB_eq htp⟩
            exact ⟨hd, lowerV (L.sig R).ctors v, vk_of_vr rfl (hvr rfl rfl),
              fun _ _ => by simp only [feval, hlv]⟩
          · -- a variable of a type of tuples, of the kinds of its components
            rw [he] at hyk
            cases hyk
            obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
              (T := .TupleType Ts) hv2 (by simp only [compKind, hks]; rfl) (hvr rfl rfl)
            exact ⟨hh, lowerV (L.sig R).ctors v, hvk, fun _ _ => by simp only [feval, hlv]⟩
      · cases hx'
    have hUnG : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ fuel vs r,
        unintEvalAt O R.program fuel f θ vs = .Ok r →
        ∃ w j B, CodeTy O R L g w ∧ (codes O R.program) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, appGraph O R L (codes O R.program) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f c0 g θ hc hg hθ fuel vs r hr
      have hm := Inox.Lowered.mem_of_lookup hc
      obtain ⟨⟨f', tps, T, hfd, htp0, htpθ⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
      have hfm := List.mem_of_find?_eq_some hfd
      have hff : f' = f := by simpa using List.find?_some hfd
      subst hff
      -- the type of `f'` at `θ`, which applications of its function values have
      have hlen : tps.length = θ.length ∧ L.xTy R f' = some (plainTy (tyAt (tps.zip θ) T)) := by
        rcases hθs : L.θs.lookup f' with _ | θ'
        · rw [hθs, Option.getD_none] at hθ
          subst hθ
          obtain rfl := htp0 hθs
          exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
        · rw [hθs, Option.getD_some] at hθ
          subst hθ
          obtain ⟨hl, hnf⟩ := htpθ θ' hθs
          refine ⟨hl.symm, ?_⟩
          cases tps with
          | nil =>
            rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]
          | cons a as =>
            have hfv : R.fvTy f' = none := by simp [InputRead.fvTy, hvn, hfd]
            simp [Link.xTy, hfv, hnf, Link.unintAtTy, hθs, hfd]
      unfold unintEvalAt at hr
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hr
      simp only [hpos, if_false, InputRead.program] at hr
      split at hr
      · next f0 tps0 ps b hl =>
        obtain ⟨hmi, ps', b', hi⟩ := lookup_interpretation_mem hl
        simp only [Interpretation.Interpretation.injEq] at hi
        obtain ⟨h1, h2, rfl, rfl⟩ := hi
        subst f0 tps0
        split at hr
        · next bs hbs =>
          have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
          have htps : R.unintTparams f' = tps := by simp [InputRead.unintTparams, hfd]
          have hw : interpAt R f' θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
            simp only [interpAt, hl, hty, htps]
          have hft := hit.2 f' tps T hfm θ ps b hmi hlen.1
          refine ⟨interpAt R f' θ, vcode (interpAt R f' θ), _, ?_, codes_eq _ _ _,
            rfl, ?_, ?_⟩
          · obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
            rw [hlen.2] at hxT
            rw [hw]
            exact ⟨_, hgT.trans hxT.symm, funTyped_plain hO hft⟩
          · rw [hw, fapply_interp hpos hbs]; exact hr
          · have hT : L.appTy R c0 = none := appTy_none hψc hψrc
            obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
              rcases h' : L.υ.find? (·.2 == c0) with _ | q
              · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
              · exact ⟨q, h'⟩
            have hq1 : q = (f', c0) := by
              have hqm := List.mem_of_find?_eq_some hq
              have hqe : q.2 = c0 := by simpa using List.find?_some hq
              exact eq_of_nodup_map hU.1 hqm hm hqe
            subst hq1
            exact ⟨_, by simp only [appGraph, hT, hq, hθ]; rfl, rfl⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    have hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs r,
        unintEval O R.program fuel f vs = .Ok r →
        ∃ w j B, CodeTy O R L g w ∧ (codes O R.program) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, appGraph O R L (codes O R.program) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hθ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hUnG f c0 g0 [] hc hg (by rw [hθ]; rfl) fuel vs r (by
          rw [unintEval_at]; exact hr)
      · cases h
    have hUnT : ∀ f θ c g, (L.sig R).unintsT f = some (θ, c, g) → ∀ fuel vs r,
        unintEvalAt O R.program fuel f θ vs = .Ok r →
        ∃ w j B, CodeTy O R L g w ∧ (codes O R.program) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, appGraph O R L (codes O R.program) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f θ c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 θ0 hc hg hθ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hUnG f c0 g0 θ0 hc hg (by rw [hθ]; rfl) fuel vs r hr
      · cases h
    have hfacts' : ∀ n : Int, ∀ f ∈ R.facts, f.Holds O R.program n (Env.Env [] bs) := by
      intro n f hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · cases hpf
        · next hft =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          refine ⟨v, hv1, ?_⟩
          cases hsk : smKind L.τ (L.elemData R) T with
          | some _ => exact typed_of_sm (τ := L.τ) (ds := L.elemData R) hv2 (by simp [hsk])
          | none => exact typed_of_not_fun' hv2 (hpd p.1 T hT (by simpa using hft) hsk)
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · next hpT =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun hv2 (by simp [hpT]))⟩
        · cases hpf
    -- the constraints of the input after their steps hold too, which the query may assume
    have hFin : ∀ e ∈ R.final, ∃ N : Int, ∀ m, N ≤ m →
        feval noGraph O R.program m (.Env [] bs) e = .Ok (.BoolV true) := by
      intro e he
      obtain ⟨e0, he0, hfe⟩ := List.mem_map.mp he
      obtain ⟨n1, hn1⟩ := hsol e0 he0
      obtain ⟨_, hm, hx1⟩ := finalOf_refines hO R e0 n1 _ _ (hfacts' n1) hn1
      rw [Inox.Closures.ext_bool hx1, hfe] at hm
      exact ⟨n1, fun m hm' => (Inox.FMono.feval_mono_all hm' e _).ok
        ((Inox.FMono.feval_none hO _ _ _).trans hm)⟩
    have hRCw : RefCtors R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) L.μ := by
      have ht := htyped
      simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨hrc, -⟩ := ht
      rw [hLc, hLrefs, hLμ] at hrc
      exact refCtors_of hrc
    -- the variables of the query that witness parameters of sorts have witnesses
    have hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW := by
      intro y hy
      simp only [adtWitOk, List.any_eq_true] at hy
      obtain ⟨q, hq, hqy⟩ := hy
      split at hqy
      · next ps body =>
        obtain ⟨N, hN⟩ := hFin _ hq
        obtain ⟨b, hb, hv⟩ := not_ok (hN (max N 0) (le_max_left _ _))
        cases b with
        | true => cases hv
        | false =>
          obtain ⟨hp, -⟩ := witness_spec (le_max_right N 0) (forall_false hb)
          simp only [List.any_eq_true, beq_iff_eq] at hqy
          obtain ⟨⟨y', T⟩, hm, rfl⟩ := hqy
          obtain ⟨v, hv⟩ := named_of_keys hO L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
          refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
          · exact List.mem_flatMap.mpr ⟨_, hq, by simp [topEx]⟩
          · simp only [witsC, wits, List.mem_append]
            exact .inl hv
      · simp at hqy
    have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O L.ω _ e
    have hnd' := of_decide_eq_true hnd
    have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hnd'
    have hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO L.ω _ e p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw⟩
    have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
      intro y hy
      cases hA : AW.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.wkeys R).map Prod.fst :=
          hAWsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    have hvs' : List.Forall₂ (HasV (dataOf r))
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map g)
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
      refine forall₂_map g fun p hp => ?_
      have hc := hvars p hp
      split at hc
      · next x hpre =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hT, _⟩ := hc
        split at hT
        · next T' hx =>
          obtain ⟨v, _, hv, hgv⟩ := hg x T' p.1 hx hpre
          rw [hgv]
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
          rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
          · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
            simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
            have hv := typed_of_not_fun hv hpT
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
              lowerV_prim (primEq_prim hT) hv]
            exact hasV_query hT hv
          · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
            have hv := typed_of_not_fun' hv (hpd x T' hx (not_fun_of_field hT)
              (by cases T' <;> first | rfl | simp [fieldTyOk] at hT))
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT), lowerIn_none hw]
            exact (lower_ty (C := (codes O R.program)) hdm (codes_code _ _) hv hT).2
          · simp only [hft, ↓reduceIte]
            obtain ⟨y, T⟩ := p
            cases T <;> simp at hT
            simp [HasV]
          · split at hT
            · next c s hw hT2 =>
              cases T' <;> simp [wrapTy] at hw
              next a =>
              have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
              simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
              cases typed_of_not_fun hv hpT with
              | tparam _ i =>
                rw [lowerQ_none rfl]
                simp only [lowerIn, wrapTy, hw]
                rw [hT2]
                exact wrapOk_hasV hT i
            · cases hT
          · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
              simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
            have hnf : isFunTy T' = false := by revert hsk; cases T' <;> simp [smKind, isFunTy]
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            exact sm_hasV (foData_of_source hsrc)
              (fun s hs x hx => (lower_ty (C := (codes O R.program)) hdm (codes_code _ _) hx
                (elemData_spec hs).2.2).2) hT (typed_of_sm hv hsk)
          · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
            rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
            exact (lower_tup (C := codes O R.program) hdm (codes_code _ _)
              (typed_of_not_fun' hv (tup_of_tupTyOk hT)) hT).2
          · have hcT := convEq_conv hT
            have hnf : isFunTy T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunTy]
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
              lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
            exact conv_hasV (C := codes O R.program) hdm (codes_code _ _)
              (typed_of_not_fun' hv (by simp [hcT])) hT
        · cases hT
      · next hpre =>
        obtain ⟨y, T⟩ := p
        simp only at hc hpre ⊢
        simp only [g, hpre]
        cases hA : AW.lookup y with
        | some v =>
          obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
          rw [lookup_nodup hnd' hT'] at hc
          exact (awit_vh (C := codes O R.program) hO hdm hRCw (codes_code _ _) hw hc).2.1
        | none =>
          cases hK : (L.wkeys R).lookup y with
          | none =>
            rw [hK] at hc
            simp only [hA, hK]
            (try simp only at hc)
            split at hc
            · next hΓ =>
              have hT : T = .IntegerType := by revert hc; cases T <;> simp
              subst hT
              (try simp only [hΓ])
              simp [HasV]
            · next hΓ =>
              have hT : T = .BooleanType := by revert hc; cases T <;> simp
              subst hT
              (try split)
              all_goals first | (exfalso; exact hΓ ‹_›) | simp [HasV]
          | some T' =>
            rw [hK] at hc
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
            rcases hc with hc | ⟨-, hok⟩
            · obtain ⟨rfl, hT | hT⟩ := witTyEq_eq hc <;> subst hT <;> simp [HasV]
            · obtain ⟨v, hv⟩ := hAWadt y hok
              obtain ⟨b, hb, -⟩ := lookup_of_mem hv
              simp only [hA] at hb
              cases hb
    -- the values of the variables of the query are of their types in the program of Logos
    have hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
        FunPlain O R T v) ∧
          g y = if isFunTy T then .IntV (vcode v)
            else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
      exact ⟨v, hv1, hv2, by simp only [g, hy, hx, hv1]⟩
    have hvsT' : List.Forall₂
        (fun v T => O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map g)
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
      have ht := htyped
      simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨hrc, hwr⟩ := ht
      rw [hLc, hLrefs, hLμ] at hrc
      rw [hLτ, hLrefs] at hwr
      have hRC := refCtors_of hrc
      clear hrc
      refine forall₂_mapP g fun p hp => ?_
      have hc := hvars p hp
      split at hc
      · next x hpre =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hT, _⟩ := hc
        split at hT
        · next T' hx =>
          obtain ⟨v, _, hv, hgv⟩ := hg2 x T' p.1 hx hpre
          rw [hgv]
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
          rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
          · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
            simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
            have hv := typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
              lowerV_prim (primEq_prim hT) hv]
            exact prim_has_type hO hT hv
          · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
            have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
            rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT), lowerIn_none hw]
            rcases hv with ⟨-, ht, -⟩ | hf
            · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
                (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
              rw [hLrefs]
              exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hdm hRC
                (sizeOf v + 1) v (by omega) (sizeOf (env_types (Env.Env [] [])) + sizeOf T' + 1)
                T' p.2 (.Env [] []) (.Env [] []) (by omega) ht
                (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hT)
            · cases T' <;> simp [FunPlain] at hf <;> simp [fieldTyOk] at hT
          · simp only [hft, ↓reduceIte]
            obtain ⟨y, T⟩ := p
            cases T <;> simp at hT
            rw [hO.has_type]
          · split at hT
            · next c s hw hT2 =>
              cases T' <;> simp [wrapTy] at hw
              next a =>
              have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
              simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
              cases typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT with
              | tparam _ i =>
                rw [lowerQ_none rfl]
                simp only [lowerIn, wrapTy, hw]
                rw [hT2]
                show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
                  (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
                rw [hLrefs]
                exact wrap_has_type hO hT (List.all_eq_true.mpr (hwr (a, c)
                  (Inox.Lowered.mem_of_lookup hw))) i _
            · cases hT
          · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
              simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
            have hnf : isFunTy T' = false := by revert hsk; cases T' <;> simp [smKind, isFunTy]
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            rcases hv with ⟨ho, ht, -⟩ | hf
            · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
                (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
              have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
                  (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq := by
                unfold linkProgram; rw [hLrefs]
              rw [hLrefs]
              refine sm_has_type hO (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hDH
                (E := (L.sig R).eqSorts) ?_
                (fun h => hP ▸ Inox.Lowered.vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h)
                (fun s hs => (elemData_spec hs).2.1) hT ho ht
              intro s hs x hx htx
              exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hdm hRC
                (sizeOf x + 1) x (by omega)
                (sizeOf (env_types (Env.Env [] [])) + sizeOf (Ty.ADTType s []) + 1)
                (.ADTType s []) _ (.Env [] []) (.Env [] []) (by omega) htx
                (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]
                    exact (elemData_spec hs).2.2)
            · revert hsk hf; cases T' <;> simp [smKind, FunPlain]
          · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
            rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
            rcases hv with ⟨ho, ht, -⟩ | hf
            · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
                (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
              rw [hLrefs]
              exact lower_tup_typed hO hdm hRC ho ht hT
            · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup hT
              simp [FunPlain] at hf
          · have hcT := convEq_conv hT
            have hnf : isFunTy T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunTy]
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
              lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
            rcases hv with ⟨ho, -, -⟩ | hf
            · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
                (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
              rw [hLrefs]
              exact conv_typed hO hdm hRC ho hT
            · revert hcT hf; cases T' <;> simp [isConvTy, FunPlain]
        · cases hT
      · next hpre =>
        obtain ⟨y, T⟩ := p
        simp only at hc hpre ⊢
        simp only [g, hpre]
        cases hA : AW.lookup y with
        | some v =>
          obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
          rw [lookup_nodup hnd' hT'] at hc
          obtain ⟨-, -, hft⟩ := awit_vh (C := codes O R.program) hO hdm hRCw (codes_code _ _) hw hc
          obtain ⟨E, ht⟩ := awit_has hO hw
          show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
          rw [hLrefs]
          exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hdm hRC
            (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1)
            T' T E (.Env [] []) (by omega) ht
            (by rw [resolve_awit hO _ hw]; exact hft)
        | none =>
          cases hK : (L.wkeys R).lookup y with
          | none =>
            rw [hK] at hc
            simp only [hA, hK]
            (try simp only at hc)
            split at hc
            · next hΓ =>
              have hT : T = .IntegerType := by revert hc; cases T <;> simp
              subst hT
              (try simp only [hΓ])
              rw [hO.has_type]
            · next hΓ =>
              have hT : T = .BooleanType := by revert hc; cases T <;> simp
              subst hT
              (try split)
              all_goals first | (exfalso; exact hΓ ‹_›) | rw [hO.has_type]
          | some T' =>
            rw [hK] at hc
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
            rcases hc with hc | ⟨-, hok⟩
            · obtain ⟨rfl, hT | hT⟩ := witTyEq_eq hc <;> subst hT <;> rw [hO.has_type]
            · obtain ⟨v, hv⟩ := hAWadt y hok
              obtain ⟨b, hb, -⟩ := lookup_of_mem hv
              simp only [hA] at hb
              cases hb
    have hbodies : FreeBodies (appGraph O R L (codes O R.program)) (dataOf r) (sigsR r)
        (freeSigs r) (freeBodies R r L0) := by
      refine ⟨by simp [freeBodies], fun p hp => ?_⟩
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      have hF := foData_of_check hsrc'.1.1.1.1
      have hD := dataOk_of_check hsrc'.1.1.1.1
      by_cases ha : ((L.sig R).apps p.1.name).isSome = true
      · -- a function that applications of function values call
        right
        obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.mp ha
        have hk' : (L.appTy R p.1.name).bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
            (ks, ((L.resCode p.1.name).map LK.code).getD k)) = some (ks, k) := hk
        obtain ⟨T, hT, _⟩ := Option.bind_eq_some_iff.mp hk'
        have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
        rw [sigsR, List.map_append] at hnd
        rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩
        · obtain ⟨Ts, U, hxT, hgT, -, -, -, -, hSD, s, hs, hsn, hsr, hsc, Ts', hsp, hTs'⟩ :=
            appCheck_spec (hψ _ (List.mem_of_find?_eq_some hf))
          simp only at hgT hsn hsr hsc
          have hps : p.1 = s :=
            eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
          have hr : resOk (dataOf r) L.μ L.τ U s.ret = true ∨
              (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType := by
            cases hrc : L.resCode p.1.name with
            | none => exact .inl (hsr hrc)
            | some g0 =>
              refine .inr ⟨?_, hsc g0 hrc⟩
              have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
              obtain ⟨Ts0, Ts1, U1, hxT', -⟩ :=
                rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
              rw [hxT] at hxT'
              simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
              exact ⟨Ts1, U1, hxT'.2⟩
          rw [hps] at hgT ⊢
          exact appGraph_ty hD hgT hSD hsp hTs' hdm hr
        · obtain ⟨Ts0, Ts1, U1, -, hgT, -, -, -, -, -, -, -, hSD, s, hs, hsn, hsr, Ts', hsp,
            hTs'⟩ :=
            rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
          have hps : p.1 = s :=
            eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
          rw [hps] at hgT ⊢
          exact appGraph_ty hD hgT hSD hsp hTs' hdm (.inl hsr)
      by_cases hu : L.υ.any (·.2 == p.1.name) = true
      · -- a function of no parameters that gives the code of an interpretation
        right
        obtain ⟨⟨f, c⟩, hm, hc⟩ := List.any_eq_true.mp hu
        simp only [beq_iff_eq] at hc
        subst hc
        obtain ⟨-, -, -, -, -, hψc, hψrc, s, hs, hsn, hsp, hsr⟩ := hU.2 _ _ hm
        have hps : p.1 = s := by
          have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
          rw [sigsR, List.map_append] at hnd
          exact eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
        have hT : L.appTy R p.1.name = none := appTy_none hψc hψrc
        obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == p.1.name) = some q := by
          rcases h' : L.υ.find? (·.2 == p.1.name) with _ | q
          · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
          · exact ⟨q, h'⟩
        refine ⟨_, by simp only [appGraph, hT, hq]; rfl, fun vs v _ hv => ?_⟩
        cases hv
        rw [hps, hsr]
        exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
      by_cases hmg : L.mg.any (fun m => m.2.1 == p.1.name || m.2.2 == p.1.name) = true
      · -- a free function that a function that merges maps calls
        right
        obtain ⟨⟨g, h, c⟩, hm, hc⟩ := List.any_eq_true.mp hmg
        obtain ⟨-, ⟨-, -, -, -, k, -, -, -, -, -, -, -, hw, -, sh, hsh, hshn, B, hshp, hshr⟩,
          ⟨sc, hsc, hscn, hscp, hscr⟩, -, hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
        have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
        rw [sigsR, List.map_append] at hnd
        simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with hc | hc
        · have hps : p.1 = sh :=
            eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsh
              (hshn.trans hc).symm
          rw [hps]
          exact Inox.MergeFn.mergeG_ty hD hw
            (by rw [hshn]; exact merge_graphH (m := (g, h, c)) hm hTh fun q hq => (hυm q hq).1)
            hshp hshr
        · have hps : p.1 = sc :=
            eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsc
              (hscn.trans hc).symm
          rw [hps]
          have hGc := merge_graphC (O := O) (C := (codes O R.program)) (m := (g, h, c)) hm hTc
            (fun q hq => (hυm q hq).2) hmc
          refine ⟨_, (by rw [hscn]; exact hGc), fun vs v _ hv => ?_⟩
          cases hv
          rw [hscr]
          exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
      by_cases hcs : L.cs.any (·.1 == p.1.name) = true
      · -- a free function that constant maps are lowered to calls of
        right
        obtain ⟨⟨g0, K, V⟩, hc0⟩ : ∃ c0, L.cs.find? (·.1 == p.1.name) = some c0 := by
          rcases h' : L.cs.find? (·.1 == p.1.name) with _ | c0
          · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hcs
            exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
          · exact ⟨c0, h'⟩
        have hm0 := List.mem_of_find?_eq_some hc0
        have he0 : g0 = p.1.name := by simpa using List.find?_some hc0
        obtain ⟨⟨s, hs, hsn, hsp, hsr⟩, hk, hT, hυc, hmc, -, -⟩ := constCheck_spec (hcsc _ hm0)
        have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
        rw [sigsR, List.map_append] at hnd
        have hps : p.1 = s :=
          eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
            (hsn.trans he0).symm
        rw [← he0] at hc0
        rw [hps]
        refine ⟨_, by rw [hsn]; exact const_graph hc0 hT hυc hmc, ?_⟩
        rw [hsp, hsr]
        intro vs v hvs hv
        match vs, hvs with
        | [v0], .cons h0 .nil =>
          simp only [Inox.Lowered.constG] at hv
          cases hv
          have hfr := fragTy_of_kind hF hk
          refine ⟨⟨rfl, rfl, hfr.1, hfr.2.1, hfr.2.2, h0, by simp [HasEs]⟩,
            fun vs' v' hvs' heq hv' => ?_⟩
          match vs', hvs' with
          | [v1], .cons _ .nil =>
            simp only [Inox.Lowered.constG] at hv'
            cases hv'
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
            simp only [trV, trEs, heq]
      left
      refine ⟨?_, ?_⟩
      · by_contra hne
        rcases hGsome _ hne with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨c, hc, he⟩
        · obtain ⟨Ts, U, -, hgT, -⟩ := appCheck_spec (hψ _ hx)
          apply ha
          show ((L.appTy R p.1.name).bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
            (ks, ((L.resCode p.1.name).map LK.code).getD k))).isSome = true
          rw [hgT]
          rfl
        · obtain ⟨-, Ts, U, -, hgT, -⟩ := rappCheck_spec (hψr _ hx)
          apply ha
          show ((L.appTy R p.1.name).bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
            (ks, ((L.resCode p.1.name).map LK.code).getD k))).isSome = true
          rw [hgT]
          rfl
        · exact hu (List.any_eq_true.mpr ⟨_, hf', by simp⟩)
        · obtain ⟨m, hm, he⟩ := hf'
          exact hmg (List.any_eq_true.mpr ⟨m, hm, by rcases he with he | he <;> simp [he]⟩)
        · exact hcs (List.any_eq_true.mpr ⟨c, hc, by simp [he]⟩)
      · have h := hfree p hp
        simp only [ha, hu, hmg, hcs, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
        rw [kind_spec hk]
        exact infer_sound hD hF _ _ _ k (h.2.trans hk)
    have hRr : RrOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) := by
      unfold resultRefsOf
      rw [hLrr]
      exact rrOk_link hO hit hυ hψ hC.ctorInj
    -- the refinements of the results of the applications of the results of the applications of
    -- the curried variables
    have hRa : RaOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) := by
      unfold appRefsOf
      rw [hLar]
      refine raOk_link (bs0 := R.bindsOf vs) hO hC.ctorInj ?_ ?_
      · -- an integer variable of the input has its value in the query
        intro o z hzo hoT
        have hc := hρ (o, z) (Inox.Lowered.mem_of_lookup hzo)
        have hsk : smKind L.τ (L.elemData R) .IntegerType = none := rfl
        have hw : wrapTy L.τ .IntegerType = none := rfl
        obtain ⟨y, k, hyk⟩ : ∃ y k, L.ctxD R z .IntegerType = (y, k) := ⟨_, _, rfl⟩
        have hctx : L.ctx R o = some (y, k) := by
          simp [Link.ctx, hzo, hoT, isFunTy, hsk, hw, hyk]
        have hyv : ctxVar y = some z := by
          rw [show y = (L.ctxD R z .IntegerType).1 by rw [hyk]]; exact ctxVar_ctxD L R z _
        simp only [hctx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        obtain ⟨v, hv1, hv2, hgv⟩ := hg o _ z hoT hpre
        have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
        simp only [isFunTy, Bool.false_eq_true, ↓reduceIte] at hgv
        rw [lowerQ_none hsk, lowerIn_none hw] at hgv
        rw [bindsOf_eq hbs]
        rcases hv2 with ⟨hv2, -⟩ | hv2
        · cases hv2 with
          | int i =>
            refine ⟨i, ?_, hv1⟩
            show lookup_var bs' z = _
            rw [hl, hgv]
            rfl
        · simp [FunPlain] at hv2
      intro x z g1 T' hzx hg1 hfT hvT hfun hfn
      have hctx : L.ctx R x = some (.Variable z, .code g1) := by
        simp [Link.ctx, hzx, hvT, hfun, hg1]
      have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hzx)
      simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, -, hgv⟩ := hg x _ z hvT hpre
      simp only [hfun, ↓reduceIte] at hgv
      have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨v', hv1', hv2'⟩ := bind_lookup_typed
        (Q := fun v T => (OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
            FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by simpa using hvsT) x (R.tyOf x (plainTy T'))
        (by rw [lookup_map_snd, hvT]; rfl)
      rw [hv1] at hv1'
      cases hv1'
      have htT : R.tyOf x (plainTy T') = T' := by simp [InputRead.tyOf, hfT]
      rw [htT] at hv2'
      refine ⟨v, ?_, hv2'.resolve_left fun h => by simp [hfn] at h⟩
      show lookup_var bs' z = _
      rw [hl, hgv]
    have hsrc' := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc'
    refine ⟨bs', hbs', hl', hvs', hvsT', hRa, ?_,
      freeOk_of_bodiesR _ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) hsrc'.1.1.1.2 hbodies
        (freeSigs_app (by rw [Inox.termSteps_fns hr]))
        (freeSigs_fail (by rw [Inox.termSteps_fns hr])) (freeSigs_ord (by rw [Inox.termSteps_fns hr])), hRr⟩
    intro q' hq'
    have hq1 := hq q' hq'
    simp only [Bool.or_eq_true, List.any_eq_true] at hq1
    rcases hq1 with hlit | ⟨q, hqf, hqq⟩
    · -- an expression that the solver assumed of its own
      have hlv : ∀ y, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == y) = true →
          L.pre y = none → (L.wkeys R).lookup y = none →
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches some .BooleanType) = true →
          lookup_var (env_vars (Env.Env [] bs')) y =
            .Ok (.BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)) := by
        intro y hy hpre hnw hyb
        have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
          revert hyb
          cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
        have hl := hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)
        simp only [g, hpre, hAWnone y hnw, hnw, hyb] at hl
        simp only [env_vars, hl]
      unfold litOk at hlit
      split at hlit
      · exact ⟨0, by simp only [feval]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨⟨hpre, hnw⟩, hy⟩, hn⟩, hyb⟩ := hlit
        exact ⟨0, by simp only [feval, hlv y hy hpre hnw hyb, hn, Bool.not_false]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨hpre, hnw⟩, hy⟩, hyb⟩ := hlit
        have hn : negated (queryOf r.tuples (appIds r) r.query) y = true :=
          List.any_eq_true.mpr ⟨_, hq', by simp⟩
        exact ⟨0, by
          simp only [feval, feval_bool, hlv y hy hpre hnw hyb, hn, Bool.not_true, Bool.not_false]⟩
      · cases hlit
    obtain ⟨q0, hq0, hfq⟩ := List.mem_map.mp hqf
    obtain ⟨n, hn0⟩ := hsol q0 hq0
    obtain ⟨_, hn, hx⟩ := finalOf_refines hO R q0 n _ _ (hfacts' n) hn0
    rw [Inox.Closures.ext_bool hx, hfq] at hn
    obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hbs hvsI)
    obtain ⟨Nf, hNf⟩ := fuel_all _ hFin
    have hNt : ∀ e ∈ typings R ++ R.final, ∀ m, max Nt0 Nf ≤ m →
        feval noGraph O R.program m (.Env [] bs) e = .Ok (.BoolV true) := by
      intro e he m hm
      rcases List.mem_append.mp he with he | he
      · exact hNt0 e he m ((le_max_left _ _).trans hm)
      · exact hNf e he m ((le_max_right _ _).trans hm)
    have hqN := (Inox.FMono.feval_mono_all ((le_max_left n (max Nt0 Nf)).trans (le_max_left _ 0))
      q _).ok ((Inox.FMono.feval_none hO _ _ _).trans hn)
    -- the witnesses are the values of the variables of the query that witness them
    have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC O R.program L.ω (Env.Env [] bs) e,
        WitL (L.sig R).ctors (codes O R.program) (Env.Env [] bs') p := by
      intro e he p hp
      have hpA : p ∈ AW := List.mem_flatMap.mpr ⟨e, he, hp⟩
      obtain ⟨T, hT, hwv⟩ := hAWty p hpA
      have hk := hwk _ hT
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hk
      obtain ⟨hpre, y1, hy1, hy⟩ := hk
      have hl := hl' p.1 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [g, hpre, lookup_nodup hAWnd hpA] at hl
      obtain ⟨y, Tq⟩ := y1
      simp only at hy
      subst hy
      have hc := hvars _ hy1
      simp only [hpre, lookup_nodup hnd' hT] at hc
      exact ⟨_, by simpa only [env_vars] using hl,
        (awit_vh (C := codes O R.program) hO hdm hRCw (codes_code _ _) hwv hc).1⟩
    -- the refinements of results of calls that the lowering assumes hold, and the functions
    -- whose bodies assume none are lowered without them
    have hRef : ∀ f xs y pred, (L.sig R).urefs.lookup f = some (xs, y, pred) → ∀ c g ks k,
        (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
          feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
            .Ok (.BoolV true) := by
      intro f xs y pred hr
      rw [show (L.sig R).urefs = L.ur from rfl] at hr
      rcases hLur with h0 | h0
      · rw [h0] at hr; cases hr
      · rw [h0] at hr
        exact ref_holds hO hit hυ hψ f xs y pred hr
    have hBase : (L.sig R).urefs ≠ [] →
        BaseSound (appGraph O R L (codes O R.program)) O R.program (linkProgram R r L0)
          (codes O R.program) (CodeTy O R L)
          (L.sig R) := fun _ =>
      base_sound hO hFb hC (fun f g ks k h => hGf f g ks k (rfuns_funs h).1) hApp hUn hUnT hInl
    have hMerge : Inox.Lowered.MapsOk (appGraph O R L (codes O R.program)) O
        (linkProgram R r L0) (L.sig R) := by
      refine ⟨fun g h => ?_, fun g h => ?_⟩
      swap
      · -- a free function that constant maps are lowered to calls of
        obtain ⟨c0, hc0⟩ : ∃ c0, L.cs.find? (·.1 == g) = some c0 := by
          rcases h' : L.cs.find? (·.1 == g) with _ | c0
          · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
            exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
          · exact ⟨c0, h'⟩
        have he0 : c0.1 = g := by simpa using List.find?_some hc0
        obtain ⟨-, -, hT, hυc, hmc, -, -⟩ := constCheck_spec (g := c0.1) (K := c0.2.1)
          (V := c0.2.2) (hcsc _ (List.mem_of_find?_eq_some hc0))
        rw [he0] at hT hυc hmc
        exact Inox.Lowered.constOk_graph (const_graph hc0 hT hυc hmc)
      simp only [Link.sig, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨⟨g', hh, c⟩, hm, hg⟩ := h
      simp only at hg
      subst hg
      obtain ⟨⟨e, he, hen⟩, ⟨p1, p2, p3, x, k, hfun, hx1, hx2, hx3, h12, h13, h23, -, hcs, -⟩, -, -,
        hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
      have hne := hC.noEq
      rw [hLp0] at hne ⊢
      exact Inox.MergeFn.merge_ok hO hne hfun (hen ▸ hGe e he)
        (merge_graphH (m := (g', hh, c)) hm hTh fun q hq => (hυm q hq).1)
        (merge_graphC (m := (g', hh, c)) hm hTc (fun q hq => (hυm q hq).2) hmc) rfl
        hx1 hx2 hx3 h12 h13 h23
        (fun env w hw => by
          unfold linkProgram programWithR at hw
          exact Inox.MergeFn.keyV_of_has_type hO hcs env w hw)
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at hqq
    rcases hqq with hqq | ⟨hNR, hqq⟩
    · obtain ⟨B', hB'⟩ := holds_sound hO hF hC hGf hApp hUn hUnT hInl
        hRef hMerge hBase rfl (Pc := R.sorted) ⟨rfl, rfl⟩ hUp rfl hEnv hW
            1000 q q'
        (max (max n (max Nt0 Nf)) 0)
        (le_max_right _ _) (fun e he => hNt e he _ ((le_max_right n (max Nt0 Nf)).trans (le_max_left _ 0)))
        hqq hqN
      exact ⟨_, hB' _ (Int.le_refl _)⟩
    · -- the skolems of the quantifiers of the input that hold are integers
      have hSk : ∀ y T, (skolemVars L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).lookup y = some T →
          (uwitKind T).isSome = true → ∃ v, lookup_var (env_vars (Env.Env [] bs')) y = .Ok v ∧
            UWitV O (linkProgram R r L0) v T := by
        intro y T hy _
        obtain ⟨hm, hpT⟩ := List.mem_filter.mp (Inox.Lowered.mem_of_lookup hy)
        simp only [Bool.and_eq_true] at hpT
        have hT : T = .IntegerType := by revert hpT; cases T <;> simp
        subst hT
        have ht := forall₂_mapP_mem g hvsT' _ hm
        simp only at ht
        refine ⟨g y, by simpa only [env_vars] using hl' y (List.mem_map.mpr ⟨_, hm, rfl⟩), .inl ?_⟩
        rw [hO.has_type] at ht
        revert ht
        cases g y <;> simp [WitV]
      obtain ⟨B', hB'⟩ := lets_sound hO hF hC hGf hApp hUn hUnT hInl hRef hMerge hBase rfl hNR hUp
        hSk 1000 _ [] [] _ q q' (max (max n (max Nt0 Nf)) 0) (le_max_right _ _) rfl hEnv (by simp)
        (by simp) hqq hqN
      exact ⟨_, hB' _ (Int.le_refl _)⟩
  obtain ⟨bs0, hbs0, hl0, hvs0, hvsT0, hRa0, hsol0, hFree, hRr⟩ := key fun _ => 0
  -- the sets of refined integers of the input are sets whose members satisfy their predicates
  have hSetOk : SetBsOk bs0 (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0) := by
    intro q y e hm
    obtain ⟨x, hp, hpre, hΓ⟩ := setQs_spec hm
    obtain ⟨hqm, hxy, hsh, hpv, hxT⟩ := setPredsOf_spec hp
    have hpre' : L.pre q = some x := by
      simp only [Link.pre] at hpre ⊢; rw [← hLρ]; exact hpre
    have hqv : q ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(q, _), Inox.Lowered.mem_of_lookup hΓ, rfl⟩
    rw [hl0 q hqv]
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x _ hxT
    rcases hv2 with ⟨hof, -⟩ | hfp
    · cases hof with
      | @set _ A' xs hall =>
        have hints : ∀ w ∈ xs, ∃ a, w = .IntV a := fun w hw => by
          cases hall w hw with
          | int a => exact ⟨a, rfl⟩
        refine ⟨xs, ?_, fun w hw => ?_⟩
        · have hid : ∀ w ∈ xs, lowE (L.sig R).ctors EK.prim w = w := fun w hw => by
            obtain ⟨a, rfl⟩ := hints w hw; rfl
          simp only [gS, hpre', hxT, hv1, isFunTy, Bool.false_eq_true, ite_false, lowerQ, smKind,
            ekOf, Option.map_some, lowTy, List.map_congr_left hid, List.map_id_fun, id_eq,
            List.map_id']
        · obtain ⟨a, rfl⟩ := hints w hw
          obtain ⟨n, hn⟩ := hsol _ hqm
          exact ⟨⟨a, rfl⟩, setForall_members hO hxy hsh hpv hv1 hints hn a hw⟩
    · exact (hfp : False).elim
  refine no_solution_of_reachedTrAt (Rf := L0.refinements R) (Rr := resultRefsOf R r L0)
    (typed := true) (Ra := appRefsOf R r L0) (Ls := []) sound hO hty hAccept hr hcheck htrust hsrc
    hapart hGe hFree hRr (fun _ => sigsR_app (by rw [Inox.termSteps_fns hr])) _ (fun _ => hvsT0) (fun bs hb => by rw [hbs0] at hb; cases hb; exact hRa0)
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hb => ?_) ⟨hvs0, bs0, hbs0, hsol0⟩
  rw [hbs0] at hb
  cases hb
  refine htrustF L hlinkL bs0 (fun y hy M hwf hA i t ht => ?_) hSetOk
  -- the base clauses hold at any value of a skolem, as the link holds at it
  have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
    intro y hy
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.wkeys R).map Prod.fst :=
        (flatMap_sub fun e _ => witsC_sub O L.ω _ e).subset
          (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
      simp only at hb
      rw [hb] at hy
      cases hy
  rw [hLcx] at hy
  simp only [cxVars, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at hy
  obtain ⟨hyΓ, ⟨hpre, hnw⟩, hyI⟩ := hy
  have hyI' : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .IntegerType := by
    revert hyI
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  let sk1 : Id → Int := Function.update (fun _ => 0) y i
  obtain ⟨bs1, hbs1, hl1, hvs1, -, -, hsol1, -, -⟩ := key sk1
  have hsrc2 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc2
  have hΓv := varsFresh_of_check (foData_of_source hsrc) hsrc2.1.2
  refine base_true_of_solution hO hty hsrc hGe hFree hvs1 hbs1 hsol1
    (Inox.Fresh.wf_setConst hwf (v := .Numeral i) rfl rfl)
    ⟨fun m => (hA.1 m).of_same fun s' hs' ws => ?_, fun x T hx w hw => ?_⟩ t ht
  · rw [applyAll_setConst, eval_uconst_setConst M _ (fun ⟨h1, _⟩ =>
      hΓv.fresh (y, .IntegerType) (Inox.Lowered.mem_of_lookup hyI') s' hs' (nm_inj h1).symm)]
  · have hxm : x ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(x, T), Inox.Lowered.mem_of_lookup hx, rfl⟩
    simp only [env_vars] at hw
    rw [hl1 x hxm] at hw
    cases hw
    by_cases hxy : x = y
    · subst hxy
      rw [hyI'] at hx
      cases hx
      have hg1 : gS sk1 x = .IntV i := by
        simp only [gS, sk1, hpre, hAWnone x hnw, hnw, hyI', Function.update_self]
      rw [hg1]
      exact Inox.Fresh.eval_setConst_self M _
    · rw [eval_uconst_setConst M _ (fun ⟨h1, _⟩ => hxy (nm_inj h1))]
      have hg1 : gS sk1 x = gS (fun _ => 0) x := by
        simp only [gS, sk1, Function.update_of_ne hxy]
      rw [hg1]
      exact hA.2 x T hx _ (by simpa only [env_vars] using hl0 x hxm)

section Interps
variable (R : InputRead) (is : List Interpretation)
theorem wkeys_interps (L : Link) : L.wkeys { R with interps := is } = L.wkeys R := rfl
theorem dlc_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    dataLinkCheck { R with interps := is } L P M = dataLinkCheck R L P M := rfl
theorem refs_interps (L : Link) : L.refinements { R with interps := is } = L.refinements R := by
  simp only [Link.refinements, Link.targs]
theorem fb_interps (r : TermSteps) (L : Link) :
    freeBodies { R with interps := is } r L = freeBodies R r L := rfl
theorem lp_interps (r : TermSteps) (L : Link) :
    linkProgram { R with interps := is } r L = linkProgram R r L := by
  unfold linkProgram; rw [refs_interps, fb_interps]; rfl
theorem final_interps : InputRead.final { R with interps := is } = R.final := rfl
theorem typings_interps : typings { R with interps := is } = typings R := rfl
theorem exs_interps : Link.exs { R with interps := is } = Link.exs R := rfl
theorem app_interps (r : TermSteps) (L : Link) (x g : Id) :
    appCheck { R with interps := is } r L x g = appCheck R r L x g := rfl
theorem unints_interps (r : TermSteps) (L : Link) :
    unintsCheck { R with interps := is } r L = unintsCheck R r L := rfl
end Interps

theorem sig_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.sig { R with interps := is } = L.sig R := rfl

theorem refsOf_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refsOf { R with interps := is } = L.refsOf R := rfl

theorem rfreeOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) :
    ∀ n L, Link.rfreeOf { R with interps := is } r n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, sig_interps, fb_interps, rfreeOf_interps R is r n]

theorem withRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.withRefs { R with interps := is } r = L.withRefs R r := by
  simp only [Link.withRefs, refsOf_interps, rfreeOf_interps]

theorem ctx_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ctx { R with interps := is } = L.ctx R := rfl

theorem linkCheckAt_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : linkCheckAt { R with interps := is } r L = linkCheckAt R r L := by
  unfold linkCheckAt
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, lp_interps,
    fb_interps, final_interps, typings_interps, exs_interps, refs_interps, app_interps,
    instFields_interps, unints_interps, fieldKind_interps]
  rfl

/-- `no_input_solution`, of an input with any interpretations of its uninterpreted functions. -/
theorem no_input_solution_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hreached : reachedCheckU r (L0.refinements R) (resultRefsOf R r L0) true
      (appRefsOf R r L0) = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hit : R.InterpsTyped O) :
    ∀ vs, ¬ InputSolution O R vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_input_solution_atTr sound hO hty hAccept hr hcheck htrust hsrc hreached.1
    (fun _ _ _ _ _ => factsHoldExcept_of_all hreached.2) hlink htyped hft hit

/-- The input has no solution: where the theorem of `no_solution_of_reachedR` holds of a
certificate, with the refinements of the fields of the input, and its input is lowered to the
program and the query that Logos reads from it (`linkCheck`), no values of the variables of the
input, of their types, make all its constraints evaluate to `true` in its program, whatever
the interpretations of its uninterpreted functions. -/
theorem no_input_solution {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) true
      (appRefsOf R r L) = true)
    {sk ms : Bool} (_hR : readInput certificate sk ms = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit
  have e1 : reachedCheckU r (L.refinements { R with interps := is })
      (resultRefsOf { R with interps := is } r L) true (appRefsOf { R with interps := is } r L) =
      reachedCheckU r (L.refinements R) (resultRefsOf R r L) true (appRefsOf R r L) := by
    rw [refs_interps]
    rfl
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps]
  exact no_input_solution_at sound hO hty hAccept hr hcheck htrust hsrc (R := { R with interps := is })
    (by rw [e1]; exact hreached) (by rw [e2]; exact hlink) (by rw [e4]; exact htyped)
    (by rw [e3]; exact hft) hit

/-- `no_input_solution`, where the facts that the check doesn't cover are trusted, whatever the
interpretations of the uninterpreted functions (`InputTrusted`). -/
theorem no_input_solution_tr {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    {sk ms : Bool} (_hR : readInput certificate sk ms = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      InputTrusted O { R with interps := is } r L →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit htrustF
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps]
  exact no_input_solution_atTr sound hO hty hAccept hr hcheck htrust hsrc
    (R := { R with interps := is }) hapart htrustF (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) hit

end Inox.Joined
