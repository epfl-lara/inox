/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FLocal
import Inox.Reached
import Inox.Input
import Inox.Lowered
import Inox.MergeFn
import Inox.Joined.BoolInv
import Inox.Simplified
import Inox.Closures
import Inox.LamBodies
import Inox.Countable
import Inox.ClassCodes
import Inox.Joined.ClosedEnv
import Inox.TypingClass
import Inox.PropRead
import Inox.Extensional
import Inox.BoundTyping
import Inox.Lowered.TypingOf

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

/-- The constructor of the datatype of Logos that wraps the integers of the type parameter `T`,
where `τ` matches it with one. -/
def wrapTy (τ : List (Id × Id)) : Ty → Option Id
  | .TypeParameter a => τ.lookup a
  | _ => none

/-- The kind of the elements of a set, or of the keys or the values of a map, of the type `A`:
the integers and the Booleans, the wrappers of a type parameter that `τ` matches with a
constructor, or the values of a datatype without type parameters of `ds`. -/
def ekOf (τ : List (Id × Id)) (ds : Id → Bool) : Ty → Option EK
  | .IntegerType => some (.prim .int)
  | .BooleanType => some (.prim .bool)
  | .TypeParameter a => (τ.lookup a).map .wrap
  | .ADTType s [] => if ds s then some (.data s) else none
  | .SetType A => (ekOf τ ds A).map .set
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
  | .SetType A => .SetType (lowTy τs M A)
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
  | .RealType => .real
  | .ADTType _ _ | .SetType _ | .MapType _ _ | .TupleType _ => .any
  | .RefinementType _ T _ => kindOfTy T
  | _ => .prim

/-- The type `T` with the variable `y` of the predicates of its refinements renamed `v`, where no
binder of `T` shadows it, `n` deep (`alphaTy`). -/
def renameTy (y v : Id) : Nat → Ty → Option Ty
  | 0, _ => none
  | n + 1, T =>
    let rn (Ts : List Ty) : Option (List Ty) := Ts.mapM (renameTy y v n)
    match T with
    | .RefinementType x B p => do
      if x == y then none
      pure (.RefinementType x (← renameTy y v n B) (← Inox.Simplified.subst y (.Variable v) 100 p))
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
      pure (.RefinementType v (← alphaTy f (n + 1) B) (← Inox.Simplified.subst y (.Variable v) 100 p))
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

/-- The element types of sets of arguments of function variables: those that the lowering keeps
as they are (`primEK`), which sets of the same elements tell apart only by their order. -/
def setElArg : Ty → Bool
  | .IntegerType | .BooleanType | .RealType => true
  | .BVType false w => decide (0 < w)
  | _ => false

/-- The types of arguments of function variables, other than the integers, whose kinds carry
their typing: the Booleans, the reals, the bit-vectors of a positive width, the characters, the
unit type, the floating-point numbers, the rounding modes and the strings. -/
def primArg : Ty → Bool
  | .BooleanType | .RealType | .CharType | .UnitType | .FPType _ _ | .RoundingModeType
  | .StringType => true
  | .BVType _ w => decide (0 < w)
  | _ => false

/-- The maps of arguments of function variables: of integer or real keys, of which there are
infinitely many as the maps of the bridge ask, and of values of `setElArg`, which their kind
`.mmap` relates to the lowered map by their lookups. -/
def mapArg : Ty → Bool
  | .MapType A B => (A matches .IntegerType || A matches .RealType) && setElArg B
  | _ => false

/-- The sets and maps of arguments of function variables: sets of elements of `setElArg`, which
their kind `.mset` relates to the lowered set by their members, and maps of `mapArg`. -/
def setArg : Ty → Bool
  | .SetType E => setElArg E
  | T => mapArg T

/-- The scalar types of which the values that Inox types are of their types for `OfTy`: those of
no parts, and bit-vectors of a positive width. -/
def readTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .UnitType
  | .FPType _ _ | .RoundingModeType => true
  | .BVType _ w => decide (0 < w)
  | _ => false

/-- The primitive kinds of the elements of sets, and of the keys and the values of maps, that
results lower to themselves: integers, Booleans, reals and unsigned bit-vectors of a positive
width. -/
def primEK : Ty → Option PK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .BVType false w => if 0 < w then some (.bv false w) else none
  | _ => none

/-- The keys of maps that results lower to themselves: integers and reals, of which there are
infinitely many, as the maps of the bridge ask (`KeyInf`). -/
def keyRes (A : Ty) : Bool := A matches .IntegerType || A matches .RealType

/-- Sets of elements of `primEK`, and maps of keys of `keyRes` and values of `primEK`, which
results lower to themselves. -/
def collRes : Ty → Bool
  | .SetType E => (primEK E).isSome
  | .MapType A B => keyRes A && (primEK B).isSome
  | _ => false

/-- The element types of the sets of type parameters and datatypes that results of function values
may be (`resOk`). -/
def smElTy : Ty → Bool
  | .TypeParameter _ | .ADTType _ [] => true
  | _ => false

/-- The key and value types of the maps that results of function values may be (`resOk`), but
for those of `collRes`: type parameters, datatypes without type arguments, integers and Booleans,
one of the two of `smElTy`. -/
def smMapTy (A B : Ty) : Bool :=
  (smElTy A || A matches .IntegerType || A matches .BooleanType) &&
    (smElTy B || B matches .IntegerType || B matches .BooleanType) && (smElTy A || smElTy B)

theorem smMapTy_of_collRes {A B : Ty} (h : collRes (.MapType A B) = true) : smMapTy A B = false := by
  simp only [collRes, keyRes, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hA, hB⟩ := h
  have hA' : smElTy A = false := by rcases hA with hA | hA <;> cases A <;> simp_all [smElTy]
  have hB' : smElTy B = false := by cases B <;> simp_all [smElTy, primEK]
  simp [smMapTy, hA', hB']

/-- The result types whose values `lowerR` lowers member by member: sets and maps. -/
def lowR : Ty → Bool
  | .SetType _ | .MapType _ _ => true
  | _ => false

/-- The type of function values that are read: of parameters that are integers, Booleans, of
datatypes, of type parameters, tuples or function values, and of a scalar (`readTy`), type
parameter, datatype or tuple result, or curried (`isCurried`), or of such
parameters and of a result of such a type in turn. -/
def isFunTy : Ty → Bool
  | .FunctionType Ts U =>
    Ts.all (fun T => T matches .IntegerType || primArg T || setArg T ||
      T matches .ADTType _ _ || T matches .TypeParameter _ || T matches .TupleType _ ||
      T matches .FunctionType _ _) &&
      (U matches .IntegerType || U matches .BooleanType || U matches .TypeParameter _ ||
        U matches .ADTType _ _ || U matches .TupleType _ || readTy U || collRes U ||
        (match U with | .SetType E => smElTy E | .MapType A B => smMapTy A B | _ => false)) ||
      isCurried (.FunctionType Ts U) ||
    Ts.all (fun T => T matches .IntegerType || primArg T || setArg T ||
      T matches .ADTType _ _ || T matches .TypeParameter _ || T matches .TupleType _ ||
      T matches .FunctionType _ _) && (U matches .FunctionType _ _) && isFunTy U
  | _ => false

/-- The code of a value: an even integer, by `valueCode`, an injection of the values into the
integers. -/
noncomputable def vcode (v : Value) : Int := 2 * Inox.Countable.valueCode v

theorem vcode_inj {v u : Value} (h : vcode v = vcode u) : v = u :=
  Inox.Countable.valueCode_inj (by simp only [vcode] at h; omega)

mutual
/-- The value of the query of a value of the input: its constructors are those that `K` matches
them with, without type arguments, its bit-vectors are unsigned, as Logos reads them, its
function values are their codes, its tuples are the tuples of the values of the query of
their components, and the element types its sets and maps store are erased, so that values that
differ only in refinements of those types are lowered alike. -/
noncomputable def lowerV (cd : Value → Int) (K : Id → Option Id) : Value → Value
  | .BVV _ w x => .BVV false w x
  | .CharV c => .BVV false 16 c
  | .UnitV => .TupleV []
  | .FPV e s x => .BVV false (e + s) x
  | .RoundingModeV m => .BVV false 3 (rmCode m)
  | .ADTV c _ vs => .ADTV ((K c).getD c) [] (lowerVs cd K vs)
  | .ClosureV ps b e => .IntV (cd (.ClosureV ps b e))
  | .TupleV vs => .TupleV (lowerVs cd K vs)
  | .SetV t xs => .SetV (erase t) xs
  | .MapV a b es d => .MapV (erase a) (erase b) es d
  | v => v
/-- `lowerV` of each value. -/
noncomputable def lowerVs (cd : Value → Int) (K : Id → Option Id) : List Value → List Value
  | [] => []
  | v :: vs => lowerV cd K v :: lowerVs cd K vs
end

/-! ### Lowering along types

Codes of function values are taken at the type at which the query uses them, so the lowering of a
value follows its type: a closure of a function type `T` is lowered to its code at `T`, and the
components of tuples and the fields of data values are lowered at their types (`ctorTys`). Where
the type doesn't match the value, the value is lowered as `lowerV` lowers it, with codes at that
type. Values without function values are lowered alike with any codes (`lowerV_noClo`). -/

/-- The type `T` without refinements and dependent types, with the type parameters that `σ` binds
replaced by their types: the substitution of the type check, which never looks inside refinements,
so that a type parameter in the base of a refinement stands for its type as well. -/
def esubst (σ : Id → Option Ty) (T : Ty) : Ty := Inox.Local.tsubst σ (erase T)

/-- The types of the fields of the constructor `c` of the sort `s` at the type arguments `tps`,
without refinements. -/
def ctorTys (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (c : Id) :
    Option (List Ty) :=
    match lookup_ctor cs c, lookup_sort ss s with
    | .Ok (.Constructor _ s' fs), .Ok (.Sort _ tparams _ _) =>
      if s' == s then
        some ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x))
      else none
    | _, _ => none

mutual
/-- The value of the query of a value `v` of the type `T`, with the codes `cd T` of function
values at their types. -/
noncomputable def lowerT (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) : Ty → Value → Value
  | .FunctionType Ts U, .ClosureV ps b e => .IntV (cd (.FunctionType Ts U) (.ClosureV ps b e))
  | .TupleType Ts, .TupleV vs => .TupleV (lowerTs cs ss cd K Ts vs)
  | .ADTType s tps, .ADTV c t vs => match ctorTys cs ss s tps c with
    | some Fs => .ADTV ((K c).getD c) [] (lowerTs cs ss cd K Fs vs)
    | none => lowerV (cd (.ADTType s tps)) K (.ADTV c t vs)
  | .RefinementType _ T _, v => lowerT cs ss cd K T v
  | .SigmaType ps U, .TupleV vs =>
    .TupleV (lowerTs cs ss cd K (append_types (erase_params ps) [erase U]) vs)
  | T, v => lowerV (cd T) K v

/-- `lowerT` position by position. -/
noncomputable def lowerTs (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) : List Ty → List Value → List Value
  | T :: Ts, v :: vs => lowerT cs ss cd K T v :: lowerTs cs ss cd K Ts vs
  | _, vs => lowerVs (cd .UnitType) K vs
end

mutual
/-- Values without function values are lowered alike with every codes. -/
theorem lowerV_noClo (cd cd' : Value → Int) (K : Id → Option Id) :
    ∀ v : Value, has_closure v = false → lowerV cd K v = lowerV cd' K v
  | .ClosureV .., h => by simp [has_closure] at h
  | .TupleV vs, h => by
    simp only [has_closure] at h; simp only [lowerV, lowerVs_noClo cd cd' K vs h]
  | .ADTV c t vs, h => by
    simp only [has_closure] at h; simp only [lowerV, lowerVs_noClo cd cd' K vs h]
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .SetV _ _, _ | .BagV _ _, _
  | .MapV _ _ _ _, _ | .PropV _ _, _ => by simp [lowerV]

theorem lowerVs_noClo (cd cd' : Value → Int) (K : Id → Option Id) :
    ∀ vs : List Value, any_has_closure vs = false → lowerVs cd K vs = lowerVs cd' K vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at h
    simp only [lowerVs, lowerV_noClo cd cd' K v h.1, lowerVs_noClo cd cd' K vs h.2]
end

/-- Along a type that holds no function values, tuples or data values, a value is lowered as
`lowerV` lowers it, with the codes of that type. -/
theorem lowerT_base {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} {T : Ty} (hf : ∀ Ts U, T ≠ .FunctionType Ts U)
    (ht : ∀ Ts, T ≠ .TupleType Ts) (ha : ∀ s tps, T ≠ .ADTType s tps)
    (hr : ∀ x U p, T ≠ .RefinementType x U p) (hs : ∀ ps U, T ≠ .SigmaType ps U) (v : Value) :
    lowerT cs ss cd K T v = lowerV (cd T) K v := by
  cases T <;> simp_all <;> cases v <;> simp [lowerT]

mutual
/-- `w` lowers `v` with codes of its function values at some types: as `lowerV` lowers `v`,
where each function value is lowered to its code at a type of its own. The lowerings along
types (`lowerT`) and with the codes of one type (`lowerV`) are such lowerings, and what holds of
the lowering of a value for every such lowering is proved once, of `LowOf`. -/
inductive LowOf (cd : Ty → Value → Int) (K : Id → Option Id) : Value → Value → Prop where
  | clo {ps : List Param} {b : Expr} {e : Env} (T : Ty) :
      LowOf cd K (.ClosureV ps b e) (.IntV (cd T (.ClosureV ps b e)))
  | tuple {vs ws : List Value} (h : LowOfs cd K vs ws) : LowOf cd K (.TupleV vs) (.TupleV ws)
  | adt {c : Id} {t : List Ty} {vs ws : List Value} (h : LowOfs cd K vs ws) :
      LowOf cd K (.ADTV c t vs) (.ADTV ((K c).getD c) [] ws)
  | other {v : Value} (hc : ∀ ps b e, v ≠ .ClosureV ps b e) (ht : ∀ vs, v ≠ .TupleV vs)
      (ha : ∀ c t vs, v ≠ .ADTV c t vs) : LowOf cd K v (lowerV (cd .UnitType) K v)
/-- `LowOf` position by position. -/
inductive LowOfs (cd : Ty → Value → Int) (K : Id → Option Id) : List Value → List Value → Prop where
  | nil : LowOfs cd K [] []
  | cons {v w : Value} {vs ws : List Value} (h : LowOf cd K v w) (hs : LowOfs cd K vs ws) :
      LowOfs cd K (v :: vs) (w :: ws)
end

theorem lowerV_other {cd cd' : Value → Int} {K : Id → Option Id} {v : Value}
    (hc : ∀ ps b e, v ≠ .ClosureV ps b e) (ht : ∀ vs, v ≠ .TupleV vs)
    (ha : ∀ c t vs, v ≠ .ADTV c t vs) : lowerV cd K v = lowerV cd' K v := by
  cases v <;> simp_all [lowerV]

mutual
/-- The lowering with the codes of one type is a `LowOf`. -/
theorem lowerV_low (cd : Ty → Value → Int) (K : Id → Option Id) (T : Ty) :
    ∀ v : Value, LowOf cd K v (lowerV (cd T) K v)
  | .ClosureV ps b e => by simp only [lowerV]; exact .clo T
  | .TupleV vs => by simp only [lowerV]; exact .tuple (lowerVs_low cd K T vs)
  | .ADTV c t vs => by simp only [lowerV]; exact .adt (lowerVs_low cd K T vs)
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .PropV _ _ => by
    rw [lowerV_other (cd' := cd .UnitType) (by simp) (by simp) (by simp)]
    exact .other (by simp) (by simp) (by simp)
theorem lowerVs_low (cd : Ty → Value → Int) (K : Id → Option Id) (T : Ty) :
    ∀ vs : List Value, LowOfs cd K vs (lowerVs (cd T) K vs)
  | [] => .nil
  | v :: vs => .cons (lowerV_low cd K T v) (lowerVs_low cd K T vs)
end

mutual
/-- A value without function values has one lowering: that of `lowerV`, with any codes. -/
theorem lowOf_noClo {cd : Ty → Value → Int} {K : Id → Option Id} (cd' : Value → Int) :
    ∀ {v w : Value}, LowOf cd K v w → has_closure v = false → w = lowerV cd' K v
  | _, _, .clo _, h => by simp [has_closure] at h
  | _, _, .tuple hs, h => by
    simp only [has_closure] at h; simp only [lowerV, lowOfs_noClo cd' hs h]
  | _, _, .adt hs, h => by
    simp only [has_closure] at h; simp only [lowerV, lowOfs_noClo cd' hs h]
  | _, _, .other hc ht ha, _ => lowerV_other hc ht ha
theorem lowOfs_noClo {cd : Ty → Value → Int} {K : Id → Option Id} (cd' : Value → Int) :
    ∀ {vs ws : List Value}, LowOfs cd K vs ws → any_has_closure vs = false → ws = lowerVs cd' K vs
  | _, _, .nil, _ => rfl
  | _, _, .cons hw hws, h => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at h
    simp only [lowerVs, lowOf_noClo cd' hw h.1, lowOfs_noClo cd' hws h.2]
end

mutual
/-- The lowering along types is a `LowOf`. -/
theorem lowerT_low (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) : ∀ (T : Ty) (v : Value), LowOf cd K v (lowerT cs ss cd K T v)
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
    (K : Id → Option Id) : ∀ (Ts : List Ty) (vs : List Value), LowOfs cd K vs (lowerTs cs ss cd K Ts vs)
  | T :: Ts, v :: vs => by
    simp only [lowerTs]; exact .cons (lowerT_low cs ss cd K T v) (lowerTs_low cs ss cd K Ts vs)
  | [], vs => by simp only [lowerTs]; exact lowerVs_low cd K _ vs
  | _ :: _, [] => by simp only [lowerTs]; exact lowerVs_low cd K _ []
end

/-- Along any type, a value without function values is lowered as `lowerV` lowers it. -/
theorem lowerT_noClo {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} (cd' : Value → Int) {T : Ty} {v : Value} (h : has_closure v = false) :
    lowerT cs ss cd K T v = lowerV cd' K v :=
  lowOf_noClo cd' (lowerT_low cs ss cd K T v) h

mutual
/-- With the same codes at every type, a `LowOf` is the lowering of `lowerV`. -/
theorem lowOf_const {c : Value → Int} {K : Id → Option Id} :
    ∀ {v w : Value}, LowOf (fun _ => c) K v w → w = lowerV c K v
  | _, _, .clo _ => by simp [lowerV]
  | _, _, .tuple h => by rw [lowOfs_const h]; simp [lowerV]
  | _, _, .adt h => by rw [lowOfs_const h]; simp [lowerV]
  | _, _, .other hc ht ha => lowerV_other hc ht ha
/-- `lowOf_const` position by position. -/
theorem lowOfs_const {c : Value → Int} {K : Id → Option Id} :
    ∀ {vs ws : List Value}, LowOfs (fun _ => c) K vs ws → ws = lowerVs c K vs
  | _, _, .nil => by simp [lowerVs]
  | _, _, .cons h hs => by rw [lowOf_const h, lowOfs_const hs]; simp [lowerVs]
end

/-- With the same codes at every type, `lowerT` is `lowerV`. -/
theorem lowerT_const (cs : List Constructor) (ss : List ADTSort) (c : Value → Int)
    (K : Id → Option Id) (T : Ty) (v : Value) :
    lowerT cs ss (fun _ => c) K T v = lowerV c K v :=
  lowOf_const (lowerT_low cs ss _ K T v)

/-- The value of the query of a value of the input of the type `T`: the wrapper of an integer
of a type parameter that `τ` matches, or as `lowerV` lowers it. -/
noncomputable def lowerIn (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) (τ : List (Id × Id)) (T : Ty) (v : Value) : Value :=
  match wrapTy τ T, v with
  | some c, .IntV i => .ADTV c [] [.IntV i]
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
    {K : Id → Option Id} {τ : List (Id × Id)} {T : Ty} (h : wrapTy τ T = none)
    (v : Value) : lowerIn cs ss cd K τ T v = lowerT cs ss cd K T v := by
  simp [lowerIn, h]

/-- An element of the kind `e`, as Logos reads it: a value of a type parameter is wrapped
(`wrapE`), and a value of a datatype is lowered as values are (`lowerV`). -/
noncomputable def lowE (cd : Value → Int) (K : Id → Option Id) : EK → Value → Value
  | .data _, v => lowerV cd K v
  | .set e, .SetV A xs => .SetV A (xs.map (lowE cd K e))
  | e, v => wrapE e v

/-- An element of the kind `e` and input type `A`, as Logos reads it: as `lowE`, while updating
nested `SetV` type tags to `lowTy τs M`. -/
noncomputable def lowET (cd : Value → Int) (K : Id → Option Id) (τs : List (Id × Id))
    (M : List (Ty × Id)) : EK → Ty → Value → Value
  | .set e, .SetType A, .SetV _ xs => .SetV (lowTy τs M A) (xs.map (lowET cd K τs M e A))
  | e, _, v => lowE cd K e v

/-- An entry of a map of keys of the kind `k` and values of the kind `w`, as Logos reads it. -/
noncomputable def lowEntry (cd : Value → Int) (K : Id → Option Id) (k w : EK) : MapEntry → MapEntry
  | .MapEntry a b => .MapEntry (lowE cd K k a) (lowE cd K w b)

/-- An entry of a map of keys of kind `k`/type `A` and values of kind `w`/type `B`, as Logos
reads it (`lowET`). -/
noncomputable def lowEntryT (cd : Value → Int) (K : Id → Option Id) (τs : List (Id × Id))
    (M : List (Ty × Id)) (k w : EK) (A B : Ty) : MapEntry → MapEntry
  | .MapEntry a b => .MapEntry (lowET cd K τs M k A a) (lowET cd K τs M w B b)

theorem lowE_key {K : Id → Option Id} {e : EK} (h : e.key = true) (v : Value) :
    lowE cd K e v = wrapE e v := by
  cases e <;> simp_all [EK.key, lowE]

/-- The value of the query of a value of the input of the type `T`: a set or a map of elements
of `ekOf` has its elements as Logos reads them (`lowET`), with the codes at the type of the set
or the map, and the others are as `lowerIn` has them. -/
noncomputable def lowerQ (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) (τ τs : List (Id × Id)) (ds : Id → Bool)
    (M : List (Ty × Id)) (T : Ty) (v : Value) : Value :=
  match smKind τ ds T, T, v with
  | some (.set e), .SetType A, .SetV _ xs =>
    .SetV (lowTy τs M A) (xs.map (lowET (cd (.SetType A)) K τs M e A))
  | some (.map k w), .MapType A B, .MapV _ _ es d =>
    .MapV (lowTy τs M A) (lowTy τs M B) (es.map (lowEntryT (cd (.MapType A B)) K τs M k w A B))
      (lowET (cd (.MapType A B)) K τs M w B d)
  | _, _, _ => lowerIn cs ss cd K τ T v

theorem lowerQ_none {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} {τ τs : List (Id × Id)} {ds : Id → Bool}
    {M : List (Ty × Id)} {T : Ty} (h : smKind τ ds T = none)
    (v : Value) : lowerQ cs ss cd K τ τs ds M T v = lowerIn cs ss cd K τ T v := by
  simp only [lowerQ, h]

/-! ### Canonical lists of elements

The elements of a set in the order of their codes (`vcode`), without repetition: two lists of
the same elements have one canonical list (`canonL_eq`). -/

/-- `xs`, strictly ordered by codes, with `v` inserted where its code goes, unless it is there. -/
noncomputable def insC (v : Value) : List Value → List Value
  | [] => [v]
  | x :: xs =>
    if vcode v < vcode x then v :: x :: xs
    else if vcode v = vcode x then x :: xs
    else x :: insC v xs

/-- The elements of `xs` ordered by their codes, each once. -/
noncomputable def canonL (xs : List Value) : List Value := xs.foldr insC []

theorem mem_insC (v : Value) : ∀ (xs : List Value) (y : Value), y ∈ insC v xs ↔ y = v ∨ y ∈ xs
  | [], y => by simp [insC]
  | x :: xs, y => by
    unfold insC
    split
    · simp
    · split
      · next h => have := vcode_inj h; subst this; simp
      · simp only [List.mem_cons, mem_insC v xs y]; tauto

theorem sorted_insC (v : Value) : ∀ {xs : List Value},
    xs.Pairwise (fun a b => vcode a < vcode b) → (insC v xs).Pairwise (fun a b => vcode a < vcode b)
  | [], _ => by simp [insC]
  | x :: xs, h => by
    unfold insC
    split
    · next hl =>
      refine List.Pairwise.cons (fun b hb => ?_) h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hl
      · exact lt_trans hl (List.rel_of_pairwise_cons h hb)
    · split
      · exact h
      · next h1 h2 =>
        have hxs := (List.pairwise_cons.mp h)
        refine List.Pairwise.cons (fun b hb => ?_) (sorted_insC v hxs.2)
        rcases (mem_insC v xs b).mp hb with rfl | hb
        · omega
        · exact hxs.1 b hb

theorem mem_canonL : ∀ (xs : List Value) (y : Value), y ∈ canonL xs ↔ y ∈ xs
  | [], y => by simp [canonL]
  | x :: xs, y => by
    simp only [canonL, List.foldr_cons] at *
    rw [mem_insC, show List.foldr insC [] xs = canonL xs from rfl, mem_canonL xs y]
    simp

theorem sorted_canonL : ∀ (xs : List Value),
    (canonL xs).Pairwise (fun a b => vcode a < vcode b)
  | [] => by simp [canonL]
  | x :: xs => by
    simp only [canonL, List.foldr_cons]
    exact sorted_insC x (sorted_canonL xs)

theorem eq_of_sorted_mem : ∀ {xs ys : List Value},
    xs.Pairwise (fun a b => vcode a < vcode b) → ys.Pairwise (fun a b => vcode a < vcode b) →
    (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).mpr (by simp)
  | x :: _, [], _, _, h => by simpa using (h x).mp (by simp)
  | x :: xs, y :: ys, hx, hy, h => by
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with e | hm
      · exact e
      rcases List.mem_cons.mp ((h y).mpr (by simp)) with e | hm'
      · exact e.symm
      have := hy'.1 x hm
      have := hx'.1 y hm'
      omega
    subst hxy
    rw [eq_of_sorted_mem hx'.2 hy'.2 fun z => ?_]
    constructor
    · intro hz
      rcases List.mem_cons.mp ((h z).mp (by simp [hz])) with rfl | hz'
      · exact absurd (hx'.1 z hz) (lt_irrefl _)
      · exact hz'
    · intro hz
      rcases List.mem_cons.mp ((h z).mpr (by simp [hz])) with rfl | hz'
      · exact absurd (hy'.1 z hz) (lt_irrefl _)
      · exact hz'

/-- Lists of the same elements have one canonical list. -/
theorem canonL_eq {xs ys : List Value} (h : ∀ z, z ∈ xs ↔ z ∈ ys) : canonL xs = canonL ys :=
  eq_of_sorted_mem (sorted_canonL xs) (sorted_canonL ys) fun z => by
    rw [mem_canonL, mem_canonL]; exact h z

/-- The entries of a map in the order of the codes of their keys, those of the same key in the
order they come in. -/
noncomputable def sortKeys (es : List MapEntry) : List MapEntry :=
  es.mergeSort fun a b =>
    decide (vcode (keyNF (mapEntryKey a)) ≤ vcode (keyNF (mapEntryKey b)))

theorem sortKeys_perm (es : List MapEntry) : (sortKeys es).Perm es := List.mergeSort_perm _ _

/-- A stable sort by `f` keeps the order of the elements of each value of `f`. -/
theorem filter_mergeSort_on {α : Type} (f : α → Int) (l : List α) (κ : Int) :
    (l.mergeSort fun a b => decide (f a ≤ f b)).filter (fun a => decide (f a = κ)) =
      l.filter (fun a => decide (f a = κ)) := by
  have hc : (l.filter fun a => decide (f a = κ)).Pairwise fun a b => decide (f a ≤ f b) = true := by
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    simp [ha.2, hb.2]
  have hs := List.sublist_mergeSort (le := fun a b => decide (f a ≤ f b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) hc List.filter_sublist
  have hs' := hs.filter (fun a => decide (f a = κ))
  rw [List.filter_filter] at hs'
  simp only [Bool.and_self] at hs'
  refine (hs'.eq_of_length ?_).symm
  exact ((List.mergeSort_perm l _).filter _).length_eq.symm

open Classical in
/-- The entries in the order of the codes of their keys keep the order of the entries of keys
equal up to type arguments. -/
theorem sortKeys_stable (es : List MapEntry) : KeyStable (sortKeys es) es := by
  intro v
  have hf : ∀ l : List MapEntry, l.filter (fun e => decide (keyNF (mapEntryKey e) = v)) =
      l.filter (fun e => decide (vcode (keyNF (mapEntryKey e)) = vcode v)) := fun l =>
    List.filter_congr fun e _ => by
      by_cases h : keyNF (mapEntryKey e) = v
      · simp [h]
      · simp only [h, decide_false]
        exact (decide_eq_false fun h' => h (vcode_inj h')).symm
  rw [hf, hf]
  exact filter_mergeSort_on (fun e => vcode (keyNF (mapEntryKey e))) es (vcode v)

/-- The entries of a map, without the lone entries of its default, in the order of the codes of
their keys, have the entries of each class of keys of the map but for lone entries of its
default. -/
theorem sortKeys_stableD (d : Value) (es : List MapEntry) :
    KeyStableD d (sortKeys (dropX d es)) es := by
  intro v
  have h := sortKeys_stable (dropX d es) v
  have e : keyCls v (sortKeys (dropX d es)) = keyCls v (dropX d es) := h
  rw [e, keyCls_dropX, dropC_idem]

theorem sortKeys_dropX_subset (d : Value) (es : List MapEntry) : sortKeys (dropX d es) ⊆ es :=
  fun _ h => dropX_subset d es ((sortKeys_perm _).subset h)

/-- An entry of a map of keys of the type `A` and values of the type `B`, lowered as `lowerIn`
lowers values of those types. -/
noncomputable def lowEntIn (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) (τ : List (Id × Id)) (A B : Ty) : MapEntry → MapEntry
  | .MapEntry a b => .MapEntry (lowerIn cs ss cd K τ A a) (lowerIn cs ss cd K τ B b)

/-- The value of the query of a result of a function value of the type `T`: a set of the type
`SetType E` has its elements as `lowerIn` has them at `E`, in their canonical order (`canonL`),
so that sets of the same elements lower alike, and its element type lowered by `lowTy τs M`; a
map has its entries in the order of the codes of their keys (`sortKeys`), so that maps whose
entries of each key come in the same order lower alike, and its keys, values and default as
`lowerIn` has them at their types, with its key and value types lowered by `lowTy τs M`; other
values are as `lowerIn` has them. -/
noncomputable def lowerR (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id)) (T : Ty) (v : Value) :
    Value :=
  match T, v with
  | .SetType E, .SetV _ xs => .SetV (lowTy τs M E) (canonL (xs.map (lowerIn cs ss cd K τ E)))
  | .MapType A B, .MapV _ _ es d =>
    .MapV (lowTy τs M A) (lowTy τs M B) ((sortKeys (dropX d es)).map (lowEntIn cs ss cd K τ A B))
      (lowerIn cs ss cd K τ B d)
  | _, _ => lowerIn cs ss cd K τ T v

theorem lowerR_other {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} {τ τs : List (Id × Id)} {M : List (Ty × Id)} {T : Ty}
    (h : lowR T = false) (v : Value) :
    lowerR cs ss cd K τ τs M T v = lowerIn cs ss cd K τ T v := by
  cases T <;> simp_all [lowerR, lowR]

theorem lowerR_not_set {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} {τ τs : List (Id × Id)} {M : List (Ty × Id)} (T : Ty) {v : Value}
    (h : ∀ t xs, v ≠ .SetV t xs) (hm : ∀ t u es d, v ≠ .MapV t u es d) :
    lowerR cs ss cd K τ τs M T v = lowerIn cs ss cd K τ T v := by
  cases T <;> cases v <;> simp_all [lowerR]
  exact absurd rfl (hm _ _ _ _ rfl rfl rfl)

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
    | some c, some s => wrapOk D c s && (findData D s).isSome && (foNames D).contains s
    | _, _ => false
  | .ADTType s [] => (findData D (lowData M s)).isSome && (foNames D).contains (lowData M s)
  | .SetType A => ekTyOk D τ τs M A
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

/-- The kind of a field of the type `T`: integers, Booleans, reals, values of a
datatype, or any value. Booleans and reals have kinds of their own, which keep the equality of
the sort. -/
def fieldKindOfTy : Ty → LK
  | .IntegerType => .int
  | .BooleanType => .bool
  | .RealType => .real
  | .ADTType s _ => .data s
  | .RefinementType _ T _ => fieldKindOfTy T
  | _ => .any

/-- The kind of a field. -/
def fieldKindOf : Param → LK
  | .Param _ T => fieldKindOfTy T

/-- The kind of a parameter of the type `T` of a function value: the wrapper of a type parameter
that `τ` matches with one, or that of a field. -/
def paramKind0 (τ : List (Id × Id)) (T : Ty) : LK :=
  match wrapTy τ T with
  | some c => .wrap c
  | none => match T with
    | .BooleanType => .bool
    | .BVType false w => .bv false w
    | .BVType true w => .sbv w
    | .CharType => .char
    | .UnitType => .unit
    | .FPType e s => .fp e s
    | .RoundingModeType => .rm
    | .StringType => .str
    | .SetType E => match E with
      | .IntegerType => .mset (.prim .int)
      | .BooleanType => .mset (.prim .bool)
      | .RealType => .mset (.prim .real)
      | .BVType false w => .mset (.prim (.bv false w))
      | _ => .any
    | .MapType A B => if mapArg (.MapType A B) then match primEK A, primEK B with
        | some p, some q => .mmap (.prim p) (.prim q)
        | _, _ => .any
      else .any
    | T => fieldKindOfTy T

/-- The graph of `fg` that applies the function values of the type `T`, without its
refinements. -/
def fnTyGraph (fg : List (Ty × Id)) (T : Ty) : Option Id :=
  (fg.find? fun p => Inox.Lowered.tyEq 100 p.1 (erase T)).map (·.2)

/-- `paramKind0`, the tuples of the kinds of the components of a tuple, and, for a type of
function values that `fg` gives a graph `h`, the closures that apply them through `h`. -/
def paramKind (τ : List (Id × Id)) (fg cg : List (Ty × Id)) : Ty → LK
  | .TupleType Ts => .tuple (Ts.map (paramKind0 τ))
  | .FunctionType As B => match fnTyGraph fg (.FunctionType As B) with
    | some h => .fn h As.length
    | none => match fnTyGraph cg (.FunctionType As B) with
      | some h => .code h
      | none => paramKind0 τ (.FunctionType As B)
  | T => paramKind0 τ T

/-- The kind of the results of the type `U` of function values: the characters, the value of the
unit type, the signed bit-vectors, the floating-point numbers and the rounding modes, which are
lowered to unsigned bit-vectors or to the empty tuple, are of their own kinds, and the other types
of `kindOfTy`. -/
def resKindOfTy : Ty → LK
  | .CharType => .char
  | .UnitType => .unit
  | .BVType true w => .sbv w
  | .FPType e s => .fp e s
  | .RoundingModeType => .rm
  | .SetType E => match primEK E with
    | some p => .mset (.prim p)
    | none => .any
  | .MapType A B => match primEK A, primEK B with
    | some p, some q => .mmap (.prim p) (.prim q)
    | _, _ => .any
  | T => kindOfTy T

/-- The kind of the result of the type `U` of a function value: the wrapper of a type parameter
that `τ` matches with one, sets of elements of `ekOf` by their members, or that of its values. -/
def resKind (τ : List (Id × Id)) (ds : Id → Bool) (U : Ty) : LK :=
  match wrapTy τ U with
  | some c => .wrap c
  | none => match U with
    | .SetType E => match ekOf τ ds E with
      | some e => .mset e
      | none => resKindOfTy U
    | .MapType A B => if smMapTy A B then match ekOf τ ds A, ekOf τ ds B with
        | some k, some w => .mmap k w
        | _, _ => resKindOfTy U
      else resKindOfTy U
    | _ => resKindOfTy U

/-- `resKind` is `resKindOfTy` but at type parameters, sets and maps of `smMapTy`. -/
theorem resKind_other {τ : List (Id × Id)} {ds : Id → Bool} {U : Ty} (hw : wrapTy τ U = none)
    (hs : lowR U = false) : resKind τ ds U = resKindOfTy U := by
  cases U <;> simp_all [resKind, lowR]

theorem resKind_none {τ : List (Id × Id)} {ds : Id → Bool} {U : Ty} (hw : wrapTy τ U = none) :
    resKind τ ds U = resKindOfTy U ∨ (∃ e, resKind τ ds U = .mset e) ∨
      ∃ A B k w, U = .MapType A B ∧ smMapTy A B = true ∧ resKind τ ds U = .mmap k w := by
  unfold resKind
  rw [hw]
  cases U <;> simp only [true_or]
  case MapType A B =>
    split
    · next hAB =>
      split
      · next k w _ _ => exact .inr (.inr ⟨A, B, k, w, rfl, hAB, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  split <;> simp

/-- The kinds of the parameters and of the result of a type of function values. -/
def funKinds (τ : List (Id × Id)) (ds : Id → Bool) (fg cg : List (Ty × Id)) :
    Ty → Option (List LK × LK)
  | .FunctionType Ts U => some (Ts.map (paramKind τ fg cg), resKind τ ds U)
  | _ => none

/-- A type of a field of a sort of `S`: the integers, a sort `s` of `S` at the type arguments
`A s`, or a refinement of one of those. -/
def plainField (S : List Id) (A : Id → List Ty) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s Us => S.contains s && tysEqB Us (A s)
  | .RefinementType _ T _ => plainField S A T
  | _ => false

theorem plainField_isFnTy {S : List Id} {A : Id → List Ty} :
    ∀ T, plainField S A T = true → isFnTy T = false
  | .RefinementType _ B _, h => by
    simp only [plainField] at h; simp only [isFnTy]; exact plainField_isFnTy B h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .ADTType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp_all [plainField, isFnTy]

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
        (Inox.Simplified.substParams (tparams.zip (A s)) fs).all (fun
          | .Param _ T => plainField S A T) &&
        fs.all fun
          | .Param _ T => Inox.Lowered.tyEq 100
              (erase (Inox.Simplified.substTy (tparams.zip (A s)) T))
              (erase (esubst (fun x => (tparams.zip (A s)).lookup x) T))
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
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at this
    exact this.1
  · cases h

/-- The fields of the constructors of a sort that `plainSort` holds of have the same erasure
with their type parameters replaced as `ctorTys` replaces them. -/
theorem plainSort_erase {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} {s : Id} (h : plainSort cs ss S A s = true) {tparams : List Id}
    {s' : Id} {inv eq : Option Id} (hls : lookup_sort ss s = .Ok (.Sort s' tparams inv eq))
    {c : Id} {fs : List Param} (hm : Constructor.Constructor c s fs ∈ cs) {f : Id} {T : Ty}
    (hf : Param.Param f T ∈ fs) :
    erase (Inox.Simplified.substTy (tparams.zip (A s)) T) =
      erase (esubst (fun x => (tparams.zip (A s)).lookup x) T) := by
  unfold plainSort at h
  rw [hls] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hm
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at this
  exact Inox.Lowered.tyEq_eq _ _ _ (this.2 _ hf)

/-- The sorts of `S` that remain where those that `plainSort` doesn't hold of are left out, at
most `n` times. -/
def plainOf (cs : List Constructor) (ss : List ADTSort) (A : Id → List Ty) :
    Nat → List Id → List Id
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter (plainSort cs ss S A)
    if S'.length == S.length then S else plainOf cs ss A n S'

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

/-- A type of a parameter of a dispatcher of the query: of `plainQField`, or a set of elements of
`plainQField`, which the graph reads by its elements, or a map of keys and values of
`plainQField`, which it reads by its lookups. -/
def qArg (S : List Id) (T : Ty) : Bool := plainQField S T || (match T with
  | .SetType E => plainQField S E
  | .MapType A B => plainQField S A && plainQField S B
  | _ => false)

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

/-- The name of a field. -/
def paramName : Param → Id
  | .Param f _ => f

/-- Two kinds that are the same, other than of tuples. -/
def kindEq : LK → LK → Bool
  | .int, .int | .prim, .prim | .any, .any | .bool, .bool => true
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
  /-- the type that a sort of the input reads as, with its refinements, such as the type of a
  typing symbol of the query (`Inox.typingSymbolType`) -/
  sortTy : Logos.Sexp → Option Ty := fun _ => none
  /-- whether the functions of the input are total (`function-types total`): the front-end has
  checked that nothing fails or diverges (`--assume-checked`) -/
  total : Bool := false
  /-- the reading of the kinds of the parameters and of the results of the functions (`SigsAt`):
  of sets and maps, of sets related member by member, of the instances of datatypes -/
  reading : Bool × Bool × Bool := (false, false, false)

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

theorem erase_monoTy : ∀ {T : Ty}, monoTy T = true → erase T = T
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .ADTType _ [], _ => by simp [erase, erase_all]
  | .ADTType _ (_ :: _), h => by simp [monoTy] at h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [monoTy] at h

/-- `MonoSorts`, decided: the fields of the constructors are of `monoTy` types and the sorts
have no type parameters. -/
def monoSortsB (cs : List Constructor) (ss : List ADTSort) : Bool :=
  cs.all (fun | .Constructor _ _ fs => fs.all fun | .Param _ T => monoTy T) &&
    ss.all fun | .Sort _ tps _ _ => tps.isEmpty

theorem monoSorts_of {cs : List Constructor} {ss : List ADTSort} (h : monoSortsB cs ss = true) :
    MonoSorts cs ss := by
  simp only [monoSortsB, Bool.and_eq_true, List.all_eq_true] at h
  intro c c' s fs hc
  refine ⟨fun f T hf => ?_, fun s' tps inv eq hs => ?_⟩
  · have := h.1 _ (Inox.Simplified.lookup_ctor_mem hc).1
    exact this _ hf
  · have := h.2 _ (Inox.Simplified.lookup_sort_mem hs)
    simpa using this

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

theorem ofTys_of_pht {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (ih : ∀ (v : Value) (T : Ty) (env : Env), v ∈ vs → monoTy T = true →
      O.has_type (.Program fns cs ss is eqs ft) env v T = true → OfTy cs ss T v) :
    ∀ (fs : List Param) (env : Env), (∀ f T, Param.Param f T ∈ fs → monoTy T = true) →
      O.params_have_types (.Program fns cs ss is eqs ft) env vs fs = true → OfTys cs ss fs vs := by
  induction vs with
  | nil =>
    intro fs env _ h
    cases fs with
    | nil => exact .nil
    | cons _ _ => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | cons v vs ihv =>
    intro fs env hf h
    cases fs with
    | nil => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
    | cons p fs =>
      cases p with
      | Param x T =>
      (rw [(hTW.so hO).params_have_types] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact .cons (ih v T env (.head _) (hf x T (.head _)) h.1)
        (ihv (fun w U e hw => ih w U e (.tail _ hw)) fs _ (fun f U hq => hf f U (.tail _ hq)) h.2)

/-- A value that Inox gives a type of `monoTy` is of it for `OfTy`, in datatypes of
`MonoSorts`. -/
theorem ofTy_of_has_type {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hm : MonoSorts cs ss) : ∀ (k : Nat) (v : Value) (T : Ty) (env : Env), sizeOf v < k →
      monoTy T = true → O.has_type (.Program fns cs ss is eqs ft) env v T = true → OfTy cs ss T v
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, T, env, hk, hT, h => by
    cases T <;> simp only [monoTy] at hT <;> try cases hT
    · (rw [(hTW.so hO).has_type] at h <;> try twf); cases v <;> simp at h; exact .int _
    · (rw [(hTW.so hO).has_type] at h <;> try twf); cases v <;> simp at h; exact .bool _
    · rename_i s args
      cases args with
      | cons _ _ => simp at hT
      | nil =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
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
            refine ofTys_of_pht hO hTW
                (fun w U e hw hU hwt => ofTy_of_has_type hO hTW hm k w U e ?_ hU hwt)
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
the lowering reads it: `(f x)`, at the type arguments `tps` of the sort of `x`. -/
def invVarTyping (x f : Id) (tps : List Ty := []) : Expr :=
  .FunctionInvocation f tps [.Variable x]

/-- The invariants of the variables of the input of datatypes, at the type arguments of their
sorts where these are integers or Booleans, and those of the fields of the variables of datatypes without type parameters and with one
constructor, which hold of the values of their types. -/
def typings (R : InputRead) : List Expr :=
  R.vars.flatMap fun p => (match R.vars.lookup p.1 with
    | some (.ADTType s tps) => if !tps.all intOrBool then [] else
      match lookup_sort R.sorts s with
      | .Ok (.Sort _ _ (some f) _) => [invVarTyping p.1 f tps]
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

theorem select_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {sel : Id} {U : Ty} :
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
theorem typing_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program)
    {bs : List Binding}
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
      simp only [InputRead.program] at hwt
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
          obtain rfl := holds_bool (hBI _ _ _ _ _ hs' _ _ _ _ _ hN) hr
          rw [hwe] at hN
          simp only [env_types, bind_types] at hN
          refine ⟨N, fun m hm => ?_⟩
          have hcall := (Inox.FMono.fcall_mono_all hO (G := noGraph) (O := O)
            (P := .Program R.funs R.ctors R.sorts R.interps
              (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R.total then .TotalFunctions else .PartialFunctions)) hm f []
            [] [.ADTV d tps' ws]).ok (hIH _ _ _ _ _ hs' _ _ _ _ _ hN)
          simp [invTyping, fevalA, feval_boolA, feval_listA, hx, hc', hw, hcall, env_types,
            env_vars]
        · simp at hwt
      | _ => simp at hwt
    · simp at hv
  | _ => simp at hv

/-- The invariant of a variable of a datatype holds of a value of its type, with enough
fuel. -/
theorem var_typing_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsHeld O R.program) {bs : List Binding}
    {x s f s0 : Id} {tps : List Ty} {tparams : List Id} {eq : Option Id} {v : Value}
    (hx : lookup_var bs x = .Ok v)
    (hv : O.has_type R.program (.Env [] []) v (.ADTType s tps) = true)
    (hs : lookup_sort R.sorts s = .Ok (.Sort s0 tparams (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) (invVarTyping x f tps) = .Ok (.BoolV true) := by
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
      obtain rfl := holds_bool (hBI _ _ _ _ _ hs _ _ _ _ _ hN) hr
      simp only [env_types] at hN
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := noGraph) (O := O)
        (P := .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R.total then .TotalFunctions else .PartialFunctions)) hm f tps
        [] [.ADTV c tps0 vs]).ok (hIH _ _ _ _ _ hs _ _ _ _ _ hN)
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

theorem erase_all_map_baseTy : ∀ Ts : List Ty, erase_all (Ts.map baseTy) = erase_all Ts
  | [] => rfl
  | T :: Ts => by
    simp only [List.map_cons, erase_all, ← erase_baseTy T, erase_all_map_baseTy Ts]

theorem erase_params_types : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => by simp [erase_params, param_types]
  | .Param _ _ :: ps => by simp [erase_params, param_types, erase_params_types ps]

/-- The refinements of the type `U` hold of the value `r` in the environment `env`, as Inox
checks them where it types `r` (`has_type`). -/
def RefHolds (O : Oracle) (R : InputRead) (env : Env) : Ty → Value → Prop
  | .RefinementType y B p, r => (O.WFC (.holds R.program (env_bind env y r) p) ∧
      O.holds R.program (env_bind env y r) p = true) ∧ RefHolds O R env B r
  | _, _ => True

/-- An argument `x` of a parameter of the type `T` of a function value: of `T` as `OfTy` types
it, and, where `T` is a type of function values, of its erasure as Inox types it in any
environment of variables, which `OfTy` doesn't say of closures. -/
def ArgOf (O : Oracle) (R : InputRead) (x : Value) (T : Ty) : Prop :=
  OfTy R.ctors R.sorts T x ∧
    (isFnTy T = true → ∀ E, O.has_type R.program (.Env [] E) x (erase T) = true)

theorem argOf_ofTy {O : Oracle} {R : InputRead} {T : Ty} {x : Value} (h : ArgOf O R x T) :
    OfTy R.ctors R.sorts T x := h.1

theorem args_ofTy {O : Oracle} {R : InputRead} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgOf O R) xs Ts) :
    List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts := List.Forall₂.imp (fun _ _ h => h.1) h

theorem argOf_of_ofTy {O : Oracle} {R : InputRead} {T : Ty} {x : Value}
    (h : OfTy R.ctors R.sorts T x) (hT : isFnTy T = false) : ArgOf O R x T :=
  ⟨h, fun h' => by simp [hT] at h'⟩

theorem args_of_ofTy {O : Oracle} {R : InputRead} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts →
      (∀ T ∈ Ts, isFnTy T = false) → List.Forall₂ (ArgOf O R) xs Ts
  | [], [], .nil, _ => .nil
  | _ :: _, T :: _, .cons h hs, hT =>
    .cons (argOf_of_ofTy h (hT T List.mem_cons_self))
      (args_of_ofTy hs fun T' h' => hT T' (List.mem_cons_of_mem _ h'))

theorem intOrBool_isFnTy {T : Ty} (h : intOrBool T = true) : isFnTy T = false := by
  cases T <;> simp_all [intOrBool, isFnTy]

theorem args_of_intOrBool {O : Oracle} {R : InputRead} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts)
    (hT : ∀ T ∈ Ts, intOrBool T = true) : List.Forall₂ (ArgOf O R) xs Ts :=
  args_of_ofTy h fun T hm => intOrBool_isFnTy (hT T hm)

/-- `C` holds of the values of `f` at `xs`, with all answers that agree with determination. -/
def ResAll (O : Oracle) (P : Program) (f : Value) (xs : List Value) (C : Value → Prop) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n r, apply_with O qa P true n f xs = .Ok r → C r

/-- `ResAll`, with the oracle's answers. -/
theorem ResAll.answer {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program} {f : Value}
    {xs : List Value} {C : Value → Prop} (h : ResAll O P f xs C) :
    ∀ n r, apply O P true n f xs = .Ok r → C r :=
  fun n r ha => h _ hT.consistentC n r (by rwa [apply_with_answer'])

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
  admissible O R.program T v = true ∧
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

/-- The value `r` of the result type `U` of a type of function values of integers and Booleans
is, where `U` is a type of function values of integers and Booleans to integers or Booleans, a
function value whose applications to values of the types of its parameters have values of the
type of its result, as `OfTy` types them without its refinements. -/
def FunInner (O : Oracle) (R : InputRead) : Ty → Value → Prop
  | .FunctionType Ts U, r => (∀ T ∈ Ts, intOrBool T = true) → intOrBool (baseTy U) = true →
    admissible O R.program (.FunctionType Ts U) r = true ∧
    (∃ ps b e, r = .ClosureV ps b e ∧
      erase_all (O.resolve_all (env_types e) (param_types ps)) = erase_all Ts) ∧
    ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts →
      ResAll O R.program r xs fun r' => OfTy R.ctors R.sorts (baseTy U) r'
  | _, _ => True

/-- The value `v` is a function value of the type `T` of function values without refinements:
a closure that, applied to values of the types of its parameters, has values of the type of its
result, as `OfTy` types them, which, where the parameters are integers or Booleans, are
function values of their type as `FunInner` types them. -/
def FunPlain (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  admissible O R.program T v = true ∧
  match T with
  | .FunctionType Ts U => (∃ ps b e, v = .ClosureV ps b e ∧
      erase_all (O.resolve_all (env_types e) (param_types ps)) = erase_all Ts) ∧
    ∀ xs, List.Forall₂ (ArgOf O R) xs Ts → ResAll O R.program v xs fun r =>
      OfTy R.ctors R.sorts (baseTy U) r ∧
        ((∀ T ∈ Ts, intOrBool T = true) → FunInner O R U r)
  | .PiType ps U => (∃ ps b e, v = .ClosureV ps b e) ∧
    ∀ xs, List.Forall₂ (ArgOf O R) xs (param_types ps) → ResAll O R.program v xs fun r =>
      OfTy R.ctors R.sorts (baseTy U) r
  | _ => False

/-- A value that Inox gives a type gives it the type without its refinements. -/
theorem has_type_base {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} {r : Value} :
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
theorem ofTy_intOrBool {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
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

/-- Integers and Booleans of a type of integers or Booleans are determined of it. -/
theorem det_intOrBool {O : Oracle} {P : Program} {env : Env} {cs : List Constructor}
    {ss : List ADTSort} {x : Value} {T : Ty} (h1 : intOrBool T = true) (h : OfTy cs ss T x) :
    O.Det (.has_type P env x T) true := by
  cases T <;> simp [intOrBool] at h1 <;> cases h
  · exact Oracle.Det.int
  · exact Oracle.Det.bool

theorem det_have_types_intOrBool {O : Oracle} {P : Program} {env : Env}
    {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ Ts, intOrBool T = true) → O.Det (.have_types P env xs Ts) true
  | [], [], .nil, _ => Oracle.Det.have_types_nil
  | _ :: _, T :: _, .cons h hs, hT =>
    Oracle.Det.have_types_cons (det_intOrBool (hT T List.mem_cons_self) h)
      (det_have_types_intOrBool hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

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

/-- The shape of a value of the integers or the Booleans is its typing, in any program and any
environment. -/
theorem det_has_shape_ib_two {O : Oracle} {P Q : Program} {env env' : Env} {T : Ty}
    (hT : intOrBool T = true) (v : Value) :
    ∃ β, O.Det (.has_shape P env v T) β ∧ O.Det (.has_type Q env' v T) β := by
  cases T <;> simp [intOrBool] at hT <;>
    exact ⟨_, Oracle.Det.leaf fun _ _ => rfl, Oracle.Det.leaf fun _ _ => rfl⟩

theorem have_shapes_ib_two {O : Oracle} {P Q : Program} {env env' : Env} :
    ∀ (vs : List Value) {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
      ∃ β, O.Det (.have_shapes P env vs Ts) β ∧ O.Det (.have_types Q env' vs Ts) β
  | [], [], _ => ⟨_, Oracle.Det.shapes_nil, Oracle.Det.have_types_nil⟩
  | [], _ :: _, _ => ⟨_, Oracle.Det.leaf fun _ _ => rfl, Oracle.Det.leaf fun _ _ => rfl⟩
  | _ :: _, [], _ => ⟨_, Oracle.Det.leaf fun _ _ => rfl, Oracle.Det.leaf fun _ _ => rfl⟩
  | v :: vs, T :: Ts, hT => by
    obtain ⟨b1, h1, h1'⟩ := det_has_shape_ib_two (O := O) (P := P) (Q := Q) (env := env)
      (env' := env') (hT T List.mem_cons_self) v
    obtain ⟨b2, h2, h2'⟩ := have_shapes_ib_two (O := O) (P := P) (Q := Q) (env := env)
      (env' := env') vs fun U hU => hT U (List.mem_cons_of_mem _ hU)
    exact ⟨b1 && b2, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2], Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1', hqa _ _ h2']⟩

theorem det_params_have_types_intOrBool {O : Oracle} {P : Program} {env : Env}
    {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {ps : List Param},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types ps) →
      (∀ T ∈ param_types ps, intOrBool T = true) → O.Det (.params_have_types P env xs ps) true
  | [], [], .nil, _ => Oracle.Det.params_nil
  | [], .Param _ _ :: _, h, _ => by simp [param_types] at h
  | _ :: _, .Param x T :: ps, .cons h hs, hT =>
    Oracle.Det.params_cons (det_intOrBool (hT T (by simp [param_types])) h)
      (det_params_have_types_intOrBool hs fun U hU => hT U (by simp [param_types, hU]))

/-- Integers and Booleans of types of integers and Booleans are of them as Inox types them. -/
theorem have_types_intOrBool {O : Oracle} (hO : O.Sound) {P : Program} (_hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts) (hT : ∀ T ∈ Ts, intOrBool T = true) :
    O.have_types P env xs Ts = true :=
  hO.det (det_have_types_intOrBool h hT)

/-- Integers and Booleans of parameters of integers and Booleans are of them as Inox types
them. -/
theorem params_have_types_intOrBool {O : Oracle} (hO : O.Sound) {P : Program} (_hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {xs : List Value} {ps : List Param}
    (h : List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types ps))
    (hT : ∀ T ∈ param_types ps, intOrBool T = true) : O.params_have_types P env xs ps = true :=
  hO.det (det_params_have_types_intOrBool h hT)

/-- A function value of a type of function values has, on arguments of the types of its
parameters, values of the type of its result. -/
theorem fht_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} {f : Value}
    {Ts : List Ty} {U : Ty} (h : O.function_has_type P env f Ts U = true) {vs : List Value}
    {fuel : Int} {r : Value} (hvs : O.have_types P env vs Ts = true)
    (ha : apply O P true fuel f vs = .Ok r) : O.has_type P env r U = true := by
  (rw [(hTW.so hO).function_has_type] at h <;> try twf)
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r
  simp only [ha, hvs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this.2.2

/-- A function value of a dependent type of function values has, on arguments of the types of
its parameters, values of the type of its result where the parameters are the arguments. -/
theorem pht_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} {f : Value}
    {ps : List Param} {U : Ty} (h : O.pi_has_type P env f ps U = true) {vs : List Value}
    {fuel : Int} {r : Value} {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs)
    (hvs : O.params_have_types P env vs ps = true) (ha : apply O P true fuel f vs = .Ok r) :
    O.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U = true := by
  (rw [(hTW.so hO).pi_has_type] at h <;> try twf)
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r bs
  simp only [ha, hbs, hvs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at this
  exact this.2.2

/-- A question that the definition of a question determined to hold needs to hold, at the values
that a function value has with answers that agree with determination, is determined to hold:
answering it otherwise changes none of these values. -/
theorem det_of_apply_with {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program}
    {q q' : Question} (hd : O.DetC QEquiv.SQ q true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {f : Value} {vs : List Value} {fuel : Int}
    {r : Value} (ha : apply_with O qa P true fuel f vs = .Ok r)
    (hne : ¬q'.IsAsm)
    (hk : ∀ qa' : Question → Bool, O.ConsistentC qa' → O.rhsWith qa' q = true →
      apply_with O qa' P true fuel f vs = .Ok r → qa' q' = true) : O.DetC QEquiv.SQ q' true :=
  hT.flip hd hqa fun qa' hqa' hag hrhs => hk qa' hqa' hrhs (by
    have hn : ∀ a, a.IsAsm → ¬QEquiv.SQ q' a := fun a ha h => hne ((sq_isAsm h).2 ha)
    rw [apply_with_congr' (qa' := qa) (fun _ =>
      ⟨fun P e p => hag _ (hn _ (by simp [Question.IsAsm])),
        fun P e p => hag _ (hn _ (by simp [Question.IsAsm]))⟩)]
    exact ha)

/-- `fht_typed`, `fht_erased` and `fht_shape` at the values of a function value with answers that
agree with determination. -/
theorem fht_with {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {f : Value} {Ts : List Ty} {U : Ty} (h : O.function_has_type P env f Ts U = true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {vs : List Value} {fuel : Int} {r : Value}
    (ha : apply_with O qa P true fuel f vs = .Ok r) :
    (O.have_shapes P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)) = true → O.has_shape P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true) ∧
    (O.have_types P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)) = true → O.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true) ∧
    (O.have_types P env vs Ts = true → O.has_type P env r U = true) := by
  have hd : O.DetC QEquiv.SQ (.function_has_type P env f Ts U) true := hTW.det hO h
  have inst : ∀ qa' : Question → Bool, O.rhsWith qa' (.function_has_type P env f Ts U) = true →
      apply_with O qa' P true fuel f vs = .Ok r →
      ((!qa' (.have_shapes P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)))) || qa' (.has_shape P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)))) &&
      (((!qa' (.have_types P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)))) || qa' (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)))) &&
        ((!qa' (.have_types P env vs Ts)) || qa' (.has_type P env r U))) = true := by
    intro qa' hr ha'
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
    have := hr vs fuel r
    simpa [ha'] using this
  refine ⟨fun hv => hTW.detC (.has_shape P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U))) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_),
    fun hv => hTW.detC (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U))) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_),
    fun hv => hTW.detC (.has_type P env r U) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_)⟩
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .have_shapes P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts))) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.1
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .have_types P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts))) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.2.1
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .have_types P env vs Ts) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.2.2

/-- Admissibility reads only the erasure of the type. -/
theorem admissible_of_erase {O : Oracle} {P : Program} {t u : Ty} {v : Value}
    (h : erase t = erase u) : admissible O P t v = admissible O P u v := by
  unfold admissible; rw [h]

theorem erase_resolve_ib {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) :
    ∀ U : Ty, intOrBool (baseTy U) = true → erase (O.resolve tys U) = erase U
  | .RefinementType x B p, h => by
    rw [hO.resolve]; simp only [erase]; exact erase_resolve_ib hO tys B h
  | .IntegerType, _ => by rw [hO.resolve]
  | .BooleanType, _ => by rw [hO.resolve]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [baseTy, intOrBool] at h

/-- A value that Inox gives its type is of it as `FunInner` types it. -/
theorem funInner_of {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {env : Env} {U : Ty}
    {r : Value} (hr : O.has_type R.program env r U = true) : FunInner O R U r := by
  cases U with
  | FunctionType Ts' U' =>
    intro hTs' hU'
    (rw [(hTW.so hO).has_type] at hr <;> try twf)
    cases r with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true] at hr
      refine ⟨?_, ⟨ps, b, e, rfl, by
        have he := hr.1.1
        simp only [decide_eq_true_eq] at he
        rw [he, Inox.Bridge.resolve_all_base hO _ fun T hT => by
          have := hTs' T hT
          cases T <;> simp_all [intOrBool, BaseTy]]⟩, fun ys hys qa hqa n r' ha => ?_⟩
      · have ha := hr.2.2
        rw [admitted_erase (u := .FunctionType Ts' U')] at ha
        · rw [hTW.admitted] at ha; exact ha
        rw [hO.resolve]
        simp only [erase]
        rw [Inox.Bridge.resolve_all_base hO _ fun T hT => by
          have := hTs' T hT
          cases T <;> simp_all [intOrBool, BaseTy], erase_resolve_ib hO _ U' hU']
      · exact ofTy_intOrBool hO hTW U' hU'
          ((fht_with hO hTW hr.1.2 hqa ha).2.2 (have_types_intOrBool hO hTW hys hTs'))
    | _ => simp at hr
  | _ => trivial

theorem closure_of_typed {v : Value} {p : List Param → Env → Prop}
    (h : ∃ ps b e, v = .ClosureV ps b e ∧ p ps e) : ∃ ps b e, v = .ClosureV ps b e :=
  let ⟨ps, b, e, hv, _⟩ := h; ⟨ps, b, e, hv⟩

theorem funTyped_funPlain {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {T : Ty} {v : Value}
    {E : List Binding} (h : FunTypedE O R E T v) : FunPlain O R T v := by
  unfold FunTypedE at h; unfold FunPlain
  obtain ⟨hadm, h⟩ := h
  refine ⟨hadm, ?_⟩
  split at h
  · obtain ⟨ps, b, e, hv, he⟩ := h.1
    simp only [env_types] at he
    rw [Inox.Bridge.resolve_all_empty hO] at he
    exact ⟨⟨ps, b, e, hv, he⟩, fun xs hxs qa hqa n r ha => ⟨(h.2 xs hxs qa hqa n r ha).1,
      fun hTs => funInner_of hO hTW ((h.2 xs hxs qa hqa n r ha).2 (have_types_intOrBool hO hTW (args_ofTy hxs) hTs))⟩⟩
  · exact ⟨closure_of_typed h.1, fun xs hxs qa hqa n r ha => (h.2 xs hxs qa hqa n r ha).1⟩
  · exact h.elim

/-- The refinements of a type that Inox gives a value hold of it. -/
theorem refHolds_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {env : Env}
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

/-- Integers are of parameters of integers. -/
theorem det_params_have_types_ints {O : Oracle} {P : Program} :
    ∀ (ps : List Param) (xs : List Value) (env : Env),
      (∀ T ∈ param_types ps, T = .IntegerType) → (∀ a ∈ xs, ∃ i, a = .IntV i) →
        xs.length = ps.length → O.Det (.params_have_types P env xs ps) true
  | [], [], _, _, _, _ => Oracle.Det.params_nil
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | .Param x T :: ps, a :: xs, env, hT, ha, hl => by
    have hT0 : T = .IntegerType := hT T (by simp [param_types])
    obtain ⟨i, rfl⟩ := ha a (by simp)
    subst hT0
    exact Oracle.Det.params_cons Oracle.Det.int (det_params_have_types_ints ps xs _
      (fun T h => hT T (by simp [param_types, h])) (fun a h => ha a (by simp [h]))
      (by simpa using hl))

theorem params_have_types_ints {O : Oracle} (hO : O.Sound) {P : Program} (_hTW : O.TypingWF P)
    (ps : List Param) (xs : List Value) (env : Env)
    (hT : ∀ T ∈ param_types ps, T = .IntegerType) (ha : ∀ a ∈ xs, ∃ i, a = .IntV i)
    (hl : xs.length = ps.length) : O.params_have_types P env xs ps = true :=
  hO.det (det_params_have_types_ints ps xs env hT ha hl)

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
  rw [fapplyA]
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

/-- Where the variables of the environment are integers that `ρ` gives, a predicate of `pShape`
has the value that `pevalE` gives it. -/
theorem eval_pevalE {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)}
    (hρ : ∀ x w, lookup_var (env_vars env) x = .Ok w → ρ.lookup x = some w ∧ ∃ i, w = .IntV i) :
    ∀ p, pShape p = true → ∀ v, eval O P true fuel env p = .Ok v →
      pevalE ρ p = some v ∧ ∀ w, v = w → (∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b :=
  fun p hp => eval_pevalV p hp fun x _ => hρ x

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

/-- A predicate of `pShape` that holds partially evaluates to `true`. -/
theorem eval_pevalV_holds {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ρ : List (Id × Value)} (p : Expr) (hp : pShape p = true)
    (hρ : ∀ x ∈ pVars p, ∀ w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ∃ i, w = .IntV i) {w : Value} (hev : eval O P true fuel env p = .Ok w)
    (hw : value_holds O P w = true) : pevalE ρ p = some (.BoolV true) := by
  have h := eval_pevalV p hp hρ _ hev
  obtain rfl : w = .BoolV true := holds_true (fun a b hab => by
    rcases h.2 _ hab with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h') hw
  exact h.1

/-- A predicate of `pShape` that holds partially evaluates to `true`. -/
theorem eval_pevalE_holds {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ρ : List (Id × Value)}
    (hρ : ∀ x w, lookup_var (env_vars env) x = .Ok w → ρ.lookup x = some w ∧ ∃ i, w = .IntV i)
    (p : Expr) (hp : pShape p = true) {w : Value} (hev : eval O P true fuel env p = .Ok w)
    (hw : value_holds O P w = true) : pevalE ρ p = some (.BoolV true) := by
  have h := eval_pevalE hρ p hp _ hev
  obtain rfl : w = .BoolV true := holds_true (fun a b hab => by
    rcases h.2 _ hab with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h') hw
  exact h.1

/-- A predicate of `pShape` that holds partially evaluates to `true`, where the variables of the
environment are integers or Booleans that `ρ` gives. -/
theorem eval_pevalEB_holds {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ρ : List (Id × Value)}
    (hρ : ∀ x w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b))
    (p : Expr) (hp : pShape p = true) {w : Value} (hev : eval O P true fuel env p = .Ok w)
    (hw : value_holds O P w = true) : pevalE ρ p = some (.BoolV true) :=
  eval_pevalVB_holds p hp (fun x _ => hρ x) hev hw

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

/-- A Boolean predicate (`qSort`) that holds partially evaluates to `true`, where its variables
have values of their sorts. -/
theorem qSort_holds (hO : O.Sound)
    (hσ : ∀ x s, σ x = some s → ∃ w, ρ.lookup x = some w ∧ SortV s w ∧
      lookup_var (env_vars env) x = .Ok w)
    {p : Expr} (hp : qSort σ p = some true) {w : Value} (hev : eval O P true fuel env p = .Ok w)
    (hw : value_holds O P w = true) : pevalE ρ p = some (.BoolV true) := by
  obtain ⟨v, pv, ⟨b, rfl⟩, ev⟩ := qSort_eval hO hσ p true hp
  rw [hev] at ev
  cases ev
  obtain rfl : b = true := by simpa [value_holds] using hw
  exact pv
end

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
      FunTyped O R T' (interpClosure T' ps b) ∧
        O.has_type R.program (.Env [] []) (interpClosure T' ps b) T' = true

/-- The type of the result of a type of function values without its refinements, and without
those of its own result where it is a type of function values. -/
def plainRes (U : Ty) : Ty :=
  match baseTy U with
  | .FunctionType Ts U' => .FunctionType Ts (baseTy U')
  | B => B

/-- The plain result type erases to the result type. -/
theorem erase_plainRes (U : Ty) : erase (plainRes U) = erase U := by
  rw [erase_baseTy U]
  unfold plainRes
  split
  · next Ts U' h => rw [h]; simp only [erase, ← erase_baseTy U']
  · rfl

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

theorem isFnTy_baseTy : ∀ U, isFnTy (baseTy U) = isFnTy U
  | .RefinementType _ B _ => by simp only [baseTy, isFnTy]; exact isFnTy_baseTy B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [baseTy]

theorem argOfs_of_base {O : Oracle} {R : InputRead} :
    ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (ArgOf O R) xs (Ts.map baseTy) → List.Forall₂ (ArgOf O R) xs Ts
  | [], [], _ => .nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, T :: _, .cons h hs =>
    .cons ⟨ofTy_of_base T h.1, fun hT => by
        rw [erase_baseTy]; exact h.2 (by rw [isFnTy_baseTy]; exact hT)⟩
      (argOfs_of_base hs)

/-- The type of function values without the refinements of its result, without the dependency
of its result on its parameters, and, where its result is not a function value, without the
refinements of its parameters. -/
def plainTy : Ty → Ty
  | .FunctionType Ts U =>
    .FunctionType (if isFunArrow (baseTy U) then Ts else Ts.map baseTy) (plainRes U)
  | .PiType ps U =>
    .FunctionType (if isFunArrow (baseTy U) then param_types ps else (param_types ps).map baseTy)
      (baseTy U)
  | T => T

/-- The plain type of a type of function values erases to it. -/
theorem erase_plainTy : ∀ T : Ty, erase (plainTy T) = erase T
  | .FunctionType Ts U => by
    simp only [plainTy, erase]
    split
    · rw [erase_plainRes]
    · rw [erase_all_map_baseTy, erase_plainRes]
  | .PiType ps U => by
    simp only [plainTy, erase, erase_params_types, ← erase_baseTy U]
    split
    · rfl
    · rw [erase_all_map_baseTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _ | .RefinementType _ _ _ | .PropType
  | .SigmaType _ _ => rfl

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
    refine ⟨.fn, fun h2 hTs hU => ?_⟩
    rw [baseTy_baseTy] at hU ⊢
    obtain ⟨ha, h3⟩ := h2 hTs hU
    refine ⟨(admissible_of_erase ?_).trans ha, h3⟩
    simp only [erase, ← erase_baseTy U']
  · exact ⟨by rw [baseTy_baseTy]; exact h1, id⟩

theorem funTyped_plain {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {T : Ty} {v : Value}
    {E : List Binding} (h : FunTypedE O R E T v) : FunPlain O R (plainTy T) v := by
  obtain ⟨hadm, h⟩ := h
  refine ⟨(admissible_of_erase (erase_plainTy T)).trans hadm, ?_⟩
  cases T
  case FunctionType Ts U =>
    refine ⟨?_, fun xs hxs qa hqa n r ha => ?_⟩
    · obtain ⟨ps, b, e, hv, he⟩ := h.1
      simp only [env_types] at he
      rw [Inox.Bridge.resolve_all_empty hO] at he
      refine ⟨ps, b, e, hv, ?_⟩
      split
      · exact he
      · rw [erase_all_map_baseTy]; exact he
    by_cases hA : isFunArrow (baseTy U) = true
    · simp only [hA, ite_true] at hxs ⊢
      have h1 := plainRes_of (O := O) (h.2 xs hxs qa hqa n r ha).1
      exact ⟨h1.1, fun hTs => h1.2 (funInner_of hO hTW
        (has_type_base hO hTW U ((h.2 xs hxs qa hqa n r ha).2 (have_types_intOrBool hO hTW (args_ofTy hxs) hTs))))⟩
    · simp only [hA] at hxs ⊢
      have h1 := plainRes_of (O := O) (h.2 xs (argOfs_of_base hxs) qa hqa n r ha).1
      refine ⟨h1.1, fun _ => ?_⟩
      unfold plainRes
      revert hA
      cases baseTy U <;> simp [isFunArrow, FunInner]
  all_goals try (simp at h; done)
  next ps U =>
    refine ⟨?_, fun xs hxs qa hqa n r ha => ?_⟩
    · obtain ⟨qs, b, e, hv, he⟩ := h.1
      refine ⟨qs, b, e, hv, ?_⟩
      rw [he]
      simp only [env_types]
      rw [Inox.Bridge.resolve_params_empty hO, erase_params_types]
      split
      · rfl
      · rw [erase_all_map_baseTy]
    by_cases hA : isFunArrow (baseTy U) = true
    · simp only [hA, ite_true] at hxs ⊢
      refine ⟨by rw [baseTy_baseTy]; exact (h.2 xs hxs qa hqa n r ha).1, fun hTs => ?_⟩
      obtain ⟨bs, -, ht⟩ := (h.2 xs hxs qa hqa n r ha).2 (params_have_types_intOrBool hO hTW (args_ofTy hxs) hTs)
      exact funInner_of hO hTW (has_type_base hO hTW U ht)
    · simp only [hA] at hxs ⊢
      refine ⟨by rw [baseTy_baseTy]; exact (h.2 xs (argOfs_of_base hxs) qa hqa n r ha).1, fun _ => ?_⟩
      revert hA
      cases baseTy U <;> simp [isFunArrow, FunInner]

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

theorem grs_length {ss : List ADTSort} {tenv : List TypeBinding} :
    ∀ {Ts Gs : List Ty}, GRs ss tenv Ts Gs → Ts.length = Gs.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ hr => by simp [grs_length hr]

theorem pht_g {O : Oracle} {fns cs ss is eqs ft} {tenv : List TypeBinding}
    {tps : List Id} {args Gs : List Ty} (hG : GRs ss tenv args Gs) (hl : tps.length = args.length)
    {vs : List Value}
    (ih : ∀ (v : Value) (T G : Ty) (vars : List Binding), v ∈ vs →
      GR ss (bind_types tps args tenv) T G → OfTy cs ss G v →
      O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) v T) true) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldOk ss tps T = true) →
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
theorem has_type_gr {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hC : ctorsPlainG cs ss = true) (k : Nat)
    (ih : ∀ (v : Value) (T G : Ty) (tenv : List TypeBinding) (vars : List Binding),
      sizeOf v < k → GR ss tenv T G → OfTy cs ss G v →
      O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T) true) :
    ∀ {tenv : List TypeBinding} {T G : Ty}, GR ss tenv T G → ∀ (v : Value) (vars : List Binding),
      sizeOf v < k + 1 → OfTy cs ss G v →
      O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T) true
  | _, _, _, .int _, _, _, _, hv => by cases hv; exact Oracle.Det.int
  | _, _, _, .bool _, _, _, _, hv => by cases hv; exact Oracle.Det.bool
  | _, _, _, .tp hl h, v, _, hk, hv =>
    Oracle.Det.tparam (by simp only [env_types]; exact hl) (has_type_gr hO hC k ih h v [] hk hv)
  | tenv, _, _, @GR.adt _ _ s args Gs hs h, v, vars, hk, hv => by
    cases hv with
    | @adt c _ _ fs vs tparams inv eq hc hsort hl hvs vtps he =>
    subst he
    simp only [sortPlainG, hsort] at hs
    split at hs <;> try (cases hs)
    next heq =>
    cases heq
    have hl' : tparams.length = args.length := by simpa using hs
    have hfs : ∀ f T, Param.Param f T ∈ fs → fieldOk ss tparams T = true := by
      have hm := (lookup_ctor_mem hc).1
      have := List.all_eq_true.mp hC _ hm
      simp only [hsort, List.all_eq_true] at this
      intro f T hp
      exact this _ hp
    refine Oracle.Det.adt hc hsort (by simp only [env_types, grs_resolve hO h]) ?_
      (fun f hf => by cases hf)
    refine pht_g h hl' (fun w U G e hw hU hwt => ih w U G _ e ?_ hU hwt) fs _ hfs hvs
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
      OfTy cs ss G v → O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T) true
  | 0, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, _, _, _, vars, hk, h, hv =>
    has_type_gr hO hC k (has_type_gr_all hO hC k) h v vars hk hv

theorem ofTys_of_pht_g {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {tenv : List TypeBinding}
    {tps : List Id} {args Gs : List Ty} (hG : GRs ss tenv args Gs) (hl : tps.length = args.length)
    {vs : List Value}
    (ih : ∀ (v : Value) (T G : Ty) (vars : List Binding), v ∈ vs →
      GR ss (bind_types tps args tenv) T G →
      O.has_type (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) v T = true →
      OfTy cs ss G v) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldOk ss tps T = true) →
      O.params_have_types (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) vs
        fs = true →
      OfTys cs ss (substParams (tps.zip Gs) fs) vs := by
  induction vs with
  | nil =>
    intro fs vars _ h
    cases fs with
    | nil => exact .nil
    | cons _ _ => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | cons v vs ihv =>
    intro fs vars hf h
    cases fs with
    | nil => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
    | cons p fs =>
    cases p with
    | Param f T =>
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simp only [substParams]
    exact .cons (ih v _ _ _ (.head _) (gr_subst hG hl T (hf f T (.head _))) h.1)
      (ihv (fun w U G e hw => ih w U G e (.tail _ hw)) fs _
        (fun g U hq => hf g U (.tail _ hq)) h.2)

/-- The values that Inox gives a type that is, in an environment of types, a type without type
parameters are of that type for `OfTy`. -/
theorem ofTy_gr {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hC : ctorsPlainG cs ss = true) (k : Nat)
    (ih : ∀ (v : Value) (T G : Ty) (tenv : List TypeBinding) (vars : List Binding),
      sizeOf v < k → GR ss tenv T G →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true → OfTy cs ss G v) :
    ∀ {tenv : List TypeBinding} {T G : Ty}, GR ss tenv T G → ∀ (v : Value) (vars : List Binding),
      sizeOf v < k + 1 →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true → OfTy cs ss G v
  | _, _, _, .int _, v, _, _, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf); cases v <;> simp at h; exact .int _
  | _, _, _, .bool _, v, _, _, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf); cases v <;> simp at h; exact .bool _
  | _, _, _, .tp hl hg, v, _, hk, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [env_types, hl] at h
    exact ofTy_gr hO hTW hC k ih hg v [] hk h
  | tenv, _, _, @GR.adt _ _ s args Gs hs hg, v, vars, hk, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ADTV c tps vs =>
      simp only at h
      split at h
      · next c' s2 fs hc =>
        split at h
        · next s' tparams inv eq hsort =>
          simp only [sortPlainG, hsort] at hs
          split at hs <;> try (cases hs)
          next heq =>
          cases heq
          have hl' : tparams.length = args.length := by simpa using hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
          obtain ⟨⟨rfl, htps⟩, hp, -⟩ := h
          have htps' : tps = erase_all Gs := by
            have h1 := @of_decide_eq_true _ (@instDecidableEqList _ (fun a b => Classical.propDecidable (a = b)) _ _) htps
            rw [grs_resolve hO hg] at h1
            exact h1
          subst htps'
          obtain ⟨_, _, _, hk'⟩ := lookup_ctor_mem hc
          cases hk'
          obtain rfl := lookup_sort_name hsort
          have hfs : ∀ f T, Param.Param f T ∈ fs → fieldOk ss tparams T = true := by
            have hm := (lookup_ctor_mem hc).1
            have := List.all_eq_true.mp hC _ hm
            simp only [hsort, List.all_eq_true] at this
            intro f T hp
            exact this _ hp
          refine OfTy.adt hc hsort (by rw [hl', grs_length hg]) ?_
          refine ofTys_of_pht_g hO hTW hg hl'
            (fun w U G e hw hU hwt => ih w U G _ e ?_ hU hwt) fs _ hfs hp
          have := List.sizeOf_lt_of_mem hw
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        · simp at h
      · simp at h
    | _ => simp at h

theorem ofTy_gr_all {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hC : ctorsPlainG cs ss = true) : ∀ (k : Nat) (v : Value) (T G : Ty)
      (tenv : List TypeBinding) (vars : List Binding), sizeOf v < k → GR ss tenv T G →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true → OfTy cs ss G v
  | 0, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, _, _, _, vars, hk, h, hv =>
    ofTy_gr hO hTW hC k (ofTy_gr_all hO hTW hC k) h v vars hk hv

/-- Inox types the values of a datatype of type arguments without type parameters, of sorts
without invariants (`groundOk`), whose fields are of `fieldOk`, as `OfTy` does. -/
theorem ofTy_ground {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hC : ctorsPlainG cs ss = true) {T : Ty} (hT : groundOk ss T = true) {v : Value}
    {vars : List Binding}
    (h : O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T = true) : OfTy cs ss T v :=
  ofTy_gr_all hO hTW hC _ v T T [] vars (Nat.lt_succ_self _) (gr_ground ss [] T hT) h

/-- The types of arguments that `OfTy` and Inox type alike where no type argument binds the
type parameters: the integers, the Booleans, the type parameters, the datatypes without
type parameters nor invariants whose fields are of them in turn, and the datatypes without
invariants of type arguments without type parameters (`groundOk`) whose fields are of
`fieldOk`. -/
def argTyOk0 (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ | .RealType | .CharType | .UnitType
  | .FPType _ _ | .RoundingModeType | .StringType => true
  | .BVType _ w => decide (0 < w)
  | .ADTType s [] => sortPlain ss s && ctorsPlain cs ss
  | .ADTType s args => groundOk ss (.ADTType s args) && ctorsPlainG cs ss
  | _ => false

/-- `argTyOk0`, and the tuples of its types. -/
def argTyOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => Ts.all (argTyOk0 cs ss)
  | T => argTyOk0 cs ss T

theorem pht_plain {O : Oracle} {fns cs ss is eqs} {vs : List Value}
    (ih : ∀ (v : Value) (T : Ty) (vars : List Binding), v ∈ vs → fieldPlain ss T = true →
      OfTy cs ss T v → O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T) true) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldPlain ss T = true) → OfTys cs ss fs vs →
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

theorem has_type_plain {O : Oracle} (hO : O.Sound) {fns cs ss is eqs}
    (hC : ctorsPlain cs ss = true) : ∀ (k : Nat) (v : Value) (T : Ty) (vars : List Binding),
      sizeOf v < k → fieldPlain ss T = true → OfTy cs ss T v →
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
      refine Oracle.Det.adt hc hs (by simp only [env_types, hO.resolve_all, erase_all]) ?_
        (fun f hf => by cases hf)
      simp only [List.zip_nil_left, Inox.Simplified.substParams_nil] at hvs
      simp only [bind_types]
      refine pht_plain (fun w U e hw hU hwt => has_type_plain hO hC k w U e ?_ hU hwt)
        fs _ hfs hvs
      have := List.sizeOf_lt_of_mem hw
      simp only [Value.ADTV.sizeOf_spec] at hk
      omega
    | _ => simp [fieldPlain] at hT

theorem pow2_eq_toNat (w : Int) : pow2 w = 2 ^ w.toNat := by
  by_cases hw : 0 ≤ w
  · exact pow2_eq hw
  · unfold pow2; rw [dite_eq_left (by omega)]; simp [show w.toNat = 0 by omega]

theorem rat_canon (q : ℚ) :
    0 < (q.den : Int) ∧ Inox.Semantics.gcd (Inox.Semantics.abs q.num) (q.den : Int) = 1 := by
  have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  refine ⟨by exact_mod_cast q.den_pos, ?_⟩
  rw [ha, Inox.Bridge.gcd_nat]
  exact_mod_cast q.reduced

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
      exact has_type_gr_all hO hT.2 _ x _ _ [] vars (Nat.lt_succ_self _)
        (gr_ground ss [] _ hT.1) h
    | nil =>
    simp only [argTyOk0, Bool.and_eq_true] at hT
    exact has_type_plain hO hT.2 _ x _ vars (Nat.lt_succ_self _) (by simp [fieldPlain, hT.1]) h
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

theorem has_type_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (_hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {vars : List Binding}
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

theorem have_types_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (_hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {vars : List Binding}
    {xs : List Value} {Ts : List Ty} (h : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts)
    (hT : ∀ T ∈ Ts, argTyOk cs ss T = true) :
    O.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs Ts = true :=
  hO.det (det_have_types_arg hO h hT)

theorem det_params_have_types_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} :
    ∀ {xs : List Value} {ps : List Param} {vars : List Binding},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types ps) →
      (∀ T ∈ param_types ps, argTyOk cs ss T = true) →
      O.Det (.params_have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs ps) true
  | [], [], _, .nil, _ => Oracle.Det.params_nil
  | [], .Param _ _ :: _, _, h, _ => by simp [param_types] at h
  | _ :: _, .Param x T :: ps, _, .cons h hs, hT =>
    Oracle.Det.params_cons (det_has_type_arg hO h (hT T (by simp [param_types])))
      (det_params_have_types_arg hO hs fun U hU => hT U (by simp [param_types, hU]))

theorem params_have_types_arg {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (_hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    {xs : List Value} {ps : List Param} {vars : List Binding}
    (h : List.Forall₂ (fun x T => OfTy cs ss T x) xs (param_types ps))
    (hT : ∀ T ∈ param_types ps, argTyOk cs ss T = true) :
    O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs ps = true :=
  hO.det (det_params_have_types_arg hO h hT)

theorem ofTy_tparam {O : Oracle} (hO : O.Sound) {P : Program} {vars : List Binding}
    {cs : List Constructor} {ss : List ADTSort} {r : Value} {a : Id}
    (h : O.has_type P (.Env [] vars) r (.TypeParameter a) = true) :
    OfTy cs ss (.TypeParameter a) r := by
  (rw [hO.has_type] at h <;> try twf)
  cases r <;> simp [env_types, lookup_type] at h
  exact .tparam _ _

theorem erase_readTy {T : Ty} (h : readTy T = true) : erase T = T := by
  cases T <;> simp_all [readTy, erase]

/-- A real whose denominator is positive and coprime with its numerator is a rational. -/
theorem rat_of_canon {n d : Int} (h0 : 0 < d) (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
    ∃ q : ℚ, n = q.num ∧ d = q.den := by
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, gcd_nat] at hg
  have hc : n.natAbs.Coprime d.toNat := by exact_mod_cast hg
  exact ⟨⟨n, d.toNat, by omega, hc⟩, rfl, hd⟩

/-- Inox types the values of scalar types as `OfTy` does. -/
theorem ofTy_readTy {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {r : Value} {T : Ty} (hT : readTy T = true)
    (h : O.has_type P env r T = true) : OfTy cs ss T r := by
  cases T <;> (simp only [readTy, decide_eq_true_eq, Bool.false_eq_true] at hT) <;>
    (rw [(hTW.so hO).has_type] at h <;> try twf) <;> cases r <;> simp at h
  · exact .int _
  · exact .bool _
  · exact .unit
  · exact .char h
  · exact .real (rat_of_canon h.1 h.2)
  · exact .str ((valid_chars_iff _).mp h)
  · obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
    exact .bv ⟨hT, h1, by rw [← pow2_eq_toNat]; exact h2⟩
  · obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := h
    exact .fp ⟨h1, by rw [← pow2_eq_toNat]; exact h2⟩ h3.symm
  · exact .rm _

/-- A datatype of type arguments without type parameters, of sorts without invariants
(`groundOk`), where the fields of the constructors are of `fieldOk`: Inox types its values as
`OfTy` does (`ofTy_ground`). -/
def groundRes (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (T matches .ADTType _ _) && groundOk ss T && ctorsPlainG cs ss

/-- A tuple of components of scalar types (`readTy`) or of datatypes of `groundRes`: Inox types its
values as `OfTy` does (`ofTy_tupRes`). -/
def tupRes (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => Ts.all fun T => readTy T || groundRes cs ss T
  | _ => false

theorem ofTys_tupRes {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} :
    ∀ {vs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, (readTy T || groundRes R.ctors R.sorts T) = true) →
      O.have_types R.program (.Env [] vars) vs Ts = true →
      OfTys R.ctors R.sorts (Ts.map (Param.Param "")) vs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    (rw [(hTW.so hO).have_types] at h <;> try twf); simp at h
  | v :: vs, T :: Ts, hT, h => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    refine .cons ?_ (ofTys_tupRes hO hTW (fun U hU => hT U (.tail _ hU)) h.2)
    have h1 := hT T (.head _)
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact ofTy_readTy hO hTW h1 h.1
    · simp only [groundRes, Bool.and_eq_true] at h1
      exact ofTy_ground hO hTW h1.2 h1.1.2 h.1

theorem erase_tupRes {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : tupRes cs ss T = true) :
    erase T = T := by
  cases T with
  | TupleType Ts =>
    simp only [tupRes, List.all_eq_true, Bool.or_eq_true] at h
    suffices ∀ Ts : List Ty, (∀ T ∈ Ts, readTy T = true ∨ groundRes cs ss T = true) →
        erase_all Ts = Ts by
      simp only [erase, this Ts h]
    intro Ts h
    induction Ts with
    | nil => simp [erase_all]
    | cons T Ts ih =>
      simp only [erase_all, ih (fun U hU => h U (.tail _ hU))]
      rcases h T (.head _) with h1 | h1
      · rw [erase_readTy h1]
      · simp only [groundRes, Bool.and_eq_true] at h1
        rw [erase_ground _ _ h1.1.2]
  | _ => simp [tupRes] at h

/-- Inox types the values of a tuple of `tupRes` as `OfTy` does. -/
theorem ofTy_tupRes {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {T : Ty} (hT : tupRes R.ctors R.sorts T = true) {v : Value}
    (h : O.has_type R.program (.Env [] vars) v T = true) : OfTy R.ctors R.sorts T v := by
  cases T with
  | TupleType Ts =>
    simp only [tupRes, List.all_eq_true] at hT
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | TupleV vs => exact .tuple (ofTys_tupRes hO hTW hT (by simpa using h))
    | _ => simp at h
  | _ => simp [tupRes] at hT

theorem primEK_of_keyRes {A : Ty} (h : keyRes A = true) : (primEK A).isSome = true := by
  cases A <;> simp_all [keyRes, primEK]

theorem readTy_of_primEK {T : Ty} (h : (primEK T).isSome = true) : readTy T = true := by
  cases T with
  | BVType sg w => cases sg <;> simp_all [primEK, readTy]
  | _ => simp_all [primEK, readTy]

theorem erase_collRes {T : Ty} (h : collRes T = true) : erase T = T := by
  cases T with
  | SetType E =>
    simp only [collRes] at h
    simp only [erase, erase_readTy (readTy_of_primEK h)]
  | MapType A B =>
    simp only [collRes, Bool.and_eq_true] at h
    simp only [erase, erase_readTy (readTy_of_primEK (primEK_of_keyRes h.1)),
      erase_readTy (readTy_of_primEK h.2)]
  | _ => simp [collRes] at h

theorem primEK_eq_ty {E : Ty} {p : PK} (h : primEK E = some p) : E = p.ty := by
  cases E with
  | BVType sg w =>
    cases sg <;> simp only [primEK] at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  | IntegerType | BooleanType | RealType => simp [primEK] at h; subst h; rfl
  | _ => simp [primEK] at h

theorem eqPrim_of_ofV {p : PK} {x : Value} (h : p.ofV x) : eqPrim x = true := by
  cases p with
  | int => obtain ⟨_, rfl⟩ := h; rfl
  | bool => obtain ⟨_, rfl⟩ := h; rfl
  | real => obtain ⟨_, _, rfl⟩ := h; rfl
  | bv s w => obtain ⟨_, rfl⟩ := h; rfl
  | str => obtain ⟨_, rfl⟩ := h; rfl

theorem ekOf_storedOk {τ : List (Id × Id)} {ds : Id → Bool} {A : Ty} {e : EK}
    (h : ekOf τ ds A = some e) : e.StoredOk A := by
  cases A with
  | IntegerType => simp only [ekOf, Option.some.injEq] at h; subst h; rfl
  | BooleanType => simp only [ekOf, Option.some.injEq] at h; subst h; rfl
  | TypeParameter a =>
    simp only [ekOf] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  | SetType A =>
    simp only [ekOf] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  | ADTType s tps =>
    cases tps with
    | nil => simp only [ekOf] at h; split at h <;> cases h; trivial
    | cons => simp [ekOf] at h
  | _ => simp [ekOf] at h

theorem EK.storedOk_erase {e : EK} {A A' : Ty} (h : e.StoredOk A) (he : erase A' = erase A) :
    e.StoredOk A' := by
  cases e with
  | prim p => exact he.trans (by have : erase A = p.ty := h; exact this)
  | _ => trivial

/-- Elements of a kind that `OfTy` finds distinct where they are primitive are distinct where
their kind is primitive. -/
theorem EK.distinct_of_ofTy {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {e : EK} {xs : List Value} (hx : ∀ x ∈ xs, Has T Cd e.lk x)
    (hn : (∀ x ∈ xs, eqPrim x = true) → xs.Nodup) : e.Distinct xs := by
  cases e with
  | prim p => exact hn fun x hx' => eqPrim_of_ofV (has_ek_pk (hx x hx'))
  | _ => trivial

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
    have hc : ¬ has_closure x = true := by
      have := hx x List.mem_cons_self
      cases x <;> simp_all [eqPrim, has_closure]
    rw [dite_eq_right hc] at h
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

/-- Inox types the values of a set or a map of `collRes` as `OfTy` does. -/
theorem ofTy_collRes {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {T : Ty} (hT : collRes T = true) {v : Value}
    (h : O.has_type R.program (.Env [] vars) v T = true) : OfTy R.ctors R.sorts T v := by
  cases T with
  | SetType E =>
    simp only [collRes] at hT
    obtain ⟨b, xs, rfl, he, hxs, fuel, hd⟩ := (has_type_set hO hTW).mp h
    refine .set (fun x hx => ofTy_readTy hO hTW (readTy_of_primEK hT) (hxs x hx)) ?_
      (nodup_of_distinct_values hO hd)
    simp only [he, env_types, resolve_empty hO]
  | MapType A B =>
    simp only [collRes, Bool.and_eq_true] at hT
    obtain ⟨kt, vt, xs, d, rfl, hek, hev, hd, hxs, fuel, hn⟩ := (has_type_map hO hTW).mp h
    refine .map
      (fun a b hm => ofTy_readTy hO hTW (readTy_of_primEK (primEK_of_keyRes hT.1)) (hxs a b hm).1)
      (fun a b hm => ofTy_readTy hO hTW (readTy_of_primEK hT.2) (hxs a b hm).2)
      (ofTy_readTy hO hTW (readTy_of_primEK hT.2) hd) ?_ ?_ (nodup_of_distinct_values hO hn)
    · simp only [hek, env_types, resolve_empty hO]
    · simp only [hev, env_types, resolve_empty hO]
  | _ => simp [collRes] at hT

/-- The sets of type parameters and of datatypes of `groundRes` without type arguments: Inox types
their values as `OfTy` does (`ofTy_setRes`). -/
def setRes (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .SetType (.TypeParameter _) => true
  | .SetType (.ADTType s []) => groundRes cs ss (.ADTType s [])
  | _ => false

theorem erase_setRes {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : setRes cs ss T = true) : erase T = T := by
  cases T with
  | SetType E =>
    cases E with
    | TypeParameter a => simp [erase]
    | ADTType s args =>
      cases args with
      | nil => simp [erase, erase_all]
      | cons _ _ => simp [setRes] at h
    | _ => simp [setRes] at h
  | _ => simp [setRes] at h

/-- Inox types the values of a set of `setRes` as `OfTy` does. -/
theorem ofTy_setRes {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {T : Ty} (hT : setRes R.ctors R.sorts T = true) {v : Value}
    (h : O.has_type R.program (.Env [] vars) v T = true) : OfTy R.ctors R.sorts T v := by
  cases T with
  | SetType E =>
    obtain ⟨b, xs, rfl, he, hxs, fuel, hd⟩ := (has_type_set hO hTW).mp h
    have hel : ∀ x ∈ xs, OfTy R.ctors R.sorts E x := by
      intro x hx
      cases E with
      | TypeParameter a => exact ofTy_tparam hO (hxs x hx)
      | ADTType s args =>
        cases args with
        | nil =>
          simp only [setRes, groundRes, Bool.and_eq_true] at hT
          exact ofTy_ground hO hTW hT.2 hT.1.2 (hxs x hx)
        | cons _ _ => simp [setRes] at hT
      | _ => simp [setRes] at hT
    refine .set hel ?_ (nodup_of_distinct_values hO hd)
    simp only [he, env_types, resolve_empty hO]
  | _ => simp [setRes] at hT

/-- The keys and values of the maps of `mapRes`: type parameters, datatypes of `groundRes` without
type arguments, integers and Booleans. -/
def elRes (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TypeParameter _ | .IntegerType | .BooleanType => true
  | .ADTType s [] => groundRes cs ss (.ADTType s [])
  | _ => false

theorem erase_elRes {cs : List Constructor} {ss : List ADTSort} {E : Ty}
    (h : elRes cs ss E = true) : erase E = E := by
  cases E with
  | TypeParameter a => simp [erase]
  | IntegerType => simp [erase]
  | BooleanType => simp [erase]
  | ADTType s args =>
    cases args with
    | nil => simp [erase, erase_all]
    | cons _ _ => simp [elRes] at h
  | _ => simp [elRes] at h

/-- Inox types the values of a type of `elRes` as `OfTy` does. -/
theorem ofTy_elRes {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {E : Ty} (hE : elRes R.ctors R.sorts E = true) {v : Value}
    (h : O.has_type R.program (.Env [] vars) v E = true) : OfTy R.ctors R.sorts E v := by
  cases E with
  | TypeParameter a => exact ofTy_tparam hO h
  | IntegerType => exact ofTy_readTy hO hTW (readTy_of_primEK (by simp [primEK])) h
  | BooleanType => exact ofTy_readTy hO hTW (readTy_of_primEK (by simp [primEK])) h
  | ADTType s args =>
    cases args with
    | nil =>
      simp only [elRes, groundRes, Bool.and_eq_true] at hE
      exact ofTy_ground hO hTW hE.2 hE.1.2 h
    | cons _ _ => simp [elRes] at hE
  | _ => simp [elRes] at hE

/-- The maps of `smMapTy` whose keys and values are of `elRes`: Inox types their values as `OfTy`
does (`ofTy_mapRes`). -/
def mapRes (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .MapType A B => smMapTy A B && elRes cs ss A && elRes cs ss B
  | _ => false

theorem erase_mapRes {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : mapRes cs ss T = true) : erase T = T := by
  cases T with
  | MapType A B =>
    simp only [mapRes, Bool.and_eq_true] at h
    simp [erase, erase_elRes h.1.2, erase_elRes h.2]
  | _ => simp [mapRes] at h

/-- Inox types the values of a map of `mapRes` as `OfTy` does. -/
theorem ofTy_mapRes {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {T : Ty} (hT : mapRes R.ctors R.sorts T = true) {v : Value}
    (h : O.has_type R.program (.Env [] vars) v T = true) : OfTy R.ctors R.sorts T v := by
  cases T with
  | MapType A B =>
    simp only [mapRes, Bool.and_eq_true] at hT
    obtain ⟨kt, vt, xs, d, rfl, hek, hev, hd, hxs, fuel, hn⟩ := (has_type_map hO hTW).mp h
    refine .map (fun a b hm => ofTy_elRes hO hTW hT.1.2 (hxs a b hm).1)
      (fun a b hm => ofTy_elRes hO hTW hT.2 (hxs a b hm).2) (ofTy_elRes hO hTW hT.2 hd) ?_ ?_
      (nodup_of_distinct_values hO hn)
    · simp only [hek, env_types, resolve_empty hO]
    · simp only [hev, env_types, resolve_empty hO]
  | _ => simp [mapRes] at hT

/-- The types of results of which the values that Inox types are of their types for `OfTy`:
the scalar types, type parameters, function values, datatypes of `groundRes` and tuples of
`tupRes`, under refinements. -/
def resTyOk (cs : List Constructor) (ss : List ADTSort) (U : Ty) : Bool :=
  match baseTy U with
  | .IntegerType | .BooleanType | .FunctionType _ _ | .TypeParameter _ => true
  | T => readTy T || groundRes cs ss T || tupRes cs ss T || collRes T || setRes cs ss T ||
    mapRes cs ss T

/-- The types of `argTyOk`, and their refinements: `OfTy` and Inox type the values of the types
they refine alike. -/
def argTyOkR (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .RefinementType _ T _ => argTyOk cs ss T
  | T => argTyOk cs ss T

/-- A type of `argTyOk0` has no refinements. -/
theorem erase_arg0 {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argTyOk0 cs ss T = true) : erase T = T := by
  cases T with
  | ADTType s args =>
    cases args with
    | nil => simp [erase, erase_all]
    | cons a as =>
      simp only [argTyOk0, Bool.and_eq_true] at h
      exact erase_ground ss _ h.1
  | _ => first | (simp [erase]; done) | simp [argTyOk0] at h

theorem erase_all_arg0 {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty}, (∀ T ∈ Ts, argTyOk0 cs ss T = true) → erase_all Ts = Ts
  | [], _ => by simp [erase_all]
  | T :: Ts, h => by
    simp only [erase_all, erase_arg0 (h T List.mem_cons_self),
      erase_all_arg0 fun U hU => h U (List.mem_cons_of_mem _ hU)]

/-- A type of `argTyOk` has no refinements. -/
theorem erase_arg {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argTyOk cs ss T = true) : erase T = T := by
  cases T with
  | TupleType Ts =>
    simp only [argTyOk, List.all_eq_true] at h
    simp only [erase, erase_all_arg0 h]
  | _ => exact erase_arg0 (by simpa [argTyOk] using h)

theorem det_has_type_argE {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding}
    {x : Value} {T : Ty}
    (h : OfTy cs ss T x) (hT : argTyOkR cs ss T = true) :
    O.Det (.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) x (erase T)) true := by
  cases T with
  | RefinementType y T0 q =>
    simp only [argTyOkR] at hT
    cases h with
    | refine h0 =>
    rw [erase, erase_arg hT]
    exact det_has_type_arg hO h0 hT
  | _ =>
    simp only [argTyOkR] at hT
    rw [erase_arg hT]
    exact det_has_type_arg hO h hT

theorem has_type_argE {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (_hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {vars : List Binding}
    {x : Value} {T : Ty}
    (h : OfTy cs ss T x) (hT : argTyOkR cs ss T = true) :
    O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) x (erase T) = true :=
  hO.det (det_has_type_argE hO h hT)

theorem det_have_types_argE {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} {vars : List Binding} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ Ts, argTyOkR cs ss T = true) →
      O.Det (.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs (erase_all Ts)) true
  | [], [], .nil, _ => by simp only [erase_all]; exact Oracle.Det.have_types_nil
  | _ :: _, T :: Ts, .cons h hs, hT => by
    simp only [erase_all]
    exact Oracle.Det.have_types_cons (det_has_type_argE hO h (hT T List.mem_cons_self))
      (det_have_types_argE hO hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

theorem have_types_argE {O : Oracle} (hO : O.Sound) {fns cs ss is eqs} (_hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {vars : List Binding}
    {xs : List Value} {Ts : List Ty} (h : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts)
    (hT : ∀ T ∈ Ts, argTyOkR cs ss T = true) :
    O.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) xs (erase_all Ts) = true :=
  hO.det (det_have_types_argE hO h hT)


/-- The types of the parameters of a type of function values that `ArgOf` arguments are of as
Inox types them: those of `argTyOkR`, and the types of function values. -/
def argFnOk (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  argTyOkR cs ss T || isFnTy T

/-- The types of function values whose values `FunRec` reads from their erased typing: of
parameters of `argFnOk`, and of results of `resTyOk`, of such types in turn. -/
def recOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (argFnOk cs ss) && resTyOk cs ss U && recOk cs ss U
  | .RefinementType _ B _ => recOk cs ss B
  | _ => true

theorem have_types_argOf {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {vars : List Binding} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (ArgOf O R) xs Ts →
      (∀ T ∈ Ts, argFnOk R.ctors R.sorts T = true) →
      O.have_types R.program (.Env [] vars) xs (erase_all Ts) = true
  | [], [], .nil, _ => by simp only [erase_all]; exact hO.have_types_of_det Oracle.Det.have_types_nil
  | _ :: _, T :: _, .cons h hs, hT => by
    simp only [erase_all]
    refine hTW.have_types_cons_up hO ?_ (have_types_argOf hO hTW hs fun U hU => hT U (List.mem_cons_of_mem _ hU))
    have h1 := hT T List.mem_cons_self
    simp only [argFnOk, Bool.or_eq_true] at h1
    by_cases hf : isFnTy T = true
    · exact h.2 hf vars
    · exact has_type_argE hO hTW h.1 (h1.resolve_right hf)

/-- A function value of a type of function values has, on arguments of the types of its
parameters without their refinements, values of the type of its result without its
refinements. -/
theorem fht_erased {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} {f : Value}
    {Ts : List Ty} {U : Ty} (h : O.function_has_type P env f Ts U = true) {vs : List Value}
    {fuel : Int} {r : Value} (hvs : O.have_types P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)) = true)
    (ha : apply O P true fuel f vs = .Ok r) : O.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true := by
  (rw [(hTW.so hO).function_has_type] at h <;> try twf)
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r
  simp only [ha, hvs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this.2.1

/-- A function value of a dependent type of function values has, on arguments of the types of
its parameters without their refinements, values of the type of its result without its
refinements. -/
theorem pht_erased {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} {f : Value}
    {ps : List Param} {U : Ty} (h : O.pi_has_type P env f ps U = true) {vs : List Value}
    {fuel : Int} {r : Value} {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs)
    (hvs : O.have_types P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)) = true) (ha : apply O P true fuel f vs = .Ok r) :
    O.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true := by
  (rw [(hTW.so hO).pi_has_type] at h <;> try twf)
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r bs
  simp only [ha, hbs, hvs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at this
  exact this.2.1

/-! ## The shapes of arguments

On arguments of the shapes of its parameter types, a function value has a value of the shape of
its result type (`has_shape`): the refinements of the fields of constructors and the invariants
of sorts don't matter there, as they don't to `OfTy`. -/

/-- A sort without type parameters, maybe with an invariant. -/
def sortShape (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ [] _ _) => true
  | _ => false

/-- The types whose values `OfTy` and `has_shape` type alike: the integers, the
Booleans and the datatypes of `sortShape`, and refinements of these. -/
def fieldShape (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s [] => sortShape ss s
  | .RefinementType _ T _ => fieldShape ss T
  | _ => false

/-- The fields of the constructors of the sorts of `sortShape` are of `fieldShape`. -/
def ctorsShape (cs : List Constructor) (ss : List ADTSort) : Bool :=
  cs.all fun | .Constructor _ s fs => !sortShape ss s || fs.all fun | .Param _ T => fieldShape ss T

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

theorem fieldShape_base {ss : List ADTSort} : ∀ {T : Ty}, fieldShape ss T = true →
    baseTy T = .IntegerType ∨ baseTy T = .BooleanType ∨
      ∃ s, baseTy T = .ADTType s [] ∧ sortShape ss s = true
  | .RefinementType _ U _, h => by
    simp only [fieldShape] at h; simp only [baseTy]; exact fieldShape_base h
  | .IntegerType, _ => .inl rfl
  | .BooleanType, _ => .inr (.inl rfl)
  | .ADTType s args, h => by
    cases args with
    | nil => exact .inr (.inr ⟨s, rfl, by simpa [fieldShape] using h⟩)
    | cons => simp [fieldShape] at h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [fieldShape] at h

theorem det_hs_baseTy {O : Oracle} {P : Program} {env : Env} {v : Value} :
    ∀ (T : Ty), O.Det (.has_shape P env v (baseTy T)) true → O.Det (.has_shape P env v T) true
  | .RefinementType _ U _, h => by
    simp only [baseTy] at h; exact Oracle.Det.hs_ref (det_hs_baseTy U h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h
  | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => h

theorem hs_fields {O : Oracle} {P' : Program} {env' : Env} {cs : List Constructor}
    {ss : List ADTSort} {vs : List Value}
    (ih : ∀ (v : Value) (T : Ty), v ∈ vs → fieldShape ss T = true →
      OfTy cs ss T v → O.Det (.has_shape P' env' v T) true) :
    ∀ (fs : List Param),
      (∀ f T, Param.Param f T ∈ fs → fieldShape ss T = true) → OfTys cs ss fs vs →
      O.Det (.have_shapes P' env' vs (param_types fs)) true := by
  induction vs with
  | nil =>
    intro fs _ h
    cases h
    exact Oracle.Det.shapes_nil
  | cons v vs ihv =>
    intro fs hf h
    cases h with
    | cons h1 hr =>
      simp only [param_types]
      exact Oracle.Det.shapes_cons (ih v _ (.head _) (hf _ _ (.head _)) h1)
        (ihv (fun w U hw => ih w U (.tail _ hw)) _ (fun f U hq => hf f U (.tail _ hq)) hr)

/-- A value of a type of `fieldShape`, as `OfTy` types it, is of its shape. -/
theorem has_shape_ofTy {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hC : ctorsShape cs ss = true) : ∀ (k : Nat) (v : Value) (T : Ty) (vars : List Binding),
      sizeOf v < k → fieldShape ss T = true → OfTy cs ss T v →
      O.Det (.has_shape (.Program fns cs ss is eqs ft) (.Env [] vars) v T) true
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, T, vars, hk, hT, h => by
    have hb := ofTy_baseTy h
    refine det_hs_baseTy T ?_
    rcases fieldShape_base hT with he | he | ⟨s, he, hs⟩ <;> rw [he] at hb ⊢
    · cases hb; exact Oracle.Det.hs_int
    · cases hb; exact Oracle.Det.hs_bool
    · cases hb with
      | @adt c _ _ fs vs tparams inv eq hc hsl hl hvs vtps hev =>
      cases tparams with
      | cons => simp [sortShape, hsl] at hs
      | nil =>
      subst hev
      have hfs : ∀ f T, Param.Param f T ∈ fs → fieldShape ss T = true := by
        have hm := (lookup_ctor_mem hc).1
        have := List.all_eq_true.mp hC _ hm
        simp only [hs, Bool.not_true, Bool.false_or, List.all_eq_true] at this
        intro f T hp
        exact this _ hp
      refine Oracle.Det.hs_adt hc hsl (by simp only [env_types, hO.resolve_all, erase_all]) ?_
      simp only [List.zip_nil_left, Inox.Simplified.substParams_nil] at hvs
      refine hs_fields (fun w U hw hU hwt => has_shape_ofTy hO hC k w U _ ?_ hU hwt)
        fs hfs hvs
      have := List.sizeOf_lt_of_mem hw
      simp only [Value.ADTV.sizeOf_spec] at hk
      omega

theorem fieldShape_baseTy {ss : List ADTSort} : ∀ {T : Ty}, fieldShape ss T = true →
    fieldShape ss (baseTy T) = true
  | .RefinementType _ U _, h => by
    simp only [fieldShape] at h; simp only [baseTy]; exact fieldShape_baseTy h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h
  | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => h

/-- A value of a type of `fieldShape`, as `OfTy` types it, is of the shape of its erasure. -/
theorem has_shape_ofTy_erase {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hC : ctorsShape cs ss = true) (v : Value) (T : Ty) (vars : List Binding)
    (hT : fieldShape ss T = true) (h : OfTy cs ss T v) :
    O.Det (.has_shape (.Program fns cs ss is eqs ft) (.Env [] vars) v (erase T)) true := by
  have e : erase (baseTy T) = baseTy T := by
    rcases fieldShape_base hT with he | he | ⟨s, he, _⟩ <;> rw [he] <;> rfl
  rw [erase_baseTy, e]
  exact has_shape_ofTy hO hC _ v _ vars (Nat.lt_succ_self _) (fieldShape_baseTy hT)
    (ofTy_baseTy h)

theorem have_shapes_ofTy {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hC : ctorsShape cs ss = true) {vars : List Binding} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ Ts, fieldShape ss T = true) →
      O.Det (.have_shapes (.Program fns cs ss is eqs ft) (.Env [] vars) xs (erase_all Ts)) true
  | [], [], .nil, _ => Oracle.Det.shapes_nil
  | _ :: _, T :: _Ts, .cons h hs, hT =>
    Oracle.Det.shapes_cons
      (has_shape_ofTy_erase hO hC _ T vars (hT T List.mem_cons_self) h)
      (have_shapes_ofTy hO hC hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

/-- A function value of a type of function values has, on arguments of the shapes of the types
of its parameters, values of the shape of the type of its result. -/
theorem fht_shape {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {f : Value} {Ts : List Ty} {U : Ty}
    (h : O.function_has_type P env f Ts U = true) {vs : List Value}
    {fuel : Int} {r : Value} (hvs : O.have_shapes P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)) = true)
    (ha : apply O P true fuel f vs = .Ok r) : O.has_shape P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true := by
  (rw [(hTW.so hO).function_has_type] at h <;> try twf)
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r
  simp only [ha, hvs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this.1

/-- The types of function values of which `ArgOf` and Inox give the arguments the same types:
of parameters of `argTyOk`, which a type of function values may refine, or, where it is not
dependent, of function values, and of a result of `resTyOk`. -/
def fnTyOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (argFnOk cs ss) && resTyOk cs ss U ||
    ctorsShape cs ss && Ts.all (fieldShape ss) && intOrBool (baseTy U) ||
    monoSortsB cs ss && Ts.all (argFnOk cs ss) && monoTy (baseTy U)
  | .PiType ps U => (param_types ps).all (argFnOk cs ss) && resTyOk cs ss U
  | _ => false

theorem ofTy_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {vars : List Binding} {r : Value}
    {U : Ty} (hU : resTyOk R.ctors R.sorts U = true) (h : O.has_type R.program (.Env [] vars) r U = true) :
    OfTy R.ctors R.sorts (baseTy U) r := by
  have hb := has_type_base hO hTW U h
  by_cases hs : readTy (baseTy U) = true
  · exact ofTy_readTy hO hTW hs hb
  by_cases hg : groundRes R.ctors R.sorts (baseTy U) = true
  · simp only [groundRes, Bool.and_eq_true] at hg
    exact ofTy_ground hO hTW hg.2 hg.1.2 hb
  by_cases ht : tupRes R.ctors R.sorts (baseTy U) = true
  · exact ofTy_tupRes hO hTW ht hb
  by_cases hc : collRes (baseTy U) = true
  · exact ofTy_collRes hO hTW hc hb
  by_cases hsr : setRes R.ctors R.sorts (baseTy U) = true
  · exact ofTy_setRes hO hTW hsr hb
  by_cases hmr : mapRes R.ctors R.sorts (baseTy U) = true
  · exact ofTy_mapRes hO hTW hmr hb
  unfold resTyOk at hU
  split at hU
  · next he => exact ofTy_intOrBool hO hTW U (by rw [he]; rfl) h
  · next he => exact ofTy_intOrBool hO hTW U (by rw [he]; rfl) h
  · next Ts U' he =>
    rw [he] at hb ⊢
    (rw [(hTW.so hO).has_type] at hb <;> try twf)
    cases r <;> simp at hb
    exact .fn
  · next a he =>
    rw [he] at hb ⊢
    exact ofTy_tparam hO hb
  · simp_all

theorem ofTy_resE {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {vars : List Binding} {r : Value}
    {U : Ty} (hU : resTyOk R.ctors R.sorts U = true)
    (h : O.has_type R.program (.Env [] vars) r (erase U) = true) :
    OfTy R.ctors R.sorts (baseTy U) r := by
  rw [erase_baseTy] at h
  by_cases hs : readTy (baseTy U) = true
  · rw [erase_readTy hs] at h
    exact ofTy_readTy hO hTW hs h
  by_cases hg : groundRes R.ctors R.sorts (baseTy U) = true
  · simp only [groundRes, Bool.and_eq_true] at hg
    rw [erase_ground _ _ hg.1.2] at h
    exact ofTy_ground hO hTW hg.2 hg.1.2 h
  by_cases ht : tupRes R.ctors R.sorts (baseTy U) = true
  · rw [erase_tupRes ht] at h
    exact ofTy_tupRes hO hTW ht h
  by_cases hc : collRes (baseTy U) = true
  · rw [erase_collRes hc] at h
    exact ofTy_collRes hO hTW hc h
  by_cases hsr : setRes R.ctors R.sorts (baseTy U) = true
  · rw [erase_setRes hsr] at h
    exact ofTy_setRes hO hTW hsr h
  by_cases hmr : mapRes R.ctors R.sorts (baseTy U) = true
  · rw [erase_mapRes hmr] at h
    exact ofTy_mapRes hO hTW hmr h
  unfold resTyOk at hU
  split at hU
  · next he =>
    rw [he] at h ⊢
    simp only [erase] at h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases r <;> simp at h
    exact .int _
  · next he =>
    rw [he] at h ⊢
    simp only [erase] at h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases r <;> simp at h
    exact .bool _
  · next Ts U' he =>
    rw [he] at h ⊢
    (rw [erase, (hTW.so hO).has_type] at h <;> try twf)
    cases r <;> simp at h
    exact .fn
  · next a he =>
    rw [he] at h ⊢
    simp only [erase] at h
    exact ofTy_tparam hO h
  · simp_all

/-- `pht_erased` and `pht_typed` at the values of a function value with answers that agree with
determination. -/
theorem pht_with {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {f : Value} {ps : List Param} {U : Ty} (h : O.pi_has_type P env f ps U = true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {vs : List Value} {fuel : Int} {r : Value}
    {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs)
    (ha : apply_with O qa P true fuel f vs = .Ok r) :
    (O.have_types P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)) = true → O.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true) ∧
    (O.params_have_types P env vs ps = true →
      O.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U = true) := by
  have hd : O.DetC QEquiv.SQ (.pi_has_type P env f ps U) true := hTW.det hO h
  have inst : ∀ qa' : Question → Bool, O.rhsWith qa' (.pi_has_type P env f ps U) = true →
      apply_with O qa' P true fuel f vs = .Ok r →
      ((!qa' (.have_types P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)))) || qa' (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)))) &&
        ((!qa' (.params_have_types P env vs ps)) ||
          qa' (.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U)) = true := by
    intro qa' hr ha'
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
    have := hr vs fuel r bs
    simp [ha', hbs] at this
    simp [this.2]
  refine ⟨fun hv => hTW.detC (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U))) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_),
    fun hv => hTW.detC (.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_)⟩
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .have_types P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps))) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.1
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .params_have_types P env vs ps) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.2

/-- A function value that Inox gives a type of `fnTyOk` is of it as `FunTyped` types it. -/
theorem funTyped_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {T : Ty} {v : Value}
    (hT : fnTyOk R.ctors R.sorts T = true) {E : List Binding}
    (h : O.has_type R.program (Env.Env [] E) v T = true) :
    FunTypedE O R E T v := by
  cases T <;> simp only [fnTyOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hT <;>
    try (cases hT; done)
  · next Ts U =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      simp only [env_types, Inox.Bridge.resolve_empty hO] at hadm
      rw [hTW.admitted] at hadm
      refine ⟨hadm, ⟨ps, b, e, rfl, hps⟩, fun xs hxs qa hqa n r ha => ?_⟩
      have F := fht_with hO hTW hf hqa ha
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO] at F
      rcases hT with (⟨hTs, hU⟩ | ⟨⟨hC, hTs⟩, hU⟩) | ⟨⟨hM, hTs⟩, hU⟩
      · exact ⟨ofTy_resE hO hTW hU (F.2.1 (have_types_argOf hO hTW hxs hTs)),
          fun hht => F.2.2 hht⟩
      · have hargs : O.have_shapes R.program (Env.Env [] E) xs (erase_all Ts) = true :=
          hO.det (have_shapes_ofTy hO hC (hxs.imp fun _ _ h => h.1) hTs)
        have hr := F.1 hargs
        rw [erase_baseTy] at hr
        refine ⟨?_, fun hht => F.2.2 hht⟩
        revert hr hU
        cases baseTy U <;> simp only [intOrBool, Bool.false_eq_true, IsEmpty.forall_iff,
          forall_const] <;> intro hr <;> simp only [erase] at hr <;>
          (rw [(hTW.so hO).has_shape] at hr <;> try twf) <;> cases r <;> simp [prim_has_type] at hr
        · exact .int _
        · exact .bool _
      · have hr := F.2.1 (have_types_argOf hO hTW hxs hTs)
        rw [erase_baseTy] at hr
        refine ⟨?_, fun hht => F.2.2 hht⟩
        have he : erase (baseTy U) = baseTy U := erase_monoTy hU
        rw [he] at hr
        exact ofTy_of_has_type hO hTW (monoSorts_of hM) (sizeOf r + 1) r _ _ (by omega) hU hr
    | _ => simp at h
  · next qs U =>
    obtain ⟨hTs, hU⟩ := hT
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      simp only [env_types, Inox.Bridge.resolve_empty hO] at hadm
      rw [hTW.admitted] at hadm
      refine ⟨hadm, ⟨ps, b, e, rfl, hps⟩, fun xs hxs qa hqa n r ha => ?_⟩
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) xs (by
        rw [Inox.Simplified.param_ids_length, ← param_types_len, hxs.length_eq])
      have he := (pht_with hO hTW hf hqa hbs ha).1 (by
        simp only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO]
        rw [erase_params_types]; exact have_types_argOf hO hTW hxs hTs)
      simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO] at he
      exact ⟨ofTy_resE hO hTW hU he, fun hpt => ⟨bs, hbs, by
        have := (pht_with hO hTW hf hqa hbs ha).2 hpt
        simpa only [env_types, env_vars] using this⟩⟩
    | _ => simp at h

/-- The type of function values `T` where the type parameters are the types of `σ`, as
`ctorTys` instantiates fields (`esubst`): without refinements and dependency. -/
def arrowAt (σ : List (Id × Ty)) (T : Ty) : Ty :=
  if isArrow T then esubst (fun x => σ.lookup x) T else T

/-- The type of the function values of a field of the type `T` of function values: `T`, or,
for a dependent type, the type without its refinements and dependency (`plainTy`). -/
def fnFieldTy : Ty → Ty
  | T@(.PiType _ _) => plainTy T
  | T => T

theorem erase_fnFieldTy (T : Ty) : erase (fnFieldTy T) = erase T := by
  cases T <;> simp only [fnFieldTy, erase_plainTy]

/-- The function values of the fields of the value `v` of a datatype of the type `T` are of the
types of their fields, where the type parameters of the sort are the type arguments of `T`
without their refinements, as `FunPlain` types them, and Inox types them at the erasure of these
types. -/
def FieldFns (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  match T, v with
  | .ADTType s Us, .ADTV c _ vs =>
    ∀ fs tparams inv eq, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      lookup_sort R.sorts s = .Ok (.Sort s tparams inv eq) →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true →
          FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) w ∧
            ∀ E, O.has_type R.program (.Env [] E) w
              (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true) fs vs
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

/-- A value of a type whose refinements mention no variable of the input in the environment
of the variables is of it in the one without variables. -/
theorem has_type_closed {O : Oracle} (_hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : List Binding} {v : Value}
    {T : Ty} (h : closedIn 100 [] T = true) (ht : O.has_type P (.Env [] E) v T = true) :
    O.has_type P (.Env [] []) v T = true :=
  has_type_closedC hTW h ht

/-- Values of the variables of the input, of their types, that make all its constraints hold
in its program. A value is of its type as Inox types it (`has_type`), in the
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
      ∀ q ∈ R.query, ∃ n, ftruth noGraph O R.program n (Env.Env [] bs) q = .Ok true

/-- The types of function values, possibly refined, whose parameters have no refinements (of
integers or Booleans, where they are dependent): under total functions, their typing gives the
termination of their values at their erasure. -/
def totalFnTy : Ty → Bool
  | .RefinementType _ B _ => totalFnTy B
  | .FunctionType As _ => As.all fun A => tyEq 100 (erase A) A
  | .PiType qs _ => (param_types qs).all intOrBool
  | _ => false

theorem erase_all_of_all : ∀ {As : List Ty}, (As.all fun A => tyEq 100 (erase A) A) = true →
    erase_all As = As
  | [], _ => rfl
  | A :: As, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [erase_all, Inox.Lowered.tyEq_eq _ _ _ h.1, erase_all_of_all h.2]

theorem totalFnTy_spec : ∀ {T : Ty}, totalFnTy T = true →
    (∃ As W, baseTy T = .FunctionType As W ∧ erase_all As = As) ∨
      ∃ qs W, baseTy T = .PiType qs W ∧ ∀ A ∈ param_types qs, intOrBool A = true
  | .RefinementType _ B _, h => by
    simp only [totalFnTy] at h; simp only [baseTy]; exact totalFnTy_spec h
  | .FunctionType As W, h => .inl ⟨As, W, rfl, erase_all_of_all h⟩
  | .PiType qs W, h => .inr ⟨qs, W, rfl, List.all_eq_true.mp h⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .ADTType _ _, h | .PropType, h | .SigmaType _ _, h => by
    simp [totalFnTy] at h

/-- The types of `vars` are those of `funTys` without their refinements (`plainTy`). Under total
functions, the function values of the variables are of types of `totalFnTy`. -/
def InputRead.funTysOk (R : InputRead) : Bool :=
  (R.vars.all fun (x, T) => match R.funTys.lookup x with
    | some T' => tyEq 100 (plainTy T') T
    | none => true) &&
  (R.vars.all fun (x, T) => !isFnTy (R.tyOf x T) || fnTyOk R.ctors R.sorts (R.tyOf x T)) &&
  R.vars.all fun (x, T) => (isFnTy (R.tyOf x T) || closedIn 100 [] (R.tyOf x T)) &&
    (!R.total || !isFnTy (R.tyOf x T) || totalFnTy (R.tyOf x T))

/-- Values of the types of the variables of the input in an environment of variables are of
them in the one without variables, where their refinements mention no variable of it
(`closedIn`), as those of the types of the values other than function values do
(`funTysOk`). -/
theorem closed_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hR : R.funTysOk = true)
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
    refine .cons ?_ (closed_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hR).2 (x, T) (hm (x, T) (by simp)))).1
    simp only [Bool.or_eq_true] at hx
    rcases h with ⟨ho, ht, hf⟩ | ⟨ht, hf⟩
    · refine .inl ⟨ho, ?_, hf⟩
      exact has_type_closed hO hTW (hx.resolve_left (by simp [hf])) ht
    · refine .inr ⟨?_, hf⟩
      unfold tyEnv
      split
      · next hc =>
        exact has_type_closed hO hTW hc ht
      · exact ht

/-- The function values of the variables of the input, of their types as Inox types them, are of
them as `FunTyped` types them, where the types are of `fnTyOk` (`funTysOk`). -/
theorem funTyped_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hR : R.funTysOk = true)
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
    refine .cons ?_ (funTyped_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).2 (x, T)
      (hm (x, T) (by simp))
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hx
    rcases h with h | ⟨ht, hf⟩
    · exact .inl h
    · exact .inr (funTyped_of_has_type hO hTW (hx.resolve_left (by simp [hf])) ht)

theorem not_ofTy_fun {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) (hT : plainTy T ≠ T) (hf : isFnTy T = false) : False := by
  cases h <;> simp_all [plainTy, isFnTy]

/-- Values of the types of the variables of the input are values of the types of `vars`. -/
theorem typed_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hR : R.funTysOk = true)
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
    refine .cons ?_ (typed_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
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
      exact h.imp id (funTyped_funPlain hO hTW)
    | some T' =>
      rw [hl, Option.getD_some] at h
      simp only [hl] at hx
      have he := Inox.Lowered.tyEq_eq _ _ _ hx
      subst he
      rcases h with h | h
      · by_cases hp : plainTy T' = T'
        · rw [hp]; exact .inl h
        · exact absurd h.1 (fun h1 => not_ofTy_fun h1 hp h.2.2)
      · exact .inr (funTyped_plain hO hTW h)

/-- What the constraint `q` is after the steps of its simplification, if they hold. -/
def InputRead.finalOf (R : InputRead) (q : Expr) : Expr :=
  match R.simps.find? (fun p => exprEq 1000 p.1 q) with
  | some (_, ss) => (Inox.LamBodies.stepsApplyXL R.ctors R.sorts R.funs R.extEq R.facts ss q).getD q
  | none => q

/-- The constraints after their simplifications. -/
def InputRead.final (R : InputRead) : List Expr := R.query.map R.finalOf

theorem finalOf_refines {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (R : InputRead) (q : Expr) :
    Inox.Closures.RefinesT O R.program R.facts q (R.finalOf q) := by
  unfold InputRead.finalOf
  split
  · next ss _ =>
    cases h : Inox.LamBodies.stepsApplyXL R.ctors R.sorts R.funs R.extEq R.facts ss q with
    | none => exact Inox.Closures.refinesT_refl
    | some e =>
      simp only [Option.getD_some]
      exact Inox.LamBodies.stepsApplyXL_refines (P := R.program) hO hTW rfl
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h]) R.facts ss q e h
  · exact Inox.Closures.refinesT_refl

/-- What the constraint `q` is after the steps of its simplification that hold, each where those
before it that hold have been taken, without the facts of the variables. -/
def InputRead.partialOf (R : InputRead) (q : Expr) : Expr :=
  match R.simps.find? (fun p => exprEq 1000 p.1 q) with
  | some (_, ss) => Inox.LamBodies.stepsPartialXL R.ctors R.sorts R.funs R.extEq [] ss q
  | none => q

/-- The types of integers, booleans, and the type parameters, which no type argument binds at the
top level of a constraint, such as the uninterpreted sorts of the input, whose values are the
integers. -/
def baseInhabited : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ => true
  | _ => false

mutual
/-- The types whose values `inhabitant` gives, at the top level of a constraint: those of
`baseInhabited`, the types of function values of integer or boolean results (a constant lambda,
whose body the type check of closures accepts), and the tuples of such types. -/
def inhabited : Ty → Bool
  | .FunctionType _ .IntegerType | .FunctionType _ .BooleanType => true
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
    ∃ r, (∀ (qa : Question → Bool) fuel vars,
        eval_with O qa P true fuel (.Env [] vars) (literalOf U) = .Ok r) ∧
      (∀ Q vars, O.Det (.has_type Q (.Env [] vars) r U) true) ∧
        ∀ Q vars, O.Det (.has_shape Q (.Env [] vars) r U) true := by
  have _ := hO
  cases U <;> simp [baseInhabited] at hU <;>
    simp only [literalOf, eval_with, Result.Ok.injEq, exists_eq_left', forall_const] <;>
    exact ⟨fun _ _ => Oracle.Det.leaf fun _ _ => rfl, fun _ _ => Oracle.Det.leaf fun _ _ => rfl⟩

mutual
/-- The value that `inhabitant` gives of an `inhabited` type is of that type, where no type
argument binds the type parameters. -/
theorem inhabitant_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hPf : Inox.Typing.PartialFns P) {T : Ty} (hT : inhabited T = true) (vars : List Binding) :
    O.has_type P (.Env [] vars) (inhabitant T) T = true := by
  cases T with
  | FunctionType Ts U =>
    have hUl : U = .IntegerType ∨ U = .BooleanType := by
      cases U <;> simp [inhabited] at hT <;> simp
    have hf : O.Det (.function_has_type P (.Env [] vars)
        (.ClosureV (Ts.map (.Param "$x")) (bodyOf U) (.Env [] [])) Ts U) true := by
      refine Oracle.Det.step fun qa hqa => ?_
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs fuel r'
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases ha : apply_with O qa P true fuel
          (.ClosureV (Ts.map (.Param "$x")) (bodyOf U) (.Env [] [])) vs = .Ok r'
      · right
        simp only [apply_with] at ha
        split at ha
        · cases ha
        · split at ha
          · by_cases hU : baseInhabited U = true
            · obtain ⟨r, hr, ht, hts⟩ := literalOf_typed hO (P := P) hU
              simp only [bodyOf, hU, ↓reduceIte] at ha
              rw [hr] at ha
              cases ha
              have hpl : erase (O.resolve [] U) = U := by
                rw [Inox.Bridge.resolve_empty hO]
                cases U <;> simp [baseInhabited] at hU <;> first | rfl
              simp only [env_types, env_vars, hpl]
              have hq := hqa _ _ (ht P vars)
              have hq' := hqa _ _ (hts P vars)
              exact ⟨.inr hq', .inr hq, .inr hq⟩
            · simp only [bodyOf, hU, Bool.false_eq_true, ↓reduceIte, eval_with] at ha
              cases ha
          · cases ha
          · cases ha
      · left; exact ha
    have hadm0 : admissible O P (O.resolve [] (.FunctionType Ts U))
        (.ClosureV (Ts.map (.Param "$x")) (bodyOf U) (.Env [] [])) = true := by
      unfold admissible
      simp only [decide_eq_true_eq]
      refine ⟨[], ?_⟩
      have hU : O.resolve [] U = U := by
        rw [hO.resolve]; rcases hUl with rfl | rfl <;> rfl
      have hb : bodyOf U = literalOf U := by
        rcases hUl with rfl | rfl <;> rfl
      have hwt : ∀ ctx, type_of P [] (env_subst O []) ctx (literalOf U) = some U := by
        intro ctx; rcases hUl with rfl | rfl <;> (unfold type_of; rfl)
      have hpl : erase U = U := by rcases hUl with rfl | rfl <;> rfl
      rw [hO.resolve, hb]
      simp [instances_ok, erase, value_checks, value_type, captured_ctx, captured_check,
        hwt, param_types_map, hU, hpl]
      rw [erase_subst_resolve_all hO [] Ts]
      simp [erase_all_erase_all]
    have hadm : admitted O P (O.resolve [] (.FunctionType Ts U))
        (.ClosureV (Ts.map (.Param "$x")) (bodyOf U) (.Env [] [])) = true :=
      admitted_of_inert hadm0 (by rcases hUl with rfl | rfl <;> rfl)
    refine hO.has_type_of_det (Oracle.Det.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, inhabitant, param_types_map, env_types, decide_true,
      hqa _ _ hf, hqa _ _ (Inox.Typing.function_terminates_of_partial_det hPf),
      Bool.and_self, hadm]
  | TupleType Ts =>
    simp only [inhabited] at hT
    have h := inhabitants_typed hO hTW hPf hT vars
    exact hTW.answer_of_step (q := .has_type _ _ _ _) fun qa hqa => by
      simp only [Oracle.rhsWith, inhabitant]; exact hqa.2 _ _ (hTW.det_have_types hO h)
  | _ =>
    refine hO.has_type_of_det (Oracle.Det.leaf fun _ _ => ?_)
    simp_all [Oracle.rhsWith, inhabited, inhabitant, env_types, lookup_type]
/-- The values that `inhabitants` gives of `inhabited` types are of those types. -/
theorem inhabitants_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hPf : Inox.Typing.PartialFns P) {Ts : List Ty} (hT : inhabitedAll Ts = true)
    (vars : List Binding) :
    O.have_types P (.Env [] vars) (inhabitants Ts) Ts = true := by
  cases Ts with
  | nil => exact hO.have_types_of_det Oracle.Det.have_types_nil
  | cons T Ts =>
    simp only [inhabitedAll, Bool.and_eq_true] at hT
    exact hTW.have_types_cons_up hO (inhabitant_typed hO hTW hPf hT.1 vars)
      (inhabitants_typed hO hTW hPf hT.2 vars)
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
  R.query.any fun q => !R.total && neverTop 1000 (R.partialOf q) || R.neEmpty q

theorem pht_inhabitants {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hPf : Inox.Typing.PartialFns P) :
    ∀ (ps : List Param) (vars : List Binding),
      ps.all (fun | .Param _ T => inhabited T) = true →
      O.params_have_types P (.Env [] vars) (ps.map fun | .Param _ T => inhabitant T) ps = true
  | [], _, _ => hO.params_of_det Oracle.Det.params_nil
  | .Param x T :: ps, vars, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons]
    exact hTW.params_cons_up hO (inhabitant_typed hO hTW hPf h.1 _)
      (pht_inhabitants hO hTW hPf ps _ h.2)

theorem never_bool {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (n : Nat) (b : Bool) (e : Expr), Inox.Closures.never n b e = true →
      ∀ v, feval noGraph O P fuel env e = .Ok v → ∃ c, v = .BoolV c
  | 0, _, _, h => by simp [Inox.Closures.never] at h
  | n + 1, b, e, h => by
    unfold Inox.Closures.never at h
    intro v hv
    split at h
    · simp only [fevalA, Result.Ok.injEq] at hv; exact ⟨_, hv.symm⟩
    · simp only [fevalA] at hv
      split at hv <;> first | (cases hv; exact ⟨_, rfl⟩) | cases hv
    · next a =>
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · exact never_bool n b a h v hv
        · cases hv
      · cases hv
      · cases hv
    · simp only [fevalA] at hv; exact Inox.Lowered.feval_and_bool _ hv
    · simp only [fevalA] at hv; exact Inox.Lowered.feval_or_bool _ hv
    · simp only [fevalA] at hv
      repeat' (first | split at hv | (cases hv; exact ⟨_, rfl⟩) | (cases hv))
    · cases h

/-- An expression of `never` doesn't hold, or doesn't fail. -/
theorem never_truth {O : Oracle} {P : Program} {fuel : Int} {env : Env} {n : Nat} {b : Bool}
    {e : Expr} (h : Inox.Closures.never n b e = true) :
    ftruth noGraph O P fuel env e ≠ .Ok b := fun ht =>
  Inox.Closures.never_sound n b e h (Inox.FMono.ftruth_bool ht (never_bool n b e h))

theorem neverTop_sound {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hPf : Inox.Typing.PartialFns P) :
    ∀ (n : Nat) (vars : List Binding) (e : Expr), neverTop n e = true →
      ∀ fuel, ftruth noGraph O P fuel (.Env [] vars) e ≠ .Ok true
  | 0, _, _, h => by simp [neverTop] at h
  | n + 1, vars, e, h => by
    unfold neverTop at h
    simp only [Bool.or_eq_true] at h
    intro fuel
    rcases h with h | h
    · exact never_truth h
    · intro hv
      split at h
      · next es =>
        obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp h
        have hb := Inox.FMono.ftruth_bool hv (fun v hv => by
          simp only [fevalA] at hv; exact Inox.Lowered.feval_and_bool _ hv)
        simp only [fevalA] at hb
        exact neverTop_sound hO hTW hPf n vars x hn fuel
          (Inox.FMono.ftruth_of_bool (Inox.Closures.eval_and_true hb x hx))
      · next q a =>
        obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hv
        simp only [fevalA] at hev
        split at hev
        · split at hev
          · obtain ⟨m, hm⟩ := Inox.Closures.vt_ftruth hO hev hvt
            exact neverTop_sound hO hTW hPf n vars a h m hm
          · cases hev
        · cases hev
        · cases hev
      · next ps body =>
        simp only [Bool.and_eq_true] at h
        rw [Inox.FMono.ftruth_forall] at hv
        have ht := (Inox.FLocal.asmC_true_iff hO).1 hv
        obtain ⟨m, hm⟩ := ht _ (fun _ => by
          simpa only [capture] using pht_inhabitants hO hTW hPf ps
            (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars)) h.1)
        simp only [ftinstanceA] at hm
        split at hm
        · exact never_truth h.2 hm
        · cases hm
        · cases hm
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

theorem empty_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} {v : Value}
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
theorem neEmpty_sound {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {vs : List Value}
    {bs : List Binding} {fuel : Int} {q : Expr} (hq : R.neEmpty q = true)
    {E : Ty → List Binding}
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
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

/-- The input has no solution where a constraint of it is, after the steps of its simplification
that hold, one that never evaluates to `true`: the steps keep the values of the constraints up to
closures, so at a Boolean they keep them; or where one is that a variable of a type of
`emptySetTy` isn't the empty set. -/
theorem no_input_solution_of_false {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (h : R.isFalse = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs ⟨hvs, _, bs, hbs, hsol⟩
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
  rw [Bool.and_eq_true] at hn
  obtain ⟨hpart, hn⟩ := hn
  have hPf : Inox.Typing.PartialFns R.program := by
    simp only [Bool.not_eq_true'] at hpart
    simp [InputRead.program, Inox.Typing.PartialFns, hpart]
  have hr : Inox.Closures.RefinesT O R.program [] q (R.partialOf q) := by
    unfold InputRead.partialOf
    split
    · exact Inox.LamBodies.stepsPartialXL_refines (P := R.program) hO hTW rfl
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
        (fun h => by simp [InputRead.program, Inox.Closures.funEq, h]) [] _ q
    · exact Inox.Closures.refinesT_refl
  obtain ⟨m, hm⟩ := hr _ _ _ (fun _ h => by simp at h) hv
  exact neverTop_sound hO hTW (P := R.program) hPf 1000 bs _ hn m hm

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
  -- a call of a function with type parameters, `((as f S) args)`
  | n + 1, .expr (.expr [.atom "as", .atom f, srt] :: a :: args) =>
    if us.contains f then
      .expr (.expr [.atom "as", .atom "@", .atom "_"] :: .atom f :: (a :: args).map (unintApps us n))
    else .expr ((.expr [.atom "as", .atom f, srt] :: a :: args).map (unintApps us n))
  | n + 1, .expr items => .expr (items.map (unintApps us n))
  | _, s => s

/-- Every call of `f` in `s`, `n` deep, is `((as f S) xs)` of variables `xs` whose sorts in
`decl` are the sorts `ps` of its parameters, and `f` is mentioned nowhere else: the type
parameters of `f` are then the sorts that they are named as, at every call. -/
def parCallsOk (f : String) (ps : List Sexp) (decl : List (String × Sexp)) : Nat → Sexp → Bool
  | 0, _ => false
  | _, .atom a => a != f
  | n + 1, .expr (.expr [.atom "as", .atom g, _] :: args) =>
    if g == f then
      args.length == ps.length && (args.zip ps).all fun
        | (.atom x, p) => decl.lookup x == some p
        | _ => false
    else args.all (parCallsOk f ps decl n)
  | n + 1, .expr items => items.all (parCallsOk f ps decl n)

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

/-- The variables that the quantifiers, lambdas and lets of `e` bind, with the types of the
parameters, `n` deep. -/
def binders : Nat → Expr → List (Id × Ty)
  | 0, _ => []
  | n + 1, e =>
    let go := binders n
    let goL (es : List Expr) := es.attach.flatMap fun ⟨x, _⟩ => go x
    match e with
    | .Forall ps b | .Lambda ps b => ps.map (fun | .Param x T => (x, T)) ++ go b
    | .Let _ a b | .Equals a b | .ExtEquals a b | .Implies a b | .PropImplies a b
    | .Assume a b | .PropAssume a b | .PropEquals a b => go a ++ go b
    | .Not a | .PropNot a => go a
    | .IfExpr c a b | .PropIf c a b => go c ++ go a ++ go b
    | .And es | .Or es | .PropAnd es | .PropOr es | .Tuple es | .ADT _ _ es
    | .FunctionInvocation _ _ es => goL es
    | .Application f es => go f ++ goL es
    | _ => []

/-- The position `p` in `s`, `n` deep, where `s` is read with the calls of the uninterpreted
functions `us` as applications (`unintApps`): an operand of such a call is one further, after the
function value that it applies. -/
def shiftPos (us : List String) : Nat → Sexp → List Nat → List Nat
  | n + 1, .expr xs, i :: p =>
    let i' := match xs with
      | .atom f :: _ => if us.contains f && 1 ≤ i then i + 1 else i
      | _ => i
    i' :: shiftPos us n (xs.getD i (.atom "")) p
  | _, _, p => p

/-- The step `s` of the simplification of `original`, with its position in `original` read with
the calls of the uninterpreted functions `us` as applications (`shiftPos`). -/
def shiftStep (us : List String) (original : Sexp) : Sexp → Sexp
  | .expr [rule, pos, sub] => match readPos pos with
    | some p => .expr [rule, .expr ((shiftPos us 1000 original p).map fun i => .atom (toString i)), sub]
    | none => .expr [rule, pos, sub]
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
      let ss := ss.map fun st => unintApps us 1000 (shiftStep us original st)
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

/-- The predicate of a refinement of a variable mentions no variable other than `x`: as `pureOver`,
with equalities, connectives, assumptions, conditionals, calls and applications. -/
def ownOnly (x : Id) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .IntegerLiteral _ | .BooleanLiteral _ => true
    | .Variable z => z == x
    | .Not a => ownOnly x n a
    | .Plus a b | .Minus a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
    | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b => ownOnly x n a && ownOnly x n b
    | .IfExpr a b c => ownOnly x n a && ownOnly x n b && ownOnly x n c
    | .And es | .Or es | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es =>
      es.all (ownOnly x n)
    | .Application f es => ownOnly x n f && es.all (ownOnly x n)
    | _ => false

/-- The sort of a nested refinement `(! (! B :var y :restrict p) :var x :restrict q)`, without its
refinements, and the variables and predicates of these, innermost first. -/
def peelRefs : Nat → Sexp → Sexp × List (String × Sexp)
  | 0, s => (s, [])
  | n + 1, s => match s with
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] =>
      let (b, rs) := peelRefs n base
      (b, rs ++ [(y, p)])
    | s => (s, [])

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

/-- The types of parameters of the dependent types that `readPiSort` reads: those that are not
tuples of function values. -/
def piParamTy (T : Ty) : Option Ty :=
  match T with
  | .TupleType Ts => if Ts.any isFnTy then none else some T
  | _ => some T

/-- `pureIn`, with selections of the components of variables and conjunctions. -/
def pureInT (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Variable z => xs.contains z
  | .TupleSelect (.Variable z) _ => xs.contains z
  | .Not a => pureInT xs a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b => pureInT xs a && pureInT xs b
  | .And es => pureInTs xs es
  | .FunctionInvocation _ _ args => pureInTs xs args
  | _ => false
where pureInTs (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => pureInT xs e && pureInTs xs es

/-- The dependent type of function values that a sort `(-> P ... U)` reads as, where the
refinement of its result mentions the variables of its parameters: a parameter
`(! Int :var x :restrict q)` is the parameter `x`, an integer refined by `q`, which mentions `x`,
the parameters before it and the integer variables `outs` of the input only, `(! Int :var x)`
the parameter `x`, an integer, and a parameter `Int` is one of a name that no predicate mentions;
parameters of other sorts are read alike, where their predicates may select components of
variables (`pureInT`). The names are distinct, and none is one of `outs`; the refinement of the result mentions them,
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
        let q' ← Inox.Input.readPure c 100 q
        -- the parameters before it
        let before := (ps.take i).filterMap fun
          | .expr (.atom "!" :: _ :: .atom ":var" :: .atom z :: _) => some z
          | _ => none
        if pureInT (x :: before ++ outs) q' then
          some (Param.Param x (.RefinementType x .IntegerType q'))
        else none
      -- parameters of other sorts, such as tuples of integers, whose refinements may select
      -- their components
      | (.expr [.atom "!", s, .atom ":var", .atom x, .atom ":restrict", q], i) => do
        let T ← piParamTy (← Inox.Input.readSortTy c [] 100 s)
        let q' ← Inox.Input.readPure c 100 q
        let before := (ps.take i).filterMap fun
          | .expr (.atom "!" :: _ :: .atom ":var" :: .atom z :: _) => some z
          | _ => none
        if pureInT (x :: before ++ outs) q' then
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
      if pureInT (y :: param_ids params ++ outs) p && (y :: param_ids params).Nodup &&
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

/-- The certificate whose input is what the encoders make of it: the definitions of the sources
of the script, among which the datatype and the functions of the encoder of bags, the encoded
constraints, and the sorts, constructors, selectors and functions of the sources. -/
def encodedInput (certificate : Sexp) : Sexp :=
  match certificate with
  | .expr sections =>
    let sdefs := sectionOf certificate "source-definitions"
    let ssyms := (sectionOf certificate "source-symbols").filter fun
      | .expr (_ :: .atom k :: _) =>
        k == "sort" || k == "constructor" || k == "selector" || k == "function" || k == "tester"
      | _ => false
    -- the bodies of the functions as the encoders make them, before their simplifications
    let bodies : List (String × Sexp) := (sectionOf certificate "input").filterMap fun
      | .expr [.atom "function", .expr (.expr [.atom "as", .atom f, _] :: _), .expr [.atom "encoded", e]]
      | .expr [.atom "function", .expr (.atom f :: _), .expr [.atom "encoded", e]] => some (f, e)
      | _ => none
    let withBody : Sexp → Sexp := fun
      | .expr [.atom d, .expr [.atom "par", tps, .expr [.atom f, ps, r, b]]] =>
        .expr [.atom d, .expr [.atom "par", tps, .expr [.atom f, ps, r, (bodies.lookup f).getD b]]]
      | .expr [.atom d, .atom f, ps, r, b] =>
        if d == "define-fun" || d == "define-fun-rec" then
          .expr [.atom d, .atom f, ps, r, (bodies.lookup f).getD b]
        else .expr [.atom d, .atom f, ps, r, b]
      | d => d
    let sdefs := sdefs.map withBody
    -- the definitions of one type parameter name it as the first datatype of one does, which
    -- renames a bound name only
    let tp0 : Option Sexp := sdefs.findSome? fun (d : Sexp) => match d with
      | .expr [.atom "declare-datatypes", _, .expr [.expr [.atom "par", .expr [t], _]]] => some t
      | _ => none
    let rename (t0 : Sexp) (d : Sexp) : Sexp := match d with
      | .expr [.atom k, .expr (.atom "par" :: .expr [t] :: rest)] =>
        if t == t0 then d else
        .expr [.atom k, .expr (.atom "par" :: .expr [t0] :: rest.map (sexpReplace [(t, t0)] 100))]
      | d => d
    let sdefs := match tp0 with
      | some t0 => sdefs.map (rename t0)
      | none => sdefs
    -- the invariant of a datatype that is a function of one parameter of the same body
    let sdefs := sdefs.map fun
      | d@(.expr [.atom "datatype-invariant",
          .expr [.atom "par", tps, .atom p, .expr (.atom sort :: _), body]]) =>
        match sdefs.findSome? (fun
          | .expr [.atom _, .expr [.atom "par", tps', .expr [.atom f, .expr [.expr [.atom p', _]], _, b]]] =>
            if tps' == tps && p' == p && b == body then some f else none
          | _ => none) with
        | some f => .expr [.atom "datatype-invariant", .atom sort, .atom f]
        | none => d
      | d => d
    let b := (sdefs.findSome? fun
      | .expr [.atom "declare-datatypes", .expr [.expr [.atom s, _]], _] => some s
      | _ => none).getD "Bag"
    .expr (sections.map fun
      | .expr (.atom "input" :: items) => .expr (.atom "input" :: items.map fun
        | .expr (.atom "definitions" :: _) => .expr (.atom "definitions" :: sdefs)
        | .expr [.atom "constraint", _, .expr [.atom "encoded", e]] =>
          .expr [.atom "constraint", e, .expr [.atom "encoded", e]]
        | .expr (.atom "symbols" :: rows) =>
          .expr (.atom "symbols" :: ssyms ++ rows.map (renameBag b 100))
        | s => s)
      | s => s)
  | s => s

/-- The element kind of a sort `s0` (peeling refinements and nested `Set` wrappers), using
datatypes of `t` not bound in `B`. -/
def elemOfSexp (t : Table) (B : List Id) : Nat → Sexp → Option EK
  | 0, _ => none
  | n + 1, s0 =>
    let s := (peelRefs 100 s0).1
    match (primTy s).bind (ekOf [] fun _ => false), s with
    | some e, _ => some e
    | none, .atom a =>
      if !B.contains a && t.kind a == "sort" then some (.data (t.id a)) else none
    | none, .expr [.atom "Set", a] => (elemOfSexp t B n a).map .set
    | none, _ => none

/-- Peel `k + 1` nested `(Set ... (Set (! base :var y :restrict p)))` wrappers from a sort Sexp. -/
def peelSetRef : Sexp → Option (Nat × Sexp × String × Sexp)
  | .expr [.atom "Set", .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]] =>
    some (0, base, y, p)
  | .expr [.atom "Set", inner] =>
    (peelSetRef inner).map fun (k, base, y, p) => (k + 1, base, y, p)
  | _ => none

/-- The `(k + 1)`-nested set type `.SetType (... (.SetType T))`. -/
def nestSetTy : Nat → Ty → Ty
  | 0, T => .SetType T
  | k + 1, T => .SetType (nestSetTy k T)

private def padA : Nat → String
  | 0 => ""
  | n + 1 => padA n ++ "a"

/-- Build the `(k + 1)`-nested universal set-membership constraint on `cur` with innermost
element predicate `e` over `y : T`, using fresh intermediate binders derived from `x` and `y`. -/
def nestSetPred (x y : Id) (T : Ty) (e : Expr) : Nat → Id → Expr
  | 0, cur => .Forall [.Param y T] (.Implies (.ElementOfSet (.Variable y) (.Variable cur)) e)
  | k + 1, cur =>
    let s := x ++ "_" ++ y ++ "_s" ++ padA k
    .Forall [.Param s (nestSetTy k T)]
      (.Implies (.ElementOfSet (.Variable s) (.Variable cur)) (nestSetPred x y T e k s))

/-- The kinds of the parameters and the results of the functions of an input (`InputRead.sigs`),
as `readInputKinds` gives them: with `setKinds`, those of the functions of sets and maps are the
kinds of sets and maps, of sets related member by member with `msets`, and with `genData`, those
of the instances of datatypes with type parameters are the kinds of their datatypes. -/
abbrev SigsAt := Bool → Bool → Bool → Except String (List (Id × List LK × LK))

/-- The input of the certificate, or why it isn't read: every definition is that of a function
over the sorts that are read, that of a datatype or that of the invariant of a datatype, which
is the function `s$inv` of the datatype `s`, and every constraint is read. The input has the
kinds of its default reading, and comes with the kinds of the other readings (`SigsAt`), which
change nothing else of it, and with the steps of its simplifications as they are written. The
input reads the steps with extensional equalities as the constraints are, so that they rewrite
the constraints that compare functions; as they are written, they rewrite only the others. -/
def readInputKinds (certificate : Sexp) :
    Except String (InputRead × SigsAt × List (Expr × List Step)) := do
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []
  -- the uninterpreted functions, which are read as variables of function values
  -- the uninterpreted functions that no definition calls, without type parameters: those
  -- that definitions call are called in the program, where they have interpretations, since
  -- a body doesn't bind variables
  let called := calledIn definitions
  let unints0 := (unintsOf definitions).filter fun (f, _, _) => !called f
  -- an uninterpreted function whose type parameters are sorts of the variables of the input,
  -- which Inox declares over the uninterpreted sorts that it mentions, and that the input only
  -- calls at these sorts (`parCallsOk`): it is the function of these sorts
  let declSorts : List (String × Sexp) := symbols.filterMap fun
    | .expr [.atom x, .atom "variable", _, _, srt] => some (x, srt)
    | _ => none
  let parUnints := definitions.filterMap fun
    | .expr [.atom "declare-fun",
        .expr [.atom "par", .expr tps, .expr [.atom f, .expr ps@(_ :: _), ret]]] =>
      if !called f && tps.all (fun tp => declSorts.any (·.2 == tp)) &&
          (input.filter fun | .expr (.atom "constraint" :: _) => true | _ => false).all
            (parCallsOk f ps declSorts 1000) then some (f, ps, ret) else none
    | _ => none
  let unints := unints0 ++ parUnints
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
  -- the kind of the elements of a sort: that of its type, or of the values of a datatype
  -- (without its refinements, which the program of the semantics doesn't type, as for the kinds
  -- of parameters and results)
  let elemOf (B : List Id) (s0 : Sexp) : Option EK := elemOfSexp t B 100 s0
  -- the kind of a sort: that of its type, or of the values of a datatype
  let kindOf (setKinds msets genData : Bool) (B : List Id) (s : Sexp) : Option LK :=
    -- floating-point numbers and rounding modes, of the kinds of their bits and of their codes
    match Inox.Input.fpSortTy s with
    | some (.FPType e w) => some (.fp e w)
    | some _ => some .rm
    | none => match primTy s, s with
    -- a signed bit-vector is a parameter or a result of the kind of its unsigned bits
    | some (.BVType true w), _ => some (.sbv w)
    | some T, _ => some (kindOfTy T)
    | none, .atom "Char" => some .char
    | none, .atom "UnitTuple" => some .unit
    | none, .atom "String" => some .prim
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
      some ((tupSortKinds (fun a => t.kind a == "sort" && !B.contains a) t.id genData 100
        (.expr (.atom "Tuple" :: xs))).getD .any)
    | none, .expr [.atom "Array", a, b] =>
      if setKinds then
        match elemOf B a, elemOf B b with
        | some k, some w => some (.map k w)
        | _, _ => some .any
      else some .any
    | none, .expr (.atom a :: _ :: _) =>
      if t.kind a == "sort" then some (if genData then .data (t.id a) else .any) else none
    | none, _ => none
  let read ← fs.mapM fun f => do
    -- the type parameter of a function is one, not the integers that the encoders take as its
    -- elements
    let body ← (readExpr { f.ctx with ints := f.tparams.isEmpty } 1000 f.body).mapError
      (s!"the body of {f.name} has `{·}`")
    -- the declared types of the parameters and the result; a sort that isn't read declares the
    -- unit type, at which the body of the function doesn't type check
    let ty := Inox.Input.readSortTy f.ctx f.tparams 100
    let pts := ((f.params.zip f.sorts).map (·.2)).map fun s => (ty s).getD .UnitType
    pure (FunDef.FunDef f.name f.tparams f.params pts ((ty f.ret).getD .UnitType) body)
  -- a refined parameter or result has the kind of its base: the program of the semantics
  -- doesn't type its functions, so that the refinement is a fact about the calls that the
  -- encoders state (the typing of a call), which the link doesn't derive from the program
  let sigsAt : SigsAt := fun setKinds msets genData => do
    let sigs ← fs.mapM fun f => do
      let ks ← f.sorts.mapM fun s =>
        orThrow (kindOf setKinds msets genData f.tparams (peelRefs 100 s).1)
          s!"a parameter of {f.name} is of a sort that isn't read"
      let k ← orThrow (kindOf setKinds msets genData f.tparams (peelRefs 100 f.ret).1)
        s!"{f.name} is of a sort that isn't read"
      pure (f.name, ks, k)
    pure (sigs ++ invs.map fun (s, _, _, _) => (s ++ "$inv", [.data s], kindOfTy .BooleanType))
  let sigs ← sigsAt false false false
  -- the invariant of the datatype `s` is the function `s$inv`, of no other name
  let invFuns ← invs.mapM fun (s, tps, p, body) => do
    if fs.any (·.name == s ++ "$inv") || (invs.filter (·.1 == s)).length != 1 then
      throw s!"the invariant of {s} has the name of another function"
    let b ← (readExpr c 1000 body).mapError (s!"the invariant of {s} has `{·}`")
    pure (FunDef.FunDef (s ++ "$inv") tps [p] [.ADTType s (tps.map .TypeParameter)] .BooleanType b)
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
    -- a sort of the input that no definition declares is a type parameter (`uninterpTy`)
    let sortTy (s : Sexp) : Option Ty := (Inox.Input.readSortTy c [] 100 s).orElse fun _ =>
      match s with
      -- the unit type, whose value is lowered to the empty tuple
      | .atom "UnitTuple" => some .UnitType
      | .atom _ => uninterpTy t s
      | _ => none
    let U ← orThrow (sortTy ret) why
    let T ← match named with
      | some nps => do
        let ts ← orThrow (nps.mapM fun (x, s) => (sortTy s).map (Param.Param x)) why
        pure (Ty.PiType ts U)
      | none => do
        let T := Ty.FunctionType (← orThrow (ps.mapM sortTy) why) U
        if closedRefs 100 T then pure T else throw why
    match plainTy T with
    | .FunctionType Ts U' =>
      if U' :: Ts |>.all fun T => isPrimTy T || isDataTy T || T matches .UnitType then
        pure (some (f, T))
      else throw why
    | _ => throw why
  -- the types of the variables of function values, whose results may be refined
  let varFunTys : List (Id × Ty) := declared.filterMap fun (x, s) =>
    -- of a refinement of a sort of function values, that sort, whose refinements `refinedVars`
    -- reads as constraints
    let s := (peelRefs 100 s).1
    match primTy s, Inox.Input.readSortTy c [] 100 s with
    | none, some (.FunctionType Ts U) =>
      if closedRefs 100 (.FunctionType Ts U) then some (x, .FunctionType Ts U)
      else (readPiSort c (declared.filterMap fun (o, s') => match primTy s' with
        | some .IntegerType => some o
        | _ => none) s).map fun T => (x, T)
    | none, some (.PiType _ _) =>
      (readPiSort c (declared.filterMap fun (o, s') => match primTy s' with
        | some .IntegerType => some o
        | _ => none) s).map fun T => (x, T)
    | _, _ => none
  -- a variable of a refinement of a primitive sort whose predicate mentions its own variable only
  -- is read as a variable of the sort, and its refinement as a constraint of the input,
  -- `(let y x p)`: the values of the refined sort are those of the sort where the constraint holds
  let refinedVars : List (String × Ty × Expr) := declared.filterMap fun (x, s) => match s with
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] =>
      let simple := match primTy base, (readExpr c 1000 p).toOption with
        | some T, some e => if pureOver y e then some (x, T, .Let y (.Variable x) e) else none
        | _, _ => none
      simple <|>
        -- a refinement of a refinement, of a datatype or of function values, or whose predicate
        -- has equalities, connectives, assumptions, calls or applications, as the conjunction of
        -- the constraints of its refinements
        let (b, rs) := peelRefs 100 s
        let T? := match primTy b with
          | some T => some T
          | none => match Inox.Input.readSortTy c [] 100 b with
            | some (.ADTType a []) => some (.ADTType a [])
            | some (.FunctionType Ts U) => some (plainTy (.FunctionType Ts U))
            | some (.PiType ps U) => some (plainTy (.PiType ps U))
            | _ => none
        match T?, rs.mapM fun (y, p) => do
            let e ← (readExpr c 1000 p).toOption
            if ownOnly y 100 e then some (Expr.Let y (.Variable x) e) else none with
        | some T, some es => some (x, T, .And es)
        | _, _ => none
    -- a set of such elements, as a set of the base sort whose members satisfy the predicate,
    -- `(forall ((y B)) (=> (member y x) p))` (including arbitrary-depth nested `(Set ...)`)
    | .expr [.atom "Set", _] =>
      match peelSetRef s with
      | some (k, base, y, p) =>
        match primTy base, (readExpr c 1000 p).toOption with
        -- but where the predicate is `false` at depth 0, which `neEmpty` reads as the empty set
        | some T, some e =>
          if pureOver y e && (0 < k || !(e matches .BooleanLiteral false)) then
            some (x, nestSetTy k T, nestSetPred x y T e k x)
          else none
        | _, _ => none
      | none => none
    | _ => none
  let vars ← (declared ++ unintVars).mapM fun (x, s) =>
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
        -- a function of other parameters or results than `isFunTy` reads, such as a function
        -- that takes functions: the links don't relate it to the query, whose lowering is then
        -- trusted
        | some (.FunctionType Ts U) => pure (x, plainTy (.FunctionType Ts U))
        -- and a dependent function, whose refinements `readPiSort` reads where it can
        | some (.PiType ps U) => pure (x, plainTy (.PiType ps U))
        -- a dependent tuple is a tuple of the base types of its components, without their
        -- refinements: the input is then that of more values
        | some (.SigmaType ps U) =>
          pure (x, .TupleType ((param_types ps ++ [U]).map fun T => plainTy (baseTy T)))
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
  -- where the solver compares functions by their values, an equality of values of a type that
  -- contains functions is extensional, a proposition (`Inox.PropRead.propify`)
  let extEq := !(sectionOf certificate "simplifications").contains
    (.expr [.atom "function-equality", .atom "none"])
  let ctors : List Constructor := sorts.flatMap fun (s, _, cs) => cs.map fun (c, ps) => .Constructor c s ps
  let fnRets : List (Id × Ty) := fs.filterMap fun f =>
    (Inox.Input.readSortTy f.ctx f.tparams 100 f.ret).map (f.name, ·)
  -- the parameters of the functions, of their types
  let paramTys (ps : List Id) (f : Inox.Input.Fun) : List (Id × Ty) :=
    ps.zip f.sorts |>.filterMap fun (x, s) => (Inox.Input.readSortTy f.ctx f.tparams 100 s).map (x, ·)
  -- the functions whose bodies are propositions, whose calls are then propositions too
  let props := Inox.PropRead.propFuns extEq ctors fnRets
    ((read.zip fs).map fun (d, f) => match d with
      | .FunDef g _ ps _ _ b => (g, paramTys ps f, b)) (fs.length + 1) []
  -- every expression is read with the connectives over propositions as propositional ones, and
  -- with extensional equalities where `extEq`
  let prop (Γ : List (Id × Ty)) (e : Expr) : Expr :=
    Inox.PropRead.propify extEq ctors fnRets props 1000 Γ e
  let Γq := vars ++ funTys.map fun (f, T) => (f, plainTy T)
  let read := (read.zip fs).map fun (d, f) => match d with
    | .FunDef g tps ps pts r b => FunDef.FunDef g tps ps pts r (prop (paramTys ps f) b)
  -- the steps of a simplification are read as the constraint is, the variables that their
  -- quantifiers and lambdas bind of the types of their parameters
  let propSimp : Expr × List Step → Expr × List Step := fun (e, ss) =>
    let Γs := Γq ++ (e :: ss.map (·.result)).flatMap (binders 1000)
    (prop Γq e, ss.map fun s => { s with result := prop Γs s.result })
  pure ({
      funs := read ++ invFuns,
      query := (query ++ refinedVars.map (·.2.2)).map (prop Γq), unintTys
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
      -- the functions are total where the front-end has checked that nothing fails or diverges
      total := (sectionOf certificate "simplifications").contains
        (.expr [.atom "function-types", .atom "total"])
      simps := (readSimps certificate us c encs).map propSimp
      funTys := (funTys ++ varFunTys).filter fun (_, T) => !tyEq 100 (plainTy T) T
      -- the types of the typing symbols of the query are those of the sources, whose sorts
      -- are named as the source symbols name them
      sortTy := fun s => ((Inox.Input.readSortTy c [] 100 s).orElse fun _ =>
        Inox.Input.readSortTy
          ⟨unintTable us (sectionOf certificate "source-symbols"), "Int", true, []⟩ [] 100 s).orElse
        -- an uninterpreted sort, which Inox reads as a type parameter, as the variables of
        -- the input are read
        fun _ => uninterpTy t s },
    sigsAt, readSimps certificate us c encs)

/-- The input of the certificate (`readInputKinds`), with the kinds of the reading `setKinds`,
`msets`, `genData` (`SigsAt`), and, without `propSteps`, the steps of its simplifications as they
are written. -/
def readInput (certificate : Sexp) (setKinds : Bool := false) (msets : Bool := false)
    (genData : Bool := false) (propSteps : Bool := true) : Except String InputRead := do
  let (R, sigsAt, plain) ← readInputKinds certificate
  let R := if propSteps then R else { R with simps := plain }
  if setKinds || msets || genData then
    let sigs ← sigsAt setKinds msets genData
    pure { R with sigs, reading := (setKinds, msets, genData) }
  else pure R

/-- The readings of an input differ in their kinds and the steps of its simplifications only. -/
theorem readInput_sigs {certificate : Sexp} {sk ms gd ps : Bool} {R : InputRead}
    (h : readInput certificate sk ms gd ps = .ok R) :
    ∃ R0, readInput certificate = .ok R0 ∧
      R = { R0 with sigs := R.sigs, simps := R.simps, reading := R.reading } := by
  unfold readInput at h ⊢
  cases hk : readInputKinds certificate with
  | error e => rw [hk] at h; cases h
  | ok p =>
    obtain ⟨R0, sigsAt, plain⟩ := p
    rw [hk] at h
    refine ⟨R0, rfl, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases hs : sigsAt sk ms gd with
      | error e => rw [hs] at h; cases h
      | ok sigs => rw [hs] at h; cases h; cases ps <;> rfl
    · cases h; cases ps <;> rfl

end Inox.Joined
