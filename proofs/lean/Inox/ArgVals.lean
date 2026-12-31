/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.IterFix
public import Inox.Encoded
public import Inox.Lowered.Kinds
public import Inox.FMono
public import Inox.QEquiv
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Values that Inox types, as arguments of function values

`ArgV O P T v` says that `v` is a value of the closed type `T`, without its refinements, as far as the
semantics tells: the typing of `v` isn't determined to be false. That is what the values of the
parameters of a quantifier are, whose instances the semantics skips otherwise. At the types whose
values are then of type-checked closures (`tcvTy`), a function value of the link that takes values
of `T` gives values of its result type at them (`ResOf`): the steps of the simplifications in the
bodies of definitions take the applications of function values as values of their types
(`Inox.Steps.Exact.appTy`). The values of a type are those of `OfTy`.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The sorts of the program. -/
def pSs : Program → List ADTSort
  | .Program _ _ ss _ _ _ => ss

/-- The constructors of the program. -/
def pCs : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The sort `s` has a custom equality. -/
def sortEq (ss : List ADTSort) (s : Id) : Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ _ _ eq) => eq.isSome
    | _ => false

mutual
/-- A type of values with an equality, whatever the type parameters stand for: of scalars, of tuples,
sets, bags and maps of such types, and of datatypes with an equality of their own. The semantics asks
it of the elements of bags in what function values capture. -/
def bagTy (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType Ts => bagTys ss Ts
  | .SetType T | .BagType T => bagTy ss T
  | .MapType K V => bagTy ss K && bagTy ss V
  | .ADTType s _ => sortEq ss s
  | .RefinementType _ T _ => bagTy ss T
  | .SigmaType ps U => bagPs ss ps && bagTy ss U
  | _ => false
/-- `bagTy` of each type. -/
def bagTys (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => bagTy ss T && bagTys ss Ts
/-- `bagTy` of the type of each parameter. -/
def bagPs (ss : List ADTSort) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => bagTy ss T && bagPs ss ps
end

mutual
/-- The types without propositions and invalid sizes, given the sorts `E` whose fields are of such
types, and bags of elements without an equality (`bagTy`). Where `b` is `false`, their values keep no
sets, bags or maps either, but for what function values capture. -/
def tcvTyC (b : Bool) (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .TypeParameter _ => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => decide (1 ≤ e ∧ 2 ≤ s)
  | .TupleType Ts => tcvTysC b ss E Ts
  | .ADTType s tps => decide (s ∈ E) && (match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => tparams.length == tps.length
      | _ => false) && tcvTysC b ss E tps
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ T _ => tcvTyC b ss E T
  | .SetType T => b && tcvTyC b ss E T
  | .BagType T => b && (tcvTyC b ss E T && bagTy ss T)
  | .MapType K V => b && (tcvTyC b ss E K && tcvTyC b ss E V)
  | _ => false
/-- `tcvTyC` of each type. -/
def tcvTysC (b : Bool) (ss : List ADTSort) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => tcvTyC b ss E T && tcvTysC b ss E Ts
end

/-- The sort `s` has no equality of its own, and the fields of its constructors are of `tcvTyC` types,
given the sorts `E`. -/
def sortFieldsTcv (b : Bool) (cs : List Constructor) (ss : List ADTSort) (E : List Id)
    (s : Id) : Bool :=
  !sortEq ss s && cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (tcvTyC b ss E)

/-- Removes, `k` times, the sorts of `E` whose fields are not of `tcvTy` types given `E`. -/
def tcvSortsIter (b : Bool) (cs : List Constructor) (ss : List ADTSort) :
    Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => tcvSortsIter b cs ss k (E.filter (sortFieldsTcv b cs ss E))

/-- `tcvSortsIter`, which stops where a round removes nothing. -/
def tcvSortsIterOnce (b : Bool) (cs : List Constructor) (ss : List ADTSort) (k : Nat) (E : List Id) : List Id :=
  Inox.Joined.filterIter (sortFieldsTcv b cs ss) k E

@[csimp] theorem tcvSortsIter_eq_once : @tcvSortsIter = @tcvSortsIterOnce := by
  funext b cs ss k E
  exact Inox.Joined.filterIter_eq (g := tcvSortsIter b cs ss) (fun _ => rfl) (fun _ _ => rfl) k E

/-- Sorts whose fields are of `tcvTy` types given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def tcvSortsC (b : Bool) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let E := tcvSortsIter b cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if E.all (sortFieldsTcv b cs ss E) then E else []

/-- The types whose values, as Inox types them, are of type-checked closures (`tcv_of_typed`). -/
abbrev tcvTy := tcvTyC true

/-- `tcvTy` of each type. -/
abbrev tcvTys := tcvTysC true

/-- The sorts whose fields are of `tcvTy` types. -/
abbrev tcvSorts := tcvSortsC true

end Inox.Joined

namespace Inox.Simplified

open Inox.Semantics Inox.Joined

mutual
/-- The type `T` where the type parameters of `σ` are their types, through all the types it is
made of. -/
def substTy (σ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (σ.lookup a).getD (.TypeParameter a)
  | .ADTType s args => .ADTType s (substTys σ args)
  | .TupleType Ts => .TupleType (substTys σ Ts)
  | .SetType T => .SetType (substTy σ T)
  | .BagType T => .BagType (substTy σ T)
  | .MapType K V => .MapType (substTy σ K) (substTy σ V)
  | .FunctionType Ts U => .FunctionType (substTys σ Ts) (substTy σ U)
  | .RefinementType x T p => .RefinementType x (substTy σ T) p
  | .PiType ps U => .PiType (substPs σ ps) (substTy σ U)
  | .SigmaType ps U => .SigmaType (substPs σ ps) (substTy σ U)
  | T => T
/-- The types `Ts` where the type parameters of `σ` are their types. -/
def substTys (σ : List (Id × Ty)) : List Ty → List Ty
  | [] => []
  | T :: Ts => substTy σ T :: substTys σ Ts
/-- The parameters `ps` where the type parameters of `σ` are their types. -/
def substPs (σ : List (Id × Ty)) : List Param → List Param
  | [] => []
  | .Param f T :: ps => .Param f (substTy σ T) :: substPs σ ps
end

/-- The fields `fs` where the type parameters of `σ` are their types. -/
def substParams (σ : List (Id × Ty)) : List Param → List Param
  | [] => []
  | .Param f T :: fs => .Param f (substTy σ T) :: substParams σ fs

mutual
theorem substTy_nil : ∀ T : Ty, substTy [] T = T
  | .TypeParameter a => by simp [substTy]
  | .ADTType s args => by simp only [substTy, substTys_nil args]
  | .TupleType Ts => by simp only [substTy, substTys_nil Ts]
  | .SetType T => by simp only [substTy, substTy_nil T]
  | .BagType T => by simp only [substTy, substTy_nil T]
  | .MapType K V => by simp only [substTy, substTy_nil K, substTy_nil V]
  | .FunctionType Ts U => by simp only [substTy, substTys_nil Ts, substTy_nil U]
  | .RefinementType _ T _ => by simp only [substTy, substTy_nil T]
  | .PiType ps U => by simp only [substTy, substPs_nil ps, substTy_nil U]
  | .SigmaType ps U => by simp only [substTy, substPs_nil ps, substTy_nil U]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem substTys_nil : ∀ Ts : List Ty, substTys [] Ts = Ts
  | [] => rfl
  | T :: Ts => by simp only [substTys, substTy_nil T, substTys_nil Ts]
theorem substPs_nil : ∀ ps : List Param, substPs [] ps = ps
  | [] => rfl
  | .Param _ T :: ps => by simp only [substPs, substTy_nil T, substPs_nil ps]
end

theorem substParams_nil : ∀ fs : List Param, substParams [] fs = fs
  | [] => rfl
  | .Param _ T :: fs => by simp [substParams, substTy_nil T, substParams_nil fs]

/-- An integer, a Boolean, a real, a bit-vector, a string or a value of a type parameter: a value
that the equality of the semantics compares as a value. -/
def eqPrim : Value → Bool
  | .IntV _ | .BoolV _ | .RealV _ _ | .BVV _ _ _ | .StringV _ | .GenericV _ _ => true
  | _ => false

mutual
/-- `v` is a value of the type `T` for the constructors `cs` and the sorts `ss`: an integer, a
boolean, a real, a bit-vector, a construction of a datatype, of the type arguments of the
type without their refinements, as Inox's evaluator builds it, whose fields are of their types, where the type parameters of the datatype are its type
arguments, or an integer of a type parameter. -/
inductive OfTy (cs : List Constructor) (ss : List ADTSort) : Ty → Value → Prop where
  | int (i : Int) : OfTy cs ss .IntegerType (.IntV i)
  | bool (b : Bool) : OfTy cs ss .BooleanType (.BoolV b)
  | real {n d : Int} (h : ∃ q : _root_.Rat, n = q.num ∧ d = q.den) :
      OfTy cs ss .RealType (.RealV n d)
  | adt {c s : Id} {tps : List Ty} {fs : List Param} {vs : List Value} {tparams : List Id}
      {inv eq : Option Id} (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
      (hs : lookup_sort ss s = .Ok (.Sort s tparams inv eq)) (hl : tparams.length = tps.length)
      (hvs : OfTys cs ss (substParams (tparams.zip tps) fs) vs) {vtps : List Ty}
      (he : erase_all tps = vtps := by rfl) :
      OfTy cs ss (.ADTType s tps) (.ADTV c vtps vs)
  | bv {s : Bool} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      OfTy cs ss (.BVType s w) (.BVV s w x)
  /-- A character: of a code below `2 ^ 16`. -/
  | char {c : Int} (h : 0 ≤ c ∧ c < 65536) : OfTy cs ss .CharType (.CharV c)
  /-- The value of the unit type. -/
  | unit : OfTy cs ss .UnitType .UnitV
  /-- A floating-point number: of bits below `2 ^ (e + s)`, canonical (no NaN other than the
  NaN of the semantics), as Inox types it, of a format of at least one exponent bit and two
  significand bits. -/
  | fp {e s x : Int} (h : 0 ≤ x ∧ x < 2 ^ (e + s).toNat) (hc : fp_canonical e s x = x)
      (hf : 1 ≤ e ∧ 2 ≤ s) :
      OfTy cs ss (.FPType e s) (.FPV e s x)
  /-- A rounding mode. -/
  | rm (m : RoundingMode) : OfTy cs ss .RoundingModeType (.RoundingModeV m)
  /-- A string: of characters of codes below `196608`, as Inox types them. -/
  | str {xs : List Int} (h : ∀ c ∈ xs, 0 ≤ c ∧ c < 196608) : OfTy cs ss .StringType (.StringV xs)
  /-- A value of a type parameter that no type argument binds, such as an uninterpreted sort of
  the input: an integer, as Inox types it. -/
  | tparam (a : Id) (i : Int) : OfTy cs ss (.TypeParameter a) (.GenericV a i)
  /-- A value of a refinement type: of the type it refines. Whether the predicate holds of it is
  what `has_type` checks. -/
  | refine {x : Id} {T : Ty} {p : Expr} {v : Value} (h : OfTy cs ss T v) :
      OfTy cs ss (.RefinementType x T p) v
  /-- A function value: a closure. What its applications are is what `has_type` checks. -/
  | fn {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env} :
      OfTy cs ss (.FunctionType Ts U) (.ClosureV ps b e)
  /-- A function value of a dependent type: a closure. What its applications are is what
  `has_type` checks. -/
  | pi {qs : List Param} {U : Ty} {ps : List Param} {b : Expr} {e : Env} :
      OfTy cs ss (.PiType qs U) (.ClosureV ps b e)
  /-- A set: of elements of the type of its elements, and of a stored type of the erasure of
  that type, as Inox types it, of distinct elements where they are integers, Booleans, reals or
  bit-vectors, which the equality of the semantics compares as values. -/
  | set {A A' : Ty} {xs : List Value} (h : ∀ x ∈ xs, OfTy cs ss A x) (he : erase A' = erase A)
      (hn : (∀ x ∈ xs, eqPrim x = true) → xs.Nodup) :
      OfTy cs ss (.SetType A) (.SetV A' xs)
  /-- A map: of keys and values of the types of its keys and its values, and a default of the
  type of its values, and of stored types of the erasures of those types, as Inox types it, of
  distinct keys where they are integers, Booleans, reals or bit-vectors. -/
  | map {A B A' B' : Ty} {es : List MapEntry} {d : Value}
      (hk : ∀ k w, MapEntry.MapEntry k w ∈ es → OfTy cs ss A k)
      (hw : ∀ k w, MapEntry.MapEntry k w ∈ es → OfTy cs ss B w) (hd : OfTy cs ss B d)
      (hek : erase A' = erase A) (hew : erase B' = erase B)
      (hn : (∀ k ∈ map_keys es, eqPrim k = true) → (map_keys es).Nodup) :
      OfTy cs ss (.MapType A B) (.MapV A' B' es d)
  /-- A tuple: of components of the types of its components, as fields without names. -/
  | tuple {Ts : List Ty} {vs : List Value} (h : OfTys cs ss (Ts.map (Param.Param "")) vs) :
      OfTy cs ss (.TupleType Ts) (.TupleV vs)
  /-- A pair of a dependent type: a tuple of components of the types of its parameters and of
  its last component. Its dependency and refinements are what `has_type` checks. -/
  | sigma {ps : List Param} {U : Ty} {vs : List Value} (h : OfTys cs ss (ps ++ [.Param "" U]) vs) :
      OfTy cs ss (.SigmaType ps U) (.TupleV vs)
  /-- A bag: of elements of the type of its elements. -/
  | bag {A A' : Ty} {xs : List BagEntry} (h : ∀ x k, BagEntry.BagEntry x k ∈ xs → OfTy cs ss A x) :
      OfTy cs ss (.BagType A) (.BagV A' xs)
  /-- A proposition. What it states is what `has_type` checks. -/
  | prop {e : Expr} {env : Env} : OfTy cs ss .PropType (.PropV e env)
/-- The values `vs` are of the types of the fields `fs`, position by position. -/
inductive OfTys (cs : List Constructor) (ss : List ADTSort) :
    List Param → List Value → Prop where
  | nil : OfTys cs ss [] []
  | cons {f : Id} {T : Ty} {fs : List Param} {v : Value} {vs : List Value} (h : OfTy cs ss T v)
      (hr : OfTys cs ss fs vs) : OfTys cs ss (.Param f T :: fs) (v :: vs)
end

/-- The constructors of a program. -/
def ctorsOf : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The sorts of a program. -/
def sortsOf : Program → List ADTSort
  | .Program _ _ ss _ _ _ => ss

/-- The datatypes of the constructors at the type arguments of the instances, with the kinds of
their fields, the type arguments of each instance, and the dispatcher of the function values of each
function type whose results are of its type, and the kinds of the arguments and of the results of each
dispatcher. -/
structure KindTab where
  kinds : Id → List Ty → Option (Id × List Lowered.LK)
  targs : Id → List Ty
  resFns : Ty → Option Id
  apps : Id → Option (List Lowered.LK × Lowered.LK)

/-- The kinds of the fields of the constructor `c` of the instance `s`. -/
def KindTab.at (K : KindTab) (c s : Id) : Option (List Lowered.LK) :=
  match K.kinds c (K.targs s) with
  | some (s', ks) => if s' == s then some ks else none
  | none => none

theorem KindTab.at_of {K : KindTab} {c s : Id} {tps : List Ty} {ks : List Lowered.LK}
    (h : K.kinds c tps = some (s, ks)) (ht : K.targs s = tps) : K.at c s = some ks := by
  simp [KindTab.at, ht, h]

/-- The value `v` is an integer or a Boolean, or a value of a closed type of `tcvTy`, as far as Inox
types it: at the type without its refinements. -/
inductive ArgV (O : Oracle) (P : Program) : Ty → Value → Prop
  | int (i : Int) : ArgV O P .IntegerType (.IntV i)
  | bool (b : Bool) : ArgV O P .BooleanType (.BoolV b)
  | typed {T : Ty} {v : Value} {env : Env} (hT : Inox.Lowered.closedTy T = true)
      (hp : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
      (h : ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v T) false) : ArgV O P (erase T) v

/-- The applications of the function value `f` to values of the types `Ts` that have values have values
of the type `U`. -/
def ResOf (G : Graph) (O : Oracle) (P : Program) (Ts : List Ty) (U : Ty) (f : Value)
    (A : Asm := asmC G O P) : Prop :=
  ∀ vs, Ts.length = vs.length → (∀ p ∈ Ts.zip vs, ArgV O P p.1 p.2) →
    ∀ n v, fapplyA A G O P n f vs = .Ok v → OfTy (ctorsOf P) (sortsOf P) U v

/-- `ResOf` at the levels below, which answer less. -/
theorem ResOf.le {G : Graph} {O : Oracle} {P : Program} {Ts : List Ty} {U : Ty} {f : Value} {A B : Asm}
    (h : ResOf G O P Ts U f A) (hO : O.Sound) (hBA : B.Le A) : ResOf G O P Ts U f B :=
  fun vs hl hvs n v hv => h vs hl hvs n v ((Inox.FMono.fapply_mono_allA hO hBA (Int.le_refl n) f vs).ok hv)

/-- What `K` says of the results of the function values that `Cd` gives of the dispatchers: they are of
the type of their result at arguments of their types, and of the kind of their result at arguments of
their kinds. -/
structure Results (K : KindTab) (Cd : Lowered.Vals) (G : Graph) (O : Oracle)
    (P : Program) (A : Asm := asmC G O P) : Prop where
  type : ∀ Ts U g u, K.resFns (.FunctionType Ts U) = some g → Cd g u → ResOf G O P Ts U u A
  kind : ∀ g ks k u, K.apps g = some (ks, k) → Cd g u → ∀ vs,
    Lowered.Has K.kinds Cd (.tuple ks) (.TupleV vs) → ∀ n v, fapplyA A G O P n u vs = .Ok v →
      Lowered.Has K.kinds Cd k v

theorem Results.le {K : KindTab} {Cd : Lowered.Vals} {G : Graph} {O : Oracle}
    {P : Program} {A B : Asm} (h : Results K Cd G O P A) (hO : O.Sound) (hBA : B.Le A) :
    Results K Cd G O P B where
  type Ts U g u hg hu := (h.type Ts U g u hg hu).le hO hBA
  kind g ks k u hg hu vs hvs n v hv :=
    h.kind g ks k u hg hu vs hvs n v ((Inox.FMono.fapply_mono_allA hO hBA (Int.le_refl n) u vs).ok hv)

end Inox.Simplified
