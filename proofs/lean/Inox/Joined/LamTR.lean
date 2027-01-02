/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ArgVals
public import Inox.Joined.RelOracle
public import Inox.NormalForm
public import Inox.BoundTyping
public import Inox.Joined.FreeVars
public import Inox.Joined.Assumes
public import Inox.Intended
public import Inox.Canon
public import Inox.QEquiv
public import Inox.Joined.ValueParts
public import Inox.Countless
public import Inox.Joined.KeyCheck
public import Inox.Joined.KeyTy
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
# A type check of bodies and a typed relation of values

Stage 2, step 3b of the lowering function: a lambda may pass its captured functions anywhere, as
long as its body, and the instances of the program functions that it reaches, type check
(`tcE`). Captured functions are then only applied to arguments of their types, so the closure
with the decoded functions behaves as the captured one.

`TR T v w` relates values at a type: the same value of a scalar type, tuples and values of a
datatype field by field, sets, bags and maps element by element, captured functions (closures)
that, at related arguments of any types, eventually give related results (`fo`), and closures of
type-checked lambdas in related environments (`clo`). The relation on closures is syntactic, so
that evaluation keeps it by induction on the fuel.

Arguments of captured functions are in negative position, which an inductive relation can't
have. `fo` takes them related by the logical relation `TRk d`, defined by recursion on the level
`d`: at the level `d`, functions relate when arguments related at a level `j < d` give results
related at `j` (`FOg`); the rest of `TRk d` is `TR`'s structure (`TRg`). `TR` is in `TRk d` at
every level (`tr_trk`), so a captured function applied to `TR`-related arguments of any types
gives `TR`-related results (`tr_apply`); `fo` carries both the levels (`hlev`, for `tr_trk`) and
the results (`hrel`, `hev`).

The types of program functions come from no part of the semantics (`FunDef` has none): the check
takes them as instances `(g, tps, Ts, U)` and type checks the bodies (`GTOk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The maps of the type `T` of the program `P` have keys of types that the program counts as
infinite (`KeyTy`), so that the semantics compares them by their normal forms. The checkers check
`foKeys`, which implies it (`keyTy_of_foKeys`). -/
abbrev FoKeys (P : Program) (T : Ty) : Prop := KeyTy (pCs P) (pSs P) T

/-- A value of the scalar type `T`. -/
def baseV : Ty → Value → Bool
  | .IntegerType, .IntV _ | .BooleanType, .BoolV _ | .UnitType, .UnitV
  | .RoundingModeType, .RoundingModeV _ => true
  | .CharType, .CharV c => value_in_range (.CharV c)
  | .RealType, .RealV n d => value_in_range (.RealV n d)
  | .StringType, .StringV cs => value_in_range (.StringV cs)
  | .TypeParameter x, .GenericV y _ => decide (x = y)
  | .BVType s w, .BVV s' w' x => s == s' && w == w' && value_in_range (.BVV s' w' x)
  | .FPType e m, .FPV e' m' x => e == e' && m == m' && value_in_range (.FPV e' m' x)
  | _, _ => false

/-- The sort `s` takes at most as many type parameters as `tps` gives. -/
def sortArity (ss : List ADTSort) (s : Id) (tps : List Ty) : Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ tparams _ _) => tparams.length ≤ tps.length
    | _ => false

mutual
/-- The types with an equality, given the sorts `E` whose fields are of such types: scalars, type
parameters, tuples, sets, bags and maps of such types, data values of a sort with a custom
equality, and data values of a sort of `E` at such type arguments; not functions nor
propositions. Without `B`, not sets and maps either, nor data values of a sort with a custom
equality unless its fields are of such types: the types whose related values are the same. -/
def eqTy (ss : List ADTSort) (E : List Id) (B : Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType Ts => eqTys ss E B Ts
  | .SetType T => B && eqTy ss E B T
  | .BagType T => eqTy ss E B T
  | .MapType K V => B && (eqTy ss E B K && eqTy ss E B V)
  | .ADTType s tps => (B && sortEq ss s) || (decide (s ∈ E) && sortArity ss s tps && eqTys ss E B tps)
  | _ => false

def eqTys (ss : List ADTSort) (E : List Id) (B : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => eqTy ss E B T && eqTys ss E B Ts
end

/-- The fields of every constructor of the sort `s` are, without refinements, of `eqTy` types, given
the sorts `E`. -/
def sortFieldsEq (cs : List Constructor) (ss : List ADTSort) (E : List Id) (B : Bool) (s : Id) : Bool :=
    match lookup_sort ss s with
    | .Ok _ => cs.all fun
      | .Constructor _ s' fs => s' != s || (erase_all (param_types fs)).all (eqTy ss E B)
    | _ => false

/-- Removes, `k` times, the sorts of `E` whose fields are not of `eqTy` types given `E`. -/
def eqSortsIter (cs : List Constructor) (ss : List ADTSort) (B : Bool) : Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => eqSortsIter cs ss B k (E.filter (sortFieldsEq cs ss E B))

/-- `eqSortsIter`, which stops where a round removes nothing. -/
def eqSortsIterOnce (cs : List Constructor) (ss : List ADTSort) (B : Bool) (k : Nat) (E : List Id) : List Id :=
  Inox.Joined.filterIter (fun E s => sortFieldsEq cs ss E B s) k E

@[csimp] theorem eqSortsIter_eq_once : @eqSortsIter = @eqSortsIterOnce := by
  funext cs ss B k E
  exact Inox.Joined.filterIter_eq (g := eqSortsIter cs ss B) (fun _ => rfl) (fun _ _ => rfl) k E

/-- Sorts whose fields are of `eqTy` types given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def eqSorts (cs : List Constructor) (ss : List ADTSort) (B : Bool) : List Id :=
    let E := eqSortsIter cs ss B (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
    if E.all (sortFieldsEq cs ss E B) then E else []

mutual
/-- First-order types, given the sorts `E` whose fields are of such types: their values hold no
functions, propositions or data values of a sort with a custom equality, so the semantics compares
them without getting stuck, and the order in which sets and maps list their elements doesn't
matter. -/
def foTy (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType Ts => foTys ss E Ts
  | .SetType T => foTy ss E T
  | .MapType K W => foTy ss E K && foTy ss E W
  | .ADTType s tps => !sortEq ss s && decide (s ∈ E) && foTys ss E tps
  | .RefinementType _ T _ => foTy ss E T
  | _ => false

def foTys (ss : List ADTSort) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => foTy ss E T && foTys ss E Ts
end

/-- The fields of every constructor of the sort `s` are of `foTy` types, given the sorts `E`. -/
def sortFieldsFo (cs : List Constructor) (ss : List ADTSort) (E : List Id) (s : Id) : Bool :=
  cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (foTy ss E)

/-- Removes, `k` times, the sorts of `E` whose fields are not of `foTy` types given `E`. -/
def foSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => foSortsIter cs ss k (E.filter (sortFieldsFo cs ss E))

/-- `foSortsIter`, which stops where a round removes nothing. -/
def foSortsIterOnce (cs : List Constructor) (ss : List ADTSort) (k : Nat) (E : List Id) : List Id :=
  Inox.Joined.filterIter (sortFieldsFo cs ss) k E

@[csimp] theorem foSortsIter_eq_once : @foSortsIter = @foSortsIterOnce := by
  funext cs ss k E
  exact Inox.Joined.filterIter_eq (g := foSortsIter cs ss) (fun _ => rfl) (fun _ _ => rfl) k E

/-- Sorts whose fields are of `foTy` types given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def foSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
    let E := foSortsIter cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
    if E.all (sortFieldsFo cs ss E) then E else []

/-- The first-order types of the program. -/
abbrev FoTy (P : Program) (T : Ty) : Prop := foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true

theorem foSorts_fields (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ foSorts cs ss, sortFieldsFo cs ss (foSorts cs ss) s = true := by
  intro s hs
  unfold foSorts at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

mutual
/-- Types without refinements whose values hold no functions, given the sorts `E` whose fields are
of such types, so that their values can be compared: related values of other types may list the
functions of a set in another order, on which the results of comparisons depend. -/
def compTy (E : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => true
  | .TupleType Ts => compTys E Ts
  | .SetType T | .BagType T => compTy E T
  | .MapType K W => compTy E K && compTy E W
  | .ADTType s tps => decide (s ∈ E) && compTys E tps
  | _ => false

def compTys (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => compTy E T && compTys E Ts
end

/-- The fields of every constructor of the sort `s` are of `compTy` types, given the sorts `E`. -/
def sortFieldsComp (cs : List Constructor) (E : List Id) (s : Id) : Bool :=
  cs.all fun
    | .Constructor _ s' fs => s' != s || compTys E (erase_all (param_types fs))

/-- Removes, `k` times, the sorts of `E` whose fields are not of `compTy` types given `E`. -/
def compSortsIter (cs : List Constructor) : Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => compSortsIter cs k (E.filter (sortFieldsComp cs E))

/-- `compSortsIter`, which stops where a round removes nothing. -/
def compSortsIterOnce (cs : List Constructor) (k : Nat) (E : List Id) : List Id :=
  Inox.Joined.filterIter (sortFieldsComp cs) k E

@[csimp] theorem compSortsIter_eq_once : @compSortsIter = @compSortsIterOnce := by
  funext cs k E
  exact Inox.Joined.filterIter_eq (g := compSortsIter cs) (fun _ => rfl) (fun _ _ => rfl) k E

/-- Sorts whose fields are of `compTy` types given these sorts: the greatest such set, computed
from all sorts, and checked. -/
def compSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
    let E := compSortsIter cs (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
    if E.all (sortFieldsComp cs E) then E else []

theorem compSorts_fields (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ compSorts cs ss, sortFieldsComp cs (compSorts cs ss) s = true := by
  intro s hs
  unfold compSorts at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

/-- The elements of a set of the type of elements `T`, as the semantics keeps them: of a stored
type of the erasure of `T`, and of distinct elements that equality compares as values. -/
noncomputable def storedOk (T t : Ty) (xs : List Value) : Bool :=
  @decide (erase t = erase T) (Classical.propDecidable _) && prims_distinct xs

/-- The entries `xs` and `ys` of two maps of types of keys and values `K` and `V`, of stored types
`k` and `t`, and `k'` and `t'`, as the semantics keeps them (`MapOk`). -/
def MapsOk (K V k t k' t' : Ty) (xs ys : List MapEntry) : Prop :=
  (storedOk K k (map_keys xs) = true ∧ storedOk K k' (map_keys ys) = true) ∧
    erase t = erase V ∧ erase t' = erase V

/-- The entries of maps of types of keys and values `K` and `V`, as the semantics keeps them: of
stored types of their erasures, and of distinct keys that equality compares as values. -/
def MapOk (K V k t : Ty) (xs ys : List MapEntry) : Prop :=
  storedOk K k (map_keys xs) = true ∧ storedOk K k (map_keys ys) = true ∧ erase t = erase V

mutual
/-- `v` is a value of the type `T`, as far as its shape goes: scalars of their types, tuples,
data values and collections of values of the types of their parts, and closures at function
types. The typed relation relates values of `valTy` (`tr_valTy`). -/
noncomputable def valTy (cs : List Constructor) (ss : List ADTSort) : Ty → Value → Bool
  | .TupleType Ts, .TupleV xs => valTys cs ss Ts xs
  | .ADTType s tps, .ADTV c t xs => @decide (t = tps) (Classical.propDecidable _) && match ctorTys cs ss s tps c with
    | some Fs => valTys cs ss (erase_all Fs) xs
    | none => false
  | .SetType T, .SetV t xs => valAll cs ss T xs && storedOk T t xs
  | .BagType T, .BagV _ xs => valBag cs ss T xs
  | .MapType K V, .MapV k t xs d =>
    valMap cs ss K V xs && valTy cs ss V d && storedOk K k (map_keys xs) &&
      @decide (erase t = erase V) (Classical.propDecidable _)
  | .FunctionType _ _, .ClosureV _ _ _ => true
  | .PropType, .PropV _ _ => true
  | .RefinementType _ T _, v => valTy cs ss T v
  | T, v => baseV T v
termination_by T v => (sizeOf v, sizeOf T)

/-- `valTy` position by position. -/
noncomputable def valTys (cs : List Constructor) (ss : List ADTSort) : List Ty → List Value → Bool
  | [], [] => true
  | T :: Ts, x :: xs => valTy cs ss T x && valTys cs ss Ts xs
  | _, _ => false
termination_by Ts xs => (sizeOf xs, sizeOf Ts)

/-- `valTy` of each value. -/
noncomputable def valAll (cs : List Constructor) (ss : List ADTSort) (T : Ty) : List Value → Bool
  | [] => true
  | x :: xs => valTy cs ss T x && valAll cs ss T xs
termination_by xs => (sizeOf xs, sizeOf T)

/-- `valTy` of each element of a bag. -/
noncomputable def valBag (cs : List Constructor) (ss : List ADTSort) (T : Ty) : List BagEntry → Bool
  | [] => true
  | .BagEntry x _ :: xs => valTy cs ss T x && valBag cs ss T xs
termination_by xs => (sizeOf xs, sizeOf T)

/-- `valTy` of each key and value of a map. -/
noncomputable def valMap (cs : List Constructor) (ss : List ADTSort) (K V : Ty) : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: xs => valTy cs ss K k && valTy cs ss V v && valMap cs ss K V xs
termination_by xs => (sizeOf xs, sizeOf K + sizeOf V)
end

/-- The scalar types: their values hold no other values, and related values are the same. -/
def scalarTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | _ => false

mutual
/-- Equal types without refinements: a structural equality, of the types that `erase` gives. -/
def ebeq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .UnitType, .UnitType
  | .CharType, .CharType | .RealType, .RealType | .StringType, .StringType
  | .RoundingModeType, .RoundingModeType | .PropType, .PropType => true
  | .BVType s w, .BVType s' w' => s == s' && w == w'
  | .FPType e m, .FPType e' m' => e == e' && m == m'
  | .TypeParameter a, .TypeParameter b => a == b
  | .TupleType as, .TupleType bs => ebeqs as bs
  | .SetType a, .SetType b => ebeq a b
  | .BagType a, .BagType b => ebeq a b
  | .MapType a b, .MapType c d => ebeq a c && ebeq b d
  | .FunctionType as a, .FunctionType bs b => ebeqs as bs && ebeq a b
  | .ADTType s as, .ADTType t bs => s == t && ebeqs as bs
  | _, _ => false

/-- `ebeq` position by position. -/
def ebeqs : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => ebeq a b && ebeqs as bs
  | _, _ => false
end

/-- Types with the same erasure, as the type check of `semantics.md` compares them. -/
def etyEq (T U : Ty) : Bool := ebeq (erase T) (erase U)

/-- Lists of types with the same erasures. -/
def etysEq (Ts Us : List Ty) : Bool := ebeqs (erase_all Ts) (erase_all Us)

mutual
theorem ebeq_sound : ∀ {a b : Ty}, ebeq a b = true → a = b
  | .TupleType _, b, h => by
    cases b <;> simp only [ebeq, Bool.false_eq_true, Ty.TupleType.injEq] at h ⊢
    exact ebeqs_sound h
  | .SetType _, b, h => by
    cases b <;> simp only [ebeq, Bool.false_eq_true, Ty.SetType.injEq] at h ⊢
    exact ebeq_sound h
  | .BagType _, b, h => by
    cases b <;> simp only [ebeq, Bool.false_eq_true, Ty.BagType.injEq] at h ⊢
    exact ebeq_sound h
  | .MapType _ _, b, h => by
    cases b <;> simp only [ebeq, Bool.false_eq_true, Bool.and_eq_true, Ty.MapType.injEq] at h ⊢
    exact ⟨ebeq_sound h.1, ebeq_sound h.2⟩
  | .FunctionType _ _, b, h => by
    cases b <;> simp only [ebeq, Bool.false_eq_true, Bool.and_eq_true, Ty.FunctionType.injEq] at h ⊢
    exact ⟨ebeqs_sound h.1, ebeq_sound h.2⟩
  | .ADTType _ _, b, h => by
    cases b <;> simp only [ebeq, Bool.false_eq_true, Bool.and_eq_true,
      beq_iff_eq, Ty.ADTType.injEq] at h ⊢
    exact ⟨h.1, ebeqs_sound h.2⟩
  | .IntegerType, b, h | .BooleanType, b, h | .UnitType, b, h | .CharType, b, h
  | .RealType, b, h | .StringType, b, h | .RoundingModeType, b, h | .PropType, b, h
  | .BVType _ _, b, h | .FPType _ _, b, h | .TypeParameter _, b, h
  | .RefinementType _ _ _, b, h | .PiType _ _, b, h | .SigmaType _ _, b, h => by
    cases b <;> simp_all [ebeq]
termination_by a => sizeOf a

theorem ebeqs_sound : ∀ {as bs : List Ty}, ebeqs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [ebeqs, Bool.and_eq_true] at h; rw [ebeq_sound h.1, ebeqs_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [ebeqs] at h
termination_by as => sizeOf as
end

theorem ebeqs_append : ∀ {as bs : List Ty}, ebeqs as as = true → ebeqs bs bs = true →
    ebeqs (append_types as bs) (append_types as bs) = true
  | [], _, _, h => by simpa [append_types] using h
  | a :: as, bs, h1, h2 => by
    simp only [ebeqs, Bool.and_eq_true] at h1
    simp only [append_types, ebeqs, h1.1, ebeqs_append h1.2 h2, Bool.and_self]

mutual
/-- A type without refinements is `ebeq` to itself. -/
theorem ebeq_erase : ∀ T : Ty, ebeq (erase T) (erase T) = true
  | .TupleType ts => by simp only [erase]; exact ebeqs_erase ts
  | .SetType u => by simp only [erase, ebeq]; exact ebeq_erase u
  | .BagType u => by simp only [erase, ebeq]; exact ebeq_erase u
  | .MapType u w => by simp only [erase, ebeq, Bool.and_eq_true]; exact ⟨ebeq_erase u, ebeq_erase w⟩
  | .FunctionType ts u => by
    simp only [erase, ebeq, Bool.and_eq_true]; exact ⟨ebeqs_erase ts, ebeq_erase u⟩
  | .ADTType s ts => by simp only [erase, ebeq, Bool.and_eq_true, beq_self_eq_true, true_and]; exact ebeqs_erase ts
  | .RefinementType _ u _ => by simp only [erase]; exact ebeq_erase u
  | .PiType ps u => by
    simp only [erase, ebeq, Bool.and_eq_true]; exact ⟨ebeqs_erase_params ps, ebeq_erase u⟩
  | .SigmaType ps u => by
    simp only [erase, ebeq]
    exact ebeqs_append (ebeqs_erase_params ps) (by simp only [ebeqs, ebeq_erase u, Bool.and_self])
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [erase, ebeq]

theorem ebeqs_erase : ∀ ts : List Ty, ebeqs (erase_all ts) (erase_all ts) = true
  | [] => rfl
  | t :: ts => by simp only [erase_all, ebeqs, ebeq_erase t, ebeqs_erase ts, Bool.and_self]

theorem ebeqs_erase_params : ∀ ps : List Param,
    ebeqs (erase_params ps) (erase_params ps) = true
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [erase_params, ebeqs, ebeq_erase t, ebeqs_erase_params ps, Bool.and_self]
end

/-- The type of an operator of a scalar type on operands of that type. -/
def sc1 : Option Ty → Option Ty
  | some T => if scalarTy T then some T else none
  | none => none

/-- The type of an operator of a scalar type on two operands of that type. -/
def sc2 : Option Ty → Option Ty → Option Ty
  | some T, some U => if scalarTy T && ebeq U T then some T else none
  | _, _ => none

/-- `T` is the type `U`, given as the type of an operand. -/
def isTy (U : Ty) : Option Ty → Bool
  | some T => ebeq T U
  | none => false

/-- The sort of the constructor `c`. -/
def ctorSortP (cs : List Constructor) (c : Id) : Option Id :=
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => some s
    | _ => none

/-- Expressions are compared by `exprBeq`, and types by `tyBeq`: in this file only, as the definitions of
the semantics compare them classically. -/
@[implicit_reducible] def decExpr : DecidableEq Expr := fun a b =>
  decidable_of_iff (exprBeq a b = true) ⟨exprBeq_eq a b, fun h => h ▸ exprBeq_refl a⟩

@[implicit_reducible] def decTy : DecidableEq Ty := fun a b =>
  decidable_of_iff (tyBeq a b = true) ⟨tyBeq_eq a b, fun h => h ▸ tyBeq_refl a⟩

attribute [local instance] decExpr decTy

/-- The function of an instance: a function of the program, or an uninterpreted function. The instance
of an assumption is of the proposition `p` that it assumes, with the types `σ` of its type parameters
and `Γ` of its variables. -/
inductive Callee where
  | DefinedFun (g : Id)
  | UninterpretedFun (f : Id)
  | Assumption (p : Expr) (σ Γ : List (Id × Ty))
  deriving DecidableEq

/-- The instance of `k` at the type arguments `tps`, with the types of its parameters and of its
result. -/
def findK (GT : List (Callee × List Ty × List Ty × Ty)) (k : Callee) (tps : List Ty) :
    Option (List Ty × Ty) :=
  (GT.find? fun q => q.1 == k && ebeqs (erase_all q.2.1) tps).map (·.2.2)

/-- The instance of the function `g` at the type arguments `tps`, with the types of its
parameters and of its result. -/
def findInst (GT : List (Callee × List Ty × List Ty × Ty)) (g : Id) (tps : List Ty) :
    Option (List Ty × Ty) :=
  findK GT (.DefinedFun g) tps

/-- The instance of the uninterpreted function `f` at the type arguments `tps`, with the types of
its parameters and of its result. -/
def findInterp (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id) (tps : List Ty) :
    Option (List Ty × Ty) :=
  findK GT (.UninterpretedFun f) tps

/-- `Ts` and `Us` are the same types. -/
def tysSame (Ts Us : List Ty) : Bool := ebeqs Ts Us

/-- The sort `s` has no invariant, or one with an instance of `GT` at `tps` that takes a data value
of the sort and gives a Boolean. -/
def invOk (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty)) (s : Id) (tps : List Ty) :
    Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | .Ok (.Sort _ _ (some inv) _) => match findInst GT inv tps with
      | some (Ts, B) => ebeq (erase B) .BooleanType && tysSame (erase_all Ts) [.ADTType s tps]
      | _ => false
    | _ => false

/-- The custom equality of the sort `s`, if any, has an instance at `tps` from two lists of fields
of the types `Fs` to Booleans (`equality-ok`). -/
def eqOk (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty)) (s : Id) (tps : List Ty)
    (Fs : List Ty) : Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ _ _ none) => true
    | .Ok (.Sort _ _ _ (some f)) => match findInst GT f tps with
      | some (Ts, B) => ebeq (erase B) .BooleanType && tysSame (erase_all Ts) (erase_all Fs ++ erase_all Fs)
      | _ => false
    | _ => false

/-- The type of the parameter `sel` of `fs`. -/
def pTyOf (sel : Id) : List Param → Option Ty
  | [] => none
  | .Param f T :: fs => if f = sel then some T else pTyOf sel fs

/-- The type of the field `sel` of the sort `s` at the type arguments `tps`, as many as its
parameters, without refinements: the same in every
constructor of the sort that has the field (a selection in the others is stuck). -/
def selTy (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (sel : Id) :
    Option Ty :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) =>
    if same_arity tparams tps then
      let Ts := cs.filterMap fun k => match k with
        | .Constructor _ s' fs => if s' == s then
            (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip tps).lookup x) T0))
            else none
      match Ts with
      | T :: rest => if rest.all (fun U => ebeq U T) then some T else none
      | [] => none
    else none
  | _ => none

/-- `t` is the expression `Error`, which has every type, as its evaluation is stuck. -/
def isError : Expr → Bool
  | .Error => true
  | _ => false

/-- The free variables of `e` are variables of `Γ` at types whose related values are the same, so
that the environments that `e` captures from related environments are the same. -/
def eqVars (cs : List Constructor) (ss : List ADTSort) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (fvE e).all fun z => match ibVarTy Γ z with
    | some T => eqTy ss (eqSorts cs ss false) false T
    | none => false

/-- `eqVars` in the context without refinements. -/
def eqVarsE (cs : List Constructor) (ss : List ADTSort) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  eqVars cs ss (Γ.map fun p => (p.1, erase p.2)) e

/-- `σ` and `σ'` give the same types without refinements. -/
def substSame (σ σ' : List (Id × Ty)) : Bool :=
  (σ.map (·.1) ++ σ'.map (·.1)).all fun x =>
    ebeq (erase (esubst (fun y => σ.lookup y) (.TypeParameter x)))
      (erase (esubst (fun y => σ'.lookup y) (.TypeParameter x)))

/-- `Γ` and `Γ'` give the free variables of `e` the same types without refinements. -/
def ctxSame (Γ Γ' : List (Id × Ty)) (e : Expr) : Bool :=
  (fvE e).all fun z => match ibVarTy Γ z, ibVarTy Γ' z with
    | some T, some T' => ebeq (erase T) (erase T')
    | _, _ => false

/-- The assumption of `p` is an instance of `GT`, with the types that `σ` and `Γ` give. -/
def assumedAt (GT : List (Callee × List Ty × List Ty × Ty)) (σ Γ : List (Id × Ty)) (p : Expr) : Bool :=
  GT.any fun q => match q.1 with
    | .Assumption p' σ0 Γ0 => exprBeq p' p && substSame σ0 σ && ctxSame Γ0 Γ p
    | _ => false

/-- The free variables of `e` are variables of `Γ`. -/
def ctxVars (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (fvE e).all fun z => (ibVarTy Γ z).isSome

/-- The variables of `rest` that occur free in `e`, at the erasures of their types in `Γ`, of which
`rest` is a suffix: those that the lambda `e` captures (`free_ctx` of the semantics). -/
def freeTc (e : Expr) (Γ : List (Id × Ty)) : List (Id × Ty) → List Param
  | [] => []
  | (x, _) :: rest =>
    if occurs_free x e then
      match ibVarTy Γ x with
      | some t => .Param x (erase t) :: freeTc e Γ rest
      | none => freeTc e Γ rest
    else freeTc e Γ rest

mutual
/-- The type of `e` in the context `Γ`, with the type parameters of `σ` replaced by their types,
where the functions are called at the instances of `GT`: for the forms whose values the typed
relation follows. -/
def tcE (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (Γ : List (Id × Ty)) (e : Expr) : Option Ty :=
  match e with
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .UnitLiteral => some .UnitType
  | .Variable x => (ibVarTy Γ x).map erase
  | .Let y v b => match tcE cs ss GT σ Γ v with
    | some T => tcE cs ss GT σ ((y, T) :: Γ) b
    | none => none
  | .IfExpr c t f => if isTy .BooleanType (tcE cs ss GT σ Γ c) then
      if isError t then tcE cs ss GT σ Γ f
      else if isError f then tcE cs ss GT σ Γ t
      else match tcE cs ss GT σ Γ t, tcE cs ss GT σ Γ f with
        | some T, some U => if ebeq T U then some T else none
        | _, _ => none
    else none
  | .Assume p b => if isTy .BooleanType (tcE cs ss GT σ Γ p) then tcE cs ss GT σ Γ b else none
  | .And es | .Or es => match tcL cs ss GT σ Γ es with
    | some As => if As.all (fun A => ebeq A .BooleanType) then some .BooleanType
      else none
    | none => none
  | .ADTSelector a sel => match tcE cs ss GT σ Γ a with
    | some (.ADTType s tps) => selTy cs ss s tps sel
    | _ => none
  | .CharLiteral c => if value_in_range (.CharV c) then some .CharType else none
  | .BVLiteral sg w x => if value_in_range (.BVV sg w x) then some (.BVType sg w) else none
  | .FractionLiteral _ _ => some .RealType
  | .FPLiteral e m x => if fp_bits_ok e m x then some (.FPType e m) else none
  | .StringLiteral cs => if value_in_range (.StringV cs) then some .StringType else none
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some .RoundingModeType
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .FPMax a b | .FPMin a b =>
    sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b)
  | .UMinus a | .BVNot a | .FPUMinus a | .FPAbs a => sc1 (tcE cs ss GT σ Γ a)
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .FPEquals a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b =>
    (sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b)).map fun _ => .BooleanType
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a => (sc1 (tcE cs ss GT σ Γ a)).map fun _ => .BooleanType
  | .BVNarrowingCast a w | .BVWideningCast a w => match tcE cs ss GT σ Γ a with
    | some (.BVType sg _) => if 0 < w then some (.BVType sg w) else none
    | _ => none
  | .BVUnsignedToSigned a => match tcE cs ss GT σ Γ a with
    | some (.BVType _ w) => some (.BVType true w)
    | _ => none
  | .BVSignedToUnsigned a => match tcE cs ss GT σ Γ a with
    | some (.BVType _ w) => some (.BVType false w)
    | _ => none
  | .BVToInt a => match tcE cs ss GT σ Γ a with
    | some (.BVType _ _) => some .IntegerType
    | _ => none
  | .IntToBV w sg a => if decide (0 < w) && isTy .IntegerType (tcE cs ss GT σ Γ a) then some (.BVType sg w) else none
  | .StringConcat a b =>
    if isTy .StringType (tcE cs ss GT σ Γ a) && isTy .StringType (tcE cs ss GT σ Γ b) then
      some .StringType else none
  | .SubString a b c =>
    if isTy .StringType (tcE cs ss GT σ Γ a) && isTy .IntegerType (tcE cs ss GT σ Γ b) &&
      isTy .IntegerType (tcE cs ss GT σ Γ c) then some .StringType else none
  | .StringLength a => if isTy .StringType (tcE cs ss GT σ Γ a) then some .IntegerType else none
  | .FPAdd r a b | .FPSub r a b | .FPMul r a b | .FPDiv r a b =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) then
      sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b) else none
  | .FPFMA r a b c =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) &&
      (sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ c)).isSome then
      sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b) else none
  | .FPRound r a | .Sqrt r a =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) then sc1 (tcE cs ss GT σ Γ a) else none
  | .FPCast e m r a =>
    if fp_format e m && (isTy .RoundingModeType (tcE cs ss GT σ Γ r) && (sc1 (tcE cs ss GT σ Γ a)).isSome) then
      some (.FPType e m) else none
  | .FPFromBinary e m a =>
    if fp_format e m && (sc1 (tcE cs ss GT σ Γ a)).isSome then some (.FPType e m) else none
  | .FPToBV w sg r a =>
    if decide (0 < w) && (isTy .RoundingModeType (tcE cs ss GT σ Γ r) && (sc1 (tcE cs ss GT σ Γ a)).isSome) then
      some (.BVType sg w) else none
  | .FPToReal a => if (sc1 (tcE cs ss GT σ Γ a)).isSome then some .RealType else none
  | .Implies a b =>
    if isTy .BooleanType (tcE cs ss GT σ Γ a) && isTy .BooleanType (tcE cs ss GT σ Γ b) then
      some .BooleanType else none
  | .Equals a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some T, some U => if ebeq U T && compTy (compSorts cs ss) T then some .BooleanType else none
    | _, _ => none
  | .Not a => match tcE cs ss GT σ Γ a with
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Tuple es => (tcL cs ss GT σ Γ es).map .TupleType
  | .TupleSelect t i => match tcE cs ss GT σ Γ t with
    | some (.TupleType Ts) => if 1 ≤ i then Ts[(i - 1).toNat]? else none
    | _ => none
  | .ADT c tps args =>
    let tps' := erase_all (tps.map (esubst fun x => σ.lookup x))
    match ctorSortP cs c with
    | some s => match ctorTys cs ss s tps' c, tcL cs ss GT σ Γ args with
      | some Fs, some As => if invOk ss GT s tps' && eqOk ss GT s tps' Fs && tysSame As (erase_all Fs) && (!sortEq ss s || eqTys ss (eqSorts cs ss true) true (erase_all Fs)) then
          some (.ADTType s tps')
        else none
      | _, _ => none
    | none => none
  | .IsConstructor a _ => match tcE cs ss GT σ Γ a with
    | some (.ADTType _ _) => some .BooleanType
    | _ => none
  | .Lambda ps b =>
    if ctxVars Γ e && declared_params ss (freeTc e Γ Γ) then
      let Ts := (param_types ps).map (esubst fun x => σ.lookup x)
      (tcE cs ss GT σ ((param_ids ps).zip (erase_all Ts) ++ Γ) b).map (.FunctionType (erase_all Ts))
    else none
  | .Application f args => match tcE cs ss GT σ Γ f, tcL cs ss GT σ Γ args with
    | some (.FunctionType Ts U), some As => if tysSame As Ts then some U else none
    | _, _ => none
  | .FunctionInvocation g tps args =>
    let tps' := erase_all (tps.map (esubst fun x => σ.lookup x))
    match findInst GT g tps', tcL cs ss GT σ Γ args with
    | some (Ts, U), some As => if tysSame As (erase_all Ts) then some (erase U) else none
    | _, _ => none
  | .UninterpretedCall f tps args =>
    let tps' := erase_all (tps.map (esubst fun x => σ.lookup x))
    match findInterp GT f tps', tcL cs ss GT σ Γ args with
    | some (Ts, U), some As => if tysSame As (erase_all Ts) then some (erase U) else none
    | _, _ => none
  | .FiniteSet es base =>
    let T := erase (esubst (fun x => σ.lookup x) base)
    match tcL cs ss GT σ Γ es with
    | some As => if As.all (fun A => ebeq A T) then some (.SetType T) else none
    | none => none
  | .SetAdd a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some U => if ebeq U T then some (.SetType T) else none
    | _, _ => none
  | .ElementOfSet a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some U, some (.SetType T) => if ebeq U T && compTy (compSorts cs ss) T then some .BooleanType else none
    | _, _ => none
  | .SubsetOf a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some (.SetType U) =>
      if ebeq U T && compTy (compSorts cs ss) T then some .BooleanType else none
    | _, _ => none
  | .SetIntersection a b | .SetDifference a b =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some (.SetType U) =>
      if ebeq U T && compTy (compSorts cs ss) T then some (.SetType T) else none
    | _, _ => none
  | .SetUnion a b =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some (.SetType U) =>
      if ebeq U T then some (.SetType T) else none
    | _, _ => none
  | .FiniteBag es base =>
    let T := erase (esubst (fun x => σ.lookup x) base)
    if eqTy ss (eqSorts cs ss true) true T && tcP cs ss GT σ Γ T .IntegerType es then some (.BagType T) else none
  | .BagAdd a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.BagType T), some U => if ebeq U T && eqTy ss (eqSorts cs ss true) true T then some (.BagType T) else none
    | _, _ => none
  | .MultiplicityInBag a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some U, some (.BagType T) => if ebeq U T && eqTy ss (eqSorts cs ss true) true T then some .IntegerType else none
    | _, _ => none
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.BagType T), some (.BagType U) =>
      if ebeq U T && eqTy ss (eqSorts cs ss true) true T then some (.BagType T) else none
    | _, _ => none
  | .FiniteMap es d kt vt =>
    let K := erase (esubst (fun x => σ.lookup x) kt)
    let V := erase (esubst (fun x => σ.lookup x) vt)
    match tcE cs ss GT σ Γ d with
    | some V' => if tcP cs ss GT σ Γ K V es && ebeq V' V && compTy (compSorts cs ss) K then
        some (.MapType K V) else none
    | none => none
  | .MapApply a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.MapType K V), some K' => if ebeq K' K && compTy (compSorts cs ss) K then some V else none
    | _, _ => none
  | .MapUpdated a b c =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b, tcE cs ss GT σ Γ c with
    | some (.MapType K V), some K', some V' =>
      if ebeq K' K && ebeq V' V && compTy (compSorts cs ss) K then some (.MapType K V)
      else none
    | _, _, _ => none
  | .MapMerge a b c =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b, tcE cs ss GT σ Γ c with
    | some (.SetType K0), some (.MapType K V), some (.MapType K2 V2) =>
      if ebeq K0 K && ebeq K2 K && ebeq V2 V && foTy ss (foSorts cs ss) K
      then some (.MapType K V) else none
    | _, _, _ => none
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .Forall _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ =>
    if ctxVars Γ e then some .PropType else none
  | .PropAssume p b => if eqVars cs ss Γ p || assumedAt GT σ Γ p then tcE cs ss GT σ Γ b else none
  | _ => none

/-- The pairs `es` have keys of the type `K` and values of the type `V`. -/
def tcP (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ : List (Id × Ty)) (Γ : List (Id × Ty)) (K V : Ty) (es : List ExprPair) : Bool :=
  match es with
  | [] => true
  | .ExprPair k v :: rest =>
    (match tcE cs ss GT σ Γ k with
      | some K' => ebeq K' K
      | none => false) &&
    (match tcE cs ss GT σ Γ v with
      | some V' => ebeq V' V
      | none => false) &&
    tcP cs ss GT σ Γ K V rest

/-- `tcE` of each expression. -/
def tcL (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (Γ : List (Id × Ty)) (es : List Expr) : Option (List Ty) :=
  match es with
  | [] => some []
  | e :: rest => match tcE cs ss GT σ Γ e, tcL cs ss GT σ Γ rest with
    | some T, some Ts => some (T :: Ts)
    | _, _ => none
end

/-! ## The type check of propositions -/

section PropCheck
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
  (σ : List (Id × Ty))

/-- The types of the parameters `ps` in the context of the body of a quantifier or of a lambda. -/
def paramCtx (ps : List Param) : List (Id × Ty) :=
  (param_ids ps).zip (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))

mutual
/-- The proposition `p` type checks in the context `Γ`: its operands and the bodies of its quantifiers
are Boolean expressions that type check, or such propositions, and so are the predicates in the types
of the parameters of its quantifiers. -/
def propTc (Γ : List (Id × Ty)) (p : Expr) : Bool :=
  match p with
  | .Forall ps b => paramsTc Γ ps && operTc (paramCtx σ ps ++ Γ) b
  | .PropAnd es | .PropOr es => opersTc Γ es
  | .PropNot a => operTc Γ a
  | .PropImplies a b | .PropEquals a b => operTc Γ a && operTc Γ b
  | .PropIf c a b => operTc Γ c && operTc Γ a && operTc Γ b
  | _ => false
termination_by (sizeOf p, 0)

/-- `e` is a Boolean expression that type checks, or a proposition that does. -/
def operTc (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  isTy .BooleanType (tcE cs ss GT σ Γ e) || propTc Γ e
termination_by (sizeOf e, 1)

/-- `operTc` of each expression. -/
def opersTc (Γ : List (Id × Ty)) (es : List Expr) : Bool :=
  match es with
  | [] => true
  | e :: rest => operTc Γ e && opersTc Γ rest
termination_by (sizeOf es, 2)

/-- The predicates in the type `T` type check in the context `Γ`. -/
def tyTc (Γ : List (Id × Ty)) (T : Ty) : Bool :=
  match T with
  | .RefinementType x u p => tyTc Γ u && operTc ((x, erase (esubst (fun y => σ.lookup y) u)) :: Γ) p
  | .TupleType ts => tysTc Γ ts
  | .SetType u | .BagType u => tyTc Γ u
  | .MapType u w => tyTc Γ u && tyTc Γ w
  | .FunctionType ts u => tysTc Γ ts && tyTc Γ u
  | .PiType ps u => paramsTc Γ ps && tyTc (paramCtx σ ps ++ Γ) u
  | .SigmaType ps u => paramsTc Γ ps && tyTc ((paramCtx σ ps).reverse ++ Γ) u
  | _ => true
termination_by (sizeOf T, 0)

/-- `tyTc` of each type. -/
def tysTc (Γ : List (Id × Ty)) (Ts : List Ty) : Bool :=
  match Ts with
  | [] => true
  | T :: rest => tyTc Γ T && tysTc Γ rest
termination_by (sizeOf Ts, 0)

/-- `tyTc` of the types of parameters, each in the context of those before it. -/
def paramsTc (Γ : List (Id × Ty)) (ps : List Param) : Bool :=
  match ps with
  | [] => true
  | .Param x T :: rest => tyTc Γ T && paramsTc ((x, erase (esubst (fun y => σ.lookup y) T)) :: Γ) rest
termination_by (sizeOf ps, 0)
end
end PropCheck

/-- Each variable of `rest` that occurs free in `e` and that `Γ` types is in `freeTc e Γ rest`, at
the erasure of its type. -/
theorem mem_freeTc {e : Expr} {Γ : List (Id × Ty)} {x : Id} {T : Ty} (hx : ibVarTy Γ x = some T)
    (hf : occurs_free x e = true) :
    ∀ {rest : List (Id × Ty)}, (∃ p ∈ rest, p.1 = x) → Param.Param x (erase T) ∈ freeTc e Γ rest
  | [], ⟨_, hp, _⟩ => by cases hp
  | (y, U) :: rest, ⟨p, hp, hpx⟩ => by
    simp only [freeTc]
    rcases List.mem_cons.1 hp with rfl | hp
    · subst hpx
      simp only [hf, ↓reduceIte, hx, List.mem_cons, true_or]
    · have ih := mem_freeTc hx hf (rest := rest) ⟨p, hp, hpx⟩
      split
      · split <;> simp [ih]
      · exact ih

theorem declared_params_mem {ss : List ADTSort} :
    ∀ {ps : List Param}, declared_params ss ps = true → ∀ {x : Id} {T : Ty},
      Param.Param x T ∈ ps → declared_type ss T = true
  | [], _, _, _, hm => by cases hm
  | .Param y U :: ps, h, x, T, hm => by
    simp only [declared_params, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h.1
    · exact declared_params_mem h.2 hm

/-- What a check that gives no type unless `c` gives where it gives one. -/
theorem ite_none_some {c : Prop} [Decidable c] {α : Type} {x : Option α} {T : α}
    (h : (if c then x else none) = some T) : x = some T := by
  split at h
  · exact h
  · cases h

/-- The type check of a lambda that gives a type is that of its body. -/
theorem tcE_lam_body {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} {T : Ty} (h : tcE cs ss GT σ Γ (.Lambda ps b) = some T) :
    (tcE cs ss GT σ ((param_ids ps).zip (erase_all ((param_types ps).map
      (esubst fun x => σ.lookup x))) ++ Γ) b).map
        (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))) = some T := by
  rw [tcE] at h
  exact ite_none_some h

/-- `freeTc` holds declared types where the variables of `rest` that occur free in `e` have
declared types in `Γ`. -/
theorem declared_freeTc {ss : List ADTSort} {e : Expr} {Γ : List (Id × Ty)} :
    ∀ {rest : List (Id × Ty)}, declared_params ss (freeTc e Γ rest) = true ↔
      ∀ x T, (∃ p ∈ rest, p.1 = x) → ibVarTy Γ x = some T → occurs_free x e = true →
        declared_type ss (erase T) = true
  | [] => by simp [freeTc, declared_params]
  | (y, U) :: rest => by
    have ih := declared_freeTc (ss := ss) (e := e) (Γ := Γ) (rest := rest)
    simp only [freeTc]
    constructor
    · intro h x T ⟨p, hp, hpx⟩ hx hf
      have h' : declared_params ss (freeTc e Γ rest) = true := by
        split at h
        · split at h
          · simp only [declared_params, Bool.and_eq_true] at h; exact h.2
          · exact h
        · exact h
      rcases List.mem_cons.1 hp with rfl | hp
      · simp only at hpx; subst hpx
        simp only [hf, ↓reduceIte, hx, declared_params, Bool.and_eq_true] at h
        exact h.1
      · exact ih.1 h' x T ⟨p, hp, hpx⟩ hx hf
    · intro h
      have h' := ih.2 fun x T ⟨p, hp, hpx⟩ hx hf => h x T ⟨p, List.mem_cons_of_mem _ hp, hpx⟩ hx hf
      split
      · next hf =>
        split
        · next t ht =>
          simp only [declared_params, Bool.and_eq_true]
          exact ⟨h y t ⟨(y, U), .head _, rfl⟩ ht hf, h'⟩
        · exact h'
      · exact h'

/-- `declared_freeTc` of the whole context. -/
theorem declared_freeTc_self {ss : List ADTSort} {e : Expr} {Γ : List (Id × Ty)} :
    declared_params ss (freeTc e Γ Γ) = true ↔
      ∀ x T, ibVarTy Γ x = some T → occurs_free x e = true → declared_type ss (erase T) = true :=
  ⟨fun h x T hx hf => declared_freeTc.1 h x T (ibVarTy_mem hx) hx hf,
    fun h => declared_freeTc.2 fun x T _ hx hf => h x T hx hf⟩

/-- A lambda that type checks captures variables of its context of declared types only (up to
erasure). -/
theorem tcE_lam_captures {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} {U : Ty} (h : tcE cs ss GT σ Γ (.Lambda ps b) = some U) :
    ∀ x T, ibVarTy Γ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type ss (erase T) = true := by
  intro x T hx hf
  rw [tcE] at h
  split at h
  · next hd =>
    simp only [Bool.and_eq_true] at hd
    exact declared_params_mem hd.2 (mem_freeTc hx hf (ibVarTy_mem hx))
  · cases h

/-- The type parameters of the typing substitution `σ` stand, without refinements, for what the
type environment `tys` of the evaluation resolves them to; those that `σ` leaves are left by
`tys`, as the type parameters of the input. -/
def TyAgree (σ : List (Id × Ty)) (tys : List TypeBinding) : Prop :=
  ∀ x, erase (Intended.resolveT tys (.TypeParameter x)) =
    erase (esubst (fun y => σ.lookup y) (.TypeParameter x))

theorem erase_all_len : ∀ Ts : List Ty, (erase_all Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp only [erase_all, List.length_cons, erase_all_len Ts]

theorem erase_all_tsubsts_append (σ : Id → Option Ty) : ∀ (A B : List Ty),
    erase_all (Inox.Local.tsubsts σ (append_types A B)) =
      append_types (erase_all (Inox.Local.tsubsts σ A)) (erase_all (Inox.Local.tsubsts σ B))
  | [], B => by simp [append_types, Inox.Local.tsubsts]
  | a :: A, B => by
    simp only [append_types, Inox.Local.tsubsts, erase_all]
    rw [erase_all_tsubsts_append σ A B]

mutual
/-- Under `TyAgree`, the resolution of a type and its substitution agree without refinements. -/
theorem tyAgree_erase {σ : List (Id × Ty)} {tys : List TypeBinding} (h : TyAgree σ tys) :
    ∀ T : Ty, erase (Intended.resolveT tys T) = erase (esubst (fun y => σ.lookup y) T)
  | .TypeParameter x => h x
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by
    simp [Intended.resolveT, esubst, erase, Inox.Local.tsubst]
  | .TupleType ts => by
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst]
    rw [tyAgree_erase_all h ts]
  | .SetType u => by
    have := tyAgree_erase h u
    simp only [esubst] at this
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst, this]
  | .BagType u => by
    have := tyAgree_erase h u
    simp only [esubst] at this
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst, this]
  | .MapType u w => by
    have h1 := tyAgree_erase h u
    have h2 := tyAgree_erase h w
    simp only [esubst] at h1 h2
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst, h1, h2]
  | .FunctionType ts u => by
    have h1 := tyAgree_erase h u
    simp only [esubst] at h1
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst, h1]
    rw [tyAgree_erase_all h ts]
  | .ADTType s ts => by
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst]
    rw [tyAgree_erase_all h ts]
  | .RefinementType x u p => by
    have h1 := tyAgree_erase h u
    simp only [esubst] at h1
    simp only [Intended.resolveT, esubst, erase, h1]
  | .PiType ps u => by
    have h1 := tyAgree_erase h u
    simp only [esubst] at h1
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst, h1]
    rw [tyAgree_erase_params h ps]
  | .SigmaType ps u => by
    have h1 := tyAgree_erase h u
    simp only [esubst] at h1
    simp only [Intended.resolveT, esubst, erase, Inox.Local.tsubst]
    rw [erase_all_tsubsts_append, tyAgree_erase_params h ps]
    simp [Inox.Local.tsubsts, erase_all, h1]
/-- `tyAgree_erase` of each type. -/
theorem tyAgree_erase_all {σ : List (Id × Ty)} {tys : List TypeBinding} (h : TyAgree σ tys) :
    ∀ Ts : List Ty, erase_all (Intended.resolveA tys Ts) =
      erase_all (Inox.Local.tsubsts (fun y => σ.lookup y) (erase_all Ts))
  | [] => by simp [Intended.resolveA, erase_all, Inox.Local.tsubsts]
  | T :: Ts => by
    have h1 := tyAgree_erase h T
    simp only [esubst] at h1
    simp only [Intended.resolveA, erase_all, Inox.Local.tsubsts, h1]
    rw [tyAgree_erase_all h Ts]
/-- `tyAgree_erase` of the types of parameters. -/
theorem tyAgree_erase_params {σ : List (Id × Ty)} {tys : List TypeBinding} (h : TyAgree σ tys) :
    ∀ ps : List Param, erase_params (Intended.resolveP tys ps) =
      erase_all (Inox.Local.tsubsts (fun y => σ.lookup y) (erase_params ps))
  | [] => by simp [Intended.resolveP, erase_params, Inox.Local.tsubsts]
  | .Param x T :: ps => by
    have h1 := tyAgree_erase h T
    simp only [esubst] at h1
    simp only [Intended.resolveP, erase_params, erase_all, Inox.Local.tsubsts, h1]
    rw [tyAgree_erase_params h ps]
end

theorem tyAgree_map {σ : List (Id × Ty)} {tys : List TypeBinding} (h : TyAgree σ tys) :
    ∀ Ts : List Ty, erase_all (Intended.resolveA tys Ts) =
      erase_all (Ts.map (esubst fun y => σ.lookup y))
  | [] => by simp [Intended.resolveA]
  | T :: Ts => by
    simp only [Intended.resolveA, erase_all, List.map_cons, tyAgree_erase h T]
    rw [tyAgree_map h Ts]

theorem tyAgree_nil : TyAgree [] [] := fun x => by
  simp [Intended.resolveT, lookup_type, esubst, erase, Inox.Local.tsubst]

theorem resolveT_tp_some {tenv : List TypeBinding} {x y : Id} {u : Ty} {uenv : List TypeBinding}
    (h : lookup_type tenv x = some (.TypeBinding y u uenv)) :
    Intended.resolveT tenv (.TypeParameter x) = Intended.resolveT uenv u := by
  rw [Intended.resolveT]; split <;> simp_all

theorem resolveT_tp_none {tenv : List TypeBinding} {x : Id} (h : lookup_type tenv x = none) :
    Intended.resolveT tenv (.TypeParameter x) = .TypeParameter x := by
  rw [Intended.resolveT]; split <;> simp_all

theorem esubst_tp (σ : Id → Option Ty) (x : Id) :
    esubst σ (.TypeParameter x) = (σ x).getD (.TypeParameter x) := by
  simp only [esubst, erase, Inox.Local.tsubst]; cases σ x <;> rfl

theorem zip_lookup_erase (x : Id) : ∀ (tparams : List Id) (Us : List Ty),
    (tparams.zip (erase_all Us)).lookup x = ((tparams.zip Us).lookup x).map erase
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: tparams, U :: Us => by
    simp only [erase_all, List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · exact zip_lookup_erase x tparams Us

/-- Only the type arguments without refinements matter to `TyAgree`. -/
theorem tyAgree_zip_erase {tparams : List Id} {Us : List Ty} {tenv : List TypeBinding}
    (h : TyAgree (tparams.zip (erase_all Us)) tenv) : TyAgree (tparams.zip Us) tenv := fun x => by
  have := h x
  rw [esubst_tp, zip_lookup_erase] at this
  rw [this, esubst_tp]
  cases (tparams.zip Us).lookup x <;> simp [erase_erase]

/-- A call at the type arguments `tps0`, resolved in `tenv`, binds the type parameters of the
callee to them: the substitution of the callee's typing agrees with its type environment. -/
theorem tyAgree_bind {σ : List (Id × Ty)} {tenv : List TypeBinding} (h : TyAgree σ tenv) :
    ∀ (tparams : List Id) (tps0 : List Ty),
      TyAgree (tparams.zip (erase_all (tps0.map (esubst fun y => σ.lookup y))))
        (bind_types tparams tps0 tenv)
  | [], _ => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp]; rfl
  | _ :: _, [] => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp]
    simp
  | y :: tparams, T :: tps0 => fun x => by
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := T) (uenv := tenv) (by simp [bind_types, lookup_type]),
        esubst_tp, tyAgree_erase h T]
      simp [erase_erase]
    · have ih := tyAgree_bind h tparams tps0 x
      have e1 : lookup_type (bind_types (y :: tparams) (T :: tps0) tenv) x =
          lookup_type (bind_types tparams tps0 tenv) x := by
        simp [bind_types, lookup_type, hx]
      have e2 : Intended.resolveT (bind_types (y :: tparams) (T :: tps0) tenv) (.TypeParameter x) =
          Intended.resolveT (bind_types tparams tps0 tenv) (.TypeParameter x) := by
        cases hl : lookup_type (bind_types tparams tps0 tenv) x with
        | none => rw [resolveT_tp_none (e1.trans hl), resolveT_tp_none hl]
        | some b =>
          cases b with
          | TypeBinding z u uenv => rw [resolveT_tp_some (e1.trans hl), resolveT_tp_some hl]
      have hb : (x == y) = false := by simpa using hx
      rw [e2, ih, esubst_tp, esubst_tp]
      simp [List.lookup_cons, hb]

/-- The interpretations of the uninterpreted functions of a program. -/
def pIs : Program → List Interpretation
  | .Program _ _ _ is _ _ => is

/-- The assumptions of `p` with the types `σ` and `Γ` and of `q` with `σ'` and `Γ'` are the same, up to
the names of variables and of type parameters (`same-assumption`). -/
def SameAsm (p : Expr) (σ Γ : List (Id × Ty)) (q : Expr) (σ' Γ' : List (Id × Ty)) : Prop :=
  ∃ (ta tb : List TypeBinding) (ps : List IdPair),
    (∀ rho t u qs, pair_type ta tb rho t u = some qs →
      erase (esubst (fun x => σ.lookup x) t) = erase (esubst (fun x => σ'.lookup x) u)) ∧
    pair_expr ta tb [] p q = some ps ∧
    ∀ x y, IdPair.IdPair x y ∈ ps → (ibVarTy Γ x).map erase = (ibVarTy Γ' y).map erase

/-- The body of a function assumes `p`, about variables of types that `eqVars` leaves out, and `p` type
checks, or so does a proposition whose assumption is the same (`SameAsm`), in some steps. -/
inductive AsmOk (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : Expr → List (Id × Ty) → List (Id × Ty) → Prop where
  | base {p : Expr} {σ Γ : List (Id × Ty)} (hv : eqVars cs ss Γ p = false) (hf : fnsAssume fs p = true)
      (hp : propTc cs ss GT σ Γ p = true) : AsmOk fs cs ss GT p σ Γ
  | step {p q : Expr} {σ Γ σ' Γ' : List (Id × Ty)} (h : AsmOk fs cs ss GT q σ' Γ')
      (hs : SameAsm q σ' Γ' p σ Γ) : AsmOk fs cs ss GT p σ Γ

theorem AsmOk.imp {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {GT GT' : List (Callee × List Ty × List Ty × Ty)}
    (h : ∀ p σ Γ, propTc cs ss GT σ Γ p = true → propTc cs ss GT' σ Γ p = true) {p : Expr} {σ Γ : List (Id × Ty)}
    (ha : AsmOk fs cs ss GT p σ Γ) : AsmOk fs cs ss GT' p σ Γ := by
  induction ha with
  | base hv hf hp => exact .base hv hf (h _ _ _ hp)
  | step _ hs ih => exact .step ih hs

/-- An instance `(f, tps, Ts, U)` of `GT` of a function of the program is at its declared types
at the type arguments, up to erasure, and its body type checks at its result type, in the context
of the types of its parameters, with its type parameters bound to the type arguments. One of an
uninterpreted function is at type arguments of the program's sorts, and the interpretation that
evaluation calls there, if any, has a parameter for each type of `Ts`, and its body type checks at
the result type, in the context of these types and of no type parameters, as evaluation binds only
its parameters. One of an assumption is of a proposition that the body of a function assumes, about variables
of types that `eqVars` leaves out, and that type checks with the types of its type parameters and
variables, up to names (`AsmOk`). -/
def InstOk (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) :
    Callee × List Ty × List Ty × Ty → Prop
  | (.DefinedFun g, tps, Ts, U) => ∃ nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) ∧
    ids.length = Ts.length ∧
    (erase_all Ts = erase_all (pts.map (esubst fun x => (tparams.zip tps).lookup x)) ∧
      erase U = erase (esubst (fun x => (tparams.zip tps).lookup x) r) ∧
      declared_types (pSs P) tps = true ∧ tparams.length = tps.length) ∧
    tcE (pCs P) (pSs P) GT (tparams.zip tps) (ids.zip Ts) body = some (erase U)
  | (.UninterpretedFun f, tps, Ts, U) => declared_types (pSs P) tps = true ∧
    ∃ f' us ps pts r body, lookup_interpretation (pIs P) f (erase_all tps) =
        .Ok (.Interpretation f' us ps pts r body) ∧
      ps.length = Ts.length ∧ (erase_all Ts = erase_all pts ∧ erase U = erase r) ∧
      tcE (pCs P) (pSs P) GT [] (ps.zip Ts) body = some (erase U)
  | (.Assumption p σ Γ, tps, Ts, U) =>
    (tps = [] ∧ Ts = [] ∧ U = .BooleanType) ∧
      AsmOk (progFuns P) (pCs P) (pSs P) GT p σ Γ

/-- The instances of `GT` are consistent with the program (`InstOk`). -/
def GTOk (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ GT, InstOk P GT q

/-- The instances of `GT` of functions of the program are consistent with it, with the other ones. -/
def FnsOk (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ GT, ∀ g, q.1 = .DefinedFun g → InstOk P GT q

theorem GTOk.fns {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) : FnsOk P GT :=
  fun q hq _ _ => hGT q hq

/-- What `FnsOk` says of an instance of a function of the program. -/
theorem FnsOk.fn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : FnsOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id} (hg : q.1 = .DefinedFun g) :
    ∃ nm tparams ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) ∧
      ids.length = q.2.2.1.length ∧
      (erase_all q.2.2.1 = erase_all (pts.map (esubst fun x => (tparams.zip q.2.1).lookup x)) ∧
        erase q.2.2.2 = erase (esubst (fun x => (tparams.zip q.2.1).lookup x) r) ∧
        declared_types (pSs P) q.2.1 = true ∧ tparams.length = q.2.1.length) ∧
      tcE (pCs P) (pSs P) GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body = some (erase q.2.2.2) := by
  obtain ⟨k, tps, Ts, U⟩ := q
  dsimp only at hg; subst hg
  exact hGT _ hq _ rfl

/-- What `GTOk` says of an instance of a function of the program. -/
theorem GTOk.fn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id} (hg : q.1 = .DefinedFun g) :
    ∃ nm tparams ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) ∧
      ids.length = q.2.2.1.length ∧
      (erase_all q.2.2.1 = erase_all (pts.map (esubst fun x => (tparams.zip q.2.1).lookup x)) ∧
        erase q.2.2.2 = erase (esubst (fun x => (tparams.zip q.2.1).lookup x) r) ∧
        declared_types (pSs P) q.2.1 = true ∧ tparams.length = q.2.1.length) ∧
      tcE (pCs P) (pSs P) GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body = some (erase q.2.2.2) :=
  hGT.fns.fn hq hg

/-- What `GTOk` says of an instance of an uninterpreted function. -/
theorem GTOk.unint {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {f : Id} (hf : q.1 = .UninterpretedFun f) :
    declared_types (pSs P) q.2.1 = true ∧
    ∃ f' us ps pts r body, lookup_interpretation (pIs P) f (erase_all q.2.1) =
        .Ok (.Interpretation f' us ps pts r body) ∧
      ps.length = q.2.2.1.length ∧ (erase_all q.2.2.1 = erase_all pts ∧ erase q.2.2.2 = erase r) ∧
        tcE (pCs P) (pSs P) GT [] (ps.zip q.2.2.1) body = some (erase q.2.2.2) := by
  obtain ⟨k, tps, Ts, U⟩ := q
  dsimp only at hf; subst hf
  exact hGT _ hq

theorem gtOk_nil {P : Program} : GTOk P [] := fun q hq => by cases hq

/-- What a data value of the sort `s` at `tps`, of a constructor whose fields are of the types `Fs`,
has of the custom equality of its sort: its fields are of types with an equality, and the equality
has an instance, in instances whose bodies type check, from two lists of fields of these types to
Booleans. Evaluation calls it on the fields of the values it compares. -/
def EqEv (P : Program) (s : Id) (tps Fs : List Ty) : Prop :=
  eqTys (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase_all Fs) = true ∧
    ∃ GT, GTOk P GT ∧ eqOk (pSs P) GT s tps Fs = true

/-- What the type `T` says for `T` to be a type of `CmpTy`, whose components are of `S`. -/
def CmpStep (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .FunctionType _ _ => True
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .SetType T => S T
  | .MapType K W => foTy ss (foSorts cs ss) K = true ∧ KeyTy cs ss (.MapType K .UnitType) ∧ S W
  | .ADTType s tps => sortEq ss s = false ∧
    ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | .RefinementType _ T _ => S T
  | _ => False

/-- Types whose values without closures the semantics always compares with any value of the type,
by their normal forms: built of scalars and function types by tuples, sets, maps of first-order
keys and sorts without equalities of their own. The keys of maps are of types that the program
counts as infinite (`KeyTy`), since the semantics compares the maps of finite types of keys key by
key. The greatest such set of types. -/
def CmpTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → CmpStep cs ss S U

/-- The check of the keys of the maps of a map type is that of the type of its keys. -/
theorem foKeys_map_keys {cs : List Constructor} {ss : List ADTSort} {K V : Ty}
    (h : foKeys cs ss (.MapType K V) = true) : foKeys cs ss (.MapType K .UnitType) = true := by
  simp only [foKeys, keyCTy, Bool.and_eq_true] at h ⊢; exact ⟨h.1, trivial⟩

/-- The check of the keys of maps of the type of keys `K`: `K` is `countless`, and its own maps
pass the check. -/
theorem foKeys_map_iff {cs : List Constructor} {ss : List ADTSort} {K : Ty} :
    foKeys cs ss (.MapType K .UnitType) = true ↔ countless K = true ∧ foKeys cs ss K = true := by
  simp only [foKeys, keyCTy, Bool.and_eq_true, keyCnt_true, and_true]

/-- Values without closures that the equality finds the same. -/
def CE (x y : Value) : Prop :=
  canonD x = canonD y ∧ contains_function x = false ∧ contains_function y = false

/-- The elements `xs` and `ys` of two sets are matched, each with one of the other: at the same
position of `as` and `bs`, or as values without closures that the equality finds the same. -/
def Mem2 (as bs xs ys : List Value) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, (x, y) ∈ as.zip bs ∨ CE x y) ∧
    ∀ y ∈ ys, ∃ x ∈ xs, (x, y) ∈ as.zip bs ∨ CE x y

/-- A relation at types lifted to lists of values, position by position. -/
def RelL (R : Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => R T x y ∧ RelL R Ts xs ys
  | _, _, _ => False

/-- Functions related at the level `d` with the oracles of `Ws`, given the relations `R V j` of the
levels below with the oracles of `V`: with any oracles `V` of `Ws`, at every level `j < d`, arguments
related by `R V j` give results related by `R V j`, where one of the functions has a result, the
other eventually, with each oracle of `V`. -/
def FOg (Ws : Oracle → Prop) (P : Program)
    (R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop) (d : Nat) (Ts : List Ty) (U : Ty)
    (f g : Value) : Prop :=
  ∀ V : Oracle → Prop, (∀ W, V W → Ws W) → ∀ j, j < d → ∀ xs ys, RelL (R V j) Ts xs ys →
    ∀ W, V W → ∀ n r,
      (apply W P true n f xs = .Ok r →
        ∃ N r', R V j U r r' ∧ ∀ m, N ≤ m → apply W P true m g ys = .Ok r') ∧
      (apply W P true n g ys = .Ok r →
        ∃ N r', R V j U r' r ∧ ∀ m, N ≤ m → apply W P true m f xs = .Ok r')

/-- The custom equality of a data value `a` answers at the level `d` as that of `a'`: at every
level `j < d`, against values related by `R j` at its type, the second eventually gives the
answer of the first. -/
def EQg (O : Oracle) (P : Program) (R : Nat → Ty → Value → Value → Prop) (d : Nat) (s : Id)
    (tps : List Ty) (a a' : Value) : Prop :=
  ∀ j, j < d → ∀ w w', R j (.ADTType s tps) w w' → ∀ n v, O.value_eq P n a w = .Ok v →
    ∃ N, ∀ m, N ≤ m → O.value_eq P m a' w' = .Ok v

mutual
/-- Values related at the level `d`, given the relations `R j` of the levels below. As `TR`, but
functions related by their values (`fo`) relate at arguments of the levels below, of any types. -/
inductive TRg (Ws : Oracle → Prop) (P : Program) (R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → Value → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TRg Ws P R d T v v
  | tuple {Ts : List Ty} {xs ys : List Value} (h : TRLg Ws P R d Ts xs ys) :
      TRg Ws P R d (.TupleType Ts) (.TupleV xs) (.TupleV ys)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs ys : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TRLg Ws P R d (erase_all Fs) xs ys)
      (heq : sortEq (pSs P) s = true → EqEv P s tps Fs) (hta : t = tps) :
      TRg Ws P R d (.ADTType s tps) (.ADTV c t xs) (.ADTV c t ys)
  | fo {Ts : List Ty} {U : Ty} {f g : Value} (h : FOg Ws P R d Ts U f g)
      (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
      TRg Ws P R d (.FunctionType Ts U) f g
  | prop {e : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TRg Ws P R d (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) :
      TRg Ws P R d .PropType (.PropV e (.Env tys vs1)) (.PropV e (.Env tys vs2))
  | set {T t : Ty} {xs ys : List Value} (h : TREg Ws P R d T xs ys)
      (hok : storedOk T t xs = true ∧ storedOk T t ys = true) :
      TRg Ws P R d (.SetType T) (.SetV t xs) (.SetV t ys)
  | bag {T t : Ty} {xs ys : List BagEntry} (h : TRBg Ws P R d T xs ys) :
      TRg Ws P R d (.BagType T) (.BagV t xs) (.BagV t ys)
  | map {K V k t : Ty} {xs ys : List MapEntry} {a b : Value} (h : TRMg Ws P R d K V xs ys)
      (hd : TRg Ws P R d V a b) (hok : MapOk K V k t xs ys) :
      TRg Ws P R d (.MapType K V) (.MapV k t xs a) (.MapV k t ys b)
  /-- values of a refinement type: related at the type it refines -/
  | refine {x : Id} {T : Ty} {p : Expr} {a b : Value} (h : TRg Ws P R d T a b) :
      TRg Ws P R d (.RefinementType x T p) a b
  /-- values of a first-order type that the equality finds the same (`canonD`) -/
  | perm {T : Ty} {a b : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
      (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
      (h : canonD a = canonD b) : TRg Ws P R d T a b
  /-- values of a first-order type with the same key-aware normal form -/
  | permK {T : Ty} {a b : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
      (hKc : KeyTyK (pCs P) (pSs P) T)
      (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
      (h : canonK a = canonK b) : TRg Ws P R d T a b
  /-- maps of first-order keys whose entries of each class of keys are related, given defaults -/
  | mapS {K V k t k' t' : Ty} {xs ys : List MapEntry} {a b : Value}
      (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
      (h : ∀ κ, TRCg Ws P R d K V a b (clsE κ xs) (clsE κ ys)) (hd : TRg Ws P R d V a b)
      (hok : MapsOk K V k t k' t' xs ys) :
      TRg Ws P R d (.MapType K V) (.MapV k t xs a) (.MapV k' t' ys b)
  /-- sets that match each element of one with one of the other -/
  | setS {T t t' : Ty} {as bs xs ys : List Value} (hT : CmpTy (pCs P) (pSs P) T)
      (hx : valAll (pCs P) (pSs P) T xs = true) (hy : valAll (pCs P) (pSs P) T ys = true)
      (h : TREg Ws P R d T as bs) (hm : Mem2 as bs xs ys)
      (hok : storedOk T t xs = true ∧ storedOk T t' ys = true) :
      TRg Ws P R d (.SetType T) (.SetV t xs) (.SetV t' ys)
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding}
      (GT : List (Callee × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TRg Ws P R d (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) (hag : TyAgree σ tys) :
      TRg Ws P R d (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
        (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2))

/-- `TRg` position by position. -/
inductive TRLg (Ws : Oracle → Prop) (P : Program) (R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop) (d : Nat) :
    List Ty → List Value → List Value → Prop where
  | nil : TRLg Ws P R d [] [] []
  | cons {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : TRg Ws P R d T a b)
      (t : TRLg Ws P R d Ts as bs) : TRLg Ws P R d (T :: Ts) (a :: as) (b :: bs)

/-- `TRg` of the elements of sets. -/
inductive TREg (Ws : Oracle → Prop) (P : Program) (R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → List Value → List Value → Prop where
  | nil {T : Ty} : TREg Ws P R d T [] []
  | cons {T : Ty} {a b : Value} {as bs : List Value} (h : TRg Ws P R d T a b)
      (t : TREg Ws P R d T as bs) : TREg Ws P R d T (a :: as) (b :: bs)

/-- `TRg` of the entries of bags, with the same multiplicities. -/
inductive TRBg (Ws : Oracle → Prop) (P : Program) (R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → List BagEntry → List BagEntry → Prop where
  | nil {T : Ty} : TRBg Ws P R d T [] []
  | cons {T : Ty} {a b : Value} {k : Int} {as bs : List BagEntry} (h : TRg Ws P R d T a b)
      (t : TRBg Ws P R d T as bs) : TRBg Ws P R d T (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- `TRg` of the keys and values of maps. -/
inductive TRMg (Ws : Oracle → Prop) (P : Program) (R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → Ty → List MapEntry → List MapEntry → Prop where
  | nil {K V : Ty} : TRMg Ws P R d K V [] []
  | cons {K V : Ty} {a b c e : Value} {as bs : List MapEntry} (h : TRg Ws P R d K a b)
      (hv : TRg Ws P R d V c e) (t : TRMg Ws P R d K V as bs) :
      TRMg Ws P R d K V (.MapEntry a c :: as) (.MapEntry b e :: bs)

/-- The entries of one class of keys of maps of the defaults `a` and `b`: related, or an entry of
one map whose value is related to the default of the other. -/
inductive TRCg (Ws : Oracle → Prop) (P : Program) (R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → Ty → Value → Value → List MapEntry → List MapEntry → Prop where
  | same {K V : Ty} {a b : Value} {xs ys : List MapEntry} (h : TRMg Ws P R d K V xs ys) :
      TRCg Ws P R d K V a b xs ys
  | left {K V : Ty} {a b k v : Value} (hV : CmpTy (pCs P) (pSs P) V)
      (hk : valTy (pCs P) (pSs P) K k = true) (h : TRg Ws P R d V v b) :
      TRCg Ws P R d K V a b [.MapEntry k v] []
  | right {K V : Ty} {a b k v : Value} (hV : CmpTy (pCs P) (pSs P) V)
      (hk : valTy (pCs P) (pSs P) K k = true) (h : TRg Ws P R d V a v) :
      TRCg Ws P R d K V a b [] [.MapEntry k v]
end

/-- The logical relation at the level `d`: `TRg` over the levels below. Functions of any types
relate at the level `d` when arguments related at a lower level give results related at that
level, so the relation is defined by recursion on the level, not by induction. -/
def TRk (Ws : Oracle → Prop) (P : Program) (d : Nat) : Ty → Value → Value → Prop :=
  TRg Ws P (fun V j T a b => if _ : j < d then TRk V P j T a b else False) d
termination_by d

/-- The levels below `d`. -/
def Rk (P : Program) (d : Nat) : (Oracle → Prop) → Nat → Ty → Value → Value → Prop :=
  fun V j T a b => if _ : j < d then TRk V P j T a b else False

theorem trk_def {Ws : Oracle → Prop} {P : Program} {d : Nat} : TRk Ws P d = TRg Ws P (Rk P d) d := by
  rw [TRk]; rfl

theorem rk_lt {Ws : Oracle → Prop} {P : Program} {d j : Nat} (h : j < d) : Rk P d Ws j = TRk Ws P j := by
  funext T a b; simp [Rk, h]

/-- A relation of closures for the typed relation to take. -/
structure LeafRel where
  /-- the relation of two closures at the types of their parameters and results -/
  rel : List Ty → Ty → Value → Value → Prop
  /-- Closures of one body in related environments are related too, and the relation says which
  closures may replace each other. Where this doesn't hold, two closures are related at their type
  exactly where `rel` relates them. -/
  syn : Prop
  /-- what is asked of the values, at their types, that closures are applied to -/
  asks : Ty → Value → Prop
  /-- the lambdas that may be evaluated in the body of a closure of the context `Γ0`, the type
  bindings `tys` and the environment `vs0`: where they are, their parameters and their bodies -/
  lams : List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List (Id × Ty) → List TypeBinding →
    List Binding → List (Id × Ty) → List Param → Expr → Prop
  /-- what holds of the typing substitution and the type bindings where expressions are
  evaluated -/
  tys : List (Id × Ty) → List TypeBinding → Prop
  /-- the propositions that may be assumed where the type bindings are these, in this context -/
  asms : List TypeBinding → List (Id × Ty) → Expr → Prop := fun _ _ _ => True
  /-- any two propositions are related, where `syn` doesn't hold: the relation is of values that no proposition is read
  from -/
  props : Prop := False

instance : CoeFun LeafRel fun _ => List Ty → Ty → Value → Value → Prop := ⟨LeafRel.rel⟩

/-- What the typed relation takes for related closures of a function type besides those of its own
cases, if anything. -/
abbrev Leaf := Option LeafRel

/-- What a leaf relation asks of the values that closures are applied to; nothing without one. -/
def leafAsks (l : Leaf) (T : Ty) (v : Value) : Prop := ∀ L, l = some L → L.asks T v

/-- What a leaf relation asks of the typing substitution and the type bindings of evaluation;
nothing without one. -/
def leafTys (l : Leaf) (σ : List (Id × Ty)) (tys : List TypeBinding) : Prop :=
  ∀ L, l = some L → L.tys σ tys

theorem leafTys_none {σ : List (Id × Ty)} {tys : List TypeBinding} : leafTys none σ tys :=
  fun _ h => by cases h

/-- The leaf relation lets `p` be assumed in the context `Γ` where the type bindings are `tys`; anything is without
one. -/
def leafAsms (l : Leaf) (tys : List TypeBinding) (Γ : List (Id × Ty)) (p : Expr) : Prop := ∀ L, l = some L → L.asms tys Γ p

/-- `leafAsks` of the values of the variables of `Γ`. -/
def leafEnv (l : Leaf) (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → leafAsks l (erase T) a

/-- Where expressions are evaluated: in the body of a closure of the context `ctx` and the type
bindings `tys`, with the environments `vs1` and `vs2` on either side. -/
structure Root where
  ctx : List (Id × Ty)
  tys : List TypeBinding
  vs1 : List Binding
  vs2 : List Binding

/-- The root with the environments of either side swapped. -/
def Root.swap (r : Root) : Root := ⟨r.ctx, r.tys, r.vs2, r.vs1⟩

open Classical in
/-- The parts of the expressions that may be evaluated at the root `r`: those with lambdas and assumptions of the
leaf relation, with the environments of either side. -/
noncomputable def leafParts (l : Leaf) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ : List (Id × Ty)) (r : Root) : Parts :=
  { Parts.all with
    lam := fun Γ ps b => decide (∀ L, l = some L →
      L.lams GT σ r.ctx r.tys r.vs1 Γ ps b ∧ L.lams GT σ r.ctx r.tys r.vs2 Γ ps b)
    asm := fun Γ p => decide (leafAsms l r.tys Γ p) }

theorem leafParts_none {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {r : Root} :
    leafParts none GT σ r = .all := by simp [leafParts, Parts.all, leafAsms]

theorem leafParts_lam {l : Leaf} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {r : Root} {ps : List Param} {b : Expr} :
    (leafParts l GT σ r).lam Γ ps b = true ↔ ∀ L, l = some L →
      L.lams GT σ r.ctx r.tys r.vs1 Γ ps b ∧ L.lams GT σ r.ctx r.tys r.vs2 Γ ps b := by
  simp [leafParts]

theorem leafParts_asm {l : Leaf} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {r : Root} {p : Expr} : (leafParts l GT σ r).asm Γ p = true ↔ leafAsms l r.tys Γ p := by
  simp [leafParts]

open Classical in
theorem leafParts_swap {l : Leaf} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {r : Root} : leafParts l GT σ r.swap = leafParts l GT σ r := by
  have h : ∀ Γ ps b, decide (∀ L, l = some L →
      L.lams GT σ r.ctx r.tys r.vs2 Γ ps b ∧ L.lams GT σ r.ctx r.tys r.vs1 Γ ps b) =
      decide (∀ L, l = some L →
      L.lams GT σ r.ctx r.tys r.vs1 Γ ps b ∧ L.lams GT σ r.ctx r.tys r.vs2 Γ ps b) :=
    fun _ _ _ => decide_eq_decide.2 (forall_congr' fun L => imp_congr_right fun _ => and_comm)
  simp only [leafParts, Root.swap]
  congr 1
  funext Γ ps b
  exact h Γ ps b

/-- The environment `vs`, of the context `Γ`, extends the environment `vs0` of the context `Γ0`:
`Γ` extends `Γ0` with variables `Δ'`, and `vs` agrees with `vs0` on the others. -/
def Rooted (Γ0 : List (Id × Ty)) (vs0 : List Binding) (Γ : List (Id × Ty)) (vs : List Binding) :
    Prop :=
  ∃ Δ', Γ = Δ' ++ Γ0 ∧ ∀ x, x ∉ Δ'.map Prod.fst → lookup_var vs x = lookup_var vs0 x

/-- `Rooted`, on the free variables of `e`. -/
def RootAt (Γ0 : List (Id × Ty)) (vs0 : List Binding) (Γ : List (Id × Ty)) (vs : List Binding)
    (e : Expr) : Prop :=
  ∃ Δ', Γ = Δ' ++ Γ0 ∧ ∀ x, occurs_free x e = true → x ∉ Δ'.map Prod.fst →
    lookup_var vs x = lookup_var vs0 x

theorem rooted_self {Γ : List (Id × Ty)} {vs : List Binding} : Rooted [] vs Γ vs :=
  ⟨Γ, (List.append_nil Γ).symm, fun _ _ => rfl⟩

theorem Rooted.cons {Γ0 Γ : List (Id × Ty)} {vs0 vs : List Binding} (h : Rooted Γ0 vs0 Γ vs)
    (y : Id) (U : Ty) (a : Value) : Rooted Γ0 vs0 ((y, U) :: Γ) (.Binding y a :: vs) := by
  obtain ⟨Δ', rfl, h⟩ := h
  refine ⟨(y, U) :: Δ', rfl, fun x hx => ?_⟩
  simp only [List.map_cons, List.mem_cons, not_or] at hx
  simp only [lookup_var, hx.1, dite_false]
  exact h x hx.2

theorem Rooted.bind {Γ0 Γ : List (Id × Ty)} {vs0 vs : List Binding} (h : Rooted Γ0 vs0 Γ vs) :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
      ids.length = Ts.length → bind_all ids xs = .Ok bs →
      Rooted Γ0 vs0 (ids.zip Ts ++ Γ) (append_env bs vs)
  | [], Ts, xs, bs, _, hb => by
    cases xs with
    | nil => rw [bind_all] at hb; cases hb; simpa [append_env] using h
    | cons => simp [bind_all] at hb
  | y :: ids, [], xs, bs, hl, hb => by simp at hl
  | y :: ids, T :: Ts, xs, bs, hl, hb => by
    cases xs with
    | nil => simp [bind_all] at hb
    | cons x xs =>
      rw [bind_all] at hb
      split at hb
      · rename_i cs hc
        cases hb
        exact (Rooted.bind h (by simpa using hl) hc).cons y T x
      all_goals cases hb

/-- An environment that extends one of a root, where the free variables of `e` agree with it,
extends it on those of `e`. -/
theorem Rooted.at {Γ0 Γ : List (Id × Ty)} {vs0 vs ws : List Binding} {e : Expr}
    (h : Rooted Γ0 vs0 Γ vs) (hw : ∀ x, occurs_free x e = true → lookup_var ws x = lookup_var vs x) :
    RootAt Γ0 vs0 Γ ws e := by
  obtain ⟨Δ', rfl, h⟩ := h
  exact ⟨Δ', rfl, fun x hx hn => (hw x hx).trans (h x hn)⟩

theorem leafAsks_none {T : Ty} {v : Value} : leafAsks none T v := fun _ h => by cases h

theorem leafEnv_none {Γ : List (Id × Ty)} {vs : List Binding} : leafEnv none Γ vs :=
  fun _ _ _ _ _ => leafAsks_none

theorem leafEnv_cons {l : Leaf} {Γ : List (Id × Ty)} {vs : List Binding} (h : leafEnv l Γ vs)
    (y : Id) {T : Ty} {a : Value} (ha : leafAsks l (erase T) a) :
    leafEnv l ((y, T) :: Γ) (.Binding y a :: vs) := by
  intro x U w hx hw
  by_cases hxy : x = y
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hx
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hw
    subst hx hw; exact ha
  · simp only [ibVarTy, hxy, ite_false] at hx
    simp only [lookup_var, hxy, dite_false] at hw
    exact h x U w hx hw

theorem leafEnv_bind {l : Leaf} {Γ : List (Id × Ty)} {vs : List Binding} (h : leafEnv l Γ vs) :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
      List.Forall₂ (leafAsks l) (erase_all Ts) xs → bind_all ids xs = .Ok bs →
      leafEnv l (ids.zip Ts ++ Γ) (append_env bs vs)
  | [], Ts, xs, bs, hx, hb => by
    cases xs with
    | nil => rw [bind_all] at hb; cases hb; simpa [append_env] using h
    | cons => simp [bind_all] at hb
  | y :: ids, [], xs, bs, hx, hb => by
    rw [erase_all] at hx; cases hx; simp [bind_all] at hb
  | y :: ids, T :: Ts, xs, bs, hx, hb => by
    rw [erase_all] at hx
    cases hx with
    | cons ha t =>
      rw [bind_all] at hb
      split at hb
      · rename_i cs hc
        cases hb
        exact leafEnv_cons (leafEnv_bind h t hc) y ha
      all_goals cases hb

/-- `Γ` has the types of the free variables of `e` that the environment `vs` binds, and of no other
free variable. The variables that `e` reads have types in `Γ`, so they are bound; those that only
the types in `e` mention needn't be. -/
def CtxBound (Γ : List (Id × Ty)) (vs : List Binding) (e : Expr) : Prop :=
  ∀ x, occurs_free x e = true → ((ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vs x = .Ok a)

/-- `p` holds where the typed relation takes a leaf relation: related values are then those of
type-checked closures. -/
class Side (l : Leaf) (p : Prop) : Prop where
  out : ∀ L, l = some L → p

instance {p : Prop} : Side none p := ⟨fun _ h => by cases h⟩

/-- `p` holds where the typed relation takes a leaf relation, and this lets closures be related by
their bodies and environments. -/
class SideC (l : Leaf) (p : Prop) : Prop where
  out : ∀ L, l = some L → L.syn ∧ p

instance {p : Prop} : SideC none p := ⟨fun _ h => by cases h⟩

/-- Where the closures of `Lambda ps b` in the environments `vs1` and `vs2` may replace each other
by a leaf relation: both environments bind the variables of `Γ` to values that it asks for, it asks
for both closures, the body has lambdas that may be evaluated, and the leaf relation asks nothing
more of the type bindings. -/
def CloSide (P : Program) (l : Leaf) (GT : List (Callee × List Ty × List Ty × Ty)) (σ Γ : List (Id × Ty))
    (ps : List Param) (b : Expr) (U : Ty) (tys : List TypeBinding) (vs1 vs2 : List Binding) : Prop :=
  (CtxBound Γ vs1 (.Lambda ps b) ∧ CtxBound Γ vs2 (.Lambda ps b)) ∧
    (leafEnv l Γ vs1 ∧ leafEnv l Γ vs2) ∧
    (leafAsks l (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys vs1)) ∧
      leafAsks l (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys vs2))) ∧
    partsOk (leafParts l GT σ ⟨Γ, tys, vs1, vs2⟩) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = true ∧
    leafTys l σ tys

theorem CloSide.symm {P : Program} {l : Leaf} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs1 vs2 : List Binding} (h : CloSide P l GT σ Γ ps b U tys vs1 vs2) :
    CloSide P l GT σ Γ ps b U tys vs2 vs1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm,
    by rw [show (⟨Γ, tys, vs2, vs1⟩ : Root) = Root.swap ⟨Γ, tys, vs1, vs2⟩ from rfl, leafParts_swap]
       exact h.2.2.2.1,
    h.2.2.2.2⟩

theorem SideC.side {l : Leaf} {p : Prop} (h : SideC l p) : Side l p := ⟨fun L hL => (h.out L hL).2⟩

mutual
/-- Values related at a type, given a leaf relation: closures that it relates may replace each
other. Without one, closures may also be related by their values (`fo`). -/
inductive TRi (P : Program) :
    (Oracle → Prop) → Leaf → Ty → Value → Value → Prop where
  | base {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {v : Value} (h : baseV T v = true) : TRi P Ws l T v v
  | tuple {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value} (h : TRLi P Ws l Ts xs ys) :
      TRi P Ws l (.TupleType Ts) (.TupleV xs) (.TupleV ys)
  | adt {Ws : Oracle → Prop} {l : Leaf} {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs ys : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TRLi P Ws l (erase_all Fs) xs ys)
      (heq : sortEq (pSs P) s = true → EqEv P s tps Fs) (hta : t = tps) :
      TRi P Ws l (.ADTType s tps) (.ADTV c t xs) (.ADTV c t ys)
  /-- closures related by their values: only without a leaf relation -/
  | fo {Ws : Oracle → Prop} {Ts : List Ty} {U : Ty} {f g : Value} (hlev : ∀ d, FOg Ws P (Rk P d) d Ts U f g)
      (res : (Oracle → Prop) → Oracle → Int → List Value → List Value → Value → Value)
      (bnd : (Oracle → Prop) → Oracle → Int → List Value → List Value → Value → Int)
      (hrel : ∀ V W n xs ys r, (∀ W, V W → Ws W) → V W → (∀ j, RelL (TRk V P j) Ts xs ys) → apply W P true n f xs = .Ok r →
        TRi P V none U r (res V W n xs ys r))
      (hev : ∀ V W n xs ys r, (∀ W, V W → Ws W) → V W → (∀ j, RelL (TRk V P j) Ts xs ys) → apply W P true n f xs = .Ok r →
        ∀ m, bnd V W n xs ys r ≤ m → apply W P true m g ys = .Ok (res V W n xs ys r))
      (res' : (Oracle → Prop) → Oracle → Int → List Value → List Value → Value → Value)
      (bnd' : (Oracle → Prop) → Oracle → Int → List Value → List Value → Value → Int)
      (hrel' : ∀ V W n xs ys r, (∀ W, V W → Ws W) → V W → (∀ j, RelL (TRk V P j) Ts xs ys) → apply W P true n g ys = .Ok r →
        TRi P V none U (res' V W n xs ys r) r)
      (hev' : ∀ V W n xs ys r, (∀ W, V W → Ws W) → V W → (∀ j, RelL (TRk V P j) Ts xs ys) → apply W P true n g ys = .Ok r →
        ∀ m, bnd' V W n xs ys r ≤ m → apply W P true m f xs = .Ok (res' V W n xs ys r))
      (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
      TRi P Ws none (.FunctionType Ts U) f g
  /-- a closure in place of another that the leaf relation relates it to -/
  | comp {Ws : Oracle → Prop} {L : LeafRel} {Ts : List Ty} {U : Ty} {a b c : Value} {hs : L.syn}
      (h : TRi P Ws (some L) (.FunctionType Ts U) a b) (hL : L Ts U b c)
      (ha : ∃ ps b env, a = .ClosureV ps b env) (hc : ∃ ps b env, c = .ClosureV ps b env) :
      TRi P Ws (some L) (.FunctionType Ts U) a c
  /-- closures that the leaf relation relates, where it alone relates closures -/
  | sem {Ws : Oracle → Prop} {L : LeafRel} {Ts : List Ty} {U : Ty} {a c : Value} {hs : ¬L.syn}
      (h : L Ts U a c) (ha : ∃ ps b env, a = .ClosureV ps b env)
      (hc : ∃ ps b env, c = .ClosureV ps b env) : TRi P Ws (some L) (.FunctionType Ts U) a c
  | prop {Ws : Oracle → Prop} {l : Leaf} {e : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TRi P Ws l (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) [hsd : SideC l (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e)] :
      TRi P Ws l .PropType (.PropV e (.Env tys vs1)) (.PropV e (.Env tys vs2))
  /-- any propositions, where the leaf relation says nothing of them -/
  | any {Ws : Oracle → Prop} {L : LeafRel} {e e' : Expr} {env env' : Env} {hs : ¬L.syn ∧ L.props} :
      TRi P Ws (some L) .PropType (.PropV e env) (.PropV e' env')
  | set {Ws : Oracle → Prop} {l : Leaf} {T t : Ty} {xs ys : List Value} (h : TREi P Ws l T xs ys)
      (hok : storedOk T t xs = true ∧ storedOk T t ys = true) :
      TRi P Ws l (.SetType T) (.SetV t xs) (.SetV t ys)
  | bag {Ws : Oracle → Prop} {l : Leaf} {T t : Ty} {xs ys : List BagEntry} (h : TRBi P Ws l T xs ys)
      [hsd : Side l (erase t = erase T)] :
      TRi P Ws l (.BagType T) (.BagV t xs) (.BagV t ys)
  | map {Ws : Oracle → Prop} {l : Leaf} {K V k t : Ty} {xs ys : List MapEntry} {d d' : Value} (h : TRMi P Ws l K V xs ys)
      (hd : TRi P Ws l V d d') (hok : MapOk K V k t xs ys) :
      TRi P Ws l (.MapType K V) (.MapV k t xs d) (.MapV k t ys d')
  /-- values of a refinement type: related at the type it refines -/
  | refine {Ws : Oracle → Prop} {l : Leaf} {x : Id} {T : Ty} {p : Expr} {a b : Value} (h : TRi P Ws l T a b) :
      TRi P Ws l (.RefinementType x T p) a b
  /-- values of a first-order type with the same normal form up to order: sets and maps that list
  their elements in another order. The keys of its maps are of types that the program counts as
  infinite (`FoKeys`): the semantics compares maps of finite types of keys key by key, whatever
  their normal forms -/
  | perm {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
      (hKc : FoKeys P T)
      (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
      (h : canonD a = canonD b) : TRi P Ws l T a b
  /-- values of a first-order type with the same key-aware normal form (`canonK`): maps whose keys
  are Booleans or bit-vectors that look up the same values at each key of the type, whatever their
  defaults, which the semantics never sees (`value_eq_cmpK`), and values built of these -/
  | permK {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}
      (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) (hKc : KeyTyK (pCs P) (pSs P) T)
      (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
      (h : canonK a = canonK b) : TRi P Ws l T a b
  /-- maps of first-order keys whose entries of each class of keys are related, given their
  defaults: maps that list the entries of different classes in another order, or leave out entries
  of the value of the default. The keys are compared by their normal forms (`FoKeys`). Entries may
  be left out only at types of keys that the program counts as infinite (`countless`): the
  semantics compares the maps of a finite type of keys that cover it key by key, whatever their
  defaults, so elsewhere the maps have the same classes of keys -/
  | mapS {Ws : Oracle → Prop} {l : Leaf} {K V k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
      (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
      (hKc : FoKeys P K)
      (hcov : countless K = true ∨ ∀ κ, clsE κ xs = [] ↔ clsE κ ys = [])
      (h : ∀ κ, TRCi P Ws l K V d d' (clsE κ xs) (clsE κ ys)) (hd : TRi P Ws l V d d')
      (hok : MapsOk K V k t k' t' xs ys) :
      TRi P Ws l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d')
  /-- sets that match each element of one with one of the other, related to it or, without
  closures, the same up to the equality: sets that list their elements in another order, or keep
  other elements among those that the equality finds the same -/
  | setS {Ws : Oracle → Prop} {l : Leaf} {T t t' : Ty} {as bs xs ys : List Value} (hT : CmpTy (pCs P) (pSs P) T)
      (hx : valAll (pCs P) (pSs P) T xs = true) (hy : valAll (pCs P) (pSs P) T ys = true)
      (h : TREi P Ws l T as bs) (hm : Mem2 as bs xs ys)
      (hok : storedOk T t xs = true ∧ storedOk T t' ys = true) :
      TRi P Ws l (.SetType T) (.SetV t xs) (.SetV t' ys)
  | clo {Ws : Oracle → Prop} {l : Leaf} {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding}
      (GT : List (Callee × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TRi P Ws l (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) (hag : TyAgree σ tys)
      [hsd : SideC l (CloSide P l GT σ Γ ps b U tys vs1 vs2)] :
      TRi P Ws l (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
        (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2))

/-- Lists of values related at their types, position by position. -/
inductive TRLi (P : Program) :
    (Oracle → Prop) → Leaf → List Ty → List Value → List Value → Prop where
  | nil {Ws : Oracle → Prop} {l : Leaf} : TRLi P Ws l [] [] []
  | cons {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : TRi P Ws l T a b)
      (t : TRLi P Ws l Ts as bs) : TRLi P Ws l (T :: Ts) (a :: as) (b :: bs)

/-- Elements of sets related at the type `T`, position by position. -/
inductive TREi (P : Program) :
    (Oracle → Prop) → Leaf → Ty → List Value → List Value → Prop where
  | nil {Ws : Oracle → Prop} {l : Leaf} {T : Ty} : TREi P Ws l T [] []
  | cons {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value} {as bs : List Value} (h : TRi P Ws l T a b) (t : TREi P Ws l T as bs) :
      TREi P Ws l T (a :: as) (b :: bs)

/-- Entries of bags related at the type `T`, with the same multiplicities. -/
inductive TRBi (P : Program) :
    (Oracle → Prop) → Leaf → Ty → List BagEntry → List BagEntry → Prop where
  | nil {Ws : Oracle → Prop} {l : Leaf} {T : Ty} : TRBi P Ws l T [] []
  | cons {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value} {k : Int} {as bs : List BagEntry} (h : TRi P Ws l T a b)
      (t : TRBi P Ws l T as bs) : TRBi P Ws l T (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- Entries of maps whose keys are related at `K` and values at `V`. -/
inductive TRMi (P : Program) :
    (Oracle → Prop) → Leaf → Ty → Ty → List MapEntry → List MapEntry → Prop where
  | nil {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} : TRMi P Ws l K V [] []
  | cons {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {a b c d : Value} {as bs : List MapEntry} (h : TRi P Ws l K a b)
      (hv : TRi P Ws l V c d) (t : TRMi P Ws l K V as bs) :
      TRMi P Ws l K V (.MapEntry a c :: as) (.MapEntry b d :: bs)

/-- The entries of one class of keys of maps of the defaults `d` and `d'`: related, or an entry of
one map whose value is related to the default of the other. -/
inductive TRCi (P : Program) :
    (Oracle → Prop) → Leaf → Ty → Ty → Value → Value → List MapEntry → List MapEntry → Prop where
  | same {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry} (h : TRMi P Ws l K V xs ys) :
      TRCi P Ws l K V d d' xs ys
  | left {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' k v : Value} (hV : CmpTy (pCs P) (pSs P) V)
      (hk : valTy (pCs P) (pSs P) K k = true) (h : TRi P Ws l V v d') :
      TRCi P Ws l K V d d' [.MapEntry k v] []
  | right {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' k v : Value} (hV : CmpTy (pCs P) (pSs P) V)
      (hk : valTy (pCs P) (pSs P) K k = true) (h : TRi P Ws l V d v) :
      TRCi P Ws l K V d d' [] [.MapEntry k v]
end

/-- `TRi`, by the oracles first. -/
abbrev TRq (Ws : Oracle → Prop) (P : Program) := TRi P Ws
/-- `TRLi`, by the oracles first. -/
abbrev TRLq (Ws : Oracle → Prop) (P : Program) := TRLi P Ws
/-- `TREi`, by the oracles first. -/
abbrev TREq (Ws : Oracle → Prop) (P : Program) := TREi P Ws
/-- `TRBi`, by the oracles first. -/
abbrev TRBq (Ws : Oracle → Prop) (P : Program) := TRBi P Ws
/-- `TRMi`, by the oracles first. -/
abbrev TRMq (Ws : Oracle → Prop) (P : Program) := TRMi P Ws
/-- `TRCi`, by the oracles first. -/
abbrev TRCq (Ws : Oracle → Prop) (P : Program) := TRCi P Ws

/-- Values related at a type, without a leaf relation. -/
abbrev TR (Ws : Oracle → Prop) (P : Program) := TRq Ws P none
/-- `TR` position by position. -/
abbrev TRL (Ws : Oracle → Prop) (P : Program) := TRLq Ws P none
/-! ## The relation is symmetric -/

theorem Mem2.symm {as bs xs ys : List Value} (h : Mem2 as bs xs ys) : Mem2 bs as ys xs := by
  have hz : ∀ {x y : Value}, (x, y) ∈ as.zip bs → (y, x) ∈ bs.zip as := fun {x y} h => by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 h
    simp only [List.getElem_zip, Prod.mk.injEq] at h
    simp only [List.length_zip] at hi
    exact List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip]; omega, by simp [h.1, h.2]⟩
  exact ⟨fun y hy => let ⟨x, hx, h⟩ := h.2 y hy; ⟨x, hx, h.imp hz fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩,
    fun x hx => let ⟨y, hy, h⟩ := h.1 x hx; ⟨y, hy, h.imp hz fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩⟩

theorem MapOk.symm {K V k t : Ty} {xs ys : List MapEntry} (h : MapOk K V k t xs ys) :
    MapOk K V k t ys xs := ⟨h.2.1, h.1, h.2.2⟩

theorem MapsOk.symm {K V k t k' t' : Ty} {xs ys : List MapEntry} (h : MapsOk K V k t k' t' xs ys) :
    MapsOk K V k' t' k t ys xs := ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩

/-- Environments that bind the variables of a context alike, one way and the other. -/
theorem env_symm {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} {R : Ty → Value → Value → Prop}
    (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x ≠ .Stuck)
    (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
      lookup_var vs2 x = .Ok a' → R T a a')
    (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck → lookup_var vs2 x = .Stuck) :
    (∀ x T a, ibVarTy Γ x = some T → lookup_var vs2 x = .Ok a → lookup_var vs1 x ≠ .Stuck) ∧
      (∀ x T a a', ibVarTy Γ x = some T → lookup_var vs2 x = .Ok a →
        lookup_var vs1 x = .Ok a' → R T a' a) ∧
      ∀ x T, ibVarTy Γ x = some T → lookup_var vs2 x = .Stuck → lookup_var vs1 x = .Stuck := by
  refine ⟨fun x T a hx h h' => ?_, fun x T a a' hx h h' => hval x T a' a hx h' h, fun x T hx h => ?_⟩
  · rw [hstk x T hx h'] at h; cases h
  · rcases Inox.Canon.lookup_cases vs1 x with ⟨a, h1⟩ | h1
    · exact absurd h (hdom x T a hx h1)
    · exact h1

theorem relL_symm {R : Ty → Value → Value → Prop} (hR : ∀ T a b, R T a b → R T b a) :
    ∀ {Ts : List Ty} {xs ys : List Value}, RelL R Ts xs ys → RelL R Ts ys xs
  | [], [], [], _ => trivial
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [RelL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, h => ⟨hR _ _ _ h.1, relL_symm hR h.2⟩

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program}

theorem FOg.symm {R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop}
    (hR : ∀ V j T a b, R V j T a b → R V j T b a) {d : Nat} {Ts : List Ty} {U : Ty} {f g : Value}
    (h : FOg Ws P R d Ts U f g) : FOg Ws P R d Ts U g f := fun V hV j hj xs ys hxy W hW n r =>
  have h := h V hV j hj ys xs (relL_symm (hR V j) hxy) W hW n r
  ⟨fun hr => let ⟨N, r', h1, h2⟩ := h.2 hr; ⟨N, r', hR _ _ _ _ _ h1, h2⟩,
    fun hr => let ⟨N, r', h1, h2⟩ := h.1 hr; ⟨N, r', hR _ _ _ _ _ h1, h2⟩⟩

section
variable {R : (Oracle → Prop) → Nat → Ty → Value → Value → Prop} {d : Nat}

mutual
theorem trg_symm (hR : ∀ V j T a b, R V j T a b → R V j T b a) : ∀ {T : Ty} {a b : Value}, TRg Ws P R d T a b → TRg Ws P R d T b a
  | _, _, _, .base h => .base h
  | _, _, _, .tuple h => .tuple (trlg_symm hR h)
  | _, _, _, .adt hF h heq hta => .adt hF (trlg_symm hR h) heq hta
  | _, _, _, .fo h hf hg => .fo (h.symm hR) hg hf
  | _, _, _, .prop Γ hfv hdom hval hstk =>
    have h := env_symm (R := fun T a b => TRg Ws P R d (erase T) b a) hdom
      (fun x T a a' h1 h2 h3 => trg_symm hR (hval x T a a' h1 h2 h3)) hstk
    .prop Γ hfv h.1 h.2.1 h.2.2
  | _, _, _, .set h hok => .set (treg_symm hR h) hok.symm
  | _, _, _, .bag h => .bag (trbg_symm hR h)
  | _, _, _, .map h hd hok => .map (trmg_symm hR h) (trg_symm hR hd) hok.symm
  | _, _, _, .refine h => .refine (trg_symm hR h)
  | _, _, _, .perm hT ha hb h => .perm hT hb ha h.symm
  | _, _, _, .permK hT hKc ha hb h => .permK hT hKc hb ha h.symm
  | _, _, _, .mapS hK h hd hok => .mapS hK (fun κ => trcg_symm hR (h κ)) (trg_symm hR hd) hok.symm
  | _, _, _, .setS hT hx hy h hm hok => .setS hT hy hx (treg_symm hR h) hm.symm hok.symm
  | _, _, _, .clo GT hGT σ Γ hb hdom hval hstk hag =>
    have h := env_symm (R := fun T a b => TRg Ws P R d (erase T) b a) hdom
      (fun x T a a' h1 h2 h3 => trg_symm hR (hval x T a a' h1 h2 h3)) hstk
    .clo GT hGT σ Γ hb h.1 h.2.1 h.2.2 hag

theorem trlg_symm (hR : ∀ V j T a b, R V j T a b → R V j T b a) : ∀ {Ts : List Ty} {xs ys : List Value}, TRLg Ws P R d Ts xs ys →
    TRLg Ws P R d Ts ys xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons (trg_symm hR h) (trlg_symm hR t)

theorem treg_symm (hR : ∀ V j T a b, R V j T a b → R V j T b a) : ∀ {T : Ty} {xs ys : List Value}, TREg Ws P R d T xs ys → TREg Ws P R d T ys xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons (trg_symm hR h) (treg_symm hR t)

theorem trbg_symm (hR : ∀ V j T a b, R V j T a b → R V j T b a) : ∀ {T : Ty} {xs ys : List BagEntry}, TRBg Ws P R d T xs ys →
    TRBg Ws P R d T ys xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons (trg_symm hR h) (trbg_symm hR t)

theorem trmg_symm (hR : ∀ V j T a b, R V j T a b → R V j T b a) : ∀ {K V : Ty} {xs ys : List MapEntry}, TRMg Ws P R d K V xs ys →
    TRMg Ws P R d K V ys xs
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h hv t => .cons (trg_symm hR h) (trg_symm hR hv) (trmg_symm hR t)

theorem trcg_symm (hR : ∀ V j T a b, R V j T a b → R V j T b a) : ∀ {K V : Ty} {a b : Value} {xs ys : List MapEntry},
    TRCg Ws P R d K V a b xs ys → TRCg Ws P R d K V b a ys xs
  | _, _, _, _, _, _, .same h => .same (trmg_symm hR h)
  | _, _, _, _, _, _, .left hV hk h => .right hV hk (trg_symm hR h)
  | _, _, _, _, _, _, .right hV hk h => .left hV hk (trg_symm hR h)
end
end

/-- The logical relation is symmetric at every level. -/
theorem trk_symm {d : Nat} : ∀ {Ws : Oracle → Prop} {T : Ty} {a b : Value}, TRk Ws P d T a b → TRk Ws P d T b a := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Ws T a b h
    rw [trk_def] at h ⊢
    refine trg_symm (fun V j T a b h => ?_) h
    by_cases hj : j < d
    · rw [rk_lt hj] at h ⊢; exact ih j hj h
    · simp [Rk, hj] at h

theorem rk_symm {d j : Nat} {T : Ty} {a b : Value} (h : Rk P d Ws j T a b) : Rk P d Ws j T b a := by
  by_cases hj : j < d
  · rw [rk_lt hj] at h ⊢; exact trk_symm h
  · simp [Rk, hj] at h

theorem relLs_symm {Ws : Oracle → Prop} {Ts : List Ty} {xs ys : List Value}
    (h : ∀ j, RelL (TRk Ws P j) Ts xs ys) : ∀ j, RelL (TRk Ws P j) Ts ys xs := fun j =>
  relL_symm (R := TRk Ws P j) (fun _ _ _ => trk_symm) (h j)

/-- Closures of the leaf relation in place of others in related values are related the other way
around, given that the values are, and the leaf relation is symmetric where it alone relates closures. -/
def SymmAt (Ws : Oracle → Prop) (P : Program) (l : Leaf) : Prop :=
  ∀ L, l = some L → (∀ Ts U a b c, TRq Ws P l (.FunctionType Ts U) a b →
    TRq Ws P l (.FunctionType Ts U) b a → L Ts U b c → TRq Ws P l (.FunctionType Ts U) c a) ∧
      (¬L.syn → ∀ Ts U a c, L Ts U a c → L Ts U c a)

theorem symmAt_none {Ws : Oracle → Prop} {P : Program} : SymmAt Ws P none := fun _ h => by cases h

theorem SideC.mono {l : Leaf} {p q : Prop} (h : SideC l p) (hpq : p → q) : SideC l q :=
  ⟨fun L hL => ⟨(h.out L hL).1, hpq (h.out L hL).2⟩⟩

theorem SideC.symm {l : Leaf} {p q : Prop} (h : SideC l (p ∧ q)) : SideC l (q ∧ p) :=
  ⟨fun L hL => ⟨(h.out L hL).1, (h.out L hL).2.symm⟩⟩

mutual
/-- The typed relation is symmetric where closures of the leaf relation are related the other way
around (`SymmAt`). -/
theorem trq_symm_of : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    SymmAt Ws P l → TRq Ws P l T b a
  | _, _, _, _, _, .base h, _ => .base h
  | _, _, _, _, _, .tuple h, hl => .tuple (trlq_symm h hl)
  | _, _, _, _, _, .adt hF h heq hta, hl => .adt hF (trlq_symm h hl) heq hta
  | _, _, _, _, _, .fo hlev res bnd hrel hev res' bnd' hrel' hev' hf hg, _ =>
    .fo (fun d => (hlev d).symm (R := Rk P d) fun _ _ _ _ _ => rk_symm)
      (fun V W n xs ys r => res' V W n ys xs r) (fun V W n xs ys r => bnd' V W n ys xs r)
      (fun V W n xs ys r hV hW hxy hr => trq_symm_of (hrel' V W n ys xs r hV hW (relLs_symm hxy) hr) symmAt_none)
      (fun V W n xs ys r hV hW hxy hr => hev' V W n ys xs r hV hW (relLs_symm hxy) hr)
      (fun V W n xs ys r => res V W n ys xs r) (fun V W n xs ys r => bnd V W n ys xs r)
      (fun V W n xs ys r hV hW hxy hr => trq_symm_of (hrel V W n ys xs r hV hW (relLs_symm hxy) hr) symmAt_none)
      (fun V W n xs ys r hV hW hxy hr => hev V W n ys xs r hV hW (relLs_symm hxy) hr) hg hf
  | _, _, _, _, _, .comp h hL _ _, hl => (hl _ rfl).1 _ _ _ _ _ h (trq_symm_of h hl) hL
  | _, _, _, _, _, .sem (hs := hs) h ha hc, hl => .sem (hs := hs) ((hl _ rfl).2 hs _ _ _ _ h) hc ha
  | Ws, _, _, _, _, .prop (hsd := _) Γ hfv hdom hval hstk, hl => by
    have hv := fun x T a a' h1 h2 h3 => trq_symm_of (hval x T a a' h1 h2 h3) hl
    have h := env_symm (R := fun T a b => TRq Ws P _ (erase T) b a) hdom hv hstk
    have := (‹SideC _ (CtxBound Γ _ _ ∧ CtxBound Γ _ _)›).symm
    exact .prop Γ hfv h.1 h.2.1 h.2.2
  | _, _, _, _, _, .any (hs := hs), _ => .any (hs := hs)
  | _, _, _, _, _, .set h hok, hl => .set (treq_symm h hl) hok.symm
  | _, _, _, _, _, .bag (hsd := _) h, hl => .bag (trbq_symm h hl)
  | _, _, _, _, _, .map h hd hok, hl => .map (trmq_symm h hl) (trq_symm_of hd hl) hok.symm
  | _, _, _, _, _, .refine h, hl => .refine (trq_symm_of h hl)
  | _, _, _, _, _, .perm hT hKc ha hb h, _ => .perm hT hKc hb ha h.symm
  | _, _, _, _, _, .permK hT hKc ha hb h, _ => .permK hT hKc hb ha h.symm
  | _, _, _, _, _, .mapS hK hKc hcov h hd hok, hl =>
    .mapS hK hKc (hcov.imp id fun hm κ => (hm κ).symm) (fun κ => trcq_symm (h κ) hl)
      (trq_symm_of hd hl) hok.symm
  | _, _, _, _, _, .setS hT hx hy h hm hok, hl => .setS hT hy hx (treq_symm h hl) hm.symm hok.symm
  | Ws, _, _, _, _, .clo (hsd := _) GT hGT σ Γ hb hdom hval hstk hag, hl => by
    have hv := fun x T a a' h1 h2 h3 => trq_symm_of (hval x T a a' h1 h2 h3) hl
    have h := env_symm (R := fun T a b => TRq Ws P _ (erase T) b a) hdom hv hstk
    have := (‹SideC _ (CloSide P _ GT σ Γ _ _ _ _ _ _)›).mono fun h => h.symm
    exact .clo GT hGT σ Γ hb h.1 h.2.1 h.2.2 hag

theorem trlq_symm : ∀ {Ws : Oracle → Prop} {l : Leaf}
    {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    SymmAt Ws P l → TRLq Ws P l Ts ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, hl => .cons (trq_symm_of h hl) (trlq_symm t hl)

theorem treq_symm : ∀ {Ws : Oracle → Prop} {l : Leaf}
    {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    SymmAt Ws P l → TREq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, hl => .cons (trq_symm_of h hl) (treq_symm t hl)

theorem trbq_symm : ∀ {Ws : Oracle → Prop} {l : Leaf}
    {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    SymmAt Ws P l → TRBq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, hl => .cons (trq_symm_of h hl) (trbq_symm t hl)

theorem trmq_symm : ∀ {Ws : Oracle → Prop} {l : Leaf}
    {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    SymmAt Ws P l → TRMq Ws P l K V ys xs
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, hl => .cons (trq_symm_of h hl) (trq_symm_of hv hl) (trmq_symm t hl)

theorem trcq_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → SymmAt Ws P l → TRCq Ws P l K V d' d ys xs
  | _, _, _, _, _, _, _, _, .same h, hl => .same (trmq_symm h hl)
  | _, _, _, _, _, _, _, _, .left hV hk h, hl => .right hV hk (trq_symm_of h hl)
  | _, _, _, _, _, _, _, _, .right hV hk h, hl => .left hV hk (trq_symm_of h hl)
end

mutual
/-- Values related with some oracles are related with fewer. -/
theorem trq_mono {Vs Ws : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) : ∀ {l : Leaf} {T : Ty} {a b : Value},
    TRq Ws P l T a b → TRq Vs P l T a b
  | _, _, _, _, .base h => .base h
  | _, _, _, _, .tuple h => .tuple (trlq_mono hs h)
  | _, _, _, _, .adt hF h heq hta => .adt hF (trlq_mono hs h) heq hta
  | _, _, _, _, .fo hlev res bnd hrel hev res' bnd' hrel' hev' hf hg =>
    .fo (fun d V hV => hlev d V fun W h => hs W (hV W h)) res bnd
      (fun V W n xs ys r hV => hrel V W n xs ys r fun W h => hs W (hV W h))
      (fun V W n xs ys r hV => hev V W n xs ys r fun W h => hs W (hV W h)) res' bnd'
      (fun V W n xs ys r hV => hrel' V W n xs ys r fun W h => hs W (hV W h))
      (fun V W n xs ys r hV => hev' V W n xs ys r fun W h => hs W (hV W h)) hf hg
  | _, _, _, _, .comp (hs := hy) h hL ha hc => .comp (hs := hy) (trq_mono hs h) hL ha hc
  | _, _, _, _, .sem (hs := hy) h ha hc => .sem (hs := hy) h ha hc
  | _, _, _, _, .prop (hsd := _) Γ hfv hdom hval hstk =>
    .prop Γ hfv hdom (fun x T a a' h1 h2 h3 => trq_mono hs (hval x T a a' h1 h2 h3)) hstk
  | _, _, _, _, .any (hs := hy) => .any (hs := hy)
  | _, _, _, _, .set h hok => .set (treq_mono hs h) hok
  | _, _, _, _, .bag (hsd := _) h => .bag (trbq_mono hs h)
  | _, _, _, _, .map h hd hok => .map (trmq_mono hs h) (trq_mono hs hd) hok
  | _, _, _, _, .refine h => .refine (trq_mono hs h)
  | _, _, _, _, .perm hT hKc ha hb h => .perm hT hKc ha hb h
  | _, _, _, _, .permK hT hKc ha hb h => .permK hT hKc ha hb h
  | _, _, _, _, .mapS hK hKc hcov h hd hok =>
    .mapS hK hKc hcov (fun κ => trcq_mono hs (h κ)) (trq_mono hs hd) hok
  | _, _, _, _, .setS hT hx hy h hm hok => .setS hT hx hy (treq_mono hs h) hm hok
  | _, _, _, _, .clo (hsd := _) GT hGT σ Γ hb hdom hval hstk hag =>
    .clo GT hGT σ Γ hb hdom (fun x T a a' h1 h2 h3 => trq_mono hs (hval x T a a' h1 h2 h3)) hstk hag

theorem trlq_mono {Vs Ws : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) : ∀ {l : Leaf} {Ts : List Ty}
    {xs ys : List Value}, TRLq Ws P l Ts xs ys → TRLq Vs P l Ts xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons (trq_mono hs h) (trlq_mono hs t)

theorem treq_mono {Vs Ws : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) : ∀ {l : Leaf} {T : Ty}
    {xs ys : List Value}, TREq Ws P l T xs ys → TREq Vs P l T xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons (trq_mono hs h) (treq_mono hs t)

theorem trbq_mono {Vs Ws : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) : ∀ {l : Leaf} {T : Ty}
    {xs ys : List BagEntry}, TRBq Ws P l T xs ys → TRBq Vs P l T xs ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h t => .cons (trq_mono hs h) (trbq_mono hs t)

theorem trmq_mono {Vs Ws : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) : ∀ {l : Leaf} {K V : Ty}
    {xs ys : List MapEntry}, TRMq Ws P l K V xs ys → TRMq Vs P l K V xs ys
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons h hv t => .cons (trq_mono hs h) (trq_mono hs hv) (trmq_mono hs t)

theorem trcq_mono {Vs Ws : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) : ∀ {l : Leaf} {K V : Ty}
    {d d' : Value} {xs ys : List MapEntry}, TRCq Ws P l K V d d' xs ys → TRCq Vs P l K V d d' xs ys
  | _, _, _, _, _, _, _, .same h => .same (trmq_mono hs h)
  | _, _, _, _, _, _, _, .left hV hk h => .left hV hk (trq_mono hs h)
  | _, _, _, _, _, _, _, .right hV hk h => .right hV hk (trq_mono hs h)
end

/-- The typed relation is symmetric. -/
theorem tr_symm {T : Ty} {a b : Value} (h : TR Ws P T a b) : TR Ws P T b a :=
  trq_symm_of h symmAt_none
end

/-- Environments whose variables of `Γ` have related values. -/
def TEnvq (Ws : Oracle → Prop) (P : Program) (l : Leaf) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  (∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x ≠ .Stuck) ∧
  (∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x = .Ok a' →
    TRq Ws P l (erase T) a a') ∧
  (∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck → lookup_var vs2 x = .Stuck)

/-- What `GT` assumes for the answers of `Os` holds for those of `Ot`, in related environments. -/
def AsmAt (Ws : Oracle → Prop) (Os Ot : Oracle) (P : Program) (l : Leaf) : Prop :=
  ∀ GT, GTOk P GT → ∀ {σ Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding}
    {vs1 vs2 : List Binding}, assumedAt GT σ Γ p = true → TEnvq Ws P l Γ vs1 vs2 →
    leafEnv l Γ vs1 → leafEnv l Γ vs2 → TyAgree σ tys → leafTys l σ tys → leafAsms l tys Γ p →
    eqVarsE (pCs P) (pSs P) Γ p = false →
    Side l (CtxBound Γ vs1 p ∧ CtxBound Γ vs2 p) →
    Os.assumption_holds P (capture (.Env tys vs1) p) p = true →
    Ot.assumption_holds P (capture (.Env tys vs2) p) p = true

/-- Type-checked bodies in environments of `TEnvq` have related values: the first evaluation with
the fuel `n` and the answers of `Os`, the second with those of `Ot`. -/
def TvHt (Ws : Oracle → Prop) (Os Ot : Oracle) (P : Program) (l : Leaf) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq Ws P l Γ vs1 vs2 →
    TyAgree σ tys → leafTys l σ tys →
    Side l ((CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) ∧ (leafEnv l Γ vs1 ∧ leafEnv l Γ vs2) ∧
      ∃ r : Root, (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ vs1 ∧ Rooted r.ctx r.vs2 Γ vs2) ∧
        partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true) →
    ER (TRq Ws P l (erase T)) (eval Os P true n (.Env tys vs1) e) (fun m => eval Ot P true m (.Env tys vs2) e)

/-- `TvHt` with the answers of `O` on both sides. -/
abbrev TvHq (Ws : Oracle → Prop) (O : Oracle) (P : Program) (l : Leaf) (n : Int) : Prop :=
  TvHt Ws O O P l n

/-- `TEnvq` without a leaf relation. -/
abbrev TEnv (Ws : Oracle → Prop) (P : Program) := TEnvq Ws P none

/-- `TvHq` without a leaf relation. -/
def TvH (Ws : Oracle → Prop) (O : Oracle) (P : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    TEnv Ws P Γ vs1 vs2 → TyAgree σ tys →
    ER (TR Ws P (erase T)) (eval O P true n (.Env tys vs1) e)
      (fun m => eval O P true m (.Env tys vs2) e)

theorem tvh_iff {Ws : Oracle → Prop} {O : Oracle} {P : Program} {n : Int} : TvH Ws O P n ↔ TvHq Ws O P none n :=
  ⟨fun h GT hGT σ Γ e T tys vs1 vs2 hok hE hag _ _ => h GT hGT σ Γ e T tys vs1 vs2 hok hE hag,
    fun h GT hGT σ Γ e T tys vs1 vs2 hok hE hag =>
      h GT hGT σ Γ e T tys vs1 vs2 hok hE hag leafTys_none inferInstance⟩

/-- Evaluation gives the values that the leaf relation asks for, and comes to the lambdas that it
lets be evaluated: from the bodies of these, and from those of the functions of the program. -/
structure LeafKeeps (Ws : Oracle → Prop) (P : Program) (L : LeafRel) : Prop where
  eval : ∀ {W}, Ws W → ∀ {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} {tys : List TypeBinding} {vs : List Binding} {v : Value} {r : Root},
    GTOk P GT → tcE (pCs P) (pSs P) GT σ Γ e = some T →
    partsOk (leafParts (some L) GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
    r.tys = tys → (Rooted r.ctx r.vs1 Γ vs ∨ Rooted r.ctx r.vs2 Γ vs) → leafEnv (some L) Γ vs → CtxBound Γ vs e → TyAgree σ tys → L.tys σ tys →
    eval W P true n (.Env tys vs) e = .Ok v → L.asks (erase T) v
  body : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Γ0 : List (Id × Ty)} {ps : List Param}
    {b : Expr} {tys : List TypeBinding} {vs1 vs2 vs01 vs02 : List Binding} {U : Ty}, GTOk P GT →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U →
    leafEnv (some L) Γ vs1 → leafEnv (some L) Γ vs2 → CtxBound Γ vs1 (.Lambda ps b) →
      CtxBound Γ vs2 (.Lambda ps b) → TyAgree σ tys → L.tys σ tys →
      L.lams GT σ Γ0 tys vs01 Γ ps b → RootAt Γ0 vs01 Γ vs1 (.Lambda ps b) →
      L.lams GT σ Γ0 tys vs02 Γ ps b → RootAt Γ0 vs02 Γ vs2 (.Lambda ps b) →
    partsOk (leafParts (some L) GT σ ⟨Γ, tys, vs1, vs2⟩) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = true
  clo : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Γ0 : List (Id × Ty)} {ps : List Param}
    {b : Expr} {tys : List TypeBinding} {vs vs0 : List Binding} {U : Ty}, GTOk P GT →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U →
    leafEnv (some L) Γ vs → CtxBound Γ vs (.Lambda ps b) → TyAgree σ tys → L.tys σ tys →
      L.lams GT σ Γ0 tys vs0 Γ ps b → RootAt Γ0 vs0 Γ vs (.Lambda ps b) →
    L.asks (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs))
  call : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ q ∈ GT, ∀ {g : Id},
    q.1 = .DefinedFun g →
    ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr},
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      ∀ (tps0 : List Ty) (tenv : List TypeBinding),
        erase_all (Intended.resolveA tenv tps0) = erase_all q.2.1 →
      ∀ rt : Root, rt.tys = bind_types tparams tps0 tenv →
      partsOk (leafParts (some L) GT (tparams.zip q.2.1) rt)
        (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1)) (ids.zip q.2.2.1) body = true
  interp : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ q ∈ GT, ∀ {f : Id},
    q.1 = .UninterpretedFun f →
    ∀ {f' : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty} {body : Expr},
      lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
      ∀ rt : Root, rt.tys = [] →
        partsOk (leafParts (some L) GT [] rt) (tcE (pCs P) (pSs P) GT []) (ps.zip q.2.2.1) body = true
  tys_call : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ q ∈ GT, ∀ {g : Id},
    q.1 = .DefinedFun g →
    ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr},
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      ∀ (tps0 : List Ty) (tenv : List TypeBinding),
        erase_all (Intended.resolveA tenv tps0) = erase_all q.2.1 →
        L.tys (tparams.zip q.2.1) (bind_types tparams tps0 tenv)
  tys_interp : L.tys [] []
  adt : ∀ {s c : Id} {tps Fs : List Ty} {xs : List Value},
    ctorTys (pCs P) (pSs P) s tps c = some Fs → (sortEq (pSs P) s = true → EqEv P s tps Fs) →
    List.Forall₂ L.asks (erase_all Fs) xs → L.asks (.ADTType s tps) (.ADTV c tps xs)

/-- The leaf relation keeps the typed relation under applications: closures that it relates, applied
to the same related arguments that it asks for, have values that may replace each other. -/
def LeafOk (Ws : Oracle → Prop) (P : Program) (l : Leaf) : Prop :=
  ∀ L, l = some L → L.syn ∧ LeafKeeps Ws P L ∧ ∀ Ts U b c, L Ts U b c → ∀ xs ys, TRLq Ws P l Ts xs ys →
    List.Forall₂ (leafAsks l) Ts ys →
    ∀ W, Ws W → ∀ n r, apply W P true n b ys = .Ok r → ∃ N r', (∀ m, N ≤ m → apply W P true m c ys = .Ok r') ∧
      ∀ a, TRq Ws P l U a r → TRq Ws P l U a r'

/-- Without a leaf relation nothing is asked of related arguments. -/
theorem asksL_none {Ws : Oracle → Prop} {P : Program} : ∀ {l : Leaf} {Ts : List Ty}
    {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    List.Forall₂ (leafAsks none) Ts xs ∧ List.Forall₂ (leafAsks none) Ts ys
  | _, _, _, _, .nil => ⟨.nil, .nil⟩
  | _, _, _, _, .cons _ t =>
    ⟨.cons leafAsks_none (asksL_none t).1, .cons leafAsks_none (asksL_none t).2⟩

theorem leafOk_none {Ws : Oracle → Prop} {P : Program} : LeafOk Ws P none := fun _ h => by cases h

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

theorem tenv_nil (vs1 vs2 : List Binding) : TEnvq Ws P l [] vs1 vs2 :=
  ⟨fun x T a h => by simp [ibVarTy] at h, fun x T a a' h => by simp [ibVarTy] at h,
    fun x T h => by simp [ibVarTy] at h⟩

theorem tenv_cons {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvq Ws P l Γ vs1 vs2)
    (y : Id) {T : Ty} {a b : Value} (hab : TRq Ws P l (erase T) a b) :
    TEnvq Ws P l ((y, T) :: Γ) (.Binding y a :: vs1) (.Binding y b :: vs2) := by
  refine ⟨fun x U w hx hw => ?_, fun x U w w' hx hw hw' => ?_, fun x U hx hw => ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp [lookup_var]
    · simp only [ibVarTy, hxy, ite_false] at hx
      simp only [lookup_var, hxy, dite_false] at hw ⊢
      exact h.1 x U w hx hw
  · by_cases hxy : x = y
    · subst hxy
      simp only [ibVarTy, ite_true, Option.some.injEq] at hx
      simp only [lookup_var, dite_true, Result.Ok.injEq] at hw hw'
      subst hx hw hw'; exact hab
    · simp only [ibVarTy, hxy, ite_false] at hx
      simp only [lookup_var, hxy, dite_false] at hw hw'
      exact h.2.1 x U w w' hx hw hw'
  · by_cases hxy : x = y
    · subst hxy; simp [lookup_var] at hw
    · simp only [ibVarTy, hxy, ite_false] at hx
      simp only [lookup_var, hxy, dite_false] at hw ⊢
      exact h.2.2 x U hx hw

theorem TRLq.length : ∀ {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    xs.length = Ts.length ∧ ys.length = Ts.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ t => by simp [(TRLq.length t).1, (TRLq.length t).2]

/-- Related arguments bound to parameters of their types keep `TEnv`. -/
theorem tenv_bind {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvq Ws P l Γ vs1 vs2) :
    ∀ {ids : List Id} {Ts : List Ty} {xs ys : List Value} {bs : List Binding},
      TRLq Ws P l (erase_all Ts) xs ys → bind_all ids xs = .Ok bs →
      ∃ bs', bind_all ids ys = .Ok bs' ∧
        TEnvq Ws P l (ids.zip Ts ++ Γ) (append_env bs vs1) (append_env bs' vs2)
  | [], Ts, xs, ys, bs, h2, hb => by
    cases xs with
    | nil =>
      rw [bind_all] at hb; cases hb
      cases Ts with
      | nil => cases h2; exact ⟨[], by rw [bind_all], by simpa [append_env] using h⟩
      | cons T Ts => simp only [erase_all_cons] at h2; cases h2
    | cons _ _ => simp [bind_all] at hb
  | _ :: _, _, [], _, _, _, hb => by simp [bind_all] at hb
  | x :: ids, [], a :: xs, _, bs, h2, hb => by simp only [erase_all_nil] at h2; cases h2
  | x :: ids, T :: Ts, a :: xs, ys, bs, h2, hb => by
    simp only [erase_all_cons] at h2
    cases h2 with
    | cons hab t =>
    rw [bind_all] at hb
    split at hb
    · rename_i bs1 hbs
      cases hb
      obtain ⟨bs', hbs', h'⟩ := tenv_bind h t hbs
      refine ⟨.Binding x _ :: bs', by rw [bind_all]; simp only [hbs']; rfl, ?_⟩
      simp only [List.zip_cons_cons, List.cons_append, append_env]
      exact tenv_cons h' x hab
    · cases hb
    · cases hb

/-! ## Environments that bind the free variables of the context -/

theorem CtxBound.cons {Γ : List (Id × Ty)} {vs : List Binding} {y : Id} {b : Expr}
    (h : ∀ x, x ≠ y → occurs_free x b = true →
      ((ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vs x = .Ok a)) (T : Ty) (w : Value) :
    CtxBound ((y, T) :: Γ) (.Binding y w :: vs) b := by
  intro x hx
  by_cases hxy : x = y
  · simp [ibVarTy, lookup_var, hxy]
  · simpa [ibVarTy, lookup_var, hxy] using h x hxy hx

/-- Parameters are bound to the arguments, so an environment that binds the free variables of the
context but the parameters binds them all with the arguments. -/
theorem CtxBound.bind {Γ : List (Id × Ty)} {vs : List Binding} {b : Expr} :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
      ids.length = Ts.length → bind_all ids xs = .Ok bs →
      (∀ x, mem_id x ids = false → occurs_free x b = true →
        ((ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vs x = .Ok a)) →
      CtxBound (ids.zip Ts ++ Γ) (append_env bs vs) b
  | [], Ts, xs, bs, _, hb, h => by
    cases xs with
    | nil =>
      rw [bind_all] at hb; cases hb
      intro x hx
      simpa [append_env] using h x (by simp [mem_id]) hx
    | cons => simp [bind_all] at hb
  | y :: ids, [], xs, bs, hl, _, _ => by simp at hl
  | y :: ids, T :: Ts, xs, bs, hl, hb, h => by
    cases xs with
    | nil => simp [bind_all] at hb
    | cons a xs =>
      rw [bind_all] at hb
      split at hb
      · rename_i cs hc
        cases hb
        intro x hx
        by_cases hxy : x = y
        · simp [ibVarTy, append_env, lookup_var, hxy]
        · have := CtxBound.bind (Γ := Γ) (vs := vs) (b := .Assume (.Variable x) .UnitLiteral)
            (ids := ids) (Ts := Ts) (by simpa using hl) hc (fun z hz hzb => by
              have hzx : z = x := by simpa [occurs_free] using hzb
              subst hzx
              exact h z (by simp [mem_id, hz, hxy]) hx) x (by simp [occurs_free])
          simpa [ibVarTy, append_env, lookup_var, hxy] using this
      all_goals cases hb

/-- The captured environment binds the free variables as the environment that it is of. -/
theorem CtxBound.trim {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} (h : CtxBound Γ vs e) :
    CtxBound Γ (sort_bindings (trim_vars e [] vs)) e := fun x hx => by
  rw [Inox.Canon.lookup_sort_trim hx vs]; exact h x hx

theorem occurs_free_exprs_of_mem {x : Id} {a : Expr} (hx : occurs_free x a = true) :
    ∀ {es : List Expr}, a ∈ es → occurs_free_exprs x es = true
  | _ :: _, h => by
    simp only [occurs_free_exprs, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hx
    · exact .inr (occurs_free_exprs_of_mem hx h)

theorem occurs_free_entries_of_mem {x : Id} {k c : Expr}
    (hx : occurs_free x k = true ∨ occurs_free x c = true) :
    ∀ {es : List ExprPair}, ExprPair.ExprPair k c ∈ es → occurs_free_entries x es = true
  | .ExprPair _ _ :: _, h => by
    simp only [occurs_free_entries, Bool.or_eq_true]
    rcases List.mem_cons.1 h with h | h
    · cases h; exact .inl hx
    · exact .inr (occurs_free_entries_of_mem hx h)

mutual
/-- The typed relation is in the logical relation at every level. -/
theorem tr_trk_aux : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → l = none → ∀ d, TRk Ws P d T a b
  | _, _, _, _, .base h, _, d => by rw [trk_def]; exact .base h
  | _, _, _, _, .tuple h, hl, d => by rw [trk_def]; exact .tuple (trl_trk_aux h hl d)
  | _, _, _, _, .adt hF h heq hta, hl, d => by rw [trk_def]; exact .adt hF (trl_trk_aux h hl d) heq hta
  | _, _, _, _, .fo hlev _ _ _ _ _ _ _ _ hf hg, _, d => by rw [trk_def]; exact .fo (hlev d) hf hg
  | _, _, _, _, .perm hT _ ha hb h, _, d => by rw [trk_def]; exact .perm hT ha hb h
  | _, _, _, _, .permK hT hKc ha hb h, _, d => by rw [trk_def]; exact .permK hT hKc ha hb h
  | _, _, _, _, .prop (hsd := _) Γ hfv hdom hval hstk, hl, d => by
    rw [trk_def]
    exact .prop Γ hfv hdom (fun x T a a' h1 h2 h3 => by
      have := tr_trk_aux (hval x T a a' h1 h2 h3) hl d; rwa [trk_def] at this) hstk
  | _, _, _, _, .any, hl, _ => by cases hl
  | _, _, _, _, .set h hok, hl, d => by rw [trk_def]; exact .set (tre_trk_aux h hl d) hok
  | _, _, _, _, .setS hT hx hy h hm hok, hl, d => by
    rw [trk_def]; exact .setS hT hx hy (tre_trk_aux h hl d) hm hok
  | _, _, _, _, .bag (hsd := _) h, hl, d => by rw [trk_def]; exact .bag (trb_trk_aux h hl d)
  | _, _, _, _, .refine h, hl, d => by
    rw [trk_def]
    have := tr_trk_aux h hl d; rw [trk_def] at this; exact .refine this
  | _, _, _, _, .map h hd hok, hl, d => by
    rw [trk_def]; exact .map (trm_trk_aux h hl d) (by have := tr_trk_aux hd hl d; rwa [trk_def] at this) hok
  | _, _, _, _, .mapS hK _ _ h hd hok, hl, d => by
    rw [trk_def]
    exact .mapS hK (fun κ => trc_trk_aux (h κ) hl d) (by have := tr_trk_aux hd hl d; rwa [trk_def] at this) hok
  | _, _, _, _, .clo (hsd := _) GT hGT σ Γ hb hdom hval hstk hag, hl, d => by
    rw [trk_def]
    exact .clo GT hGT σ Γ hb hdom (fun x T a a' h1 h2 h3 => by
      have := tr_trk_aux (hval x T a a' h1 h2 h3) hl d; rwa [trk_def] at this) hstk hag
  | _, _, _, _, .comp .., hl, _ | _, _, _, _, .sem .., hl, _ => by cases hl

theorem trl_trk_aux : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys → l = none → ∀ d,
    TRLg Ws P (Rk P d) d Ts xs ys
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons h t, hl, d => .cons (by have := tr_trk_aux h hl d; rwa [trk_def] at this) (trl_trk_aux t hl d)

theorem tre_trk_aux : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys → l = none → ∀ d,
    TREg Ws P (Rk P d) d T xs ys
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons h t, hl, d => .cons (by have := tr_trk_aux h hl d; rwa [trk_def] at this) (tre_trk_aux t hl d)

theorem trb_trk_aux : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys → l = none → ∀ d,
    TRBg Ws P (Rk P d) d T xs ys
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons h t, hl, d => .cons (by have := tr_trk_aux h hl d; rwa [trk_def] at this) (trb_trk_aux t hl d)

theorem trm_trk_aux : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys → l = none → ∀ d,
    TRMg Ws P (Rk P d) d K V xs ys
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons h hv t, hl, d =>
    .cons (by have := tr_trk_aux h hl d; rwa [trk_def] at this)
      (by have := tr_trk_aux hv hl d; rwa [trk_def] at this) (trm_trk_aux t hl d)

theorem trc_trk_aux : ∀ {l : Leaf} {K V : Ty} {a b : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V a b xs ys → l = none → ∀ d, TRCg Ws P (Rk P d) d K V a b xs ys
  | _, _, _, _, _, _, _, .same h, hl, d => .same (trm_trk_aux h hl d)
  | _, _, _, _, _, _, _, .left hV hk h, hl, d =>
    .left hV hk (by have := tr_trk_aux h hl d; rwa [trk_def] at this)
  | _, _, _, _, _, _, _, .right hV hk h, hl, d =>
    .right hV hk (by have := tr_trk_aux h hl d; rwa [trk_def] at this)
end

/-- Related lists of values are related at every level. -/
theorem trl_relL_aux : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys → l = none → ∀ j,
    RelL (TRk Ws P j) Ts xs ys
  | _, _, _, _, .nil, _, _ => trivial
  | _, _, _, _, .cons h t, hl, j => ⟨tr_trk_aux h hl j, trl_relL_aux t hl j⟩

/-- Related lists of values are related at every level. -/
theorem trl_relL {Ts : List Ty} {xs ys : List Value} (h : TRL Ws P Ts xs ys) (j : Nat) :
    RelL (TRk Ws P j) Ts xs ys :=
  trl_relL_aux h rfl j

/-! ## Types whose related values are the same -/

mutual
/-- `eqTy` is kept by substituting `eqTy` types for type parameters. -/
theorem eqTy_tsubst {ss : List ADTSort} {E : List Id} {B : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → eqTy ss E B u = true) :
    ∀ T, eqTy ss E B T = true → eqTy ss E B (Inox.Local.tsubst σ T) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [Inox.Local.tsubst, eqTy]
  | .PropType, h => by simp [eqTy] at h
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases hx : σ x with
    | none => rfl
    | some u => exact hσ x u hx
  | .TupleType Ts, h => by
    simp only [eqTy] at h; simp only [Inox.Local.tsubst, eqTy]; exact eqTys_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [eqTy, Bool.and_eq_true] at h; simp only [Inox.Local.tsubst, eqTy, Bool.and_eq_true]
    exact ⟨h.1, eqTy_tsubst hσ T h.2⟩
  | .BagType T, h => by
    simp only [eqTy] at h; simp only [Inox.Local.tsubst, eqTy]; exact eqTy_tsubst hσ T h
  | .MapType K V, h => by
    simp only [eqTy, Bool.and_eq_true] at h; simp only [Inox.Local.tsubst, eqTy, Bool.and_eq_true]
    exact ⟨h.1, eqTy_tsubst hσ K h.2.1, eqTy_tsubst hσ V h.2.2⟩
  | .ADTType s tps, h => by
    simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, eqTy, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | ⟨⟨hE, ha⟩, ht⟩
    · exact .inl h
    · refine .inr ⟨⟨hE, ?_⟩, eqTys_tsubsts hσ tps ht⟩
      unfold sortArity at ha ⊢
      split <;> simp_all [Inox.Local.tsubsts_length]
  | .FunctionType .., h | .RefinementType .., h | .PiType .., h
  | .SigmaType .., h => by simp [eqTy] at h

theorem eqTys_tsubsts {ss : List ADTSort} {E : List Id} {B : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → eqTy ss E B u = true) :
    ∀ Ts, eqTys ss E B Ts = true → eqTys ss E B (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [eqTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, eqTys, Bool.and_eq_true]
    exact ⟨eqTy_tsubst hσ T h.1, eqTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem eqTy_erase {ss : List ADTSort} {E : List Id} {B : Bool} : ∀ {T : Ty}, eqTy ss E B T = true →
    eqTy ss E B (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [eqTy, erase] at h ⊢; exact eqTys_erase h
  | .SetType T, h => by
    simp only [eqTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, eqTy_erase h.2⟩
  | .BagType T, h => by simp only [eqTy, erase] at h ⊢; exact eqTy_erase h
  | .MapType K V, h => by
    simp only [eqTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, eqTy_erase h.2.1, eqTy_erase h.2.2⟩
  | .ADTType s tps, h => by
    simp only [eqTy, erase, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | ⟨⟨hE, ha⟩, ht⟩
    · exact .inl h
    · refine .inr ⟨⟨hE, ?_⟩, eqTys_erase ht⟩
      simpa [sortArity, eraseAll_length] using ha
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [eqTy] at h
theorem eqTys_erase {ss : List ADTSort} {E : List Id} {B : Bool} : ∀ {Ts : List Ty},
    eqTys ss E B Ts = true → eqTys ss E B (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [eqTys, erase_all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨eqTy_erase h.1, eqTys_erase h.2⟩
end

theorem eqVarsE_of {cs : List Constructor} {ss : List ADTSort} {Γ : List (Id × Ty)} {e : Expr}
    (h : eqVars cs ss Γ e = true) : eqVarsE cs ss Γ e = true := by
  have hm : ∀ (Γ : List (Id × Ty)) z, ibVarTy (Γ.map fun p => (p.1, erase p.2)) z = (ibVarTy Γ z).map erase := by
    intro Γ z
    induction Γ with
    | nil => rfl
    | cons p Γ ih => obtain ⟨y, T⟩ := p; simp only [List.map_cons, ibVarTy]; split <;> simp_all
  simp only [eqVarsE, eqVars, List.all_eq_true] at h ⊢
  intro z hz
  have := h z hz
  rw [hm]
  cases hT : ibVarTy Γ z with
  | none => simp [hT] at this
  | some T => simp only [hT] at this; exact eqTy_erase this

theorem eqVarsE_erased {cs : List Constructor} {ss : List ADTSort} {Γ : List (Id × Ty)} {e : Expr} :
    eqVarsE cs ss (Γ.map fun p => (p.1, erase p.2)) e = eqVarsE cs ss Γ e := by
  simp only [eqVarsE, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => by simp [erase_erase]

theorem eqTys_map_esubst {ss : List ADTSort} {E : List Id} {B : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → eqTy ss E B u = true) :
    ∀ Ts : List Ty, Ts.all (eqTy ss E B) = true →
      eqTys ss E B (Ts.map (esubst σ)) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, eqTys, Bool.and_eq_true, esubst]
    exact ⟨eqTy_tsubst hσ _ (eqTy_erase h.1), eqTys_map_esubst hσ Ts h.2⟩

theorem eqTys_mem {ss : List ADTSort} {E : List Id} {B : Bool} : ∀ {Ts : List Ty},
    eqTys ss E B Ts = true → ∀ {T}, T ∈ Ts → eqTy ss E B T = true
  | [], _, _, h => by cases h
  | _ :: _, h, _, .head _ => by simp only [eqTys, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, _, .tail _ hm => by simp only [eqTys, Bool.and_eq_true] at h; exact eqTys_mem h.2 hm

theorem eqSorts_ok {cs : List Constructor} {ss : List ADTSort} {B : Bool} {s : Id}
    (h : s ∈ eqSorts cs ss B) : sortFieldsEq cs ss (eqSorts cs ss B) B s = true := by
  unfold eqSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

/-- The fields of a constructor of a sort of `eqSorts`, at `eqTy` type arguments, are of `eqTy`
types. -/
theorem ctorTys_eqTys {cs : List Constructor} {ss : List ADTSort} {B : Bool} {s : Id} {tps : List Ty}
    {c : Id} {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs) (hs : s ∈ eqSorts cs ss B)
    (_ha : sortArity ss s tps = true) (ht : eqTys ss (eqSorts cs ss B) B tps = true) :
    eqTys ss (eqSorts cs ss B) B Fs = true := by
  have hok := eqSorts_ok hs
  match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fs), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hk, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [sortFieldsEq, hsr, List.all_eq_true] at hok
      have := hok _ (lookup_ctor_mem' hk)
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      simp only [hss.1, bne_self_eq_false, Bool.false_or] at this
      have hm : ∀ Ts : List Ty, Ts.map (esubst fun x => (tparams.zip tps).lookup x) =
          (erase_all Ts).map (esubst fun x => (tparams.zip tps).lookup x) := by
        intro Ts; induction Ts with
        | nil => rfl
        | cons T Ts ih => simp only [List.map_cons, erase_all_cons, ih, esubst, erase_erase]
      rw [hm]
      exact eqTys_map_esubst (fun _ _ hx => eqTys_mem ht (lookup_zip_ty_mem hx)) _ this
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF


/-! ## First-order types -/

section FoTy
variable {ss : List ADTSort} {E : List Id}

mutual
theorem foTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → foTy ss E u = true) :
    ∀ T, foTy ss E T = true → foTy ss E (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [foTy] at h; simp only [Inox.Local.tsubst, foTy]; exact foTys_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [foTy] at h; simp only [Inox.Local.tsubst, foTy]; exact foTy_tsubst hσ T h
  | .MapType K W, h => by
    simp only [foTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, foTy, Bool.and_eq_true]
    exact ⟨foTy_tsubst hσ K h.1, foTy_tsubst hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [foTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, foTy, Bool.and_eq_true]
    exact ⟨h.1, foTys_tsubsts hσ tps h.2⟩
  | .RefinementType _ _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [foTy] at h

theorem foTys_tsubsts {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → foTy ss E u = true) :
    ∀ Ts, foTys ss E Ts = true → foTys ss E (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [foTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, foTys, Bool.and_eq_true]
    exact ⟨foTy_tsubst hσ T h.1, foTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem foTy_erase : ∀ {T : Ty}, foTy ss E T = true → foTy ss E (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [foTy, erase] at h ⊢; exact foTys_erase h
  | .SetType T, h => by simp only [foTy, erase] at h ⊢; exact foTy_erase h
  | .MapType K W, h => by
    simp only [foTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨foTy_erase h.1, foTy_erase h.2⟩
  | .ADTType s tps, h => by
    simp only [foTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, foTys_erase h.2⟩
  | .RefinementType _ T _, h => by simp only [foTy, erase] at h ⊢; exact foTy_erase h
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [foTy] at h
theorem foTys_erase : ∀ {Ts : List Ty}, foTys ss E Ts = true → foTys ss E (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [foTys, Bool.and_eq_true] at h
    simp only [foTys, erase_all, Bool.and_eq_true]
    exact ⟨foTy_erase h.1, foTys_erase h.2⟩
end

theorem foTys_all : ∀ {Ts : List Ty}, foTys ss E Ts = true ↔ ∀ T ∈ Ts, foTy ss E T = true
  | [] => by simp [foTys]
  | T :: Ts => by simp [foTys, foTys_all (Ts := Ts)]

theorem lookup_zip_foTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    foTys ss E tps = true → (tparams.zip tps).lookup x = some u → foTy ss E u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [foTys, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_foTy ht.2 h

end FoTy

/-- The fields of a constructor of a first-order data type are of first-order types. -/
theorem ctorTys_foTys {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {c : Id}
    {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hT : foTy ss (foSorts cs ss) (.ADTType s tps) = true) :
    foTys ss (foSorts cs ss) (erase_all Fs) = true := by
  simp only [foTy, Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨-, hs⟩, ht⟩ := hT
  have hf := foSorts_fields cs ss s hs
  match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hk, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      replace hss := hss.1
      have hm := lookup_ctor_mem' hk
      have := List.all_eq_true.mp hf _ hm
      simp only [hss, bne_self_eq_false, Bool.false_or] at this
      refine foTys_erase (foTys_all.mpr fun T hT' => ?_)
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
      exact foTy_tsubst (fun x u h => lookup_zip_foTy ht h) _
        (foTy_erase (List.all_eq_true.mp this U hU))
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- Values of types that are both `eqTy` and first-order hold no sets or maps, so those that the
equality finds the same are the same. -/
theorem eq_of_canonD {cs : List Constructor} {ss : List ADTSort} : ∀ (s : Nat) (T : Ty) (v w : Value),
    sizeOf v < s → eqTy ss (eqSorts cs ss false) false T = true → foTy ss (foSorts cs ss) T = true →
    valTy cs ss T v = true → valTy cs ss T w = true → canonD v = canonD w → v = w := by
  intro s
  induction s with
  | zero => intro T v w h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        eqTys ss (eqSorts cs ss false) false Ts = true → foTys ss (foSorts cs ss) Ts = true →
        valTys cs ss Ts xs = true → valTys cs ss Ts ys = true → canonDs xs = canonDs ys →
        xs = ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ h h' _; cases xs <;> cases ys <;> simp_all [valTys]
      | cons U Us ihs =>
        intro xs ys hsz hE hF hv hw hc
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true] at hv hw
        simp only [eqTys, foTys, canonDs, Bool.and_eq_true, List.cons.injEq] at hE hF hv hw hc
        rw [ih U _ _ (hsz _ List.mem_cons_self) hE.1 hF.1 hv.1 hw.1 hc.1,
          ihs _ _ (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hE.2 hF.2 hv.2 hw.2 hc.2]
    intro T v w hs hE hF hv hw hc
    cases T
    case TupleType Ts =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
      cases w <;> simp only [valTy, baseV, Bool.false_eq_true] at hw
      simp only [eqTy] at hE; simp only [foTy] at hF
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [canonD, Value.TupleV.injEq] at hc
      rw [hl Ts _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hE hF hv hw hc]
    case ADTType sn tps =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      cases w <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [canonD, Value.ADTV.injEq, true_and] at hc
      obtain ⟨rfl, hc⟩ := hc
      obtain ⟨rfl, hv⟩ := hv
      obtain ⟨rfl, hw⟩ := hw
      split at hv
      · rename_i Fs hFs
        simp only [hFs] at hw
        have hF' := hF
        simp only [foTy, Bool.and_eq_true, Bool.not_eq_true'] at hF'
        simp only [eqTy, hF'.1.1, Bool.and_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hE
        simp only [Value.ADTV.sizeOf_spec] at hs
        rw [hl _ _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (eqTys_erase (ctorTys_eqTys hFs hE.1.1 hE.1.2 hE.2)) (ctorTys_foTys hFs hF) hv hw hc]
      · simp at hv
    all_goals first
      | (simp [eqTy] at hE; done)
      | (cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
         cases w <;> simp only [valTy, baseV, Bool.false_eq_true] at hw
         first | rfl | simpa only [canonD] using hc)

/-- Values of types that are both `eqTy` and first-order hold no sets or maps, so those of one
key-aware normal form are the same. -/
theorem eq_of_canonK {cs : List Constructor} {ss : List ADTSort} : ∀ (s : Nat) (T : Ty) (v w : Value),
    sizeOf v < s → eqTy ss (eqSorts cs ss false) false T = true → foTy ss (foSorts cs ss) T = true →
    valTy cs ss T v = true → valTy cs ss T w = true → canonK v = canonK w → v = w := by
  intro s
  induction s with
  | zero => intro T v w h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        eqTys ss (eqSorts cs ss false) false Ts = true → foTys ss (foSorts cs ss) Ts = true →
        valTys cs ss Ts xs = true → valTys cs ss Ts ys = true → canonKs xs = canonKs ys →
        xs = ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ h h' _; cases xs <;> cases ys <;> simp_all [valTys]
      | cons U Us ihs =>
        intro xs ys hsz hE hF hv hw hc
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true] at hv hw
        simp only [eqTys, foTys, canonKs, Bool.and_eq_true, List.cons.injEq] at hE hF hv hw hc
        rw [ih U _ _ (hsz _ List.mem_cons_self) hE.1 hF.1 hv.1 hw.1 hc.1,
          ihs _ _ (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hE.2 hF.2 hv.2 hw.2 hc.2]
    intro T v w hs hE hF hv hw hc
    cases T
    case TupleType Ts =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
      cases w <;> simp only [valTy, baseV, Bool.false_eq_true] at hw
      simp only [eqTy] at hE; simp only [foTy] at hF
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [canonK, Value.TupleV.injEq] at hc
      rw [hl Ts _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hE hF hv hw hc]
    case ADTType sn tps =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      cases w <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [canonK, Value.ADTV.injEq, true_and] at hc
      obtain ⟨rfl, hc⟩ := hc
      obtain ⟨rfl, hv⟩ := hv
      obtain ⟨rfl, hw⟩ := hw
      split at hv
      · rename_i Fs hFs
        simp only [hFs] at hw
        have hF' := hF
        simp only [foTy, Bool.and_eq_true, Bool.not_eq_true'] at hF'
        simp only [eqTy, hF'.1.1, Bool.and_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hE
        simp only [Value.ADTV.sizeOf_spec] at hs
        rw [hl _ _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (eqTys_erase (ctorTys_eqTys hFs hE.1.1 hE.1.2 hE.2)) (ctorTys_foTys hFs hF) hv hw hc]
      · simp at hv
    all_goals first
      | (simp [eqTy] at hE; done)
      | (cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
         cases w <;> simp only [valTy, baseV, Bool.false_eq_true] at hw
         first | rfl | simpa only [canonK] using hc)

mutual
/-- At the types of `eqTy`, related values are the same. -/
theorem tr_eq : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false T = true → b = a
  | _, _, _, _, .base _, _ => rfl
  | _, _, _, _, .tuple h, hT => by
    simp only [eqTy] at hT
    rw [trl_eq h hT]
  | _, _, _, _, .adt hF h heq _, hT => by
    simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT
    rcases hT with hT | ⟨⟨hE, ha⟩, ht⟩
    · cases hT.1
    · rw [trl_eq h (eqTys_erase (ctorTys_eqTys hF hE ha ht))]
  | _, _, _, _, .bag (hsd := _) h, hT => by
    simp only [eqTy] at hT
    rw [trb_eq h hT]
  | _, _, _, _, .set _ _, hT | _, _, _, _, .setS .., hT | _, _, _, _, .map _ _ _, hT => by
    simp [eqTy] at hT
  | _, _, _, _, .fo .., hT | _, _, _, _, .clo (hsd := _) .., hT => by simp [eqTy] at hT
  | _, _, _, _, .prop (hsd := _) .., hT | _, _, _, _, .any, hT => by simp [eqTy] at hT
  | _, _, _, _, .refine _, hT => by simp [eqTy] at hT
  | _, _, _, _, .comp .., hT | _, _, _, _, .sem .., hT => by simp [eqTy] at hT
  | _, _, _, _, .perm hF _ ha hb h, hT => by
    exact (eq_of_canonD _ _ _ _ (Nat.lt_succ_self _) hT hF ha hb h).symm
  | _, _, _, _, .permK hF _ ha hb h, hT => by
    exact (eq_of_canonK _ _ _ _ (Nat.lt_succ_self _) hT hF ha hb h).symm

theorem trl_eq : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    eqTys (pSs P) (eqSorts (pCs P) (pSs P) false) false Ts = true → ys = xs
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h t, hT => by
    simp only [eqTys, Bool.and_eq_true] at hT
    rw [tr_eq h hT.1, trl_eq t hT.2]

theorem trb_eq : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false T = true → ys = xs
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h t, hT => by rw [tr_eq h hT, trb_eq t hT]
end

/-- Entries whose classes are all of their types are of their types. -/
theorem valMap_cls {cs : List Constructor} {ss : List ADTSort} {K V : Ty} : ∀ {xs : List MapEntry},
    (∀ κ, valMap cs ss K V (clsE κ xs) = true) → valMap cs ss K V xs = true
  | [], _ => by simp [valMap]
  | .MapEntry k v :: xs, h => by
    have h1 := h (eqKey k)
    simp only [clsE, List.filter_cons, entryKey, decide_true, ite_true] at h1
    simp only [valMap, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, valMap_cls fun κ => ?_⟩
    have := h κ
    simp only [clsE, List.filter_cons, entryKey] at this
    split at this
    · simp only [valMap, Bool.and_eq_true] at this; exact this.2
    · exact this

mutual
/-- Related values are values of their type. -/
theorem tr_valTy : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → valTy (pCs P) (pSs P) T a = true
  | _, T, _, _, .base h => by cases T <;> simp_all [valTy, baseV]
  | _, _, _, _, .tuple h => by simp only [valTy]; exact trl_valTys h
  | _, _, _, _, @TRi.adt _ _ _ s tps c t _ _ _ hF h _ hta => by
    simp only [valTy, hF, Bool.and_eq_true]
    exact ⟨by simp [hta], trl_valTys h⟩
  | _, _, _, _, .set h hok => by simp only [valTy, Bool.and_eq_true]; exact ⟨tre_valAll h, hok.1⟩
  | _, _, _, _, .setS _ hx _ _ _ hok => by simp only [valTy, Bool.and_eq_true]; exact ⟨hx, hok.1⟩
  | _, _, _, _, .bag (hsd := _) h => by simp only [valTy]; exact trb_valBag h
  | _, _, _, _, .map h hd hok => by
    simp only [valTy, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trm_valMap h, tr_valTy hd⟩, hok.1⟩, hok.2.2⟩
  | _, _, _, _, .fo (hf := hf) .. => by obtain ⟨_, _, _, rfl⟩ := hf; simp [valTy]
  | _, _, _, _, .clo (hsd := _) .. => by simp [valTy]
  | _, _, _, _, .prop (hsd := _) .. => by simp [valTy]
  | _, _, _, _, .any => by simp [valTy]
  | _, _, _, _, .comp h _ _ _ => tr_valTy h
  | _, _, _, _, .sem _ ha _ => by obtain ⟨_, _, _, rfl⟩ := ha; simp [valTy]
  | _, _, _, _, .refine h => by simp only [valTy]; exact tr_valTy h
  | _, _, _, _, .perm _ _ ha _ _ => ha
  | _, _, _, _, .permK _ _ ha _ _ => ha
  | _, _, _, _, .mapS _ _ _ h hd hok => by
    simp only [valTy, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨valMap_cls fun κ => trc_valMap (h κ), tr_valTy hd⟩, hok.1.1⟩, hok.2.1⟩

theorem trl_valTys : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    valTys (pCs P) (pSs P) Ts xs = true
  | _, _, _, _, .nil => by simp [valTys]
  | _, _, _, _, .cons h t => by simp only [valTys, Bool.and_eq_true]; exact ⟨tr_valTy h, trl_valTys t⟩

theorem tre_valAll : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    valAll (pCs P) (pSs P) T xs = true
  | _, _, _, _, .nil => by simp [valAll]
  | _, _, _, _, .cons h t => by simp only [valAll, Bool.and_eq_true]; exact ⟨tr_valTy h, tre_valAll t⟩

theorem trb_valBag : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    valBag (pCs P) (pSs P) T xs = true
  | _, _, _, _, .nil => by simp [valBag]
  | _, _, _, _, .cons h t => by simp only [valBag, Bool.and_eq_true]; exact ⟨tr_valTy h, trb_valBag t⟩

theorem trm_valMap : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    valMap (pCs P) (pSs P) K V xs = true
  | _, _, _, _, _, .nil => by simp [valMap]
  | _, _, _, _, _, .cons h hv t => by
    simp only [valMap, Bool.and_eq_true]; exact ⟨⟨tr_valTy h, tr_valTy hv⟩, trm_valMap t⟩

theorem trc_valMap : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry}, TRCq Ws P l K V d d' xs ys →
    valMap (pCs P) (pSs P) K V xs = true
  | _, _, _, _, _, _, _, .same h => trm_valMap h
  | _, _, _, _, _, _, _, .left _ hk h => by simp [valMap, hk, tr_valTy h]
  | _, _, _, _, _, _, _, .right .. => by simp [valMap]
end

mutual
/-- Related values are values of their type, on the right too. -/
theorem tr_valTy_r : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → valTy (pCs P) (pSs P) T b = true
  | _, T, _, _, .base h => by cases T <;> simp_all [valTy, baseV]
  | _, _, _, _, .tuple h => by simp only [valTy]; exact trl_valTys_r h
  | _, _, _, _, .adt hF h _ hta => by
    simp only [valTy, hF, Bool.and_eq_true]
    exact ⟨by simp [hta], trl_valTys_r h⟩
  | _, _, _, _, .set h hok => by simp only [valTy, Bool.and_eq_true]; exact ⟨tre_valAll_r h, hok.2⟩
  | _, _, _, _, .setS _ _ hy _ _ hok => by simp only [valTy, Bool.and_eq_true]; exact ⟨hy, hok.2⟩
  | _, _, _, _, .bag (hsd := _) h => by simp only [valTy]; exact trb_valBag_r h
  | _, _, _, _, .map h hd hok => by
    simp only [valTy, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trm_valMap_r h, tr_valTy_r hd⟩, hok.2.1⟩, hok.2.2⟩
  | _, _, _, _, .fo (hg := hg) .. => by obtain ⟨_, _, _, rfl⟩ := hg; simp [valTy]
  | _, _, _, _, .clo (hsd := _) .. => by simp [valTy]
  | _, _, _, _, .prop (hsd := _) .. => by simp [valTy]
  | _, _, _, _, .any => by simp [valTy]
  | _, _, _, _, .comp _ _ _ hc | _, _, _, _, .sem _ _ hc => by
    obtain ⟨_, _, _, rfl⟩ := hc; simp [valTy]
  | _, _, _, _, .refine h => by simp only [valTy]; exact tr_valTy_r h
  | _, _, _, _, .perm _ _ _ hb _ => hb
  | _, _, _, _, .permK _ _ _ hb _ => hb
  | _, _, _, _, .mapS _ _ _ h hd hok => by
    simp only [valTy, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨valMap_cls fun κ => trc_valMap_r (h κ), tr_valTy_r hd⟩, hok.1.2⟩, hok.2.2⟩

theorem trl_valTys_r : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    valTys (pCs P) (pSs P) Ts ys = true
  | _, _, _, _, .nil => by simp [valTys]
  | _, _, _, _, .cons h t => by simp only [valTys, Bool.and_eq_true]; exact ⟨tr_valTy_r h, trl_valTys_r t⟩

theorem tre_valAll_r : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    valAll (pCs P) (pSs P) T ys = true
  | _, _, _, _, .nil => by simp [valAll]
  | _, _, _, _, .cons h t => by simp only [valAll, Bool.and_eq_true]; exact ⟨tr_valTy_r h, tre_valAll_r t⟩

theorem trb_valBag_r : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    valBag (pCs P) (pSs P) T ys = true
  | _, _, _, _, .nil => by simp [valBag]
  | _, _, _, _, .cons h t => by simp only [valBag, Bool.and_eq_true]; exact ⟨tr_valTy_r h, trb_valBag_r t⟩

theorem trm_valMap_r : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    valMap (pCs P) (pSs P) K V ys = true
  | _, _, _, _, _, .nil => by simp [valMap]
  | _, _, _, _, _, .cons h hv t => by
    simp only [valMap, Bool.and_eq_true]; exact ⟨⟨tr_valTy_r h, tr_valTy_r hv⟩, trm_valMap_r t⟩

theorem trc_valMap_r : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry}, TRCq Ws P l K V d d' xs ys →
    valMap (pCs P) (pSs P) K V ys = true
  | _, _, _, _, _, _, _, .same h => trm_valMap_r h
  | _, _, _, _, _, _, _, .left .. => by simp [valMap]
  | _, _, _, _, _, _, _, .right _ hk h => by simp [valMap, hk, tr_valTy_r h]
end


end

theorem trl_nth : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value} {i : Int} {T : Ty} {v : Value},
    TRLq Ws P l Ts xs ys → 1 ≤ i → Ts[(i - 1).toNat]? = some T → nth xs i = .Ok v →
    ∃ w, nth ys i = .Ok w ∧ TRq Ws P l T v w
  | _, _, _, _, _, _, _, .nil, _, _, h => by simp [nth] at h
  | _, U :: Us, a :: as, b :: bs, i, T, v, .cons hab t, hi, hT, h => by
    simp only [nth] at h ⊢
    by_cases h1 : i = 1
    · subst h1
      simp only [dite_true, Result.Ok.injEq] at h ⊢
      subst h
      simp at hT
      subst hT
      exact ⟨b, rfl, hab⟩
    · simp only [h1, dite_false] at h ⊢
      have hT' : Us[(i - 1 - 1).toNat]? = some T := by
        have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
        rw [this] at hT; simpa using hT
      exact trl_nth t (by omega) hT' h

/-! ## Applications and calls, given evaluation with less fuel -/


/-- The call of the interpretation of the uninterpreted function `f` at the type arguments `tps`,
resolved in `tenv`, on the values `vs`, as evaluation makes it. -/
noncomputable def callInterp (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) : Result Value :=
  if _h : fuel ≤ (0 : Int) then .OutOfFuel
  else match P with
    | .Program _ _ _ is _ _ =>
      match lookup_interpretation is f (erase_all (O.resolve_all tenv tps)) with
      | .Ok (.Interpretation _ _ params _ _ body) =>
        match bind_all params vs with
        | .Ok bs => eval O P guarded (fuel - 1) (.Env [] bs) body
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel

theorem eval_uninterpreted (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)
    (f : Id) (tps : List Ty) (args : List Expr) :
    eval O P guarded fuel env (.UninterpretedCall f tps args) =
      match eval_list O P guarded fuel env args with
      | .Ok vs => callInterp O P guarded fuel f tps (env_types env) vs
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  rw [eval]
  rcases eval_list O P guarded fuel env args with vs | _ | _
  · dsimp only [callInterp]
    split
    · rfl
    · rcases P with ⟨fs, cs, ss, is, eq, x⟩
      dsimp only
      rcases lookup_interpretation is f (erase_all (O.resolve_all (env_types env) tps)) with
        ⟨⟨_, _, params, _, _, body⟩⟩ | _ | _
      · dsimp only
        rcases bind_all params vs with bs | _ | _ <;> rfl
      all_goals rfl
  all_goals rfl

section
variable {Ws : Oracle → Prop} {Os Ot : Oracle} {P : Program} {l : Leaf} {n : Int} (hW : Ws Ot)
  (hmono : l = none → ∀ {n : Int} {f r : Value} {xs : List Value}, apply Os P true n f xs = .Ok r →
    apply Ot P true n f xs = .Ok r)
  (hpred : 0 < n → TvHt Ws Os Ot P l (n - 1))
include hW hmono hpred

theorem tr_apply_leaf_aux (hl : LeafOk Ws P l) : ∀ {l' : Leaf} {T : Ty} {f g : Value},
    TRq Ws P l' T f g → l' = l → ∀ {Ts : List Ty} {U : Ty}, T = .FunctionType Ts U →
    ∀ {xs ys : List Value}, TRLq Ws P l Ts xs ys →
      List.Forall₂ (leafAsks l) Ts xs → List.Forall₂ (leafAsks l) Ts ys →
      ER (TRq Ws P l U) (apply Os P true n f xs) (fun m => apply Ot P true m g ys)
  | _, _, _, _, .comp h hL _ _, hl', _, _, hT, _, _, hxy, hgx, hgy => fun r hr => by
    obtain ⟨N, r1, hrr, hN⟩ := tr_apply_leaf_aux hl h hl' hT hxy hgx hgy r hr
    subst hl'
    cases hT
    obtain ⟨N2, r2, h2, hk⟩ := (hl _ rfl).2.2 _ _ _ _ hL _ _ hxy hgy Ot hW N r1 (hN N (Int.le_refl _))
    exact ⟨N2, r2, hk _ hrr, h2⟩
  | _, _, _, _, .sem (hs := hs) _ _ _, hl', _, _, _, _, _, _, _, _ => by subst hl'; exact absurd (hl _ rfl).1 hs
  | _, _, _, _, .fo _ res bnd hrel hev _ _ _ _ _ _, hl', _, _, hT, xs, ys, hxy, _, _ => fun r hr => by
    subst hl'
    cases hT
    have hr := hmono rfl hr
    exact ⟨_, _, hrel Ws Ot n xs ys r (fun _ h => h) hW (trl_relL hxy) hr, hev Ws Ot n xs ys r (fun _ h => h) hW (trl_relL hxy) hr⟩
  | _, _, _, _, .clo (hsd := _) GT hGT σ Γ hb hdom hval hstk hag, hl', _, _, hT, xs, ys, hxy, hgx, hgy =>
    fun r hr => by
    subst hl'
    cases hT
    rw [apply] at hr
    split at hr
    · cases hr
    · rename_i hn
      split at hr
      · rename_i bs hbs
        obtain ⟨bs', hbs', hE⟩ := tenv_bind (Ts := erase_all _) ⟨hdom, hval, hstk⟩
          (by rwa [erase_all_erase_all]) hbs
        obtain ⟨N, r', hrr, hN⟩ := hpred (by omega) GT hGT σ _ _ _ _ _ _ hb hE hag
          (fun L h => ((‹SideC _ (CloSide P _ GT σ Γ _ _ _ _ _ _)›).out L h).2.2.2.2.2 L h)
          ⟨fun L h => by
            obtain ⟨hs, hg, -, hp, -⟩ := ((‹SideC _ (CloSide P _ GT σ Γ _ _ _ _ _ _)›).out L h).2
            have hlen : ∀ ps : List Param, (param_ids ps).length = (erase_all ((param_types ps).map
                (esubst fun x => σ.lookup x))).length := fun ps => by
              simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
            refine ⟨⟨?_, ?_⟩, ⟨leafEnv_bind hg.1 (by rwa [erase_all_erase_all]) hbs,
              leafEnv_bind hg.2 (by rwa [erase_all_erase_all]) hbs'⟩, _,
              ⟨rfl, Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ (hlen _) hbs,
                Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ (hlen _) hbs'⟩, hp⟩
            exacts [.bind (hlen _) hbs fun x hx hxb => hs.1 x (by simp [occurs_free, hx, hxb]),
              .bind (hlen _) hbs' fun x hx hxb => hs.2 x (by simp [occurs_free, hx, hxb])]⟩ r hr
        refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
        dsimp only
        rw [apply, dite_eq_right (by omega), hbs']
        exact hN (m - 1) (by omega)
      · cases hr
      · cases hr
  | _, _, _, _, .base h, _, _, _, hT, _, _, _, _, _ => by subst hT; simp [baseV] at h
  | _, _, _, _, .perm hF _ _ _ _, _, _, _, hT, _, _, _, _, _ => by subst hT; simp [foTy] at hF
  | _, _, _, _, .tuple _, _, _, _, hT, _, _, _, _, _ | _, _, _, _, .adt _ _ _ _, _, _, _, hT, _, _, _, _, _
  | _, _, _, _, .prop (hsd := _) .., _, _, _, hT, _, _, _, _, _ | _, _, _, _, .any, _, _, _, hT, _, _, _, _, _
  | _, _, _, _, .set _ _, _, _, _, hT, _, _, _, _, _
  | _, _, _, _, .bag (hsd := _) _, _, _, _, hT, _, _, _, _, _ | _, _, _, _, .map _ _ _, _, _, _, hT, _, _, _, _, _
  | _, _, _, _, .refine _, _, _, _, hT, _, _, _, _, _
  | _, _, _, _, .mapS _ _ _ _ _ _, _, _, _, hT, _, _, _, _, _ => by cases hT

/-- Related function values applied to related arguments. -/
theorem tr_apply_leaf (hl : LeafOk Ws P l) {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TRq Ws P l (.FunctionType Ts U) f g) {xs ys : List Value} (hxy : TRLq Ws P l Ts xs ys)
    (hx : List.Forall₂ (leafAsks l) Ts xs) (hy : List.Forall₂ (leafAsks l) Ts ys) :
    ER (TRq Ws P l U) (apply Os P true n f xs) (fun m => apply Ot P true m g ys) :=
  tr_apply_leaf_aux hW hmono hpred hl hfg rfl rfl hxy hx hy

omit hW hmono hpred in
/-- A call of an instance of `GT` on related arguments, given that the evaluation of its body with
less fuel keeps the relation. -/
theorem tr_call_body {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : FnsOk P GT) {g : Id}
    (tps0 : List Ty) (tenv : List TypeBinding) {tps : List Ty}
    (hbody : 0 < n → ∀ q ∈ GT, q.1 = .DefinedFun g → erase_all q.2.1 = tps → ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty}
      {r : Ty} {body : Expr}, lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      ∀ {vs1 vs2 : List Binding},
        tcE (pCs P) (pSs P) GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body = some (erase q.2.2.2) →
        TEnvq Ws P l (ids.zip q.2.2.1) vs1 vs2 →
        TyAgree (tparams.zip q.2.1) (bind_types tparams tps0 tenv) →
        Side l (CtxBound (ids.zip q.2.2.1) vs1 body ∧ CtxBound (ids.zip q.2.2.1) vs2 body) →
        leafEnv l (ids.zip q.2.2.1) vs1 ∧ leafEnv l (ids.zip q.2.2.1) vs2 →
        ER (TRq Ws P l (erase (erase q.2.2.2)))
          (eval Os P true (n - 1) (.Env (bind_types tparams tps0 tenv) vs1) body)
          (fun m => eval Ot P true m (.Env (bind_types tparams tps0 tenv) vs2) body))
    {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) :
    ER (TRq Ws P l (erase U)) (call Os P true n g tps0 tenv xs) (fun m => call Ot P true m g tps0 tenv ys) := by
  intro r hr
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [call] at hr
  split at hr
  · cases hr
  · rename_i hn
    cases P with
    | Program fs cs ss is eq x =>
      dsimp only at hr
      split at hr
      · rename_i fd hfd
        cases fd with
        | FunDef nm tparams params _ _ body =>
          dsimp only at hr
          split at hr
          · rename_i bs hbs
            obtain ⟨_, _, _, _, _, _, hl, hlen, -, hok⟩ := hGT.fn hmem hq1
            cases hfd.symm.trans hl
            rw [hqe] at hok hlen
            obtain ⟨bs', hbs', hE⟩ := tenv_bind (tenv_nil (Ws := Ws) (P := .Program fs cs ss is eq x)
              [] []) hxy hbs
            simp only [append_env_nil, List.append_nil] at hE
            obtain ⟨N, r', hrr, hN⟩ := hbody (by omega) q hmem hq1 hq2 hl (by rw [hqe]; exact hok)
              (by rw [hqe]; exact hE)
              (tyAgree_zip_erase (by rw [hq2]; exact hag tparams))
              ⟨fun _ _ => by
                rw [hqe]
                have h1 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
                  fun x _ _ => by simp [ibVarTy, lookup_var]
                have h2 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs'
                  fun x _ _ => by simp [ibVarTy, lookup_var]
                simp only [append_env_nil, List.append_nil] at h1 h2
                exact ⟨h1, h2⟩⟩ (by
                rw [hqe]
                have h1 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hx hbs
                have h2 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hy hbs'
                simp only [append_env_nil, List.append_nil] at h1 h2
                exact ⟨h1, h2⟩) r hr
            rw [hqe, erase_erase] at hrr
            refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
            dsimp only
            rw [call, dite_eq_right (by omega)]
            simp only [hfd, hbs']
            exact hN (m - 1) (by omega)
          · cases hr
          · cases hr
      · cases hr
      · cases hr

omit hW hmono hpred in
/-- A call of an instance of `GT` of an uninterpreted function on related arguments, given that the
evaluation of the body of its interpretation with less fuel keeps the relation. -/
theorem tr_interp_body {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {f : Id}
    (hbody : 0 < n → ∀ q ∈ GT, q.1 = .UninterpretedFun f → ∀ {f' : Id} {us : List Ty} {ps : List Id}
      {pts : List Ty} {r : Ty} {body : Expr},
      lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
      ∀ {vs1 vs2 : List Binding},
        tcE (pCs P) (pSs P) GT [] (ps.zip q.2.2.1) body = some (erase q.2.2.2) →
        TEnvq Ws P l (ps.zip q.2.2.1) vs1 vs2 →
        Side l (CtxBound (ps.zip q.2.2.1) vs1 body ∧ CtxBound (ps.zip q.2.2.1) vs2 body) →
        leafEnv l (ps.zip q.2.2.1) vs1 ∧ leafEnv l (ps.zip q.2.2.1) vs2 →
        ER (TRq Ws P l (erase (erase q.2.2.2))) (eval Os P true (n - 1) (.Env [] vs1) body)
          (fun m => eval Ot P true m (.Env [] vs2) body))
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInterp GT f tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (htps : erase_all (Os.resolve_all tenv tps0) = tps)
    (hres : Os.resolve_all tenv tps0 = Ot.resolve_all tenv tps0) :
    ER (TRq Ws P l (erase U)) (callInterp Os P true n f tps0 tenv xs)
      (fun m => callInterp Ot P true m f tps0 tenv ys) := by
  intro r hr
  unfold findInterp findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [callInterp] at hr
  split at hr
  · cases hr
  · rename_i hn
    cases P with
    | Program fs cs ss is eq x =>
      dsimp only at hr
      split at hr
      · rename_i f' us params pts0 r0 body hfd
        split at hr
        · rename_i bs hbs
          obtain ⟨-, f'', us', ps', pts', r', body', hfd', hlen, -, hok⟩ := hGT.unint hmem hq1
          have hfd0 := hfd'
          rw [hq2, ← htps] at hfd'
          simp only [pIs] at hfd'
          rw [hfd] at hfd'
          cases hfd'
          rw [hqe] at hok hlen
          obtain ⟨bs', hbs', hE⟩ := tenv_bind (tenv_nil (Ws := Ws) (P := .Program fs cs ss is eq x)
            [] []) hxy hbs
          simp only [append_env_nil, List.append_nil] at hE
          obtain ⟨N, r', hrr, hN⟩ := hbody (by omega) q hmem hq1 hfd0 (by rw [hqe]; exact hok)
            (by rw [hqe]; exact hE)
            ⟨fun _ _ => by
              rw [hqe]
              have h1 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
                fun x _ _ => by simp [ibVarTy, lookup_var]
              have h2 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs'
                fun x _ _ => by simp [ibVarTy, lookup_var]
              simp only [append_env_nil, List.append_nil] at h1 h2
              exact ⟨h1, h2⟩⟩ (by
              rw [hqe]
              have h1 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hx hbs
              have h2 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hy hbs'
              simp only [append_env_nil, List.append_nil] at h1 h2
              exact ⟨h1, h2⟩) r hr
          rw [hqe, erase_erase] at hrr
          refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
          dsimp only
          rw [callInterp, dite_eq_right (by omega), ← hres]
          simp only [hfd, hbs']
          exact hN (m - 1) (by omega)
        · cases hr
        · cases hr
      · cases hr
      · cases hr

omit hW hmono in
/-- A call of an instance of `GT` on related arguments. -/
theorem tr_call (hl : LeafOk Ws P l) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv))
    [htd : Side l (erase_all (Intended.resolveA tenv tps0) = tps)] :
    ER (TRq Ws P l (erase U)) (call Os P true n g tps0 tenv xs) (fun m => call Ot P true m g tps0 tenv ys) := by
  have hqt : ∀ q ∈ GT, (q.1 = .DefinedFun g ∧ erase_all q.2.1 = tps) → ∀ L, l = some L →
      ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr},
        lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
        L.tys (tparams.zip q.2.1) (bind_types tparams tps0 tenv) :=
    fun q hq h L hL _ _ _ _ _ _ hf =>
      (hl L hL).2.1.tys_call hGT q hq h.1 hf tps0 tenv (by rw [h.2]; exact htd.out L hL)
  exact tr_call_body hGT.fns tps0 tenv (fun hn q hq hqg hqt' _ _ _ _ _ _ hf w1 w2 hok hE hag hB hG =>
    hpred hn GT hGT _ _ _ _ _ _ _ hok hE hag (fun L h => hqt q hq ⟨hqg, hqt'⟩ L h hf)
      ⟨fun L h => ⟨hB.out L h, hG, ⟨[], _, w1, w2⟩, ⟨rfl, rooted_self, rooted_self⟩, by
        subst h; exact (hl L rfl).2.1.call hGT q hq hqg hf tps0 tenv
          (by rw [hqt']; exact htd.out L rfl) _ rfl⟩⟩) hg hxy hx hy hag


omit hW hmono in
/-- A call of an instance of `GT` of an uninterpreted function on related arguments. -/
theorem tr_interp (hl : LeafOk Ws P l) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {f : Id} {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInterp GT f tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (htps : erase_all (Os.resolve_all tenv tps0) = tps)
    (hres : Os.resolve_all tenv tps0 = Ot.resolve_all tenv tps0) :
    ER (TRq Ws P l (erase U)) (callInterp Os P true n f tps0 tenv xs)
      (fun m => callInterp Ot P true m f tps0 tenv ys) :=
  tr_interp_body hGT (fun hn q hq hqf _ _ _ _ _ _ hf w1 w2 hok hE hB hG =>
    hpred hn GT hGT _ _ _ _ _ _ _ hok hE tyAgree_nil (fun L h => (hl L h).2.1.tys_interp)
      ⟨fun L h => ⟨hB.out L h, hG, ⟨[], _, w1, w2⟩, ⟨rfl, rooted_self, rooted_self⟩, by
      subst h; exact (hl L rfl).2.1.interp hGT q hq hqf hf _ rfl⟩⟩) hg tps0 tenv hxy hx hy htps hres
end

/-- Related function values applied to related arguments, without a leaf relation. -/
theorem tr_apply {Ws : Oracle → Prop} {O : Oracle} {P : Program} {n : Int} (hW : Ws O) (hpred : 0 < n → TvH Ws O P (n - 1))
    {Ts : List Ty} {U : Ty} {f g : Value} (hfg : TR Ws P (.FunctionType Ts U) f g)
    {xs ys : List Value} (hxy : TRL Ws P Ts xs ys) :
    ER (TR Ws P U) (apply O P true n f xs) (fun m => apply O P true m g ys) :=
  tr_apply_leaf hW (fun _ => id) (fun h => tvh_iff.mp (hpred h)) leafOk_none hfg hxy
    (asksL_none hxy).1 (asksL_none hxy).2

end Inox.Joined
