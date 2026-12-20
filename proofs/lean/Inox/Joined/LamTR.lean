import Inox.Joined.RelOracle
import Inox.BoundTyping
import Inox.Joined.FreeVars
import Inox.Intended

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

/-- A value of the scalar type `T`. -/
def baseV : Ty → Value → Bool
  | .IntegerType, .IntV _ | .BooleanType, .BoolV _ | .UnitType, .UnitV | .CharType, .CharV _
  | .RealType, .RealV _ _ | .StringType, .StringV _ | .RoundingModeType, .RoundingModeV _ => true
  | .TypeParameter _, .IntV _ => true
  | .BVType s w, .BVV s' w' _ => s == s' && w == w'
  | .FPType e m, .FPV e' m' _ => e == e' && m == m'
  | _, _ => false

/-- The constructors of the program. -/
def pCs : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The sort `s` has a custom equality. -/
def sortEq (ss : List ADTSort) (s : Id) : Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ _ _ eq) => eq.isSome
    | _ => false

/-- The sort `s` takes at most as many type parameters as `tps` gives. -/
def sortArity (ss : List ADTSort) (s : Id) (tps : List Ty) : Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ tparams _ _) => tparams.length ≤ tps.length
    | _ => false

mutual
/-- Types whose related values are the same, given the sorts `E` whose fields are of such types
and the type parameters `V` taken to be such types: scalars, tuples and bags of such types (not
sets and maps, whose related values may list their elements in another order),
data values of a sort with a custom equality, which the typed relation relates only to themselves,
and data values of a sort of `E` at such type arguments. -/
def eqTy (ss : List ADTSort) (E V : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter x => decide (x ∈ V)
  | .TupleType Ts => eqTys ss E V Ts
  | .BagType T => eqTy ss E V T
  | .ADTType s tps => sortEq ss s || (decide (s ∈ E) && sortArity ss s tps && eqTys ss E V tps)
  | _ => false

def eqTys (ss : List ADTSort) (E V : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => eqTy ss E V T && eqTys ss E V Ts
end

/-- The fields of every constructor of the sort `s` are of `eqTy` types, given the sorts `E` and
the type parameters of `s`. -/
def sortFieldsEq (cs : List Constructor) (ss : List ADTSort) (E : List Id) (s : Id) : Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ tparams _ _) => cs.all fun
      | .Constructor _ s' fs => s' != s || (param_types fs).all (eqTy ss E tparams)
    | _ => false

/-- Removes, `k` times, the sorts of `E` whose fields are not of `eqTy` types given `E`. -/
def eqSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => eqSortsIter cs ss k (E.filter (sortFieldsEq cs ss E))

/-- Sorts whose fields are of `eqTy` types given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def eqSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
    let E := eqSortsIter cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
    if E.all (sortFieldsEq cs ss E) then E else []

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

/-- Sorts whose fields are of `foTy` types given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def foSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
    let E := foSortsIter cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
    if E.all (sortFieldsFo cs ss E) then E else []

theorem foSorts_fields (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ foSorts cs ss, sortFieldsFo cs ss (foSorts cs ss) s = true := by
  intro s hs
  unfold foSorts at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

section Canon
open Classical

/-- Values in the order of their codes. -/
noncomputable def sortV (xs : List Value) : List Value :=
  xs.mergeSort fun a b => decide (Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b)

/-- The key of a map entry. -/
def entryKey : MapEntry → Value
  | .MapEntry k _ => k

/-- The value of a map entry. -/
def entryVal : MapEntry → Value
  | .MapEntry _ v => v

/-- Map entries in the order of the codes of their keys. -/
noncomputable def sortE (es : List MapEntry) : List MapEntry :=
  es.mergeSort fun a b =>
    decide (Inox.Countable.valueCode (entryKey a) ≤ Inox.Countable.valueCode (entryKey b))

/-- The entries whose key no earlier entry has: those that a lookup finds. -/
noncomputable def firstKeys : List MapEntry → List MapEntry
  | [] => []
  | e :: es => e :: (firstKeys es).filter fun f => entryKey f ≠ entryKey e

mutual
/-- The normal form of a first-order value for the equality of the semantics: sets as their sorted
elements without repeats, maps as their default and the sorted entries that a lookup finds and
that differ from the default, without the types that the equality doesn't look at. -/
noncomputable def canonD : Value → Value
  | .TupleV xs => .TupleV (canonDs xs)
  | .ADTV c _ xs => .ADTV c [] (canonDs xs)
  | .SetV _ xs => .SetV .UnitType (sortV (canonDs xs).dedup)
  | .MapV _ _ es d =>
    .MapV .UnitType .UnitType
      (sortE ((firstKeys (canonDE es)).filter fun e => entryVal e ≠ canonD d)) (canonD d)
  | v => v

noncomputable def canonDs : List Value → List Value
  | [] => []
  | x :: xs => canonD x :: canonDs xs

noncomputable def canonDE : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es => .MapEntry (canonD k) (canonD v) :: canonDE es
end

/-- The values in the order of their keys, those of the same key in the order they come in. -/
def sortBy {α : Type} (f : α → Int) (l : List α) : List α :=
  l.mergeSort fun a b => decide (f a ≤ f b)

/-- The code of the normal form of a value for the equality: values that the equality finds the
same have the same key. -/
noncomputable def eqKey (v : Value) : Int := Inox.Countable.valueCode (canonD v)

/-- The entries whose key is of the class `κ` of the equality. -/
noncomputable def clsE (κ : Int) (es : List MapEntry) : List MapEntry :=
  es.filter fun e => decide (eqKey (entryKey e) = κ)

/-- Keys that hold no other values. -/
def scalarK : Value → Bool
  | .TupleV _ | .ClosureV _ _ _ | .PropV _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ADTV _ _ _ =>
    false
  | _ => true

/-- The entries of a class of keys, without a lone entry of the value `δ` at a key of `scalarK`:
a lookup finds `δ` in the class either way, and removing the key empties the class either way. -/
noncomputable def dropC (δ : Value) : List MapEntry → List MapEntry
  | [e] => if entryVal e = δ ∧ scalarK (entryKey e) = true then [] else [e]
  | l => l

/-- The entries of `es` but the lone entries of their class of keys of the value `δ` at keys of
`scalarK`. -/
noncomputable def dropD (δ : Value) (es : List MapEntry) : List MapEntry :=
  es.filter fun e => !decide ((clsE (eqKey (entryKey e)) es).length = 1 ∧ entryVal e = δ ∧
    scalarK (entryKey e) = true)

mutual
/-- The normal form of a value up to the order of the elements of its sets and of the entries of
its maps: they are sorted by the normal forms of the elements and keys for the equality
(`eqKey`), and those that the equality finds the same stay in their order, which tells which of
them a lookup or an insertion finds. A map drops the entries of the default value that are alone
in their class of keys at keys that hold no other values, which a lookup can't tell from no
entry. -/
noncomputable def canonP : Value → Value
  | .TupleV xs => .TupleV (canonPs xs)
  | .ADTV c t xs => .ADTV c t (canonPs xs)
  | .SetV t xs => .SetV (erase t) (sortBy eqKey (canonPs xs))
  | .MapV k t es d => .MapV (erase k) (erase t)
      (sortBy (fun e => eqKey (entryKey e)) (dropD (canonP d) (canonPE es))) (canonP d)
  | v => v

noncomputable def canonPs : List Value → List Value
  | [] => []
  | x :: xs => canonP x :: canonPs xs

noncomputable def canonPE : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es => .MapEntry (canonP k) (canonP v) :: canonPE es
end

end Canon

mutual
/-- `v` is a value of the type `T`, as far as its shape goes: scalars of their types, tuples,
data values and collections of values of the types of their parts, and closures at function
types. The typed relation relates values of `valTy` (`tr_valTy`). -/
noncomputable def valTy (cs : List Constructor) (ss : List ADTSort) : Ty → Value → Bool
  | .TupleType Ts, .TupleV xs => valTys cs ss Ts xs
  | .ADTType s tps, .ADTV c t xs => @decide (t = tps) (Classical.propDecidable _) && match ctorTys cs ss s tps c with
    | some Fs => valTys cs ss (erase_all Fs) xs
    | none => false
  | .SetType T, .SetV _ xs => valAll cs ss T xs
  | .BagType T, .BagV _ xs => valBag cs ss T xs
  | .MapType K V, .MapV _ _ xs d => valMap cs ss K V xs && valTy cs ss V d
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

theorem etyEq_iff {T U : Ty} : etyEq T U = true ↔ erase T = erase U := by
  refine ⟨ebeq_sound, fun h => ?_⟩
  simp only [etyEq, h, ebeq_erase]

theorem etysEq_iff {Ts Us : List Ty} : etysEq Ts Us = true ↔ erase_all Ts = erase_all Us := by
  refine ⟨ebeqs_sound, fun h => ?_⟩
  simp only [etysEq, h, ebeqs_erase]

theorem etyEq_eq {T U : Ty} (h : etyEq T U = true) : erase T = erase U := etyEq_iff.mp h

theorem etysEq_eq {Ts Us : List Ty} (h : etysEq Ts Us = true) : erase_all Ts = erase_all Us :=
  etysEq_iff.mp h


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

/-- The instance of the function `g` at the type arguments `tps`, with the types of its
parameters and of its result. -/
def findInst (GT : List (Id × List Ty × List Ty × Ty)) (g : Id) (tps : List Ty) :
    Option (List Ty × Ty) :=
  (GT.find? fun q => q.1 == g && ebeqs (erase_all q.2.1) tps).map (·.2.2)

/-- `Ts` and `Us` are the same types. -/
def tysSame (Ts Us : List Ty) : Bool := ebeqs Ts Us

/-- The sort `s` has no invariant, or one with an instance of `GT` at `tps` that takes a data value
of the sort and gives a Boolean. -/
def invOk (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty)) (s : Id) (tps : List Ty) :
    Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | .Ok (.Sort _ _ (some inv) _) => match findInst GT inv tps with
      | some (Ts, B) => ebeq (erase B) .BooleanType && tysSame (erase_all Ts) [.ADTType s tps]
      | _ => false
    | _ => false

/-- The type of the parameter `sel` of `fs`. -/
def pTyOf (sel : Id) : List Param → Option Ty
  | [] => none
  | .Param f T :: fs => if f = sel then some T else pTyOf sel fs

/-- The type of the field `sel` of the sort `s` at the type arguments `tps`, without refinements:
the same in every
constructor of the sort that has the field (a selection in the others is stuck). -/
def selTy (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (sel : Id) :
    Option Ty :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) =>
    let Ts := cs.filterMap fun k => match k with
      | .Constructor _ s' fs => if s' == s then
          (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip tps).lookup x) T0))
          else none
    match Ts with
    | T :: rest => if rest.all (fun U => ebeq U T) then some T else none
    | [] => none
  | _ => none

/-- `t` is the expression `Error`, which has every type, as its evaluation is stuck. -/
def isError : Expr → Bool
  | .Error => true
  | _ => false

/-- The free variables of `e` are variables of `Γ` at types whose related values are the same, so
that the environments that `e` captures from related environments are the same. -/
def eqVars (cs : List Constructor) (ss : List ADTSort) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (fvE e).all fun z => match ibVarTy Γ z with
    | some T => eqTy ss (eqSorts cs ss) [] T
    | none => false

/-- The free variables of `e` are variables of `Γ`. -/
def ctxVars (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (fvE e).all fun z => (ibVarTy Γ z).isSome

mutual
/-- The type of `e` in the context `Γ`, with the type parameters of `σ` replaced by their types,
where the functions are called at the instances of `GT`: for the forms whose values the typed
relation follows. -/
def tcE (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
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
  | .CharLiteral _ => some .CharType
  | .BVLiteral sg w _ => some (.BVType sg w)
  | .FractionLiteral _ _ => some .RealType
  | .FPLiteral e m _ => some (.FPType e m)
  | .StringLiteral _ => some .StringType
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
    | some (.BVType sg _) => some (.BVType sg w)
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
  | .IntToBV w sg a => if isTy .IntegerType (tcE cs ss GT σ Γ a) then some (.BVType sg w) else none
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
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) && (sc1 (tcE cs ss GT σ Γ a)).isSome then
      some (.FPType e m) else none
  | .FPFromBinary e m a => if (sc1 (tcE cs ss GT σ Γ a)).isSome then some (.FPType e m) else none
  | .FPToBV w sg r a =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) && (sc1 (tcE cs ss GT σ Γ a)).isSome then
      some (.BVType sg w) else none
  | .FPToReal a => if (sc1 (tcE cs ss GT σ Γ a)).isSome then some .RealType else none
  | .Implies a b =>
    if isTy .BooleanType (tcE cs ss GT σ Γ a) && isTy .BooleanType (tcE cs ss GT σ Γ b) then
      some .BooleanType else none
  | .Equals a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some T, some U => if ebeq U T then some .BooleanType else none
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
      | some Fs, some As => if invOk ss GT s tps' && tysSame As (erase_all Fs) && (!sortEq ss s || eqTys ss (eqSorts cs ss) [] Fs) then
          some (.ADTType s tps')
        else none
      | _, _ => none
    | none => none
  | .IsConstructor a _ => match tcE cs ss GT σ Γ a with
    | some (.ADTType _ _) => some .BooleanType
    | _ => none
  | .Lambda ps b =>
    let Ts := (param_types ps).map (esubst fun x => σ.lookup x)
    (tcE cs ss GT σ ((param_ids ps).zip (erase_all Ts) ++ Γ) b).map (.FunctionType (erase_all Ts))
  | .Application f args => match tcE cs ss GT σ Γ f, tcL cs ss GT σ Γ args with
    | some (.FunctionType Ts U), some As => if tysSame As Ts then some U else none
    | _, _ => none
  | .FunctionInvocation g tps args =>
    let tps' := erase_all (tps.map (esubst fun x => σ.lookup x))
    match findInst GT g tps', tcL cs ss GT σ Γ args with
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
    | some U, some (.SetType T) => if ebeq U T then some .BooleanType else none
    | _, _ => none
  | .SubsetOf a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some (.SetType U) =>
      if ebeq U T then some .BooleanType else none
    | _, _ => none
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some (.SetType U) =>
      if ebeq U T then some (.SetType T) else none
    | _, _ => none
  | .FiniteBag es base =>
    let T := erase (esubst (fun x => σ.lookup x) base)
    if tcP cs ss GT σ Γ T .IntegerType es then some (.BagType T) else none
  | .BagAdd a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.BagType T), some U => if ebeq U T then some (.BagType T) else none
    | _, _ => none
  | .MultiplicityInBag a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some U, some (.BagType T) => if ebeq U T then some .IntegerType else none
    | _, _ => none
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.BagType T), some (.BagType U) =>
      if ebeq U T then some (.BagType T) else none
    | _, _ => none
  | .FiniteMap es d kt vt =>
    let K := erase (esubst (fun x => σ.lookup x) kt)
    let V := erase (esubst (fun x => σ.lookup x) vt)
    match tcE cs ss GT σ Γ d with
    | some V' => if tcP cs ss GT σ Γ K V es && ebeq V' V then
        some (.MapType K V) else none
    | none => none
  | .MapApply a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.MapType K V), some K' => if ebeq K' K then some V else none
    | _, _ => none
  | .MapUpdated a b c =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b, tcE cs ss GT σ Γ c with
    | some (.MapType K V), some K', some V' =>
      if ebeq K' K && ebeq V' V then some (.MapType K V)
      else none
    | _, _, _ => none
  | .MapMerge a b c =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b, tcE cs ss GT σ Γ c with
    | some (.SetType K0), some (.MapType K V), some (.MapType K2 V2) =>
      if ebeq K0 K && ebeq K2 K && ebeq V2 V
      then some (.MapType K V) else none
    | _, _, _ => none
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .Forall _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ =>
    if ctxVars Γ e then some .PropType else none
  | .PropAssume p b => if eqVars cs ss Γ p then tcE cs ss GT σ Γ b else none
  | _ => none

/-- The pairs `es` have keys of the type `K` and values of the type `V`. -/
def tcP (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty))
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
def tcL (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (Γ : List (Id × Ty)) (es : List Expr) : Option (List Ty) :=
  match es with
  | [] => some []
  | e :: rest => match tcE cs ss GT σ Γ e, tcL cs ss GT σ Γ rest with
    | some T, some Ts => some (T :: Ts)
    | _, _ => none
end

/-- The type parameters of the typing substitution `σ` stand, without refinements, for what the
type environment `tys` of the evaluation resolves them to; those that `σ` leaves are left by
`tys`, as the type parameters of the input. -/
def TyAgree (σ : List (Id × Ty)) (tys : List TypeBinding) : Prop :=
  ∀ x, erase (Intended.resolveT tys (.TypeParameter x)) =
    erase (esubst (fun y => σ.lookup y) (.TypeParameter x))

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

/-- The bodies of the instances of `GT` type check at their result types, in the context of the
types of their parameters, with their type parameters bound to the type arguments. -/
def GTOk (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ GT, ∀ nm tparams ids pts r body,
    lookup_fun (progFuns P) q.1 = .Ok (.FunDef nm tparams ids pts r body) →
    ids.length = q.2.2.1.length ∧
    tcE (pCs P) (pSs P) GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body = some (erase q.2.2.2)

theorem gtOk_nil {P : Program} : GTOk P [] := fun q hq => by cases hq

/-- A relation at types lifted to lists of values, position by position. -/
def RelL (R : Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => R T x y ∧ RelL R Ts xs ys
  | _, _, _ => False

/-- Functions related at the level `d`, given the relations `R j` of the levels below: at every
level `j < d`, arguments related by `R j` give results related by `R j`, the second eventually. -/
def FOg (O : Oracle) (P : Program) (R : Nat → Ty → Value → Value → Prop) (d : Nat) (Ts : List Ty)
    (U : Ty) (f g : Value) : Prop :=
  ∀ j, j < d → ∀ xs ys, RelL (R j) Ts xs ys → ∀ n r, apply O P true n f xs = .Ok r →
    ∃ N r', R j U r r' ∧ ∀ m, N ≤ m → apply O P true m g ys = .Ok r'

mutual
/-- Values related at the level `d`, given the relations `R j` of the levels below. As `TR`, but
functions related by their values (`fo`) relate at arguments of the levels below, of any types. -/
inductive TRg (O : Oracle) (P : Program) (R : Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → Value → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TRg O P R d T v v
  | tuple {Ts : List Ty} {xs ys : List Value} (h : TRLg O P R d Ts xs ys) :
      TRg O P R d (.TupleType Ts) (.TupleV xs) (.TupleV ys)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs ys : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TRLg O P R d (erase_all Fs) xs ys)
      (heq : sortEq (pSs P) s = true → ys = xs) :
      TRg O P R d (.ADTType s tps) (.ADTV c t xs) (.ADTV c t ys)
  | fo {Ts : List Ty} {U : Ty} {f g : Value} (h : FOg O P R d Ts U f g)
      (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
      TRg O P R d (.FunctionType Ts U) f g
  | prop {e : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TRg O P R d (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) :
      TRg O P R d .PropType (.PropV e (.Env tys vs1)) (.PropV e (.Env tys vs2))
  | set {T t : Ty} {xs ys : List Value} (h : TREg O P R d T xs ys) :
      TRg O P R d (.SetType T) (.SetV t xs) (.SetV t ys)
  | bag {T t : Ty} {xs ys : List BagEntry} (h : TRBg O P R d T xs ys) :
      TRg O P R d (.BagType T) (.BagV t xs) (.BagV t ys)
  | map {K V k t : Ty} {xs ys : List MapEntry} {a b : Value} (h : TRMg O P R d K V xs ys)
      (hd : TRg O P R d V a b) : TRg O P R d (.MapType K V) (.MapV k t xs a) (.MapV k t ys b)
  /-- values of a refinement type: related at the type it refines -/
  | refine {x : Id} {T : Ty} {p : Expr} {a b : Value} (h : TRg O P R d T a b) :
      TRg O P R d (.RefinementType x T p) a b
  /-- values of a first-order type with the same normal form up to order -/
  | perm {T : Ty} {a b : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
      (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
      (h : canonP a = canonP b) : TRg O P R d T a b
  /-- maps of first-order keys whose entries of each class of keys are related -/
  | mapS {K V k t : Ty} {xs ys : List MapEntry} {a b : Value}
      (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
      (h : ∀ κ, TRMg O P R d K V (clsE κ xs) (clsE κ ys)) (hd : TRg O P R d V a b) :
      TRg O P R d (.MapType K V) (.MapV k t xs a) (.MapV k t ys b)
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding}
      (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TRg O P R d (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) (hag : TyAgree σ tys) :
      TRg O P R d (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
        (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2))

/-- `TRg` position by position. -/
inductive TRLg (O : Oracle) (P : Program) (R : Nat → Ty → Value → Value → Prop) (d : Nat) :
    List Ty → List Value → List Value → Prop where
  | nil : TRLg O P R d [] [] []
  | cons {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : TRg O P R d T a b)
      (t : TRLg O P R d Ts as bs) : TRLg O P R d (T :: Ts) (a :: as) (b :: bs)

/-- `TRg` of the elements of sets. -/
inductive TREg (O : Oracle) (P : Program) (R : Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → List Value → List Value → Prop where
  | nil {T : Ty} : TREg O P R d T [] []
  | cons {T : Ty} {a b : Value} {as bs : List Value} (h : TRg O P R d T a b)
      (t : TREg O P R d T as bs) : TREg O P R d T (a :: as) (b :: bs)

/-- `TRg` of the entries of bags, with the same multiplicities. -/
inductive TRBg (O : Oracle) (P : Program) (R : Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → List BagEntry → List BagEntry → Prop where
  | nil {T : Ty} : TRBg O P R d T [] []
  | cons {T : Ty} {a b : Value} {k : Int} {as bs : List BagEntry} (h : TRg O P R d T a b)
      (t : TRBg O P R d T as bs) : TRBg O P R d T (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- `TRg` of the keys and values of maps. -/
inductive TRMg (O : Oracle) (P : Program) (R : Nat → Ty → Value → Value → Prop) (d : Nat) :
    Ty → Ty → List MapEntry → List MapEntry → Prop where
  | nil {K V : Ty} : TRMg O P R d K V [] []
  | cons {K V : Ty} {a b c e : Value} {as bs : List MapEntry} (h : TRg O P R d K a b)
      (hv : TRg O P R d V c e) (t : TRMg O P R d K V as bs) :
      TRMg O P R d K V (.MapEntry a c :: as) (.MapEntry b e :: bs)
end

/-- The logical relation at the level `d`: `TRg` over the levels below. Functions of any types
relate at the level `d` when arguments related at a lower level give results related at that
level, so the relation is defined by recursion on the level, not by induction. -/
def TRk (O : Oracle) (P : Program) (d : Nat) : Ty → Value → Value → Prop :=
  TRg O P (fun j T a b => if _ : j < d then TRk O P j T a b else False) d
termination_by d

/-- The levels below `d`. -/
def Rk (O : Oracle) (P : Program) (d : Nat) : Nat → Ty → Value → Value → Prop :=
  fun j T a b => if _ : j < d then TRk O P j T a b else False

theorem trk_def {O : Oracle} {P : Program} {d : Nat} : TRk O P d = TRg O P (Rk O P d) d := by
  rw [TRk]; rfl

theorem rk_lt {O : Oracle} {P : Program} {d j : Nat} (h : j < d) : Rk O P d j = TRk O P j := by
  funext T a b; simp [Rk, h]

mutual
/-- Values related at a type. -/
inductive TR (O : Oracle) (P : Program) : Ty → Value → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TR O P T v v
  | tuple {Ts : List Ty} {xs ys : List Value} (h : TRL O P Ts xs ys) :
      TR O P (.TupleType Ts) (.TupleV xs) (.TupleV ys)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs ys : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TRL O P (erase_all Fs) xs ys)
      (heq : sortEq (pSs P) s = true → ys = xs) (hta : t = tps) :
      TR O P (.ADTType s tps) (.ADTV c t xs) (.ADTV c t ys)
  | fo {Ts : List Ty} {U : Ty} {f g : Value} (hlev : ∀ d, FOg O P (Rk O P d) d Ts U f g)
      (res : Int → List Value → List Value → Value → Value)
      (bnd : Int → List Value → List Value → Value → Int)
      (hrel : ∀ n xs ys r, (∀ j, RelL (TRk O P j) Ts xs ys) → apply O P true n f xs = .Ok r →
        TR O P U r (res n xs ys r))
      (hev : ∀ n xs ys r, (∀ j, RelL (TRk O P j) Ts xs ys) → apply O P true n f xs = .Ok r →
        ∀ m, bnd n xs ys r ≤ m → apply O P true m g ys = .Ok (res n xs ys r))
      (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
      TR O P (.FunctionType Ts U) f g
  | prop {e : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TR O P (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) :
      TR O P .PropType (.PropV e (.Env tys vs1)) (.PropV e (.Env tys vs2))
  | set {T t : Ty} {xs ys : List Value} (h : TRE O P T xs ys) :
      TR O P (.SetType T) (.SetV t xs) (.SetV t ys)
  | bag {T t : Ty} {xs ys : List BagEntry} (h : TRB O P T xs ys) :
      TR O P (.BagType T) (.BagV t xs) (.BagV t ys)
  | map {K V k t : Ty} {xs ys : List MapEntry} {d d' : Value} (h : TRM O P K V xs ys)
      (hd : TR O P V d d') : TR O P (.MapType K V) (.MapV k t xs d) (.MapV k t ys d')
  /-- values of a refinement type: related at the type it refines -/
  | refine {x : Id} {T : Ty} {p : Expr} {a b : Value} (h : TR O P T a b) :
      TR O P (.RefinementType x T p) a b
  /-- values of a first-order type with the same normal form up to order: sets and maps that list
  their elements in another order -/
  | perm {T : Ty} {a b : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
      (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
      (h : canonP a = canonP b) : TR O P T a b
  /-- maps of first-order keys whose entries of each class of keys are related, in the same order:
  maps that list the entries of different classes in another order -/
  | mapS {K V k t : Ty} {xs ys : List MapEntry} {d d' : Value}
      (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
      (h : ∀ κ, TRM O P K V (clsE κ xs) (clsE κ ys)) (hd : TR O P V d d') :
      TR O P (.MapType K V) (.MapV k t xs d) (.MapV k t ys d')
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding}
      (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TR O P (erase T) a a')
      (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck →
        lookup_var vs2 x = .Stuck) (hag : TyAgree σ tys) :
      TR O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
        (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2))

/-- Lists of values related at their types, position by position. -/
inductive TRL (O : Oracle) (P : Program) : List Ty → List Value → List Value → Prop where
  | nil : TRL O P [] [] []
  | cons {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : TR O P T a b)
      (t : TRL O P Ts as bs) : TRL O P (T :: Ts) (a :: as) (b :: bs)

/-- Elements of sets related at the type `T`, position by position. -/
inductive TRE (O : Oracle) (P : Program) : Ty → List Value → List Value → Prop where
  | nil {T : Ty} : TRE O P T [] []
  | cons {T : Ty} {a b : Value} {as bs : List Value} (h : TR O P T a b) (t : TRE O P T as bs) :
      TRE O P T (a :: as) (b :: bs)

/-- Entries of bags related at the type `T`, with the same multiplicities. -/
inductive TRB (O : Oracle) (P : Program) : Ty → List BagEntry → List BagEntry → Prop where
  | nil {T : Ty} : TRB O P T [] []
  | cons {T : Ty} {a b : Value} {k : Int} {as bs : List BagEntry} (h : TR O P T a b)
      (t : TRB O P T as bs) : TRB O P T (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- Entries of maps whose keys are related at `K` and values at `V`. -/
inductive TRM (O : Oracle) (P : Program) : Ty → Ty → List MapEntry → List MapEntry → Prop where
  | nil {K V : Ty} : TRM O P K V [] []
  | cons {K V : Ty} {a b c d : Value} {as bs : List MapEntry} (h : TR O P K a b)
      (hv : TR O P V c d) (t : TRM O P K V as bs) :
      TRM O P K V (.MapEntry a c :: as) (.MapEntry b d :: bs)
end

/-- Environments whose variables of `Γ` have related values. -/
def TEnv (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  (∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x ≠ .Stuck) ∧
  (∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x = .Ok a' →
    TR O P (erase T) a a') ∧
  (∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck → lookup_var vs2 x = .Stuck)

/-- Type-checked bodies in environments of `TEnv` have related values with the fuel `n`. -/
def TvH (O : Oracle) (P : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnv O P Γ vs1 vs2 →
    TyAgree σ tys →
    ER (TR O P (erase T)) (eval O P true n (.Env tys vs1) e) (fun m => eval O P true m (.Env tys vs2) e)

section
variable {O : Oracle} {P : Program}

theorem tenv_nil (vs1 vs2 : List Binding) : TEnv O P [] vs1 vs2 :=
  ⟨fun x T a h => by simp [ibVarTy] at h, fun x T a a' h => by simp [ibVarTy] at h,
    fun x T h => by simp [ibVarTy] at h⟩

theorem tenv_cons {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2)
    (y : Id) {T : Ty} {a b : Value} (hab : TR O P (erase T) a b) :
    TEnv O P ((y, T) :: Γ) (.Binding y a :: vs1) (.Binding y b :: vs2) := by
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

theorem TRL.length : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    xs.length = Ts.length ∧ ys.length = Ts.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ t => by simp [(TRL.length t).1, (TRL.length t).2]

/-- Related arguments bound to parameters of their types keep `TEnv`. -/
theorem tenv_bind {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2) :
    ∀ {ids : List Id} {Ts : List Ty} {xs ys : List Value} {bs : List Binding},
      TRL O P (erase_all Ts) xs ys → bind_all ids xs = .Ok bs →
      ∃ bs', bind_all ids ys = .Ok bs' ∧
        TEnv O P (ids.zip Ts ++ Γ) (append_env bs vs1) (append_env bs' vs2)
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

mutual
/-- The typed relation is in the logical relation at every level. -/
theorem tr_trk : ∀ {T : Ty} {a b : Value}, TR O P T a b → ∀ d, TRk O P d T a b
  | _, _, _, .base h, d => by rw [trk_def]; exact .base h
  | _, _, _, .tuple h, d => by rw [trk_def]; exact .tuple (trl_trk h d)
  | _, _, _, .adt hF h heq _, d => by rw [trk_def]; exact .adt hF (trl_trk h d) heq
  | _, _, _, .fo hlev _ _ _ _ hf hg, d => by rw [trk_def]; exact .fo (hlev d) hf hg
  | _, _, _, .perm hT ha hb h, d => by rw [trk_def]; exact .perm hT ha hb h
  | _, _, _, .prop Γ hfv hdom hval hstk, d => by
    rw [trk_def]
    exact .prop Γ hfv hdom (fun x T a a' h1 h2 h3 => by
      have := tr_trk (hval x T a a' h1 h2 h3) d; rwa [trk_def] at this) hstk
  | _, _, _, .set h, d => by rw [trk_def]; exact .set (tre_trk h d)
  | _, _, _, .bag h, d => by rw [trk_def]; exact .bag (trb_trk h d)
  | _, _, _, .refine h, d => by
    rw [trk_def]
    have := tr_trk h d; rw [trk_def] at this; exact .refine this
  | _, _, _, .map h hd, d => by
    rw [trk_def]; exact .map (trm_trk h d) (by have := tr_trk hd d; rwa [trk_def] at this)
  | _, _, _, .mapS hK h hd, d => by
    rw [trk_def]
    exact .mapS hK (fun κ => trm_trk (h κ) d) (by have := tr_trk hd d; rwa [trk_def] at this)
  | _, _, _, .clo GT hGT σ Γ hb hdom hval hstk hag, d => by
    rw [trk_def]
    exact .clo GT hGT σ Γ hb hdom (fun x T a a' h1 h2 h3 => by
      have := tr_trk (hval x T a a' h1 h2 h3) d; rwa [trk_def] at this) hstk hag

theorem trl_trk : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys → ∀ d,
    TRLg O P (Rk O P d) d Ts xs ys
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h t, d => .cons (by have := tr_trk h d; rwa [trk_def] at this) (trl_trk t d)

theorem tre_trk : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys → ∀ d,
    TREg O P (Rk O P d) d T xs ys
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h t, d => .cons (by have := tr_trk h d; rwa [trk_def] at this) (tre_trk t d)

theorem trb_trk : ∀ {T : Ty} {xs ys : List BagEntry}, TRB O P T xs ys → ∀ d,
    TRBg O P (Rk O P d) d T xs ys
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h t, d => .cons (by have := tr_trk h d; rwa [trk_def] at this) (trb_trk t d)

theorem trm_trk : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys → ∀ d,
    TRMg O P (Rk O P d) d K V xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h hv t, d =>
    .cons (by have := tr_trk h d; rwa [trk_def] at this)
      (by have := tr_trk hv d; rwa [trk_def] at this) (trm_trk t d)
end

/-- Related lists of values are related at every level. -/
theorem trl_relL : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys → ∀ j,
    RelL (TRk O P j) Ts xs ys
  | _, _, _, .nil, _ => trivial
  | _, _, _, .cons h t, j => ⟨tr_trk h j, trl_relL t j⟩

/-! ## Types whose related values are the same -/

theorem lookup_ctor_mem' : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: rest, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_ctor_mem' h)

mutual
/-- `eqTy` is kept by substituting `eqTy` types for the type parameters it takes as such. -/
theorem eqTy_tsubst {ss : List ADTSort} {E V : List Id} {σ : Id → Option Ty}
    (hσ : ∀ x ∈ V, ∃ u, σ x = some u ∧ eqTy ss E [] u = true) :
    ∀ T, eqTy ss E V T = true → eqTy ss E [] (Inox.Local.tsubst σ T) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [Inox.Local.tsubst, eqTy]
  | .PropType, h => by simp [eqTy] at h
  | .TypeParameter x, h => by
    simp only [eqTy, decide_eq_true_eq] at h
    obtain ⟨u, hu, hu'⟩ := hσ x h
    simp only [Inox.Local.tsubst, hu]; exact hu'
  | .TupleType Ts, h => by
    simp only [eqTy] at h; simp only [Inox.Local.tsubst, eqTy]; exact eqTys_tsubsts hσ Ts h
  | .BagType T, h => by
    simp only [eqTy] at h; simp only [Inox.Local.tsubst, eqTy]; exact eqTy_tsubst hσ T h
  | .SetType _, h | .MapType _ _, h => by simp [eqTy] at h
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

theorem eqTys_tsubsts {ss : List ADTSort} {E V : List Id} {σ : Id → Option Ty}
    (hσ : ∀ x ∈ V, ∃ u, σ x = some u ∧ eqTy ss E [] u = true) :
    ∀ Ts, eqTys ss E V Ts = true → eqTys ss E [] (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [eqTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, eqTys, Bool.and_eq_true]
    exact ⟨eqTy_tsubst hσ T h.1, eqTys_tsubsts hσ Ts h.2⟩
end

theorem eqTys_map_tsubst {ss : List ADTSort} {E V : List Id} {σ : Id → Option Ty}
    (hσ : ∀ x ∈ V, ∃ u, σ x = some u ∧ eqTy ss E [] u = true) :
    ∀ Ts : List Ty, Ts.all (eqTy ss E V) = true →
      eqTys ss E [] (Ts.map (Inox.Local.tsubst σ)) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, eqTys, Bool.and_eq_true]
    exact ⟨eqTy_tsubst hσ T h.1, eqTys_map_tsubst hσ Ts h.2⟩

mutual
theorem eqTy_erase {ss : List ADTSort} {E V : List Id} : ∀ {T : Ty}, eqTy ss E V T = true →
    eqTy ss E V (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [eqTy, erase] at h ⊢; exact eqTys_erase h
  | .BagType T, h => by simp only [eqTy, erase] at h ⊢; exact eqTy_erase h
  | .SetType _, h | .MapType _ _, h => by simp [eqTy] at h
  | .ADTType s tps, h => by
    simp only [eqTy, erase, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | ⟨⟨hE, ha⟩, ht⟩
    · exact .inl h
    · refine .inr ⟨⟨hE, ?_⟩, eqTys_erase ht⟩
      simpa [sortArity, eraseAll_length] using ha
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [eqTy] at h
theorem eqTys_erase {ss : List ADTSort} {E V : List Id} : ∀ {Ts : List Ty},
    eqTys ss E V Ts = true → eqTys ss E V (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [eqTys, erase_all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨eqTy_erase h.1, eqTys_erase h.2⟩
end

theorem eqTys_map_esubst {ss : List ADTSort} {E V : List Id} {σ : Id → Option Ty}
    (hσ : ∀ x ∈ V, ∃ u, σ x = some u ∧ eqTy ss E [] u = true) :
    ∀ Ts : List Ty, Ts.all (eqTy ss E V) = true →
      eqTys ss E [] (Ts.map (esubst σ)) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, eqTys, Bool.and_eq_true, esubst]
    exact ⟨eqTy_tsubst hσ _ (eqTy_erase h.1), eqTys_map_esubst hσ Ts h.2⟩

theorem lookup_zip_eqTy {ss : List ADTSort} {E : List Id} :
    ∀ {tparams : List Id} {tps : List Ty} {x : Id}, x ∈ tparams →
      tparams.length ≤ tps.length → eqTys ss E [] tps = true →
      ∃ u, (tparams.zip tps).lookup x = some u ∧ eqTy ss E [] u = true
  | [], _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | y :: ys, u :: us, x, hx, hl, ht => by
    simp only [eqTys, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup]
    by_cases hxy : x = y
    · subst hxy; simp only [beq_self_eq_true]; exact ⟨u, rfl, ht.1⟩
    · have hb : (x == y) = false := by simp [hxy]
      rw [hb]
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxy
        · exact h
      exact lookup_zip_eqTy hx' (by simp at hl; omega) ht.2

theorem eqSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ eqSorts cs ss) :
    sortFieldsEq cs ss (eqSorts cs ss) s = true := by
  unfold eqSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

/-- The fields of a constructor of a sort of `eqSorts`, at `eqTy` type arguments, are of `eqTy`
types. -/
theorem ctorTys_eqTys {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {c : Id}
    {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs) (hs : s ∈ eqSorts cs ss)
    (ha : sortArity ss s tps = true) (ht : eqTys ss (eqSorts cs ss) [] tps = true) :
    eqTys ss (eqSorts cs ss) [] Fs = true := by
  have hok := eqSorts_ok hs
  match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fs), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hk, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [sortFieldsEq, hsr, List.all_eq_true] at hok
      have := hok _ (lookup_ctor_mem' hk)
      simp only [beq_iff_eq] at hss
      simp only [hss, bne_self_eq_false, Bool.false_or] at this
      simp only [sortArity, hsr, decide_eq_true_eq] at ha
      exact eqTys_map_esubst (fun x hx => lookup_zip_eqTy hx ha ht) _ this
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
      simp only [beq_iff_eq] at hss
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

/-- Values of types that are both `eqTy` and first-order hold no sets or maps, so they are their
own normal form up to order. -/
theorem canonP_id {cs : List Constructor} {ss : List ADTSort} : ∀ (s : Nat) (T : Ty) (v : Value),
    sizeOf v < s → eqTy ss (eqSorts cs ss) [] T = true → foTy ss (foSorts cs ss) T = true →
    valTy cs ss T v = true → canonP v = v := by
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs : List Value), (∀ x ∈ xs, sizeOf x < s) →
        eqTys ss (eqSorts cs ss) [] Ts = true → foTys ss (foSorts cs ss) Ts = true →
        valTys cs ss Ts xs = true → canonPs xs = xs := by
      intro Ts
      induction Ts with
      | nil => intro xs _ _ _ h; cases xs <;> simp_all [valTys, canonPs]
      | cons U Us ihs =>
        intro xs hsz hE hF hv
        cases xs with
        | nil => simp [valTys] at hv
        | cons x xs =>
          simp only [eqTys, foTys, valTys, Bool.and_eq_true] at hE hF hv
          simp only [canonPs]
          rw [ih U x (hsz x List.mem_cons_self) hE.1 hF.1 hv.1,
            ihs xs (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hE.2 hF.2 hv.2]
    intro T v hs hE hF hv
    cases T
    case TupleType Ts =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
      rename_i xs
      simp only [eqTy] at hE; simp only [foTy] at hF
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [canonP]
      rw [hl Ts xs (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hE hF hv]
    case ADTType sn tps =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
      rename_i c t xs
      split at hv
      · rename_i Fs hFs
        have hF' := hF
        simp only [foTy, Bool.and_eq_true, Bool.not_eq_true'] at hF'
        simp only [eqTy, hF'.1.1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hE
        simp only [Value.ADTV.sizeOf_spec] at hs
        simp only [canonP]
        simp only [Bool.and_eq_true] at hv
        rw [hl _ xs (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (eqTys_erase (ctorTys_eqTys hFs hE.1.1 hE.1.2 hE.2)) (ctorTys_foTys hFs hF) hv.2]
      · simp at hv
    all_goals first
      | (simp [eqTy] at hE; done)
      | (cases v <;> simp_all [valTy, baseV, canonP])

mutual
/-- At the types of `eqTy`, related values are the same. -/
theorem tr_eq : ∀ {T : Ty} {a b : Value}, TR O P T a b → eqTy (pSs P) (eqSorts (pCs P) (pSs P)) [] T = true → b = a
  | _, _, _, .base _, _ => rfl
  | _, _, _, .tuple h, hT => by
    simp only [eqTy] at hT
    rw [trl_eq h hT]
  | _, _, _, .adt hF h heq _, hT => by
    simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT
    rcases hT with hT | ⟨⟨hE, ha⟩, ht⟩
    · rw [heq hT]
    · rw [trl_eq h (eqTys_erase (ctorTys_eqTys hF hE ha ht))]
  | _, _, _, .bag h, hT => by
    simp only [eqTy] at hT
    rw [trb_eq h hT]
  | _, _, _, .set _, hT | _, _, _, .map _ _, hT => by simp [eqTy] at hT
  | _, _, _, .fo .., hT | _, _, _, .clo .., hT => by simp [eqTy] at hT
  | _, _, _, .prop .., hT => by simp [eqTy] at hT
  | _, _, _, .refine _, hT => by simp [eqTy] at hT
  | _, _, _, .perm hF ha hb h, hT => by
    rw [← canonP_id _ _ _ (Nat.lt_succ_self _) hT hF ha, ← canonP_id _ _ _ (Nat.lt_succ_self _) hT hF hb,
      h]

theorem trl_eq : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    eqTys (pSs P) (eqSorts (pCs P) (pSs P)) [] Ts = true → ys = xs
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by
    simp only [eqTys, Bool.and_eq_true] at hT
    rw [tr_eq h hT.1, trl_eq t hT.2]

theorem trb_eq : ∀ {T : Ty} {xs ys : List BagEntry}, TRB O P T xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P)) [] T = true → ys = xs
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by rw [tr_eq h hT, trb_eq t hT]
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
theorem tr_valTy : ∀ {T : Ty} {a b : Value}, TR O P T a b → valTy (pCs P) (pSs P) T a = true
  | T, _, _, .base h => by cases T <;> simp_all [valTy, baseV]
  | _, _, _, .tuple h => by simp only [valTy]; exact trl_valTys h
  | _, _, _, @TR.adt _ _ s tps c t _ _ _ hF h _ hta => by
    simp only [valTy, hF, Bool.and_eq_true]
    exact ⟨by simp [hta], trl_valTys h⟩
  | _, _, _, .set h => by simp only [valTy]; exact tre_valAll h
  | _, _, _, .bag h => by simp only [valTy]; exact trb_valBag h
  | _, _, _, .map h hd => by simp only [valTy, Bool.and_eq_true]; exact ⟨trm_valMap h, tr_valTy hd⟩
  | _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, rfl⟩ := hf; simp [valTy]
  | _, _, _, .clo .. => by simp [valTy]
  | _, _, _, .prop .. => by simp [valTy]
  | _, _, _, .refine h => by simp only [valTy]; exact tr_valTy h
  | _, _, _, .perm _ ha _ _ => ha
  | _, _, _, .mapS _ h hd => by
    simp only [valTy, Bool.and_eq_true]; exact ⟨valMap_cls fun κ => trm_valMap (h κ), tr_valTy hd⟩

theorem trl_valTys : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    valTys (pCs P) (pSs P) Ts xs = true
  | _, _, _, .nil => by simp [valTys]
  | _, _, _, .cons h t => by simp only [valTys, Bool.and_eq_true]; exact ⟨tr_valTy h, trl_valTys t⟩

theorem tre_valAll : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys →
    valAll (pCs P) (pSs P) T xs = true
  | _, _, _, .nil => by simp [valAll]
  | _, _, _, .cons h t => by simp only [valAll, Bool.and_eq_true]; exact ⟨tr_valTy h, tre_valAll t⟩

theorem trb_valBag : ∀ {T : Ty} {xs ys : List BagEntry}, TRB O P T xs ys →
    valBag (pCs P) (pSs P) T xs = true
  | _, _, _, .nil => by simp [valBag]
  | _, _, _, .cons h t => by simp only [valBag, Bool.and_eq_true]; exact ⟨tr_valTy h, trb_valBag t⟩

theorem trm_valMap : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    valMap (pCs P) (pSs P) K V xs = true
  | _, _, _, _, .nil => by simp [valMap]
  | _, _, _, _, .cons h hv t => by
    simp only [valMap, Bool.and_eq_true]; exact ⟨⟨tr_valTy h, tr_valTy hv⟩, trm_valMap t⟩
end

mutual
/-- Related values are values of their type, on the right too. -/
theorem tr_valTy_r : ∀ {T : Ty} {a b : Value}, TR O P T a b → valTy (pCs P) (pSs P) T b = true
  | T, _, _, .base h => by cases T <;> simp_all [valTy, baseV]
  | _, _, _, .tuple h => by simp only [valTy]; exact trl_valTys_r h
  | _, _, _, .adt hF h _ hta => by
    simp only [valTy, hF, Bool.and_eq_true]
    exact ⟨by simp [hta], trl_valTys_r h⟩
  | _, _, _, .set h => by simp only [valTy]; exact tre_valAll_r h
  | _, _, _, .bag h => by simp only [valTy]; exact trb_valBag_r h
  | _, _, _, .map h hd => by simp only [valTy, Bool.and_eq_true]; exact ⟨trm_valMap_r h, tr_valTy_r hd⟩
  | _, _, _, .fo _ _ _ _ _ _ hg => by obtain ⟨_, _, _, rfl⟩ := hg; simp [valTy]
  | _, _, _, .clo .. => by simp [valTy]
  | _, _, _, .prop .. => by simp [valTy]
  | _, _, _, .refine h => by simp only [valTy]; exact tr_valTy_r h
  | _, _, _, .perm _ _ hb _ => hb
  | _, _, _, .mapS _ h hd => by
    simp only [valTy, Bool.and_eq_true]; exact ⟨valMap_cls fun κ => trm_valMap_r (h κ), tr_valTy_r hd⟩

theorem trl_valTys_r : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    valTys (pCs P) (pSs P) Ts ys = true
  | _, _, _, .nil => by simp [valTys]
  | _, _, _, .cons h t => by simp only [valTys, Bool.and_eq_true]; exact ⟨tr_valTy_r h, trl_valTys_r t⟩

theorem tre_valAll_r : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys →
    valAll (pCs P) (pSs P) T ys = true
  | _, _, _, .nil => by simp [valAll]
  | _, _, _, .cons h t => by simp only [valAll, Bool.and_eq_true]; exact ⟨tr_valTy_r h, tre_valAll_r t⟩

theorem trb_valBag_r : ∀ {T : Ty} {xs ys : List BagEntry}, TRB O P T xs ys →
    valBag (pCs P) (pSs P) T ys = true
  | _, _, _, .nil => by simp [valBag]
  | _, _, _, .cons h t => by simp only [valBag, Bool.and_eq_true]; exact ⟨tr_valTy_r h, trb_valBag_r t⟩

theorem trm_valMap_r : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    valMap (pCs P) (pSs P) K V ys = true
  | _, _, _, _, .nil => by simp [valMap]
  | _, _, _, _, .cons h hv t => by
    simp only [valMap, Bool.and_eq_true]; exact ⟨⟨tr_valTy_r h, tr_valTy_r hv⟩, trm_valMap_r t⟩
end


/-- At the scalar types, related values are the same. -/
theorem tr_base_eq {T : Ty} {a b : Value} (h : TR O P T a b)
    (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType) : b = a :=
  tr_eq h (by rcases hT with rfl | rfl | rfl <;> rfl)

theorem ibv_baseV {T : Ty} {v : Value} (h : IBV T v) : baseV T v = true := by
  cases T <;> cases v <;> simp_all [IBV, baseV]

end

theorem trl_nth : ∀ {Ts : List Ty} {xs ys : List Value} {i : Int} {T : Ty} {v : Value},
    TRL O P Ts xs ys → 1 ≤ i → Ts[(i - 1).toNat]? = some T → nth xs i = .Ok v →
    ∃ w, nth ys i = .Ok w ∧ TR O P T v w
  | _, _, _, _, _, _, .nil, _, _, h => by simp [nth] at h
  | U :: Us, a :: as, b :: bs, i, T, v, .cons hab t, hi, hT, h => by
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

section
variable {O : Oracle} {P : Program} {n : Int} (hpred : 0 < n → TvH O P (n - 1))
include hpred

/-- Related function values applied to related arguments. -/
theorem tr_apply {Ts : List Ty} {U : Ty} {f g : Value} (hfg : TR O P (.FunctionType Ts U) f g)
    {xs ys : List Value} (hxy : TRL O P Ts xs ys) :
    ER (TR O P U) (apply O P true n f xs) (fun m => apply O P true m g ys) := by
  intro r hr
  cases hfg with
  | base h => simp [baseV] at h
  | fo _ res bnd hrel hev _ _ =>
    exact ⟨_, _, hrel n xs ys r (trl_relL hxy) hr, hev n xs ys r (trl_relL hxy) hr⟩
  | perm hT _ _ _ => simp [foTy] at hT
  | clo GT hGT σ Γ hb hdom hval hstk hag =>
    rw [apply] at hr
    split at hr
    · cases hr
    · rename_i hn
      split at hr
      · rename_i bs hbs
        obtain ⟨bs', hbs', hE⟩ := tenv_bind (Ts := erase_all _) ⟨hdom, hval, hstk⟩
          (by rwa [erase_all_erase_all]) hbs
        obtain ⟨N, r', hrr, hN⟩ := hpred (by omega) GT hGT σ _ _ _ _ _ _ hb hE hag r hr
        refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
        dsimp only
        rw [apply, dite_eq_right (by omega), hbs']
        exact hN (m - 1) (by omega)
      · cases hr
      · cases hr

/-- A call of an instance of `GT` on related arguments. -/
theorem tr_call {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}
    (hxy : TRL O P (erase_all Ts) xs ys)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) :
    ER (TR O P (erase U)) (call O P true n g tps0 tenv xs) (fun m => call O P true m g tps0 tenv ys) := by
  intro r hr
  unfold findInst at hg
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
            obtain ⟨-, hok⟩ := hGT q hmem nm tparams params _ _ body (by rw [hq1]; exact hfd)
            rw [hqe] at hok
            obtain ⟨bs', hbs', hE⟩ := tenv_bind (tenv_nil (O := O) (P := .Program fs cs ss is eq x)
              [] []) hxy hbs
            simp only [append_env_nil, List.append_nil] at hE
            obtain ⟨N, r', hrr, hN⟩ := hpred (by omega) GT hGT _ _ _ (erase U) _ _ _ hok hE
              (tyAgree_zip_erase (by rw [hq2]; exact hag tparams)) r hr
            rw [erase_erase] at hrr
            refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
            dsimp only
            rw [call, dite_eq_right (by omega)]
            simp only [hfd, hbs']
            exact hN (m - 1) (by omega)
          · cases hr
          · cases hr
      · cases hr
      · cases hr

end

end Inox.Joined
