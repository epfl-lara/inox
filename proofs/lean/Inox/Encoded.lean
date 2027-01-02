/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InProgram
public import Inox.EncTypes
public import Inox.TypingClass
public import Inox.Typing
public import Inox.BagTyping
public import Inox.SetOps
public import Inox.MapKeysEq
public import Inox.SetTyping
public import Inox.FSound
public import Inox.FLocal
public import Inox.FEquivalent
public import Inox.ErasedEval
public import Inox.CallPred
public import Inox.PrimOp
public import Inox.BagDrop
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# What the encoder of bags makes of a program

`Inox/Bags.lean` is about the datatype of the encoder. This module is about programs: the
values of the input relate to those of the encoded program by their kinds (`Rel`), an
expression relates to what the encoder makes of it (`Encodes`), and where an expression of the
input evaluates to a value, its encoded expression evaluates, with enough fuel, to a value
that relates to it (`encodes_eval`), in an encoded program whose functions are what the encoder
makes of those of the input (`Progs`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps

/-- The kinds of values: elements of bags, integers, booleans, bags of elements, values of a sort of the program, tuples, functions, from the
kinds of their arguments to the kind of their result, sets, which the encoders keep, and
the other primitive values, such as reals and bitvectors, which the encoders keep too. A sort
with several type parameters has the kinds of its type arguments (`app`), which its fields
refer to by their position (`param`). Maps, which the encoders keep, have the kinds of their
keys and of their values. -/
inductive Kind where
  /-- The values of the type of elements `i`. An input has a type of elements for each type of bags,
  and these may themselves hold bags of other elements. -/
  | elem (i : Nat)
  | int
  | bool
  /-- The bags of elements `i`. -/
  | bag (i : Nat)
  | adt (s : Id)
  | tuple (ks : List Kind)
  | fn (ks : List Kind) (k : Kind)
  | set (k : Kind)
  | prim (c : Inox.Prim.PrimC)
  | app (s : Id) (ks : List Kind)
  | param (i : Nat)
  | map (k v : Kind)
  /-- The values of another type parameter than that of the elements. -/
  | other (a : Id)
  /-- The propositions. -/
  | prop

mutual
/-- Whether two kinds are the same. -/
def kindEq : Kind → Kind → Bool
  | .elem i, .elem j => i == j
  | .int, .int => true
  | .bool, .bool => true
  | .bag i, .bag j => i == j
  | .adt s, .adt t => s == t
  | .tuple ks, .tuple ls => kindsEq ks ls
  | .fn ks k, .fn ls l => kindsEq ks ls && kindEq k l
  | .set k, .set l => kindEq k l
  | .prim c, .prim d => decide (c = d)
  | .app s ks, .app t ls => s == t && kindsEq ks ls
  | .param i, .param j => i == j
  | .map k v, .map l w => kindEq k l && kindEq v w
  | .other a, .other b => a == b
  | .prop, .prop => true
  | _, _ => false
def kindsEq : List Kind → List Kind → Bool
  | [], [] => true
  | k :: ks, l :: ls => kindEq k l && kindsEq ks ls
  | _, _ => false
end

mutual
theorem kindEq_eq : ∀ {a b : Kind}, kindEq a b = true → a = b
  | .int, b, h | .bool, b, h | .prop, b, h => by
    cases b <;> simp [kindEq] at h ⊢
  | .adt s, b, h | .param s, b, h | .other s, b, h | .prim s, b, h | .elem s, b, h
  | .bag s, b, h => by
    cases b <;> simp_all [kindEq]
  | .tuple ks, b, h => by
    cases b <;> simp [kindEq] at h ⊢
    exact kindsEq_eq h
  | .fn ks k, b, h => by
    cases b <;> simp [kindEq] at h ⊢
    exact ⟨kindsEq_eq h.1, kindEq_eq h.2⟩
  | .set k, b, h => by
    cases b <;> simp [kindEq] at h ⊢
    exact kindEq_eq h
  | .app s ks, b, h => by
    cases b <;> simp [kindEq] at h ⊢
    exact ⟨h.1, kindsEq_eq h.2⟩
  | .map k v, b, h => by
    cases b <;> simp [kindEq] at h ⊢
    exact ⟨kindEq_eq h.1, kindEq_eq h.2⟩
theorem kindsEq_eq : ∀ {a b : List Kind}, kindsEq a b = true → a = b
  | [], [], _ => rfl
  | k :: ks, l :: ls, h => by
    simp only [kindsEq, Bool.and_eq_true] at h
    rw [kindEq_eq h.1, kindsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [kindsEq] at h
end

mutual
/-- The kind `k` where the type arguments of a sort have the kinds `ks`. -/
def substKind (ks : List Kind) : Kind → Kind
  | .param i => (ks[i]?).getD .int
  | .tuple ls => .tuple (substKinds ks ls)
  | .fn ls l => .fn (substKinds ks ls) (substKind ks l)
  | .set l => .set (substKind ks l)
  | .app s ls => .app s (substKinds ks ls)
  | .map k v => .map (substKind ks k) (substKind ks v)
  | k => k
def substKinds (ks : List Kind) : List Kind → List Kind
  | [] => []
  | k :: ls => substKind ks k :: substKinds ks ls
end

/-- The fields `fs` where the type arguments of their sort have the kinds `ks`. -/
def substFields (ks : List Kind) (fs : List (Id × Kind)) : List (Id × Kind) :=
  fs.map fun f => (f.1, substKind ks f.2)

/-- The kind of the values of a kind of the operators on primitive values. -/
def primKind : Inox.Prim.PrimK → Kind
  | .int => .int
  | .bool => .bool
  | .prim c => .prim c

/-- The signature of a program: the sort of each constructor with the names and the kinds of
its fields, the kinds of the parameters and of the result of each function where its type parameters
stand for the types of the elements `is`, and the sorts whose values are typed alike in both
programs. -/
structure Sig where
  ctors : Id → Option (Id × List (Id × Kind))
  funs : Id → List Nat → Option (List Kind × Kind)
  unint : Id → List Nat → Option (List Kind × Kind)
  /-- The constructors of the sorts with type parameters, whose fields have the kinds `.param i`
  of these. -/
  pctors : Id → Option (Id × List (Id × Kind))
  /-- The function that the encoder of merges of maps calls, and the uninterpreted function
  that its body calls. -/
  merge : Option (Id × Id)
  /-- The type arguments, given the types of the elements, at which the program interprets the
  uninterpreted function of merges as the merge: those that the merges of maps resolve to. -/
  mergeTys : (Nat → Ty) → List Ty → Prop := fun _ _ => True
  /-- The uninterpreted function that drops the keys of multiplicity 0 from the encodings of bags, at the encodings
  of the types of elements of `dropTys`, where the encoded program interprets it (`Base.drop`). -/
  drop : Option Id := none
  dropTys : Ty → Bool := fun _ => false
  /-- The functions with type parameters called at other types than the elements: at each of
  these type arguments, the type of the elements in their bodies and the kinds of their
  parameters and of their bodies. -/
  funsAt : Id → List Ty → Option (List Kind × Kind)
  flat : Id → List Nat → Bool
  sorts : Sorts
  /-- The kind of the elements of bags `i`: `elem i`, or that of the values of their type. -/
  elemKind : Nat → Kind
  /-- The kind of the type parameters of sorts. -/
  paramKind : Kind
  /-- The types of elements whose values the encoder keeps: they hold no bags. -/
  flatElem : Nat → Bool
  /-- The elements whose values have no functions in them: those that bags hold, that are compared and
  that quantifiers range over. The others, such as those of type parameters at function types, are only
  passed around. -/
  foElem : Nat → Bool := fun _ => true
  /-- The types of elements that quantifiers may range over. -/
  quant : Nat → Bool
  /-- Whether the bodies of lambdas have no operations of bags. An application is then of a function
  that needs no more fuel in the encoded program. -/
  flatFns : Bool := false
  /-- Whether the bodies of lambdas have values in the input where their encodings do: the encoder
  drops no element of theirs that may have no value, and they have no assumptions of propositions,
  unless `asms`. -/
  totalFns : Bool := false
  /-- Whether bodies may have assumptions of propositions and still have values in the input where
  their encodings do. They then do so only with answers that say of enough assumptions in the input
  that they hold. -/
  asms : Bool := false
  /-- Whether quantifiers skip the instances that get stuck, as they do where functions may be partial
  (`partialFns`). An instance of the encoded quantifier then has to get stuck where that of the input
  does, so the bodies of quantifiers are encoded with the converse. -/
  skips : Bool := false
  /-- The functions whose bodies are so, as `flat` and `funsAt` name them. -/
  total : Id → List Nat → Bool := fun _ _ => false
  totalAt : Id → List Ty → Bool := fun _ _ => false
  /-- The kinds of the arguments of the functions that the input compares. -/
  cmpArgs : List Kind → Bool := fun _ => false
  /-- What the kinds of the parameters of lambdas are to their types, given the types of the elements:
  asked of the lambdas of functions with type parameters, whose instances may be compared. -/
  lamTys : (Nat → Ty → Prop) → List Ty → List Kind → Prop := fun _ _ _ => True
  /-- What is known of the types of the elements. -/
  elemTys : (Nat → Ty) → Prop := fun _ => True
  /-- The types of the keys of maps of each kind, given the types of the elements: the base counts the
  key types of a kind alike, and as infinite or no fewer than the distinct keys of the kind
  (`BaseCore.keyMaps`), so that the maps of each kind compare with an equivalence. -/
  keyTy : (Nat → Ty → Prop) → Kind → Ty → Prop := fun _ _ _ => True
  /-- The functions that the predicates of refined types of quantified parameters may call,
  with their parameters and bodies, which are the same in both programs. -/
  calls : Inox.CallPred.Calls := fun _ => none
  /-- The invariants of the sorts. Those of the sorts of `sorts` are functions of `calls`. -/
  invs : Id → Option Id := fun _ => none
  /-- The predicates that refine the types of quantified parameters on values that hold bags, given the
  types of the elements, the variables before the value that the predicate may mention with their kinds
  (none, or the components before it of a dependent tuple), the kind of the value and its variable: that
  of the input and what the encoder makes of it. -/
  refine : (Nat → Ty → Prop) → List (Id × Kind) → Kind → Id → Expr → Expr → Prop :=
    fun _ _ _ _ _ _ => False
  /-- The types of quantified parameters, given the types of the elements, the variables before the value
  that the types may mention with their kinds, and the kind of the values, with what the encoder makes of
  them, whose typing need not be determined in the input, such as those of functions. The truth of a
  quantifier over them gives that of its encoding, but not the converse. -/
  oneWay : (Nat → Ty → Prop) → List (Id × Kind) → Kind → Ty → Ty → Prop := fun _ _ _ _ _ => False
  /-- The equalities of the sorts of `ctors`, such as those of quotients: the function that compares
  their values in both programs. -/
  eqs : Id → Option Id := fun _ => none
  /-- The functions with type parameters that `Encodes.callPoly` may call at type arguments whose
  erasures, but not themselves, are of elements: their calls give equivalent values at type
  arguments and at their erasures (`Base.erasedFns`). -/
  erased : Id → Bool := fun _ => false

mutual
/-- Whether a kind has neither functions nor propositions in it, given the sorts `A` that have none
but in values of their type arguments. -/
def foKind (A : Id → Bool) : Kind → Bool
  | .fn _ _ | .prop => false
  | .app s ks => A s && foKinds A ks
  | .tuple ks => foKinds A ks
  | .adt s => A s
  | .set k => foKind A k
  | .map k v => foKind A k && foKind A v
  | _ => true
def foKinds (A : Id → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => foKind A k && foKinds A ks
end

mutual
/-- Whether the elements and the elements of bags in a kind are all of `F`. -/
def elemsFo (F : Nat → Bool) : Kind → Bool
  | .elem i | .bag i => F i
  | .app _ ks | .tuple ks => elemsFos F ks
  | .fn ks k => elemsFos F ks && elemsFo F k
  | .set k => elemsFo F k
  | .map k v => elemsFo F k && elemsFo F v
  | _ => true
def elemsFos (F : Nat → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => elemsFo F k && elemsFos F ks
end

mutual
/-- Whether a kind has no bags in it, given the elements `F` that have none and the sorts `B` that
have none but in values of their type arguments: the equality of its values needs no more fuel in the
encoded program. -/
def nbKind (F : Nat → Bool) (B : Id → Bool) : Kind → Bool
  | .bag _ => false
  | .app s ks => B s && nbKinds F B ks
  | .elem i => F i
  | .tuple ks => nbKinds F B ks
  | .adt s => B s
  | .set k => nbKind F B k
  | .map k v => nbKind F B k && nbKind F B v
  | _ => true
def nbKinds (F : Nat → Bool) (B : Id → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => nbKind F B k && nbKinds F B ks
end

/-- The sorts `B` have no bags in them: no constructor of theirs has a bag in its fields. -/
def Sig.nb (S : Sig) (B : Id → Bool) : Prop :=
  (∀ c s fs, S.ctors c = some (s, fs) → B s = true →
    nbKinds S.flatElem B (fs.map Prod.snd) = true) ∧
  ∀ c s fs, S.pctors c = some (s, fs) → B s = true → nbKinds S.flatElem B (fs.map Prod.snd) = true

/-- The sorts `A` have no functions in them: no constructor of theirs has a function in its
fields. -/
def Sig.fo (S : Sig) (A : Id → Bool) : Prop :=
  (∀ c s fs, S.ctors c = some (s, fs) → A s = true →
    foKinds A (fs.map Prod.snd) = true ∧ elemsFos S.foElem (fs.map Prod.snd) = true) ∧
  ∀ c s fs, S.pctors c = some (s, fs) → A s = true →
    foKinds A (fs.map Prod.snd) = true ∧ elemsFos S.foElem (fs.map Prod.snd) = true

mutual
/-- A kind has no functions where neither it nor the type arguments of its sort have any. -/
theorem foKind_subst {A : Id → Bool} {ks : List Kind} (h : foKinds A ks = true) :
    ∀ k, foKind A k = true → foKind A (substKind ks k) = true
  | .param i, _ => by
    simp only [substKind]
    induction ks generalizing i with
    | nil => rfl
    | cons k ks ih =>
      simp only [foKinds, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => simpa using ih h.2 i rfl
  | .tuple ls, hk => by
    simp only [foKind, substKind] at hk ⊢; exact foKinds_subst h ls hk
  | .app s ls, hk => by
    simp only [foKind, substKind, Bool.and_eq_true] at hk ⊢; exact ⟨hk.1, foKinds_subst h ls hk.2⟩
  | .set l, hk => by simp only [foKind, substKind] at hk ⊢; exact foKind_subst h l hk
  | .map k v, hk => by
    simp only [foKind, substKind, Bool.and_eq_true] at hk ⊢
    exact ⟨foKind_subst h k hk.1, foKind_subst h v hk.2⟩
  | .fn _ _, hk => by simp [foKind] at hk
  | .elem _, _ | .int, _ | .bool, _ | .bag _, _ | .prim _, _ | .other _, _ => rfl
  | .prop, hk => by simp [foKind] at hk
  | .adt _, hk => hk
theorem foKinds_subst {A : Id → Bool} {ks : List Kind} (h : foKinds A ks = true) :
    ∀ ls, foKinds A ls = true → foKinds A (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, hk => by
    simp only [foKinds, substKinds, Bool.and_eq_true] at hk ⊢
    exact ⟨foKind_subst h l hk.1, foKinds_subst h ls hk.2⟩
end

mutual
/-- The elements of a kind are of `F` where those of it and of the type arguments of its sort are. -/
theorem elemsFo_subst {F : Nat → Bool} {ks : List Kind} (h : elemsFos F ks = true) :
    ∀ k, elemsFo F k = true → elemsFo F (substKind ks k) = true
  | .param i, _ => by
    simp only [substKind]
    induction ks generalizing i with
    | nil => rfl
    | cons k ks ih =>
      simp only [elemsFos, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => simpa using ih h.2 i rfl
  | .tuple ls, hk => by
    simp only [elemsFo, substKind] at hk ⊢; exact elemsFos_subst h ls hk
  | .app s ls, hk => by
    simp only [elemsFo, substKind] at hk ⊢; exact elemsFos_subst h ls hk
  | .set l, hk => by simp only [elemsFo, substKind] at hk ⊢; exact elemsFo_subst h l hk
  | .map k v, hk => by
    simp only [elemsFo, substKind, Bool.and_eq_true] at hk ⊢
    exact ⟨elemsFo_subst h k hk.1, elemsFo_subst h v hk.2⟩
  | .fn ls l, hk => by
    simp only [elemsFo, substKind, Bool.and_eq_true] at hk ⊢
    exact ⟨elemsFos_subst h ls hk.1, elemsFo_subst h l hk.2⟩
  | .elem _, hk | .bag _, hk => hk
  | .int, _ | .bool, _ | .prim _, _ | .other _, _ | .prop, _ | .adt _, _ => rfl
theorem elemsFos_subst {F : Nat → Bool} {ks : List Kind} (h : elemsFos F ks = true) :
    ∀ ls, elemsFos F ls = true → elemsFos F (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, hk => by
    simp only [elemsFos, substKinds, Bool.and_eq_true] at hk ⊢
    exact ⟨elemsFo_subst h l hk.1, elemsFos_subst h ls hk.2⟩
end

mutual
/-- A kind has no bags where neither it nor the type arguments of its sort have any. -/
theorem nbKind_subst {F : Nat → Bool} {B : Id → Bool} {ks : List Kind}
    (h : nbKinds F B ks = true) : ∀ k, nbKind F B k = true → nbKind F B (substKind ks k) = true
  | .param i, _ => by
    simp only [substKind]
    induction ks generalizing i with
    | nil => rfl
    | cons k ks ih =>
      simp only [nbKinds, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => simpa using ih h.2 i rfl
  | .tuple ls, hk => by
    simp only [nbKind, substKind] at hk ⊢; exact nbKinds_subst h ls hk
  | .app s ls, hk => by
    simp only [nbKind, substKind, Bool.and_eq_true] at hk ⊢; exact ⟨hk.1, nbKinds_subst h ls hk.2⟩
  | .set l, hk => by simp only [nbKind, substKind] at hk ⊢; exact nbKind_subst h l hk
  | .map k v, hk => by
    simp only [nbKind, substKind, Bool.and_eq_true] at hk ⊢
    exact ⟨nbKind_subst h k hk.1, nbKind_subst h v hk.2⟩
  | .bag _, hk => by simp [nbKind] at hk
  | .fn _ _, _ | .int, _ | .bool, _ | .prim _, _ | .other _, _ | .prop, _ => rfl
  | .elem _, hk | .adt _, hk => hk
theorem nbKinds_subst {F : Nat → Bool} {B : Id → Bool} {ks : List Kind}
    (h : nbKinds F B ks = true) : ∀ ls, nbKinds F B ls = true → nbKinds F B (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, hk => by
    simp only [nbKinds, substKinds, Bool.and_eq_true] at hk ⊢
    exact ⟨nbKind_subst h l hk.1, nbKinds_subst h ls hk.2⟩
end

theorem substFields_snd (ks : List Kind) : ∀ fs : List (Id × Kind),
    (substFields ks fs).map Prod.snd = substKinds ks (fs.map Prod.snd)
  | [] => rfl
  | f :: fs => by
    have := substFields_snd ks fs
    simp only [substFields, List.map_cons, substKinds] at this ⊢
    rw [this]

/-- Values of the kind have no bags in them, so that comparing their encodings needs no more fuel. -/
def Nb (S : Sig) (k : Kind) : Prop := ∃ B, S.nb B ∧ nbKind S.flatElem B k = true

/-- The kind of the component `i` of a tuple, counted from 1. -/
def nthKind : List Kind → Int → Option Kind
  | [], _ => none
  | k :: ks, i => if i = 1 then some k else nthKind ks (i - 1)

/-- The kind of the field `sel` of a constructor. -/
def fieldKind : List (Id × Kind) → Id → Option Kind
  | [], _ => none
  | (f, k) :: fs, sel => if f = sel then some k else fieldKind fs sel

mutual
/-- The kind of the values of a type of `PureTy`, with `κ` that of the type parameters of
sorts. -/
def pureKind (κ : Kind) : Ty → Kind
  | .IntegerType => .int
  | .BooleanType => .bool
  | .ADTType s _ => .adt s
  | .RefinementType _ t _ => pureKind κ t
  | .MapType k v => .map (pureKind κ k) (pureKind κ v)
  | .UnitType => .prim .unit
  | .CharType => .prim .char
  | .RealType => .prim .real
  | .StringType => .prim .string
  | .BVType s w => .prim (.bv s w)
  | .FPType e s => .prim (.fp e s)
  | .RoundingModeType => .prim .rm
  | .TupleType ts => .tuple (pureKinds κ ts)
  | .SetType t => .set (pureKind κ t)
  | .SigmaType ps u => .tuple (pureKindsP κ ps ++ [pureKind κ u])
  | _ => κ
def pureKinds (κ : Kind) : List Ty → List Kind
  | [] => []
  | t :: ts => pureKind κ t :: pureKinds κ ts
def pureKindsP (κ : Kind) : List Param → List Kind
  | [] => []
  | .Param _ t :: ps => pureKind κ t :: pureKindsP κ ps
end

/-- The arguments of sorts are of the kind of their type parameters. -/
def Sig.ok (S : Sig) (t : Ty) : Prop := pureKind S.paramKind t = S.paramKind

def paramId : Param → Id
  | .Param x _ => x

/-- The kinds whose values relate only to themselves and any two of whose values can be compared:
integers, booleans, primitive values of a class, and tuples and values of sorts of these. -/
inductive FlatKind (S : Sig) : Kind → Prop where
  | int : FlatKind S .int
  | bool : FlatKind S .bool
  | prim (c : Inox.Prim.PrimC) : FlatKind S (.prim c)
  | tuple {ks : List Kind} (h : ∀ k ∈ ks, FlatKind S k) : FlatKind S (.tuple ks)
  | adt {s : Id} (h : ∀ c fs, S.ctors c = some (s, fs) → ∀ p ∈ fs, FlatKind S p.2) :
      FlatKind S (.adt s)

/-- The sorts of the signature are well formed, and their constructors have fields of the
kinds of their types. -/
def Sig.Ok (S : Sig) : Prop :=
  SortsWF S.sorts S.ok (Inox.CallPred.Pred S.calls) ∧ (∀ s tps ctors, S.sorts s = some (tps, ctors) → ∀ c ps,
    (c, ps) ∈ ctors → S.ctors c = some (s, ps.map fun p => (paramId p, pureKind S.paramKind
      (paramTy p)))) ∧
  ∀ s d f, S.sorts s = some d → S.invs s = some f → ∃ ps body, S.calls f = some (ps, body)

/-- `A` is the type `T`, or a refinement of it: of the whole type, of the components of a type of
tuples, or of the elements of a type of bags, sets or maps, or of a sort. -/
inductive Refines : Ty → Ty → Prop where
  | refl {T : Ty} : Refines T T
  | refine {T : Ty} {x : Id} {t : Ty} {p : Expr} (h : Refines T t) :
      Refines T (.RefinementType x t p)
  | tupleCons {t t' : Ty} {ts ts' : List Ty} (h : Refines t t')
      (hr : Refines (.TupleType ts) (.TupleType ts')) :
      Refines (.TupleType (t :: ts)) (.TupleType (t' :: ts'))
  | bag {t t' : Ty} (h : Refines t t') : Refines (.BagType t) (.BagType t')
  | set {t t' : Ty} (h : Refines t t') : Refines (.SetType t) (.SetType t')
  | map {k k' t t' : Ty} (hk : Refines k k') (h : Refines t t') :
      Refines (.MapType k t) (.MapType k' t')
  | adt {s : Id} {ts ts' : List Ty} (h : Refines (.TupleType ts) (.TupleType ts')) :
      Refines (.ADTType s ts) (.ADTType s ts')
  | fn {ts ts' : List Ty} {t t' : Ty} (h : Refines (.TupleType ts) (.TupleType ts'))
      (hr : Refines t t') : Refines (.FunctionType ts t) (.FunctionType ts' t')
  /-- A dependent type of functions refines the type of functions of the types of its
  parameters. -/
  | pi {ts : List Ty} {ps : List Param} {t t' : Ty}
      (h : Refines (.TupleType ts) (.TupleType (param_types ps))) (hr : Refines t t') :
      Refines (.FunctionType ts t) (.PiType ps t')
  /-- A dependent type of tuples refines the type of tuples of its components. -/
  | sigma {ts : List Ty} {ps : List Param} {t : Ty}
      (h : Refines (.TupleType ts) (.TupleType (append_types (param_types ps) [t]))) :
      Refines (.TupleType ts) (.SigmaType ps t)

/-- Values of elements that are only passed around: both closures, or the same value of a type
parameter. -/
def Passed : Value → Value → Prop
  | .ClosureV _ _ _, .ClosureV _ _ _ => True
  | .GenericV a n, .GenericV b m => a = b ∧ n = m
  | _, _ => False

theorem passed_cases {v v' : Value} (h : Passed v v') :
    (∃ ps b e ps' b' e', v = .ClosureV ps b e ∧ v' = .ClosureV ps' b' e') ∨
      ∃ a n, v = .GenericV a n ∧ v' = .GenericV a n := by
  unfold Passed at h
  split at h
  · exact .inl ⟨_, _, _, _, _, _, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨_, _, rfl, rfl⟩
  · exact h.elim

/-- The kinds of the elements `i` of bags: `elem i`, or the kind of the values of their type. -/
def BagKind (S : Sig) (i : Nat) (k : Kind) : Prop := (k = .elem i ∨ k = S.elemKind i) ∧ S.foElem i = true

/-- The values of the kind have no functions in them, so that their equality is an equivalence. -/
def Fo (S : Sig) (k : Kind) : Prop := ∃ A, S.fo A ∧ foKind A k = true ∧ elemsFo S.foElem k = true

/-! ## Sorts at type arguments of other kinds -/

/-- The type parameters `tps` at the kinds `.param n`, `.param (n + 1)`, and so on. -/
def paramKindsAt : Nat → List Id → List (Id × Kind)
  | _, [] => []
  | n, a :: tps => (a, .param n) :: paramKindsAt (n + 1) tps

/-- The kind `k` of the values of a type of `PureTy`, where the type parameters have the kinds of `G` and
the sorts of `D` with type parameters may be at type arguments of any such kinds: a type of `PureTy`
without type parameters, at `pureKind κ` (where `ok` is `Sig.ok`), a type parameter, a type of tuples of
these, or a sort of `pc` at type arguments of these (`app`). -/
inductive InstKind (D : Sorts) (pc : Id → Option (Id × List (Id × Kind))) (κ : Kind) (ok : Ty → Prop)
    (Pr : Id → Expr → Prop) : List (Id × Kind) → Ty → Kind → Prop where
  | pure {G : List (Id × Kind)} {t : Ty} (h : PureTy D ok Pr [] t) : InstKind D pc κ ok Pr G t (pureKind κ t)
  | tparam {G : List (Id × Kind)} {a : Id} {k : Kind} (h : G.lookup a = some k) :
      InstKind D pc κ ok Pr G (.TypeParameter a) k
  | tupleNil {G : List (Id × Kind)} : InstKind D pc κ ok Pr G (.TupleType []) (.tuple [])
  | tupleCons {G : List (Id × Kind)} {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind}
      (h : InstKind D pc κ ok Pr G t k) (hr : InstKind D pc κ ok Pr G (.TupleType ts) (.tuple ks)) :
      InstKind D pc κ ok Pr G (.TupleType (t :: ts)) (.tuple (k :: ks))
  | app {G : List (Id × Kind)} {s : Id} {args : List Ty} {ks : List Kind} {tps : List Id}
      {ctors : List (Id × List Param)} (hs : D s = some (tps, ctors)) (hl : args.length = tps.length)
      (ha : InstKind D pc κ ok Pr G (.TupleType args) (.tuple ks)) (hp : ∃ c fs, pc c = some (s, fs)) :
      InstKind D pc κ ok Pr G (.ADTType s args) (.app s ks)

/-- `InstKind` at the sorts of the signature. -/
abbrev Sig.inst (S : Sig) : List (Id × Kind) → Ty → Kind → Prop :=
  InstKind S.sorts S.pctors S.paramKind S.ok (Inox.CallPred.Pred S.calls)

/-- The fields `ps` of a constructor of a sort with the type parameters `tps` are of the kinds `ks` of `I`,
where these are of the kinds `.param j`. -/
def PFields (I : List (Id × Kind) → Ty → Kind → Prop) (tps : List Id) : List Param → List Kind → Prop
  | [], [] => True
  | p :: ps, k :: ks => I (paramKindsAt 0 tps) (paramTy p) k ∧ PFields I tps ps ks
  | _, _ => False

/-- The constructors of the sorts of `S.pctors` have fields of the kinds of their types, where the
type parameters of their sorts have the kinds `.param j`. -/
def Sig.PCtorsOk (S : Sig) : Prop :=
  ∀ s tps ctors, S.sorts s = some (tps, ctors) → (∃ c fs, S.pctors c = some (s, fs)) →
    ∀ c ps, (c, ps) ∈ ctors → ∃ fs, S.pctors c = some (s, fs) ∧ PFields S.inst tps ps (fs.map Prod.snd)

/-- The type of a parameter of a quantifier, and what the encoder makes of it: a type of elements, such
as a type parameter or a sort whose fields hold bags, a type of `PureTy`, whose refinements have predicates that call only the functions of `S.calls`, a
type of bags, sets or maps whose elements, keys and values are of these types, or tuples of these. The
type of the elements of a bag may refine that of the elements `i`, and those of the elements of a set
and of the keys and values of a map may be refined. -/
inductive ParamKind (S : Sig) (N : Names) (Te : Nat → Ty → Prop) : Ty → Ty → Kind → Prop where
  | elem {i : Nat} {T T' : Ty} {k : Kind} (h : Te i T) (hq : S.quant i = true)
      (hk : BagKind S i k) (hT : T' = encTy N T) (hn : noBag N T = true) : ParamKind S N Te T T' k
  | pure {t : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t) :
      ParamKind S N Te t t (pureKind S.paramKind t)
  | bag {i : Nat} {T A A' : Ty} {k : Kind} (h : ParamKind S N Te A A' k) (hk : BagKind S i k)
      (hT : Te i T) (hA : Refines T A) (hA' : Refines (encTy N T) A') (hq : S.quant i = true) :
      ParamKind S N Te (.BagType A) (.ADTType N.wbag [A']) (.bag i)
  | set {T A A' : Ty} {k : Kind} (h : ParamKind S N Te A A' k) (hk : Fo S k)
      (hA : Refines T A) (hA' : Refines (encTy N T) A') (hn : noBag N T = true) :
      ParamKind S N Te (.SetType A) (.SetType A') (.set k)
  | map {T U A A' B B' : Ty} {kk kv : Kind} (hk : ParamKind S N Te A A' kk)
      (hv : ParamKind S N Te B B' kv) (hf : Fo S kk) (hA : Refines T A)
      (hA' : Refines (encTy N T) A') (hn : noBag N T = true) (hB : Refines U B)
      (hB' : Refines (encTy N U) B') (hm : noBag N U = true) (hkk : S.keyTy Te kk A) :
      ParamKind S N Te (.MapType A B) (.MapType A' B') (.map kk kv)
  | tupleNil : ParamKind S N Te (.TupleType []) (.TupleType []) (.tuple [])
  | tupleCons {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind}
      (hk : ParamKind S N Te t t' k)
      (hr : ParamKind S N Te (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      ParamKind S N Te (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))
  | refine {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr} (h : ParamKind S N Te t t' k)
      (hp : S.refine Te [] k x p p') :
      ParamKind S N Te (.RefinementType x t p) (.RefinementType x t' p') k
  /-- A type of `PureTy` whose sorts may be at type arguments of other kinds than `S.paramKind`, where the sorts
  have no datatype of the encoder. -/
  | inst {t : Ty} {k : Kind} (h : S.inst [] t k) (hPc : S.PCtorsOk) (hw : ∀ d, S.sorts N.wbag ≠ some d) :
      ParamKind S N Te t t k

mutual
/-- The kinds whose types have values in any program: those without values of sorts, whose
invariants may exclude all. -/
def inhKind : Kind → Bool
  | .elem _ | .int | .bool | .prim _ | .set _ | .bag _ | .other _ => true
  | .tuple ks => inhKinds ks
  | .map _ v => inhKind v
  | _ => false
def inhKinds : List Kind → Bool
  | [] => true
  | k :: ks => inhKind k && inhKinds ks
end

mutual
/-- Whether a type has neither type parameters nor functions in it. -/
def closedTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts | .ADTType _ ts => closedTys ts
  | .SetType t | .BagType t | .RefinementType _ t _ => closedTy t
  | .MapType k v => closedTy k && closedTy v
  | .SigmaType ps t => closedPs ps && closedTy t
  | _ => false
def closedTys : List Ty → Bool
  | [] => true
  | t :: ts => closedTy t && closedTys ts
def closedPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => closedTy t && closedPs ps
end

/-- The type `t` of an argument of a function that the input compares, and the kind of its values:
a type of elements, a type of `PureTy` once erased, a type of bags, sets or maps of these, or tuples
of these. The comparison ranges over the values of the erased type. -/
inductive ArgTy (S : Sig) (N : Names) (Te : Nat → Ty → Prop) : Ty → Kind → Prop where
  | elem {i : Nat} {t : Ty} {k : Kind} (h : Te i t) (hq : S.quant i = true) (hk : BagKind S i k) :
      ArgTy S N Te t k
  | refine {x : Id} {t : Ty} {p : Expr} {k : Kind} (h : ArgTy S N Te t k) :
      ArgTy S N Te (.RefinementType x t p) k
  | pure {t : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] (erase t))
      (hc : closedTy t = true) (he : encTy N t = t) :
      ArgTy S N Te t (pureKind S.paramKind (erase t))
  | bag {i : Nat} {t : Ty} {k : Kind} (h : ArgTy S N Te t k) (hk : BagKind S i k) (hT : Te i t) :
      ArgTy S N Te (.BagType t) (.bag i)
  | set {t : Ty} {k : Kind} (h : ArgTy S N Te t k) (hk : Fo S k) (hn : noBag N t = true) :
      ArgTy S N Te (.SetType t) (.set k)
  | map {t u : Ty} {kk kv : Kind} (h : ArgTy S N Te t kk) (hv : ArgTy S N Te u kv) (hk : Fo S kk)
      (hn : noBag N t = true) (hm : noBag N u = true) (hkk : S.keyTy Te kk t) :
      ArgTy S N Te (.MapType t u) (.map kk kv)
  | tupleNil : ArgTy S N Te (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (hk : ArgTy S N Te t k)
      (hr : ArgTy S N Te (.TupleType ts) (.tuple ks)) :
      ArgTy S N Te (.TupleType (t :: ts)) (.tuple (k :: ks))
  /-- A type built from generic datatypes at type arguments of other kinds (`InstKind`), once
  erased, where the constructors of the sorts have the fields of `S.pctors`. -/
  | inst {t : Ty} {k : Kind} (h : S.inst [] (erase t) k) (hc : closedTy t = true) (he : encTy N t = t)
      (hPc : S.PCtorsOk) (hw : ∀ d, S.sorts N.wbag ≠ some d) : ArgTy S N Te t k

/-- What the parts of values of a kind are of, in a set of kinds `K` whose values the input may
compare extensionally, given the kinds `F` of functions that it may compare. Bags and maps are
compared as `Equals` does. -/
def ExtParts (S : Sig) (K : Kind → Prop) (F : List Kind → Kind → Prop) : Kind → Prop
  | .fn ks k => F ks k
  | .prop => False
  | .tuple ks => ∀ k ∈ ks, K k
  | .set k => K k
  | .adt s => ∀ c fs, S.ctors c = some (s, fs) → ∀ k ∈ fs.map Prod.snd, K k
  | .app s ks => ∀ c fs, S.pctors c = some (s, fs) → ∀ k ∈ (substFields ks fs).map Prod.snd, K k
  | .elem i => S.foElem i = true
  | _ => True

/-- The kinds of the values that the input may compare extensionally: those of a set `K` of kinds
with the kinds of their parts, where the functions of `F` have arguments that `S.cmpArgs` has and
results of such kinds themselves. A sort may be recursive, such as a list of functions, but a
function may not have values that hold functions of the same kind. -/
inductive CmpExt (S : Sig) : Kind → Prop where
  | mk {K : Kind → Prop} {F : List Kind → Kind → Prop} (hK : ∀ k, K k → ExtParts S K F k)
      (ht : ∀ ks k, F ks k → S.totalFns = true ∧ S.asms = false) (ha : ∀ ks k, F ks k → S.cmpArgs ks = true)
      (hF : ∀ ks k, F ks k → CmpExt S k) {k : Kind} (h : K k) : CmpExt S k

/-- Types that have values in any program: integers, booleans and elements. -/
inductive Inhab (S : Sig) (Te : Nat → Ty → Prop) : Ty → Prop where
  | int : Inhab S Te .IntegerType
  | bool : Inhab S Te .BooleanType
  | elem {i : Nat} {a : Id} (h : Te i (.TypeParameter a)) (hq : S.quant i = true)
      (hi : inhKind (S.elemKind i) = true) : Inhab S Te (.TypeParameter a)

/-- The types `Ts` are types of the elements `is`. -/
inductive ElemTys (Te : Nat → Ty → Prop) : List Nat → List Ty → Prop where
  | nil : ElemTys Te [] []
  | cons {i : Nat} {T : Ty} {is : List Nat} {Ts : List Ty} (h : Te i T) (hr : ElemTys Te is Ts) :
      ElemTys Te (i :: is) (T :: Ts)

/-- The kinds `Γ` with the variable `x` of the kind `k` in front. -/
def bindKind (Γ : Id → Option Kind) (x : Id) (k : Kind) : Id → Option Kind :=
  fun y => if y = x then some k else Γ y

/-- The parameters of a quantifier, and what the encoder makes of them, under the same names, where the
variables before them have values of the kinds `Γ`. They have types of `S.oneWay` only without `b`, and the
variables that those may mention are among those before them, of the same kinds, and free in both types. -/
inductive ParamsOk (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (b : Bool) :
    (Id → Option Kind) → List Param → List Param → List Kind → Prop where
  | nil {Γ : Id → Option Kind} : ParamsOk S N Te b Γ [] [] []
  | cons {Γ : Id → Option Kind} {x : Id} {t t' : Ty} {ps ps' : List Param} {k : Kind} {ks : List Kind}
      (hk : ParamKind S N Te t t' k) (hr : ParamsOk S N Te b (bindKind Γ x k) ps ps' ks) :
      ParamsOk S N Te b Γ (.Param x t :: ps) (.Param x t' :: ps') (k :: ks)
  | oneWay {Γ : Id → Option Kind} {x : Id} {t t' : Ty} {ps ps' : List Param} {k : Kind} {ks : List Kind}
      {Γ0 : List (Id × Kind)} (hb : b = false) (hk : S.oneWay Te Γ0 k t t')
      (hΓ : ∀ y ky, Γ0.lookup y = some ky →
        Γ y = some ky ∧ occurs_free_type y t = true ∧ occurs_free_type y t' = true)
      (hr : ParamsOk S N Te b (bindKind Γ x k) ps ps' ks) :
      ParamsOk S N Te b Γ (.Param x t :: ps) (.Param x t' :: ps') (k :: ks)

/-- The environments bind type parameters such that the types of elements `Te` are `T0` in the input,
and what the encoder makes of these in the encoded program, up to refinements. The types of the
elements `Q`, those that quantifiers range over, are exactly `T0`. -/
def TysAt (O : Oracle) (N : Names) (Q : Nat → Bool) (Te : Nat → Ty → Prop) (T0 : Nat → Ty)
    (tys tys' : List TypeBinding) : Prop :=
  (∀ i T, Te i T → erase (O.resolve tys T) = T0 i) ∧
    (∀ i T, Te i T → erase (O.resolve tys' (encTy N T)) = encTy N (T0 i)) ∧
    TysRel N tys tys' ∧ (∀ i T, Te i T → Q i = true → O.resolve tys T = T0 i)

theorem TysAt.of {O : Oracle} (hO : O.Sound) {N : Names} {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} {tys tys' : List TypeBinding} (h : ∀ i T, Te i T → erase (O.resolve tys T) = T0 i)
    (hq : ∀ i T, Te i T → Q i = true → O.resolve tys T = T0 i) (hr : TysRel N tys tys') :
    TysAt O N Q Te T0 tys tys' :=
  ⟨h, fun i T hT => by rw [hr.1, resolve_enc hO, erase_enc, h i T hT], hr, hq⟩

/-- Environments where the types of more elements are exact. -/
theorem TysAt.mono {O : Oracle} {N : Names} {Q Q' : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} {tys tys' : List TypeBinding} (hQ : ∀ i, Q i = true → Q' i = true)
    (hT : TysAt O N Q' Te T0 tys tys') : TysAt O N Q Te T0 tys tys' :=
  ⟨hT.1, hT.2.1, hT.2.2.1, fun i T h hq => hT.2.2.2 i T h (hQ i hq)⟩

/-- Environments where the types of no elements need to be exact. -/
theorem TysAt.weak {O : Oracle} {N : Names} {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} {tys tys' : List TypeBinding} (hT : TysAt O N Q Te T0 tys tys') :
    TysAt O N (fun _ => false) Te T0 tys tys' :=
  hT.mono fun _ h => nomatch h

/-- `TysAt.of` with its two conditions on the types of elements together. -/
theorem TysAt.ofAnd {O : Oracle} (hO : O.Sound) {N : Names} {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} {tys tys' : List TypeBinding}
    (h : (∀ i T, Te i T → erase (O.resolve tys T) = T0 i) ∧
      ∀ i T, Te i T → Q i = true → O.resolve tys T = T0 i) (hr : TysRel N tys tys') :
    TysAt O N Q Te T0 tys tys' :=
  .of hO h.1 h.2 hr

/-- `TysAt.of` where the environment makes exactly `T0` of the types of elements. -/
theorem TysAt.exact {O : Oracle} (hO : O.Sound) {N : Names} {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} (he : ∀ i, erase (T0 i) = T0 i) {tys tys' : List TypeBinding}
    (h : ∀ i T, Te i T → O.resolve tys T = T0 i) (hr : TysRel N tys tys') :
    TysAt O N Q Te T0 tys tys' :=
  .of hO (fun i T hT => by rw [h i T hT, he]) (fun i T hT _ => h i T hT) hr

/-- The encoded environment makes exactly what the encoder makes of `T0` of the types of the elements
that quantifiers range over. -/
theorem TysAt.exactP {O : Oracle} (hO : O.Sound) {N : Names} {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} {tys tys' : List TypeBinding} (hT : TysAt O N Q Te T0 tys tys') {i : Nat} {T : Ty}
    (h : Te i T) (hq : Q i = true) : O.resolve tys' (encTy N T) = encTy N (T0 i) := by
  rw [hT.2.2.1.1, resolve_enc hO, hT.2.2.2 i T h hq]

section
variable {O : Oracle}

mutual
theorem resolve_closed (hO : O.Sound) (tys : List TypeBinding) :
    ∀ t : Ty, closedTy t = true → O.resolve tys t = t
  | .TupleType ts, h => by rw [hO.resolve]; simp only [resolve_all_closed hO tys ts h]
  | .ADTType _ ts, h => by rw [hO.resolve]; simp only [resolve_all_closed hO tys ts h]
  | .SetType t, h => by rw [hO.resolve]; simp only [resolve_closed hO tys t h]
  | .BagType t, h => by rw [hO.resolve]; simp only [resolve_closed hO tys t h]
  | .RefinementType _ t _, h => by rw [hO.resolve]; simp only [resolve_closed hO tys t h]
  | .MapType k v, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    rw [hO.resolve]; simp only [resolve_closed hO tys k h.1, resolve_closed hO tys v h.2]
  | .SigmaType ps t, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    rw [hO.resolve]; simp only [resolve_params_closed hO tys ps h.1, resolve_closed hO tys t h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by rw [hO.resolve]
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h | .PropType, h => by
    simp [closedTy] at h
theorem resolve_all_closed (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ts : List Ty, closedTys ts = true → O.resolve_all tys ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp only [resolve_closed hO tys t h.1, resolve_all_closed hO tys ts h.2]
theorem resolve_params_closed (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ps : List Param, closedPs ps = true → O.resolve_params tys ps = ps
  | [], _ => by rw [hO.resolve_params]
  | .Param _ t :: ps, h => by
    simp only [closedPs, Bool.and_eq_true] at h
    rw [hO.resolve_params]
    simp only [resolve_closed hO tys t h.1, resolve_params_closed hO tys ps h.2]
end

mutual
theorem closedTy_erase : ∀ t : Ty, closedTy t = true → closedTy (erase t) = true
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [erase, closedTy] at h ⊢; exact closedTys_erase ts h
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    simp only [erase, closedTy] at h ⊢; exact closedTy_erase t h
  | .MapType k v, h => by
    simp only [erase, closedTy, Bool.and_eq_true] at h ⊢
    exact ⟨closedTy_erase k h.1, closedTy_erase v h.2⟩
  | .SigmaType ps t, h => by
    simp only [erase, closedTy, Bool.and_eq_true] at h ⊢
    exact closedSigma_erase ps t h.1 h.2
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h | .PropType, h => by
    simp [closedTy] at h
termination_by t => sizeOf t
theorem closedTys_erase : ∀ ts : List Ty, closedTys ts = true → closedTys (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, closedTys, Bool.and_eq_true] at h ⊢
    exact ⟨closedTy_erase t h.1, closedTys_erase ts h.2⟩
termination_by ts => sizeOf ts
theorem closedSigma_erase : ∀ (ps : List Param) (t : Ty), closedPs ps = true → closedTy t = true →
    closedTys (append_types (erase_params ps) [erase t]) = true
  | [], t, _, ht => by
    simp only [erase_params, append_types, closedTys, Bool.and_true]; exact closedTy_erase t ht
  | .Param _ u :: ps, t, h, ht => by
    simp only [erase_params, append_types, closedPs, closedTys, Bool.and_eq_true] at h ⊢
    exact ⟨closedTy_erase u h.1, closedSigma_erase ps t h.2 ht⟩
termination_by ps t => sizeOf ps + sizeOf t
end

/-- The types of the keys of maps of each kind (`Sig.keyTy`), given the types `Te` of the elements, are
types of keys of the kind at the types `T0` of the elements, in the environments that give the elements
these types. -/
def KeyAt (O : Oracle) (N : Names) (S : Sig) (T0 : Nat → Ty) : Prop :=
  ∀ Q Te kk t, S.keyTy Te kk t → ∀ tys tys', TysAt O N Q Te T0 tys tys' →
    S.keyTy (fun i T => T = T0 i) kk (erase (O.resolve tys t))

/-- What an environment makes of a type of `ArgTy`, without its refinements, is of `ArgTy` in an
environment without type bindings. -/
theorem argTy_resolved (hO : O.Sound) {S : Sig} {N : Names} {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} (_he : ∀ i, erase (T0 i) = T0 i) (hK : KeyAt O N S T0) {tys tys' : List TypeBinding}
    (hT : TysAt O N Q Te T0 tys tys')
    {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys t)) k := by
  have nb : ∀ {t : Ty}, noBag N t = true → noBag N (erase (O.resolve tys t)) = true := fun h =>
    noBag_erase N _ (noBag_resolve hO N tys _ (hT.2.2.1.2 _ hO) h)
  induction h with
  | elem h hq hk => exact .elem (hT.1 _ _ h) hq hk
  | refine _ ih => rw [hO.resolve]; simpa only [erase] using ih
  | @pure t h hc hn =>
    rw [resolve_closed hO _ _ hc]
    have := ArgTy.pure (S := S) (N := N) (Te := fun i T => T = T0 i) (t := erase t)
      (by rwa [erase_erase]) (closedTy_erase t hc) (by rw [← erase_enc, hn])
    rwa [erase_erase] at this
  | bag _ hk hi ih =>
    rw [hO.resolve]; simp only [erase]
    exact .bag ih hk (hT.1 _ _ hi)
  | set _ hk hn ih => rw [hO.resolve]; simp only [erase]; exact .set ih hk (nb hn)
  | map _ _ hk hn hm hkk ih ih' =>
    rw [hO.resolve]; simp only [erase]; exact .map ih ih' hk (nb hn) (nb hm) (hK _ _ _ _ hkk _ _ hT)
  | tupleNil => simp only [hO.resolve, hO.resolve_all, erase, erase_all]; exact .tupleNil
  | tupleCons _ _ ih ihr =>
    rw [hO.resolve] at ihr ⊢
    simp only [erase] at ihr ⊢
    rw [hO.resolve_all]
    exact .tupleCons ih ihr
  | @inst t k h hc hn hPc hw =>
    rw [resolve_closed hO _ _ hc]
    have := ArgTy.inst (S := S) (N := N) (Te := fun i T => T = T0 i) (t := erase t)
      (by rwa [erase_erase]) (closedTy_erase t hc) (by rw [← erase_enc, hn]) hPc hw
    exact this

/-- Each environment that relates the types of elements `Te` to types without refinements makes `t`,
without its refinements, a type of `ArgTy`: what the comparison of functions takes of the types of
their parameters. -/
def ArgTyAt (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (t : Ty) (k : Kind) : Prop :=
  ∀ O : Oracle, O.Sound → ∀ T0 : Nat → Ty, (∀ i, erase (T0 i) = T0 i) → S.elemTys T0 → KeyAt O N S T0 →
    ∀ tys tys', TysAt O N (fun _ => false) Te T0 tys tys' →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys t)) k

theorem ArgTy.at {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    ArgTyAt S N Te t k := fun _ hO _ he _ hK _ _ hT => argTy_resolved hO he hK hT h

end

/-- `T0` is a type of the elements of bags: it has no refinements, and in the program `Q`, the typing
of values at a type that the environment makes `T0` is determined, and is that at `T0`. -/
structure ElemTy (O : Oracle) (Q : Program) (T0 : Ty) : Prop where
  erased : erase T0 = T0
  nil : O.resolve [] T0 = T0
  wf : ∀ tenv vars T v, O.resolve tenv T = T0 → O.WF (.has_type Q (.Env tenv vars) v T)
  same : ∀ tenv vars T v, O.resolve tenv T = T0 →
    O.has_type Q (.Env tenv vars) v T = O.has_type Q (.Env [] []) v T0

/-- The values of a type of elements `T0` in the input and those of its encoding in the encoded
program relate by `R`: each value of one relates to one of the other. -/
structure ElemAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Value → Value → Prop) (T0 : Ty) :
    Prop where
  tyS : ElemTy O Ps T0
  tyP : ElemTy O P (encTy N T0)
  fwd : ∀ v, O.has_type Ps (.Env [] []) v T0 = true →
    ∃ v', O.has_type P (.Env [] []) v' (encTy N T0) = true ∧ R v v'
  back : ∀ v', O.has_type P (.Env [] []) v' (encTy N T0) = true →
    ∃ v, O.has_type Ps (.Env [] []) v T0 = true ∧ R v v'

theorem ElemTy.erase_all {O : Oracle} {Q : Program} {T0 : Ty} (h : ElemTy O Q T0) :
    erase_all [T0] = [T0] := by simp only [Semantics.erase_all, h.erased]

/-- `t` is the tree of the bag `e`, as the encoder reads the operand of an operation: the tree
of a bag that it builds, the trees of the branches of a conditional, or the field `tree` of
another bag. -/
inductive IsOperand (N : Names) : Expr → Expr → Prop where
  | wrapped (tps : List Ty) (t : Expr) : IsOperand N (.ADT N.wrap tps [t]) t
  | sel (e : Expr) : IsOperand N e (.ADTSelector e N.tree)
  | ite {c x y p q : Expr} (hx : IsOperand N x p) (hy : IsOperand N y q) :
      IsOperand N (.IfExpr c x y) (.IfExpr c p q)

/-- `e` has a value of the kind `k` wherever its variables have values of the kinds `Γ`, whatever
the fuel. Elements that the encoder drops are so where the encoding has a converse. -/
inductive Total (S : Sig) : (Id → Option Kind) → Expr → Kind → Prop where
  | var {Γ : Id → Option Kind} (x : Id) (k : Kind) (h : Γ x = some k) : Total S Γ (.Variable x) k
  | int {Γ : Id → Option Kind} (n : Int) : Total S Γ (.IntegerLiteral n) .int
  | bool {Γ : Id → Option Kind} (b : Bool) : Total S Γ (.BooleanLiteral b) .bool
  | bvLit {Γ : Id → Option Kind} (sg : Bool) (w x : Int) : Total S Γ (.BVLiteral sg w x) (.prim (.bv sg w))
  | strLit {Γ : Id → Option Kind} (cs : List Int) : Total S Γ (.StringLiteral cs) (.prim .string)
  | plus {Γ : Id → Option Kind} {a b : Expr} (ha : Total S Γ a .int) (hb : Total S Γ b .int) : Total S Γ (.Plus a b) .int
  | minus {Γ : Id → Option Kind} {a b : Expr} (ha : Total S Γ a .int) (hb : Total S Γ b .int) :
      Total S Γ (.Minus a b) .int
  | times {Γ : Id → Option Kind} {a b : Expr} (ha : Total S Γ a .int) (hb : Total S Γ b .int) :
      Total S Γ (.Times a b) .int
  | uminus {Γ : Id → Option Kind} {a : Expr} (ha : Total S Γ a .int) : Total S Γ (.UMinus a) .int
  | lt {Γ : Id → Option Kind} {a b : Expr} (ha : Total S Γ a .int) (hb : Total S Γ b .int) :
      Total S Γ (.LessThan a b) .bool
  | gt {Γ : Id → Option Kind} {a b : Expr} (ha : Total S Γ a .int) (hb : Total S Γ b .int) :
      Total S Γ (.GreaterThan a b) .bool
  | le {Γ : Id → Option Kind} {a b : Expr} (ha : Total S Γ a .int) (hb : Total S Γ b .int) :
      Total S Γ (.LessEquals a b) .bool
  | ge {Γ : Id → Option Kind} {a b : Expr} (ha : Total S Γ a .int) (hb : Total S Γ b .int) :
      Total S Γ (.GreaterEquals a b) .bool
  | not {Γ : Id → Option Kind} {a : Expr} (ha : Total S Γ a .bool) : Total S Γ (.Not a) .bool
  | ite {Γ : Id → Option Kind} {c a b : Expr} {k : Kind} (hc : Total S Γ c .bool) (ha : Total S Γ a k)
      (hb : Total S Γ b k) : Total S Γ (.IfExpr c a b) k
  | let_ {Γ : Id → Option Kind} (x : Id) {a b : Expr} {kx k : Kind} (ha : Total S Γ a kx)
      (hb : Total S (fun y => if y = x then some kx else Γ y) b k) : Total S Γ (.Let x a b) k
  | tupleNil {Γ : Id → Option Kind} : Total S Γ (.Tuple []) (.tuple [])
  | tupleCons {Γ : Id → Option Kind} {e : Expr} {es : List Expr} {k : Kind} {ks : List Kind} (he : Total S Γ e k)
      (hr : Total S Γ (.Tuple es) (.tuple ks)) : Total S Γ (.Tuple (e :: es)) (.tuple (k :: ks))
  | adt {Γ : Id → Option Kind} {c s : Id} {fs : List (Id × Kind)} (tps : List Ty) {es : List Expr}
      (hc : S.ctors c = some (s, fs)) (hi : S.invs s = none)
      (ha : Total S Γ (.Tuple es) (.tuple (fs.map Prod.snd))) : Total S Γ (.ADT c tps es) (.adt s)

/-- The tree of a bag in which the encoder sets the multiplicity of an element (`Bags.set`): the
tree of the bag `b`, without the element `x` as many times as it is there (`get`), and with it `y`
times, where `y` is positive. -/
def setTree (N : Names) (A : Ty) (b x y : Id) : Expr :=
  .ADT N.wrap [A] [.ADT N.node [A] [.IntegerLiteral 0,
    .ADT N.node [A] [.IntegerLiteral 1, .ADTSelector (.Variable b) N.tree,
      .ADT N.elem [A] [.Variable x,
        .FunctionInvocation N.get [A] [.Variable x, .ADTSelector (.Variable b) N.tree]]],
    .IfExpr (.GreaterThan (.Variable y) (.IntegerLiteral 0)) (.ADT N.elem [A] [.Variable x, .Variable y])
      (.ADT N.leaf [A] [])]]

/-- The invariant `g` of a sort at the type arguments `tps`, whose values are of the kind `k`, is a function
of the signature, with a Boolean as its result: one that gives a proposition would have the values that it
builds hang on what is assumed of it. The program calls it where it
constructs a value of the sort. A function of `Sig.erased` may be called at type arguments whose erasures
are of elements, as in `Encodes.callPoly`. -/
def InvCall (S : Sig) (Te : Nat → Ty → Prop) (cl u : Bool) (g : Id) (tps : List Ty) (k : Kind) : Prop :=
  ∃ kb, kb = .bool ∧
    ((∃ is, S.funs g is = some ([k], kb) ∧
      (ElemTys Te is tps ∨ S.erased g = true ∧ ElemTys Te is (erase_all tps)) ∧
      (u = true → S.flat g is = true) ∧ (cl = true → S.total g is = true)) ∨
    (S.funsAt g tps = some ([k], kb) ∧ u = false ∧ (cl = true → S.totalAt g tps = true)))

/-- The type arguments `tps0` at which the proofs read a call of the invariant `g` at `tps`: these, or their
erasures where `g` is of `Sig.erased`. -/
def InvAt (S : Sig) (g : Id) (tps tps0 : List Ty) : Prop :=
  tps0 = tps ∨ S.erased g = true ∧ tps0 = erase_all tps

/-- Whether the operand `a` of a proposition, of the kind `ka`, has a truth: it is a Boolean or a
proposition. Such a proposition may be the value of another term, such as a call of a function whose body
is a quantifier. Its truth then needs more fuel than the term (`u`), and may be missing in the input where
the encoding has one (`cl`). -/
def TruthKind (ka : Kind) (a : Expr) (u cl : Bool) : Prop :=
  ka = .bool ∨ Inox.FMono.propForm a = true ∨ (ka = .prop ∧ u = false ∧ cl = false)

/-- An operand that is a Boolean or a proposition by its form, where no more fuel is needed or the input has
a truth where its encoding does. -/
theorem TruthKind.strict {ka : Kind} {a : Expr} {u cl : Bool} (h : TruthKind ka a u cl)
    (hu : u = true ∨ cl = true) : ka = .bool ∨ Inox.FMono.propForm a = true := by
  rcases h with h | h | ⟨_, h1, h2⟩
  · exact .inl h
  · exact .inr h
  · rcases hu with h | h <;> simp_all

/-- Kinds without functions or propositions, closed under their parts: those at which `Rel` relates
the values equivalent to those it relates (`rel_ev`). -/
structure NoFnKinds (S : Sig) (K : Kind → Prop) : Prop where
  fn : ∀ ks k, ¬ K (.fn ks k)
  /-- The elements are first-order: the others may be functions. -/
  elem : ∀ i, K (.elem i) → S.foElem i = true
  prop : ¬ K .prop
  tuple : ∀ k ks, K (.tuple (k :: ks)) → K k ∧ K (.tuple ks)
  adt : ∀ c s fs, S.ctors c = some (s, fs) → K (.adt s) → K (.tuple (fs.map Prod.snd))
  app : ∀ c s fs ks, S.pctors c = some (s, fs) → K (.app s ks) →
    K (.tuple ((substFields ks fs).map Prod.snd))
  map : ∀ k v, K (.map k v) → K k ∧ K v
  set : ∀ k, K (.set k) → K k

/-- The kind `k` is of a set of `NoFnKinds`. -/
def NoFn (S : Sig) (k : Kind) : Prop := ∃ K, NoFnKinds S K ∧ K k

/-- `NoFn` reads only the constructors of a signature. -/
theorem NoFn.congr {S S' : Sig} (hc : S'.ctors = S.ctors) (hp : S'.pctors = S.pctors)
    (hf : ∀ i, S.foElem i = true → S'.foElem i = true) {k : Kind}
    (h : NoFn S k) : NoFn S' k :=
  let ⟨K, hK, hk⟩ := h
  ⟨K, ⟨hK.fn, fun i h => hf i (hK.elem i h), hK.prop, hK.tuple, fun c s fs h => hK.adt c s fs (hc ▸ h),
    fun c s fs ks h => hK.app c s fs ks (hp ▸ h), hK.map, hK.set⟩, hk⟩

/-- A component of the kind `k` of a tuple that the encoder rebuilds (`Inox.Bags.rebuildTuple`): kept (`none`), or an
encoded bag of the elements `i` given to the function that drops its keys of multiplicity 0, at a type `A` of `dropTys`
that resolves to the encoding of the type of the elements. -/
def RebuildComp (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (k : Kind) : Option Ty → Prop
  | none => True
  | some A => ∃ i, k = .bag i ∧ S.dropTys A = true ∧ ∀ (O : Oracle), O.Sound → ∀ T0 tys tys',
      TysAt O N (fun _ => false) Te T0 tys tys' → erase_all (O.resolve_all tys' [A]) = [encTy N (T0 i)]

/-- `e'` is what the encoder makes of `e`, an expression of the kind `k`, with `Te` the types
of the elements and `Γ` the kinds of the variables. A function keeps the kinds `Γ0` of the
variables of its body other than its parameters. The encoding is flat (`u`) when it has no
operations of bags, which need more fuel in the encoded program, and the body of a function
or of a quantifier is flat. -/
inductive Encodes (N : Names) (S : Sig) (Te : Nat → Ty → Prop) :
    Bool → (Id → Option Kind) → Expr → Expr → Kind → Bool → Prop where
  | var {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (x : Id) (k : Kind) (h : Γ x = some k) :
      Encodes N S Te cl Γ (.Variable x) (.Variable x) k u
  | int {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (n : Int) :
      Encodes N S Te cl Γ (.IntegerLiteral n) (.IntegerLiteral n) .int u
  | bool {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (b : Bool) :
      Encodes N S Te cl Γ (.BooleanLiteral b) (.BooleanLiteral b) .bool u
  | plus {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.Plus a b) (.Plus a' b') .int u
  | minus {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.Minus a b) (.Minus a' b') .int u
  | lt {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.LessThan a b) (.LessThan a' b') .bool u
  | gt {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.GreaterThan a b) (.GreaterThan a' b') .bool u
  | le {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.LessEquals a b) (.LessEquals a' b') .bool u
  | ge {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.GreaterEquals a b) (.GreaterEquals a' b') .bool u
  | times {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.Times a b) (.Times a' b') .int u
  | idiv {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.Division a b) (.Division a' b') .int u
  | irem {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.Remainder a b) (.Remainder a' b') .int u
  | imod {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) (hb : Encodes N S Te cl Γ b b' .int u) :
      Encodes N S Te cl Γ (.Modulo a b) (.Modulo a' b') .int u
  | uminus {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr}
      (ha : Encodes N S Te cl Γ a a' .int u) : Encodes N S Te cl Γ (.UMinus a) (.UMinus a') .int u
  | eq {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr} {k : Kind}
      (hu : u = true → Nb S k)
      (ha : Encodes N S Te cl Γ a a' k u) (hb : Encodes N S Te cl Γ b b' k u) :
      Encodes N S Te cl Γ (.Equals a b) (.Equals a' b') .bool u
  | not {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} (ha : Encodes N S Te cl Γ a a' .bool u) :
      Encodes N S Te cl Γ (.Not a) (.Not a') .bool u
  | andNil {cl : Bool} {Γ : Id → Option Kind} {u : Bool} : Encodes N S Te cl Γ (.And []) (.And []) .bool u
  | andCons {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {as as' : List Expr}
      (ha : Encodes N S Te cl Γ a a' .bool u) (hr : Encodes N S Te cl Γ (.And as) (.And as') .bool u) :
      Encodes N S Te cl Γ (.And (a :: as)) (.And (a' :: as')) .bool u
  | orNil {cl : Bool} {Γ : Id → Option Kind} {u : Bool} : Encodes N S Te cl Γ (.Or []) (.Or []) .bool u
  | orCons {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {as as' : List Expr}
      (ha : Encodes N S Te cl Γ a a' .bool u) (hr : Encodes N S Te cl Γ (.Or as) (.Or as') .bool u) :
      Encodes N S Te cl Γ (.Or (a :: as)) (.Or (a' :: as')) .bool u
  | implies {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' .bool u) (hb : Encodes N S Te cl Γ b b' .bool u) :
      Encodes N S Te cl Γ (.Implies a b) (.Implies a' b') .bool u
  | ite {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {c c' a a' b b' : Expr} {k : Kind}
      (hc : Encodes N S Te cl Γ c c' .bool u) (ha : Encodes N S Te cl Γ a a' k u)
      (hb : Encodes N S Te cl Γ b b' k u) : Encodes N S Te cl Γ (.IfExpr c a b) (.IfExpr c' a' b') k u
  | let_ {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (x : Id) {a a' b b' : Expr} {kx k : Kind}
      (ha : Encodes N S Te cl Γ a a' kx u)
      (hb : Encodes N S Te cl (fun y => if y = x then some kx else Γ y) b b' k u) :
      Encodes N S Te cl Γ (.Let x a b) (.Let x a' b') k u
  | assume {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {p p' b b' : Expr} {k : Kind}
      (hp : Encodes N S Te cl Γ p p' .bool u) (hb : Encodes N S Te cl Γ b b' k u) :
      Encodes N S Te cl Γ (.Assume p b) (.Assume p' b') k u
  -- The literals of bags. Their types may be refined (`Refines`), which their values don't keep:
  -- that of the input and that of its encoding need not be the same, as a certificate prints a bag of
  -- one element without its type.
  | empty {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {base A : Ty} (hbase : Refines T base)
      (hA : Refines (encTy N T) A) (hfo : S.foElem i = true) :
      Encodes N S Te cl Γ (.FiniteBag [] base) (.ADT N.wrap [A] [.ADT N.leaf [A] []]) (.bag i) false
  | single {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {e e' : Expr} {k : Kind} {base A : Ty}
      (hbase : Refines T base)
      (hA : Refines (encTy N T) A) (n : Int) (hn : 0 < n)
      (hk : BagKind S i k) (he : Encodes N S Te cl Γ e e' k false) :
      Encodes N S Te cl Γ (.FiniteBag [.ExprPair e (.IntegerLiteral n)] base)
        (.ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
          (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [],
            .ADT N.elem [A] [e', .IntegerLiteral n]])]) (.bag i) false
  /-- A bag of one element with a multiplicity that is a literal that isn't positive is empty,
  and the encoder keeps the element with the multiplicity 0, so that the encoding evaluates it. -/
  | singleZero {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {e e' : Expr} {k : Kind} {base A : Ty}
      (hbase : Refines T base)
      (hA : Refines (encTy N T) A) (n : Int) (hn : n ≤ 0)
      (hk : BagKind S i k) (he : Encodes N S Te cl Γ e e' k false) :
      Encodes N S Te cl Γ (.FiniteBag [.ExprPair e (.IntegerLiteral n)] base)
        (.ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
          (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [],
            .ADT N.elem [A] [e', .IntegerLiteral 0]])]) (.bag i) false
  /-- A bag of one element with a multiplicity that the encoder tests: the multiplicity of the
  element is the multiplicity where it is positive, and 0 otherwise. -/
  | singleIf {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {e e' m m' m'' : Expr} {k : Kind} {base A : Ty}
      (hbase : Refines T base)
      (hA : Refines (encTy N T) A)
      (hk : BagKind S i k) (he : Encodes N S Te cl Γ e e' k false)
      (hm : Encodes N S Te cl Γ m m' .int false) (hm2 : Encodes N S Te cl Γ m m'' .int false) :
      Encodes N S Te cl Γ (.FiniteBag [.ExprPair e m] base)
        (.ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
          (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [],
            .ADT N.elem [A] [e', .IfExpr (.GreaterThan m' (.IntegerLiteral 0)) m''
              (.IntegerLiteral 0)]])]) (.bag i) false
  /-- A bag of one element with a multiplicity that the encoder tests, whose element it binds
  first to `x`, so that the encoding evaluates the element where the input does, whatever the
  multiplicity. The encodings of the multiplicity don't read `x`: they are of the context without
  it. -/
  | singleLet {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {e e' m m' m'' : Expr} {k : Kind} {base A : Ty}
      (hbase : Refines T base)
      (hA : Refines (encTy N T) A)
      (hk : BagKind S i k) (he : Encodes N S Te cl Γ e e' k false) (x : Id)
      (hm : Encodes N S Te cl (fun y => if y = x then none else Γ y) m m' .int false)
      (hm2 : Encodes N S Te cl (fun y => if y = x then none else Γ y) m m'' .int false) :
      Encodes N S Te cl Γ (.FiniteBag [.ExprPair e m] base)
        (.Let x e' (.ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
          (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [],
            .IfExpr (.GreaterThan m' (.IntegerLiteral 0)) (.ADT N.elem [A] [.Variable x, m''])
              (.ADT N.leaf [A] [])])])) (.bag i) false
  /-- A bag of several elements: the bag of all but the last element, in which the encoder sets
  the multiplicity of the last one, as the evaluation of the entries does (`setTree`). The bag,
  the element and the multiplicity are bound to `b`, `x` and `y` in turn, and the encoding of each
  doesn't read the variables bound before it. -/
  | snoc {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {ps : List ExprPair}
      {e e' m m' b' : Expr} {k : Kind} {base A : Ty} (hA : Refines (encTy N T) A) (hk : BagKind S i k)
      (b x y : Id) (hxb : x ≠ b) (hyb : y ≠ b) (hyx : y ≠ x)
      (hb : Encodes N S Te cl Γ (.FiniteBag ps base) b' (.bag i) false)
      (he : Encodes N S Te cl (fun z => if z = b then none else Γ z) e e' k false)
      (hm : Encodes N S Te cl (fun z => if z = x then none else if z = b then none else Γ z) m m'
        .int false) :
      Encodes N S Te cl Γ (.FiniteBag (ps ++ [.ExprPair e m]) base)
        (.Let b b' (.Let x e' (.Let y m' (setTree N A b x y)))) (.bag i) false
  | add {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {b b' b'' e e' : Expr} {k : Kind} (hk : BagKind S i k)
      (hb : Encodes N S Te cl Γ b b' (.bag i) false) (ob : IsOperand N b' b'')
      (he : Encodes N S Te cl Γ e e' k false) :
      Encodes N S Te cl Γ (.BagAdd b e)
        (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 0, b'',
          .ADT N.elem [encTy N T] [e', .IntegerLiteral 1]]])
        (.bag i) false
  | union {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {a a' a'' b b' b'' : Expr} (ha : Encodes N S Te cl Γ a a' (.bag i) false)
      (oa : IsOperand N a' a'') (hb : Encodes N S Te cl Γ b b' (.bag i) false) (ob : IsOperand N b' b'') :
      Encodes N S Te cl Γ (.BagUnion a b)
        (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 0, a'', b'']]) (.bag i) false
  | difference {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {a a' a'' b b' b'' : Expr}
      (ha : Encodes N S Te cl Γ a a' (.bag i) false) (oa : IsOperand N a' a'')
      (hb : Encodes N S Te cl Γ b b' (.bag i) false) (ob : IsOperand N b' b'') :
      Encodes N S Te cl Γ (.BagDifference a b)
        (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 1, a'', b'']]) (.bag i) false
  | intersection {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {a a' a'' b b' b'' : Expr}
      (ha : Encodes N S Te cl Γ a a' (.bag i) false) (oa : IsOperand N a' a'')
      (hb : Encodes N S Te cl Γ b b' (.bag i) false) (ob : IsOperand N b' b'') :
      Encodes N S Te cl Γ (.BagIntersection a b)
        (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 2, a'', b'']]) (.bag i) false
  | mult {cl : Bool} {Γ : Id → Option Kind} (i : Nat) {T : Ty} (hT : Te i T) {e e' b b' b'' : Expr} {k : Kind} (hk : BagKind S i k)
      (he : Encodes N S Te cl Γ e e' k false) (hb : Encodes N S Te cl Γ b b' (.bag i) false)
      (ob : IsOperand N b' b'') :
      Encodes N S Te cl Γ (.MultiplicityInBag e b) (.FunctionInvocation N.get [encTy N T] [e', b''])
        .int false
  | tupleNil {cl : Bool} {Γ : Id → Option Kind} {u : Bool} :
      Encodes N S Te cl Γ (.Tuple []) (.Tuple []) (.tuple []) u
  | tupleCons {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {es es' : List Expr} {k : Kind}
      {ks : List Kind} (he : Encodes N S Te cl Γ e e' k u)
      (hr : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te cl Γ (.Tuple (e :: es)) (.Tuple (e' :: es')) (.tuple (k :: ks)) u
  | tupleSelect {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {t t' : Expr} {ks : List Kind} {k : Kind}
      (i : Int) (ht : Encodes N S Te cl Γ t t' (.tuple ks) u) (hk : nthKind ks i = some k) :
      Encodes N S Te cl Γ (.TupleSelect t i) (.TupleSelect t' i) k u
  | adt {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {c s : Id} {fs : List (Id × Kind)}
      (tps tps' : List Ty) {es es' : List Expr} (hc : S.ctors c = some (s, fs))
      (htps : tps' = encTys N tps) (hnb : noBags N tps = true)
      (hi : ∀ g, S.invs s = some g → InvCall S Te cl u g tps (.adt s))
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple (fs.map Prod.snd)) u) :
      Encodes N S Te cl Γ (.ADT c tps es) (.ADT c tps' es') (.adt s) u
  | sel {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} (sel : Id) {k : Kind}
      (he : Encodes N S Te cl Γ e e' (.adt s) u)
      (hk : ∀ c fs, S.ctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' → k' = k) :
      Encodes N S Te cl Γ (.ADTSelector e sel) (.ADTSelector e' sel) k u
  | isCtor {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} (c : Id)
      (he : Encodes N S Te cl Γ e e' (.adt s) u) :
      Encodes N S Te cl Γ (.IsConstructor e c) (.IsConstructor e' c) .bool u
  | adtApp {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {c s : Id} {fs : List (Id × Kind)} {ks : List Kind}
      (tps tps' : List Ty) {es es' : List Expr} (hc : S.pctors c = some (s, fs))
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ((substFields ks fs).map Prod.snd))
        u) (htps : tps' = encTys N tps) (hnb : noBags N tps = true)
      (hi : ∀ g, S.invs s = some g → InvCall S Te cl u g tps (.app s ks)) :
      Encodes N S Te cl Γ (.ADT c tps es) (.ADT c tps' es') (.app s ks) u
  | selApp {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} {ks : List Kind} (sel : Id)
      {k : Kind} (he : Encodes N S Te cl Γ e e' (.app s ks) u)
      (hk : ∀ c fs, S.pctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' →
        substKind ks k' = k) :
      Encodes N S Te cl Γ (.ADTSelector e sel) (.ADTSelector e' sel) k u
  | isCtorApp {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} {ks : List Kind}
      (c : Id) (he : Encodes N S Te cl Γ e e' (.app s ks) u) :
      Encodes N S Te cl Γ (.IsConstructor e c) (.IsConstructor e' c) .bool u
  | callPoly {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {f : Id} {is : List Nat} {tps : List Ty}
      {ks : List Kind} {k : Kind} {es es' : List Expr} (hf : S.funs f is = some (ks, k))
      (hts : ElemTys Te is tps ∨ S.erased f = true ∧ ElemTys Te is (erase_all tps) ∧ NoFn S k)
      (hnb : noBags N tps = true) (hu : u = true → S.flat f is = true)
      (hcl : cl = true → S.total f is = true)
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te cl Γ (.FunctionInvocation f tps es) (.FunctionInvocation f (encTys N tps) es') k u
  | callAt {cl : Bool} {Γ : Id → Option Kind} {f : Id} {tps : List Ty} {ks : List Kind}
      {k : Kind} {es es' : List Expr} (hf : S.funsAt f tps = some (ks, k))
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ks) false)
      (hnb : noBags N tps = true) (hcl : cl = true → S.totalAt f tps = true) :
      Encodes N S Te cl Γ (.FunctionInvocation f tps es) (.FunctionInvocation f (encTys N tps) es') k
        false
  | mapMerge {cl : Bool} {Γ : Id → Option Kind} {f g : Id} {kk kv : Kind} {tps : List Ty}
      {m m' a a' b b' : Expr} (hS : S.merge = some (f, g)) (hl : tps.length = 2)
      (ht : ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O N (fun _ => false) Te T0 tys tys' →
        S.mergeTys T0 (erase_all (O.resolve_all tys' tps)))
      (hm : Encodes N S Te cl Γ m m' (.set kk) false)
      (ha : Encodes N S Te cl Γ a a' (.map kk kv) false)
      (hb : Encodes N S Te cl Γ b b' (.map kk kv) false) :
      Encodes N S Te cl Γ (.MapMerge m a b) (.FunctionInvocation f tps [m', a', b']) (.map kk kv)
        false
  /-- A merge of maps that the encoded program makes as the same merge of the encodings: the merge
  of related maps by related masks relates. -/
  | mapMergeOp {cl : Bool} {Γ : Id → Option Kind} {kk kv : Kind} {m m' a a' b b' : Expr}
      (hm : Encodes N S Te cl Γ m m' (.set kk) false)
      (ha : Encodes N S Te cl Γ a a' (.map kk kv) false)
      (hb : Encodes N S Te cl Γ b b' (.map kk kv) false) :
      Encodes N S Te cl Γ (.MapMerge m a b) (.MapMerge m' a' b') (.map kk kv) false
  /-- An encoded bag given to the function that drops its keys of multiplicity 0 (`Sig.drop`), at the encoding
  of the type of its elements. -/
  | drop {cl : Bool} {Γ : Id → Option Kind} {d : Id} {i : Nat} {T : Ty} {e e' : Expr} (hS : S.drop = some d)
      (hT : S.dropTys T = true)
      (ht : ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O N (fun _ => false) Te T0 tys tys' →
        erase_all (O.resolve_all tys' [T]) = [encTy N (T0 i)])
      (hp : Inox.FMono.propForm e = false) (he : Encodes N S Te cl Γ e e' (.bag i) false) :
      Encodes N S Te cl Γ e (.UninterpretedCall d [T] [e']) (.bag i) false
  /-- An encoded tuple rebuilt with the keys of multiplicity 0 dropped from the bags of some of its components. -/
  | rebuild {cl : Bool} {Γ : Id → Option Kind} {d : Id} {ks : List Kind} {Ts : List (Option Ty)} {e e' : Expr}
      {es' : List Expr} (hS : S.drop = some d) (hTs : Inox.Bags.Pairs (RebuildComp S N Te) ks Ts) (hne : Ts ≠ [])
      (hp : Inox.FMono.propForm e = false) (hl : ∀ es, e ≠ .Tuple es)
      (he : Encodes N S Te cl Γ e e' (.tuple ks) false) (hes : Inox.Bags.rebuildTuple d Ts e' = .Tuple es') :
      Encodes N S Te cl Γ e (.Tuple es') (.tuple ks) false
  | lambda {cl : Bool} {Γ : Id → Option Kind} {u cb ub : Bool}
      (hub : S.flatFns = true ∨ u = true → ub = true)
      (hcb : S.totalFns = true ∨ cl = true → cb = true) (Γ0 : List (Id × Kind)) {ps ps' : List Param}
      {body body' : Expr} {ks : List Kind} {k : Kind} (hΓ : ∀ p ∈ Γ0, Γ p.1 = some p.2)
      (hfree : ∀ p ∈ Γ0, occurs_free p.1 (.Lambda ps body) = true)
      (hfree' : ∀ p ∈ Γ0, occurs_free p.1 (.Lambda ps' body') = true)
      (hp : param_ids ps = param_ids ps')
      (hb : Encodes N S Te cb (fun x => ((param_ids ps).zip ks ++ Γ0).lookup x) body body' k ub)
      (hps : ps' = encParams N ps) (hnb : noBagPs N ps = true)
      (hty : S.cmpArgs ks = true → ArgTyAt S N Te (.TupleType (param_types ps)) (.tuple ks))
      (hlt : S.lamTys Te (param_types ps) ks) :
      Encodes N S Te cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) u
  | app {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {f f' : Expr} {es es' : List Expr} {ks : List Kind}
      {k : Kind} (hub : u = true → S.flatFns = true)
      (hcl : cl = true → S.totalFns = true) (hf : Encodes N S Te cl Γ f f' (.fn ks k) u)
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te cl Γ (.Application f es) (.Application f' es') k u
  | forall_ {cl cb : Bool} {Γ : Id → Option Kind} {u ub : Bool} (hub : u = true → ub = true)
      (hcb : cl = true ∨ S.skips = true → cb = true) {ps ps' : List Param} {body body' : Expr}
      {ks : List Kind} {kb : Kind} {b : Bool} (h2 : u = true ∨ cl = true → b = true)
      (hk : ParamsOk S N Te b Γ ps ps' ks) (hkb : TruthKind kb body ub cb)
      (hb : Encodes N S Te cb (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body'
        kb ub) :
      Encodes N S Te cl Γ (.Forall ps body) (.Forall ps' body') .prop u
  | forallUnused {cl cb : Bool} {Γ : Id → Option Kind} {u ub : Bool} (hub : u = true → ub = true)
      (hcb : cl = true ∨ S.skips = true → cb = true) {ps : List Param} {body body' : Expr}
      {kb : Kind} (hps : ∀ p ∈ ps, Inhab S Te (paramTy p))
      (hkb : TruthKind kb body ub cb)
      (hb : Encodes N S Te cb (fun x => if x ∈ param_ids ps then none else Γ x) body body'
        kb ub) :
      Encodes N S Te cl Γ (.Forall ps body) (.Forall ps body') .prop u
  | propNot {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {ka : Kind}
      (hka : TruthKind ka a u cl) (ha : Encodes N S Te cl Γ a a' ka u) :
      Encodes N S Te cl Γ (.PropNot a) (.PropNot a') .prop u
  | propImplies {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr} {ka kb : Kind}
      (hka : TruthKind ka a u cl) (ha : Encodes N S Te cl Γ a a' ka u)
      (hkb : TruthKind kb b u cl) (hb : Encodes N S Te cl Γ b b' kb u) :
      Encodes N S Te cl Γ (.PropImplies a b) (.PropImplies a' b') .prop u
  | propEquals {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr} {ka kb : Kind}
      (hka : TruthKind ka a u cl) (ha : Encodes N S Te cl Γ a a' ka u)
      (hkb : TruthKind kb b u cl) (hb : Encodes N S Te cl Γ b b' kb u) :
      Encodes N S Te cl Γ (.PropEquals a b) (.PropEquals a' b') .prop u
  | propIf {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {c c' a a' b b' : Expr} {kc ka kb : Kind}
      (hkc : TruthKind kc c u cl) (hc : Encodes N S Te cl Γ c c' kc u)
      (hka : TruthKind ka a u cl) (ha : Encodes N S Te cl Γ a a' ka u)
      (hkb : TruthKind kb b u cl) (hb : Encodes N S Te cl Γ b b' kb u) :
      Encodes N S Te cl Γ (.PropIf c a b) (.PropIf c' a' b') .prop u
  | propAndNil {cl : Bool} {Γ : Id → Option Kind} {u : Bool} :
      Encodes N S Te cl Γ (.PropAnd []) (.PropAnd []) .prop u
  | propAndCons {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {es es' : List Expr} {ka : Kind}
      (hka : TruthKind ka a u cl) (ha : Encodes N S Te cl Γ a a' ka u)
      (hr : Encodes N S Te cl Γ (.PropAnd es) (.PropAnd es') .prop u) :
      Encodes N S Te cl Γ (.PropAnd (a :: es)) (.PropAnd (a' :: es')) .prop u
  | propOrNil {cl : Bool} {Γ : Id → Option Kind} {u : Bool} :
      Encodes N S Te cl Γ (.PropOr []) (.PropOr []) .prop u
  | propOrCons {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {es es' : List Expr} {ka : Kind}
      (hka : TruthKind ka a u cl) (ha : Encodes N S Te cl Γ a a' ka u)
      (hr : Encodes N S Te cl Γ (.PropOr es) (.PropOr es') .prop u) :
      Encodes N S Te cl Γ (.PropOr (a :: es)) (.PropOr (a' :: es')) .prop u
  | propAssume {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {p p' b b' : Expr} {kp k : Kind}
      (hcl : cl = true → S.asms = true)
      (hkp : TruthKind kp p u cl) (hp : Encodes N S Te cl Γ p p' kp u)
      (hb : Encodes N S Te cl Γ b b' k u) :
      Encodes N S Te cl Γ (.PropAssume p b) (.PropAssume p' b') k u
  | uninterp {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {is : List Nat} {f : Id} {tps : List Ty}
      {ks : List Kind} {k : Kind} {es es' : List Expr} (hf : S.unint f is = some (ks, k))
      (hts : ElemTys Te is (erase_all tps)) (hnb : noBags N tps = true) (hu : u = true → S.flat f is = true)
      (hcl : cl = true → S.total f is = true)
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te cl Γ (.UninterpretedCall f tps es) (.UninterpretedCall f (encTys N tps) es') k u
  | error {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (k : Kind) : Encodes N S Te cl Γ .Error .Error k u
  | frac {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (n d : Int) :
      Encodes N S Te cl Γ (.FractionLiteral n d) (.FractionLiteral n d) (.prim .real) u
  | bvLit {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (sg : Bool) (w x : Int)
      (h : 0 ≤ x ∧ x < pow2 w) :
      Encodes N S Te cl Γ (.BVLiteral sg w x) (.BVLiteral sg w x) (.prim (.bv sg w)) u
  | div {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr} {c : Inox.Prim.PrimC}
      (ha : Encodes N S Te cl Γ a a' (.prim c) u) (hb : Encodes N S Te cl Γ b b' (.prim c) u) :
      Encodes N S Te cl Γ (.Division a b) (.Division a' b') (.prim c) u
  | toSigned {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {sg : Bool} {w : Int}
      (ha : Encodes N S Te cl Γ a a' (.prim (.bv sg w)) u) :
      Encodes N S Te cl Γ (.BVUnsignedToSigned a) (.BVUnsignedToSigned a') (.prim (.bv true w)) u
  | strLit {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (cs : List Int)
      (h : valid_chars cs = true) :
      Encodes N S Te cl Γ (.StringLiteral cs) (.StringLiteral cs) (.prim .string) u
  | strConcat {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te cl Γ a a' (.prim .string) u) (hb : Encodes N S Te cl Γ b b' (.prim .string) u) :
      Encodes N S Te cl Γ (.StringConcat a b) (.StringConcat a' b') (.prim .string) u
  | strLen {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr}
      (ha : Encodes N S Te cl Γ a a' (.prim .string) u) :
      Encodes N S Te cl Γ (.StringLength a) (.StringLength a') .int u
  | substr {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' b b' c c' : Expr}
      (ha : Encodes N S Te cl Γ a a' (.prim .string) u) (hb : Encodes N S Te cl Γ b b' .int u)
      (hc : Encodes N S Te cl Γ c c' .int u) :
      Encodes N S Te cl Γ (.SubString a b c) (.SubString a' b' c') (.prim .string) u
  | toUnsigned {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {sg : Bool} {w : Int}
      (ha : Encodes N S Te cl Γ a a' (.prim (.bv sg w)) u) :
      Encodes N S Te cl Γ (.BVSignedToUnsigned a) (.BVSignedToUnsigned a') (.prim (.bv false w)) u
  /-- The operators on primitive values, which the encoders keep: their operands are encoded at
  their kinds. -/
  | primOp {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {es es' : List Expr}
      {ks : List Inox.Prim.PrimK} {k : Inox.Prim.PrimK} (hp : Inox.Prim.PrimOp e e' es es' ks k)
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple (ks.map primKind)) u)
      {kk : Kind} (hk : kk = primKind k) : Encodes N S Te cl Γ e e' kk u
  | mapEmpty {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {kk kv : Kind} {d d' : Expr} {kt vt : Ty}
      (hkt : noBag N kt = true) (hvt : noBag N vt = true) (hd : Encodes N S Te cl Γ d d' kv u)
      (hkk : S.keyTy Te kk kt) :
      Encodes N S Te cl Γ (.FiniteMap [] d kt vt)
        (.FiniteMap [] d' (encTy N kt) (encTy N vt)) (.map kk kv) u
  /-- A literal of a map with the keys `ks` and the values `vs`, which are encoded at the kinds of
  the keys and of the values. -/
  | mapLit {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {kk kv : Kind} {ks ks' vs vs' : List Expr}
      {d d' : Expr} {kt vt : Ty} (hu : u = true → Nb S kk) (hkt : noBag N kt = true)
      (hvt : noBag N vt = true)
      (hks : Encodes N S Te cl Γ (.Tuple ks) (.Tuple ks') (.tuple (List.replicate ks.length kk)) u)
      (hvs : Encodes N S Te cl Γ (.Tuple vs) (.Tuple vs') (.tuple (List.replicate ks.length kv)) u)
      (hd : Encodes N S Te cl Γ d d' kv u) (hkk : S.keyTy Te kk kt) :
      Encodes N S Te cl Γ (.FiniteMap (List.zipWith ExprPair.ExprPair ks vs) d kt vt)
        (.FiniteMap (List.zipWith ExprPair.ExprPair ks' vs') d' (encTy N kt) (encTy N vt)) (.map kk kv) u
  | mapApply {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {kk kv : Kind} {m m' k k' : Expr}
      (hu : u = true → Nb S kk)
      (hm : Encodes N S Te cl Γ m m' (.map kk kv) u) (hk : Encodes N S Te cl Γ k k' kk u) :
      Encodes N S Te cl Γ (.MapApply m k) (.MapApply m' k') kv u
  | mapUpdated {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {kk kv : Kind} {m m' k k' w w' : Expr}
      (hu : u = true → Nb S kk)
      (hm : Encodes N S Te cl Γ m m' (.map kk kv) u) (hk : Encodes N S Te cl Γ k k' kk u)
      (hw : Encodes N S Te cl Γ w w' kv u) :
      Encodes N S Te cl Γ (.MapUpdated m k w) (.MapUpdated m' k' w') (.map kk kv) u
  | setEmpty {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (k : Kind) {t : Ty}
      (ht : noBag N t = true) :
      Encodes N S Te cl Γ (.FiniteSet [] t) (.FiniteSet [] (encTy N t)) (.set k) u
  /-- A literal of a set: its elements are encoded at the kind of the elements. -/
  | setLit {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {es es' : List Expr} {t : Ty}
      (hu : u = true → Nb S k) (ht : noBag N t = true)
      (ha : Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple (List.replicate es.length k)) u) :
      Encodes N S Te cl Γ (.FiniteSet es t) (.FiniteSet es' (encTy N t)) (.set k) u
  | setAdd {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' e e' : Expr}
      (hu : u = true → Nb S k)
      (ha : Encodes N S Te cl Γ a a' (.set k) u) (he : Encodes N S Te cl Γ e e' k u) :
      Encodes N S Te cl Γ (.SetAdd a e) (.SetAdd a' e') (.set k) u
  | member {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {e e' a a' : Expr}
      (hu : u = true → Nb S k)
      (he : Encodes N S Te cl Γ e e' k u) (ha : Encodes N S Te cl Γ a a' (.set k) u) :
      Encodes N S Te cl Γ (.ElementOfSet e a) (.ElementOfSet e' a') .bool u
  | subset {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (hu : u = true → Nb S k)
      (ha : Encodes N S Te cl Γ a a' (.set k) u) (hb : Encodes N S Te cl Γ b b' (.set k) u) :
      Encodes N S Te cl Γ (.SubsetOf a b) (.SubsetOf a' b') .bool u
  | setUnion {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (hu : u = true → Nb S k)
      (ha : Encodes N S Te cl Γ a a' (.set k) u) (hb : Encodes N S Te cl Γ b b' (.set k) u) :
      Encodes N S Te cl Γ (.SetUnion a b) (.SetUnion a' b') (.set k) u
  | setInter {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (hu : u = true → Nb S k)
      (ha : Encodes N S Te cl Γ a a' (.set k) u) (hb : Encodes N S Te cl Γ b b' (.set k) u) :
      Encodes N S Te cl Γ (.SetIntersection a b) (.SetIntersection a' b') (.set k) u
  | setDiff {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (hu : u = true → Nb S k)
      (ha : Encodes N S Te cl Γ a a' (.set k) u) (hb : Encodes N S Te cl Γ b b' (.set k) u) :
      Encodes N S Te cl Γ (.SetDifference a b) (.SetDifference a' b') (.set k) u
  | extEquals {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (hc : CmpExt S k) (ha : Encodes N S Te cl Γ a a' k u) (hb : Encodes N S Te cl Γ b b' k u) :
      Encodes N S Te cl Γ (.ExtEquals a b) (.ExtEquals a' b') .prop u
  | extMember {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (hc : CmpExt S k) (ha : Encodes N S Te cl Γ a a' k u)
      (hb : Encodes N S Te cl Γ b b' (.set k) u) :
      Encodes N S Te cl Γ (.ExtElementOfSet a b) (.ExtElementOfSet a' b') .prop u
  | extSubset {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (hc : CmpExt S k) (ha : Encodes N S Te cl Γ a a' (.set k) u)
      (hb : Encodes N S Te cl Γ b b' (.set k) u) :
      Encodes N S Te cl Γ (.ExtSubsetOf a b) (.ExtSubsetOf a' b') .prop u

/-- The kinds of the scalar types are those of the operators on primitive values. -/
theorem primKind_of_scalar {k : Kind} (h : k = .int ∨ k = .bool ∨ ∃ c, k = .prim c) :
    ∃ pk, primKind pk = k := by
  rcases h with rfl | rfl | ⟨c, rfl⟩
  · exact ⟨.int, rfl⟩
  · exact ⟨.bool, rfl⟩
  · exact ⟨.prim c, rfl⟩

section PrimOps
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {u : Bool}
  {e e' a a' b b' c c' d d' : Expr} {pa pb pc pd k : Inox.Prim.PrimK}

/-- An operator on primitive values of one operand encodes as itself on the encoding of its
operand. -/
theorem Encodes.prim1 (hp : Inox.Prim.PrimOp e e' [a] [a'] [pa] k)
    (ha : Encodes N S Te cl Γ a a' (primKind pa) u) : Encodes N S Te cl Γ e e' (primKind k) u :=
  .primOp hp (.tupleCons ha .tupleNil) rfl

/-- An operator on primitive values of two operands encodes as itself on their encodings. -/
theorem Encodes.prim2 (hp : Inox.Prim.PrimOp e e' [a, b] [a', b'] [pa, pb] k)
    (ha : Encodes N S Te cl Γ a a' (primKind pa) u) (hb : Encodes N S Te cl Γ b b' (primKind pb) u) :
    Encodes N S Te cl Γ e e' (primKind k) u :=
  .primOp hp (.tupleCons ha (.tupleCons hb .tupleNil)) rfl

/-- An operator on primitive values of three operands encodes as itself on their encodings. -/
theorem Encodes.prim3 (hp : Inox.Prim.PrimOp e e' [a, b, c] [a', b', c'] [pa, pb, pc] k)
    (ha : Encodes N S Te cl Γ a a' (primKind pa) u) (hb : Encodes N S Te cl Γ b b' (primKind pb) u)
    (hc : Encodes N S Te cl Γ c c' (primKind pc) u) : Encodes N S Te cl Γ e e' (primKind k) u :=
  .primOp hp (.tupleCons ha (.tupleCons hb (.tupleCons hc .tupleNil))) rfl

/-- An operator on primitive values of four operands encodes as itself on their encodings. -/
theorem Encodes.prim4 (hp : Inox.Prim.PrimOp e e' [a, b, c, d] [a', b', c', d'] [pa, pb, pc, pd] k)
    (ha : Encodes N S Te cl Γ a a' (primKind pa) u) (hb : Encodes N S Te cl Γ b b' (primKind pb) u)
    (hc : Encodes N S Te cl Γ c c' (primKind pc) u) (hd : Encodes N S Te cl Γ d d' (primKind pd) u) :
    Encodes N S Te cl Γ e e' (primKind k) u :=
  .primOp hp (.tupleCons ha (.tupleCons hb (.tupleCons hc (.tupleCons hd .tupleNil)))) rfl

end PrimOps

/-- The type `t` that a value of the input has in it, and what the value has in the encoded program:
its encoding or itself, up to refinements. -/
def TyEnc (N : Names) (t t' : Ty) : Prop :=
  erase t' = encTy N (erase t) ∧ (erase t' = erase t ∨ noBag N (erase t) = true)

/-- The value of a literal that functions may have as their body without being admitted
(`inert_expr`), and its kind. -/
def constVal : Expr → Option (Value × Kind)
  | .IntegerLiteral n => some (.IntV n, .int)
  | .BooleanLiteral b => some (.BoolV b, .bool)
  | .UnitLiteral => some (.UnitV, .prim .unit)
  | _ => none

/-- The value `v` of the input and the value `v'` of the encoded program are of the kind `k`
and the same, up to the bags in them, which `v'` has the encodings of. The elements `i` of bags relate
by `R i`, and `E i` is their equality. Functions are the same
when the body of one is what the encoder makes of the body of the other and the values of
their variables are the same in this sense. The values of the type parameters that aren't types of
elements are the same. -/
inductive Rel (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) :
    Kind → Value → Value → Prop where
  | elem (i : Nat) (v v' : Value) (h : R i v v') : Rel O P N R E T0 S (.elem i) v v'
  | int (n : Int) : Rel O P N R E T0 S .int (.IntV n) (.IntV n)
  | bool (b : Bool) : Rel O P N R E T0 S .bool (.BoolV b) (.BoolV b)
  | bag (i : Nat) (t : Ty) (xs : List BagEntry) (c : Id) (args : List Value)
      (hxs : Canon (E i) (Dom (R i)) xs)
      (henc : Enc O P N (R i) (E i) xs (.ADTV c [encTy N (T0 i)] args))
      (hc : c = N.node ∨ c = N.elem ∨ c = N.leaf) (ht : erase t = erase (T0 i))
      (hto : TreeOf N (encTy N (T0 i)) (.ADTV c [encTy N (T0 i)] args)) (hfo : S.foElem i = true) :
      Rel O P N R E T0 S (.bag i) (.BagV t xs)
        (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])
  | tupleNil : Rel O P N R E T0 S (.tuple []) (.TupleV []) (.TupleV [])
  | tupleCons {k : Kind} {ks : List Kind} {v v' : Value} {vs vs' : List Value}
      (h : Rel O P N R E T0 S k v v')
      (hr : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) :
      Rel O P N R E T0 S (.tuple (k :: ks)) (.TupleV (v :: vs)) (.TupleV (v' :: vs'))
  | adt {c s : Id} {fs : List (Id × Kind)} {tps tps' : List Ty} {vs vs' : List Value}
      (h : S.ctors c = some (s, fs))
      (hr : Rel O P N R E T0 S (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV vs'))
      (htps : tps' = tps ∧ encTys N tps = tps ∨ tps' = encTys N tps ∧ noBags N tps = true) :
      Rel O P N R E T0 S (.adt s) (.ADTV c tps vs) (.ADTV c tps' vs')
  | closure {Te : Nat → Ty → Prop} {cb ub : Bool} (hub : S.flatFns = true → ub = true)
      (hcb : S.totalFns = true → cb = true)
      (Γ0 : List (Id × Kind)) {ps ps' : List Param} {body body' : Expr}
      {ks : List Kind} {k : Kind} {tys tys' : List TypeBinding} {vars vars' : List Binding}
      {vs vs' : List Value} (hp : param_ids ps = param_ids ps')
      (hT : TysAt O N S.quant Te T0 tys tys')
      (hb : Encodes N S Te cb (fun x => ((param_ids ps).zip ks ++ Γ0).lookup x) body body' k ub)
      (hr : Rel O P N R E T0 S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs'))
      (hv : (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok)
      (hv' : (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok)
      (hps : ps' = encParams N ps) (hnb : noBagPs N ps = true)
      (hty : S.cmpArgs ks = true → ArgTy S N (fun i T => T = T0 i)
        (erase (O.resolve tys (.TupleType (param_types ps)))) (.tuple ks)) :
      Rel O P N R E T0 S (.fn ks k) (.ClosureV ps body (.Env tys vars))
        (.ClosureV ps' body' (.Env tys' vars'))
  /-- Functions of the same constant relate where their parameters are of types that relate: the
  encoded program has those that no function of the input encodes to. -/
  | const {b : Expr} {w : Value} {k k0 : Kind} (hb : constVal b = some (w, k0))
      (hw : Rel O P N R E T0 S k w w) {ks : List Kind}
      {ps ps' : List Param} {tys tys' : List TypeBinding} {vars vars' : List Binding}
      (hp : param_ids ps = param_ids ps')
      (ht : erase_all (O.resolve_all tys' (param_types ps')) =
        encTys N (erase_all (O.resolve_all tys (param_types ps))))
      (hty : S.cmpArgs ks = true → ArgTy S N (fun i T => T = T0 i)
        (erase (O.resolve tys (.TupleType (param_types ps)))) (.tuple ks)) :
      Rel O P N R E T0 S (.fn ks k) (.ClosureV ps b (.Env tys vars))
        (.ClosureV ps' b (.Env tys' vars'))
  | prim (c : Inox.Prim.PrimC) (v : Value) (h : c.has v = true) :
      Rel O P N R E T0 S (.prim c) v v
  | other (a : Id) (n : Int) : Rel O P N R E T0 S (.other a) (.GenericV a n) (.GenericV a n)
  | app {c s : Id} {fs : List (Id × Kind)} {ks : List Kind} {tps tps' : List Ty}
      {vs vs' : List Value} (h : S.pctors c = some (s, fs))
      (hr : Rel O P N R E T0 S (.tuple ((substFields ks fs).map Prod.snd)) (.TupleV vs)
        (.TupleV vs')) (htps : tps' = encTys N tps) (hnb : noBags N tps = true) :
      Rel O P N R E T0 S (.app s ks) (.ADTV c tps vs) (.ADTV c tps' vs')
  | map {kk kv : Kind} (kt kt' vt vt' : Ty) (xs xs' : List MapEntry) (d d' : Value)
      (hl : xs.length = xs'.length)
      (hks : ∀ k w k' w', (MapEntry.MapEntry k w, MapEntry.MapEntry k' w') ∈ xs.zip xs' →
        Rel O P N R E T0 S kk k k')
      (hws : ∀ k w k' w', (MapEntry.MapEntry k w, MapEntry.MapEntry k' w') ∈ xs.zip xs' →
        Rel O P N R E T0 S kv w w')
      (hd : Rel O P N R E T0 S kv d d') (hkt : TyEnc N kt kt') (hvt : TyEnc N vt vt')
      (hkk : S.keyTy (fun i T => T = T0 i) kk (erase kt)) :
      Rel O P N R E T0 S (.map kk kv) (.MapV kt vt xs d) (.MapV kt' vt' xs' d')
  | set {k : Kind} (t t' : Ty) (xs xs' : List Value) (hl : xs.length = xs'.length)
      (h : ∀ x x', (x, x') ∈ xs.zip xs' → Rel O P N R E T0 S k x x') (ht : TyEnc N t t') :
      Rel O P N R E T0 S (.set k) (.SetV t xs) (.SetV t' xs')
  /-- A proposition relates to what the encoder makes of it, captured in environments whose type
  bindings relate and whose values of the variables relate. -/
  | prop {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {u : Bool} (p p' : Expr) {env env' : Env}
      (he : Encodes N S Te cl Γ p p' .prop u) (hcl : S.asms = true → cl = true)
      (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
      (hd : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v')
      (hr : ∀ x k v v', Γ x = some k → lookup_var (env_vars env) x = .Ok v →
        lookup_var (env_vars env') x = .Ok v' → Rel O P N R E T0 S k v v') :
      Rel O P N R E T0 S .prop (.PropV p (capture env p)) (.PropV p' (capture env' p'))

/-- The names of parameters. -/
def paramNames : List Param → List Id
  | [] => []
  | .Param x _ :: rest => x :: paramNames rest

/-- The program has the constructor `c` of the sort `s`, a sort with the invariant that `I` gives and
the equality that `Q` gives (none by default), with the fields `fs`. -/
def CtorIn (I : Id → Option Id) (c s : Id) (fs : List (Id × Kind)) (P : Program)
    (Q : Id → Option Id := fun _ => none) : Prop :=
  match P with
  | .Program _ cs ss _ _ _ => ∃ params tps, lookup_ctor cs c = .Ok (.Constructor c s params) ∧
      paramNames params = fs.map Prod.fst ∧ lookup_sort ss s = .Ok (.Sort s tps (I s) (Q s))

/-- The sorts with an equality (`S.eqs`), such as quotients, compare their values that relate by `D`
with an equivalence, alike in both programs: from some fuel on, the input gives a Boolean on any two
of them, `true` on one and itself, symmetrically and transitively, and the encoded program gives the
same Boolean on what they relate to, and conversely. -/
structure QuotEqs (O : Oracle) (Ps P : Program) (S : Sig) (D : Kind → Value → Value → Prop) :
    Prop where
  total : ∀ s, S.eqs s ≠ none → ∀ a a' b b', D (.adt s) a a' → D (.adt s) b b' →
    ∃ r, Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) r
  refl : ∀ s, S.eqs s ≠ none → ∀ a a', D (.adt s) a a' →
    Inox.Quotient.Ev (fun n => O.value_eq Ps n a a) true
  symm : ∀ s, S.eqs s ≠ none → ∀ a a' b b', D (.adt s) a a' → D (.adt s) b b' →
    Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) true →
      Inox.Quotient.Ev (fun n => O.value_eq Ps n b a) true
  trans : ∀ s, S.eqs s ≠ none → ∀ a a' b b' c c', D (.adt s) a a' → D (.adt s) b b' →
    D (.adt s) c c' → Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) true →
      Inox.Quotient.Ev (fun n => O.value_eq Ps n b c) true →
        Inox.Quotient.Ev (fun n => O.value_eq Ps n a c) true
  same : ∀ s, S.eqs s ≠ none → ∀ a a' b b', D (.adt s) a a' → D (.adt s) b b' → ∀ r,
    Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) r ↔
      Inox.Quotient.Ev (fun n => O.value_eq P n a' b') r
  /-- On sorts without bags in them (`B`), with the same fuel. -/
  fuel : ∀ s, S.eqs s ≠ none → ∀ B, S.nb B → B s = true → ∀ a a' b b' n r, D (.adt s) a a' →
    D (.adt s) b b' → O.value_eq Ps n a b = .Ok r → O.value_eq P n a' b' = .Ok r

/-- No sort has an equality. -/
theorem QuotEqs.ofNone {O : Oracle} {Ps P : Program} {S : Sig} {D : Kind → Value → Value → Prop}
    (h : ∀ s, S.eqs s = none) : QuotEqs O Ps P S D where
  total s hs := absurd (h s) hs
  refl s hs := absurd (h s) hs
  symm s hs := absurd (h s) hs
  trans s hs := absurd (h s) hs
  same s hs := absurd (h s) hs
  fuel s hs := absurd (h s) hs

/-- The sorts with an equality compare their values with an equivalence where they compare those of
a larger relation with one. -/
theorem QuotEqs.mono {O : Oracle} {Ps P : Program} {S : Sig} {D D' : Kind → Value → Value → Prop}
    (h : QuotEqs O Ps P S D') (hD : ∀ s, S.eqs s ≠ none → ∀ a a', D (.adt s) a a' → D' (.adt s) a a') :
    QuotEqs O Ps P S D where
  total s hs a a' b b' ha hb := h.total s hs a a' b b' (hD s hs _ _ ha) (hD s hs _ _ hb)
  refl s hs a a' ha := h.refl s hs a a' (hD s hs _ _ ha)
  symm s hs a a' b b' ha hb := h.symm s hs a a' b b' (hD s hs _ _ ha) (hD s hs _ _ hb)
  trans s hs a a' b b' c c' ha hb hc :=
    h.trans s hs a a' b b' c c' (hD s hs _ _ ha) (hD s hs _ _ hb) (hD s hs _ _ hc)
  same s hs a a' b b' ha hb := h.same s hs a a' b b' (hD s hs _ _ ha) (hD s hs _ _ hb)
  fuel s hs B hB hb a a' b b' n r ha hb' := h.fuel s hs B hB hb a a' b b' n r (hD s hs _ _ ha) (hD s hs _ _ hb')

/-- The sorts with an equality compare their values with an equivalence for a signature with the same
equalities and with sorts without bags of the other. -/
theorem QuotEqs.sig {O : Oracle} {Ps P : Program} {S S' : Sig} {D : Kind → Value → Value → Prop}
    (h : QuotEqs O Ps P S' D) (he : ∀ s, S.eqs s = S'.eqs s) (hn : ∀ B, S.nb B → S'.nb B) :
    QuotEqs O Ps P S D where
  total s hs := h.total s (he s ▸ hs)
  refl s hs := h.refl s (he s ▸ hs)
  symm s hs := h.symm s (he s ▸ hs)
  trans s hs := h.trans s (he s ▸ hs)
  same s hs := h.same s (he s ▸ hs)
  fuel s hs B hB := h.fuel s (he s ▸ hs) B (hn B hB)

/-- The program interprets the uninterpreted function `f` at the type arguments `tps`. -/
def InterpIn (f : Id) (tps : List Ty) (params : List Id) (body : Expr) : Program → Prop
  | .Program _ _ _ is _ _ =>
    ∃ pts r, lookup_interpretation is f tps = .Ok (.Interpretation f tps params pts r body)

/-- The program has no interpretation of the uninterpreted function `f` at the type arguments `tps`:
its calls there are stuck. -/
def NoInterp (f : Id) (tps : List Ty) : Program → Prop
  | .Program _ _ _ is _ _ => lookup_interpretation is f tps = .Stuck

/-- The program has the function `f` of the encoder of merges of maps, whose body calls the
uninterpreted function `g`, which it interprets as the merge at the type arguments `M`. -/
def MergeIn (f g : Id) (M : List Ty → Prop) (Q : Program) : Prop :=
  ∃ (A B x y z q0 q1 q2 : Id), A ≠ B ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧
    FunIn f [A, B] [x, y, z] (.UninterpretedCall g [.TypeParameter A, .TypeParameter B]
      [.Variable x, .Variable y, .Variable z]) Q ∧
    ∀ tps, M tps → InterpIn g tps [q0, q1, q2] (.MapMerge (.Variable q0) (.Variable q1) (.Variable q2)) Q

/-- The extensional equality of `a` and `b` in the input and that of `a'` and `b'` in the encoded
program are determined, and are the same: their definitions are, with any answers that agree with
determination. -/
def SameExt (O : Oracle) (Ps P : Program) (a a' b b' : Value) : Prop :=
  ∀ qa qa', O.Consistent qa → O.Consistent qa' →
    O.rhsWith qa (.ext_equal Ps a b) = O.rhsWith qa' (.ext_equal P a' b')

/-- The values `a` and `b` of the input are the same, at each depth, with its answers, where `a'` and
`b'` are in the encoded program, with any answers consistent with determination. -/
def SameUp (O : Oracle) (Ps P : Program) (a a' b b' : Value) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ d, same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b'

/-- The program compares functions by their values. -/
def ComparesFns : Program → Prop
  | .Program _ _ _ _ eq _ => eq = .ExtensionalEquality

/-- Values that relate, of the kinds that the input may compare extensionally, are equal in the
input where their encodings are. -/
def ExtAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) : Prop :=
  ∀ {k : Kind}, CmpExt S k → ∀ {a a' b b' : Value}, Rel O P N R E T0 S k a a' →
    Rel O P N R E T0 S k b b' → SameExt O Ps P a a' b b'

/-- The types of the keys of maps of types of `PureTy`, flat types but the floating-point numbers, are
types of keys of their kinds (`Sig.keyTy`). -/
def KeyPure (S : Sig) (T0 : Nat → Ty) : Prop :=
  ∀ k, FlatTy k → flatKey k = true → S.keyTy (fun i T => T = T0 i) (pureKind S.paramKind k) (erase k)

theorem flat_closed : ∀ {t : Ty}, FlatTy t → closedTy t = true
  | _, .int => rfl
  | _, .bool => rfl
  | _, .prim h => by cases h <;> rfl
  | _, .refine h => by simp only [closedTy]; exact flat_closed h

/-- The input counts the values of the type `t` as `n`, capped at the bound it is asked for, and no
list of values of `K` that are pairwise not equal in `Ps` is longer than `n`. -/
def KeyBound (O : Oracle) (Ps : Program) (K : Value → Prop) (t : Ty) : Prop :=
  match Ps with
  | .Program _ cs ss _ _ _ => ∃ n : Int,
      (∀ c, 0 < c → bounded_count ss cs c (erase t) = some (Semantics.min n c)) ∧
      ∀ L : List Value, (∀ x ∈ L, K x) →
        L.Pairwise (fun a b => ¬ ∃ fuel, O.value_eq Ps fuel a b = .Ok true) → (L.length : Int) ≤ n

/-- The input counts the types of the keys of each kind alike, and as infinite, or no fewer than the
keys of the kind that are pairwise not equal: the comparison of the maps of the kind is then an
equivalence. -/
def KeyMaps (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) : Prop :=
  ∀ kk, Fo S kk → ∀ t u, S.keyTy (fun i T => T = T0 i) kk t → S.keyTy (fun i T => T = T0 i) kk u →
    sameCount Ps Ps t u ∧ (keysInf Ps t = true ∨ KeyBound O Ps (Dom (Rel O P N R E T0 S kk)) t)

theorem KeyBound.mono {O : Oracle} {Ps : Program} {K K' : Value → Prop} {t : Ty} (hK : ∀ x, K' x → K x)
    (h : KeyBound O Ps K t) : KeyBound O Ps K' t := by
  cases Ps
  obtain ⟨n, hc, hb⟩ := h
  exact ⟨n, hc, fun L hL => hb L fun x hx => hK x (hL x hx)⟩

/-- `KeyMaps` for fewer keys of the kinds without functions, and for another signature with the same types of
keys. -/
theorem KeyMaps.mono {O : Oracle} {Ps P P' : Program} {N : Names} {R R' : Nat → Value → Value → Prop}
    {E E' : Nat → Value → Value → Bool} {T0 T0' : Nat → Ty} {S S' : Sig}
    (h : KeyMaps O Ps P N R E T0 S) (hfo : ∀ k, Fo S' k → Fo S k)
    (hk : ∀ k t, S'.keyTy (fun i T => T = T0' i) k t → S.keyTy (fun i T => T = T0 i) k t)
    (hD : ∀ k, Fo S' k → ∀ v, Dom (Rel O P' N R' E' T0' S' k) v → Dom (Rel O P N R E T0 S k) v) :
    KeyMaps O Ps P' N R' E' T0' S' := fun k hk' t u ht hu =>
  let ⟨h1, h2⟩ := h k (hfo k hk') t u (hk _ _ ht) (hk _ _ hu)
  ⟨h1, h2.imp_right (.mono (hD k hk'))⟩

open Classical in
/-- What the theorems assume of the program `Ps` of the input and of the encoded program `P`,
other than of their functions: `P` defines the datatype of the encoder as the encoder does,
both have the same equality on the elements and on the values of other type parameters, and
the constructors of the signature, and `P` has the function of the encoder of merges of maps. -/
structure BaseCore (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (inv bi eq b1 b2 : Id) :
    Prop where
  sound : O.Sound
  typing : O.Answered
  names : N.Distinct
  bags : HasBags N P
  sort : HasSort N inv bi P
  wrap : HasWrap N eq P
  /-- The datatypes of the encoder have no constructors but its own. -/
  onlyTrees : OnlyTrees N P
  onlyWrap : OnlyWrap N P
  equals : HasEquals N eq b1 b2 P
  h12 : b1 ≠ b2
  /-- The encoded program counts the types as the input does (`map_eq_count`). -/
  counts : CountsKept N Ps P
  keyS : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R i)) (E i)
  /-- Where no sort has an equality, the input compares the elements with any fuel, which the
  converse of the encoding with the same fuel needs (`Inox/EncodedBack.lean`). -/
  keyT : (∀ s, S.eqs s = none) → ∀ i, S.foElem i = true → KeyAll O Ps (Dom (R i)) (E i)
  key : ∀ i, S.foElem i = true → KeyRel O P (R i) (E i)
  /-- The equality of the elements `S.flatElem` needs no more fuel in the encoded program. -/
  flat : ∀ i, S.foElem i = true → S.flatElem i = true → ∀ a a' b b', R i a a' → R i b b' →
    ∀ fuel r, O.value_eq Ps fuel a b = .Ok r → O.value_eq P fuel a' b' = .Ok r
  ctorS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs
  ctor : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs
  pctorS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps
  merge : ∀ f g, S.merge = some (f, g) → MergeIn f g (S.mergeTys T0) P
  pctor : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs P
  /-- No closure is an element of a bag, whose equality would be undefined. -/
  noClosure : ∀ i, S.foElem i = true → ∀ v v', R i v v' →
    contains_function v = false ∧ contains_function v' = false
  /-- The other elements are only passed around: they are closures, or values of type parameters. -/
  passed : ∀ i, S.foElem i = false → ∀ v v', R i v v' → Passed v v'
  /-- The elements that quantifiers range over, and the elements in their kinds and in the kind of
  the type parameters of sorts, are first-order. -/
  quantFo : ∀ i, S.quant i = true → S.foElem i = true ∧ elemsFo S.foElem (S.elemKind i) = true
  paramFo : elemsFo S.foElem S.paramKind = true
  erased : ∀ i, erase (T0 i) = T0 i
  /-- The types of the elements don't use the datatype of the encoder. -/
  noBag : ∀ i, noBag N (T0 i) = true
  /-- Values are elements where they relate at the kind of the elements. -/
  kindR : ∀ i, S.foElem i = true → ∀ v v', Rel O P N R E T0 S (S.elemKind i) v v' → R i v v'
  relK : ∀ i, S.foElem i = true → ∀ v v', R i v v' → Rel O P N R E T0 S (S.elemKind i) v v'
  /-- The equality of the values without functions is an equivalence. -/
  keyK : ∀ k, Fo S k → ∃ E', KeyEq O Ps (Dom (Rel O P N R E T0 S k)) E'
  sortsS : SortsIn S.sorts S.invs Ps
  sortsP : SortsIn S.sorts S.invs P
  /-- The sorts with an equality compare their values with an equivalence, alike in both programs. -/
  quot : QuotEqs O Ps P S (Rel O P N R E T0 S)
  /-- The types of keys of each kind at the types of the elements (`KeyAt`). -/
  keyAt : KeyAt O N S T0
  /-- The maps of each kind compare with an equivalence (`KeyMaps`). -/
  keyMaps : KeyMaps O Ps P N R E T0 S
  /-- The keys of maps of types of `PureTy` are of types of keys of their kinds (`KeyPure`). -/
  keyPure : KeyPure S T0
  /-- The sorts with an equality have no functions in them. -/
  quotFo : ∀ s, S.eqs s ≠ none → Fo S (.adt s)
  /-- The types of the elements have no type parameters that an environment binds. -/
  closed : ∀ i, O.resolve [] (T0 i) = T0 i
  /-- The extensional equality of the elements is the same in both programs. -/
  ext : ∀ i, S.foElem i = true → ∀ a a' b b', R i a a' → R i b b' → SameExt O Ps P a a' b b'
  /-- Elements that relate are the same in the input where their encodings are, and where `E` says
  they are equal. -/
  same : ∀ i, S.foElem i = true → ∀ a a' b b', R i a a' → R i b b' → SameUp O Ps P a a' b b'
  sameS : ∀ i, S.foElem i = true → ∀ a b, Dom (R i) a → Dom (R i) b → ∀ d, 0 < d →
    same_upto_with O O.answer Ps d a b = E i a b
  /-- Where the input may compare functions, both programs compare them by their values, or neither
  does. -/
  funEq : (∃ ks, S.cmpArgs ks = true) → (ComparesFns Ps ↔ ComparesFns P)
  /-- The types of the elements are as the signature says. -/
  elemTys : S.elemTys T0

/-- The variables `Γ` have values that relate, at their kinds, in the environments `vars` and `vars'`. -/
def RelEnv (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind))
    (vars vars' : List Binding) : Prop :=
  ∀ y k, Γ.lookup y = some k → ∃ v v', lookup_var vars y = .Ok v ∧ lookup_var vars' y = .Ok v' ∧
    Rel O P N R E T0 S k v v'

/-- The variables of `Γ` and the variable `x` of the kind `k` have values that relate where those of `Γ` do and
the values of `x` do. -/
theorem RelEnv.cons {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {Γ : List (Id × Kind)} {vars vars' : List Binding}
    (h : RelEnv O P N R E T0 S Γ vars vars') {x : Id} {k : Kind} {v v' : Value}
    (hv : Rel O P N R E T0 S k v v') :
    RelEnv O P N R E T0 S ((x, k) :: Γ) (.Binding x v :: vars) (.Binding x v' :: vars') := by
  intro y ky hy
  by_cases e : y = x
  · subst e
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hy
    subst hy
    exact ⟨v, v', by simp [lookup_var], by simp [lookup_var], hv⟩
  · have hne : (y == x) = false := by simpa using e
    simp only [List.lookup_cons, hne] at hy
    obtain ⟨w, w', h1, h2, h3⟩ := h y ky hy
    exact ⟨w, w', by simp [lookup_var, e, h1], by simp [lookup_var, e, h2], h3⟩

theorem RelEnv.nil {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} (vars vars' : List Binding) : RelEnv O P N R E T0 S [] vars vars' :=
  fun _ _ h => by cases h

/-- What a call of a function `f` of `Sig.erased` at type arguments and at their erasures asks: the
oracle and the relations of the elements and their equalities respect the equivalence of values, and
the calls of `f` give equivalent values in both programs, under any assignment. -/
def ErasedFn (O : Oracle) (Ps P : Program) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (S : Sig) (f : Id) : Prop :=
  O.Respects ∧
    (∀ i, S.foElem i = true → ∀ a b a' b', R i a b → Inox.Equivalent.EV a a' →
      Inox.Equivalent.EV b b' → R i a' b') ∧
    (∀ i, S.foElem i = true → ∀ a b a' b', Inox.Equivalent.EV a a' → Inox.Equivalent.EV b b' →
      E i a' b' = E i a b) ∧
    ∀ A, Inox.TypeFree.CallsErased A noGraph O Ps f ∧ Inox.TypeFree.CallsErased A noGraph O P f

/-- What the theorems assume of the programs and of the elements of bags: `BaseCore`, and that the
types of elements that quantifiers range over have the same values in both programs. -/
structure Base (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (inv bi eq b1 b2 : Id) :
    Prop extends BaseCore O Ps P N R E T0 S inv bi eq b1 b2 where
  /-- The values of the types of elements that quantifiers range over relate. -/
  typed : ∀ i, S.quant i = true → ElemAlike O Ps P N (R i) (T0 i)
  /-- These types have values, unless their kind says that they may have none. -/
  inhab : ∀ i, S.quant i = true → inhKind (S.elemKind i) = true →
    ∃ v, O.has_type Ps (.Env [] []) v (T0 i) = true
  /-- A predicate that refines a type and what the encoder makes of it have the same truth, which is
  well-founded, on values that relate, where the variables before them that they may mention relate. -/
  refined : ∀ Te Γ k x p p', S.refine Te Γ k x p p' → ∀ tys tys', TysAt O N S.quant Te T0 tys tys' →
    ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → ∀ v v', Rel O P N R E T0 S k v v' →
      O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
      O.holds Ps (.Env tys (.Binding x v :: vars)) p =
        O.holds P (.Env tys' (.Binding x v' :: vars')) p'
  /-- The program interprets the function that drops the keys of multiplicity 0 from the encodings of bags at the
  types of `dropTys`, which have no type parameters and no refinements. -/
  drop : ∀ d, S.drop = some d → ∃ walk, ∀ T, S.dropTys T = true →
    HasDrop N walk d (innerOf N d S.dropTys T) T P ∧ closedTy T = true ∧ erase T = T := by intro d h; simp_all
  /-- Where the function that drops the keys of multiplicity 0 also drops them from the keys of the bags of elements
  `i`, which are the encoder's bags of elements `A`, the elements `i` are bags of elements whose encoding is `A`. -/
  dropKey : ∀ d, S.drop = some d → ∀ i, S.foElem i = true → ∀ A, innerOf N d S.dropTys (encTy N (T0 i)) = some (d, A) →
    ∃ j, S.elemKind i = .bag j ∧ encTy N (T0 j) = A := by intro d h; simp_all
  /-- The functions that the encoding calls at type arguments whose erasures are of elements. -/
  erasedFns : ∀ f, S.erased f = true → ErasedFn O Ps P R E S f := by intro f h; exact nomatch h

/-- `Base.refined` for the predicates that mention no variable before their own. -/
theorem Base.refined0 {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {Te : Nat → Ty → Prop} {k : Kind} {x : Id}
    {p p' : Expr} (hp : S.refine Te [] k x p p') {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') (vars vars' : List Binding) (v v' : Value)
    (hv : Rel O P N R E T0 S k v v') :
    O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
      O.holds Ps (.Env tys (.Binding x v :: vars)) p =
        O.holds P (.Env tys' (.Binding x v' :: vars')) p' :=
  hB.refined Te [] k x p p' hp tys tys' hT vars vars' (fun _ _ h => by cases h) v v' hv

/-- What the theorems assume in `Base` for the equality of values that relate. -/
structure EqBase (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (eq b1 b2 : Id) : Prop where
  sound : O.Sound
  names : N.Distinct
  bags : HasBags N P
  wrap : HasWrap N eq P
  equals : HasEquals N eq b1 b2 P
  h12 : b1 ≠ b2
  keyS : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R i)) (E i)
  /-- Where no sort has an equality, the input compares the elements with any fuel, which the
  converse of the encoding with the same fuel needs (`Inox/EncodedBack.lean`). -/
  keyT : (∀ s, S.eqs s = none) → ∀ i, S.foElem i = true → KeyAll O Ps (Dom (R i)) (E i)
  key : ∀ i, S.foElem i = true → KeyRel O P (R i) (E i)
  flat : ∀ i, S.foElem i = true → S.flatElem i = true → ∀ a a' b b', R i a a' → R i b b' →
    ∀ fuel r, O.value_eq Ps fuel a b = .Ok r → O.value_eq P fuel a' b' = .Ok r
  passed : ∀ i, S.foElem i = false → ∀ v v', R i v v' → Passed v v'
  ctorS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs
  ctor : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs
  pctorS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps
  pctor : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs P
  quot : QuotEqs O Ps P S (Rel O P N R E T0 S)
  /-- The maps of each kind compare with an equivalence (`KeyMaps`). -/
  keyMaps : KeyMaps O Ps P N R E T0 S
  /-- The keys of maps of types of `PureTy` are of types of keys of their kinds (`KeyPure`). -/
  keyPure : KeyPure S T0
  /-- The encoded program counts the types as the input does (`map_eq_count`). -/
  counts : CountsKept N Ps P

theorem BaseCore.eqs {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
    {inv bi eq b1 b2 : Id} (h : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) :
    EqBase O Ps P N R E T0 S eq b1 b2 where
  sound := h.sound
  names := h.names
  bags := h.bags
  wrap := h.wrap
  equals := h.equals
  h12 := h.h12
  keyS := h.keyS
  keyT := h.keyT
  key := h.key
  flat := h.flat
  passed := h.passed
  ctorS := h.ctorS
  ctor := h.ctor
  pctorS := h.pctorS
  pctor := h.pctor
  quot := h.quot
  keyMaps := h.keyMaps
  keyPure := h.keyPure
  counts := h.counts

theorem simple_leaf_wf {O : Oracle} {P : Program} {T0 : Ty} (hs : ElemTy O P T0) (v : Value) :
    O.WF (.has_type P (.Env [] []) v T0) := hs.wf [] [] T0 v hs.nil

theorem tparam_wf {O : Oracle} {P : Program} {N : Names} {T0 : Ty} (hs : ElemTy O P T0)
    (bs : List Binding) (v : Value) :
    O.WF (.has_type P (.Env (bind_types [N.T] [T0] []) bs) v (.TypeParameter N.T)) := by
  obtain ⟨β, d⟩ := simple_leaf_wf (O := O) (P := P) hs v
  exact ⟨β, Oracle.Det.tparam (env := .Env (bind_types [N.T] [T0] []) bs) (y := N.T)
    (by simp [bind_types, env_types, lookup_type]) d⟩

theorem params_tparam_wf {O : Oracle} {P : Program} {N : Names} {T0 : Ty} (hs : ElemTy O P T0)
    (bs : List Binding) (vs : List Value) :
    O.WF (.params_have_types P (.Env (bind_types [N.T] [T0] []) bs) vs
      [.Param N.x (.TypeParameter N.T)]) := by
  cases vs with
  | nil => wf_leaf
  | cons v rest =>
    obtain ⟨β, h⟩ := tparam_wf (O := O) (P := P) (N := N) hs bs v
    exact wf_params_cons h fun _ => by cases rest <;> wf_leaf

/-- Discharges the well-foundedness of the typing questions of simple types. -/
macro "ewf" : tactic => `(tactic| first | wf_leaf | assumption | exact tparam_wf ‹_› _ _ | exact params_tparam_wf ‹_› _ _ | exact simple_leaf_wf ‹_› _ | exact tparam_wf (by assumption) _ _ | exact tparam_wf ‹Base _ _ _ _ _ _ _ _ _ _ _ _ _ _›.elemTy _ _ | exact params_tparam_wf ‹Base _ _ _ _ _ _ _ _ _ _ _ _ _ _›.elemTy _ _ | exact simple_leaf_wf ‹Base _ _ _ _ _ _ _ _ _ _ _ _ _ _›.elemTy _ | exact simple_leaf_wf ‹Base _ _ _ _ _ _ _ _ _ _ _ _ _ _›.elemTyS _)

section Values
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool}
  {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id} {fuel : Int}

/-- The equality of values with more fuel. -/
theorem ve_up {O : Oracle} (hO : O.Sound) {Q : Program} {n m : Int} (h : n ≤ m) :
    ∀ a b, Inox.Bridge.VeLe O Q n m a b := fun a b => Inox.Bridge.value_eq_mono_all hO h a b

theorem sort_equality_ctorQ {c s : Id} {fs : List (Id × Kind)} {Q : Program}
    {I F : Id → Option Id} (h : CtorIn I c s fs Q F) : sort_equality Q c = F s := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tps, hc, _, hs⟩ := h
  simp [sort_equality, hc, hs]

theorem sort_equality_ctor {c s : Id} {fs : List (Id × Kind)} {Q : Program}
    {I : Id → Option Id} (h : CtorIn I c s fs Q) : sort_equality Q c = none :=
  sort_equality_ctorQ h

/-- A constructor of a sort without an equality. -/
theorem CtorIn.noEq {c s : Id} {fs : List (Id × Kind)} {Q : Program} {I F : Id → Option Id}
    (h : CtorIn I c s fs Q F) (hs : F s = none) : CtorIn I c s fs Q := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tps, hc, hp, h⟩ := h
  exact ⟨params, tps, hc, hp, hs ▸ h⟩

/-- A constructor of a sort without an equality, in a signature that may give it one. -/
theorem CtorIn.ofNoEq {c s : Id} {fs : List (Id × Kind)} {Q : Program} {I F : Id → Option Id}
    (h : CtorIn I c s fs Q) (hs : F s = none) : CtorIn I c s fs Q F := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tps, hc, hp, h⟩ := h
  exact ⟨params, tps, hc, hp, hs ▸ h⟩

/-- Sets whose elements relate are related. -/
theorem rel_set {k : Kind} {t t' : Ty} {xs xs' : List Value}
    (h : Each (Rel O P N R E T0 S k) xs xs') (ht : TyEnc N t t') :
    Rel O P N R E T0 S (.set k) (.SetV t xs) (.SetV t' xs') :=
  let ⟨h1, h2⟩ := each_iff.1 h
  .set t t' xs xs' h1 h2 ht

theorem rel_set_inv {k : Kind} {v v' : Value} (h : Rel O P N R E T0 S (.set k) v v') :
    ∃ t t' xs xs', v = .SetV t xs ∧ v' = .SetV t' xs' ∧
      Each (Rel O P N R E T0 S k) xs xs' ∧ TyEnc N t t' := by
  cases h with
  | set t t' xs xs' hl h ht => exact ⟨t, t', xs, xs', rfl, rfl, each_iff.2 ⟨hl, h⟩, ht⟩

/-- Maps whose entries and defaults relate are related. -/
theorem rel_map {kk kv : Kind} {kt kt' vt vt' : Ty} {xs xs' : List MapEntry} {d d' : Value}
    (h : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs')
    (hd : Rel O P N R E T0 S kv d d') (hkt : TyEnc N kt kt') (hvt : TyEnc N vt vt')
    (hkk : S.keyTy (fun i T => T = T0 i) kk (erase kt)) :
    Rel O P N R E T0 S (.map kk kv) (.MapV kt vt xs d) (.MapV kt' vt' xs' d') :=
  let ⟨h1, h2⟩ := each_iff.1 h
  .map kt kt' vt vt' xs xs' d d' h1 (fun _ _ _ _ hm => (h2 _ _ hm).1)
    (fun _ _ _ _ hm => (h2 _ _ hm).2) hd hkt hvt hkk

/-- The type of the keys of related maps is one of the types of keys of their kind. -/
theorem rel_map_key {kk kv : Kind} {kt kt' vt vt' : Ty} {xs xs' : List MapEntry} {d d' : Value}
    (h : Rel O P N R E T0 S (.map kk kv) (.MapV kt vt xs d) (.MapV kt' vt' xs' d')) :
    S.keyTy (fun i T => T = T0 i) kk (erase kt) := by
  cases h with
  | map _ _ _ _ _ _ _ _ _ _ _ _ _ _ hkk => exact hkk

theorem rel_map_inv {kk kv : Kind} {v v' : Value} (h : Rel O P N R E T0 S (.map kk kv) v v') :
    ∃ kt kt' vt vt' xs xs' d d', v = .MapV kt vt xs d ∧ v' = .MapV kt' vt' xs' d' ∧
      Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs' ∧
      Rel O P N R E T0 S kv d d' ∧ TyEnc N kt kt' ∧ TyEnc N vt vt' := by
  cases h with
  | map kt kt' vt vt' xs xs' d d' hl hks hws hd hkt hvt =>
    exact ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, each_iff.2 ⟨hl, fun
      | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩, hd, hkt, hvt⟩

/-- The type of an empty set or map. -/
theorem ty_enc (hO : O.Sound) {tys tys' : List TypeBinding} (hT : TysRel N tys tys') {t : Ty}
    (ht : noBag N t = true) : TyEnc N (O.resolve tys t) (O.resolve tys' (encTy N t)) := by
  rw [hT.1, resolve_enc hO]
  exact ⟨erase_enc N _, .inr (noBag_erase N _ (noBag_resolve hO N tys t (hT.2 _ hO) ht))⟩

/-- A type that the encoder makes of `t` up to refinements. -/
theorem tyEnc_right (t : Ty) (h : noBag N (erase t) = true) :
    ∃ t', erase t' = encTy N (erase t) ∧ TyEnc N t t' := by
  have e : erase (encTy N (erase t)) = encTy N (erase t) := by rw [erase_enc, erase_erase]
  exact ⟨_, e, e, .inr h⟩

/-- A type of which the encoder makes `t'` up to refinements. -/
theorem tyEnc_left (t t' : Ty) (h : erase t' = encTy N (erase t)) (hn : noBag N (erase t) = true) :
    ∃ u, erase u = erase t ∧ TyEnc N u t' := by
  exact ⟨erase t, erase_erase t, by rw [erase_erase, h], .inr (by rw [erase_erase, hn])⟩

theorem shape_closure {K : Value → Prop} (hK : ∀ v, K v → contains_function v = false) {t : Value} {d : Nat}
    {ks : List Value} (h : Shape N K t d ks) : contains_function t = false := by
  induction h with
  | leaf => simp [contains_function, any_contains_function]
  | elem _ k _ hk => simp [contains_function, any_contains_function, hK k hk]
  | node _ _ _ _ _ _ _ _ _ _ ih1 ih2 => simp [contains_function, any_contains_function, ih1, ih2]

/-- Values that relate both have functions in them, or neither does. -/
theorem rel_closure (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (k : Kind) :
    SameClosure (Rel O P N R E T0 S k) := by
  intro v v' h
  induction h with
  | elem i v v' h =>
    cases hf : S.foElem i
    · rcases passed_cases (hB.passed i hf v v' h) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
        simp [contains_function]
    · rw [(hB.noClosure i hf v v' h).1, (hB.noClosure i hf v v' h).2]
  | bag i t xs c args hxs henc hc ht _ hfo =>
    obtain ⟨⟨_, _, h⟩, _⟩ := henc
    have := shape_closure (fun v' ⟨v, h⟩ => (hB.noClosure i hfo v v' h).2) h
    simp only [contains_function, any_contains_function, Bool.or_false] at this ⊢
    rw [this, Inox.any_no_closure_bag_iff]
    intro x n hm
    obtain ⟨v', h⟩ := canon_key hxs hm
    exact (hB.noClosure i hfo x v' h).1
  | @set k t t' xs xs' hl hR _ ih =>
    simp only [contains_function]
    clear hR
    induction xs generalizing xs' with
    | nil => cases xs' <;> simp_all [any_contains_function]
    | cons x xs ihx =>
      cases xs' with
      | nil => cases hl
      | cons x' xs' =>
        simp only [any_contains_function]
        rw [ih x x' (by simp), ihx xs' (by simpa using hl) fun y y' hm => ih y y' (by simp [hm])]
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hK hW _ _ _ _ ihk ihw ihd =>
    simp only [contains_function, ihd]
    congr 1
    clear hK hW
    induction xs generalizing xs' with
    | nil => cases xs' <;> simp_all [any_contains_function_map]
    | cons x xs ihx =>
      cases xs' with
      | nil => cases hl
      | cons x' xs' =>
        cases x with
        | MapEntry x w =>
        cases x' with
        | MapEntry x' w' =>
        simp only [any_contains_function_map]
        rw [ihk x w x' w' (by simp), ihw x w x' w' (by simp), ihx xs' (by simpa using hl)
          (fun y z y' z' hm => ihk y z y' z' (by simp [hm]))
          fun y z y' z' hm => ihw y z y' z' (by simp [hm])]
  | tupleCons _ _ ih ihr => simpa [contains_function, any_contains_function, ih] using congrArg _ ihr
  | adt _ _ _ ih | app _ _ _ _ ih => simpa only [contains_function] using ih
  | _ => simp only [contains_function]

/-- A proposition and what the encoder makes of it, captured in related environments, relate. -/
theorem rel_prop {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {p p' : Expr} {env env' : Env}
    (he : Encodes N S Te cl Γ p p' .prop u) (hcl : S.asms = true → cl = true)
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') :
    Rel O P N R E T0 S .prop (.PropV p (capture env p)) (.PropV p' (capture env' p')) :=
  .prop p p' he hcl hT (fun x k hx => let ⟨v, v', h1, h2, _⟩ := hΓ x k hx; ⟨v, v', h1, h2⟩)
    fun x k v v' hx e1 e2 => by
      obtain ⟨w, w', g1, g2, hR⟩ := hΓ x k hx
      rw [g1] at e1
      rw [g2] at e2
      cases e1
      cases e2
      exact hR

theorem size_pos (ts : List Ty) : 0 < sizeOf ts := by
  cases ts <;> simp only [List.nil.sizeOf_spec, List.cons.sizeOf_spec] <;> omega

/-- Values of a sort with an equality that relate are equal in the encoded program when they are in
the input: from some fuel on, and with that of the input on sorts without bags. -/
theorem QuotEqs.up (hO : O.Sound) (hq : QuotEqs O Ps P S (Rel O P N R E T0 S)) {s : Id}
    (hs : S.eqs s ≠ none) {B : Id → Bool} (hN : S.nb B) {a a' b b' : Value} {r : Bool}
    (ha : Rel O P N R E T0 S (.adt s) a a') (hb : Rel O P N R E T0 S (.adt s) b b')
    (he : O.value_eq Ps fuel a b = .Ok r) :
    Up (nbKind S.flatElem B (.adt s) = true) fuel fun f => O.value_eq P f a' b' = .Ok r := by
  by_cases hBs : B s = true
  · have e := hq.fuel s hs B hN hBs _ _ _ _ _ _ ha hb he
    exact ⟨fuel, fun _ => Int.le_refl _, fun f hf =>
      (Inox.Bridge.value_eq_mono_all hO hf _ _).ok e⟩
  · obtain ⟨m, hm⟩ := (hq.same s hs _ _ _ _ ha hb r).1
      (Inox.Quotient.ev_of_mono (fun _ _ h => Inox.Bridge.value_eq_mono_all hO h _ _) he)
    exact ⟨m, fun h => absurd h hBs, hm⟩

/-- Values that relate are equal in the encoded program when they are in the input, where the
comparison of functions, which `Equals` doesn't compare, has no value: with enough fuel, and with
that of the input for values of kinds without bags, which the encoded program compares by calling
their equality. -/
theorem rel_value_eq_size (hB : EqBase O Ps P N R E T0 S eq b1 b2) {B : Id → Bool}
    (hN : S.nb B) : ∀ (n : Nat) {k : Kind}, EqUp O Ps P (nbKind S.flatElem B k = true) fuel
        fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n := by
  have same : ∀ {b : Prop} {a' b' : Value} {r : Bool}, O.value_eq P fuel a' b' = .Ok r →
      Up b fuel fun f => O.value_eq P f a' b' = .Ok r := fun h =>
    ⟨fuel, fun _ => Int.le_refl _, fun f hf =>
      (Inox.Bridge.value_eq_mono_all hB.sound hf _ _).ok h⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k a a' b b' r ⟨h, ha⟩ ⟨hb, hbn⟩ he
  cases h with
  | closure | const =>
    rw [hB.sound.value_eq] at he
    cases he
  | prop =>
    rw [hB.sound.value_eq] at he
    cases he
  | prim c v hv =>
    cases hb with
    | prim _ _ hw =>
      refine same ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
      cases a <;> cases c <;> simp_all [Inox.Prim.PrimC.has]
  | @set k t t' xs xs' hl hx _ =>
    obtain ⟨u, u', ys, ys', rfl, rfl, hy, _⟩ := rel_set_inv hb
    simp only [Value.SetV.sizeOf_spec] at ha hbn
    have small : ∀ {zs zs' : List Value}, sizeOf zs < n →
        Each (Rel O P N R E T0 S k) zs zs' →
        Each (fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n) zs zs' := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      each_iff.2 ⟨h1, fun x x' hm => ⟨h2 x x' hm, by
        have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1; omega⟩⟩
    exact set_eq_up hB.sound (b := nbKind S.flatElem B k = true) ih
      (small (by omega) (each_iff.2 ⟨hl, hx⟩)) (small (by omega) hy) _ _ _ _ he
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hks hws hd hkt _ =>
    obtain ⟨u, u', w, w', ys, ys', e, e', rfl, rfl, hy, he', _⟩ := rel_map_inv hb
    simp only [Value.MapV.sizeOf_spec] at ha hbn
    have hx : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs' :=
      each_iff.2 ⟨hl, fun
        | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩
    have small : ∀ {zs zs' : List MapEntry}, sizeOf zs < n →
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' →
        Each (EntryRel (fun v v' => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
          (fun v v' => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) zs zs' := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      each_iff.2 ⟨h1, fun
        | .MapEntry k w, .MapEntry k' w', hm => by
          have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨⟨(h2 _ _ hm).1, by omega⟩, (h2 _ _ hm).2, by omega⟩⟩
    have hn : nbKind S.flatElem B (.map kk kv) = true → nbKind S.flatElem B kk = true ∧
      nbKind S.flatElem B kv = true := by simp [nbKind]
    exact map_eq_count hB.sound (fun _ _ _ _ _ h1 h2 h3 => (ih _ _ _ _ _ h1 h2 h3).weaken
        fun h => (hn h).1)
      (fun _ _ _ _ _ h1 h2 h3 => (ih _ _ _ _ _ h1 h2 h3).weaken fun h => (hn h).2)
      ⟨hd, by omega⟩ ⟨he', by omega⟩ (small (by omega) hx) (small (by omega) hy) _ _ _ _ _ _ _ _
      (hB.counts kt kt' hkt.1) he
  | elem i v v' hv =>
    cases hb with
    | elem _ _ _ hw =>
      cases hfo : S.foElem i
      · rcases passed_cases (hB.passed i hfo _ _ hv) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · rw [hB.sound.value_eq] at he; cases he
        · rcases passed_cases (hB.passed i hfo _ _ hw) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
          · rw [hB.sound.value_eq] at he; simp at he
          · refine same ?_
            rw [← he]
            simp only [hB.sound.value_eq]
      by_cases hf : S.flatElem i = true
      · exact same (hB.flat i hfo hf _ _ _ _ hv hw _ _ he)
      · replace he := (congrArg Result.Ok (((hB.keyS i hfo).eq _ _ ⟨_, hv⟩ ⟨_, hw⟩).ok he)).symm
        obtain ⟨m, hm⟩ := (hB.key i hfo).eq _ _ _ _ hv hw
        exact ⟨m, fun hk => absurd (by simpa [nbKind] using hk) hf, fun f h => (hm f h).trans he⟩
  | other a n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | int n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bool n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bag i t xs c args hxs henc hc _ _ hfo =>
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 =>
      obtain rfl := (bag_value_ends hB.sound (hB.keyS i hfo) hxs hys _ _).ok he
      obtain ⟨_, m, hm⟩ := enc_equal (A := asmC noGraph O P) hB.sound hB.names hB.bags hB.equals hB.h12 (hB.keyS i hfo)
        (hB.key i hfo) (tps := [encTy N (T0 i)]) hxs hys henc henc2
      refine ⟨m, fun hk => by simp [nbKind] at hk, fun f hf => ?_⟩
      show O.value_eq P f _ _ = _
      rw [hB.sound.value_eq]
      simp only [sort_equality_bag hB.wrap, Inox.FMono.fcall_sound (hm f hf)]
  | tupleNil =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq, hB.sound.values_eq]
  | @tupleCons k ks v v' vs vs' h hr =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at ha
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hbn
      rw [hB.sound.value_eq] at he
      simp only [] at he
      rw [hB.sound.values_eq] at he
      simp only [] at he
      split at he
      · next sm h1 =>
        obtain ⟨m1, bd1, e1⟩ := ih (k := k) _ _ _ _ _ ⟨h, by omega⟩ ⟨h2, by omega⟩ h1
        split at he
        · next hs =>
          obtain ⟨m2, bd2, e2⟩ := ih (k := .tuple ks) _ _ _ _ r ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hB.sound.value_eq]; exact he)
          refine ⟨max m1 m2, fun hk => ?_, fun f hf => ?_⟩
          · simp only [nbKind, nbKinds, Bool.and_eq_true] at hk
            have := bd1 hk.1
            have := bd2 (by simpa [nbKind] using hk.2)
            omega
          · have e2' : O.value_eq P f _ _ = _ := e2 f (by omega)
            show O.value_eq P f _ _ = _
            rw [hB.sound.value_eq] at e2'
            rw [hB.sound.value_eq (P := P)]
            simp only []
            rw [hB.sound.values_eq (P := P)]
            simp only [e1 f (by omega)]
            rw [dite_eq_left_of_eq_true (eq_true hs)]
            exact e2'
        · next hs =>
          cases he
          refine ⟨m1, fun hk => ?_, fun f hf => ?_⟩
          · simp only [nbKind, nbKinds, Bool.and_eq_true] at hk
            exact bd1 hk.1
          · show O.value_eq P f _ _ = _
            rw [hB.sound.value_eq (P := P)]
            simp only []
            rw [hB.sound.values_eq (P := P)]
            simp only [e1 f hf]
            rw [dite_eq_right_of_eq_false (eq_false hs)]
      · cases he
      · cases he
  | @adt c s fs tps tps' vs vs' h hr htps =>
    by_cases hq : S.eqs s ≠ none
    · exact hB.quot.up hB.sound hq hN (.adt h hr htps) hb he
    simp only [ne_eq, Decidable.not_not] at hq
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @adt d _ fs2 tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [(sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans hq] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        obtain ⟨m, bd, em⟩ := ih (k := .tuple _) _ _ _ _ r
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hB.sound.value_eq]; exact he)
        refine ⟨m, fun hk => bd (by simpa [nbKind] using hN.1 _ _ _ h (by simpa [nbKind] using hk)),
          fun f hf => ?_⟩
        have e : O.value_eq P f _ _ = _ := em f hf
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [(sort_equality_ctorQ (hB.ctor _ _ _ h)).trans hq, dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he
        refine same ?_
        rw [hB.sound.value_eq (P := P)]
        simp only [(sort_equality_ctorQ (hB.ctor _ _ _ h)).trans hq, hcd, dite_false]
  | @app c s fs ks tps tps' vs vs' h hr _ _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @app d _ fs2 _ tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.pctorS _ _ _ h)] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        obtain ⟨m, bd, em⟩ := ih (k := .tuple _) _ _ _ _ r
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hB.sound.value_eq]; exact he)
        refine ⟨m, fun hk => bd (by
          simp only [nbKind, Bool.and_eq_true, substFields_snd] at hk ⊢
          exact nbKinds_subst hk.2 _ (hN.2 _ _ _ h hk.1)), fun f hf => ?_⟩
        have e : O.value_eq P f _ _ = _ := em f hf
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.pctor _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he
        refine same ?_
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.pctor _ _ _ h), hcd, dite_false]

/-- `rel_value_eq_size`, for values of any size. -/
theorem EqBase.value_eq (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind} :
    EqUp O Ps P (Nb S k) fuel (Rel O P N R E T0 S k) := by
  intro a a' b b' r ha hb he
  have go := fun (B : Id → Bool) (hN : S.nb B) => rel_value_eq_size hB hN
    (max (sizeOf a) (sizeOf b) + 1) (k := k) a a' b b' r ⟨ha, by omega⟩ ⟨hb, by omega⟩ he
  by_cases h : Nb S k
  · obtain ⟨B, hN, hn⟩ := h
    exact (go B hN).weaken fun _ => hn
  · exact (go (fun _ => false) ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩).weaken
      fun h' => absurd h' h

theorem rel_value_eq (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {k : Kind} :
    EqUp O Ps P (Nb S k) fuel (Rel O P N R E T0 S k) := hB.eqs.value_eq

theorem rel_tuple_inv {k : Kind} {v v' : Value} {ks : List Kind}
    (h : Rel O P N R E T0 S k v v') (hk : k = .tuple ks) :
    ∃ vs vs', v = .TupleV vs ∧ v' = .TupleV vs' := by
  cases h <;> first | exact ⟨_, _, rfl, rfl⟩ | cases hk

theorem rel_nth : ∀ {vs vs' : List Value} {ks : List Kind},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {i : Int} {v : Value}, nth vs i = .Ok v →
      ∃ v' k, nthKind ks i = some k ∧ nth vs' i = .Ok v' ∧ Rel O P N R E T0 S k v v'
  | [], _, _, h, i, v, hn => by simp [nth] at hn
  | w :: ws, _, _, h, i, v, hn => by
    cases h with
    | tupleCons h hr =>
      rw [nth] at hn
      by_cases hi : i = 1
      · simp only [hi, dite_true] at hn
        cases hn
        exact ⟨_, _, by simp [nthKind, hi], by simp [nth, hi], h⟩
      · simp only [hi, dite_false] at hn
        obtain ⟨v', k, h1, h2, h3⟩ := rel_nth hr hn
        exact ⟨v', k, by simp [nthKind, hi, h1], by simp [nth, hi, h2], h3⟩

theorem rel_select : ∀ {fs : List (Id × Kind)} {ps ps' : List Param} {vs vs' : List Value},
    paramNames ps = fs.map Prod.fst → paramNames ps' = fs.map Prod.fst →
    Rel O P N R E T0 S (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV vs') →
    ∀ {sel : Id} {v : Value}, select_field ps vs sel = .Ok v →
      ∃ v' k, fieldKind fs sel = some k ∧ select_field ps' vs' sel = .Ok v' ∧
        Rel O P N R E T0 S k v v'
  | [], ps, _, _, _, hp, _, _, sel, v, hs => by
    cases ps with
    | nil => simp [select_field] at hs
    | cons p _ => cases p; simp [paramNames] at hp
  | (f, k) :: fs, ps, ps', vs, vs', hp, hp', h, sel, v, hs => by
    cases ps with
    | nil => simp [paramNames] at hp
    | cons p ps1 =>
    cases ps' with
    | nil => simp [paramNames] at hp'
    | cons p' ps1' =>
    cases p with
    | Param x t =>
    cases p' with
    | Param x' t' =>
    simp only [paramNames, List.map, List.cons.injEq] at hp hp'
    obtain ⟨hxf, hp⟩ := hp
    obtain ⟨hxf', hp'⟩ := hp'
    simp only [List.map] at h
    cases h with
    | tupleCons h hr =>
      rw [select_field] at hs
      by_cases hx : f = sel
      · simp only [hxf, hx, dite_true] at hs
        cases hs
        exact ⟨_, k, by simp [fieldKind, hx], by simp [select_field, hxf', hx], h⟩
      · simp only [hxf, hx, dite_false] at hs
        obtain ⟨v', k2, h1, h2, h3⟩ := rel_select hp hp' hr hs
        exact ⟨v', k2, by simp [fieldKind, hx, h1], by simp [select_field, hxf', hx, h2], h3⟩

theorem rel_bind : ∀ {params : List Id} {ks : List Kind} {vs vs' : List Value},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {bs : List Binding}, bind_all params vs = .Ok bs →
      ∃ bs', bind_all params vs' = .Ok bs' ∧
        ∀ x k, (params.zip ks).lookup x = some k → ∃ v v', lookup_var bs x = .Ok v ∧
          lookup_var bs' x = .Ok v' ∧ Rel O P N R E T0 S k v v'
  | [], _, vs, _, h, bs, hb => by
    cases h with
    | tupleNil => exact ⟨[], by simp [bind_all], fun x k hx => by simp at hx⟩
    | tupleCons _ _ => simp [bind_all] at hb
  | p :: ps, _, vs, _, h, bs, hb => by
    cases h with
    | tupleNil => simp [bind_all] at hb
    | @tupleCons k ks v v' vs1 vs1' h hr =>
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        obtain ⟨bs1', hb1', hl⟩ := rel_bind hr hbs1
        refine ⟨.Binding p v' :: bs1', by simp [bind_all, hb1'], fun x k2 hx => ?_⟩
        by_cases hxp : x = p
        · subst hxp
          simp at hx
          subst hx
          exact ⟨v, v', by simp [lookup_var], by simp [lookup_var], h⟩
        · have hb : (x == p) = false := by simpa using hxp
          simp only [List.zip_cons_cons, List.lookup, hb] at hx
          obtain ⟨u, u', h1, h2, h3⟩ := hl x k2 hx
          exact ⟨u, u', by simp [lookup_var, hxp, h1], by simp [lookup_var, hxp, h2], h3⟩
      · cases hb
      · cases hb

theorem rel_bind_app (vars vars' : List Binding) :
    ∀ {params : List Id} {ks : List Kind} {vs vs' : List Value},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {bs : List Binding}, bind_all params vs = .Ok bs →
      ∃ bs', bind_all params vs' = .Ok bs' ∧
        (∀ x k, (params.zip ks).lookup x = some k →
          ∃ v v', lookup_var (append_env bs vars) x = .Ok v ∧
            lookup_var (append_env bs' vars') x = .Ok v' ∧ Rel O P N R E T0 S k v v') ∧
        ∀ x, (params.zip ks).lookup x = none →
          lookup_var (append_env bs vars) x = lookup_var vars x ∧
            lookup_var (append_env bs' vars') x = lookup_var vars' x
  | [], _, vs, _, h, bs, hb => by
    cases h with
    | tupleNil =>
      simp only [bind_all] at hb
      cases hb
      exact ⟨[], by simp [bind_all], fun x k hx => by simp at hx,
        fun x _ => by simp [append_env]⟩
    | tupleCons _ _ => simp [bind_all] at hb
  | p :: ps, _, vs, _, h, bs, hb => by
    cases h with
    | tupleNil => simp [bind_all] at hb
    | @tupleCons k ks v v' vs1 vs1' h hr =>
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        obtain ⟨bs1', hb1', hl, hn⟩ := rel_bind_app vars vars' hr hbs1
        refine ⟨.Binding p v' :: bs1', by simp [bind_all, hb1'], fun x k2 hx => ?_,
          fun x hx => ?_⟩
        · by_cases hxp : x = p
          · subst hxp
            simp at hx
            subst hx
            exact ⟨v, v', by simp [lookup_var, append_env], by simp [lookup_var, append_env], h⟩
          · have hb : (x == p) = false := by simpa using hxp
            simp only [List.zip_cons_cons, List.lookup, hb] at hx
            obtain ⟨u, u', h1, h2, h3⟩ := hl x k2 hx
            exact ⟨u, u', by simp [lookup_var, append_env, hxp, h1],
              by simp [lookup_var, append_env, hxp, h2], h3⟩
        · by_cases hxp : x = p
          · subst hxp
            simp at hx
          · have hb : (x == p) = false := by simpa using hxp
            simp only [List.zip_cons_cons, List.lookup, hb] at hx
            obtain ⟨h1, h2⟩ := hn x hx
            exact ⟨by simp [lookup_var, append_env, hxp, h1],
              by simp [lookup_var, append_env, hxp, h2]⟩
      · cases hb
      · cases hb

/-- The variables that a function keeps have values that relate. -/
theorem rel_lookups {vars vars' : List Binding} :
    ∀ {Γ0 : List (Id × Kind)} {vs vs' : List Value},
    Rel O P N R E T0 S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs') →
    (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok →
    (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok →
    ∀ x k, Γ0.lookup x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
      lookup_var vars' x = .Ok v' ∧ Rel O P N R E T0 S k v v'
  | [], _, _, _, _, _, x, k, hx => by simp at hx
  | (y, ky) :: Γ0, vs, vs', h, hv, hv', x, k, hx => by
    simp only [List.map] at h
    cases h with
    | tupleCons h hr =>
      simp only [List.map, List.cons.injEq] at hv hv'
      by_cases hxy : x = y
      · subst hxy
        simp at hx
        subst hx
        exact ⟨_, _, hv.1, hv'.1, h⟩
      · have hb : (x == y) = false := by simpa using hxy
        simp only [List.lookup, hb] at hx
        exact rel_lookups hr hv.2 hv'.2 x k hx

/-- The environment of a closure gives its free variables the values that the whole one does. -/
theorem lookup_trim_vars {x : Id} {e : Expr} (h : occurs_free x e = true) :
    ∀ (seen : List Id), mem_id x seen = false → ∀ vars : List Binding,
      lookup_var (trim_vars e seen vars) x = lookup_var vars x
  | _, _, [] => by simp [trim_vars, lookup_var]
  | seen, hs, .Binding y v :: vars => by
    have ih : x ≠ y → lookup_var (trim_vars e (y :: seen) vars) x = lookup_var vars x :=
      fun hxy => lookup_trim_vars h (y :: seen) (by simp [mem_id, hxy, hs]) vars
    simp only [trim_vars]
    split
    · simp only [lookup_var]; split
      · rfl
      · next hxy => exact ih hxy
    · next hy =>
      simp only [lookup_var]
      split
      · next hxy => subst hxy; exact absurd ⟨h, by simp [hs]⟩ hy
      · next hxy => exact ih hxy

theorem rel_capture {vars vars' : List Binding} : ∀ (Γ0 : List (Id × Kind)),
    (∀ p ∈ Γ0, ∃ v v', lookup_var vars p.1 = .Ok v ∧ lookup_var vars' p.1 = .Ok v' ∧
      Rel O P N R E T0 S p.2 v v') →
    ∃ vs vs', Rel O P N R E T0 S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs') ∧
      (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok ∧
      (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok
  | [], _ => ⟨[], [], .tupleNil, rfl, rfl⟩
  | p :: Γ0, h => by
    obtain ⟨v, v', h1, h2, hR⟩ := h p (by simp)
    obtain ⟨vs, vs', hr, e1, e2⟩ := rel_capture Γ0 (fun q hq => h q (by simp [hq]))
    exact ⟨v :: vs, v' :: vs', .tupleCons hR hr, by simp [h1, e1], by simp [h2, e2]⟩

end Values

section EquivalentValues
open Inox.Equivalent

/-! ## Relating equivalent values -/

theorem ev_scalar {v w : Value} (h : EV v w) (hs : scalar v = true) : w = v := by
  rcases eqv_scalar_or h with rfl | ⟨h1, _⟩
  · rfl
  · rw [hs] at h1; cases h1

/-- The results that let a construction go through are kept by the equivalence of values. -/
theorem inv_shape_ev {r r0 : Value} (h : EV r r0) (hr : r = .BoolV true ∨ ∃ t e, r = .PropV t e) :
    r0 = .BoolV true ∨ ∃ t e, r0 = .PropV t e := by
  rcases hr with rfl | ⟨t, e, rfl⟩
  · exact .inl (ev_scalar h rfl)
  · cases e
    have := (eqv_iff _ _).1 h
    simp only [Equivalent.Inv] at this
    obtain ⟨u, tys2, vars2, _, rfl, _⟩ := this
    exact .inr ⟨_, _, rfl⟩

theorem ev_tuple_inv {vs : List Value} {w : Value} (h : EV (.TupleV vs) w) :
    ∃ ws, w = .TupleV ws ∧ EVs vs ws := by
  have := (eqv_iff _ _).1 h; simpa [Equivalent.Inv] using this

theorem ev_adt_inv {c : Id} {tps : List Ty} {vs : List Value} {w : Value}
    (h : EV (.ADTV c tps vs) w) : ∃ ws, w = .ADTV c tps ws ∧ EVs vs ws := by
  have := (eqv_iff _ _).1 h; simpa [Equivalent.Inv] using this

theorem ev_set_inv {t : Ty} {xs : List Value} {w : Value} (h : EV (.SetV t xs) w) :
    ∃ u ys, w = .SetV u ys ∧ erase t = erase u ∧ EVs xs ys := by
  have := (eqv_iff _ _).1 h; simpa [Equivalent.Inv] using this

theorem ev_bag_inv {t : Ty} {xs : List BagEntry} {w : Value} (h : EV (.BagV t xs) w) :
    ∃ u ys, w = .BagV u ys ∧ erase t = erase u ∧ EB xs ys := by
  have := (eqv_iff _ _).1 h; simpa [Equivalent.Inv] using this

theorem ev_map_inv {k t : Ty} {xs : List MapEntry} {d w : Value} (h : EV (.MapV k t xs d) w) :
    ∃ k2 t2 ys e, w = .MapV k2 t2 ys e ∧ erase k = erase k2 ∧ erase t = erase t2 ∧ EM xs ys ∧
      EV d e := by
  have := (eqv_iff _ _).1 h; simpa [Equivalent.Inv] using this

theorem evs_cons_inv {v : Value} {vs ws : List Value} (h : EVs (v :: vs) ws) :
    ∃ w ws', ws = w :: ws' ∧ EV v w ∧ EVs vs ws' := by
  cases ws with
  | nil => simp [EVs] at h
  | cons w ws => simp only [EVs, values_cons, Bool.and_eq_true] at h; exact ⟨w, ws, rfl, h⟩

theorem evs_nil_inv {ws : List Value} (h : EVs [] ws) : ws = [] := by
  cases ws with
  | nil => rfl
  | cons w ws => simp [EVs] at h

theorem evs_zip {F : Value → Value → Prop} :
    ∀ {xs ys xs' ys' : List Value}, EVs xs ys → EVs xs' ys' → ∀ {y y'}, (y, y') ∈ ys.zip ys' →
      (∀ x x', (x, x') ∈ xs.zip xs' → EV x y → EV x' y' → F y y') → F y y'
  | [], _, _, _, h, _, _, _, hm, _ => by rw [evs_nil_inv h] at hm; simp at hm
  | _ :: _, _, [], _, _, h', _, _, hm, _ => by rw [evs_nil_inv h'] at hm; simp at hm
  | x :: xs, ys, x' :: xs', ys', h, h', y, y', hm, hF => by
    obtain ⟨w, ws, rfl, hw, hws⟩ := evs_cons_inv h
    obtain ⟨w', ws', rfl, hw', hws'⟩ := evs_cons_inv h'
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact hF x x' (by simp) hw hw'
    · exact evs_zip hws hws' hm fun a a' ha => hF a a' (by simp [ha])

theorem em_cons_inv {k v : Value} {xs ys : List MapEntry} (h : EM (.MapEntry k v :: xs) ys) :
    ∃ l w ys', ys = .MapEntry l w :: ys' ∧ EV k l ∧ EV v w ∧ EM xs ys' := by
  match ys, h with
  | [], h => simp [EM] at h
  | .MapEntry l w :: ys, h =>
    simp only [EM, map_cons, Bool.and_eq_true] at h; exact ⟨l, w, ys, rfl, h.1.1, h.1.2, h.2⟩

theorem em_nil_inv {ys : List MapEntry} (h : EM [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons y ys => simp [EM] at h

theorem em_length : ∀ {xs ys : List MapEntry}, EM xs ys → xs.length = ys.length
  | [], _, h => by rw [em_nil_inv h]
  | .MapEntry _ _ :: _, _, h => by
    obtain ⟨_, _, _, rfl, _, _, h⟩ := em_cons_inv h; simp [em_length h]

theorem evs_length {xs ys : List Value} (h : EVs xs ys) : xs.length = ys.length :=
  values_length h

theorem em_zip {F : Value → Value → Value → Value → Prop} :
    ∀ {xs ys xs' ys' : List MapEntry}, EM xs ys → EM xs' ys' → ∀ {l w l' w'},
      (MapEntry.MapEntry l w, MapEntry.MapEntry l' w') ∈ ys.zip ys' →
      (∀ k v k' v', (MapEntry.MapEntry k v, MapEntry.MapEntry k' v') ∈ xs.zip xs' → EV k l →
        EV v w → EV k' l' → EV v' w' → F l w l' w') → F l w l' w'
  | [], _, _, _, h, _, _, _, _, _, hm, _ => by rw [em_nil_inv h] at hm; simp at hm
  | .MapEntry _ _ :: _, _, [], _, _, h', _, _, _, _, hm, _ => by
    rw [em_nil_inv h'] at hm; simp at hm
  | .MapEntry k v :: xs, ys, .MapEntry k' v' :: xs', ys', h, h', l, w, l', w', hm, hF => by
    obtain ⟨a, b, ws, rfl, ha, hb, hws⟩ := em_cons_inv h
    obtain ⟨a', b', ws', rfl, ha', hb', hws'⟩ := em_cons_inv h'
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, MapEntry.MapEntry.injEq] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | hm
    · exact hF k v k' v' (by simp) ha hb ha' hb'
    · exact em_zip hws hws' hm fun a b a' b' hab => hF a b a' b' (by simp [hab])

theorem tyEnc_ev {t t' u u' : Ty} (h : TyEnc N t t') (hu : erase t = erase u)
    (hu' : erase t' = erase u') : TyEnc N u u' := by
  unfold TyEnc at *; rw [← hu, ← hu']; exact h

section Trees
variable {O : Oracle} {P : Program} {N : Names}

theorem treeOf_ev {T : Ty} {t t' : Value} (h : TreeOf N T t) (he : EV t t') : TreeOf N T t' := by
  induction h generalizing t' with
  | leaf =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he; rw [evs_nil_inv hws]; exact .leaf
  | elem v n hn =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he
    obtain ⟨w, ws, rfl, _, hws⟩ := evs_cons_inv hws
    obtain ⟨w2, ws, rfl, hn2, hws⟩ := evs_cons_inv hws
    rw [evs_nil_inv hws, ev_scalar hn2 rfl]; exact .elem _ n hn
  | node op _ _ iha ihb =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he
    obtain ⟨w, ws, rfl, hop, hws⟩ := evs_cons_inv hws
    obtain ⟨a', ws, rfl, ha, hws⟩ := evs_cons_inv hws
    obtain ⟨b', ws, rfl, hb, hws⟩ := evs_cons_inv hws
    rw [evs_nil_inv hws, ev_scalar hop rfl]; exact .node op (iha ha) (ihb hb)

theorem shape_ev {K : Value → Prop} (hK : ∀ k k', K k → EV k k' → K k') {t t' : Value} {d : Nat}
    {ks : List Value} (h : Shape N K t d ks) (he : EV t t') : ∃ ks', Shape N K t' d ks' := by
  induction h generalizing t' with
  | leaf tps =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he; rw [evs_nil_inv hws]; exact ⟨_, .leaf tps⟩
  | elem tps k n hk =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he
    obtain ⟨k', ws, rfl, hk', hws⟩ := evs_cons_inv hws
    obtain ⟨w2, ws, rfl, hn2, hws⟩ := evs_cons_inv hws
    rw [evs_nil_inv hws, ev_scalar hn2 rfl]; exact ⟨_, .elem tps k' n (hK k k' hk hk')⟩
  | node tps op l r d1 d2 ks1 ks2 _ _ ih1 ih2 =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he
    obtain ⟨w, ws, rfl, hop, hws⟩ := evs_cons_inv hws
    obtain ⟨a', ws, rfl, ha, hws⟩ := evs_cons_inv hws
    obtain ⟨b', ws, rfl, hb, hws⟩ := evs_cons_inv hws
    rw [evs_nil_inv hws, ev_scalar hop rfl]
    obtain ⟨_, s1⟩ := ih1 ha
    obtain ⟨_, s2⟩ := ih2 hb
    exact ⟨_, .node tps op a' b' d1 d2 _ _ s1 s2⟩

theorem mult_ev (hR : O.Respects) {t t' x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m)
    (he : EV t t') : Mult O P N t' x d m := by
  induction h generalizing t' with
  | leaf tps x =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he; rw [evs_nil_inv hws]; exact .leaf tps x
  | elem tps k x n same d hs =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he
    obtain ⟨k', ws, rfl, hk', hws⟩ := evs_cons_inv hws
    obtain ⟨w2, ws, rfl, hn2, hws⟩ := evs_cons_inv hws
    rw [evs_nil_inv hws, ev_scalar hn2 rfl]
    exact .elem tps k' x n same d fun fuel hf => by
      rw [← value_eq_eq hR hk' (eqv_refl x)]; exact hs fuel hf
  | node tps op l r x d1 d2 m1 m2 _ _ ih1 ih2 =>
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv he
    obtain ⟨w, ws, rfl, hop, hws⟩ := evs_cons_inv hws
    obtain ⟨a', ws, rfl, ha, hws⟩ := evs_cons_inv hws
    obtain ⟨b', ws, rfl, hb, hws⟩ := evs_cons_inv hws
    rw [evs_nil_inv hws, ev_scalar hop rfl]
    exact .node tps op a' b' x d1 d2 m1 m2 (ih1 ha) (ih2 hb)

end Trees

section Bags
variable {E : Value → Value → Bool}

theorem eb_cons_inv {v : Value} {n : Int} {xs ys : List BagEntry} (h : EB (.BagEntry v n :: xs) ys) :
    ∃ w ys', ys = .BagEntry w n :: ys' ∧ EV v w ∧ EB xs ys' := by
  match ys, h with
  | [], h => simp [EB] at h
  | .BagEntry w m :: ys, h =>
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨w, ys, rfl, h1, h2⟩

theorem eb_nil_inv {ys : List BagEntry} (h : EB [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons y ys => simp [EB] at h

/-- Where `E` reads its first argument up to equivalence, equivalent entries give the same
multiplicities. -/
theorem mult_eb (hE : ∀ a a' b, EV a a' → E a' b = E a b) {v : Value} :
    ∀ {xs ys : List BagEntry}, EB xs ys → mult E ys v = mult E xs v
  | [], _, h => by rw [eb_nil_inv h]
  | .BagEntry x n :: xs, _, h => by
    obtain ⟨w, ys, rfl, hw, h⟩ := eb_cons_inv h
    simp only [mult, hE x w v hw, mult_eb hE h]

theorem mult_ev_right (hE : ∀ a b b', EV b b' → E a b' = E a b) {v v' : Value} (hv : EV v v') :
    ∀ xs : List BagEntry, mult E xs v' = mult E xs v
  | [] => rfl
  | .BagEntry x n :: xs => by simp only [mult, hE x v v' hv, mult_ev_right hE hv xs]

theorem canon_eb {K : Value → Prop} (hK : ∀ k k', K k → EV k k' → K k')
    (hE1 : ∀ a a' b, EV a a' → E a' b = E a b) (hE2 : ∀ a b b', EV b b' → E a b' = E a b) :
    ∀ {xs ys : List BagEntry}, EB xs ys → Canon E K xs → Canon E K ys
  | [], _, h, _ => by rw [eb_nil_inv h]; trivial
  | .BagEntry x n :: xs, _, h, ⟨hk, hn, hm, hc⟩ => by
    obtain ⟨w, ys, rfl, hw, h⟩ := eb_cons_inv h
    exact ⟨hK x w hk hw, hn, by rw [mult_eb hE1 h, mult_ev_right hE2 hw, hm],
      canon_eb hK hE1 hE2 h hc⟩

end Bags

section Rel
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- `Rel` relates the values equivalent to those it relates, at kinds without functions, where the
oracle, the relations of the elements and their equalities respect the equivalence of values. -/
theorem rel_ev (hO : O.Respects) {K : Kind → Prop} (hK : NoFnKinds S K)
    (hR : ∀ i, S.foElem i = true → ∀ a b a' b', R i a b → EV a a' → EV b b' → R i a' b')
    (hE : ∀ i, S.foElem i = true → ∀ a b a' b', EV a a' → EV b b' → E i a' b' = E i a b)
    {k : Kind} {a b : Value} (h : Rel O P N R E T0 S k a b) :
    K k → ∀ {a' b'}, EV a a' → EV b b' → Rel O P N R E T0 S k a' b' := by
  induction h with
  | elem i v v' h => intro hk a' b' ha hb; exact .elem i _ _ (hR i (hK.elem i hk) v v' a' b' h ha hb)
  | int n => intro _ a' b' ha hb; rw [ev_scalar ha rfl, ev_scalar hb rfl]; exact .int n
  | bool c => intro _ a' b' ha hb; rw [ev_scalar ha rfl, ev_scalar hb rfl]; exact .bool c
  | bag i t xs c args hxs henc hc ht hto hfo =>
    intro _ a' b' ha hb
    obtain ⟨u, ys, rfl, hu, hys⟩ := ev_bag_inv ha
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv hb
    obtain ⟨w, ws, rfl, hw, hws⟩ := evs_cons_inv hws
    rw [evs_nil_inv hws]
    obtain ⟨args', rfl, hargs⟩ := ev_adt_inv hw
    have hE1 : ∀ a a' b, EV a a' → E i a' b = E i a b := fun a a' b h =>
      hE i hfo a b a' b h (eqv_refl b)
    have hE2 : ∀ a b b', EV b b' → E i a b' = E i a b := fun a b b' h =>
      hE i hfo a b a b' (eqv_refl a) h
    have hDom : ∀ k k', Dom (R i) k → EV k k' → Dom (R i) k' := fun k k' ⟨v', hv⟩ h =>
      ⟨v', hR i hfo k v' k' v' hv h (eqv_refl v')⟩
    have hCod : ∀ k k', Cod (R i) k → EV k k' → Cod (R i) k' := fun k k' ⟨v, hv⟩ h =>
      ⟨v, hR i hfo v k v k' hv (eqv_refl v) h⟩
    obtain ⟨⟨d, ks, hs⟩, hm⟩ := henc
    refine .bag i u ys c args' (canon_eb hDom hE1 hE2 hys hxs) ⟨?_, fun x x' hx => ?_⟩ hc
      (hu ▸ ht) (treeOf_ev hto hw) hfo
    · obtain ⟨ks', hs'⟩ := shape_ev hCod hs hw; exact ⟨d, ks', hs'⟩
    · obtain ⟨d, hd⟩ := hm x x' hx
      exact ⟨d, by rw [mult_eb hE1 hys]; exact mult_ev hO hd hw⟩
  | tupleNil =>
    intro _ a' b' ha hb
    obtain ⟨ws, rfl, hws⟩ := ev_tuple_inv ha
    obtain ⟨ws', rfl, hws'⟩ := ev_tuple_inv hb
    rw [evs_nil_inv hws, evs_nil_inv hws']; exact .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk a' b' ha hb
    obtain ⟨ws, rfl, hws⟩ := ev_tuple_inv ha
    obtain ⟨w, ws, rfl, hw, hws⟩ := evs_cons_inv hws
    obtain ⟨ws', rfl, hws'⟩ := ev_tuple_inv hb
    obtain ⟨w', ws', rfl, hw', hws'⟩ := evs_cons_inv hws'
    obtain ⟨hk1, hk2⟩ := hK.tuple _ _ hk
    exact .tupleCons (ih hk1 hw hw') (ihr hk2 (ev_tuple hws) (ev_tuple hws'))
  | adt h _ htps ihr =>
    intro hk a' b' ha hb
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv ha
    obtain ⟨ws', rfl, hws'⟩ := ev_adt_inv hb
    exact .adt h (ihr (hK.adt _ _ _ h hk) (ev_tuple hws) (ev_tuple hws')) htps
  | closure => intro hk; exact absurd hk (hK.fn _ _)
  | const => intro hk; exact absurd hk (hK.fn _ _)
  | prim c v h =>
    intro _ a' b' ha hb
    have hs : scalar v = true := by cases v <;> simp [Prim.PrimC.has] at h <;> rfl
    rw [ev_scalar ha hs, ev_scalar hb hs]; exact .prim c v h
  | other x n => intro _ a' b' ha hb; rw [ev_scalar ha rfl, ev_scalar hb rfl]; exact .other x n
  | app h _ htps hnb ihr =>
    intro hk a' b' ha hb
    obtain ⟨ws, rfl, hws⟩ := ev_adt_inv ha
    obtain ⟨ws', rfl, hws'⟩ := ev_adt_inv hb
    exact .app h (ihr (hK.app _ _ _ _ h hk) (ev_tuple hws) (ev_tuple hws')) htps hnb
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ hkt hvt hky ihk ihw ihd =>
    intro hk a' b' ha hb
    obtain ⟨k2, t2, ys, e, rfl, hk2, ht2, hys, hd⟩ := ev_map_inv ha
    obtain ⟨k2', t2', ys', e', rfl, hk2', ht2', hys', hd'⟩ := ev_map_inv hb
    obtain ⟨hkk, hkv⟩ := hK.map _ _ hk
    refine .map k2 k2' t2 t2' ys ys' e e' (by rw [← em_length hys, ← em_length hys', hl])
      (fun l w l' w' hm => em_zip (F := fun l _ l' _ => Rel O P N R E T0 S _ l l') hys hys' hm
        fun k v k' v' hm' h1 _ h3 _ => ihk k v k' v' hm' hkk h1 h3)
      (fun l w l' w' hm => em_zip (F := fun _ w _ w' => Rel O P N R E T0 S _ w w') hys hys' hm
        fun k v k' v' hm' _ h2 _ h4 => ihw k v k' v' hm' hkv h2 h4)
      (ihd hkv hd hd') (tyEnc_ev hkt hk2 hk2') (tyEnc_ev hvt ht2 ht2') (by rw [← hk2]; exact hky)
  | set t t' xs xs' hl _ ht ih =>
    intro hk a' b' ha hb
    obtain ⟨u, ys, rfl, hu, hys⟩ := ev_set_inv ha
    obtain ⟨u', ys', rfl, hu', hys'⟩ := ev_set_inv hb
    refine .set u u' ys ys' (by rw [← evs_length hys, ← evs_length hys', hl])
      (fun y y' hm => evs_zip (F := fun y y' => Rel O P N R E T0 S _ y y') hys hys' hm
        fun x x' hm' h1 h2 => ih x x' hm' (hK.set _ hk) h1 h2) (tyEnc_ev ht hu hu')
  | prop => intro hk; exact absurd hk hK.prop

end Rel

end EquivalentValues


/-- The types `us` are the types `T0` of the elements `is` up to refinements, and exactly these where
the elements are of `Q`. -/
inductive ResElems (Q : Nat → Bool) (T0 : Nat → Ty) : List Nat → List Ty → Prop
  | nil : ResElems Q T0 [] []
  | cons {i : Nat} {u : Ty} {is : List Nat} {us : List Ty} (h : erase u = T0 i ∧ (Q i = true → u = T0 i))
      (hr : ResElems Q T0 is us) : ResElems Q T0 (i :: is) (u :: us)

theorem ResElems.mono {Q Q' : Nat → Bool} {T0 : Nat → Ty} (hQ : ∀ i, Q i = true → Q' i = true) :
    ∀ {is : List Nat} {us : List Ty}, ResElems Q' T0 is us → ResElems Q T0 is us
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => .cons ⟨h.1, fun hq => h.2 (hQ _ hq)⟩ (ResElems.mono hQ hr)

theorem ResElems.erase_all {Q : Nat → Bool} {T0 : Nat → Ty} :
    ∀ {is : List Nat} {us : List Ty}, ResElems Q T0 is us → Semantics.erase_all us = is.map T0
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by simp only [Semantics.erase_all, List.map_cons, h.1, hr.erase_all]

theorem ResElems.of_eq {Q : Nat → Bool} {T0 : Nat → Ty} (he : ∀ i, erase (T0 i) = T0 i) :
    ∀ {is : List Nat} {us : List Ty}, us = is.map T0 → ResElems Q T0 is us
  | [], _, rfl => .nil
  | i :: is, _, rfl => .cons ⟨he i, fun _ => rfl⟩ (ResElems.of_eq he rfl)

/-- The functions of the encoded program are what the encoder makes of those of the input, and
so are the interpretations of its uninterpreted functions, where the input has some: an entry of an
uninterpreted function at type arguments that neither program interprets is stuck in both. -/
def Funs (O : Oracle) (Ps P : Program) (N : Names) (T0 : Nat → Ty) (S : Sig) : Prop :=
  (∀ f is ks k, S.funs f is = some (ks, k) →
    ∃ Tf tparams params body body', FunIn f tparams params body Ps ∧
      FunIn f tparams params body' P ∧
      Encodes N S Tf (S.total f is) (fun x => (params.zip ks).lookup x) body body' k (S.flat f is) ∧
      ∀ tys tps, ResElems S.quant T0 is (O.resolve_all tys tps) →
        (∀ i T, Tf i T → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
          ∀ i T, Tf i T → S.quant i = true → O.resolve (bind_types tparams tps tys) T = T0 i) ∧
  (∀ f is ks k, S.unint f is = some (ks, k) →
    (∃ Tu params body body', InterpIn f (is.map T0) params body Ps ∧
      InterpIn f (is.map fun i => encTy N (T0 i)) params body' P ∧
      Encodes N S Tu (S.total f is) (fun x => (params.zip ks).lookup x) body body' k (S.flat f is) ∧
      (∀ i T, Tu i T → erase (O.resolve [] T) = T0 i) ∧ ∀ i T, Tu i T → S.quant i = true → O.resolve [] T = T0 i) ∨
    NoInterp f (is.map T0) Ps ∧ NoInterp f (is.map fun i => encTy N (T0 i)) P) ∧
  (∀ f tps ks k, S.funsAt f tps = some (ks, k) →
    ∃ Tf tparams params body body', FunIn f tparams params body Ps ∧
      FunIn f tparams params body' P ∧
      Encodes N S Tf (S.totalAt f tps) (fun x => (params.zip ks).lookup x) body body' k false ∧
      ∀ tys, (∀ i T, Tf i T → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
        ∀ i T, Tf i T → S.quant i = true → O.resolve (bind_types tparams tps tys) T = T0 i) ∧
  Inox.CallPred.Same S.calls Ps P

section Evaluation
variable {A A' : Asm} {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool}
  {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- A constant relates to itself. -/
theorem const_rel {b : Expr} {w : Value} {k : Kind} (h : constVal b = some (w, k)) :
    Rel O P N R E T0 S k w w := by
  cases b <;> simp only [constVal, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · exact .int _
  · exact .bool _
  · exact .prim .unit _ rfl

/-- The function of a constant gives it, where it takes the arguments. -/
theorem const_apply {G : Graph} [G.Unfolds] {Q : Program} {b : Expr} {w : Value} {k : Kind}
    (h : constVal b = some (w, k)) {ps : List Param} {e : Env} {vs : List Value} {fuel : Int} {v : Value}
    (hv : fapplyA A G O Q fuel (.ClosureV ps b e) vs = .Ok v) :
    ¬ fuel ≤ 0 ∧ ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧ w = v := by
  obtain ⟨tys, vars⟩ := e
  rw [fapplyA_closure] at hv
  by_cases hf0 : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv
    cases hv
  · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv
    split at hv
    · next bs hbs =>
      refine ⟨hf0, bs, hbs, ?_⟩
      cases b <;> simp only [constVal, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      all_goals
        obtain ⟨rfl, rfl⟩ := h
        simp only [fevalA] at hv
        cases hv
        rfl
    · cases hv
    · cases hv

theorem const_eval {G : Graph} [G.Unfolds] {Q : Program} {b : Expr} {w : Value} {k : Kind}
    (h : constVal b = some (w, k)) {ps : List Param} {e : Env} {vs : List Value} {fuel : Int}
    (hf : ¬ fuel ≤ 0) {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs) :
    fapplyA A G O Q fuel (.ClosureV ps b e) vs = .Ok w := by
  obtain ⟨tys, vars⟩ := e
  rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false hf)]
  simp only [hbs]
  cases b <;> simp only [constVal, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [fevalA]

mutual
/-- A type that resolves to one without the datatype of the encoder doesn't use it. -/
theorem noBag_of_resolve (hO : O.Sound) {N : Names} {tenv : List TypeBinding} : ∀ {T : Ty},
    noBag N (O.resolve tenv T) = true → noBag N T = true
  | .TypeParameter _, _ => rfl
  | .TupleType ts, h => by
    rw [hO.resolve] at h
    simp only [noBag] at h ⊢
    exact noBags_of_resolve hO h
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    rw [hO.resolve] at h
    simp only [noBag] at h ⊢
    exact noBag_of_resolve hO h
  | .MapType k t, h => by
    rw [hO.resolve] at h
    simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_of_resolve hO h.1, noBag_of_resolve hO h.2⟩
  | .FunctionType ts t, h => by
    rw [hO.resolve] at h
    simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_of_resolve hO h.1, noBag_of_resolve hO h.2⟩
  | .ADTType s ts, h => by
    rw [hO.resolve] at h
    simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noBags_of_resolve hO h.2⟩
  | .PiType ps t, h | .SigmaType ps t, h => by
    rw [hO.resolve] at h
    simp only [noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_of_resolve hO h.1, noBag_of_resolve hO h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .PropType, _ => rfl
theorem noBags_of_resolve (hO : O.Sound) {N : Names} {tenv : List TypeBinding} : ∀ {ts : List Ty},
    noBags N (O.resolve_all tenv ts) = true → noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    rw [hO.resolve_all] at h
    simp only [noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_of_resolve hO h.1, noBags_of_resolve hO h.2⟩
theorem noBagPs_of_resolve (hO : O.Sound) {N : Names} {tenv : List TypeBinding} :
    ∀ {ps : List Param}, noBagPs N (O.resolve_params tenv ps) = true → noBagPs N ps = true
  | [], _ => rfl
  | .Param x t :: ps, h => by
    rw [hO.resolve_params] at h
    simp only [noBagPs, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_of_resolve hO h.1, noBagPs_of_resolve hO h.2⟩
end

/-- The type arguments of a call of a function that is given elements, in both programs. -/
theorem poly_tys (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys') {is : List Nat} {tps : List Ty}
    (h : ElemTys Te is tps) :
    ResElems S.quant T0 is (O.resolve_all tys tps) ∧ erase_all (O.resolve_all tys tps) = is.map T0 ∧
      erase_all (O.resolve_all tys' (encTys N tps)) = is.map fun i => encTy N (T0 i) := by
  induction h with
  | nil => simp [hB.sound.resolve_all, encTys]; exact .nil
  | @cons i T is tps h _ ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [encTys]
    simp only [hB.sound.resolve_all _ (_ :: _), erase_all, List.map_cons, hT.1 i T h, hT.2.1 i T h,
      ih3, ih2, and_true]
    exact .cons ⟨hT.1 i T h, hT.2.2.2 i T h⟩ ih1

theorem rel_bagKind (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {i : Nat} {k : Kind}
    (hk : BagKind S i k) {v v' : Value} (h : Rel O P N R E T0 S k v v') : R i v v' := by
  rcases hk with ⟨rfl | rfl, hfo⟩
  · cases h; assumption
  · exact hB.kindR i hfo v v' h

theorem real_prim {n d : Int} {v : Value} (h : real n d = .Ok v) :
    Inox.Prim.PrimC.real.has v = true := by
  obtain ⟨n', d', rfl, h1, h2⟩ := Prim.Valid.real_valid h
  simp [Prim.PrimC.has, h1, h2]

theorem estr_of {O : Oracle} {P : Program} {fuel : Int} {env : Env} {a : Expr} {cs : List Int}
    (h : feval_stringA A noGraph O P fuel env a = .Ok cs) : fevalA A noGraph O P fuel env a = .Ok (.StringV cs) := by
  rw [feval_stringA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem eint_of {O : Oracle} {P : Program} {fuel : Int} {env : Env} {a : Expr} {i : Int}
    (h : feval_intA A noGraph O P fuel env a = .Ok i) : fevalA A noGraph O P fuel env a = .Ok (.IntV i) := by
  rw [feval_intA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem eval_set_ok {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Value}
    (h : feval_setA A noGraph O Q fuel env e = .Ok b) :
    fevalA A noGraph O Q fuel env e = .Ok b ∧ ∃ t xs, b = .SetV t xs := by
  rw [feval_setA] at h
  split at h
  · next v hv =>
    split at h
    · next t xs => cases h; exact ⟨hv, t, xs, rfl⟩
    · cases h
  · cases h
  · cases h

theorem eval_tuple_inv {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : fevalA A noGraph O Q fuel env (.Tuple es) = .Ok (.TupleV vs)) :
    feval_listA A noGraph O Q fuel env es = .Ok vs := by
  simp only [fevalA] at h
  split at h
  · next ws hws => cases h; exact hws
  · cases h
  · cases h

/-- The program constructs a value where the invariant of its sort holds, or is a proposition that the
assignment says holds. -/
theorem construct_iff {Q : Program} {I F : Id → Option Id} {c s : Id} {fs : List (Id × Kind)}
    (h : CtorIn I c s fs Q F) {fuel : Int} {env : Env} {tps : List Ty} {vs : List Value} {v : Value} :
    fconstructA A noGraph O Q fuel env c tps vs = .Ok v ↔
      v = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs ∧ ∀ g, I s = some g →
        ∃ r, fcallA A noGraph O Q fuel g tps (env_types env)
          [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] = .Ok r ∧
          (r = .BoolV true ∨ ∃ t e, r = .PropV t e ∧ A.as e t = some true) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc, _, hs⟩ := h
  rw [fconstructA]
  simp only [hc, hs]
  cases hI : I s with
  | none => simp [eq_comm]
  | some g =>
    simp only [Option.some.injEq, forall_eq']
    cases hr : fcallA A noGraph O (.Program fns cs ss is eqs _) fuel g tps (env_types env)
        [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
    | Ok r =>
      cases r with
      | BoolV b => cases b <;> simp [eq_comm]
      | PropV t e =>
        cases ha : A.as e t with
        | none => simp [ha]
        | some b =>
          cases b with
          | false => simp [ha, eq_comm]
          | true => simp [ha, eq_comm]; exact fun _ => ⟨_, _, ⟨rfl, rfl⟩, ha.symm⟩
      | _ => simp
    | Stuck => simp
    | OutOfFuel => simp

theorem construct_ctor {Q : Program} {I F : Id → Option Id} {c s : Id} {fs : List (Id × Kind)}
    (h : CtorIn I c s fs Q F) (hi : I s = none) (fuel : Int) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstructA A noGraph O Q fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) :=
  (construct_iff h).2 ⟨rfl, fun g hg => by rw [hi] at hg; cases hg⟩

theorem sel_inv {Q : Program} {fuel : Int} {env : Env} {e : Expr} {sel : Id} {v : Value}
    (h : fevalA A noGraph O Q fuel env (.ADTSelector e sel) = .Ok v) :
    ∃ w, fevalA A noGraph O Q fuel env e = .Ok w := by
  simp only [fevalA] at h
  split at h
  · next w hw => exact ⟨w, hw⟩
  · cases h
  · cases h

/-- The fields of the constructor `c` of a program. -/
def fieldsOf : Program → Id → List Param
  | .Program _ cs _ _ _ _, c =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ _ ps) => ps
    | _ => []

theorem substFields_names (ks : List Kind) (fs : List (Id × Kind)) :
    (substFields ks fs).map Prod.fst = fs.map Prod.fst := by
  simp [substFields]

theorem fieldKind_subst (ks : List Kind) (sel : Id) :
    ∀ fs : List (Id × Kind),
      fieldKind (substFields ks fs) sel = (fieldKind fs sel).map (substKind ks)
  | [] => by simp [substFields, fieldKind]
  | (f, k) :: fs => by
    by_cases h : f = sel
    · simp [substFields, fieldKind, h]
    · have := fieldKind_subst ks sel fs
      simp only [substFields] at this
      simp [substFields, fieldKind, h, this]

theorem sel_eval {Q : Program} {I F : Id → Option Id} {c s : Id} {fs : List (Id × Kind)}
    (h : CtorIn I c s fs Q F)
    {fuel : Int} {env : Env} {e : Expr} {tps : List Ty} {vs : List Value}
    (he : fevalA A noGraph O Q fuel env e = .Ok (.ADTV c tps vs)) (sel : Id) :
    paramNames (fieldsOf Q c) = fs.map Prod.fst ∧
      fevalA A noGraph O Q fuel env (.ADTSelector e sel) = select_field (fieldsOf Q c) vs sel := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc, hp, hs⟩ := h
  exact ⟨by simp only [fieldsOf, hc, hp], by simp only [fevalA, he, hc, fieldsOf]⟩

theorem call_inv {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {v : Value} (hc : fcallA A noGraph O Q fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      fevalA A noGraph O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

theorem call_fun {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel) (tps : List Ty)
    (tenv : List TypeBinding) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    fcallA A noGraph O Q fuel f tps tenv vs =
      fevalA A noGraph O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [h, hbs]

theorem uninterp_inv {Q : Program} {f : Id} {tps tps0 : List Ty} {params : List Id}
    {body : Expr} (h : InterpIn f tps0 params body Q) {fuel : Int} {env : Env}
    (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) {es : List Expr} {v : Value}
    (hc : fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) = .Ok v) :
    ∃ vs, feval_listA A noGraph O Q fuel env es = .Ok vs ∧ 0 < fuel ∧
      ∃ bs, bind_all params vs = .Ok bs ∧
        fevalA A noGraph O Q (fuel - 1) (Env.Env [] bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ := h
  rw [fevalA] at hc
  split at hc
  · next vs hvs =>
    by_cases hf : fuel ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
      cases hc
    · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
      simp only [hr, h] at hc
      split at hc
      · next bs hbs => exact ⟨vs, hvs, by omega, bs, hbs, hc⟩
      · cases hc
      · cases hc
  · cases hc
  · cases hc

theorem uninterp_fun {Q : Program} {f : Id} {tps tps0 : List Ty} {params : List Id}
    {body : Expr} (h : InterpIn f tps0 params body Q) {fuel : Int} {env : Env}
    (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) {es : List Expr} {vs : List Value}
    (hvs : feval_listA A noGraph O Q fuel env es = .Ok vs) (hf : 0 < fuel) {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) =
      fevalA A noGraph O Q (fuel - 1) (Env.Env [] bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ := h
  rw [fevalA, hvs]
  simp only []
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hr, h, hbs]

/-- A call of an uninterpreted function where the program has no interpretation is stuck, once its
arguments evaluate. -/
theorem uninterp_none {Q : Program} {f : Id} {tps tps0 : List Ty} (h : NoInterp f tps0 Q) {fuel : Int}
    {env : Env} (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) {es : List Expr}
    {vs : List Value} (hvs : feval_listA A noGraph O Q fuel env es = .Ok vs) (hf : 0 < fuel) :
    fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) = .Stuck := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  have h : lookup_interpretation is f tps0 = .Stuck := h
  rw [fevalA, hvs]
  simp only []
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hr, h]

/-- A call of an uninterpreted function where the program has no interpretation has no value. -/
theorem uninterp_none_ok {Q : Program} {f : Id} {tps tps0 : List Ty} (h : NoInterp f tps0 Q)
    {fuel : Int} {env : Env} (hr : erase_all (O.resolve_all (env_types env) tps) = tps0)
    {es : List Expr} {v : Value} (hc : fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) = .Ok v) :
    False := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  have h : lookup_interpretation is f tps0 = .Stuck := h
  rw [fevalA] at hc
  split at hc
  · by_cases hf : fuel ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
      cases hc
    · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
      simp only [hr, h, reduceCtorEq] at hc
  · cases hc
  · cases hc

/-- The type parameters `[A, B]` of the encoder's function of merges, bound to two type arguments,
resolve to these. -/
theorem resolve_merge_tys (hO : O.Sound) {A B : Id} (hAB : A ≠ B) {tps : List Ty}
    (hl : tps.length = 2) (tys : List TypeBinding) :
    O.resolve_all (bind_types [A, B] tps tys) [.TypeParameter A, .TypeParameter B] =
      O.resolve_all tys tps := by
  match tps, hl with
  | [t, u], _ =>
    have e : ∀ c, O.resolve (bind_types [A, B] [t, u] tys) (.TypeParameter c) =
        match lookup_type (bind_types [A, B] [t, u] tys) c with
        | some (.TypeBinding _ t' env) => O.resolve env t'
        | none => .TypeParameter c := fun c => by rw [hO.resolve]; rfl
    simp only [hO.resolve_all, e]
    simp [bind_types, lookup_type, Ne.symm hAB]

theorem map_has_type_mem (hO : O.Sound) {Q : Program} {env : Env} {u t : Ty} :
    ∀ {xs : List MapEntry}, O.WF (.map_has_type Q env xs u t) →
      O.map_has_type Q env xs u t = true →
      ∀ k w, MapEntry.MapEntry k w ∈ xs → O.has_type Q env k u = true ∧
        O.has_type Q env w t = true
  | [], _, _ => by simp
  | .MapEntry x v :: xs, hw, h => by
    have w2 := hO.wf_map_tail hw h
    rw [hO.map_has_type _ _ _ _ _ hw] at h
    simp only [Bool.and_eq_true] at h
    intro k w hm
    cases List.mem_cons.1 hm with
    | inl e => cases e; exact h.1
    | inr e => exact map_has_type_mem hO w2 h.2 k w e

theorem invCalls (hSo : S.Ok) {Q : Program} (hQ : SortsIn S.sorts S.invs Q) :
    Inox.CallPred.InvCalls S.sorts S.calls Q := by
  intro s tps ctors hs f hf
  rw [sortInv_of hQ hs] at hf
  exact hSo.2.2 s _ f hs hf

/-- The encoder keeps the types of `PureTy`. -/
theorem encTy_pure (N : Names) {D : Sorts} {ok : Ty → Prop} {Pr : Id → Expr → Prop} {B : List Id}
    {t : Ty} (h : PureTy D ok Pr B t) : encTy N t = t := by
  have all : ∀ {ts : List Ty}, (∀ t ∈ ts, encTy N t = t) → encTys N ts = ts := by
    intro ts
    induction ts with
    | nil => intro _; simp only [encTys]
    | cons t ts ih =>
      intro h
      simp only [encTys, h t List.mem_cons_self, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
  have base : ∀ {t : Ty}, encTy N (baseTy t) = baseTy t → encTy N t = t := by
    intro t h
    cases t <;> first | exact h | (simp only [baseTy] at h; simp only [encTy, h])
  have params : ∀ {ps : List Param}, (∀ p ∈ ps, encTy N (paramTy p) = paramTy p) →
      encParams N ps = ps := by
    intro ps
    induction ps with
    | nil => intro _; simp only [encParams]
    | cons p ps ih =>
      intro h
      cases p with
      | Param x t =>
      have h1 := h _ List.mem_cons_self
      simp only [paramTy] at h1
      simp only [encParams, h1, ih fun p hp => h p (List.mem_cons_of_mem _ hp)]
  induction h with
  | int | bool | tparam _ => simp only [encTy]
  | prim h => cases h <;> simp only [encTy]
  | tuple _ ih | adt _ _ _ _ ih => simp only [encTy, all ih]
  | set _ _ ih | refine _ _ _ ih => simp only [encTy, ih]
  | sigma _ _ _ ihps ihu =>
    simp only [encTy, params fun p hp => base (ihps p hp), base ihu]
  | map _ _ _ _ _ ih1 ih2 => simp only [encTy, ih1, ih2]

theorem cond_enc (N : Names) {D : Sorts} {ok : Ty → Prop} {Pr : Id → Expr → Prop} :
    ∀ (n : Nat) {B : List Id} {tenv tenv' : List TypeBinding}, Cond D ok Pr n B tenv tenv' →
      Cond D ok Pr n B tenv (encTBs N tenv)
  | 0, _, _, _, h => h
  | n + 1, B, tenv, _, h => fun a ha => by
    obtain ⟨y, u, uenv, uenv', B', h1, _, hu, hok, hC⟩ := h a ha
    exact ⟨y, u, uenv, encTBs N uenv, B', h1, by
      rw [lookup_encTBs, h1]; simp only [Option.map, encTB, encTy_pure N hu], hu, hok, cond_enc N n hC⟩

/-- The encoder keeps them in their environments. -/
theorem encTy_resolve_pure (hO : O.Sound) (N : Names) {D : Sorts} {ok : Ty → Prop}
    {Pr : Id → Expr → Prop} {n : Nat} {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}
    (h : PureTy D ok Pr B T) (hC : Cond D ok Pr n B tenv tenv') :
    encTy N (erase (O.resolve tenv T)) = erase (O.resolve tenv T) := by
  rw [← erase_enc, ← resolve_enc hO, encTy_pure N h, ← resolve_same hO n h (cond_enc N n hC)]

theorem encTys_resolve_pure (hO : O.Sound) (N : Names) {D : Sorts} {ok : Ty → Prop}
    {Pr : Id → Expr → Prop} {n : Nat} {B : List Id} {tenv tenv' : List TypeBinding}
    (hC : Cond D ok Pr n B tenv tenv') : ∀ {Ts : List Ty}, (∀ T ∈ Ts, PureTy D ok Pr B T) →
      encTys N (erase_all (O.resolve_all tenv Ts)) = erase_all (O.resolve_all tenv Ts)
  | [], _ => by rw [hO.resolve_all]; simp only [erase_all, encTys]
  | T :: Ts, h => by
    rw [hO.resolve_all]
    simp only [erase_all, encTys, encTy_resolve_pure hO N (h T List.mem_cons_self) hC,
      encTys_resolve_pure hO N hC fun T hT => h T (List.mem_cons_of_mem _ hT)]

/-- Values of types of `PureTy` relate to themselves. -/
theorem rel_pure (hO : O.Sound) (hSo : S.Ok) {Q : Program} (hQ : SortsIn S.sorts S.invs Q)
    (hR : PredWF O S.sorts (Inox.CallPred.Pred S.calls) Q) (hKP : KeyPure S T0) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv : List TypeBinding} (vars : List Binding),
        PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B T →
        Cond S.sorts S.ok (Inox.CallPred.Pred S.calls) n B tenv tenv → O.has_type Q (.Env tenv vars) v T = true →
          Rel O P N R E T0 S (pureKind S.paramKind T) v v := by
  have hW := hSo.1
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv vars hT
  induction hT generalizing tenv vars with
  | int =>
    intro _ h
    (rw [hO.has_type] at h <;> try (first | ewf))
    cases v <;> simp at h
    exact .int _
  | bool =>
    intro _ h
    (rw [hO.has_type] at h <;> try (first | ewf))
    cases v <;> simp at h
    exact .bool _
  | prim hp =>
    intro _ h
    cases hp <;> (rw [hO.has_type] at h <;> try (first | ewf)) <;>
      (cases v <;> simp at h) <;> refine .prim _ _ ?_ <;>
      simp only [Prim.PrimC.has, decide_eq_true_eq] <;>
      first
      | exact h
      | (obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact ⟨rfl, rfl, h⟩)
      | (obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact ⟨rfl, rfl, by simpa [fp_format] using (‹fp_format _ _ = true›), h.1, h.2.symm⟩)
  | @tparam a h =>
    intro hC hty
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, hok, hC'⟩ := hC a h
      rw [h1] at h2
      cases h2
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [env_types] at hty
      rw [h1] at hty
      have hr := ihn m (Nat.lt_succ_self m) [] hu hC' hty
      simp only [Sig.ok] at hok
      rw [hok] at hr
      simpa only [pureKind] using hr
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC hty
    cases v
    case ADTV c vtps vs =>
      obtain ⟨fs, hlc, hvt, hps, -⟩ := (has_type_adt hO hQ hs tenv vars c vtps vs args (by pwf)).1 hty
      have hvt : encTys N vtps = vtps := by rw [hvt]; exact encTys_resolve_pure hO N hC ha
      have hc := hSo.2.1 s tps ctors hs c fs (mem_of_lookup' hlc)
      have hC2 := cond_bind (tenv := tenv) (tenv' := tenv) ha hok hl hC
      have hfs := hSo.1 s tps ctors hs c fs (mem_of_lookup' hlc)
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      simp only [pureKind]
      refine .adt hc ?_ (.inl ⟨rfl, hvt⟩)
      simp only [List.map_map]
      clear hlc hv ihn iha hty hc
      generalize ([] : List Binding) = vars0 at hps
      revert hsz hfs hps
      induction vs generalizing fs vars0 with
      | nil =>
        intro _ _ hps
        cases fs with
        | nil => exact .tupleNil
        | cons _ _ => (rw [hO.params_have_types] at hps <;> try (first | ewf)); simp at hps
      | cons w rest ih =>
        intro hfs hsz hps
        cases fs with
        | nil => (rw [hO.params_have_types] at hps <;> try (first | ewf)); simp at hps
        | cons p fs =>
          cases p with
          | Param x t =>
          (rw [hO.params_have_types] at hps <;> try (first | pwf))
          simp only [Bool.and_eq_true, env_bind] at hps
          simp only [List.map_cons, Function.comp, paramTy]
          exact .tupleCons
            (ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0
              (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC2 hps.1)
            (ih fs _ (fun p hp => hfs p (by simp [hp])) (fun w hw => hsz w (by simp [hw]))
              hps.2)
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | @map kt0 t hk0 hkf ht hf hkk ihk ih =>
    intro hC hty
    cases v
    case MapV kt vt xs d =>
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [Bool.and_eq_true] at hty
      obtain ⟨⟨hkt, hvt⟩, hdt, hmt, _⟩ := hty
      have hkt := by classical exact of_decide_eq_true hkt
      have hvt := by classical exact of_decide_eq_true hvt
      simp only [env_types] at hkt hvt
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have hent := map_has_type_mem hO (by pwf) hmt
      simp only [pureKind]
      exact rel_map (.of_mem fun
          | .MapEntry k w, hm => ⟨ihs (sizeOf k) (hsz.2 k w hm).1 k (Nat.le_refl _) n vars hk0 hC
              (hent k w hm).1, ihs (sizeOf w) (hsz.2 k w hm).2 w (Nat.le_refl _) n vars ht hC
              (hent k w hm).2⟩)
        (ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars ht hC hdt)
        ⟨by rw [hkt, encTy_resolve_pure hO N hk0 hC], .inl rfl⟩
        ⟨by rw [hvt, encTy_resolve_pure hO N ht hC], .inl rfl⟩ (by rw [hkt, resolve_closed hO _ _ (flat_closed hkf)]; exact hKP _ hkf hkk)
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | refine ht hp _ ih =>
    intro hC hty
    (rw [hO.has_type] at hty <;> try (first | pwf))
    simp only [Bool.and_eq_true] at hty
    exact ih vars hC hty.1
  | @sigma ps u hps hu hs ihps ihu =>
    intro hC hty
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      have comp : ∀ (pre : List Binding) (w : Value) (t : Ty), sizeOf w < sz →
          PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy t) →
          SigPred (Inox.CallPred.Pred S.calls) (bindIds pre) t → NPL (DCtor S.sorts) pre →
            O.has_type Q (.Env tenv (pre ++ vars)) w t = true →
              Rel O P N R E T0 S (pureKind S.paramKind t) w w ∧ Good (DCtor S.sorts) w := by
        intro pre w t hw hb hsp hN h
        have hwf := comp_wf hQ hW hR n hC pre vars hN w hb hsp (pure_wf hO hQ hW hR _ hb hC w)
        have hbt : O.has_type Q (.Env tenv (pre ++ vars)) w (baseTy t) = true := by
          cases t with
          | RefinementType y t0 q =>
            rw [hO.has_type _ _ _ _ hwf] at h
            simp only [Bool.and_eq_true] at h
            exact h.1
          | _ => exact h
        refine ⟨?_, ?_⟩
        · have := ihs (sizeOf w) hw w (Nat.le_refl _) n (pre ++ vars) hb hC hbt
          cases t <;> simpa [baseTy, pureKind] using this
        · exact has_type_bad hO hQ hW n (pre ++ vars) hb hC hbt
      have wS : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy (paramTy p))) →
            SigOk (Inox.CallPred.Pred S.calls) (bindIds pre) qs u → NPL (DCtor S.sorts) pre →
            O.WF (.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u) :=
        fun qs ws pre hq hsg hN => sigma_wf_of hQ hW hR n hC (fun _ => True)
          (fun w _ t hb vars => pure_wf hO hQ hW hR vars hb hC w) vars u hu qs ws pre hq
          (fun _ _ => trivial) hsg hN
      have sig : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy (paramTy p))) →
          (∀ w ∈ ws, sizeOf w < sz) →
            SigOk (Inox.CallPred.Pred S.calls) (bindIds pre) qs u → NPL (DCtor S.sorts) pre →
              O.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u = true →
                Rel O P N R E T0 S (.tuple (pureKindsP S.paramKind qs ++ [pureKind S.paramKind u]))
                  (.TupleV ws) (.TupleV ws) := by
        intro qs
        induction qs with
        | nil =>
          intro ws pre hq hw hsg hN h
          rw [hO.sigma_has_type _ _ _ _ _ (wS [] ws pre hq hsg hN)] at h
          match ws, hw, h with
          | [w], hw, h =>
            simp only [SigOk] at hsg
            exact .tupleCons (comp pre w u (hw w (by simp)) hu hsg hN h).1 .tupleNil
          | [], _, h => simp at h
          | _ :: _ :: _, _, h => simp at h
        | cons q qs ih =>
          intro ws pre hq hw hsg hN h
          rw [hO.sigma_has_type _ _ _ _ _ (wS (q :: qs) ws pre hq hsg hN)] at h
          cases q with
          | Param x t =>
          cases ws with
          | nil => simp at h
          | cons w ws =>
            simp only [SigOk] at hsg
            have hb : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy t) := by
              simpa [paramTy] using hq (.Param x t) (by simp)
            simp only [Bool.and_eq_true, env_bind] at h
            obtain ⟨h1, hnp⟩ := comp pre w t (hw w (by simp)) hb hsg.1 hN h.1
            have hN' : NPL (DCtor S.sorts) (.Binding x w :: pre) := by
              intro y v hm
              rcases List.mem_cons.1 hm with he | hm
              · cases he; exact hnp
              · exact hN y v hm
            have h2 := ih ws (.Binding x w :: pre) (fun p hp => hq p (by simp [hp]))
              (fun w h => hw w (by simp [h])) hsg.2 hN' (by simpa using h.2)
            simpa [pureKindsP] using Rel.tupleCons h1 h2
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [pureKind]
      exact sig ps vs [] hps hsz hs (fun _ _ h => by cases h) (by simpa using hty)
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | @set t ht hf ih =>
    intro hC hty
    cases v
    case SetV base xs =>
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [Bool.and_eq_true] at hty
      obtain ⟨_h1, hall, _h3⟩ := hty
      have hbt := by classical exact of_decide_eq_true _h1
      simp only [env_types] at hbt
      have hsz : ∀ w ∈ xs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega
      simp only [pureKind]
      refine rel_set (.of_mem fun x hx => ?_)
        ⟨by rw [hbt, encTy_resolve_pure hO N ht hC], .inl rfl⟩
      have hx' : O.has_type Q (.Env tenv vars) x t = true := by
        clear ihn ih hv _h1 _h3
        induction xs with
        | nil => simp at hx
        | cons y ys ihy =>
          rw [hO.all_have_type _ _ _ _ (all_pure_wf hO hQ hW hR vars ht hC _)] at hall
          simp only [Bool.and_eq_true] at hall
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hall.1
          · exact ihy hall.2 (fun w hw => hsz w (by simp [hw])) hx
      exact ihs (sizeOf x) (hsz x hx) x (Nat.le_refl _) n vars ht hC hx'
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | @tuple ts ht iht =>
    intro hC hty
    cases v
    case TupleV vs =>
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [] at hty
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      simp only [pureKind]
      clear iht
      have hp : ∀ t ∈ ts, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B t := ht
      clear ht hv ihn
      revert hty hsz hp
      induction vs generalizing ts with
      | nil =>
        intro hty _ _
        cases ts with
        | nil => exact .tupleNil
        | cons _ _ =>
          (rw [hO.have_types] at hty <;> try (first | ewf)); simp at hty
      | cons w ws ih =>
        intro hty hsz hp
        cases ts with
        | nil => (rw [hO.have_types] at hty <;> try (first | ewf)); simp at hty
        | cons u us =>
          rw [hO.have_types _ _ _ _ (have_types_pure_wf hO hQ hW hR vars hC _ _ hp)] at hty
          simp only [Bool.and_eq_true] at hty
          simp only [pureKinds]
          exact .tupleCons
            (ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) n vars (hp u (by simp)) hC hty.1)
            (ih hty.2 (fun w h => hsz w (by simp [h])) (fun t h => hp t (by simp [h])))
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty

/-! ## The parameters of quantifiers

A quantifier over bags ranges over the encoder's datatype on the encoded side. Each value of a
parameter relates to one of the encoded parameter, and the other way round. -/

theorem erase_resolve_params (hO : O.Sound) (tys : List TypeBinding) : ∀ ps : List Param,
    erase_params (O.resolve_params tys ps) = erase_all (O.resolve_all tys (param_types ps))
  | [] => by rw [hO.resolve_params, hO.resolve_all]; rfl
  | .Param _ t :: ps => by
    rw [hO.resolve_params, hO.resolve_all]
    simp only [param_types, erase_params, erase_all, erase_resolve_params hO tys ps]

theorem erase_resolve_append (hO : O.Sound) (tys : List TypeBinding) : ∀ ts us : List Ty,
    erase_all (O.resolve_all tys (append_types ts us)) =
      append_types (erase_all (O.resolve_all tys ts)) (erase_all (O.resolve_all tys us))
  | [], us => by rw [hO.resolve_all tys []]; rfl
  | t :: ts, us => by
    rw [show append_types (t :: ts) us = t :: append_types ts us from rfl,
      hO.resolve_all tys (t :: append_types ts us), hO.resolve_all tys (t :: ts)]
    simp only [append_types, erase_all, erase_resolve_append hO tys ts us]

/-- A refinement of a type resolves to the same type up to refinements. -/
theorem refines_erase (hO : O.Sound) (tys : List TypeBinding) : ∀ {T A : Ty}, Refines T A →
    erase (O.resolve tys A) = erase (O.resolve tys T)
  | _, _, .refl => rfl
  | _, _, .refine h => by
    rw [hO.resolve]
    simpa only [erase] using refines_erase hO tys h
  | _, _, .tupleCons h hr => by
    have e1 := refines_erase hO tys h
    have e2 := refines_erase hO tys hr
    simp only [hO.resolve tys (.TupleType _), erase, Ty.TupleType.injEq] at e2 ⊢
    simp only [hO.resolve_all tys (_ :: _), erase_all, e1, e2]
  | _, _, .bag h | _, _, .set h => by
    rw [hO.resolve, hO.resolve tys (_ : Ty)]
    simp only [erase, refines_erase hO tys h]
  | _, _, .map hk h => by
    rw [hO.resolve, hO.resolve tys (.MapType _ _)]
    simp only [erase, refines_erase hO tys hk, refines_erase hO tys h]
  | _, _, .adt h => by
    have e := refines_erase hO tys h
    simp only [hO.resolve tys (.TupleType _), hO.resolve tys (.ADTType _ _), erase,
      Ty.TupleType.injEq] at e ⊢
    rw [e]
  | _, _, .fn h hr => by
    have e := refines_erase hO tys h
    simp only [hO.resolve tys (.TupleType _), hO.resolve tys (.FunctionType _ _), erase,
      Ty.TupleType.injEq] at e ⊢
    rw [e, refines_erase hO tys hr]
  | _, _, .pi h hr => by
    have e := refines_erase hO tys h
    simp only [hO.resolve tys (.TupleType _), hO.resolve tys (.FunctionType _ _),
      hO.resolve tys (.PiType _ _), erase, Ty.TupleType.injEq] at e ⊢
    rw [erase_resolve_params hO, e, refines_erase hO tys hr]
  | _, _, .sigma h => by
    have e := refines_erase hO tys h
    simp only [hO.resolve tys (.TupleType _), hO.resolve tys (.SigmaType _ _), erase,
      Ty.TupleType.injEq] at e ⊢
    rw [← e, erase_resolve_append hO, erase_resolve_params hO, hO.resolve_all tys [_]]
    dsimp only
    rw [hO.resolve_all tys []]
    rfl

/-- The types of the elements that a refinement of the type of elements gives resolve to `T0`, up
to refinements. -/
theorem elem_erase (hO : O.Sound) {Te T0 : Ty} {tys : List TypeBinding}
    (hT : erase (O.resolve tys Te) = T0) {A : Ty} (hA : Refines Te A) :
    erase_all (O.resolve_all tys [A]) = [T0] := by
  simp only [hO.resolve_all, erase_all, List.cons.injEq, and_true]
  rw [refines_erase hO tys hA, hT]

/-- The typing of a list of values, where that of their tuple is well-founded. -/
theorem have_types_wf (hO : O.Sound) {Q : Program} {env : Env} {vs : List Value} {ts : List Ty}
    (h : O.WF (.has_type Q env (.TupleV vs) (.TupleType ts))) : O.WF (.have_types Q env vs ts) := by
  refine hO.wf_sub' h _ ?_
  have e := hO.has_type _ _ _ _ h
  simp only at e
  simp only [Oracle.rhsWith, Oracle.answer, e, flipAt, ite_true]
  cases O.have_types Q env vs ts <;> simp

/-- The typing of a tuple is that of its first component and of the others. -/
theorem tuple_typed (hO : O.Sound) {Q : Program} {env : Env} {v : Value} {vs : List Value} {t : Ty}
    {ts : List Ty} (h1 : O.WF (.has_type Q env v t))
    (h2 : O.WF (.has_type Q env (.TupleV vs) (.TupleType ts))) :
    O.WF (.has_type Q env (.TupleV (v :: vs)) (.TupleType (t :: ts))) ∧
      O.has_type Q env (.TupleV (v :: vs)) (.TupleType (t :: ts)) =
        (O.has_type Q env v t && O.has_type Q env (.TupleV vs) (.TupleType ts)) := by
  have w := Oracle.WF.have_types_cons h1 (have_types_wf hO h2)
  have w' : O.WF (.has_type Q env (.TupleV (v :: vs)) (.TupleType (t :: ts))) :=
    Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]
      exact w.agree hqa Oracle.consistent_detAnswer
  refine ⟨w', ?_⟩
  rw [hO.has_type _ _ _ _ w', hO.has_type _ _ _ _ h2]
  simp only
  rw [hO.have_types _ _ _ _ w]

/-- The type arguments of the construction of a bag, at a refinement of the type of elements. -/
theorem lit_types (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {i : Nat} {T A : Ty} {tys tys' : List TypeBinding} (hT : TysAt O N Q Te T0 tys tys') (hi : Te i T)
    (hA : Refines (encTy N T) A) :
    erase_all (O.resolve_all tys' [A]) = [encTy N (T0 i)] :=
  elem_erase hB.sound (hT.2.1 i T hi) hA

/-- The type of a literal of bags is that of the elements, up to refinements. -/
theorem lit_erase (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {i : Nat} {T A : Ty} {tys tys' : List TypeBinding} (hT : TysAt O N Q Te T0 tys tys') (hi : Te i T) (hA : Refines T A) :
    erase (O.resolve tys A) = erase (T0 i) := by
  rw [refines_erase hB.sound tys hA, hT.1 i T hi, hB.erased]

/-- The typing of values as `t` in one program and as `t'` in the other: it is well-founded, and
each value of one relates to one of the other. -/
structure TypedAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (tys tys' : List TypeBinding) (t t' : Ty) (k : Kind) : Prop where
  wfS : ∀ vars v, O.WF (.has_type Ps (.Env tys vars) v t)
  wfP : ∀ vars v, O.WF (.has_type P (.Env tys' vars) v t')
  fwd : ∀ vars vars' v, O.has_type Ps (.Env tys vars) v t = true →
    ∃ v', O.has_type P (.Env tys' vars') v' t' = true ∧ Rel O P N R E T0 S k v v'
  back : ∀ vars vars' v', O.has_type P (.Env tys' vars') v' t' = true →
    ∃ v, O.has_type Ps (.Env tys vars) v t = true ∧ Rel O P N R E T0 S k v v'

/-- `TypedAlike` for the values of a size below `n`. -/
structure TypedBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (tys tys' : List TypeBinding) (t t' : Ty) (k : Kind) (n : Nat) : Prop where
  wfS : ∀ vars v, sizeOf v < n → O.WF (.has_type Ps (.Env tys vars) v t)
  wfP : ∀ vars v, sizeOf v < n → O.WF (.has_type P (.Env tys' vars) v t')
  fwd : ∀ vars vars' v, sizeOf v < n → O.has_type Ps (.Env tys vars) v t = true →
    ∃ v', O.Det (.has_type P (.Env tys' vars') v' t') true ∧ Rel O P N R E T0 S k v v'
  back : ∀ vars vars' v', sizeOf v' < n → O.has_type P (.Env tys' vars') v' t' = true →
    ∃ v, O.Det (.has_type Ps (.Env tys vars) v t) true ∧ Rel O P N R E T0 S k v v'

theorem TypedAlike.below (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind}
    (h : TypedAlike O Ps P N R E T0 S tys tys' t t' k) (n : Nat) :
    TypedBelow O Ps P N R E T0 S tys tys' t t' k n :=
  ⟨fun vars v _ => h.wfS vars v, fun vars v _ => h.wfP vars v, 
    fun vars vars' v _ hv => let ⟨v', h1, h2⟩ := h.fwd vars vars' v hv
      ⟨v', hO.det_true (h.wfP vars' v') h1, h2⟩,
    fun vars vars' v _ hv => let ⟨v', h1, h2⟩ := h.back vars vars' v hv
      ⟨v', hO.det_true (h.wfS vars v') h1, h2⟩⟩

theorem TypedAlike.of_below (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind}
    (h : ∀ n, TypedBelow O Ps P N R E T0 S tys tys' t t' k n) :
    TypedAlike O Ps P N R E T0 S tys tys' t t' k :=
  ⟨fun vars v => (h _).wfS vars v (Nat.lt_succ_self _), fun vars v => (h _).wfP vars v (Nat.lt_succ_self _),
    fun vars vars' v hv => let ⟨v', h1, h2⟩ := (h _).fwd vars vars' v (Nat.lt_succ_self _) hv
      ⟨v', hO.det h1, h2⟩,
    fun vars vars' v hv => let ⟨v', h1, h2⟩ := (h _).back vars vars' v (Nat.lt_succ_self _) hv
      ⟨v', hO.det h1, h2⟩⟩

theorem TypedBelow.mono {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind} {n m : Nat}
    (h : TypedBelow O Ps P N R E T0 S tys tys' t t' k n) (hm : m ≤ n) :
    TypedBelow O Ps P N R E T0 S tys tys' t t' k m :=
  ⟨fun vars v hv => h.wfS vars v (Nat.lt_of_lt_of_le hv hm),
    fun vars v hv => h.wfP vars v (Nat.lt_of_lt_of_le hv hm),
    fun vars vars' v hv => h.fwd vars vars' v (Nat.lt_of_lt_of_le hv hm),
    fun vars vars' v hv => h.back vars vars' v (Nat.lt_of_lt_of_le hv hm)⟩

/-- A bag of the semantics relates to its encoding. -/
theorem rel_entries {i : Nat} (hE : KeyEq O Ps (Dom (R i)) (E i)) (hR : KeyRel O P (R i) (E i))
    (hfo : S.foElem i = true) (t : Ty) (ht : erase t = erase (T0 i)) {xs xs' : List BagEntry} (h : EntriesRel (R i) xs xs')
    (hxs : Canon (E i) (Dom (R i)) xs) (hpos : ∀ y n, BagEntry.BagEntry y n ∈ xs' → 0 ≤ n) :
    Rel O P N R E T0 S (.bag i) (.BagV t xs) (encodeBag N (encTy N (T0 i)) xs') := by
  have hto := treeOf_entries N (encTy N (T0 i)) hpos
  obtain ⟨c, args, he, hc⟩ := encodeEntries_ctor (N := N) (encTy N (T0 i)) xs'
  have henc := enc_entries (N := N) hE hR (encTy N (T0 i)) h hxs
  rw [encodeBag, he]
  rw [he] at henc hto
  exact .bag i t xs c args hxs henc hc ht hto hfo

/-- The entries of a canonical bag are distinct, with enough fuel. -/
theorem canon_distinct (hO : O.Sound) {Q : Program} {K : Value → Prop} {E : Value → Value → Bool}
    (hE : KeyEq O Q K E)
    (hnc : ∀ v, K v → contains_function v = false) :
    ∀ {xs : List BagEntry}, Canon E K xs →
      ∃ N : Int, ∀ fuel, N ≤ fuel → distinct_values O Q fuel (bag_elems xs) = .Ok true
  | [], _ => ⟨0, fun _ _ => by simp [bag_elems, distinct_values]⟩
  | .BagEntry x n :: rest, ⟨hx, _, h0, hrest⟩ => by
    have key : ∀ {ys : List BagEntry}, Canon E K ys → mult E ys x = 0 →
        ∃ N : Int, ∀ fuel, N ≤ fuel → O.set_contains Q fuel (bag_elems ys) x = .Ok false := by
      intro ys
      induction ys with
      | nil => intro _ _; exact ⟨0, fun _ _ => by rw [hO.set_contains]; simp [bag_elems]⟩
      | cons e ys ih =>
        cases e with
        | BagEntry y m =>
        rintro ⟨hy, hm, _, hys⟩ h
        simp only [mult] at h
        have hyx : E y x = false := by
          cases h' : E y x with
          | false => rfl
          | true => rw [h'] at h; simp at h; omega
        rw [hyx] at h
        obtain ⟨N1, h1⟩ := ih hys (by simpa using h)
        obtain ⟨N2, h2⟩ := (hE.eq y x hy hx).ev
        refine ⟨max N1 N2, fun fuel hf => ?_⟩
        rw [hO.set_contains]
        simp only [bag_elems, h2 fuel (by omega), hyx]
        exact h1 fuel (by omega)
    obtain ⟨N1, h1⟩ := key hrest h0
    obtain ⟨N2, h2⟩ := canon_distinct hO hE hnc hrest
    refine ⟨max N1 N2, fun fuel hf => ?_⟩
    simp only [bag_elems]
    rw [distinct_values]
    rw [Inox.without_functions_eq fun y hy =>
      let ⟨m, hm⟩ := Inox.mem_bag_elems hy
      hnc y (canon_key hrest hm)]
    simp only [hnc x hx, Bool.false_eq_true, ↓reduceDIte, h1 fuel (by omega)]
    exact h2 fuel (by omega)

/-- The elements of a tree are smaller than it. -/
theorem tree_size {K : Value → Prop} {t : Value} (h : Tree N K t) :
    Tree N (fun v => K v ∧ sizeOf v < sizeOf t) t := by
  have mono : ∀ {K K' : Value → Prop} {t : Value}, (∀ v, K v → K' v) → Tree N K t → Tree N K' t := by
    intro K K' t hk h
    induction h with
    | leaf tps => exact .leaf tps
    | elem tps v n hv hn => exact .elem tps v n (hk v hv) hn
    | node tps op a b _ _ ha hb => exact .node tps op a b ha hb
  induction h with
  | leaf tps => exact .leaf tps
  | elem tps v n hv hn => exact .elem tps v n ⟨hv, by simp; omega⟩ hn
  | node tps op a b _ _ ha hb =>
    exact .node tps op a b (mono (fun v h => ⟨h.1, Nat.lt_trans h.2 (by simp; omega)⟩) ha)
      (mono (fun v h => ⟨h.1, Nat.lt_trans h.2 (by simp; omega)⟩) hb)

/-- The bags of a type, in the input, and the encoder's bags of its encoding, where the values of
the type are elements `i`. -/
theorem bag_below (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {i : Nat} {A A' : Ty} {k : Kind}
    {tys tys' : List TypeBinding} {n : Nat} (hA : TypedBelow O Ps P N R E T0 S tys tys' A A' k n)
    (hk : BagKind S i k) (eS' : erase (O.resolve tys A) = T0 i)
    (eP : erase_all (O.resolve_all tys' [A']) = [encTy N (T0 i)]) :
    TypedBelow O Ps P N R E T0 S tys tys' (.BagType A) (.ADTType N.wbag [A']) (.bag i) (n + 1) := by
  have hO := hB.sound
  have hfo := hk.2
  have fwd : ∀ vars v, sizeOf v < n → O.has_type Ps (.Env tys vars) v A = true →
      ∃ v', O.Det (.has_type P (.Env tys' []) v' A') true ∧ R i v v' := fun vars v hs h =>
    let ⟨v', h1, h2⟩ := hA.fwd vars [] v hs h
    ⟨v', h1, rel_bagKind hB hk h2⟩
  have e0 : erase (T0 i) = T0 i := hB.erased i
  have wS : ∀ vars {v : Value}, sizeOf v < n + 1 → ∀ x, sizeOf x < sizeOf v →
      O.WF (.has_type Ps (.Env tys vars) x A) := fun vars v hv x hx => hA.wfS vars x (by omega)
  refine ⟨fun vars v hv => bag_wf (wS vars hv), fun vars v hv => wrap_wf hO hB.names hB.bags hB.sort
    hB.onlyTrees hB.wrap hB.onlyWrap v (fun x hx => hA.wfP [] x (by omega)) vars,
    fun vars vars' v hs hv => ?_, fun vars vars' v' hs hv => ?_⟩
  · obtain ⟨b, xs, rfl, hb, hk, fuel, hd⟩ := (bag_iff hO (wS vars hs)).1 hv
    have hs : ∀ x n', BagEntry.BagEntry x n' ∈ xs → sizeOf x < n := fun x n' h => by
      have := bag_size b h; omega
    have canon : ∀ ys, (∀ y m, BagEntry.BagEntry y m ∈ ys →
        (0 < m ∧ O.has_type Ps (.Env tys vars) y A = true) ∧ sizeOf y < n) →
        distinct_values O Ps fuel (bag_elems ys) = .Ok true → Canon (E i) (Dom (R i)) ys := by
      intro ys
      induction ys with
      | nil => intro _ _; trivial
      | cons e rest ih =>
        cases e with
        | BagEntry x m =>
        intro hk hd
        have hx := hk x m List.mem_cons_self
        have hkr := fun y m hy => hk y m (List.mem_cons_of_mem _ hy)
        have toK : ∀ y m, BagEntry.BagEntry y m ∈ rest → Dom (R i) y := fun y m hy =>
          let ⟨v', _, h⟩ := fwd vars y (hkr y m hy).2 (hkr y m hy).1.2; ⟨v', h⟩
        have hKx : Dom (R i) x := let ⟨v', _, h⟩ := fwd vars x hx.2 hx.1.2; ⟨v', h⟩
        simp only [bag_elems] at hd
        rw [distinct_values, dite_eq_right (by simp [(hB.noClosure i hfo _ _ hKx.choose_spec).1]),
          Inox.without_functions_eq fun y hy =>
            let ⟨m, hm⟩ := Inox.mem_bag_elems hy
            let ⟨v', h⟩ := toK y m hm
            (hB.noClosure i hfo y v' h).1] at hd
        split at hd
        · next c hc =>
          split at hd
          · cases hd
          · next hcf =>
            obtain rfl : c = false := by simpa using hcf
            exact ⟨hKx, hx.1.1, mult_zero_of_contains hO (hB.keyS i hfo) hKx toK hc, ih hkr hd⟩
        · cases hd
        · cases hd
    have hcan := canon xs (fun y m h => ⟨hk y m h, hs y m h⟩) hd
    have enc : ∀ ys, (∀ y m, BagEntry.BagEntry y m ∈ ys →
        (0 < m ∧ O.has_type Ps (.Env tys vars) y A = true) ∧ sizeOf y < n) →
        ∃ ys', EntriesRel (R i) ys ys' ∧ ∀ y m, BagEntry.BagEntry y m ∈ ys' →
          0 < m ∧ O.Det (.has_type P (.Env tys' []) y A') true := by
      intro ys
      induction ys with
      | nil => exact fun _ => ⟨[], .nil, fun _ _ h => by cases h⟩
      | cons e rest ih =>
        cases e with
        | BagEntry x m =>
        intro hk
        have hx := hk x m List.mem_cons_self
        obtain ⟨x', h1, h2⟩ := fwd vars x hx.2 hx.1.2
        obtain ⟨rest', h3, h4⟩ := ih fun y m hy => hk y m (List.mem_cons_of_mem _ hy)
        refine ⟨.BagEntry x' m :: rest', .cons m h2 h3, fun y m hy => ?_⟩
        rcases List.mem_cons.1 hy with e | hy
        · cases e; exact ⟨hx.1.1, h1⟩
        · exact h4 y m hy
    obtain ⟨xs', hr, hk'⟩ := enc xs fun y m h => ⟨hk y m h, hs y m h⟩
    exact ⟨encodeBag N (encTy N (T0 i)) xs', (has_type_bag hO hB.names hB.bags hB.sort
        hB.wrap eP (fun y n hy => (hk' y n hy).1) (fun y n hy => (hk' y n hy).2) vars'),
      rel_entries (hB.keyS i hfo) (hB.key i hfo) hfo b
        (by rw [hb]; change erase (O.resolve tys A) = _; rw [eS', e0]) hr hcan
        (fun y n hy => Int.le_of_lt (hk' y n hy).1)⟩
  · obtain ⟨c, args, rfl, hc, ht, hto⟩ := wrap_of_typed hO hB.typing hB.names hB.bags hB.sort hB.onlyTrees
      hB.wrap hB.onlyWrap hv
    have hto := hto _ eP
    rw [eP] at ht hs hto ⊢
    have ht := tree_size ht
    obtain ⟨xs, hxs, hk, henc⟩ := tree_enc_keys hO hB.names hB.bags (hB.keyS i hfo) (hB.key i hfo)
      (J := fun v => O.Det (.has_type Ps (.Env tys vars) v A) true)
      (fun v' hv => by
        have hs' : sizeOf v' < n := by
          simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hs hv
          omega
        obtain ⟨v, h1, h2⟩ := hA.back vars [] v' hs' hv.1
        exact ⟨v, h1, rel_bagKind hB hk h2⟩) ht
    have pos : ∀ {ys}, Canon (E i) (Dom (R i)) ys → ∀ x m, BagEntry.BagEntry x m ∈ ys → 0 < m := by
      intro ys
      induction ys with
      | nil => exact fun _ _ _ h => by cases h
      | cons e rest ih =>
        cases e with
        | BagEntry y l =>
        intro hc x m h
        rcases List.mem_cons.1 h with e | h
        · cases e; exact hc.2.1
        · exact ih hc.2.2.2 x m h
    exact ⟨.BagV (T0 i) xs, bag_det hO (by simp only [env_types, eS', e0])
      (fun x m h => ⟨pos hxs x m h, hk x m h⟩) (by
        obtain ⟨N, hN⟩ := canon_distinct hO (hB.keyS i hfo) (fun v ⟨v', h⟩ => (hB.noClosure i hfo v v' h).1) hxs
        exact ⟨N, hN N (Int.le_refl _)⟩), .bag i (T0 i) xs c args hxs henc hc rfl hto hfo⟩

/-- `bag_below` for values of any size. -/
theorem bag_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {i : Nat} {A A' : Ty} {k : Kind}
    {tys tys' : List TypeBinding} (hA : TypedAlike O Ps P N R E T0 S tys tys' A A' k)
    (hk : BagKind S i k) (eS' : erase (O.resolve tys A) = T0 i)
    (eP : erase_all (O.resolve_all tys' [A']) = [encTy N (T0 i)]) :
    TypedAlike O Ps P N R E T0 S tys tys' (.BagType A) (.ADTType N.wbag [A']) (.bag i) :=
  .of_below hB.sound fun n => (bag_below hB (hA.below hB.sound n) hk eS' eP).mono (Nat.le_succ n)

/-- The type of the elements of a set or of the entries of a map, in the environment, up to
refinements, and what the encoder makes of it. -/
theorem refines_enc (hO : O.Sound) {tys tys' : List TypeBinding} (hr : TysRel N tys tys')
    {T A A' : Ty} (hA : Refines T A) (hA' : Refines (encTy N T) A') (hn : noBag N T = true) :
    erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A)) ∧
      noBag N (erase (O.resolve tys A)) = true := by
  rw [refines_erase hO tys hA, refines_erase hO tys' hA', hr.1, resolve_enc hO, erase_enc]
  exact ⟨rfl, noBag_erase N _ (noBag_resolve hO N tys T (hr.2 _ hO) hn)⟩

/-- The elements of sets are distinct when those that they relate to are. -/
theorem distinct_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {k : Kind} (hk : Fo S k)
    {xs xs' : List Value} (h : Each (Rel O P N R E T0 S k) xs xs') :
    (∃ fuel, distinct_values O Ps fuel xs = .Ok true) ↔
      ∃ fuel, distinct_values O P fuel xs' = .Ok true := by
  obtain ⟨E', hE⟩ := hB.keyK k hk
  obtain ⟨A, hA, hk⟩ := hk
  exact distinct_iff hB.sound hE (fun v v' h => ⟨v', h⟩)
    (fun _ => rel_value_eq hB) (rel_closure hB k) h

/-- The sets of a type, in the input, and those of its encoding. -/
theorem set_below (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' : Ty} {k : Kind}
    {tys tys' : List TypeBinding} {n : Nat}
    (hA : TypedBelow O Ps P N R E T0 S tys tys' A A' k n) (hk : Fo S k)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A)) ∧
      noBag N (erase (O.resolve tys A)) = true) :
    TypedBelow O Ps P N R E T0 S tys tys' (.SetType A) (.SetType A') (.set k) (n + 1) := by
  have hO := hB.sound
  have wS : ∀ vars {v : Value}, sizeOf v < n + 1 → ∀ x, sizeOf x < sizeOf v →
      O.WF (.has_type Ps (.Env tys vars) x A) := fun vars v hv x hx => hA.wfS vars x (by omega)
  have wP : ∀ vars {v : Value}, sizeOf v < n + 1 → ∀ x, sizeOf x < sizeOf v →
      O.WF (.has_type P (.Env tys' vars) x A') := fun vars v hv x hx => hA.wfP vars x (by omega)
  refine ⟨fun vars v hv => set_wf (wS vars hv), fun vars v hv => set_wf (wP vars hv),
    fun vars vars' v hs hv => ?_, fun vars vars' v' hs hv => ?_⟩
  · obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (set_iff hO (wS vars hs)).1 hv
    obtain ⟨xs', hr, hx'⟩ := Each.exists fun x h =>
      hA.fwd vars vars' x (by have := set_size b h; omega) (hx x h)
    simp only [env_types] at hb
    obtain ⟨b', he, ht⟩ := tyEnc_right (N := N) b (by rw [hb]; exact hT.2)
    exact ⟨.SetV b' xs', set_det hO (by rw [he, hb]; exact hT.1.symm) hx'
      ((distinct_alike hB hk hr).1 hd), rel_set hr ht⟩
  · obtain ⟨b, xs', rfl, hb, hx, hd⟩ := (set_iff hO (wP vars' hs)).1 hv
    obtain ⟨xs, hr, hx'⟩ := Each.exists fun x h =>
      hA.back vars vars' x (by have := set_size b h; omega) (hx x h)
    simp only [env_types] at hb
    obtain ⟨b0, he, ht⟩ := tyEnc_left (N := N) _ b (hb.trans hT.1) hT.2
    exact ⟨.SetV b0 xs, set_det hO he hx' ((distinct_alike hB hk hr.symm).2 hd), rel_set hr.symm ht⟩

/-- `set_below` for values of any size. -/
theorem set_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' : Ty} {k : Kind}
    {tys tys' : List TypeBinding} (hA : TypedAlike O Ps P N R E T0 S tys tys' A A' k) (hk : Fo S k)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A)) ∧
      noBag N (erase (O.resolve tys A)) = true) :
    TypedAlike O Ps P N R E T0 S tys tys' (.SetType A) (.SetType A') (.set k) :=
  .of_below hB.sound fun n => (set_below hB (hA.below hB.sound n) hk hT).mono (Nat.le_succ n)

/-- The maps of a type, in the input, and those of its encoding. -/
theorem map_below (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' B B' : Ty} {kk kv : Kind}
    {tys tys' : List TypeBinding} {n : Nat}
    (hA : TypedBelow O Ps P N R E T0 S tys tys' A A' kk n)
    (hV : TypedBelow O Ps P N R E T0 S tys tys' B B' kv n) (hk : Fo S kk)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A)) ∧
      noBag N (erase (O.resolve tys A)) = true)
    (hU : erase (O.resolve tys' B') = encTy N (erase (O.resolve tys B)) ∧
      noBag N (erase (O.resolve tys B)) = true)
    (hkk : S.keyTy (fun i T => T = T0 i) kk (erase (O.resolve tys A))) :
    TypedBelow O Ps P N R E T0 S tys tys' (.MapType A B) (.MapType A' B') (.map kk kv) (n + 1) := by
  have hO := hB.sound
  have below : ∀ {Q : Program} {env : Env} {T : Ty},
      (∀ v, sizeOf v < n → O.WF (.has_type Q env v T)) → ∀ {v : Value}, sizeOf v < n + 1 →
      ∀ x, sizeOf x < sizeOf v → O.WF (.has_type Q env x T) := fun h v hv x hx => h x (by omega)
  refine ⟨fun vars v hv => map_wf (below (hA.wfS vars) hv) (below (hV.wfS vars) hv),
    fun vars v hv => map_wf (below (hA.wfP vars) hv) (below (hV.wfP vars) hv),
    fun vars vars' v hs hv => ?_, fun vars vars' v' hs hv => ?_⟩
  · obtain ⟨b, c, xs, d, rfl, hb, hc, hd, hx, hn⟩ :=
      (map_iff hO (below (hA.wfS vars) hs) (below (hV.wfS vars) hs)).1 hv
    have sz : ∀ {k w}, MapEntry.MapEntry k w ∈ xs → sizeOf k < n ∧ sizeOf w < n := fun h => by
      have := map_size (d := d) b c h; omega
    obtain ⟨d', hd', hrd⟩ := hV.fwd vars vars' d (by have := default_size d xs b c; omega) hd
    obtain ⟨xs', hr, hx'⟩ := Each.exists (xs := xs)
      (R := EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv))
      (Q := fun e : MapEntry => match e with
        | .MapEntry k w => O.Det (.has_type P (.Env tys' vars') k A') true ∧
        O.Det (.has_type P (.Env tys' vars') w B') true)
      fun | .MapEntry k w, h =>
            let ⟨k', h1, h2⟩ := hA.fwd vars vars' k (sz h).1 (hx k w h).1
            let ⟨w', h3, h4⟩ := hV.fwd vars vars' w (sz h).2 (hx k w h).2
            ⟨.MapEntry k' w', ⟨h1, h3⟩, ⟨h2, h4⟩⟩
    simp only [env_types] at hb hc
    obtain ⟨b', he, ht⟩ := tyEnc_right (N := N) b (by rw [hb]; exact hT.2)
    obtain ⟨c', he', ht'⟩ := tyEnc_right (N := N) c (by rw [hc]; exact hU.2)
    exact ⟨.MapV b' c' xs' d',
      map_det hO (by rw [he, hb]; exact hT.1.symm) (by rw [he', hc]; exact hU.1.symm) hd'
        (fun k w h => hx' _ h) ((distinct_alike hB hk hr.keys).1 hn),
      rel_map hr hrd ht ht' (by rw [hb]; exact hkk)⟩
  · obtain ⟨b, c, xs', d', rfl, hb, hc, hd, hx, hn⟩ :=
      (map_iff hO (below (hA.wfP vars') hs) (below (hV.wfP vars') hs)).1 hv
    have sz : ∀ {k w}, MapEntry.MapEntry k w ∈ xs' → sizeOf k < n ∧ sizeOf w < n := fun h => by
      have := map_size (d := d') b c h; omega
    obtain ⟨d, hd', hrd⟩ := hV.back vars vars' d' (by have := default_size d' xs' b c; omega) hd
    obtain ⟨xs, hr, hx'⟩ := Each.exists (xs := xs')
      (R := fun e' e => EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv) e e')
      (Q := fun e : MapEntry => match e with
        | .MapEntry k w => O.Det (.has_type Ps (.Env tys vars) k A) true ∧
        O.Det (.has_type Ps (.Env tys vars) w B) true)
      fun | .MapEntry k' w', h =>
            let ⟨k, h1, h2⟩ := hA.back vars vars' k' (sz h).1 (hx k' w' h).1
            let ⟨w, h3, h4⟩ := hV.back vars vars' w' (sz h).2 (hx k' w' h).2
            ⟨.MapEntry k w, ⟨h1, h3⟩, ⟨h2, h4⟩⟩
    simp only [env_types] at hb hc
    obtain ⟨b0, he, ht⟩ := tyEnc_left (N := N) _ b (hb.trans hT.1) hT.2
    obtain ⟨c0, he', ht'⟩ := tyEnc_left (N := N) _ c (hc.trans hU.1) hU.2
    exact ⟨.MapV b0 c0 xs d,
      map_det hO he he' hd' (fun k w h => hx' _ h)
        ((distinct_alike hB hk hr.symm.keys).2 hn),
      rel_map hr.symm hrd ht ht' (by rw [he]; exact hkk)⟩

/-- `map_below` for values of any size. -/
theorem map_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' B B' : Ty} {kk kv : Kind}
    {tys tys' : List TypeBinding} (hA : TypedAlike O Ps P N R E T0 S tys tys' A A' kk)
    (hV : TypedAlike O Ps P N R E T0 S tys tys' B B' kv) (hk : Fo S kk)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A)) ∧
      noBag N (erase (O.resolve tys A)) = true)
    (hU : erase (O.resolve tys' B') = encTy N (erase (O.resolve tys B)) ∧
      noBag N (erase (O.resolve tys B)) = true)
    (hkk : S.keyTy (fun i T => T = T0 i) kk (erase (O.resolve tys A))) :
    TypedAlike O Ps P N R E T0 S tys tys' (.MapType A B) (.MapType A' B') (.map kk kv) :=
  .of_below hB.sound fun n =>
    (map_below hB (hA.below hB.sound n) (hV.below hB.sound n) hk hT hU hkk).mono (Nat.le_succ n)

theorem tuple_size {v : Value} {vs : List Value} :
    sizeOf v < sizeOf (Value.TupleV (v :: vs)) ∧
      sizeOf (Value.TupleV vs) < sizeOf (Value.TupleV (v :: vs)) := by
  simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec]
  have : 0 < sizeOf v := by cases v <;> simp <;> omega
  omega

/-- The typing of tuples, by their first component and the others. -/
theorem tuple_wf (hO : O.Sound) {Q : Program} {env : Env} {t : Ty} {ts : List Ty} {v : Value}
    (h1 : ∀ u, sizeOf u < sizeOf v → O.WF (.has_type Q env u t))
    (h2 : ∀ u, sizeOf u < sizeOf v → O.WF (.has_type Q env u (.TupleType ts))) :
    O.WF (.has_type Q env v (.TupleType (t :: ts))) := by
  cases v
  case TupleV vs =>
    cases vs with
    | nil =>
      have w : O.WF (.have_types Q env [] (t :: ts)) := by wf_leaf
      wf_of [w]
    | cons v vs => exact (tuple_typed hO (h1 v tuple_size.1) (h2 _ tuple_size.2)).1
  all_goals wf_leaf

theorem tuple_iff (hO : O.Sound) {Q : Program} {env : Env} {t : Ty} {ts : List Ty} {v : Value}
    (h1 : ∀ u, sizeOf u < sizeOf v → O.WF (.has_type Q env u t))
    (h2 : ∀ u, sizeOf u < sizeOf v → O.WF (.has_type Q env u (.TupleType ts))) :
    O.has_type Q env v (.TupleType (t :: ts)) = true ↔ ∃ u us, v = .TupleV (u :: us) ∧
      O.has_type Q env u t = true ∧ O.has_type Q env (.TupleV us) (.TupleType ts) = true := by
  constructor
  · intro hv
    have hv' := hv
    rw [hO.has_type _ _ _ _ (tuple_wf hO h1 h2)] at hv'
    cases v <;> simp only [Bool.false_eq_true] at hv'
    rename_i vs
    cases vs with
    | nil =>
      rw [hO.have_types _ _ _ _ (by wf_leaf)] at hv'
      cases hv'
    | cons u us =>
      rw [(tuple_typed hO (h1 u tuple_size.1) (h2 _ tuple_size.2)).2, Bool.and_eq_true] at hv
      exact ⟨u, us, rfl, hv⟩
  · rintro ⟨u, us, rfl, h3, h4⟩
    rw [(tuple_typed hO (h1 u tuple_size.1) (h2 _ tuple_size.2)).2, h3, h4]
    rfl

theorem tuple_det (hO : O.Sound) {Q : Program} {env : Env} {t : Ty} {ts : List Ty} {u : Value}
    {us : List Value} (h1 : O.Det (.has_type Q env u t) true)
    (h2 : O.Det (.has_type Q env (.TupleV us) (.TupleType ts)) true) :
    O.Det (.has_type Q env (.TupleV (u :: us)) (.TupleType (t :: ts))) true := by
  have h := tuple_typed hO ⟨_, h1⟩ ⟨_, h2⟩
  refine hO.det_true h.1 ?_
  simp only [Oracle.answer]
  have e1 : O.has_type Q env u t = true := hO.det h1
  have e2 : O.has_type Q env (.TupleV us) (.TupleType ts) = true := hO.det h2
  rw [h.2, e1, e2]
  rfl

theorem nil_typed (hO : O.Sound) (Q : Program) (env : Env) (v : Value) :
    O.WF (.has_type Q env v (.TupleType [])) ∧
      (O.has_type Q env v (.TupleType []) = true ↔ v = .TupleV []) := by
  have w : O.WF (.has_type Q env v (.TupleType [])) := by
    cases v
    case TupleV vs =>
      have w : O.WF (.have_types Q env vs []) := by cases vs <;> wf_leaf
      wf_of [w]
    all_goals wf_leaf
  refine ⟨w, ?_⟩
  rw [hO.has_type _ _ _ _ w]
  cases v <;> simp only [Bool.false_eq_true, reduceCtorEq]
  rename_i vs
  rw [hO.have_types _ _ _ _ (by cases vs <;> wf_leaf)]
  cases vs <;> simp

/-- The tuples of types whose values relate. -/
theorem nil_alike (hO : O.Sound) {tys tys' : List TypeBinding} :
    TypedAlike O Ps P N R E T0 S tys tys' (.TupleType []) (.TupleType []) (.tuple []) := by
  have e := nil_typed (O := O) hO
  refine ⟨fun _ _ => (e _ _ _).1, fun _ _ => (e _ _ _).1, fun _ _ v hv => ?_, fun _ _ v hv => ?_⟩ <;>
    · obtain rfl := (e _ _ _).2.1 hv
      exact ⟨.TupleV [], (e _ _ _).2.2 rfl, .tupleNil⟩

@[inherit_doc nil_alike]
theorem cons_below (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {ts ts' : List Ty} {k : Kind}
    {ks : List Kind} {n : Nat} (hA : TypedBelow O Ps P N R E T0 S tys tys' t t' k n)
    (hr : TypedBelow O Ps P N R E T0 S tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks) n) :
    TypedBelow O Ps P N R E T0 S tys tys' (.TupleType (t :: ts))
      (.TupleType (t' :: ts')) (.tuple (k :: ks)) (n + 1) := by
  have below : ∀ {Q : Program} {env : Env} {T : Ty},
      (∀ v, sizeOf v < n → O.WF (.has_type Q env v T)) → ∀ {v : Value}, sizeOf v < n + 1 →
      ∀ x, sizeOf x < sizeOf v → O.WF (.has_type Q env x T) := fun h v hv x hx => h x (by omega)
  refine ⟨fun vars v hv => tuple_wf hO (below (hA.wfS vars) hv) (below (hr.wfS vars) hv),
    fun vars v hv => tuple_wf hO (below (hA.wfP vars) hv) (below (hr.wfP vars) hv),
    fun vars vars' v hs hv => ?_, fun vars vars' v hs hv => ?_⟩
  · obtain ⟨u, us, rfl, h1, h2⟩ :=
      (tuple_iff hO (below (hA.wfS vars) hs) (below (hr.wfS vars) hs)).1 hv
    have sz := tuple_size (v := u) (vs := us)
    obtain ⟨u', h1', r1⟩ := hA.fwd vars vars' u (by omega) h1
    obtain ⟨us', h2', r2⟩ := hr.fwd vars vars' _ (by omega) h2
    obtain ⟨us', rfl⟩ : ∃ ws, us' = .TupleV ws := by cases r2 <;> exact ⟨_, rfl⟩
    exact ⟨_, tuple_det hO h1' h2', .tupleCons r1 r2⟩
  · obtain ⟨u, us, rfl, h1, h2⟩ :=
      (tuple_iff hO (below (hA.wfP vars') hs) (below (hr.wfP vars') hs)).1 hv
    have sz := tuple_size (v := u) (vs := us)
    obtain ⟨u', h1', r1⟩ := hA.back vars vars' u (by omega) h1
    obtain ⟨us', h2', r2⟩ := hr.back vars vars' _ (by omega) h2
    obtain ⟨us', rfl⟩ : ∃ ws, us' = .TupleV ws := by cases r2 <;> exact ⟨_, rfl⟩
    exact ⟨_, tuple_det hO h1' h2', .tupleCons r1 r2⟩

@[inherit_doc nil_alike]
theorem cons_alike (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {ts ts' : List Ty} {k : Kind}
    {ks : List Kind} (hA : TypedAlike O Ps P N R E T0 S tys tys' t t' k)
    (hr : TypedAlike O Ps P N R E T0 S tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks)) :
    TypedAlike O Ps P N R E T0 S tys tys' (.TupleType (t :: ts))
      (.TupleType (t' :: ts')) (.tuple (k :: ks)) :=
  .of_below hO fun n => (cons_below hO (hA.below hO n) (hr.below hO n)).mono (Nat.le_succ n)

/-- The values of a type refined by a predicate, and those of its encoding, where those of the type
relate and the predicate has the same truth on values that relate. -/
theorem refine_alike (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind} {x : Id}
    {p p' : Expr} (h : TypedAlike O Ps P N R E T0 S tys tys' t t' k)
    (hp : ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
      O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
      O.holds Ps (.Env tys (.Binding x v :: vars)) p =
        O.holds P (.Env tys' (.Binding x v' :: vars')) p') :
    TypedAlike O Ps P N R E T0 S tys tys' (.RefinementType x t p) (.RefinementType x t' p') k := by
  -- the question asks for the truth of the predicate only on values of the type
  have wf : ∀ (Q : Program) (tenv : List TypeBinding) (vars : List Binding) (v : Value) (t : Ty)
      (p : Expr), O.WF (.has_type Q (.Env tenv vars) v t) →
      (O.has_type Q (.Env tenv vars) v t = true → O.WF (.holds Q (.Env tenv (.Binding x v :: vars)) p)) →
      O.WF (.has_type Q (.Env tenv vars) v (.RefinementType x t p)) := fun Q tenv vars v t p h1 h2 =>
    ⟨_, Oracle.Det.step (β := O.has_type Q (.Env tenv vars) v t &&
        O.holds Q (.Env tenv (.Binding x v :: vars)) p) fun qa hqa => by
      have e := hqa _ _ (hO.det_answer h1)
      cases hb : O.has_type Q (.Env tenv vars) v t with
      | false =>
        have e : qa (.has_type Q (.Env tenv vars) v t) = false := e.trans hb
        cases v <;> simp only [Oracle.rhsWith, e, Bool.false_and]
      | true =>
        have e : qa (.has_type Q (.Env tenv vars) v t) = true := e.trans hb
        have e2 := hqa _ _ (hO.det_answer (h2 hb))
        simp only [Oracle.answer] at e2
        cases v <;> simp only [Oracle.rhsWith, env_bind, e, e2]⟩
  have iff : ∀ (Q : Program) (tenv : List TypeBinding) (vars : List Binding) (v : Value) (t : Ty)
      (p : Expr), O.WF (.has_type Q (.Env tenv vars) v (.RefinementType x t p)) →
      (O.has_type Q (.Env tenv vars) v (.RefinementType x t p) = true ↔
        O.has_type Q (.Env tenv vars) v t = true ∧
          O.holds Q (.Env tenv (.Binding x v :: vars)) p = true) := fun Q tenv vars v t p hw => by
    rw [hO.has_type _ _ _ _ hw]
    cases v <;> simp only [env_bind, Bool.and_eq_true]
  have wS : ∀ vars v, O.WF (.has_type Ps (.Env tys vars) v (.RefinementType x t p)) := fun vars v =>
    wf _ _ _ _ _ _ (h.wfS vars v) fun hv =>
      let ⟨v', _, hr⟩ := h.fwd vars vars v hv
      (hp vars vars v v' hr).1
  have wP : ∀ vars v, O.WF (.has_type P (.Env tys' vars) v (.RefinementType x t' p')) := fun vars v =>
    wf _ _ _ _ _ _ (h.wfP vars v) fun hv =>
      let ⟨v', _, hr⟩ := h.back vars vars v hv
      (hp vars vars v' v hr).2.1
  refine ⟨wS, wP, fun vars vars' v hv => ?_, fun vars vars' v' hv => ?_⟩
  · obtain ⟨h1, h2⟩ := (iff _ _ _ _ _ _ (wS vars v)).1 hv
    obtain ⟨v', h3, hr⟩ := h.fwd vars vars' v h1
    exact ⟨v', (iff _ _ _ _ _ _ (wP vars' v')).2 ⟨h3, (hp vars vars' v v' hr).2.2 ▸ h2⟩, hr⟩
  · obtain ⟨h1, h2⟩ := (iff _ _ _ _ _ _ (wP vars' v')).1 hv
    obtain ⟨v, h3, hr⟩ := h.back vars vars' v' h1
    exact ⟨v, (iff _ _ _ _ _ _ (wS vars v)).2 ⟨h3, (hp vars vars' v v' hr).2.2 ▸ h2⟩, hr⟩

/-- The values of a type of elements that quantifiers range over are typed alike. -/
theorem elem_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {tys tys' : List TypeBinding}
    {i : Nat} {A A' : Ty} {k : Kind} (hq : S.quant i = true) (hk : BagKind S i k)
    (eS : O.resolve tys A = T0 i) (eP : O.resolve tys' A' = encTy N (T0 i)) :
    TypedAlike O Ps P N R E T0 S tys tys' A A' k := by
  have rel : ∀ v v', R i v v' → Rel O P N R E T0 S k v v' := fun v v' h => by
    rcases hk with ⟨rfl | rfl, hfo⟩
    · exact .elem i v v' h
    · exact hB.relK i hfo v v' h
  have hA := hB.typed i hq
  refine ⟨fun vars v => hA.tyS.wf tys vars _ v eS, fun vars v => hA.tyP.wf tys' vars _ v eP,
    fun vars vars' v hv => ?_, fun vars vars' v hv => ?_⟩
  · rw [hA.tyS.same tys vars _ v eS] at hv
    obtain ⟨v', h1, h2⟩ := hA.fwd v hv
    exact ⟨v', by rw [hA.tyP.same tys' vars' _ v' eP]; exact h1, rel v v' h2⟩
  · rw [hA.tyP.same tys' vars' _ v eP] at hv
    obtain ⟨v', h1, h2⟩ := hA.back v hv
    exact ⟨v', by rw [hA.tyS.same tys vars _ v' eS]; exact h1, rel v' v h2⟩

/-- The values of a type of `PureTy` are typed alike, and relate to themselves. -/
theorem pure_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {tys tys' : List TypeBinding} {t : Ty}
    (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t) :
    TypedAlike O Ps P N R E T0 S tys tys' t t (pureKind S.paramKind t) := by
  have hO := hB.sound
  have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  have e : ∀ vars vars' v, O.has_type Ps (.Env tys vars) v t = O.has_type P (.Env tys' vars') v t :=
    fun vars vars' v => has_type_same hO hB.sortsS hB.sortsP hSo.1 pS pP
      (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v) v
      (Nat.le_refl _) 0 vars vars' h (by simp [Cond])
  have r : ∀ vars v, O.has_type Ps (.Env tys vars) v t = true →
      Rel O P N R E T0 S (pureKind S.paramKind t) v v := fun vars v hv =>
    rel_pure hO hSo hB.sortsS pS hB.keyPure (sizeOf v) v (Nat.le_refl _) 0 vars h (by simp [Cond]) hv
  exact ⟨fun vars v => pure_wf hO hB.sortsS hSo.1 pS (n := 0) (tenv' := tys) vars h
      (by simp [Cond]) v,
    fun vars v => pure_wf hO hB.sortsP hSo.1 pP (n := 0) (tenv' := tys') vars h (by simp [Cond]) v,
    fun vars vars' v hv => ⟨v, by rw [← e vars vars' v]; exact hv, r vars v hv⟩,
    fun vars vars' v hv => by
      rw [← e vars vars' v] at hv
      exact ⟨v, hv, r vars v hv⟩⟩

/-! ## Sorts at type arguments of other kinds

A sort with type parameters at type arguments of other kinds than `S.paramKind` has values of the kind
`.app s ks`, whose fields are of the kinds of `S.pctors` at the kinds `ks` of the type arguments. -/

/-- The type parameters `G` are bound in `tenv` to types of their kinds, up to `n` bindings deep. -/
def CondI (S : Sig) : Nat → List (Id × Kind) → List TypeBinding → Prop
  | 0, G, _ => G = []
  | n + 1, G, tenv => ∀ a k, G.lookup a = some k → ∃ u uenv G', lookup_type tenv a =
      some (.TypeBinding a u uenv) ∧ S.inst G' u k ∧ CondI S n G' uenv

theorem _root_.Inox.Typing.PureTy.mono {D : Sorts} {ok ok' : Ty → Prop} {Pr : Id → Expr → Prop} (hok : ∀ t, ok t → ok' t)
    {B B' : List Id} (hB : ∀ a ∈ B, a ∈ B') {t : Ty} (h : PureTy D ok Pr B t) : PureTy D ok' Pr B' t := by
  induction h with
  | int => exact .int _
  | bool => exact .bool _
  | prim h => exact .prim _ h
  | tuple _ ih => exact .tuple ih
  | set _ hf ih => exact .set ih hf
  | tparam h => exact .tparam (hB _ h)
  | adt hs hl _ hok' ih => exact .adt hs hl ih (fun t ht => hok t (hok' t ht))
  | refine _ hp hc ih => exact .refine ih hp hc
  | sigma _ _ hs ihps ihu => exact .sigma ihps ihu hs
  | map _ hkf _ hf hkk ihk iht => exact .map ihk hkf iht hf hkk

theorem sortsWF_true {D : Sorts} {ok : Ty → Prop} {Pr : Id → Expr → Prop} (h : SortsWF D ok Pr) :
    SortsWF D (fun _ => True) Pr :=
  fun s tps ctors hs c ps hc p hp => (h s tps ctors hs c ps hc p hp).mono (fun _ _ => trivial) fun _ h => h

theorem _root_.Inox.Typing.PureTy.tuple_inv {D : Sorts} {ok : Ty → Prop} {Pr : Id → Expr → Prop} {B : List Id} {ts : List Ty}
    (h : PureTy D ok Pr B (.TupleType ts)) : ∀ t ∈ ts, PureTy D ok Pr B t := by
  cases h with
  | tuple ht => exact ht
  | prim hp => cases hp

theorem mem_fst_of_lookup {β : Type} : ∀ {G : List (Id × β)} {a : Id} {k : β}, G.lookup a = some k →
    a ∈ G.map Prod.fst
  | [], _, _, h => by simp at h
  | (b, l) :: G, a, k, h => by
    by_cases e : a = b
    · simp [e]
    · have e' : (a == b) = false := by simpa using e
      simp only [List.lookup, e'] at h
      exact List.mem_cons_of_mem _ (mem_fst_of_lookup h)

theorem lookup_of_mem_fst {β : Type} : ∀ {G : List (Id × β)} {a : Id}, a ∈ G.map Prod.fst →
    ∃ k, G.lookup a = some k
  | [], _, h => by simp at h
  | (b, l) :: G, a, h => by
    by_cases e : a = b
    · exact ⟨l, by simp [List.lookup, e]⟩
    · have e' : (a == b) = false := by simpa using e
      simp only [List.map_cons, List.mem_cons, e, false_or] at h
      simpa [List.lookup, e'] using lookup_of_mem_fst h

theorem inst_pure {G : List (Id × Kind)} {t : Ty} {k : Kind} (h : S.inst G t k) :
    PureTy S.sorts (fun _ => True) (Inox.CallPred.Pred S.calls) (G.map Prod.fst) t := by
  induction h with
  | pure h => exact h.mono (fun _ _ => trivial) fun _ h => by simp at h
  | tparam h => exact .tparam (mem_fst_of_lookup h)
  | tupleNil => exact .tuple (by simp)
  | tupleCons _ _ ih ihr =>
    have := ihr.tuple_inv
    exact .tuple fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ih
      · exact this t ht
  | app hs hl _ _ ih => exact .adt hs hl ih.tuple_inv fun _ _ => trivial

theorem CondI.cond : ∀ (n : Nat) {G : List (Id × Kind)} {tenv : List TypeBinding}, CondI S n G tenv →
    Cond S.sorts (fun _ => True) (Inox.CallPred.Pred S.calls) n (G.map Prod.fst) tenv tenv
  | 0, G, _, h => by simp only [CondI] at h; subst h; simp [Cond]
  | n + 1, G, tenv, h => fun a ha => by
    obtain ⟨k, hk⟩ := lookup_of_mem_fst ha
    obtain ⟨u, uenv, G', h1, h2, h3⟩ := h a k hk
    exact ⟨a, u, uenv, uenv, G'.map Prod.fst, h1, h1, inst_pure h2, trivial, CondI.cond n h3⟩

theorem pureKind_baseTy (κ : Kind) : ∀ t : Ty, pureKind κ (baseTy t) = pureKind κ t
  | .RefinementType _ t _ => by simp [baseTy, pureKind]
  | t => by cases t <;> simp [baseTy, pureKind]

theorem substKinds_cat (ks : List Kind) : ∀ (as bs : List Kind),
    substKinds ks (as ++ bs) = substKinds ks as ++ substKinds ks bs
  | [], _ => rfl
  | a :: as, bs => by simp only [List.cons_append, substKinds, substKinds_cat ks as bs]

/-- The kinds of the values of a type of `PureTy` without type parameters have no kinds of type
parameters in them. -/
theorem substKind_pureKind (ks : List Kind) (κ : Kind) {D : Sorts} {ok : Ty → Prop}
    {Pr : Id → Expr → Prop} {B : List Id} {t : Ty} (h : PureTy D ok Pr B t) :
    B = [] → substKind ks (pureKind κ t) = pureKind κ t := by
  intro hB
  induction h with
  | int | bool => simp [pureKind, substKind]
  | prim h => cases h <;> simp [pureKind, substKind]
  | @tuple ts ht ih =>
    simp only [pureKind, substKind]
    congr 1
    clear ht
    induction ts with
    | nil => rfl
    | cons t ts ihl =>
      simp only [pureKinds, substKinds, ih t (by simp),
        ihl (fun t ht => ih t (List.mem_cons_of_mem _ ht))]
  | set _ _ ih => simp only [pureKind, substKind, ih]
  | tparam h => subst hB; simp at h
  | adt => simp [pureKind, substKind]
  | refine _ _ _ ih => simp only [pureKind, ih]
  | @sigma ps u _ _ _ ihps ihu =>
    have hl : ∀ ps : List Param, (∀ p ∈ ps, substKind ks (pureKind κ (baseTy (paramTy p))) =
        pureKind κ (baseTy (paramTy p))) → substKinds ks (pureKindsP κ ps) = pureKindsP κ ps := by
      intro ps h
      induction ps with
      | nil => rfl
      | cons p ps ihl =>
        cases p with
        | Param x t =>
        have h1 := h (.Param x t) (by simp)
        simp only [paramTy, pureKind_baseTy] at h1
        simp only [pureKindsP, substKinds, h1, ihl (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    simp only [pureKind, substKind, substKinds_cat, substKinds, hl ps ihps]
    rw [← pureKind_baseTy κ u, ihu]
  | map _ _ _ _ _ ih1 ih2 => simp only [pureKind, substKind, ih1 , ih2]

theorem lookup_map_snd (f : Kind → Kind) : ∀ (l : List (Id × Kind)) (x : Id),
    (l.map fun p => (p.1, f p.2)).lookup x = (l.lookup x).map f
  | [], _ => rfl
  | (y, k) :: l, x => by
    simp only [List.map_cons, List.lookup]
    split <;> simp_all [lookup_map_snd f l x]

/-- `InstKind` where the kinds of the type parameters are substituted. -/
theorem InstKind.subst (ks : List Kind) {G : List (Id × Kind)} {t : Ty} {k : Kind} (h : S.inst G t k) :
    S.inst (G.map fun p => (p.1, substKind ks p.2)) t (substKind ks k) := by
  induction h with
  | pure h => rw [substKind_pureKind ks _ h rfl]; exact .pure h
  | tparam h => exact .tparam (by rw [lookup_map_snd, h]; rfl)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr =>
    simp only [substKind, substKinds] at ihr ⊢
    exact .tupleCons ih ihr
  | app hs hl _ hp ih =>
    simp only [substKind] at ih ⊢
    exact .app hs hl ih hp

theorem pureKinds_getElem? (κ : Kind) : ∀ (ts : List Ty) (i : Nat),
    (pureKinds κ ts)[i]? = ts[i]?.map (pureKind κ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, i + 1 => by simpa [pureKinds] using pureKinds_getElem? κ ts i

/-- The components of a type of tuples of `InstKind`. -/
theorem inst_tuple {G : List (Id × Kind)} : ∀ {args : List Ty} {ks : List Kind},
    S.inst G (.TupleType args) (.tuple ks) → ∀ (i : Nat) t, args[i]? = some t → S.inst G t ((ks[i]?).getD .int)
  | [], _, _, i, t, h => by simp at h
  | a :: args, ks, h, i, t, ht => by
    cases h with
    | pure hp =>
      rw [pureKinds_getElem?, ht]
      exact .pure (hp.tuple_inv t (List.mem_of_getElem? ht))
    | tupleCons h1 hr =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht; exact h1
      | succ i => simpa using inst_tuple hr i t (by simpa using ht)

/-- The type parameters of a sort bound to type arguments of `InstKind`. -/
theorem inst_bind {G : List (Id × Kind)} {ks : List Kind} {tenv : List TypeBinding} :
    ∀ (tps : List Id) (args : List Ty) (n : Nat), args.length = tps.length →
      (∀ i t, args[i]? = some t → S.inst G t ((ks[n + i]?).getD .int)) →
      ∀ a k, ((paramKindsAt n tps).map fun p => (p.1, substKind ks p.2)).lookup a = some k →
        ∃ u, lookup_type (bind_types tps args tenv) a = some (.TypeBinding a u tenv) ∧ S.inst G u k
  | [], _, _, _, _, a, k, h => by simp [paramKindsAt] at h
  | b :: tps, [], _, hl, _, _, _, _ => by simp at hl
  | b :: tps, t :: args, n, hl, ha, a, k, h => by
    by_cases e : a = b
    · subst e
      simp only [paramKindsAt, List.map_cons, List.lookup, beq_self_eq_true, Option.some.injEq,
        substKind] at h
      subst h
      exact ⟨t, by simp [bind_types, lookup_type], by simpa using ha 0 t rfl⟩
    · have e' : (a == b) = false := by simpa using e
      simp only [paramKindsAt, List.map_cons, List.lookup, e'] at h
      obtain ⟨u, h1, h2⟩ := inst_bind (tenv := tenv) tps args (n + 1) (by simpa using hl)
        (fun i t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using ha (i + 1) t (by simpa using ht))
        a k h
      exact ⟨u, by simp [bind_types, lookup_type, e, h1], h2⟩

/-- The types of `PureTy` don't use the datatype of the encoder, where the sorts have none of its name. -/
theorem noBag_resolve_pure (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Pr : Id → Expr → Prop}
    (hW : ∀ d, D N.wbag ≠ some d) : ∀ (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding},
      PureTy D ok Pr B T → Cond D ok Pr n B tenv tenv' → noBag N (erase (O.resolve tenv T)) = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' h
  have all : ∀ {ts : List Ty}, (∀ t ∈ ts, noBag N (erase (O.resolve tenv t)) = true) →
      noBags N (erase_all (O.resolve_all tenv ts)) = true := by
    intro ts
    induction ts with
    | nil => intro _; rw [hO.resolve_all]; simp only [erase_all, noBags]
    | cons t ts ih =>
      intro h
      rw [hO.resolve_all]
      simp only [erase_all, noBags, h t List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht),
        Bool.and_true]
  induction h with
  | int | bool => intro _; rw [hO.resolve]; rfl
  | prim h => intro _; cases h <;> (rw [hO.resolve]; rfl)
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, hok, hC'⟩ := hC a h
      rw [hO.resolve]
      simp only [h1]
      exact ihn m (Nat.lt_succ_self m) hu hC'
  | tuple _ ih =>
    intro hC
    rw [hO.resolve]
    simpa only [erase, noBag] using all fun t ht => ih t ht hC
  | set _ _ ih => intro hC; rw [hO.resolve]; simpa only [erase, noBag] using ih hC
  | map _ _ _ _ _ ih ih' =>
    intro hC; rw [hO.resolve]; simp only [erase, noBag, ih hC, ih' hC, Bool.and_true]
  | refine _ _ _ ih => intro hC; rw [hO.resolve]; simpa only [erase] using ih hC
  | @adt s args tps ctors hs _ _ _ ih =>
    intro hC
    rw [hO.resolve]
    simp only [erase, noBag, Bool.and_eq_true, bne_iff_ne]
    exact ⟨fun e => hW _ (e ▸ hs), all fun t ht => ih t ht hC⟩
  | @sigma ps u _ _ _ ih ihu =>
    intro hC
    have base : ∀ t, noBag N (erase (O.resolve tenv (baseTy t))) = true →
        noBag N (erase (O.resolve tenv t)) = true := by
      intro t h
      cases t with
      | RefinementType _ _ _ => rw [hO.resolve]; simpa only [baseTy, erase] using h
      | _ => exact h
    have params : ∀ ps, (∀ p ∈ ps, noBag N (erase (O.resolve tenv (paramTy p))) = true) →
        noBags N (erase_params (O.resolve_params tenv ps)) = true := by
      intro ps
      induction ps with
      | nil => intro _; rw [hO.resolve_params]; simp only [erase_params, noBags]
      | cons p ps ih =>
        intro h
        cases p
        rw [hO.resolve_params]
        simp only [erase_params, noBags, Bool.and_eq_true]
        exact ⟨h _ List.mem_cons_self, ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
    rw [hO.resolve]
    simp only [erase, noBag]
    exact noBags_append N (params ps fun p hp => base _ (ih p hp hC))
      (by simp only [noBags, base _ (ihu hC), Bool.and_true])


theorem noBags_resolve_pure (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Pr : Id → Expr → Prop}
    (hW : ∀ d, D N.wbag ≠ some d) {n : Nat} {B : List Id} {tenv tenv' : List TypeBinding}
    (hC : Cond D ok Pr n B tenv tenv') : ∀ {ts : List Ty}, (∀ t ∈ ts, PureTy D ok Pr B t) →
      noBags N (erase_all (O.resolve_all tenv ts)) = true
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    rw [hO.resolve_all]
    simp only [erase_all, noBags, noBag_resolve_pure hO hW n (h t List.mem_cons_self) hC,
      noBags_resolve_pure hO hW hC fun t ht => h t (List.mem_cons_of_mem _ ht), Bool.and_self]

/-- Values of types of `InstKind` relate to themselves, at their kinds. -/
theorem rel_inst (hO : O.Sound) (hSo : S.Ok) (hPc : S.PCtorsOk) (hw : ∀ d, S.sorts N.wbag ≠ some d)
    {Q : Program} (hQ : SortsIn S.sorts S.invs Q)
    (hR : PredWF O S.sorts (Inox.CallPred.Pred S.calls) Q) (hKP : KeyPure S T0) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {G : List (Id × Kind)} {T : Ty} {k : Kind}
      {tenv : List TypeBinding} (vars : List Binding), S.inst G T k → CondI S n G tenv →
        O.has_type Q (.Env tenv vars) v T = true → Rel O P N R E T0 S k v v := by
  have hW := sortsWF_true hSo.1
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro G T k tenv vars hT hC hty
  have wf : ∀ {T : Ty} {k : Kind} (vars : List Binding) (v : Value), S.inst G T k →
      O.WF (.has_type Q (.Env tenv vars) v T) :=
    fun vars v h => pure_wf hO hQ hW hR vars (inst_pure h) (hC.cond n) v
  cases hT with
  | pure h => exact rel_pure hO hSo hQ hR hKP (sizeOf v) v (Nat.le_refl _) 0 vars h (by simp [Cond]) hty
  | tparam h =>
    rw [hO.has_type _ _ _ _ (wf vars v (.tparam h))] at hty
    cases n with
    | zero => simp only [CondI] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨u, uenv, G', h1, h2, hC'⟩ := hC _ _ h
      simp only [env_types] at hty
      rw [h1] at hty
      exact ihn m (Nat.lt_succ_self m) [] h2 hC' hty
  | tupleNil =>
    rw [hO.has_type _ _ _ _ (wf vars v .tupleNil)] at hty
    cases v <;> simp at hty
    rename_i vs
    cases vs with
    | nil => exact .tupleNil
    | cons => rw [hO.have_types _ _ _ _ (by wf_leaf)] at hty; simp at hty
  | tupleCons h hr =>
    cases v with
    | TupleV vs =>
      cases vs with
      | nil =>
        rw [hO.has_type _ _ _ _ (wf vars _ (.tupleCons h hr))] at hty
        simp only at hty
        rw [hO.have_types _ _ _ _ (by wf_leaf)] at hty
        simp at hty
      | cons w ws =>
        rw [(tuple_typed hO (wf vars w h) (wf vars _ hr)).2] at hty
        simp only [Bool.and_eq_true] at hty
        have s1 : sizeOf w < sz := by simp at hv; omega
        have s2 : sizeOf (Value.TupleV ws) < sz := by simp at hv ⊢; omega
        exact .tupleCons (ihs _ s1 w (Nat.le_refl _) n vars h hC hty.1)
          (ihs _ s2 _ (Nat.le_refl _) n vars hr hC hty.2)
    | _ => rw [hO.has_type _ _ _ _ (wf vars _ (.tupleCons h hr))] at hty; simp at hty
  | @app s args ks tps ctors hs hl ha hp =>
    cases v with
    | ADTV c vtps vs =>
      obtain ⟨fs, hlc, hvt, hps, -⟩ :=
        (has_type_adt hO hQ hs tenv vars c vtps vs args (wf vars _ (.app hs hl ha hp))).1 hty
      have hCc := hC.cond n
      have hpa := (inst_pure ha).tuple_inv
      have hvt' : encTys N vtps = vtps := by rw [hvt]; exact encTys_resolve_pure hO N hCc hpa
      have hnb : noBags N vtps = true := by rw [hvt]; exact noBags_resolve_pure hO hw hCc hpa
      obtain ⟨pfs, hpc, hpf⟩ := hPc s tps ctors hs hp c fs (mem_of_lookup' hlc)
      refine .app hpc ?_ hvt'.symm hnb
      rw [substFields_snd]
      have hC2 : CondI S (n + 1) ((paramKindsAt 0 tps).map fun p => (p.1, substKind ks p.2))
          (bind_types tps args tenv) := fun a k hk => by
        obtain ⟨u, h1, h2⟩ := inst_bind (tenv := tenv) tps args 0 hl
          (fun i t ht => by simpa using inst_tuple ha i t ht) a k hk
        exact ⟨u, tenv, G, h1, h2, hC⟩
      have hCb := cond_bind (tenv := tenv) (tenv' := tenv) hpa (fun _ _ => trivial) hl hCc
      have hfs := fun p hp => (hSo.1 s tps ctors hs c fs (mem_of_lookup' hlc) p hp).mono
        (ok' := fun _ => True) (fun _ _ => trivial) (fun _ h => h)
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      clear hlc hv ihn hty hpc hp
      generalize ([] : List Binding) = vars0 at hps
      generalize pfs.map Prod.snd = fks at hpf ⊢
      revert hsz hpf hps hfs
      induction vs generalizing fs fks vars0 with
      | nil =>
        intro _ _ hps hpf
        cases fs with
        | nil => cases fks with
          | nil => exact .tupleNil
          | cons => simp [PFields] at hpf
        | cons => (rw [hO.params_have_types] at hps <;> try wf_leaf); simp at hps
      | cons w rest ih =>
        intro hfs hsz hps hpf
        cases fs with
        | nil => (rw [hO.params_have_types] at hps <;> try wf_leaf); simp at hps
        | cons p fs =>
          cases fks with
          | nil => simp [PFields] at hpf
          | cons fk fks =>
          cases p with
          | Param x t =>
          simp only [PFields] at hpf
          rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hR hCb _ _ _ hfs)] at hps
          simp only [Bool.and_eq_true, env_bind] at hps
          simp only [substKinds]
          exact .tupleCons
            (ihs _ (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0 (hpf.1.subst ks) hC2 hps.1)
            (ih fs _ fks (fun p hp => hfs p (by simp [hp])) (fun w hw => hsz w (by simp [hw])) hps.2
              hpf.2)
    | _ => rw [hO.has_type _ _ _ _ (wf vars _ (.app hs hl ha hp))] at hty; simp at hty


/-- The values of a type of `InstKind` are typed alike, and relate to themselves. -/
theorem inst_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hPc : S.PCtorsOk)
    (hw : ∀ d, S.sorts N.wbag ≠ some d) (hC : Inox.CallPred.Same S.calls Ps P) {tys tys' : List TypeBinding}
    {t : Ty} {k : Kind} (h : S.inst [] t k) :
    TypedAlike O Ps P N R E T0 S tys tys' t t k := by
  have hO := hB.sound
  have hW := sortsWF_true hSo.1
  have hp := inst_pure h
  have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  have e : ∀ vars vars' v, O.has_type Ps (.Env tys vars) v t = O.has_type P (.Env tys' vars') v t :=
    fun vars vars' v => has_type_same hO hB.sortsS hB.sortsP hW pS pP
      (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v) v
      (Nat.le_refl _) 0 vars vars' hp (by simp [Cond])
  have r : ∀ vars v, O.has_type Ps (.Env tys vars) v t = true → Rel O P N R E T0 S k v v :=
    fun vars v hv => rel_inst hO hSo hPc hw hB.sortsS pS hB.keyPure (sizeOf v) v (Nat.le_refl _) 0 vars h rfl hv
  exact ⟨fun vars v => pure_wf hO hB.sortsS hW pS (n := 0) (tenv' := tys) vars hp (by simp [Cond]) v,
    fun vars v => pure_wf hO hB.sortsP hW pP (n := 0) (tenv' := tys') vars hp (by simp [Cond]) v,
    fun vars vars' v hv => ⟨v, by rw [← e vars vars' v]; exact hv, r vars v hv⟩,
    fun vars vars' v hv => by
      rw [← e vars vars' v] at hv
      exact ⟨v, hv, r vars v hv⟩⟩

/-- The values of a parameter of a quantifier are typed alike in both programs. -/
theorem param_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') {t t' : Ty} {k : Kind} (h : ParamKind S N Te t t' k) :
    TypedAlike O Ps P N R E T0 S tys tys' t t' k := by
  induction h with
  | @elem i T T' k h hq hk hT' hn =>
    exact elem_alike hB hq hk (hT.2.2.2 i _ h hq) (hT' ▸ hT.exactP hB.sound h hq)
  | pure h => exact pure_alike hB hSo hC h
  | inst h hPc hw => exact inst_alike hB hSo hPc hw hC h
  | bag _ hk hi hA hA' _ ih =>
    exact bag_alike hB.toBaseCore ih hk (by rw [refines_erase hB.sound tys hA, hT.1 _ _ hi])
      (lit_types hB.toBaseCore hT hi hA')
  | set _ hk hA hA' hn ih => exact set_alike hB.toBaseCore ih hk (refines_enc hB.sound hT.2.2.1 hA hA' hn)
  | map _ _ hf hA hA' hn hV hV' hm hkk ihk ihv =>
    exact map_alike hB.toBaseCore ihk ihv hf (refines_enc hB.sound hT.2.2.1 hA hA' hn)
      (refines_enc hB.sound hT.2.2.1 hV hV' hm) (hB.keyAt _ _ _ _ hkk _ _ hT)
  | tupleNil => exact nil_alike hB.sound
  | tupleCons _ _ iht ihr => exact cons_alike hB.sound iht ihr
  | refine _ hp ih => exact refine_alike hB.sound ih (hB.refined0 hp hT)

/-- The value `v` relates to one that is equivalent to `v'`, up to the names of the variables of
closures, which the proofs of the encoded program don't tell from `v'` (`FRespects`). -/
def RelUp (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (k : Kind)
    (v v' : Value) : Prop :=
  ∃ w', Rel O P N R E T0 S k v w' ∧ equiv_value w' v' = true ∧
    (w' = v' ∨ Inox.FEquivalent.FRespects noGraph O P)

/-- The values of a type of the input and of its encoding, where the typing of the encoded program is
determined: the values of the ones relate to values of the others. The typing of the input need not
be determined, as that of functions isn't where the bodies of closures have no values. -/
structure TypedFwd (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (tys tys' : List TypeBinding) (t t' : Ty) (k : Kind) : Prop where
  wfP : ∀ vars v, O.WFC (.has_type P (.Env tys' vars) v t')
  /-- A value of the input has an equivalent one that relates to one of the encoding: closures of the
  input are the encodings of equivalent ones, which the proofs of the input don't tell apart
  (`FRespects`). -/
  fwd : ∀ vars vars' v, O.has_type Ps (.Env tys vars) v t = true →
    ∃ w v', equiv_value v w = true ∧ (w = v ∨ Inox.FEquivalent.FRespects noGraph O Ps) ∧
      O.has_type P (.Env tys' vars') v' t' = true ∧ Rel O P N R E T0 S k w v'
  back : ∀ vars vars' v', O.has_type P (.Env tys' vars') v' t' = true →
    ∃ v, O.has_type Ps (.Env tys vars) v t = true ∧ RelUp O P N R E T0 S k v v'

theorem TypedAlike.fwds {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind}
    (h : TypedAlike O Ps P N R E T0 S tys tys' t t' k) (hT : O.Answered) :
    TypedFwd O Ps P N R E T0 S tys tys' t t' k :=
  ⟨fun vars v => hT.wfc (h.wfP vars v), fun vars vars' v hv =>
    let ⟨v', h1, h2⟩ := h.fwd vars vars' v hv
    ⟨v, v', Inox.Equivalent.eqv_refl _, .inl rfl, h1, h2⟩, fun vars vars' v' hv =>
    let ⟨v, h1, h2⟩ := h.back vars vars' v' hv
    ⟨v, h1, v', h2, Inox.Equivalent.eqv_refl _, .inl rfl⟩⟩

/-- `TypedFwd` where the variables `Γ`, which the types may mention, have values that relate. -/
structure TypedFwdIn (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind))
    (tys tys' : List TypeBinding) (t t' : Ty) (k : Kind) : Prop where
  wfP : ∀ vars v, O.WFC (.has_type P (.Env tys' vars) v t')
  fwd : ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → ∀ v, O.has_type Ps (.Env tys vars) v t = true →
    ∃ w v', equiv_value v w = true ∧ (w = v ∨ Inox.FEquivalent.FRespects noGraph O Ps) ∧
      O.has_type P (.Env tys' vars') v' t' = true ∧ Rel O P N R E T0 S k w v'
  back : ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → ∀ v', O.has_type P (.Env tys' vars') v' t' = true →
    ∃ v, O.has_type Ps (.Env tys vars) v t = true ∧ RelUp O P N R E T0 S k v v'

theorem TypedFwd.at {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind}
    (h : TypedFwd O Ps P N R E T0 S tys tys' t t' k) (Γ : List (Id × Kind)) :
    TypedFwdIn O Ps P N R E T0 S Γ tys tys' t t' k :=
  ⟨h.wfP, fun vars vars' _ => h.fwd vars vars', fun vars vars' _ => h.back vars vars'⟩

/-- What the theorems assume of the types of `S.oneWay`: their values relate to those of what the
encoder makes of them, where the variables that they may mention have values that relate. -/
def OneWay (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) : Prop :=
  ∀ Te Γ k t t', S.oneWay Te Γ k t t' → ∀ tys tys', TysAt O N S.quant Te T0 tys tys' →
    TypedFwdIn O Ps P N R E T0 S Γ tys tys' t t' k

/-- The variables of the kinds `Γ` have values that relate, at their kinds, in the environments `vars` and
`vars'`. -/
def RelAt (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : Id → Option Kind)
    (vars vars' : List Binding) : Prop :=
  ∀ y k, Γ y = some k → ∃ v v', lookup_var vars y = .Ok v ∧ lookup_var vars' y = .Ok v' ∧
    Rel O P N R E T0 S k v v'

theorem RelAt.relEnv {Γ : Id → Option Kind} {vars vars' : List Binding}
    (h : RelAt O P N R E T0 S Γ vars vars') {Γ0 : List (Id × Kind)}
    (hΓ : ∀ y ky, Γ0.lookup y = some ky → Γ y = some ky) : RelEnv O P N R E T0 S Γ0 vars vars' :=
  fun y ky hy => h y ky (hΓ y ky hy)

/-- The kinds `Γ` of the variables free in the types of the parameters `ps` and `ps'`, the parameters of a
quantifier and of its encoding. -/
def freeKinds (Γ : Id → Option Kind) (ps ps' : List Param) : Id → Option Kind :=
  fun y => if (occurs_free_params y ps && occurs_free_params y ps') = true then Γ y else none

theorem RelAt.bind {Γ : Id → Option Kind} {x : Id} {t t' : Ty} {ps ps' : List Param} {vars vars' : List Binding}
    (h : RelAt O P N R E T0 S (freeKinds Γ (.Param x t :: ps) (.Param x t' :: ps')) vars vars') {k : Kind}
    {v v' : Value} (hv : Rel O P N R E T0 S k v v') :
    RelAt O P N R E T0 S (freeKinds (bindKind Γ x k) ps ps') (.Binding x v :: vars) (.Binding x v' :: vars') := by
  intro y ky hy
  simp only [freeKinds] at hy
  split at hy
  · next hf =>
    by_cases e : y = x
    · subst e
      simp only [bindKind, ite_true, Option.some.injEq] at hy
      subst hy
      exact ⟨v, v', by simp [lookup_var], by simp [lookup_var], hv⟩
    · simp only [bindKind, e, ite_false] at hy
      have hf' : (occurs_free_params y (.Param x t :: ps) && occurs_free_params y (.Param x t' :: ps')) = true := by
        simp only [Bool.and_eq_true] at hf
        simp [occurs_free_params, e, hf.1, hf.2]
      obtain ⟨u, u', h1, h2, h3⟩ := h y ky (by simp only [freeKinds, hf', ite_true]; exact hy)
      exact ⟨u, u', by simp [lookup_var, e, h1], by simp [lookup_var, e, h2], h3⟩
  · cases hy

/-- The parameters of a quantifier have their types alike in environments of equivalent values. -/
theorem params_have_types_ev (hT : O.Answered) {tys : List TypeBinding} {vars vars' : List Binding}
    (h : ∀ x, equiv_lookup x vars x vars' = true) (Q : Program) (vs : List Value) (ps : List Param) :
    O.params_have_types Q (.Env tys vars) vs ps = O.params_have_types Q (.Env tys vars') vs ps := by
  obtain ⟨qs, hqs, hd⟩ := Inox.Equivalent.refl_params (tys1 := tys) (tys2 := tys) ps [] Inox.Equivalent.Diag.nil
    fun _ t _ _ hd => Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) hd t
  exact hT.respecting _ _ (.inr (.step (.params_have_types (Inox.Equivalent.values_refl' vs)
    ⟨tys, tys, vars, vars', [], rfl, rfl, qs, hqs, Inox.Equivalent.Rel.same hd h⟩)))

/-- A value has its types alike in environments of equivalent values. -/
theorem has_type_env_ev (hT : O.Answered) {tys : List TypeBinding} {vars vars' : List Binding}
    (h : ∀ x, equiv_lookup x vars x vars' = true) (Q : Program) (v : Value) (t : Ty) :
    O.has_type Q (.Env tys vars) v t = O.has_type Q (.Env tys vars') v t := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil t
  exact hT.respecting _ _ (.inr (.step (.has_type (Inox.Equivalent.eqv_refl v)
    ⟨tys, tys, vars, vars', [], rfl, rfl, ps, hps, Inox.Equivalent.Rel.same hd h⟩)))

theorem equiv_lookup_bind {vars : List Binding} {x : Id} {v w : Value} (hv : equiv_value v w = true) :
    ∀ y, equiv_lookup y (.Binding x v :: vars) y (.Binding x w :: vars) = true := by
  intro z
  rw [Inox.Equivalent.lookup_eq]
  by_cases e : z = x
  · subst e
    simpa [lookup_var, Inox.Equivalent.lk] using hv
  · have := Inox.Equivalent.lookup_refl vars z fun v _ => Inox.Equivalent.eqv_refl v
    rw [Inox.Equivalent.lookup_eq] at this
    simpa [lookup_var, e] using this

/-- The parameters of a quantifier and those of its encoding: the typing of the latter is determined,
and the values of the ones relate to values of the others. -/
structure ParamsFwd (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (Γ : Id → Option Kind) (tys tys' : List TypeBinding) (ps ps' : List Param) (ks : List Kind) : Prop where
  wfP : ∀ vars vs, O.WFC (.params_have_types P (.Env tys' vars) vs ps')
  fwd : ∀ vars vars', RelAt O P N R E T0 S (freeKinds Γ ps ps') vars vars' → ∀ vs,
    O.params_have_types Ps (.Env tys vars) vs ps = true →
    ∃ ws vs', equiv_values vs ws = true ∧ (ws = vs ∨ Inox.FEquivalent.FRespects noGraph O Ps) ∧
      O.params_have_types P (.Env tys' vars') vs' ps' = true ∧
      Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV vs')
  back : ∀ vars vars', RelAt O P N R E T0 S (freeKinds Γ ps ps') vars vars' → ∀ vs',
    O.params_have_types P (.Env tys' vars') vs' ps' = true →
    ∃ vs ws', O.params_have_types Ps (.Env tys vars) vs ps = true ∧
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧ equiv_values ws' vs' = true ∧
      (ws' = vs' ∨ Inox.FEquivalent.FRespects noGraph O P)
  ids : param_ids ps' = param_ids ps

/-- The parameters of a quantifier have the values that the types of each have. -/
theorem params_parts (hO : O.Sound) (hT : O.Answered) (Q : Program) (env : Env) (x : Id) (t : Ty)
    (ps : List Param) (vs : List Value) :
    O.params_have_types Q env vs (.Param x t :: ps) = true ↔ ∃ u us, vs = u :: us ∧
      O.has_type Q env u t = true ∧ O.params_have_types Q (env_bind env x u) us ps = true := by
  constructor
  · intro h
    rw [(hT.sound hO.toSoundRest).params_have_types _ _ _ _
      (hT.wf (q := .params_have_types ..) h)] at h
    cases vs with
    | nil => cases h
    | cons u us =>
      simp only [Bool.and_eq_true] at h
      exact ⟨u, us, rfl, h⟩
  · rintro ⟨u, us, rfl, h1, h2⟩
    exact hT.params_cons_up hO h1 h2

/-- The values of the parameters of a quantifier relate to those of the parameters of its
encoding. -/
theorem params_fwd (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hW : OneWay O Ps P N R E T0 S)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
    {b : Bool} {Γ : Id → Option Kind} {ps ps' : List Param} {ks : List Kind}
    (h : ParamsOk S N Te b Γ ps ps' ks) :
    ParamsFwd O Ps P N R E T0 S Γ tys tys' ps ps' ks := by
  have hO := hB.sound
  have hTP := hB.typing
  have cons : ∀ {Γ : Id → Option Kind} {Γ0 : List (Id × Kind)} {x : Id} {t t' : Ty} {ps ps' : List Param}
      {k : Kind} {ks : List Kind}, (∀ y ky, Γ0.lookup y = some ky →
        Γ y = some ky ∧ occurs_free_type y t = true ∧ occurs_free_type y t' = true) →
      TypedFwdIn O Ps P N R E T0 S Γ0 tys tys' t t' k →
      ParamsFwd O Ps P N R E T0 S (bindKind Γ x k) tys tys' ps ps' ks →
      ParamsFwd O Ps P N R E T0 S Γ tys tys' (.Param x t :: ps) (.Param x t' :: ps') (k :: ks) := by
    intro Γ Γ0 x t t' ps ps' k ks hΓ0 h1 ih
    have hΓ : ∀ y ky, Γ0.lookup y = some ky →
        freeKinds Γ (.Param x t :: ps) (.Param x t' :: ps') y = some ky := fun y ky hy => by
      obtain ⟨h1, h2, h3⟩ := hΓ0 y ky hy
      simp [freeKinds, occurs_free_params, h1, h2, h3]
    refine ⟨fun vars vs => ?_, fun vars vars' hr vs hv => ?_, fun vars vars' hr vs hv => ?_,
      by simp [param_ids, ih.ids]⟩
    · cases vs with
      | nil => wfc_leaf
      | cons v rest => exact hTP.wfc_params_cons (h1.wfP vars v) (ih.wfP _ rest)
    · obtain ⟨u, us, rfl, g1, g2⟩ := (params_parts hO hTP _ _ _ _ _ vs).1 hv
      obtain ⟨w, u', e1, f1, g1', r1⟩ := h1.fwd vars vars' (hr.relEnv hΓ) u g1
      have g2w : O.params_have_types Ps (.Env tys (.Binding x w :: vars)) us ps = true := by
        rw [← params_have_types_ev hTP (equiv_lookup_bind e1)]; exact g2
      obtain ⟨ws, us', e2, f2, g2', r2⟩ := ih.fwd _ (.Binding x u' :: vars') (hr.bind r1) us g2w
      refine ⟨w :: ws, u' :: us', by simp [e1, e2], ?_,
        (params_parts hO hTP _ _ _ _ _ _).2 ⟨_, _, rfl, g1', g2'⟩, .tupleCons r1 r2⟩
      rcases f1 with rfl | f1
      · exact f2.imp_left fun h => by rw [h]
      · exact .inr f1
    · obtain ⟨u, us, rfl, g1, g2⟩ := (params_parts hO hTP _ _ _ _ _ vs).1 hv
      obtain ⟨u', g1', w, r1, e1, h1⟩ := h1.back vars vars' (hr.relEnv hΓ) u g1
      have g2w : O.params_have_types P (.Env tys' (.Binding x w :: vars')) us ps' = true := by
        rw [params_have_types_ev hTP (equiv_lookup_bind e1)]; exact g2
      obtain ⟨us', ws, g2', r2, e2, h2⟩ := ih.back (.Binding x u' :: vars) _ (hr.bind r1) us g2w
      refine ⟨u' :: us', w :: ws, (params_parts hO hTP _ _ _ _ _ _).2 ⟨_, _, rfl, g1', g2'⟩,
        .tupleCons r1 r2, by simp [e1, e2], ?_⟩
      rcases h1 with rfl | h1
      · exact h2.imp_left fun h => by rw [h]
      · exact .inr h1
  induction h with
  | nil =>
    have e : ∀ (Q : Program) env vs, O.params_have_types Q env vs [] = true ↔ vs = [] := by
      intro Q env vs
      have w : O.WF (.params_have_types Q env vs []) := by cases vs <;> wf_leaf
      rw [hO.params_have_types _ _ _ _ w]
      cases vs <;> simp
    refine ⟨fun _ vs => by cases vs <;> wfc_leaf, fun _ _ _ v hv => ?_, fun _ _ _ v hv => ?_, rfl⟩
    · obtain rfl := (e _ _ _).1 hv
      exact ⟨[], [], by simp, .inl rfl, (e _ _ _).2 rfl, .tupleNil⟩
    · obtain rfl := (e _ _ _).1 hv
      exact ⟨[], [], (e _ _ _).2 rfl, .tupleNil, by simp, .inl rfl⟩
  | cons hk _ ih =>
    exact cons (Γ0 := []) (fun _ _ h => by simp at h) (((param_alike hB hSo hC hT hk).fwds hTP).at []) ih
  | oneWay _ hk hΓ _ ih => exact cons hΓ (hW _ _ _ _ _ hk _ _ hT) ih

/-- The typing of the parameters of a quantifier that aren't of `S.oneWay` is determined in the input
too. -/
theorem params_wfS (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') {b : Bool} (hb : b = true) {ps ps' : List Param}
    {ks : List Kind} {Γ : Id → Option Kind} (h : ParamsOk S N Te b Γ ps ps' ks) :
    ∀ vars vs, O.WFC (.params_have_types Ps (.Env tys vars) vs ps) := by
  induction h with
  | nil => exact fun _ vs => by cases vs <;> wfc_leaf
  | cons hk _ ih =>
    intro vars vs
    cases vs with
    | nil => wfc_leaf
    | cons v rest =>
      exact hB.typing.wfc_params_cons (hB.typing.wfc ((param_alike hB hSo hC hT hk).wfS vars v))
        (ih _ rest)
  | oneWay hb' => simp [hb'] at hb

/-- The values of the parameters of the encoding relate to those of the parameters of a quantifier none
of which is of `S.oneWay`. -/
theorem params_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') {b : Bool} (hb : b = true) {ps ps' : List Param}
    {ks : List Kind} {Γ : Id → Option Kind} (h : ParamsOk S N Te b Γ ps ps' ks) :
    ∀ vars vars' vs', O.params_have_types P (.Env tys' vars') vs' ps' = true →
      ∃ vs, O.params_have_types Ps (.Env tys vars) vs ps = true ∧
        Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
  have hO := hB.sound
  have hTP := hB.typing
  induction h with
  | nil =>
    intro vars vars' vs' hv
    cases vs' with
    | nil =>
      have w : O.WF (.params_have_types Ps (.Env tys vars) [] []) := by wf_leaf
      exact ⟨[], by rw [hO.params_have_types _ _ _ _ w], .tupleNil⟩
    | cons v vs =>
      have w : O.WF (.params_have_types P (.Env tys' vars') (v :: vs) []) := by wf_leaf
      rw [hO.params_have_types _ _ _ _ w] at hv
      cases hv
  | @cons _ x _ _ _ _ _ _ hk _ ih =>
    intro vars vars' vs' hv
    obtain ⟨u, us, rfl, g1, g2⟩ := (params_parts hO hTP _ _ _ _ _ vs').1 hv
    obtain ⟨u', g1', r1⟩ := (param_alike hB hSo hC hT hk).back vars vars' u g1
    obtain ⟨us', g2', r2⟩ := ih (.Binding x u' :: vars) _ us g2
    exact ⟨u' :: us', (params_parts hO hTP _ _ _ _ _ _).2 ⟨_, _, rfl, g1', g2'⟩, .tupleCons r1 r2⟩
  | oneWay hb' => simp [hb'] at hb

theorem bind_len : ∀ (ids : List Id) (vs : List Value), ids.length = vs.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | x :: ids, v :: vs, h => by
    obtain ⟨bs, hb⟩ := bind_len ids vs (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hb]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem lookup_other : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ (vars : List Binding) (x : Id), x ∉ ids →
      lookup_var (append_env bs vars) x = lookup_var vars x
  | [], [], bs, h, vars, x, _ => by simp [bind_all] at h; subst h; simp [append_env]
  | y :: ids, v :: vs, bs, h, vars, x, hx => by
    rw [bind_all] at h
    split at h
    · next bs1 h1 =>
      cases h
      have hxy : x ≠ y := fun e => hx (by simp [e])
      simp only [append_env, lookup_var, hxy, dite_false]
      exact lookup_other h1 vars x (fun e => hx (by simp [e]))
    · cases h
    · cases h
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => by simp [bind_all] at h

theorem pht_len (hO : O.Sound) (Q : Program) (env : Env) (vs : List Value) (ps : List Param)
    (h : O.params_have_types Q env vs ps = true) : vs.length = ps.length :=
  Inox.Typing.params_have_types_length hO vs ps h

theorem ht_len (hO : O.Sound) (Q : Program) (env : Env) (vs : List Value) (ts : List Ty)
    (h : O.have_types Q env vs ts = true) : vs.length = ts.length :=
  Inox.Typing.have_types_length hO vs ts h

theorem param_types_map : ∀ (ts : List Ty), param_types (ts.map (Param.Param "_")) = ts
  | [] => by simp [param_types]
  | t :: ts => by simp [param_types, param_types_map ts]

/-- The types of elements that quantifiers range over are `U` in the environment, and are such types
of the program. -/
structure ElemsAt (O : Oracle) (Q : Program) (S : Sig) (Te : Nat → Ty → Prop) (U : Nat → Ty) (tys : List TypeBinding) :
    Prop where
  ty : ∀ i, S.quant i = true → ElemTy O Q (U i)
  inh : ∀ i, S.quant i = true → inhKind (S.elemKind i) = true →
    ∃ v, O.has_type Q (.Env [] []) v (U i) = true
  res : ∀ i a, S.quant i = true → Te i (.TypeParameter a) → O.resolve tys (.TypeParameter a) = U i

theorem Base.elemsS (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys') : ElemsAt O Ps S Te T0 tys :=
  ⟨fun i h => (hB.typed i h).tyS, hB.inhab, fun i _ hq h => hT.2.2.2 i _ h hq⟩

theorem Base.elemsP (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys') :
    ElemsAt O P S Te (fun i => encTy N (T0 i)) tys' :=
  ⟨fun i h => (hB.typed i h).tyP,
    fun i h hi =>
      let ⟨v, hv⟩ := hB.inhab i h hi
      let ⟨v', hv', _⟩ := (hB.typed i h).fwd v hv
      ⟨v', hv'⟩,
    fun i a hq h => by simpa only [encTy] using hT.exactP hB.sound h hq⟩

/-- Types of `Inhab` have values in any program, of a determined typing. -/
theorem inhab_det (hO : O.Sound) {Q : Program} {Te : Nat → Ty → Prop} {U : Nat → Ty} {tys : List TypeBinding}
    (hs : ElemsAt O Q S Te U tys) {t : Ty} (h : Inhab S Te t) (vars : List Binding) :
    ∃ v, O.Det (.has_type Q (.Env tys vars) v t) true := by
  cases h with
  | int => exact ⟨.IntV 0, Oracle.Det.leaf fun _ _ => rfl⟩
  | bool => exact ⟨.BoolV true, Oracle.Det.leaf fun _ _ => rfl⟩
  | @elem i a h hq hi =>
    obtain ⟨w, hw⟩ := hs.inh i hq hi
    exact ⟨w, hO.det_true ((hs.ty i hq).wf tys vars _ w (hs.res i a hq h))
      (by rw [Oracle.answer, (hs.ty i hq).same tys vars _ w (hs.res i a hq h)]; exact hw)⟩

/-- Types of `Inhab` have values in any program. -/
theorem inhab_typed (hO : O.Sound) {Q : Program} {Te : Nat → Ty → Prop} {U : Nat → Ty} {tys : List TypeBinding}
    (hs : ElemsAt O Q S Te U tys) {t : Ty} (h : Inhab S Te t) (vars : List Binding) :
    ∃ v, O.has_type Q (.Env tys vars) v t = true :=
  let ⟨v, hv⟩ := inhab_det hO hs h vars; ⟨v, hO.det hv⟩

theorem params_inhab_det (hO : O.Sound) {Q : Program} {Te : Nat → Ty → Prop} {U : Nat → Ty} {tys : List TypeBinding}
    (hs : ElemsAt O Q S Te U tys) :
    ∀ (ps : List Param), (∀ p ∈ ps, Inhab S Te (paramTy p)) → ∀ (vars : List Binding),
      ∃ vs, O.Det (.params_have_types Q (.Env tys vars) vs ps) true
  | [], _, vars => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | .Param x t :: ps, h, vars => by
    obtain ⟨v, hv⟩ := inhab_det hO hs (by simpa [paramTy] using h (.Param x t) (by simp)) vars
    obtain ⟨vs, hvs⟩ := params_inhab_det hO hs ps (fun p hp => h p (by simp [hp]))
      (.Binding x v :: vars)
    refine ⟨v :: vs, Oracle.Det.step fun qa hqa => ?_⟩
    simp only [Oracle.rhsWith, env_bind, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]

theorem params_inhab (hO : O.Sound) {Q : Program} {Te : Nat → Ty → Prop} {U : Nat → Ty} {tys : List TypeBinding}
    (hs : ElemsAt O Q S Te U tys) (ps : List Param) (h : ∀ p ∈ ps, Inhab S Te (paramTy p))
    (vars : List Binding) : ∃ vs, O.params_have_types Q (.Env tys vars) vs ps = true :=
  let ⟨vs, hvs⟩ := params_inhab_det hO hs ps h vars; ⟨vs, hO.det hvs⟩

/-- An encoded tuple is as long as its kinds, as is the tuple that it encodes. -/
theorem tuple_len {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {u : Bool} :
    ∀ {es es' : List Expr} {ks : List Kind},
      Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u →
      es.length = ks.length ∧ es'.length = ks.length
  | [], [], _, h => by cases h with
    | tupleNil => exact ⟨rfl, rfl⟩
    | primOp hp _ _ => cases hp
    | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
  | _ :: _, _ :: _, _, h => by cases h with
    | tupleCons _ hr =>
      have := tuple_len hr
      exact ⟨by simp [this.1], by simp [this.2]⟩
    | primOp hp _ _ => cases hp
    | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
  | [], _ :: _, _, h => by cases h with
    | primOp hp _ _ => cases hp
    | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
  | _ :: _, [], _, h => by cases h with
    | primOp hp _ _ => cases hp
    | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)

/-- Values of tuples whose components are all of the kind `k` relate component by component. -/
theorem rel_rep {k : Kind} : ∀ {n : Nat} {vs vs' : List Value},
    Rel O P N R E T0 S (.tuple (List.replicate n k)) (.TupleV vs) (.TupleV vs') →
    Each (Rel O P N R E T0 S k) vs vs'
  | 0, _, _, h => by cases h; exact .nil
  | n + 1, _, _, h => by
    rw [List.replicate_succ] at h
    cases h with
    | tupleCons h1 hr => exact .cons h1 (rel_rep hr)

/-- The entries of a literal of a map evaluate as its keys, its values, and the insertion of
each in turn. -/
theorem map_entries_split {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {ks vs : List Expr}, ks.length = vs.length → ∀ {acc xs : List MapEntry},
      feval_map_entriesA A G O Q fuel env acc (List.zipWith ExprPair.ExprPair ks vs) = .Ok xs →
      ∃ kvs ws, feval_listA A G O Q fuel env ks = .Ok kvs ∧
        feval_listA A G O Q fuel env vs = .Ok ws ∧ Inox.SetOps.putAll O Q fuel acc kvs ws = .Ok xs
  | [], [], _, acc, xs, h => by
    simp only [List.zipWith, feval_map_entriesA] at h
    cases h
    exact ⟨[], [], by simp [feval_listA], by simp [feval_listA], by simp [Inox.SetOps.putAll]⟩
  | k :: ks, v :: vs, hl, acc, xs, h => by
    simp only [List.zipWith, feval_map_entriesA] at h
    split at h
    · next kv hk =>
      split at h
      · next vv hv =>
        split at h
        · next acc2 ha =>
          obtain ⟨kvs, ws, h1, h2, h3⟩ := map_entries_split (by simpa using hl) h
          exact ⟨kv :: kvs, vv :: ws, by simp [feval_listA, hk, h1], by simp [feval_listA, hv, h2],
            by simp [Inox.SetOps.putAll, ha, h3]⟩
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h

/-- Keys and values that evaluate, and whose insertion in turn does, give the entries of a literal
of a map. -/
theorem map_entries_join {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {ks vs : List Expr} {kvs ws : List Value} {acc xs : List MapEntry},
      feval_listA A G O Q fuel env ks = .Ok kvs → feval_listA A G O Q fuel env vs = .Ok ws →
      Inox.SetOps.putAll O Q fuel acc kvs ws = .Ok xs →
      feval_map_entriesA A G O Q fuel env acc (List.zipWith ExprPair.ExprPair ks vs) = .Ok xs
  | [], _, kvs, ws, acc, xs, h1, _, h3 => by
    simp only [feval_listA] at h1
    cases h1
    simp only [Inox.SetOps.putAll] at h3
    cases h3
    simp [feval_map_entriesA]
  | _ :: _, [], kvs, ws, acc, xs, h1, h2, h3 => by
    simp only [feval_listA] at h2
    cases h2
    have : kvs ≠ [] := by
      intro h; subst h; simp only [feval_listA] at h1; repeat' split at h1
      all_goals cases h1
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil this
    simp only [Inox.SetOps.putAll] at h3
    cases h3
    simp [feval_map_entriesA]
  | k :: ks, v :: vs, kvs, ws, acc, xs, h1, h2, h3 => by
    simp only [feval_listA] at h1 h2
    split at h1
    · next kv hk =>
      split at h1
      · next kvs1 hks =>
        cases h1
        split at h2
        · next vv hv =>
          split at h2
          · next ws1 hvs =>
            cases h2
            simp only [Inox.SetOps.putAll] at h3
            split at h3
            · next acc2 ha =>
              simp only [List.zipWith, feval_map_entriesA, hk, hv, ha]
              exact map_entries_join hks hvs h3
            · cases h3
            · cases h3
          · cases h2
          · cases h2
        · cases h2
        · cases h2
      · cases h1
      · cases h1
    · cases h1
    · cases h1

theorem bind_tys {env : Env} {x : Id} {w : Value} : env_types (env_bind env x w) = env_types env := by
  cases env; rfl

theorem lookup_bind_self {env : Env} {x : Id} {w : Value} :
    lookup_var (env_vars (env_bind env x w)) x = .Ok w := by
  cases env; simp [env_bind, env_vars, lookup_var]

theorem lookup_bind_other {env : Env} {x z : Id} {w : Value} (h : z ≠ x) :
    lookup_var (env_vars (env_bind env x w)) z = lookup_var (env_vars env) z := by
  cases env; simp [env_bind, env_vars, lookup_var, h]

/-- The values of the variables relate where the encoding binds one that the context drops. -/
theorem bind_none {Γ : Id → Option Kind} {env env' : Env} {x : Id} {w : Value}
    (hΓ : ∀ y k, Γ y = some k → ∃ v v', lookup_var (env_vars env) y = .Ok v ∧
      lookup_var (env_vars env') y = .Ok v' ∧ Rel O P N R E T0 S k v v') :
    ∀ y k, (if y = x then none else Γ y) = some k → ∃ v v', lookup_var (env_vars env) y = .Ok v ∧
      lookup_var (env_vars (env_bind env' x w)) y = .Ok v' ∧ Rel O P N R E T0 S k v v' := by
  intro y k hy
  have hyx : y ≠ x := fun h => by subst h; simp at hy
  rw [lookup_bind_other hyx]
  exact hΓ y k (by simpa [hyx] using hy)

/-- The entries of a literal of a bag evaluate in turn. -/
theorem bag_entries_append {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (ps qs : List ExprPair) (acc : List BagEntry),
      feval_bag_entriesA A G O Q fuel env acc (ps ++ qs) =
        match feval_bag_entriesA A G O Q fuel env acc ps with
        | .Ok acc2 => feval_bag_entriesA A G O Q fuel env acc2 qs
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
  | [], qs, acc => by simp [feval_bag_entriesA]
  | .ExprPair k c :: ps, qs, acc => by
    simp only [List.cons_append, feval_bag_entriesA]
    split
    · split
      · split
        · exact bag_entries_append ps qs _
        · rfl
        · rfl
      · rfl
      · rfl
    · rfl
    · rfl

/-- An element with the multiplicity 0 encodes the empty bag. -/
theorem enc_single_zero {R : Value → Value → Prop} {E : Value → Value → Bool} (hR : KeyRel O P R E)
    {v v' : Value} (hv : R v v') (tps tps' tps'' : List Ty) :
    Enc O P N R E []
      (.ADTV N.node tps [.IntV 0, .ADTV N.leaf tps'' [], .ADTV N.elem tps' [v', .IntV 0]]) := by
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ (.leaf tps'') (.elem tps' v' 0 ⟨v, hv⟩)⟩, fun w w' hw => ?_⟩
  have h1 := Mult.leaf (O := O) (P := P) (N := N) tps'' w'
  obtain ⟨d2, h2⟩ := mult_elem (N := N) hR hv hw 0 tps'
  have := Mult.node tps 0 _ _ w' 0 d2 _ _ h1 h2
  exact ⟨max 0 d2 + 1, by by_cases hvw : E v w = true <;> simpa [mult, Bags.combine, hvw] using this⟩

/-- The encoding of a bag in which the multiplicity of an element is set: `setTree`. -/
theorem enc_set (hE : KeyEq O Ps (Dom (R i)) (E i)) (hR : KeyRel O P (R i) (E i))
    {xs : List BagEntry} (hxs : Canon (E i) (Dom (R i)) xs) {t v v' : Value}
    (ht : Enc O P N (R i) (E i) xs t) (hv : R i v v') (n : Int) (tps tps' tps2 tps3 : List Ty) :
    Enc O P N (R i) (E i) (Bags.set (E i) xs v n)
      (.ADTV N.node tps [.IntV 0, .ADTV N.node tps' [.IntV 1, t,
          .ADTV N.elem tps2 [v', .IntV (Bags.mult (E i) xs v)]],
        if 0 < n then .ADTV N.elem tps3 [v', .IntV n] else .ADTV N.leaf tps3 []]) := by
  obtain ⟨⟨_, _, s1⟩, h1⟩ := ht
  have hvd : Dom (R i) v := ⟨_, hv⟩
  have s2 : ∃ d ks, Shape N (Cod (R i)) (if 0 < n then .ADTV N.elem tps3 [v', .IntV n]
      else .ADTV N.leaf tps3 []) d ks := by
    split
    · exact ⟨_, _, .elem _ _ _ ⟨v, hv⟩⟩
    · exact ⟨_, _, .leaf _⟩
  obtain ⟨_, _, s2⟩ := s2
  refine ⟨⟨_, _, .node tps 0 _ _ _ _ _ _ (.node tps' 1 _ _ _ _ _ _ s1 (.elem tps2 v' _ ⟨v, hv⟩))
    s2⟩, fun w w' hw => ?_⟩
  have hwd : Dom (R i) w := ⟨_, hw⟩
  obtain ⟨d1, m1⟩ := h1 w w' hw
  obtain ⟨d2, m2⟩ := mult_elem (N := N) hR hv hw (Bags.mult (E i) xs v) tps2
  have h0 := mult_nonneg hxs w
  rw [mult_set hE hxs hvd hwd n]
  by_cases hn : 0 < n
  · obtain ⟨d3, m3⟩ := mult_elem (N := N) hR hv hw n tps3
    have := Mult.node tps 0 _ _ w' _ _ _ _ (Mult.node tps' 1 _ _ w' _ _ _ _ m1 m2) m3
    simp only [hn, ↓reduceIte]
    have key : combine 0 (combine 1 (Bags.mult (E i) xs w) (if E i v w then Bags.mult (E i) xs v else 0))
        (if E i v w then n else 0) = (if E i v w then n else Bags.mult (E i) xs w) := by
      by_cases hvw : E i v w = true
      · rw [mult_congr hE hxs hvd hwd hvw]; simp [Bags.combine, hvw]
      · simp only [Bags.combine, hvw]; simp; omega
    rw [key] at this
    exact ⟨_, this⟩
  · have := Mult.node tps 0 _ _ w' _ _ _ _ (Mult.node tps' 1 _ _ w' _ _ _ _ m1 m2)
      (Mult.leaf (O := O) (P := P) (N := N) tps3 w')
    simp only [hn, ↓reduceIte]
    have key : combine 0 (combine 1 (Bags.mult (E i) xs w) (if E i v w then Bags.mult (E i) xs v else 0))
        0 = (if E i v w then 0 else Bags.mult (E i) xs w) := by
      by_cases hvw : E i v w = true
      · rw [mult_congr hE hxs hvd hwd hvw]; simp [Bags.combine, hvw]
      · simp only [Bags.combine, hvw]; simp; omega
    rw [key] at this
    exact ⟨_, this⟩

/-- The bound on the fuel of an encoding without operations of bags, from those of its parts. -/
local macro "bnd" hu:ident : tactic => `(tactic| first
  | exact absurd $hu (by decide)
  | (subst $hu; (try simp only [eq_self_iff_true, true_implies, forall_const] at *); omega))

theorem inhab_wf {Q : Program} {Te : Nat → Ty → Prop} {U : Nat → Ty} {tys : List TypeBinding}
    (hs : ElemsAt O Q S Te U tys) {t : Ty} (h : Inhab S Te t) (vars : List Binding) (v : Value) :
    O.WF (.has_type Q (.Env tys vars) v t) := by
  cases h with
  | int => wf_leaf
  | bool => wf_leaf
  | @elem i a h hq _ => exact (hs.ty i hq).wf tys vars _ v (hs.res i a hq h)

theorem params_inhab_wf (hO : O.Sound) {Q : Program} {Te : Nat → Ty → Prop} {U : Nat → Ty} {tys : List TypeBinding}
    (hs : ElemsAt O Q S Te U tys) :
    ∀ (ps : List Param), (∀ p ∈ ps, Inhab S Te (paramTy p)) →
      ∀ (vars : List Binding) (vs : List Value), O.WF (.params_have_types Q (.Env tys vars) vs ps)
  | [], _, vars, vs => by cases vs <;> wf_leaf
  | .Param x t :: ps, h, vars, vs => by
    cases vs with
    | nil => wf_leaf
    | cons v rest =>
      exact wf_params_cons (hO.det_answer (inhab_wf hs
        (by simpa [paramTy] using h (.Param x t) (by simp)) vars v)) fun _ =>
        params_inhab_wf hO hs ps (fun p hp => h p (by simp [hp])) _ rest

/-- The operand of a bag evaluates to the tree of the bag. -/
theorem operand_eval {A : Asm} {O : Oracle} {Q : Program} {N : Names} {eq : Id} (hW : HasWrap N eq Q)
    {fuel : Int} {env : Env} :
    ∀ {e t : Expr}, IsOperand N e t → ∀ {tps : List Ty} {tv : Value},
      fevalA A noGraph O Q fuel env e = .Ok (.ADTV N.wrap tps [tv]) →
      fevalA A noGraph O Q fuel env t = .Ok tv := by
  intro e t h
  induction h with
  | wrapped tps0 t =>
    intro tps tv he
    simp only [fevalA] at he
    split at he
    · next vs hvs =>
      rw [construct_wrap hW] at he
      cases he
      simp only [feval_listA] at hvs
      split at hvs
      · next v hv =>
        cases hvs
        exact hv
      · cases hvs
      · cases hvs
    · cases he
    · cases he
  | sel e =>
    intro tps tv he
    cases Q with
    | Program fs cs ss is eqs _ =>
    obtain ⟨hwrap, _⟩ := hW
    simp [fevalA, he, hwrap, select_field]
  | ite _ _ ihx ihy =>
    intro tps tv he
    simp only [fevalA] at he ⊢
    split at he
    · next b hb =>
      split at he
      · next hbt => simp only [hbt, dite_true]; exact ihx he
      · next hbt => simp only [hbt]; exact ihy he
    · cases he
    · cases he

/-- The truth of an operand of a proposition, a Boolean or a proposition, from what
`encodes_both` gives of it. -/
theorem operand_truth {a a' : Expr} {ka : Kind} {u : Bool}
    (hka : ka = .bool ∨ Inox.FMono.propForm a = true) {n : Nat} {env env' : Env}
    (h1 : ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A noGraph O Ps fuel env a = .Ok v →
      ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧
        Rel O P N R E T0 S ka v v' ∧
        ∀ fuel' : Int, m ≤ fuel' → fevalA A' noGraph O P fuel' env' a' = .Ok v')
    (h2 : Inox.FMono.propForm a = true → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
      ftruthA A noGraph O Ps fuel env a = .Ok r →
        ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
          ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' a' = .Ok r) :
    ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A noGraph O Ps fuel env a = .Ok r →
      ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
        ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' a' = .Ok r := by
  intro fuel hfn r hr
  by_cases hf : Inox.FMono.propForm a = true
  · exact h2 hf fuel hfn r hr
  · have hf' : Inox.FMono.propForm a = false := by simpa using hf
    rcases hka with rfl | hka
    · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf'] at hr
      cases hv : fevalA A noGraph O Ps fuel env a with
      | Ok v =>
        obtain ⟨v', m, bd, hR, e⟩ := h1 fuel hfn v hv
        rw [hv] at hr
        cases hR
        cases hr
        exact ⟨m, bd, fun f hf => Inox.FMono.ftruth_of_bool (e f hf)⟩
      | Stuck => rw [hv] at hr; cases hr
      | OutOfFuel => rw [hv] at hr; cases hr
    · exact absurd hka hf

/-- The propositions of the input have the truth of their encodings, where their truth takes fuel `n`: what
`encodes_both` says of them. -/
def PropsAlike (A A' : Asm) (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (n : Nat) : Prop :=
  ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
    Encodes N S Te cl Γ e e' k u → (S.asms = true → cl = true) → Inox.FMono.propForm e = true →
    ∀ (env env' : Env),
      TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A noGraph O Ps fuel env e = .Ok r →
        ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
          ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' e' = .Ok r

/-- What the encoder makes of a term is a proposition where the term is. -/
theorem encodes_propForm {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
    {u : Bool} (h : Encodes N S Te cl Γ e e' k u) :
    Inox.FMono.propForm e' = Inox.FMono.propForm e := by
  cases h <;> try rfl
  case primOp hp _ _ => cases hp <;> rfl
  case drop hp _ => rw [hp]; rfl
  case rebuild => simp_all only [Inox.FMono.propForm]

/-- `operand_truth` for the operands that may be propositions by their values, whose truth is read with less
fuel. -/
theorem kind_truth {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {a a' : Expr} {ka : Kind}
    {u : Bool} (ha : Encodes N S Te cl Γ a a' ka u) (hka : TruthKind ka a u cl) {n : Nat} {env env' : Env}
    (hL : Inox.FLocal.ALocal A ∧ Inox.FLocal.ALocal A')
    (hlt : ∀ m < n, PropsAlike A A' O Ps P N R E T0 S m)
    (h1 : ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A noGraph O Ps fuel env a = .Ok v →
      ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧
        Rel O P N R E T0 S ka v v' ∧
        ∀ fuel' : Int, m ≤ fuel' → fevalA A' noGraph O P fuel' env' a' = .Ok v')
    (h2 : Inox.FMono.propForm a = true → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
      ftruthA A noGraph O Ps fuel env a = .Ok r →
        ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
          ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' a' = .Ok r) :
    ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A noGraph O Ps fuel env a = .Ok r →
      ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
        ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' a' = .Ok r := by
  by_cases hf : Inox.FMono.propForm a = true
  · exact operand_truth (.inr hf) h1 h2
  rcases hka with h | h | ⟨rfl, rfl, rfl⟩
  · exact operand_truth (.inl h) h1 h2
  · exact absurd h hf
  intro fuel hfn r hr
  have hf : Inox.FMono.propForm a = false := by simpa using hf
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf] at hr
  cases hv : fevalA A noGraph O Ps fuel env a with
  | Ok v =>
    obtain ⟨v', m, _, hR, e⟩ := h1 fuel hfn v hv
    rw [hv] at hr
    cases hR with
    | prop p p' he hcl hT hd hr' =>
      simp only [Inox.FMono.leafT] at hr
      split at hr
      · cases hr
      · next h0 =>
        split at hr
        · next hp =>
          rw [Inox.FLocal.ftruth_capture hL.1] at hr
          obtain ⟨m2, _, e2⟩ := hlt (fuel - 1).toNat (by omega) he hcl hp _ _ hT
            (fun x k hx => let ⟨w, w', g1, g2⟩ := hd x k hx; ⟨w, w', g1, g2, hr' x k w w' hx g1 g2⟩)
            (fuel - 1) (Int.self_le_toNat _) r hr
          refine ⟨max (max m (m2 + 1)) 1, nofun, fun f hf' => ?_⟩
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rw [encodes_propForm ha]; exact hf),
            e f (by omega)]
          simp only [Inox.FMono.leafT]
          rw [ite_eq_right (show ¬ f ≤ 0 by omega), ite_eq_left (by rw [encodes_propForm he]; exact hp),
            Inox.FLocal.ftruth_capture hL.2]
          exact e2 (f - 1) (by omega)
        · cases hr
  | Stuck => rw [hv] at hr; cases hr
  | OutOfFuel => rw [hv] at hr; cases hr

open Classical in
/-- Values that relate at the kinds of the operators on primitive values are equal, and of these
kinds. -/
theorem rel_primKind {k : Inox.Prim.PrimK} {v v' : Value}
    (h : Rel O P N R E T0 S (primKind k) v v') : v' = v ∧ k.Has v := by
  cases k <;> simp only [primKind] at h <;> cases h
  · exact ⟨rfl, _, rfl⟩
  · exact ⟨rfl, _, rfl⟩
  · exact ⟨rfl, ‹_›⟩

theorem rel_primKinds : ∀ {ks : List Inox.Prim.PrimK} {vs vs' : List Value},
    Rel O P N R E T0 S (.tuple (ks.map primKind)) (.TupleV vs) (.TupleV vs') →
      vs' = vs ∧ Inox.Prim.AllHas ks vs
  | [], _, _, h => by cases h; exact ⟨rfl, trivial⟩
  | _ :: _, _, _, h => by
    cases h with
    | tupleCons h hr =>
      obtain ⟨rfl, h1⟩ := rel_primKind h
      obtain ⟨rfl, h2⟩ := rel_primKinds hr
      exact ⟨rfl, h1, h2⟩

/-- A value of a kind of the operators on primitive values relates to itself. -/
theorem rel_of_has {k : Inox.Prim.PrimK} {v : Value} (h : k.Has v) :
    Rel O P N R E T0 S (primKind k) v v := by
  cases k with
  | int => obtain ⟨n, rfl⟩ := h; exact .int n
  | bool => obtain ⟨b, rfl⟩ := h; exact .bool b
  | prim c => exact .prim c v h

theorem primOp_propForm {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK}
    {k : Inox.Prim.PrimK} (hp : Inox.Prim.PrimOp e e' es es' ks k) :
    Inox.FMono.propForm e = false := by
  cases hp <;> rfl

namespace SameExt
variable {a a' b b' : Value}

theorem each_symm {Rk : Value → Value → Prop} {xs xs' : List Value} (h : Each Rk xs xs') :
    Each (fun x x' => Rk x' x) xs' xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-- Every element of the second of two lists that relate has one of the first. -/
theorem each_mem' {Rk : Value → Value → Prop} {xs xs' : List Value} (h : Each Rk xs xs')
    {y : Value} (hy : y ∈ xs') : ∃ x, Rk x y := by
  induction h with
  | nil => cases hy
  | cons h1 _ ih =>
    cases hy with
    | head => exact ⟨_, h1⟩
    | tail _ hy => exact ih hy

theorem wfS (h : SameExt O Ps P a a' b b') : O.WF (.ext_equal Ps a b) :=
  .intro fun qa hqa => (h qa _ hqa Oracle.consistent_detAnswer).trans
    (h _ _ Oracle.consistent_detAnswer Oracle.consistent_detAnswer).symm

theorem wfP (h : SameExt O Ps P a a' b b') : O.WF (.ext_equal P a' b') :=
  .intro fun qa hqa => (h _ qa Oracle.consistent_detAnswer hqa).symm.trans
    (h _ _ Oracle.consistent_detAnswer Oracle.consistent_detAnswer)

theorem same (hO : O.Sound) (h : SameExt O Ps P a a' b b') :
    O.ext_equal P a' b' = O.ext_equal Ps a b :=
  (hO.answer h.wfP).trans ((h _ _ hO.consistent hO.consistent).symm.trans (hO.answer h.wfS).symm)

theorem symm (h : SameExt O Ps P a a' b b') : SameExt O P Ps a' a b' b :=
  fun qa qa' hqa hqa' => (h qa' qa hqa' hqa).symm

/-- Answers that agree with determination give both the same answer. -/
theorem agree (hO : O.Sound) (h : SameExt O Ps P a a' b b') {qa qa' : Question → Bool}
    (hqa : O.Consistent qa) (hqa' : O.Consistent qa') :
    qa (.ext_equal Ps a b) = qa' (.ext_equal P a' b') :=
  (h.wfS.agree hqa hO.consistent).trans ((h.same hO).symm.trans (h.wfP.agree hO.consistent hqa'))

/-- Two values are members of sets alike, where they equal the elements of these alike. -/
theorem member (hO : O.Sound) {Rk : Value → Value → Prop} : ∀ {xs xs' : List Value},
    Each Rk xs xs' → (∀ x x', Rk x x' → SameExt O Ps P a a' x x') →
    ExtMemDet O P xs' a' ∧ ext_member O P xs' a' = ext_member O Ps xs a
  | [], [], _, _ => ⟨.inl nofun, rfl⟩
  | x :: xs, x' :: xs', .cons h1 h2, h => by
    have ih := member hO (xs := xs) (xs' := xs') h2 h
    refine ⟨.inl fun y hy => ?_, by simp only [ext_member, (h x x' h1).same hO, ih.2]⟩
    obtain ⟨z, hz⟩ := each_mem' (.cons h1 h2) hy
    exact hO.det_answer (h z y hz).wfP

/-- Sets are included alike, where their elements are equal alike. -/
theorem subset (hO : O.Sound) {Rk : Value → Value → Prop} {ys ys' : List Value}
    (hy : Each Rk ys ys') (h : ∀ x x' y y', Rk x x' → Rk y y' → SameExt O Ps P x x' y y') :
    ∀ {xs xs' : List Value}, Each Rk xs xs' →
    ExtSubDet O P xs' ys' ∧ ext_subset O P xs' ys' = ext_subset O Ps xs ys
  | [], [], _ => ⟨.inl nofun, rfl⟩
  | x :: xs, x' :: xs', .cons h1 h2 => by
    have ih := subset hO hy h (xs := xs) (xs' := xs') h2
    refine ⟨.inl fun y hy' => ?_,
      by simp only [ext_subset, (member hO hy (h x x' · · h1)).2, ih.2]⟩
    obtain ⟨z, hz⟩ := each_mem' (.cons h1 h2) hy'
    exact (member hO hy (h z y · · hz)).1

end SameExt

/-- What `encodes_both` says of the values of terms, where these take fuel `n`. -/
def EvalsAlike (w : Bool) (A A' : Asm) (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (n : Nat) : Prop :=
  ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
    Encodes N S Te cl Γ e e' k u → (w = true ∨ S.asms = true → cl = true) → ∀ (env env' : Env),
      TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A noGraph O Ps fuel env e = .Ok v →
        ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧ Rel O P N R E T0 S k v v' ∧
          ∀ fuel' : Int, m ≤ fuel' → fevalA A' noGraph O P fuel' env' e' = .Ok v'

/-- The invariant of a sort in both programs, with its bodies, at type arguments. -/
theorem inv_body (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hF : Funs O Ps P N T0 S)
    {Te : Nat → Ty → Prop} {cl u : Bool} {g : Id} {tps : List Ty} {k : Kind}
    (h : InvCall S Te cl u g tps k) (hnb : noBags N tps = true) {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') :
    ∃ tps0, InvAt S g tps tps0 ∧ ∃ Tf tparams params body body' kb clb ub, kb = .bool ∧
      FunIn g tparams params body Ps ∧ FunIn g tparams params body' P ∧
      Encodes N S Tf clb (fun x => (params.zip [k]).lookup x) body body' kb ub ∧
      (u = true → ub = true) ∧ (cl = true → clb = true) ∧
      TysAt O N S.quant Tf T0 (bind_types tparams tps0 tys) (bind_types tparams (encTys N tps0) tys') := by
  obtain ⟨kb, hkb, ⟨is, hf, hts, hu, hcl⟩ | ⟨hf, rfl, hcl⟩⟩ := h
  · obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ hf
    rcases hts with hts | ⟨he, hts⟩
    · exact ⟨tps, .inl rfl, Tf, tparams, params, body, body', kb, _, _, hkb, hFS, hFP, hEnc, hu, hcl,
        .ofAnd hB.sound (hTf _ _ (poly_tys hB.toBaseCore hT hts).1) (hT.2.2.1.bind tparams hnb)⟩
    · exact ⟨erase_all tps, .inr ⟨he, rfl⟩, Tf, tparams, params, body, body', kb, _, _, hkb, hFS, hFP,
        hEnc, hu, hcl, .ofAnd hB.sound (hTf _ _ (poly_tys hB.toBaseCore hT hts).1)
          (hT.2.2.1.bind tparams (noBags_erase N tps hnb))⟩
  · obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.2.2.1 _ _ _ _ hf
    exact ⟨tps, .inl rfl, Tf, tparams, params, body, body', kb, _, _, hkb, hFS, hFP, hEnc, nofun, hcl,
      .ofAnd hB.sound (hTf _) (hT.2.2.1.bind tparams hnb)⟩

/-- The calls of an invariant at `tps0` of `InvAt` give the same results as at `tps` up to equivalence. -/
theorem InvAt.calls (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {g : Id} {tps tps0 : List Ty}
    (h : InvAt S g tps tps0) (A : Asm) {Q : Program} (hQ : Q = Ps ∨ Q = P) (n : Int) (t : List TypeBinding)
    (vs : List Value) :
    Inox.FEquivalent.RL Inox.Equivalent.EV (fcallA A noGraph O Q n g tps t vs) (fcallA A noGraph O Q n g tps0 t vs) ∧
      Inox.FEquivalent.RL Inox.Equivalent.EV (fcallA A noGraph O Q n g tps0 t vs) (fcallA A noGraph O Q n g tps t vs) := by
  rcases h with rfl | ⟨he, rfl⟩
  · exact ⟨Inox.FEquivalent.RL.refl_ev _, Inox.FEquivalent.RL.refl_ev _⟩
  · obtain ⟨-, -, -, hC⟩ := hB.erasedFns g he
    rcases hQ with rfl | rfl
    · exact (hC A).1 n tps t vs
    · exact (hC A).2 n tps t vs

/-- The calls of an invariant at the encodings of `tps0` of `InvAt` give the same results as at those of
`tps` up to equivalence. -/
theorem InvAt.callsEnc (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {g : Id} {tps tps0 : List Ty}
    (h : InvAt S g tps tps0) (A : Asm) (n : Int) (t : List TypeBinding) (vs : List Value) :
    Inox.FEquivalent.RL Inox.Equivalent.EV (fcallA A noGraph O P n g (encTys N tps) t vs)
        (fcallA A noGraph O P n g (encTys N tps0) t vs) ∧
      Inox.FEquivalent.RL Inox.Equivalent.EV (fcallA A noGraph O P n g (encTys N tps0) t vs)
        (fcallA A noGraph O P n g (encTys N tps) t vs) := by
  rcases h with rfl | ⟨he, rfl⟩
  · exact ⟨Inox.FEquivalent.RL.refl_ev _, Inox.FEquivalent.RL.refl_ev _⟩
  · obtain ⟨-, -, -, hC⟩ := hB.erasedFns g he
    rw [← erase_all_enc]
    exact (hC A).2 n (encTys N tps) t vs

/-- The values of a sort at `tps0` of `InvAt` are those at `tps`. -/
theorem InvAt.resolve (hO : O.Sound) {S : Sig} {g : Id} {tps tps0 : List Ty} (h : InvAt S g tps tps0)
    (t : List TypeBinding) : erase_all (O.resolve_all t tps0) = erase_all (O.resolve_all t tps) := by
  rcases h with rfl | ⟨-, rfl⟩
  · rfl
  · exact erase_resolve_erase_all hO t tps

/-- `InvAt.resolve` at the encodings. -/
theorem InvAt.resolveEnc (hO : O.Sound) {S : Sig} {g : Id} {tps tps0 : List Ty} (h : InvAt S g tps tps0)
    (t : List TypeBinding) :
    erase_all (O.resolve_all t (encTys N tps0)) = erase_all (O.resolve_all t (encTys N tps)) := by
  rcases h with rfl | ⟨-, rfl⟩
  · rfl
  · rw [← erase_all_enc]; exact erase_resolve_erase_all hO t _

/-- Where the input constructs a value, the encoded program constructs one that relates to it. -/
theorem construct_fwd {w : Bool} (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hF : Funs O Ps P N T0 S)
    {n : Nat} (hlt : ∀ m < n, EvalsAlike w A A' O Ps P N R E T0 S m)
    {Te : Nat → Ty → Prop} {cl u : Bool} (hw : w = true ∨ S.asms = true → cl = true) {c s : Id} {fs : List (Id × Kind)}
    {F F' : Id → Option Id} (hc : CtorIn S.invs c s fs Ps F) (hc' : CtorIn S.invs c s fs P F')
    {tps : List Ty} {k : Kind}
    (hi : ∀ g, S.invs s = some g → InvCall S Te cl u g tps k) (hnb : noBags N tps = true) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env')) {vs vs' : List Value}
    (hR : Rel O P N R E T0 S k (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
      (.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs')) {fuel : Int} (hfn : fuel ≤ n)
    {v : Value} (hv : fconstructA A noGraph O Ps fuel env c tps vs = .Ok v) :
    v = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs ∧
      ∃ m : Int, (u = true → m ≤ max fuel 0) ∧ ∀ f : Int, m ≤ f →
        fconstructA A' noGraph O P f env' c (encTys N tps) vs' =
          .Ok (.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs') := by
  obtain ⟨rfl, hinv⟩ := (construct_iff hc).1 hv
  refine ⟨rfl, ?_⟩
  cases hI : S.invs s with
  | none => exact ⟨0, fun _ => by omega, fun f _ => construct_ctor hc' hI f env' _ _⟩
  | some g =>
    obtain ⟨r, hr, hrt⟩ := hinv g hI
    obtain ⟨tps0, hat, Tf, tparams, params, body, body', kb, clb, ub, hkb, hFS, hFP, hEnc, hu, hcl, hTb⟩ :=
      inv_body hB hF (hi g hI) hnb hT
    obtain ⟨r0, hr0, hev0⟩ := (hat.calls hB A (.inl rfl) fuel _ _).1.ok hr
    replace hrt := inv_shape_ev hev0 (hrt.imp_right fun ⟨t, e, h, _⟩ => ⟨t, e, h⟩)
    obtain ⟨hpos, bs, hbs, hbody⟩ := call_inv hFS hr0
    obtain ⟨bs', hbs', hl⟩ := rel_bind (.tupleCons hR .tupleNil) hbs
    obtain ⟨r', m, bd, hRr, e⟩ := hlt (fuel - 1).toNat (by omega) hEnc (fun h => hcl (hw h))
      (Env.Env _ bs) (Env.Env _ bs') hTb hl (fuel - 1) (Int.self_le_toNat _) r0 hbody
    refine ⟨max (m + 1) 1, fun h => by have := bd (hu h); omega, fun f hf => ?_⟩
    refine (construct_iff hc').2 ⟨rfl, fun g' hg' => ?_⟩
    rw [hI] at hg'
    cases hg'
    obtain ⟨r'', e'', hev⟩ := (hat.callsEnc hB A' f _ _).2.ok
      (by rw [call_fun hFP (by omega) _ _ hbs']; exact e (f - 1) (by omega))
    refine ⟨r'', e'', ?_⟩
    subst hkb
    rcases hrt with rfl | ⟨_, _, rfl⟩ <;> cases hRr
    exact .inl (ev_scalar hev rfl)

/-- The type of the elements of a call of the function that drops the keys of multiplicity 0 is the encoding of
the type of the elements of the bag. -/
theorem drop_ty (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {d : Id} (hS : S.drop = some d) {T : Ty}
    (hT : S.dropTys T = true) {tys : List TypeBinding} {U : Ty} (h : erase_all (O.resolve_all tys [T]) = [U]) :
    S.dropTys U = true := by
  obtain ⟨walk, hD⟩ := hB.drop d hS
  obtain ⟨-, hD2, hD3⟩ := hD _ hT
  rw [resolve_all_closed hB.sound tys [T] (by simp [closedTys, hD2]), erase_all, erase_all, hD3] at h
  simp only [List.cons.injEq, and_true] at h
  exact h ▸ hT

theorem innerOf_some {drop d : Id} {D : Ty → Bool} {T A : Ty} (h : innerOf N drop D T = some (d, A)) :
    d = drop ∧ T = .ADTType N.wbag [A] ∧ D A = true := by
  unfold innerOf at h
  split at h
  · rename_i s A'
    split at h
    · next hs => cases h; exact ⟨rfl, by rw [hs.1], hs.2⟩
    · cases h
  · cases h

/-- `drop_rel`, at the elements whose encoded type is of a size below `n`. -/
theorem drop_rel_lt (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {d : Id} (hS : S.drop = some d) :
    ∀ (n : Nat) {i : Nat}, sizeOf (encTy N (T0 i)) < n → S.dropTys (encTy N (T0 i)) = true →
    ∀ {v v' : Value}, Rel O P N R E T0 S (.bag i) v v' →
    ∃ v'', ∃ F : Int, Rel O P N R E T0 S (.bag i) v v'' ∧ ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env)
      (tps : List Ty) (args : List Expr), erase_all (O.resolve_all (env_types env) tps) = [encTy N (T0 i)] →
      feval_listA A noGraph O P fuel env args = .Ok [v'] →
      fevalA A noGraph O P fuel env (.UninterpretedCall d tps args) = .Ok v'' := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
  intro i hn hT v v' hR
  obtain ⟨walk, hD⟩ := hB.drop d hS
  obtain ⟨hD1, hD2, hD3⟩ := hD _ hT
  cases hR with
  | bag _ b xs c args hxs henc _ htt hto hfo =>
  obtain ⟨⟨d0, ks, sh⟩, hm⟩ := henc
  have hKE := KeyRel.eqAt (hB.keyS i hfo) (hB.key i hfo)
  obtain ⟨f, hf⟩ : ∃ f : Value → Value, ∀ k, Cod (R i) k → Cod (R i) (f k) ∧
      E i (pre (R i) (f k)) (pre (R i) k) = true ∧ ∃ F : Int, ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env) (e : Expr),
        fevalA A noGraph O P fuel env e = .Ok k →
        fevalA A noGraph O P fuel env (keyOf (innerOf N d S.dropTys (encTy N (T0 i))) e) = .Ok (f k) := by
    cases hI : innerOf N d S.dropTys (encTy N (T0 i)) with
    | none => exact ⟨id, fun k hk => ⟨hk, hKE.refl k hk, 0, fun _ _ _ _ _ h => by simpa [keyOf] using h⟩⟩
    | some p =>
      obtain ⟨d', A⟩ := p
      obtain ⟨rfl, hA, hDA⟩ := innerOf_some hI
      obtain ⟨j, hkj, rfl⟩ := hB.dropKey d' hS i hfo _ hI
      have hTj : S.dropTys (encTy N (T0 j)) = true := by simpa [tyIn] using hDA
      have hnj : sizeOf (encTy N (T0 j)) < n := by
        have := congrArg sizeOf hA
        simp only [Ty.ADTType.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at this
        omega
      have hex : ∀ k, Cod (R i) k → ∃ v'', Rel O P N R E T0 S (.bag j) (pre (R i) k) v'' ∧ ∃ F : Int,
          ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env) (tps : List Ty) (args : List Expr),
          erase_all (O.resolve_all (env_types env) tps) = [encTy N (T0 j)] →
          feval_listA A noGraph O P fuel env args = .Ok [k] →
          fevalA A noGraph O P fuel env (.UninterpretedCall d' tps args) = .Ok v'' := by
        intro k hk
        have hr := hB.relK i hfo _ _ (pre_rel hk)
        rw [hkj] at hr
        obtain ⟨v'', F, h1, h2⟩ := ih hnj hTj hr
        exact ⟨v'', h1, F, h2⟩
      classical
      refine ⟨fun k => if h : Cod (R i) k then Classical.choose (hex k h) else k, fun k hk => ?_⟩
      simp only [dite_eq_left_of_eq_true (eq_true hk)]
      obtain ⟨hr, F, hF⟩ := Classical.choose_spec (hex k hk)
      have hr' : R i (pre (R i) k) (Classical.choose (hex k hk)) := hB.kindR i hfo _ _ (by rw [hkj]; exact hr)
      have hc : Cod (R i) (Classical.choose (hex k hk)) := ⟨_, hr'⟩
      refine ⟨hc, ?_, F, fun fuel hf A env e he => ?_⟩
      · obtain ⟨m1, hm1⟩ := hKE.eq _ _ hc hk
        obtain ⟨m2, hm2⟩ := (hB.key i hfo).eq _ _ _ _ hr' (pre_rel hk)
        have e1 := hm1 (max m1 m2) (by omega)
        rw [hm2 (max m1 m2) (by omega)] at e1
        injection e1 with e2
        rw [← e2]
        exact (hB.keyS i hfo).refl _ ⟨_, pre_rel hk⟩
      · have hcl := (hD _ hTj).2.1
        have her := (hD _ hTj).2.2
        refine hF fuel hf A env [encTy N (T0 j)] [e] ?_ (by simp only [feval_listA, he])
        rw [resolve_all_closed hB.sound _ [_] (by simp [closedTys, hcl]), erase_all, erase_all, her]
  obtain ⟨t', -, hto', -, hsh, -, hmult, F, hF⟩ := drop_eval hB.sound hB.names hB.bags hB.sort hB.wrap hD1
    (by rw [resolve_all_closed hB.sound [] [_] (by simp [closedTys, hD2]), erase_all, erase_all, hD3]) hKE hf
    (tree_of_shape sh hto)
  obtain ⟨d1, ks1, sh1, -⟩ := hsh sh fun k _ hk => (hf k hk).1
  obtain ⟨c', args', rfl, hc'⟩ := hto'.ctor
  exact ⟨_, F, .bag i b xs c' args' hxs ⟨⟨d1, ks1, sh1⟩, fun w w' hw =>
    let ⟨_, m⟩ := hm w w' hw; hmult ⟨w, hw⟩ m⟩ hc' htt hto' hfo, fun f hf A env tps args => hF f hf A env tps _ args⟩

/-- A call of the function that drops the keys of multiplicity 0, on an encoding of a bag, gives with enough fuel
an encoding of the same bag. -/
theorem drop_rel (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {d : Id} (hS : S.drop = some d) {i : Nat}
    (hT : S.dropTys (encTy N (T0 i)) = true) {v v' : Value} (hR : Rel O P N R E T0 S (.bag i) v v') :
    ∃ v'', ∃ F : Int, Rel O P N R E T0 S (.bag i) v v'' ∧ ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env)
      (tps : List Ty) (args : List Expr), erase_all (O.resolve_all (env_types env) tps) = [encTy N (T0 i)] →
      feval_listA A noGraph O P fuel env args = .Ok [v'] →
      fevalA A noGraph O P fuel env (.UninterpretedCall d tps args) = .Ok v'' :=
  drop_rel_lt hB hS _ (Nat.lt_succ_self _) hT hR

/-- A component of the kind `k` of a tuple that the encoder rebuilds, under the type bindings `tys`: kept, or a bag of
the elements `i` given to the function that drops its keys of multiplicity 0, at a type that resolves to the encoding of
the type of the elements. -/
def RebuildAt (S : Sig) (N : Names) (O : Oracle) (T0 : Nat → Ty) (tys : List TypeBinding) (k : Kind) (T : Option Ty) :
    Prop :=
  T = none ∨ ∃ i A, k = .bag i ∧ T = some A ∧ S.dropTys (encTy N (T0 i)) = true ∧
    erase_all (O.resolve_all tys [A]) = [encTy N (T0 i)]

/-- The rebuilt components of a tuple, from the one after those of `pre`, relate to the components of the tuple. -/
theorem rebuildComps_rel (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {d : Id} (hS : S.drop = some d)
    {tys : List TypeBinding} : ∀ {ks : List Kind} {Ts : List (Option Ty)}, Inox.Bags.Pairs (RebuildAt S N O T0 tys) ks Ts →
    ∀ {vs vs' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∃ vs'', ∃ F : Int, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'') ∧ ∀ fuel, F ≤ fuel →
      ∀ (A : Asm) (env : Env) (x : Expr) (pre : List Value), env_types env = tys →
        fevalA A noGraph O P fuel env x = .Ok (.TupleV (pre ++ vs')) →
        feval_listA A noGraph O P fuel env (rebuildComps d x ((pre.length : Int) + 1) Ts) = .Ok vs'' := by
  intro ks Ts h
  induction h with
  | nil =>
    intro vs vs' hR
    cases hR
    exact ⟨[], 0, .tupleNil, fun _ _ _ _ _ _ _ _ => by simp only [rebuildComps, feval_listA]⟩
  | @cons k T ks Ts hkT _ ih =>
    intro vs vs' hR
    cases hR with
    | @tupleCons _ _ v v' vs0 vs0' r1 r2 =>
    obtain ⟨vs1, F1, h1, e1⟩ := ih r2
    have hsel : ∀ (A : Asm) (env : Env) (x : Expr) (pre : List Value) (fuel : Int),
        fevalA A noGraph O P fuel env x = .Ok (.TupleV (pre ++ v' :: vs0')) →
        fevalA A noGraph O P fuel env (.TupleSelect x ((pre.length : Int) + 1)) = .Ok v' := by
      intro A env x pre fuel hl
      simp only [fevalA, hl, nth_append_length]
    have hrest : ∀ fuel, F1 ≤ fuel → ∀ (A : Asm) (env : Env) (x : Expr) (pre : List Value), env_types env = tys →
        fevalA A noGraph O P fuel env x = .Ok (.TupleV (pre ++ v' :: vs0')) →
        feval_listA A noGraph O P fuel env (rebuildComps d x ((pre.length : Int) + 1 + 1) Ts) = .Ok vs1 := by
      intro fuel hf A env x pre ht hl
      have := e1 fuel hf A env x (pre ++ [v']) ht (by rw [hl, List.append_assoc]; rfl)
      rwa [List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one] at this
    rcases hkT with rfl | ⟨i, A0, rfl, rfl, hT, eT⟩
    · refine ⟨v' :: vs1, F1, .tupleCons r1 h1, fun fuel hf A env x pre ht hl => ?_⟩
      simp only [rebuildComps]
      exact feval_list_cons (hsel A env x pre fuel hl) (hrest fuel hf A env x pre ht hl)
    · obtain ⟨v'', F2, r1', e2⟩ := drop_rel hB hS hT r1
      refine ⟨v'' :: vs1, max F1 F2, .tupleCons r1' h1, fun fuel hf A env x pre ht hl => ?_⟩
      simp only [rebuildComps]
      refine feval_list_cons ?_ (hrest fuel (by omega) A env x pre ht hl)
      exact e2 fuel (by omega) A env [A0] _ (by rw [ht]; exact eT)
        (feval_list_cons (hsel A env x pre fuel hl) feval_list_nil)

/-- **A rebuilt tuple relates where the tuple does**: with enough fuel, the rebuilding of an expression that gives a
value that relates to `v` gives one that relates to `v` too. -/
theorem rebuild_rel (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {d : Id} (hS : S.drop = some d)
    {tys : List TypeBinding} {ks : List Kind} {Ts : List (Option Ty)} (hTs : Inox.Bags.Pairs (RebuildAt S N O T0 tys) ks Ts)
    {v v' : Value} (hR : Rel O P N R E T0 S (.tuple ks) v v') :
    ∃ v'', ∃ F : Int, Rel O P N R E T0 S (.tuple ks) v v'' ∧ ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env) (e : Expr),
      env_types env = tys → fevalA A noGraph O P fuel env e = .Ok v' →
      fevalA A noGraph O P fuel env (rebuildTuple d Ts e) = .Ok v'' := by
  obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
  obtain ⟨vs'', F, h1, e1⟩ := rebuildComps_rel hB hS hTs hR
  refine ⟨.TupleV vs'', F, h1, fun fuel hf A env e ht he => ?_⟩
  have := e1 fuel hf A env e [] ht (by simpa using he)
  simp only [List.length_nil, Int.natCast_zero, Int.zero_add] at this
  simp only [rebuildTuple, fevalA, this]

/-- An encoded expression evaluates, with enough fuel, to a value that relates to the value of
the expression, and with no more fuel than it does when it has no operations of bags. An encoded
proposition holds when the proposition does, and fails when it does. The quantifiers of the
input are read with any assignment `A` that says no more of them than the truth of quantifiers
says of the encoded ones (`hA`). -/
theorem encodes_both {w : Bool} (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (_hSo : S.Ok)
    (hF : Funs O Ps P N T0 S)
    (hA : ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr} {u : Bool},
      Encodes N S Te cl Γ (.Forall ps body) (.Forall ps' body') .prop u → (S.asms = true → cl = true) →
      ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ r, A env ps body = some r → A' env' ps' body' = some r)
    (hL : w = false → Inox.FLocal.ALocal A ∧ Inox.FLocal.ALocal A')
    (hX : w = false → ExtAlike O Ps P N R E T0 S)
    (hAs : w = false ∨ S.asms = true → ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te cl Γ p p' kp u → (S.asms = true → cl = true) → TruthKind kp p u cl →
      ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ r, A.as env p = some r → A'.as env' p' = some r) :
    ∀ (n : Nat) {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te cl Γ e e' k u → (w = true ∨ S.asms = true → cl = true) →
      (∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A noGraph O Ps fuel env e = .Ok v →
          ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧
            Rel O P N R E T0 S k v v' ∧
            ∀ fuel' : Int, m ≤ fuel' → fevalA A' noGraph O P fuel' env' e' = .Ok v') ∧
      (w = false → Inox.FMono.propForm e = true → ∀ (env env' : Env),
        TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A noGraph O Ps fuel env e = .Ok r →
          ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
            ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' e' = .Ok r) := by
  have hO := hB.sound
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  have hlt : w = false → ∀ m < n, PropsAlike A A' O Ps P N R E T0 S m := fun hwf m hm _ _ _ _ _ _ _ h hcl =>
    (ihn m hm h fun hw => hw.elim (fun hw => by rw [hwf] at hw; cases hw) hcl).2 hwf
  have hev : ∀ m < n, EvalsAlike w A A' O Ps P N R E T0 S m := fun m hm _ _ _ _ _ _ _ h hw =>
    (ihn m hm h hw).1
  intro Te cl Γ e e' k u h
  induction h with
  | var x k hx =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨w, w', h1, h2, hR⟩ := hΓ x k hx
    simp only [fevalA, h1] at hv
    cases hv
    exact ⟨w', 0, fun hu => by bnd hu, hR, fun _ _ => by simp only [fevalA, h2]⟩
  | int n =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .int n, fun _ _ => by simp only [fevalA]⟩
  | bool b =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool b, fun _ _ => by simp only [fevalA]⟩
  | plus _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        simp only [arith_plus] at hv
        cases hv
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_plus]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | minus _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        simp only [arith_minus] at hv
        cases hv
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), arith_minus]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | lt _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [fevalA, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | gt _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [fevalA, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | le _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [fevalA, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | ge _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [fevalA, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | times _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_times] at hv
          cases hv; exact ⟨_, rfl⟩
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | idiv _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_div] at hv
          split at hv <;> first | (cases hv; done) | (cases hv; exact ⟨_, rfl⟩)
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | irem _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_rem] at hv
          split at hv <;> first | (cases hv; done) | (cases hv; exact ⟨_, rfl⟩)
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | imod _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_mod] at hv
          split at hv <;> first | (cases hv; done) | (cases hv; exact ⟨_, rfl⟩)
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | uminus _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1
      simp only [arith_neg] at hv
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .int _, fun f hf => by
        simp only [fevalA, e1 f (by omega), arith_neg]⟩
    · cases hv
    · cases hv
  | eq hn _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨va', n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨vb', n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        split at hv
        · next same hsame =>
          cases hv
          obtain ⟨n3, bd3, e3⟩ := rel_value_eq hB.toBaseCore _ _ _ _ _ hR1 hR2 hsame
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu, .bool _,
            fun f hf => by
              simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega)]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | not _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next a ha =>
      cases hv
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_ok ha)
      cases hR
      exact ⟨_, n1, fun hu => by bnd hu,
          .bool _, fun f hf => by simp only [fevalA, feval_boolA, e1 f hf]⟩
    · cases hv
    · cases hv
  | andNil =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool _, fun _ _ => by simp only [fevalA]; rw [feval_andA]⟩
  | andCons _ _ iha ihr =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihr := (ihr hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases hR
      cases b with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ :=
          ihr env env' hT hΓ fuel hfn v (by simp only [fevalA]; exact hv)
        refine ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [fevalA] at h2 ⊢
        rw [feval_andA]
        simp only [feval_boolA, e1 f (by omega), dite_true, h2]
      | false =>
        simp at hv
        cases hv
        refine ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => ?_⟩
        simp only [fevalA]
        rw [feval_andA]
        simp [feval_boolA, e1 f hf]
    · cases hv
    · cases hv
  | orNil =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_orA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool _, fun _ _ => by simp only [fevalA]; rw [feval_orA]⟩
  | orCons _ _ iha ihr =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihr := (ihr hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_orA] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases hR
      cases b with
      | false =>
        simp at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ :=
          ihr env env' hT hΓ fuel hfn v (by simp only [fevalA]; exact hv)
        refine ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [fevalA] at h2 ⊢
        rw [feval_orA]
        simp [feval_boolA, e1 f (by omega), h2]
      | true =>
        simp only [dite_true] at hv
        cases hv
        refine ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => ?_⟩
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, e1 f hf]
    · cases hv
    · cases hv
  | implies _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next a ha =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_ok ha)
      cases hR
      cases a with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next b hb =>
          obtain ⟨_, n2, bd2, hR, e2⟩ := ihb env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
          cases hR
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .bool _,
          fun f hf => by simp [fevalA, feval_boolA, e1 f hf]⟩
    · cases hv
    · cases hv
  | ite _ _ _ ihc iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihc := (ihc hw).1
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := ihc env env' hT hΓ fuel hfn _ (eval_bool_ok hc)
      cases hR
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ := iha env env' hT hΓ fuel hfn v hv
        exact ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ := ihb env env' hT hΓ fuel hfn v hv
        exact ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | let_ x _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨w', n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn w hw
      obtain ⟨v', n2, bd2, hR2, e2⟩ := ihb (env_bind env x w) (env_bind env' x w')
        (by cases env; cases env'; exact hT)
        (fun y k hy => by
          by_cases hyx : y = x
          · subst hyx
            simp only [ite_true, Option.some.injEq] at hy
            subst hy
            cases env; cases env'
            exact ⟨w, w', by simp [env_bind, env_vars, lookup_var],
              by simp [env_bind, env_vars, lookup_var], hR⟩
          · simp only [hyx, ite_false] at hy
            obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k hy
            cases env; cases env'
            exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
              by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩)
        fuel hfn v hv
      exact ⟨v', max n1 n2, fun hu => by bnd hu, hR2, fun f hf => by
        simp only [fevalA, e1 f (by omega)]
        exact e2 f (by omega)⟩
    · cases hv
    · cases hv
  | assume _ _ ihp ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihp := (ihp hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := ihp env env' hT hΓ fuel hfn _ (eval_bool_ok hc)
      cases hR
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ := ihb env env' hT hΓ fuel hfn v hv
        exact ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => by
          simp [fevalA, feval_boolA, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
    · cases hv
    · cases hv
  | empty i hi hbase hA hfo =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA, feval_bag_entriesA] at hv
    cases hv
    refine ⟨.ADTV N.wrap [encTy N (T0 i)] [.ADTV N.leaf [encTy N (T0 i)] []], 1, fun hu => by bnd hu,
      .bag i _ [] N.leaf [] trivial (enc_empty _)
      (Or.inr (Or.inr rfl)) (lit_erase hB.toBaseCore hT hi hbase) .leaf hfo, fun f hf => ?_⟩
    simp only [fevalA, feval_listA, construct_leaf hB.names hB.sort (show 0 < f by omega),
      construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi hA]
  | single i hi hbase hA n hn hek _ ihe =>
    have hfo := hek.2
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      cases hv
      simp only [feval_bag_entriesA] at hxs
      split at hxs
      · next ve he =>
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        have hr := rel_bagKind hB.toBaseCore hek hR2
        have hk : Dom (R i) ve := ⟨_, hr⟩
        simp only [feval_intA, fevalA, bag_set_nil (E := E i),
          Bags.set, Bags.remove, ite_eq_left hn, Result.Ok.injEq] at hxs
        subst hxs
        refine ⟨.ADTV N.wrap [encTy N (T0 i)]
            [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV N.leaf [encTy N (T0 i)] [], .ADTV N.elem [encTy N (T0 i)] [ve', .IntV n]]],
          max n2 1, fun hu => by bnd hu,
          .bag i _ _ N.node _ ⟨hk, hn, rfl, trivial⟩ (enc_single (hB.key i hfo) hr n _ _ _)
            (Or.inl rfl) (lit_erase hB.toBaseCore hT hi hbase)
            (.node 0 .leaf (.elem _ _ (Int.le_of_lt hn))) hfo,
          fun f hf => ?_⟩
        simp only [fevalA, feval_boolA, feval_listA, e2 f (by omega),
          construct_leaf hB.names hB.sort (show 0 < f by omega),
          construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [_] ve'
            (show (0 : Int) ≤ n by omega),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi hA]
        rfl
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | singleZero i hi hbase hA n hn hek _ ihe =>
    have hfo := hek.2
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      cases hv
      simp only [feval_bag_entriesA] at hxs
      split at hxs
      · next ve he =>
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        have hr := rel_bagKind hB.toBaseCore hek hR2
        simp only [feval_intA, fevalA, bag_set, bag_remove, dite_eq_right (show ¬ 0 < n by omega)] at hxs
        cases hxs
        refine ⟨.ADTV N.wrap [encTy N (T0 i)]
            [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV N.leaf [encTy N (T0 i)] [], .ADTV N.elem [encTy N (T0 i)] [ve', .IntV 0]]],
          max n2 1, fun hu => by bnd hu,
          .bag i _ _ N.node _ trivial (enc_single_zero (hB.key i hfo) hr _ _ _)
            (Or.inl rfl) (lit_erase hB.toBaseCore hT hi hbase)
            (.node 0 .leaf (.elem _ _ (Int.le_refl 0))) hfo, fun f hf => ?_⟩
        simp only [fevalA, feval_boolA, feval_listA, e2 f (by omega),
          construct_leaf hB.names hB.sort (show 0 < f by omega),
          construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [_] ve' (Int.le_refl 0),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi hA]
        rfl
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | singleIf i hi hbase hA hek _ _ _ ihe ihm ihm2 =>
    have hfo := hek.2
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    replace ihm := (ihm hw).1
    replace ihm2 := (ihm2 hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      cases hv
      simp only [feval_bag_entriesA] at hxs
      split at hxs
      · next ve he =>
        split at hxs
        · next n hn =>
          obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
          have hr := rel_bagKind hB.toBaseCore hek hR2
          have hk : Dom (R i) ve := ⟨_, hr⟩
          obtain ⟨vm', n3, bd3, hR3, e3⟩ :=
            ihm env env' hT hΓ fuel hfn _ (Inox.Prim.intA_ok hn)
          cases hR3
          obtain ⟨vm'', n4, bd4, hR4, e4⟩ :=
            ihm2 env env' hT hΓ fuel hfn _ (Inox.Prim.intA_ok hn)
          cases hR4
          simp only [bag_set_nil (E := E i), Bags.set, Bags.remove,
            Result.Ok.injEq] at hxs
          subst hxs
          by_cases hpos : 0 < n
          · rw [ite_eq_left hpos]
            refine ⟨.ADTV N.wrap [encTy N (T0 i)]
              [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV N.leaf [encTy N (T0 i)] [], .ADTV N.elem [encTy N (T0 i)] [ve', .IntV n]]],
              max (max (max n2 n3) n4) 1, fun hu => by bnd hu,
              .bag i _ _ N.node _ ⟨hk, hpos, rfl, trivial⟩ (enc_single (hB.key i hfo) hr n _ _ _)
                (Or.inl rfl) (lit_erase hB.toBaseCore hT hi hbase)
                (.node 0 .leaf (.elem _ _ (Int.le_of_lt hpos))) hfo,
              fun f hf => ?_⟩
            simp only [fevalA, feval_boolA, Bool.false_eq_true, dite_true, dite_false, feval_listA, e2 f (by omega), e3 f (by omega),
              e4 f (by omega), arith_lt, hpos, decide_true,
              construct_leaf hB.names hB.sort (show 0 < f by omega),
              construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [_] ve'
                (show (0 : Int) ≤ n by omega),
              construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
            construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi hA]
          · rw [ite_eq_right hpos]
            refine ⟨.ADTV N.wrap [encTy N (T0 i)]
            [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV N.leaf [encTy N (T0 i)] [], .ADTV N.elem [encTy N (T0 i)] [ve', .IntV 0]]],
              max (max n2 n3) 1, fun hu => by bnd hu,
              .bag i _ _ N.node _ trivial (enc_single_zero (hB.key i hfo) hr _ _ _)
                (Or.inl rfl) (lit_erase hB.toBaseCore hT hi hbase)
                (.node 0 .leaf (.elem _ _ (Int.le_refl 0))) hfo, fun f hf => ?_⟩
            simp only [fevalA, feval_boolA, Bool.false_eq_true, dite_false, feval_listA, e2 f (by omega), e3 f (by omega),
              arith_lt, hpos, decide_false,
              construct_leaf hB.names hB.sort (show 0 < f by omega),
              construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [_] ve' (Int.le_refl 0),
              construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
            construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi hA]
        · cases hxs
        · cases hxs
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | @singleLet cl Γ i T hi e e' m m' m'' k base A0 hbase hA hek _ x _ _ ihe ihm ihm2 =>
    have hfo := hek.2
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    replace ihm := (ihm hw).1
    replace ihm2 := (ihm2 hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      cases hv
      simp only [feval_bag_entriesA] at hxs
      split at hxs
      · next ve he =>
        split at hxs
        · next n hn =>
          obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
          have hr := rel_bagKind hB.toBaseCore hek hR2
          have hk : Dom (R i) ve := ⟨_, hr⟩
          -- the multiplicity is evaluated where the element is bound, which it doesn't read
          have hTx : TysAt O N S.quant Te T0 (env_types env) (env_types (env_bind env' x ve')) := by
            cases env'; exact hT
          have hΓx : ∀ y k, (if y = x then none else Γ y) = some k → ∃ v v',
              lookup_var (env_vars env) y = .Ok v ∧
              lookup_var (env_vars (env_bind env' x ve')) y = .Ok v' ∧
                Rel O P N R E T0 S k v v' := fun y k hy => by
            have hyx : y ≠ x := fun h => by subst h; simp at hy
            obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k (by simpa [hyx] using hy)
            cases env'
            exact ⟨u, u', h1, by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩
          have hlx : lookup_var (env_vars (env_bind env' x ve')) x = .Ok ve' := by
            cases env'; simp [env_bind, env_vars, lookup_var]
          obtain ⟨vm', n3, bd3, hR3, e3⟩ :=
            ihm env _ hTx hΓx fuel hfn _ (Inox.Prim.intA_ok hn)
          cases hR3
          obtain ⟨vm'', n4, bd4, hR4, e4⟩ :=
            ihm2 env _ hTx hΓx fuel hfn _ (Inox.Prim.intA_ok hn)
          cases hR4
          simp only [bag_set_nil (E := E i), Bags.set, Bags.remove,
            Result.Ok.injEq] at hxs
          subst hxs
          by_cases hpos : 0 < n
          · rw [ite_eq_left hpos]
            refine ⟨.ADTV N.wrap [encTy N (T0 i)]
              [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV N.leaf [encTy N (T0 i)] [], .ADTV N.elem [encTy N (T0 i)] [ve', .IntV n]]],
              max (max (max n2 n3) n4) 1, fun hu => by bnd hu,
              .bag i _ _ N.node _ ⟨hk, hpos, rfl, trivial⟩ (enc_single (hB.key i hfo) hr n _ _ _)
                (Or.inl rfl) (lit_erase hB.toBaseCore hT hi hbase)
                (.node 0 .leaf (.elem ve' n (Int.le_of_lt hpos))) hfo,
              fun f hf => ?_⟩
            simp only [fevalA, e2 f (by omega)]
            simp only [fevalA, feval_boolA, feval_listA, hlx, e3 f (by omega),
              e4 f (by omega), arith_lt, hpos, decide_true,
              construct_leaf hB.names hB.sort (show 0 < f by omega),
              construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) (env_bind env' x ve') [_] ve'
                (show (0 : Int) ≤ n by omega),
              construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
            construct_wrap hB.wrap, lit_types hB.toBaseCore hTx hi hA]
            rfl
          · rw [ite_eq_right hpos]
            refine ⟨.ADTV N.wrap [encTy N (T0 i)]
            [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV N.leaf [encTy N (T0 i)] [], .ADTV N.leaf [encTy N (T0 i)] []]],
              max (max n2 n3) 1, fun hu => by bnd hu,
              .bag i _ _ N.node _ trivial (enc_union (hB.keyS i hfo) (xs := []) (ys := []) trivial trivial (enc_empty _) (enc_empty _) _)
                (Or.inl rfl) (lit_erase hB.toBaseCore hT hi hbase) (.node 0 .leaf .leaf) hfo,
                fun f hf => ?_⟩
            simp only [fevalA, e2 f (by omega)]
            simp only [fevalA, feval_boolA, feval_listA, e3 f (by omega),
              arith_lt, hpos, decide_false,
              construct_leaf hB.names hB.sort (show 0 < f by omega),
              construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
            construct_wrap hB.wrap, lit_types hB.toBaseCore hTx hi hA]
            rfl
        · cases hxs
        · cases hxs
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | @snoc cl Γ i T hi ps e e' m m' b' k base A0 hA hek b x y hxb hyb hyx _ _ _ ihb ihe ihm =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := (ihb hw).1
    replace ihe := (ihe hw).1
    replace ihm := (ihm hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA, bag_entries_append] at hv
    split at hv
    · next xs hxs =>
      cases hv
      split at hxs
      · next acc hacc =>
        simp only [feval_bag_entriesA] at hxs
        split at hxs
        · next ve he =>
          split at hxs
          · next n hn =>
            obtain ⟨W, n1, bd1, hR1, e1⟩ :=
              ihb env env' hT hΓ fuel hfn (.BagV (O.resolve (env_types env) base) acc)
                (by simp only [fevalA, hacc])
            cases hR1 with
            | bag _ _ _ c args hcan henc hc ht hto hfo =>
            obtain ⟨ve', n2, bd2, hR2, e2⟩ :=
              ihe env (env_bind env' b (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])) (by rw [bind_tys]; exact hT)
                (bind_none hΓ) fuel hfn ve he
            have hr := rel_bagKind hB.toBaseCore hek hR2
            have hk : Dom (R i) ve := ⟨_, hr⟩
            obtain ⟨vm', n3, bd3, hR3, e3⟩ := ihm env (env_bind (env_bind env' b (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])) x ve')
              (by rw [bind_tys, bind_tys]; exact hT) (bind_none (bind_none hΓ)) fuel hfn _
              (Inox.Prim.intA_ok hn)
            cases hR3
            obtain ⟨d, hd⟩ := henc.2 _ _ hr
            ends_at (bag_set_ends (hB.keyS i hfo) hcan hk n) fuel at hxs
            cases hxs
            refine ⟨.ADTV N.wrap [encTy N (T0 i)] [.ADTV N.node [encTy N (T0 i)] [.IntV 0,
                .ADTV N.node [encTy N (T0 i)] [.IntV 1, .ADTV c [encTy N (T0 i)] args,
                  .ADTV N.elem [encTy N (T0 i)] [ve', .IntV (Bags.mult (E i) acc ve)]],
                if 0 < n then .ADTV N.elem [encTy N (T0 i)] [ve', .IntV n]
                else .ADTV N.leaf [encTy N (T0 i)] []]],
              max (max (max n1 n2) n3) (d + 1), fun hu => by bnd hu,
              .bag i _ _ N.node _ (canon_set (hB.keyS i hfo) hcan hk n)
                (enc_set (hB.keyS i hfo) (hB.key i hfo) hcan henc hr n _ _ _ _) (Or.inl rfl) ht
                (.node 0 (.node 1 hto (.elem ve' _ (mult_nonneg hcan ve)))
                  (by split
                      · exact .elem ve' n (by omega)
                      · exact .leaf)) hfo,
              fun f hf => ?_⟩
            have hTf := lit_types hB.toBaseCore hT hi hA
            simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega)]
            simp only [setTree]
            generalize hS : Expr.ADTSelector (.Variable b) N.tree = S
            generalize hG : Expr.FunctionInvocation N.get [A0] [.Variable x, S] = G
            have hS' : fevalA A' noGraph O P f (env_bind (env_bind (env_bind env' b
                (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])) x ve') y (.IntV n)) S =
                .Ok (.ADTV c [encTy N (T0 i)] args) := by
              rw [← hS]
              exact operand_eval hB.wrap (.sel _) (by
                simp only [fevalA, lookup_bind_other hyb.symm, lookup_bind_other hxb.symm, lookup_bind_self]
                rfl)
            have hG' : fevalA A' noGraph O P f (env_bind (env_bind (env_bind env' b
                (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])) x ve') y (.IntV n)) G =
                .Ok (.IntV (Bags.mult (E i) acc ve)) := by
              rw [← hG]
              simp only [fevalA, feval_listA, hS', lookup_bind_other hyx.symm, lookup_bind_self]
              exact get_eval hO hB.names hB.bags hd f _ _ (by omega)
            have h0 := mult_nonneg hcan ve
            by_cases hpos : 0 < n
            · simp only [fevalA, feval_listA, feval_boolA, hG', lookup_bind_self,
                lookup_bind_other hyx.symm, arith_lt, hpos, decide_true, ↓reduceIte,
                construct_leaf hB.names hB.sort (show 0 < f by omega),
                construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) _ [_] ve'
                  (show (0 : Int) ≤ n by omega),
                construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) _ [_] ve' h0,
                construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
                construct_wrap hB.wrap, hS', bind_tys, hTf]
              rfl
            · simp only [fevalA, feval_listA, feval_boolA, hG', lookup_bind_self,
                lookup_bind_other hyx.symm, arith_lt, hpos, decide_false, ↓reduceIte,
                construct_leaf hB.names hB.sort (show 0 < f by omega),
                construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) _ [_] ve' h0,
                construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
                construct_wrap hB.wrap, hS', bind_tys, hTf]
              rfl
          · cases hxs
          · cases hxs
        · cases hxs
        · cases hxs
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | add i hi hek _ ob _ ihb ihe =>
    have hfo := hek.2
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := (ihb hw).1
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vb hb =>
      split at hv
      · next ve he =>
        obtain ⟨hb, _⟩ := eval_bag_ok hb
        obtain ⟨vb', n1, bd1, hR1, e1⟩ := ihb env env' hT hΓ fuel hfn vb hb
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        cases hR1 with
        | bag _ t xs c args hxs henc hc _ hto =>
        have hr := rel_bagKind hB.toBaseCore hek hR2
        have hk : Dom (R i) ve := ⟨_, hr⟩
        simp only [bag_entries] at hv
        ends_at (bag_get_ends hO (hB.keyS i hfo) hxs hk) fuel at hv
        ends_at (bag_set_ends (hB.keyS i hfo) hxs hk (mult (E i) xs ve + 1)) fuel at hv
        simp only [bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [encTy N (T0 i)]
            [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV c [encTy N (T0 i)] args, .ADTV N.elem [encTy N (T0 i)] [ve', .IntV 1]]],
          max (max n1 n2) 1, fun hu => by bnd hu, .bag i _ _ N.node _ (canon_set (hB.keyS i hfo) hxs hk _)
            (enc_add (hB.keyS i hfo) (hB.key i hfo) hxs henc hr _ _) (Or.inl rfl) ‹erase _ = erase (T0 i)›
            (.node 0 hto (.elem _ _ (by decide))) hfo, fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap ob (e1 f (by omega)), e2 f (by omega),
          construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [_] ve'
            (show (0 : Int) ≤ 1 by omega),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi .refl]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | union i hi _ oa _ ob iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_bag_ok ha
        obtain ⟨hb, _⟩ := eval_bag_ok hb
        obtain ⟨va', n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨vb', n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1 with
        | bag _ t xs c args hxs hea hc _ hto hfo =>
        cases hR2 with
        | bag _ u ys c2 args2 hys heb hc2 _ hto2 =>
        simp only [bag_entries] at hv
        ends_at (bag_add_all_ends hO (hB.keyS i hfo) hxs hys) fuel at hv
        simp only [bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [encTy N (T0 i)] [.ADTV N.node [encTy N (T0 i)] [.IntV 0, .ADTV c [encTy N (T0 i)] args, .ADTV c2 [encTy N (T0 i)] args2]],
          max (max n1 n2) 1, fun hu => by bnd hu, .bag i _ _ N.node _ (canon_addAll (hB.keyS i hfo) hxs hys)
            (enc_union (hB.keyS i hfo) hxs hys hea heb _) (Or.inl rfl) ‹erase _ = erase (T0 i)›
            (.node 0 hto hto2) hfo, fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap oa (e1 f (by omega)),
          operand_eval hB.wrap ob (e2 f (by omega)),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi .refl]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | difference i hi _ oa _ ob iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_bag_ok ha
        obtain ⟨hb, _⟩ := eval_bag_ok hb
        obtain ⟨va', n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨vb', n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1 with
        | bag _ t xs c args hxs hea hc _ hto hfo =>
        cases hR2 with
        | bag _ u ys c2 args2 hys heb hc2 _ hto2 =>
        simp only [bag_entries] at hv
        ends_at (bag_merge_ends hO (hB.keyS i hfo) .DifferenceOp hys (acc := []) trivial hxs) fuel at hv
        simp only [bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [encTy N (T0 i)] [.ADTV N.node [encTy N (T0 i)] [.IntV 1, .ADTV c [encTy N (T0 i)] args, .ADTV c2 [encTy N (T0 i)] args2]],
          max (max n1 n2) 1, fun hu => by bnd hu,
              .bag i _ _ N.node _ (canon_merge (hB.keyS i hfo) _ ys (acc := []) trivial hxs)
            (enc_difference (hB.keyS i hfo) hxs hys hea heb _) (Or.inl rfl) ‹erase _ = erase (T0 i)›
            (.node 1 hto hto2) hfo,
            fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap oa (e1 f (by omega)),
          operand_eval hB.wrap ob (e2 f (by omega)),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi .refl]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | intersection i hi _ oa _ ob iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_bag_ok ha
        obtain ⟨hb, _⟩ := eval_bag_ok hb
        obtain ⟨va', n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨vb', n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1 with
        | bag _ t xs c args hxs hea hc _ hto hfo =>
        cases hR2 with
        | bag _ u ys c2 args2 hys heb hc2 _ hto2 =>
        simp only [bag_entries] at hv
        ends_at (bag_merge_ends hO (hB.keyS i hfo) .IntersectionOp hys (acc := []) trivial hxs) fuel at hv
        simp only [bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [encTy N (T0 i)] [.ADTV N.node [encTy N (T0 i)] [.IntV 2, .ADTV c [encTy N (T0 i)] args, .ADTV c2 [encTy N (T0 i)] args2]],
          max (max n1 n2) 1, fun hu => by bnd hu,
              .bag i _ _ N.node _ (canon_merge (hB.keyS i hfo) _ ys (acc := []) trivial hxs)
            (enc_intersection (hB.keyS i hfo) hxs hys hea heb _) (Or.inl rfl) ‹erase _ = erase (T0 i)›
            (.node 2 hto hto2) hfo,
            fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap oa (e1 f (by omega)),
          operand_eval hB.wrap ob (e2 f (by omega)),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, lit_types hB.toBaseCore hT hi .refl]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mult i hi hek _ _ ob ihe ihb =>
    have hfo := hek.2
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next ve he =>
      split at hv
      · next vb hb =>
        obtain ⟨hb, _⟩ := eval_bag_ok hb
        obtain ⟨vb', n1, bd1, hR1, e1⟩ := ihb env env' hT hΓ fuel hfn vb hb
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        cases hR1 with
        | bag _ t xs c args hxs henc hc =>
        have hr := rel_bagKind hB.toBaseCore hek hR2
        have hk : Dom (R i) ve := ⟨_, hr⟩
        obtain ⟨d, hd⟩ := henc.2 _ _ hr
        simp only [bag_entries] at hv
        ends_at (bag_get_ends hO (hB.keyS i hfo) hxs hk) fuel at hv
        cases hv
        refine ⟨_, max (max n1 n2) (d + 1), fun hu => by bnd hu, .int _, fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap ob (e1 f (by omega)), e2 f (by omega)]
        exact get_eval hO hB.names hB.bags hd f _ _ (by omega)
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | tupleNil =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA, feval_listA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .tupleNil, fun _ _ => by simp only [fevalA, feval_listA]⟩
  | tupleCons _ _ ihe ihr =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    replace ihr := (ihr hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_listA] at hv
    split at hv
    · next vs hvs =>
      cases hv
      split at hvs
      · next w hw =>
        split at hvs
        · next ws hws =>
          cases hvs
          obtain ⟨w', n1, bd1, hR1, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
          obtain ⟨t', n2, bd2, hR2, e2⟩ :=
            ihr env env' hT hΓ fuel hfn (.TupleV ws) (by simp only [fevalA, hws])
          obtain ⟨_, ws', h1, rfl⟩ := rel_tuple_inv hR2 rfl
          cases h1
          refine ⟨_, max n1 n2, fun hu => by bnd hu, .tupleCons hR1 hR2, fun f hf => ?_⟩
          simp only [fevalA]
          rw [feval_listA]
          simp only [e1 f (by omega), eval_tuple_inv (e2 f (by omega))]
        · cases hvs
        · cases hvs
      · cases hvs
      · cases hvs
    · cases hv
    · cases hv
  | tupleSelect i _ hk iht =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iht := (iht hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next tv htv =>
      obtain ⟨t', n1, bd1, hR, e1⟩ := iht env env' hT hΓ fuel hfn tv htv
      obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
      simp only [] at hv
      obtain ⟨v', k2, hk2, hn, hRv⟩ := rel_nth hR hv
      rw [hk] at hk2
      cases hk2
      exact ⟨v', n1, fun hu => by bnd hu, hRv, fun f hf => by simp only [fevalA, e1 f hf, hn]⟩
    · cases hv
    · cases hv
  | adt tps tps' hc htps hnb hi _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      subst htps
      have hR' := Rel.adt hc hR (.inr (tps_enc hO N hT.2.2.1 hnb))
      obtain ⟨rfl, n2, bd2, e2⟩ := construct_fwd hB hF hev hw (hB.ctorS _ _ _ hc) (hB.ctor _ _ _ hc) hi hnb
        hT hR' hfn hv
      exact ⟨_, max n1 n2, fun hu => by have := bd1 hu; have := bd2 hu; omega, hR', fun f hf => by
        simp only [fevalA, eval_tuple_inv (e1 f (by omega)), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | sel sel _ hk ihe =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨w, hw⟩ := sel_inv hv
    obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
    cases hR with
    | @adt c _ fs tps _ vs vs' hc hr =>
    obtain ⟨hps, hsel⟩ := sel_eval (hB.ctorS _ _ _ hc) hw sel
    rw [hsel] at hv
    obtain ⟨hps', _⟩ := sel_eval (hB.ctor _ _ _ hc) (e1 n1 (Int.le_refl _)) sel
    obtain ⟨v', k2, hk2, hs', hRv⟩ := rel_select hps hps' hr hv
    cases hk c fs hc k2 hk2
    refine ⟨v', n1, fun hu => by bnd hu, hRv, fun f hf => ?_⟩
    rw [(sel_eval (hB.ctor _ _ _ hc) (e1 f hf) sel).2]
    exact hs'
  | isCtor c _ ihe =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
      cases hR with
      | adt hc hr =>
      simp only [] at hv
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => by simp only [fevalA, e1 f hf]⟩
    · cases hv
    · cases hv
  | adtApp tps tps' hc _ htps hnb hi iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      subst htps
      have hR' := Rel.app hc hR (tps_enc hO N hT.2.2.1 hnb).1 (tps_enc hO N hT.2.2.1 hnb).2
      obtain ⟨rfl, n2, bd2, e2⟩ := construct_fwd hB hF hev hw (hB.pctorS _ _ _ hc) (hB.pctor _ _ _ hc) hi hnb
        hT hR' hfn hv
      exact ⟨_, max n1 n2, fun hu => by have := bd1 hu; have := bd2 hu; omega, hR', fun f hf => by
        simp only [fevalA, eval_tuple_inv (e1 f (by omega)), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | @selApp cl Γ u e e' s ks sel k _ hk ihe =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨w, hw⟩ := sel_inv hv
    obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
    cases hR with
    | @app c _ fs _ tps tps' vs vs' hc hr =>
    obtain ⟨hps, hsel⟩ := sel_eval (hB.pctorS _ _ _ hc) hw sel
    rw [hsel] at hv
    obtain ⟨hps', _⟩ := sel_eval (hB.pctor _ _ _ hc) (e1 n1 (Int.le_refl _)) sel
    rw [← substFields_names ks] at hps hps'
    obtain ⟨v', k2, hk2, hs', hRv⟩ := rel_select hps hps' hr hv
    rw [fieldKind_subst] at hk2
    obtain ⟨k3, hk3, rfl⟩ := Option.map_eq_some_iff.1 hk2
    cases hk c fs hc k3 hk3
    refine ⟨v', n1, fun hu => by bnd hu, hRv, fun f hf => ?_⟩
    rw [(sel_eval (hB.pctor _ _ _ hc) (e1 f hf) sel).2]
    exact hs'
  | isCtorApp c _ ihe =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
      cases hR with
      | app hc hr =>
      simp only [] at hv
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => by simp only [fevalA, e1 f hf]⟩
    · cases hv
    · cases hv
  | @callPoly cl Γ u f is tps ks k es es' hf hts hnb hu0 hcl _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ hf
    -- The call at type arguments of elements.
    have key : ∀ tps : List Ty, ElemTys Te is tps → noBags N tps = true →
        ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value),
          fevalA A noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok v →
          ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧ Rel O P N R E T0 S k v v' ∧
            ∀ fuel' : Int, m ≤ fuel' →
              fevalA A' noGraph O P fuel' env' (.FunctionInvocation f (encTys N tps) es') = .Ok v' := by
      intro tps hts hnb env env' hT hΓ fuel hfn v hv
      have hr1 := (poly_tys hB.toBaseCore hT hts).1
      simp only [fevalA] at hv
      split at hv
      · next vs hvs =>
        obtain ⟨hpos, bs, hbs, hbody⟩ := call_inv hFS hv
        obtain ⟨t', n1, bd1, hR, e1⟩ :=
          iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
        cases h1
        obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
        cases n with
        | zero => omega
        | succ m =>
        obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc fun h => hcl (hw h)).1
          (Env.Env (bind_types tparams tps (env_types env)) bs)
          (Env.Env (bind_types tparams (encTys N tps) (env_types env')) bs')
          (.ofAnd hO (hTf _ _ hr1) (hT.2.2.1.bind tparams hnb))
          (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
        refine ⟨v', max (max n1 (m2 + 1)) 1,
          fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
        simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
        rw [call_fun hFP (by omega) _ _ hbs']
        exact e2 (f' - 1) (by omega)
      · cases hv
      · cases hv
    rcases hts with hts | ⟨he, hts, K, hK, hk⟩
    · exact key tps hts hnb
    -- At type arguments whose erasures are of elements, the calls give equivalent values.
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨hRo, hR, hE, hC⟩ := hB.erasedFns f he
    obtain ⟨v0, hv0, hev⟩ := ((hC A).1.eval fuel env tps es).1.ok hv
    obtain ⟨v', m, hb, hr, e2⟩ := key (erase_all tps) hts (noBags_erase N tps hnb) env env' hT hΓ
      fuel hfn v0 hv0
    have e3 : ∀ fuel', m ≤ fuel' → fevalA A' noGraph O P fuel' env'
        (.FunctionInvocation f (erase_all (encTys N tps)) es') = .Ok v' := by
      rw [erase_all_enc]; exact e2
    obtain ⟨w, hw1, hw2⟩ := ((hC A').2.eval m env' (encTys N tps) es').2.ok (e3 m (Int.le_refl m))
    refine ⟨w, m, hb, rel_ev hRo hK hR hE hr hk (Inox.Equivalent.eqv_symm hev) hw2,
      fun f' hf' => ?_⟩
    exact Inox.Bridge.Le.ok (Inox.FMono.feval_mono_allA hO (Asm.Le.refl A') hf' _ env') hw1
  | @callAt cl Γ f tps ks k es es' hf _ hnb hcl iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.2.2.1 _ _ _ _ hf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := call_inv hFS hv
      obtain ⟨t', n1, _, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v', m2, _, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc fun h => hcl (hw h)).1
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types tparams (encTys N tps) (env_types env')) bs')
        (.ofAnd hO (hTf _) (hT.2.2.1.bind tparams hnb))
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
      refine ⟨v', max (max n1 (m2 + 1)) 1,
        fun (hu : false = true) => absurd hu Bool.false_ne_true, hRv, fun f' hf' => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [call_fun hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | @mapMerge cl Γ f g kk kv tps m m' a a' b b' hS hl ht _ _ _ ihm iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := (ihm hw).1
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv'
    obtain ⟨A, B, x, y, z, q0, q1, q2, hAB, hxy, hxz, hyz, h01, h02, h12, hFP, hI⟩ :=
      hB.merge f g hS
    have hI := hI _ (ht O hO T0 _ _ hT.weak)
    simp only [fevalA] at hv'
    split at hv'
    · next sv hsv =>
      simp only [feval_setA] at hsv
      split at hsv
      · next sv0 hsv0 =>
        split at hsv
        · next t0 ks =>
          cases hsv
          split at hv'
          · next mv1 hm1 =>
            split at hv'
            · next mv2 hm2 =>
              obtain ⟨sv', n1, _, hR1, e1⟩ := ihm env env' hT hΓ fuel hfn _ hsv0
              obtain ⟨mv1', n2, _, hR2, e2⟩ := iha env env' hT hΓ fuel hfn _ hm1
              obtain ⟨mv2', n3, _, hR3, e3⟩ := ihb env env' hT hΓ fuel hfn _ hm2
              obtain ⟨t1, t1', ks, ks', hs1, rfl, hks, _⟩ := rel_set_inv hR1
              cases hs1
              split at hv'
              · next kt1 vt1 xs d1 =>
                obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', hs2, rfl, hxs, hd1, _⟩ :=
                  rel_map_inv hR2
                cases hs2
                split at hv'
                · next kt vt ys d2 =>
                  obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', hs3, rfl, hys, hd2, hkt, hvt⟩ :=
                    rel_map_inv hR3
                  cases hs3
                  split at hv'
                  · next rest hrest =>
                    split at hv'
                    · next zs hzs =>
                      cases hv'
                      simp only [set_elems] at hrest hzs
                      obtain ⟨rest', hr, n4, _, e4⟩ :=
                        map_without_up hO (rel_value_eq hB.toBaseCore) hks hys hrest
                      obtain ⟨zs', hz, n5, _, e5⟩ :=
                        map_take_up hO (rel_value_eq hB.toBaseCore) hd1 hxs hks hr hzs
                      refine ⟨_, max (max (max n1 n2) n3) (max (max n4 n5) 0 + 2),
                        fun (hu : false = true) => absurd hu Bool.false_ne_true,
                        rel_map hz hd2 hkt hvt (rel_map_key hR3), fun f' hf' => ?_⟩
                      have hargs : feval_listA A' noGraph O P f' env' [m', a', b'] =
                          .Ok [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2'] := by
                        simp only [feval_listA, e1 f' (by omega), e2 f' (by omega),
                          e3 f' (by omega)]
                      simp only [fevalA, hargs]
                      rw [call_fun hFP (by omega) _ _ rfl]
                      rw [uninterp_fun hI
                        (by simp only [env_types, resolve_merge_tys hO hAB hl])
                        (vs := [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2']) (by
                          simp only [feval_listA, fevalA, env_vars, lookup_var, hxy, hxz, hyz,
                            dite_true, dite_false, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz])
                        (by omega) rfl]
                      simp only [fevalA, feval_setA, env_vars, lookup_var, h01, h02, h12, dite_true,
                        dite_false, Ne.symm h01, Ne.symm h02, Ne.symm h12, set_elems,
                        e4 (f' - 1 - 1) (by omega), e5 (f' - 1 - 1) (by omega)]
                    · cases hv'
                    · cases hv'
                  · cases hv'
                  · cases hv'
                · cases hv'
              · cases hv'
            · cases hv'
            · cases hv'
          · cases hv'
          · cases hv'
        · cases hsv
      · cases hsv
      · cases hsv
    · cases hv'
    · cases hv'
  | @drop cl Γ d i T e e' hS hT0 ht hpf _ ih =>
    intro hw
    refine ⟨?_, fun _ hp => by rw [hpf] at hp; cases hp⟩
    replace ih := (ih hw).1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨v', m, -, hR, e1⟩ := ih env env' hT hΓ fuel hfn v hv
    have eT := ht O hO T0 _ _ hT.weak
    obtain ⟨v'', F, hR', e2⟩ := drop_rel hB hS (drop_ty hB hS hT0 eT) hR
    refine ⟨v'', max m F, nofun, hR', fun f hf => e2 f (by omega) A' env' [T] [e'] eT ?_⟩
    simp only [feval_listA, e1 f (by omega)]
  | @rebuild cl Γ d ks Ts e e' es' hS hTs _ hpf _ _ hes ih =>
    have hes' : rebuildComps d e' 1 Ts = es' := Expr.Tuple.inj hes
    subst hes'
    intro hw
    refine ⟨?_, fun _ hp => by rw [hpf] at hp; cases hp⟩
    replace ih := (ih hw).1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨v', m, -, hR, e1⟩ := ih env env' hT hΓ fuel hfn v hv
    have hTs' : Inox.Bags.Pairs (RebuildAt S N O T0 (env_types env')) ks Ts := hTs.imp fun {k T} h => by
      rcases T with _ | A
      · exact .inl rfl
      · obtain ⟨i, rfl, hA, ht⟩ := h
        have eT := ht O hO T0 _ _ hT.weak
        exact .inr ⟨i, A, rfl, rfl, drop_ty hB hS hA eT, eT⟩
    obtain ⟨v'', F, hR', e2⟩ := rebuild_rel hB hS hTs' hR
    exact ⟨v'', max m F, nofun, hR', fun f hf => e2 f (by omega) A' env' e' rfl (e1 f (by omega))⟩
  | mapMergeOp _ _ _ ihm iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := (ihm hw).1
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv'
    simp only [fevalA] at hv'
    split at hv'
    · next sv hsv =>
      simp only [feval_setA] at hsv
      split at hsv
      · next sv0 hsv0 =>
        split at hsv
        · next t0 ks =>
          cases hsv
          split at hv'
          · next mv1 hm1 =>
            split at hv'
            · next mv2 hm2 =>
              obtain ⟨sv', n1, _, hR1, e1⟩ := ihm env env' hT hΓ fuel hfn _ hsv0
              obtain ⟨mv1', n2, _, hR2, e2⟩ := iha env env' hT hΓ fuel hfn _ hm1
              obtain ⟨mv2', n3, _, hR3, e3⟩ := ihb env env' hT hΓ fuel hfn _ hm2
              obtain ⟨t1, t1', ks, ks', hs1, rfl, hks, _⟩ := rel_set_inv hR1
              cases hs1
              split at hv'
              · next kt1 vt1 xs d1 =>
                obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', hs2, rfl, hxs, hd1, _⟩ :=
                  rel_map_inv hR2
                cases hs2
                split at hv'
                · next kt vt ys d2 =>
                  obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', hs3, rfl, hys, hd2, hkt, hvt⟩ :=
                    rel_map_inv hR3
                  cases hs3
                  split at hv'
                  · next rest hrest =>
                    split at hv'
                    · next zs hzs =>
                      cases hv'
                      simp only [set_elems] at hrest hzs
                      obtain ⟨rest', hr, n4, _, e4⟩ :=
                        map_without_up hO (rel_value_eq hB.toBaseCore) hks hys hrest
                      obtain ⟨zs', hz, n5, _, e5⟩ :=
                        map_take_up hO (rel_value_eq hB.toBaseCore) hd1 hxs hks hr hzs
                      refine ⟨_, max (max (max n1 n2) n3) (max (max n4 n5) 0),
                        fun (hu : false = true) => absurd hu Bool.false_ne_true,
                        rel_map hz hd2 hkt hvt (rel_map_key hR3), fun f' hf' => ?_⟩
                      simp only [fevalA, feval_setA, e1 f' (by omega), e2 f' (by omega),
                        e3 f' (by omega), set_elems, e4 f' (by omega), e5 f' (by omega)]
                    · cases hv'
                    · cases hv'
                  · cases hv'
                  · cases hv'
                · cases hv'
              · cases hv'
            · cases hv'
            · cases hv'
          · cases hv'
          · cases hv'
        · cases hsv
      · cases hsv
      · cases hsv
    · cases hv'
    · cases hv'
  | @lambda cl Γ u cb ub hub hcb Γ0 ps ps' body body' ks k hΓ0 hfree hfree' hp _ hps hnb hty _ _ =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    simp only [fevalA] at hv
    cases hv
    obtain ⟨vs, vs', hr, h1, h2⟩ := rel_capture
      (vars := sort_bindings (trim_vars (.Lambda ps body) [] vars))
      (vars' := sort_bindings (trim_vars (.Lambda ps' body') [] vars'))
      Γ0 (fun p hp => by
        obtain ⟨v, v', e1, e2, hR⟩ := hΓ p.1 p.2 (hΓ0 p hp)
        refine ⟨v, v', ?_, ?_, hR⟩
        · rw [Inox.Canon.lookup_sort_trim (hfree p hp)]; exact e1
        · rw [Inox.Canon.lookup_sort_trim (hfree' p hp)]; exact e2)
    exact ⟨_, 0, fun hu => by bnd hu,
        .closure (fun h => hub (.inl h)) (fun h => hcb (.inl h)) Γ0 hp (by simpa [env_types] using hT) (by assumption) hr h1 h2 hps hnb
          fun h => hty h _ hO _ hB.erased hB.elemTys hB.keyAt _ _ (by simpa [env_types] using hT.weak),
      fun _ _ => by rw [fevalA]; rfl⟩
  | app hff hcl _ _ ihf iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihf := (ihf hw).1
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next fv hfv =>
      split at hv
      · next vs hvs =>
        obtain ⟨fv', n1, bd1, hRf, e1⟩ := ihf env env' hT hΓ fuel hfn fv hfv
        obtain ⟨t', n2, bd2, hR, e2⟩ :=
          iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
        cases h1
        cases hRf with
        | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
            hv1 hv2 =>
          rw [fapplyA_closure] at hv
          by_cases hf0 : fuel ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv
            cases hv
          · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv
            split at hv
            · next bs hbs =>
              obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hR hbs
              cases n with
              | zero => omega
              | succ m =>
              obtain ⟨v', m2, bdm, hRv, e3⟩ := (ihn m (Nat.lt_succ_self m) hb fun h => hcb (hcl (hw h))).1
                (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
                (by simpa [env_types] using hTc)
                (fun x kx hx => by
                  simp only [List.lookup_append] at hx
                  simp only [env_vars]
                  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
                  · exact hl x _ hz
                  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
                    obtain ⟨g1, g2⟩ := hn x hz
                    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩)
                (fuel - 1) (by omega) v hv
              refine ⟨v', max (max n1 n2) (max (m2 + 1) 1),
                fun hu => by have := bd1 hu; have := bd2 hu; have := bdm (hub (hff hu)); omega, hRv,
                fun f' hf' => ?_⟩
              simp only [fevalA, e1 f' (by omega), eval_tuple_inv (e2 f' (by omega))]
              rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false (by omega))]
              simp only [← hp, hbs']
              exact e3 (f' - 1) (by omega)
            · cases hv
            · cases hv
        | const hb hw0 hp _ _ =>
          obtain ⟨hf0, bs, hbs, rfl⟩ := const_apply hb hv
          obtain ⟨bs', hbs', -⟩ := rel_bind hR hbs
          refine ⟨_, max (max n1 n2) 1, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            hw0, fun f' hf' => ?_⟩
          simp only [fevalA, e1 f' (by omega), eval_tuple_inv (e2 f' (by omega))]
          exact const_eval hb (by omega) (hp ▸ hbs')
      · cases hv
      · cases hv
    · cases hv
    · cases hv

  | @uninterp cl Γ u is f tps ks k es es' hf hts _ hu0 hcl _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨_, hrS, hrP⟩ := poly_tys hB.toBaseCore hT hts
    rw [erase_resolve_erase_all hB.sound] at hrS
    rw [← erase_all_enc, erase_resolve_erase_all hB.sound] at hrP
    obtain ⟨Tu, params, body, body', hIS, hIP, hEnc, hTu⟩ | ⟨hNS, -⟩ := hF.2.1 _ _ _ _ hf
    case inr => exact (uninterp_none_ok hNS hrS hv).elim
    obtain ⟨vs, hvs, hpos, bs, hbs, hbody⟩ := uninterp_inv hIS hrS hv
    obtain ⟨t', n1, bd1, hR, e1⟩ :=
      iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
    obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
    cases h1
    obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
    cases n with
    | zero => omega
    | succ m =>
    obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc fun h => hcl (hw h)).1
      (Env.Env [] bs) (Env.Env [] bs') (.of hO hTu.1 hTu.2 (TysRel.nil N))
      (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
    refine ⟨v', max (max n1 (m2 + 1)) 1,
      fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
    rw [uninterp_fun hIP hrP (eval_tuple_inv (e1 f' (by omega))) (by omega) hbs']
    exact e2 (f' - 1) (by omega)
  | error k =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
  | setUnion hn _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨hb, _⟩ := eval_set_ok hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        obtain ⟨t, t', xs, xs', hs1, rfl, hxs, ht⟩ := rel_set_inv hR1
        cases hs1
        obtain ⟨t2, t2', ys, ys', hs2, rfl, hys, _⟩ := rel_set_inv hR2
        cases hs2
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          obtain ⟨zs', hz, n3, bd3, e3⟩ := insert_all_up hO (rel_value_eq hB.toBaseCore) (rel_closure hB.toBaseCore _) hys hxs hzs
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu,
            rel_set hz ht, fun f hf => by
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, e3 f (by omega),
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | setInter hn _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨hb, _⟩ := eval_set_ok hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        obtain ⟨t, t', xs, xs', hs1, rfl, hxs, ht⟩ := rel_set_inv hR1
        cases hs1
        obtain ⟨t2, t2', ys, ys', hs2, rfl, hys, _⟩ := rel_set_inv hR2
        cases hs2
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          obtain ⟨zs', hz, n3, bd3, e3⟩ := filter_up hO (rel_value_eq hB.toBaseCore) hys true hxs hzs
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu,
            rel_set hz ht, fun f hf => by
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, e3 f (by omega),
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | subset hn _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨hb, _⟩ := eval_set_ok hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        obtain ⟨t, t', xs, xs', hs1, rfl, hxs, ht⟩ := rel_set_inv hR1
        cases hs1
        obtain ⟨t2, t2', ys, ys', hs2, rfl, hys, _⟩ := rel_set_inv hR2
        cases hs2
        simp only [set_elems] at hv
        split at hv
        · next b hsb =>
          cases hv
          obtain ⟨n3, bd3, e3⟩ := subset_up hO (rel_value_eq hB.toBaseCore) hys hxs hsb
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu, .bool b, fun f hf => by
            simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, e3 f (by omega)]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | setDiff hn _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨hb, _⟩ := eval_set_ok hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        obtain ⟨t, t', xs, xs', hs1, rfl, hxs, ht⟩ := rel_set_inv hR1
        cases hs1
        obtain ⟨t2, t2', ys, ys', hs2, rfl, hys, _⟩ := rel_set_inv hR2
        cases hs2
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          obtain ⟨zs', hz, n3, bd3, e3⟩ := filter_up hO (rel_value_eq hB.toBaseCore) hys false hxs hzs
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu,
            rel_set hz ht, fun f hf => by
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, e3 f (by omega),
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | frac n d =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ _ (real_prim hv), fun _ _ => by simp only [fevalA, hv]⟩
  | bvLit sg w x hx =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ _ (by simpa [Prim.PrimC.has] using hx), fun _ _ => by simp only [fevalA]⟩
  | div _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR2
        cases hR1 with
        | prim _ _ hw1 =>
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .prim _ _ 
          (Inox.Prim.arith_class hw1 (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hv⟩))))))), fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | strLit cs hc =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ _ hc, fun _ _ => by simp only [fevalA]⟩
  | strConcat _ _ iha ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      split at hv
      · next y hy =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn _ (estr_of hx)
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn _ (estr_of hy)
        cases hR1 with | prim _ _ hc1 =>
        cases hR2 with | prim _ _ hc2 =>
        cases hv
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .prim _ _ (Prim.Valid.valid_append hc1 hc2),
          fun f hf => by simp only [fevalA, feval_stringA, e1 f (by omega), e2 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | strLen _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn _ (estr_of hx)
      cases hR1
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .int _, fun f hf => by
        simp only [fevalA, feval_stringA, e1 f hf]⟩
    · cases hv
    · cases hv
  | substr _ _ _ iha ihb ihc =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihb := (ihb hw).1
    replace ihc := (ihc hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      split at hv
      · next i hi =>
        split at hv
        · next j hj =>
          obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn _ (estr_of hx)
          obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn _ (eint_of hi)
          obtain ⟨_, n3, bd3, hR3, e3⟩ := ihc env env' hT hΓ fuel hfn _ (eint_of hj)
          cases hR1 with | prim _ _ hc1 =>
          cases hR2
          cases hR3
          have hp : Inox.Prim.PrimC.string.has v = true := by
            split at hv <;> cases hv <;>
              first | rfl | exact Prim.Valid.valid_take _ (Prim.Valid.valid_drop _ hc1)
          exact ⟨_, max n1 (max n2 n3), fun hu => by bnd hu, .prim _ _ hp, fun f hf => by
            simp only [fevalA, feval_stringA, feval_intA, e1 f (by omega), e2 f (by omega),
              e3 f (by omega)]
            exact hv⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | toSigned _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1 with | prim _ _ hc1 =>
      split at hv
      · cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .prim _ _ (by
          simp only [Inox.Prim.PrimC.has, decide_eq_true_eq] at hc1 ⊢; exact ⟨trivial, hc1.2⟩), fun f hf => by
          simp only [fevalA, e1 f hf]⟩
      · cases hv
    · cases hv
    · cases hv
  | toUnsigned _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1 with | prim _ _ hc1 =>
      split at hv
      · cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .prim _ _ (by
          simp only [Inox.Prim.PrimC.has, decide_eq_true_eq] at hc1 ⊢; exact ⟨trivial, hc1.2⟩), fun f hf => by
          simp only [fevalA, e1 f hf]⟩
      · cases hv
    · cases hv
    · cases hv
  | primOp hp _ hk iha =>
    subst hk
    intro hw
    refine ⟨?_, fun _ h => by simp [primOp_propForm hp] at h⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨ws, hws⟩ := Inox.Prim.primOp_args hp hv
    obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn (.TupleV ws)
      (by simp only [fevalA, hws])
    obtain ⟨_, ws', h1, rfl⟩ := rel_tuple_inv hR1 rfl
    cases h1
    obtain ⟨rfl, hws2⟩ := rel_primKinds hR1
    exact ⟨_, n1, fun hu => by bnd hu, rel_of_has (Inox.Prim.primOp_has hp hws hws2 hv), fun f hf =>
      Inox.Prim.primOp_cong hp hws (eval_tuple_inv (e1 f hf)) hv⟩
  | mapEmpty hkt hvt _ hkk ihd =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihd := (ihd hw).1
    intro env env' hT hΓ fuel hfn v hv'
    simp only [fevalA, feval_map_entriesA] at hv'
    split at hv'
    · next dv hd =>
      cases hv'
      obtain ⟨dv', n1, bd1, hR, e1⟩ := ihd env env' hT hΓ fuel hfn dv hd
      exact ⟨_, n1, fun hu => by bnd hu, rel_map .nil hR (ty_enc hO hT.2.2.1 hkt)
        (ty_enc hO hT.2.2.1 hvt) (hB.keyAt _ _ _ _ hkk _ _ hT), fun f hf => by
          simp only [fevalA, feval_map_entriesA, e1 f hf]⟩
    · cases hv'
    · cases hv'
  | @mapLit cl Γ u kk kv ks ks' vs vs' d d' kt vt hn hkt hvt hks hvs _ hkk ihks ihvs ihd =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihks := (ihks hw).1
    replace ihvs := (ihvs hw).1
    replace ihd := (ihd hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      split at hv
      · next dv hd =>
        cases hv
        have hl : ks.length = vs.length := by
          rw [(tuple_len hvs).1, List.length_replicate]
        obtain ⟨kvs, ws, h1, h2, h3⟩ := map_entries_split hl hxs
        obtain ⟨tk', n1, bd1, hR1, e1⟩ := ihks env env' hT hΓ fuel hfn (.TupleV kvs) (by simp only [fevalA, h1])
        obtain ⟨_, kvs', h0, rfl⟩ := rel_tuple_inv hR1 rfl
        cases h0
        obtain ⟨tw', n2, bd2, hR2, e2⟩ := ihvs env env' hT hΓ fuel hfn (.TupleV ws) (by simp only [fevalA, h2])
        obtain ⟨_, ws', h0, rfl⟩ := rel_tuple_inv hR2 rfl
        cases h0
        obtain ⟨dv', n3, bd3, hR3, e3⟩ := ihd env env' hT hΓ fuel hfn dv hd
        obtain ⟨ys', hy, n4, bd4, e4⟩ := Inox.SetOps.putAll_up (rel_value_eq (fuel := fuel) hB.toBaseCore)
          (rel_rep hR1) (rel_rep hR2) .nil h3
        exact ⟨_, max (max (max n1 n2) n3) n4, fun hu => by have := bd4 (hn hu); bnd hu,
          rel_map hy hR3 (ty_enc hO hT.2.2.1 hkt) (ty_enc hO hT.2.2.1 hvt) (hB.keyAt _ _ _ _ hkk _ _ hT), fun f hf => by
            simp only [fevalA, map_entries_join (eval_tuple_inv (e1 f (by omega)))
              (eval_tuple_inv (e2 f (by omega))) (e4 f (by omega)), e3 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mapApply hn _ _ ihm ihk =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := (ihm hw).1
    replace ihk := (ihk hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next kv hk =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := ihm env env' hT hΓ fuel hfn mv hm
        obtain ⟨kv', n2, bd2, hR2, e2⟩ := ihk env env' hT hΓ fuel hfn kv hk
        obtain ⟨kt, kt', vt, vt', xs, xs', d, d', hs1, rfl, hxs, hd, hkt, hvt⟩ := rel_map_inv hR1
        cases hs1
        simp only [] at hv
        obtain ⟨w', hw, n3, bd3, e3⟩ := map_get_up hO (rel_value_eq hB.toBaseCore) hR2 hd hxs hv
        exact ⟨w', max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu, hw, fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mapUpdated hn _ _ _ ihm ihk ihw =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := (ihm hw).1
    replace ihk := (ihk hw).1
    replace ihw := (ihw hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next kv hk =>
        split at hv
        · next wv hw =>
          obtain ⟨_, n1, bd1, hR1, e1⟩ := ihm env env' hT hΓ fuel hfn mv hm
          obtain ⟨kv', n2, bd2, hR2, e2⟩ := ihk env env' hT hΓ fuel hfn kv hk
          obtain ⟨wv', n3, bd3, hR3, e3⟩ := ihw env env' hT hΓ fuel hfn wv hw
          obtain ⟨kt, kt', vt, vt', xs, xs', d, d', hs1, rfl, hxs, hd, hkt, hvt⟩ := rel_map_inv hR1
          cases hs1
          simp only [] at hv
          split at hv
          · next ys hys =>
            cases hv
            obtain ⟨ys', hy, n4, bd4, e4⟩ :=
              map_put_up (rel_value_eq (fuel := fuel) hB.toBaseCore) hR2 hR3 hxs hys
            exact ⟨_, max (max (max n1 n2) n3) n4, fun hu => by have := bd4 (hn hu); bnd hu,
              rel_map hy hd hkt hvt (rel_map_key hR1), fun f hf => by
                simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega),
                  e4 f (by omega)]⟩
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @setEmpty cl Γ u k t ht =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA, feval_listA, set_insert_all] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, rel_set .nil (ty_enc hO hT.2.2.1 ht), fun f hf => by
      simp only [fevalA, feval_listA, set_insert_all]⟩
  | @setLit cl Γ u k es es' t hn ht _ iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      split at hv
      · next xs hxs =>
        cases hv
        obtain ⟨tv', n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨_, vs', h0, rfl⟩ := rel_tuple_inv hR1 rfl
        cases h0
        obtain ⟨zs', hz, n3, bd3, e3⟩ := insert_all_up hO (rel_value_eq hB.toBaseCore)
          (rel_closure hB.toBaseCore _) (rel_rep hR1) .nil hxs
        exact ⟨_, max n1 n3, fun hu => by have := bd3 (hn hu); bnd hu,
          rel_set hz (ty_enc hO hT.2.2.1 ht), fun f hf => by
            simp only [fevalA, eval_tuple_inv (e1 f (by omega)), e3 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | setAdd hn _ _ iha ihe =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := (iha hw).1
    replace ihe := (ihe hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next ve he =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        obtain ⟨t, t', xs, xs', hs1, rfl, hxs, ht⟩ := rel_set_inv hR1
        cases hs1
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          obtain ⟨zs', hz, n3, bd3, e3⟩ := insert_up hO (rel_value_eq hB.toBaseCore) (rel_closure hB.toBaseCore _) hR2 hxs hzs
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu,
            rel_set hz ht, fun f hf => by
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, e3 f (by omega),
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | member hn _ _ ihe iha =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := (ihe hw).1
    replace iha := (iha hw).1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next ve he =>
      split at hv
      · next va ha =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨t, t', xs, xs', hs1, rfl, hxs, ht⟩ := rel_set_inv hR1
        cases hs1
        simp only [set_elems] at hv
        split at hv
        · next b hb =>
          cases hv
          obtain ⟨n3, bd3, e3⟩ := contains_up hO (rel_value_eq hB.toBaseCore) hR2 hxs hb
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hn hu); bnd hu, .bool b, fun f hf => by
            simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, e3 f (by omega)]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

  | @forall_ cl cb Γ u ub hub hcb ps ps' body body' ks kb _ h2 hk hkb hb _ =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.forall_ (cl := cl) (u := u) hub hcb h2 hk hkb hb) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      cases hq : A env ps body with
      | none => rw [hq] at hr; cases hr
      | some c =>
        rw [hq] at hr
        cases hr
        have := hA (.forall_ (cl := cl) (u := u) hub hcb h2 hk hkb hb) (fun h => hw (.inr h)) env env' hT hΓ r hq
        exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, this]⟩
  | @forallUnused cl cb Γ u ub hub hcb ps body body' kb hps hkb hb _ =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.forallUnused (cl := cl) (u := u) hub hcb hps hkb hb) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      cases hq : A env ps body with
      | none => rw [hq] at hr; cases hr
      | some c =>
        rw [hq] at hr
        cases hr
        have := hA (.forallUnused (cl := cl) (u := u) hub hcb hps hkb hb) (fun h => hw (.inr h)) env env' hT hΓ r hq
        exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, this]⟩
  | @propNot cl Γ u a a' ka hka ha0 iha =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propNot hka ha0) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        cases hr
        obtain ⟨m, bd, em⟩ := kind_truth ha0 hka (hL hwf) (hlt hwf) ((iha hw).1 env env' hT hΓ)
          (fun hp => (iha hw).2 hwf hp env env' hT hΓ) fuel hfn c hc
        exact ⟨m, bd, fun f hf => by rw [ftruthA, em f hf]⟩
      · cases hr
      · cases hr
  | @propImplies cl Γ u a a' b b' ka kb hka ha0 hkb hb0 iha ihb =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propImplies hka ha0 hkb hb0) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        obtain ⟨m1, bd1, e1⟩ := kind_truth ha0 hka (hL hwf) (hlt hwf) ((iha hw).1 env env' hT hΓ)
          (fun hp => (iha hw).2 hwf hp env env' hT hΓ) fuel hfn c hc
        split at hr
        · next hct =>
          subst hct
          obtain ⟨m2, bd2, e2⟩ := kind_truth hb0 hkb (hL hwf) (hlt hwf) ((ihb hw).1 env env' hT hΓ)
            (fun hp => (ihb hw).2 hwf hp env env' hT hΓ) fuel hfn r hr
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
        · next hct =>
          cases hr
          exact ⟨m1, bd1, fun f hf => by rw [ftruthA, e1 f hf]; simp [hct]⟩
      · cases hr
      · cases hr
  | @propEquals cl Γ u a a' b b' ka kb hka ha0 hkb hb0 iha ihb =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propEquals hka ha0 hkb hb0) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        split at hr
        · next d hd =>
          cases hr
          obtain ⟨m1, bd1, e1⟩ := kind_truth ha0 hka (hL hwf) (hlt hwf) ((iha hw).1 env env' hT hΓ)
            (fun hp => (iha hw).2 hwf hp env env' hT hΓ) fuel hfn c hc
          obtain ⟨m2, bd2, e2⟩ := kind_truth hb0 hkb (hL hwf) (hlt hwf) ((ihb hw).1 env env' hT hΓ)
            (fun hp => (ihb hw).2 hwf hp env env' hT hΓ) fuel hfn d hd
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega), e2 f (by omega)]⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
  | @propIf cl Γ u c c' a a' b b' kc ka kb hkc hc0 hka ha0 hkb hb0 ihc iha ihb =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propIf hkc hc0 hka ha0 hkb hb0) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next t ht =>
        obtain ⟨m1, bd1, e1⟩ := kind_truth hc0 hkc (hL hwf) (hlt hwf) ((ihc hw).1 env env' hT hΓ)
          (fun hp => (ihc hw).2 hwf hp env env' hT hΓ) fuel hfn t ht
        split at hr
        · next htt =>
          subst htt
          obtain ⟨m2, bd2, e2⟩ := kind_truth ha0 hka (hL hwf) (hlt hwf) ((iha hw).1 env env' hT hΓ)
            (fun hp => (iha hw).2 hwf hp env env' hT hΓ) fuel hfn r hr
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
        · next htt =>
          obtain ⟨m2, bd2, e2⟩ := kind_truth hb0 hkb (hL hwf) (hlt hwf) ((ihb hw).1 env env' hT hΓ)
            (fun hp => (ihb hw).2 hwf hp env env' hT hΓ) fuel hfn r hr
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; simp only [htt]; exact e2 f (by omega)⟩
      · cases hr
      · cases hr
  | @propAndNil cl Γ u =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propAndNil (cl := cl) (Γ := Γ) (u := u)) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_allA] at hr
      cases hr
      exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_allA]⟩
  | @propAndCons cl Γ u a a' es es' ka hka ha0 hr0 iha ihr =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propAndCons hka ha0 hr0) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_allA] at hr
      split at hr
      · next c hc =>
        obtain ⟨m1, bd1, e1⟩ := kind_truth ha0 hka (hL hwf) (hlt hwf) ((iha hw).1 env env' hT hΓ)
          (fun hp => (iha hw).2 hwf hp env env' hT hΓ) fuel hfn c hc
        split at hr
        · next hct =>
          subst hct
          obtain ⟨m2, bd2, e2⟩ := (ihr hw).2 hwf rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr)
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by
              have e2' := e2 f (by omega)
              rw [ftruthA] at e2'
              rw [ftruthA, ftruth_allA, e1 f (by omega)]
              exact e2'⟩
        · next hct =>
          cases hr
          exact ⟨m1, bd1, fun f hf => by rw [ftruthA, ftruth_allA, e1 f hf]; simp [hct]⟩
      · cases hr
      · cases hr
  | @propOrNil cl Γ u =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propOrNil (cl := cl) (Γ := Γ) (u := u)) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_anyA] at hr
      cases hr
      exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_anyA]⟩
  | @propOrCons cl Γ u a a' es es' ka hka ha0 hr0 iha ihr =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propOrCons hka ha0 hr0) (fun h => hw (.inr h)) hT hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_anyA] at hr
      split at hr
      · next c hc =>
        obtain ⟨m1, bd1, e1⟩ := kind_truth ha0 hka (hL hwf) (hlt hwf) ((iha hw).1 env env' hT hΓ)
          (fun hp => (iha hw).2 hwf hp env env' hT hΓ) fuel hfn c hc
        split at hr
        · next hct =>
          cases hr
          exact ⟨m1, bd1, fun f hf => by rw [ftruthA, ftruth_anyA, e1 f hf]; simp [hct]⟩
        · next hct =>
          obtain ⟨m2, bd2, e2⟩ := (ihr hw).2 hwf rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr)
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by
              have e2' := e2 f (by omega)
              rw [ftruthA] at e2'
              rw [ftruthA, ftruth_anyA, e1 f (by omega)]
              simp only [hct]
              exact e2'⟩
      · cases hr
      · cases hr
  | @propAssume cl Γ u p p' b b' kp k hcl hkp hpE _ _ ihb =>
    intro hw
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next hc =>
      obtain ⟨v', m2, bd2, hR, e2⟩ := (ihb hw).1 env env' hT hΓ fuel hfn v hv
      have hc' := hAs (by cases w; exact .inl rfl; exact .inr (hcl (hw (.inl rfl)))) hpE (fun h => hw (.inr h)) hkp env env' hT hΓ true hc
      exact ⟨v', m2, bd2, hR, fun f hf => by simp only [fevalA, hc', e2 f hf]⟩
    · cases hv
    · cases hv
  | @extEquals cl Γ u k a a' b b' hc ha0 hb0 iha ihb =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.extEquals hc ha0 hb0) (fun h => hw (.inr h)) hT hΓ,
        fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next va hva =>
        split at hr
        · next vb hvb =>
          split at hr
          · cases hr
            obtain ⟨va', m1, bd1, hR1, e1⟩ := (iha hw).1 env env' hT hΓ fuel hfn va hva
            obtain ⟨vb', m2, bd2, hR2, e2⟩ := (ihb hw).1 env env' hT hΓ fuel hfn vb hvb
            have h := hX hwf hc hR1 hR2
            refine ⟨max m1 m2, fun hu => by bnd hu, fun f hf => ?_⟩
            rw [ftruthA, e1 f (by omega), e2 f (by omega)]
            simp only []
            rw [dite_eq_left_of_eq_true (eq_true (.inl (hO.det_answer h.wfP))), h.same hO]
          · cases hr
        · cases hr
        · cases hr
      · cases hr
      · cases hr

  | @extMember cl Γ u k a a' b b' hc ha0 hb0 iha ihb =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.extMember hc ha0 hb0) (fun h => hw (.inr h)) hT hΓ,
        fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next va hva =>
        split at hr
        · next t ys hvb =>
          split at hr
          · cases hr
            obtain ⟨va', m1, bd1, hR1, e1⟩ := (iha hw).1 env env' hT hΓ fuel hfn _ hva
            obtain ⟨vb', m2, bd2, hR2, e2⟩ := (ihb hw).1 env env' hT hΓ fuel hfn _ hvb
            obtain ⟨_, _, _, ys', hs, rfl, hE, _⟩ := rel_set_inv hR2
            cases hs
            have h := SameExt.member hO hE fun x x' hx => hX hwf hc hR1 hx
            refine ⟨max m1 m2, fun hu => by bnd hu, fun f hf => ?_⟩
            rw [ftruthA, e1 f (by omega), e2 f (by omega)]
            simp only []
            rw [dite_eq_left_of_eq_true (eq_true h.1), h.2]
          · cases hr
        · cases hr
        · cases hr
        · cases hr
      · cases hr
      · cases hr

  | @extSubset cl Γ u k a a' b b' hc ha0 hb0 iha ihb =>
    intro hw
    refine ⟨?_, fun hwf _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.extSubset hc ha0 hb0) (fun h => hw (.inr h)) hT hΓ,
        fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next t1 xs hva =>
        split at hr
        · next t2 ys hvb =>
          split at hr
          · cases hr
            obtain ⟨va', m1, bd1, hR1, e1⟩ := (iha hw).1 env env' hT hΓ fuel hfn _ hva
            obtain ⟨vb', m2, bd2, hR2, e2⟩ := (ihb hw).1 env env' hT hΓ fuel hfn _ hvb
            obtain ⟨_, _, _, xs', hs, rfl, hE1, _⟩ := rel_set_inv hR1
            cases hs
            obtain ⟨_, _, _, ys', hs, rfl, hE2, _⟩ := rel_set_inv hR2
            cases hs
            have h := SameExt.subset hO hE2 (fun x x' y y' hx hy => hX hwf hc hx hy) hE1
            refine ⟨max m1 m2, fun hu => by bnd hu, fun f hf => ?_⟩
            rw [ftruthA, e1 f (by omega), e2 f (by omega)]
            simp only []
            rw [dite_eq_left_of_eq_true (eq_true h.1), h.2]
          · cases hr
        · cases hr
        · cases hr
        · cases hr
      · cases hr
      · cases hr
      · cases hr

end Evaluation

end Inox.Encoded
