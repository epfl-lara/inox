/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EncTypes
import Inox.Typing
import Inox.FSound
import Inox.FLocal
import Inox.CallPred
import Inox.PrimOp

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

open Inox.Semantics Inox.Bags Inox.Typing

/-- The kinds of values: elements of bags, which are the same in both programs, integers,
booleans, bags of elements, values of a sort of the program, tuples, functions, from the
kinds of their arguments to the kind of their result, sets, which the encoders keep, and
the other primitive values, such as reals and bitvectors, which the encoders keep too. A sort
with several type parameters has the kinds of its type arguments (`app`), which its fields
refer to by their position (`param`). Maps, which the encoders keep, have the kinds of their
keys and of their values. -/
inductive Kind where
  | elem
  | int
  | bool
  | bag
  | adt (s : Id)
  | tuple (ks : List Kind)
  | fn (ks : List Kind) (k : Kind)
  | set (k : Kind)
  | prim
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
  | .elem, .elem => true
  | .int, .int => true
  | .bool, .bool => true
  | .bag, .bag => true
  | .adt s, .adt t => s == t
  | .tuple ks, .tuple ls => kindsEq ks ls
  | .fn ks k, .fn ls l => kindsEq ks ls && kindEq k l
  | .set k, .set l => kindEq k l
  | .prim, .prim => true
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
  | .elem, b, h | .int, b, h | .bool, b, h | .bag, b, h | .prim, b, h | .prop, b, h => by
    cases b <;> simp [kindEq] at h ⊢
  | .adt s, b, h | .param s, b, h | .other s, b, h => by cases b <;> simp_all [kindEq]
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

/-- The primitive values other than integers and booleans, whose equality is that of values
in any program. -/
def IsPrim : Value → Bool
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ => true
  | _ => false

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

/-- The types of the keys and values of maps: those of the elements, integers and booleans,
which resolve alike in both programs. -/
def ClosedTy (Te t : Ty) : Prop := t = Te ∨ t = .IntegerType ∨ t = .BooleanType

/-- The kinds of the elements of bags: `elem`, or integers where the elements are integers, or
the values of a sort where the elements are those of the sort. -/
def BagKind (κ : Kind) (k : Kind) : Prop :=
  k = .elem ∨ (k = .int ∧ κ = .int) ∨ ∃ s, k = .adt s ∧ κ = .adt s

/-- The kinds of the elements of sets and of the keys and values of maps: values that are the
same in both programs. -/
def setKind : Kind → Bool
  | .elem | .int | .bool | .prim | .other _ => true
  | .set k => setKind k
  | _ => false

/-- The kind of the values of a kind of the operators on primitive values. -/
def primKind : Inox.Prim.PrimK → Kind
  | .int => .int
  | .bool => .bool
  | .prim => .prim

/-- The signature of a program: the sort of each constructor with the names and the kinds of
its fields, and the type parameters of each function, the type of elements in its body, the
kinds of its parameters and the kind of its result, the sorts whose values are typed alike in
both programs, and the kind of the type parameters of sorts. -/
structure Sig where
  ctors : Id → Option (Id × List (Id × Kind))
  funs : Id → Option (List Id × Ty × List Kind × Kind)
  unint : Id → Option (Bool × List Kind × Kind)
  /-- The constructors of the sorts with type parameters, whose fields have the kinds `.param i`
  of these. -/
  pctors : Id → Option (Id × List (Id × Kind))
  /-- The function that the encoder of merges of maps calls, and the uninterpreted function
  that its body calls. -/
  merge : Option (Id × Id)
  /-- The functions with type parameters called at other types than the elements: at each of
  these type arguments, the type of the elements in their bodies and the kinds of their
  parameters and of their bodies. -/
  funsAt : Id → List Ty → Option (Ty × List Kind × Kind)
  flat : Id → Bool
  sorts : Sorts
  elemKind : Kind
  /-- Whether the input may compare functions, extensionally. -/
  extEq : Bool
  /-- The functions that the predicates of refined types of quantified parameters may call,
  with their parameters and bodies, which are the same in both programs. -/
  calls : Inox.CallPred.Calls := fun _ => none
  /-- The invariants of the sorts, which are functions of `calls`. -/
  invs : Id → Option Id := fun _ => none

mutual
/-- Whether a kind has no functions in it, given the sorts `A` that have none. -/
def foKind (A : Id → Bool) : Kind → Bool
  | .fn _ _ | .app _ _ | .param _ => false
  | .tuple ks => foKinds A ks
  | .adt s => A s
  | _ => true
def foKinds (A : Id → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => foKind A k && foKinds A ks
end

mutual
/-- Whether a kind has no bags in it, given the sorts `B` that have none: the equality of its
values needs no more fuel in the encoded program. -/
def nbKind (B : Id → Bool) : Kind → Bool
  | .bag | .app _ _ => false
  | .tuple ks => nbKinds B ks
  | .adt s => B s
  | _ => true
def nbKinds (B : Id → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => nbKind B k && nbKinds B ks
end

/-- The sorts `B` have no bags in them: no constructor of theirs has a bag in its fields. -/
def Sig.nb (S : Sig) (B : Id → Bool) : Prop :=
  ∀ c s fs, S.ctors c = some (s, fs) → B s = true → nbKinds B (fs.map Prod.snd) = true

/-- The sorts `A` have no functions in them: no constructor of theirs has a function in its
fields. -/
def Sig.fo (S : Sig) (A : Id → Bool) : Prop :=
  ∀ c s fs, S.ctors c = some (s, fs) → A s = true → foKinds A (fs.map Prod.snd) = true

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
  | .UnitType | .CharType | .RealType | .StringType | .BVType _ _ | .FPType _ _
  | .RoundingModeType => .prim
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
def Sig.ok (S : Sig) (t : Ty) : Prop := pureKind S.elemKind t = S.elemKind

def paramId : Param → Id
  | .Param x _ => x

/-- The kinds whose values relate only to themselves: integers, booleans, primitive values,
and tuples and values of sorts of these. -/
inductive FlatKind (S : Sig) : Kind → Prop where
  | int : FlatKind S .int
  | bool : FlatKind S .bool
  | prim : FlatKind S .prim
  | tuple {ks : List Kind} (h : ∀ k ∈ ks, FlatKind S k) : FlatKind S (.tuple ks)
  | adt {s : Id} (h : ∀ c fs, S.ctors c = some (s, fs) → ∀ p ∈ fs, FlatKind S p.2) :
      FlatKind S (.adt s)

/-- The sorts of the signature are well formed, and their constructors have fields of the
kinds of their types. Where the elements are the values of a sort, they relate only to
themselves. -/
def Sig.Ok (S : Sig) : Prop :=
  SortsWF S.sorts S.ok (Inox.CallPred.Pred S.calls) ∧ (∀ s tps ctors, S.sorts s = some (tps, ctors) → ∀ c ps,
    (c, ps) ∈ ctors → S.ctors c = some (s, ps.map fun p => (paramId p, pureKind S.elemKind
      (paramTy p)))) ∧
  (∀ s f, S.invs s = some f → ∃ ps body, S.calls f = some (ps, body)) ∧
  ∀ s, S.elemKind = .adt s → FlatKind S (.adt s)

/-- A parameter of a quantifier, of the type of elements `Te` or of a type of `PureTy`, whose
refinements have predicates that call only the functions of `S.calls`. -/
inductive ParamKind (S : Sig) (Te : Ty) : Ty → Kind → Prop where
  | elem {a : Id} (h : Te = .TypeParameter a) : ParamKind S Te (.TypeParameter a) .elem
  | pure {t : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t) :
      ParamKind S Te t (pureKind S.elemKind t)

/-- Types that have values in any program: integers, booleans and elements. -/
inductive Inhab (Te : Ty) : Ty → Prop where
  | int : Inhab Te .IntegerType
  | bool : Inhab Te .BooleanType
  | elem {a : Id} (h : Te = .TypeParameter a) : Inhab Te (.TypeParameter a)

inductive ParamsOk (S : Sig) (Te : Ty) : List Param → List Kind → Prop where
  | nil : ParamsOk S Te [] []
  | cons {x : Id} {t : Ty} {ps : List Param} {k : Kind} {ks : List Kind}
      (hk : ParamKind S Te t k) (hr : ParamsOk S Te ps ks) :
      ParamsOk S Te (.Param x t :: ps) (k :: ks)

/-- The types whose values do not depend on the program nor on the environment. -/
def SimpleTy : Ty → Prop
  | .IntegerType | .BooleanType | .TypeParameter _ => True
  | _ => False

/-- A simple type has no refinements to erase. -/
theorem SimpleTy.erase_all {T : Ty} (h : SimpleTy T) : erase_all [T] = [T] := by
  cases T <;> simp_all [SimpleTy]

/-- Some parameter is a function. -/
def HasFn (ps : List Param) : Prop := ∃ p ∈ ps, ∃ ts u, paramTy p = .FunctionType ts u

/-- `t` is the tree of the bag `e`, as the encoder reads the operand of an operation: the tree
of a bag that it builds, the trees of the branches of a conditional, or the field `tree` of
another bag. -/
inductive IsOperand (N : Names) : Expr → Expr → Prop where
  | wrapped (tps : List Ty) (t : Expr) : IsOperand N (.ADT N.wrap tps [t]) t
  | sel (e : Expr) : IsOperand N e (.ADTSelector e N.tree)
  | ite {c x y p q : Expr} (hx : IsOperand N x p) (hy : IsOperand N y q) :
      IsOperand N (.IfExpr c x y) (.IfExpr c p q)

/-- `e'` is what the encoder makes of `e`, an expression of the kind `k`, with `Te` the type
of the elements and `Γ` the kinds of the variables. A function keeps the kinds `Γ0` of the
variables of its body other than its parameters. The encoding is flat (`u`) when it has no
operations of bags, which need more fuel in the encoded program, and the body of a function
or of a quantifier is flat. -/
inductive Encodes (N : Names) (S : Sig) (Te : Ty) :
    (Id → Option Kind) → Expr → Expr → Kind → Bool → Prop where
  | var {Γ : Id → Option Kind} {u : Bool} (x : Id) (k : Kind) (h : Γ x = some k) :
      Encodes N S Te Γ (.Variable x) (.Variable x) k u
  | int {Γ : Id → Option Kind} {u : Bool} (n : Int) :
      Encodes N S Te Γ (.IntegerLiteral n) (.IntegerLiteral n) .int u
  | bool {Γ : Id → Option Kind} {u : Bool} (b : Bool) :
      Encodes N S Te Γ (.BooleanLiteral b) (.BooleanLiteral b) .bool u
  | plus {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.Plus a b) (.Plus a' b') .int u
  | minus {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.Minus a b) (.Minus a' b') .int u
  | lt {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.LessThan a b) (.LessThan a' b') .bool u
  | gt {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.GreaterThan a b) (.GreaterThan a' b') .bool u
  | le {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.LessEquals a b) (.LessEquals a' b') .bool u
  | ge {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.GreaterEquals a b) (.GreaterEquals a' b') .bool u
  | times {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.Times a b) (.Times a' b') .int u
  | idiv {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.Division a b) (.Division a' b') .int u
  | irem {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.Remainder a b) (.Remainder a' b') .int u
  | imod {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) (hb : Encodes N S Te Γ b b' .int u) :
      Encodes N S Te Γ (.Modulo a b) (.Modulo a' b') .int u
  | uminus {Γ : Id → Option Kind} {u : Bool} {a a' : Expr}
      (ha : Encodes N S Te Γ a a' .int u) : Encodes N S Te Γ (.UMinus a) (.UMinus a') .int u
  | eq {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr} {k : Kind} {A B : Id → Bool}
      (hS : S.extEq = true → S.fo A) (hk : S.extEq = false ∨ foKind A k = true)
      (hN : S.nb B) (hu : u = true → nbKind B k = true)
      (ha : Encodes N S Te Γ a a' k u) (hb : Encodes N S Te Γ b b' k u) :
      Encodes N S Te Γ (.Equals a b) (.Equals a' b') .bool u
  | not {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} (ha : Encodes N S Te Γ a a' .bool u) :
      Encodes N S Te Γ (.Not a) (.Not a') .bool u
  | andNil {Γ : Id → Option Kind} {u : Bool} : Encodes N S Te Γ (.And []) (.And []) .bool u
  | andCons {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {as as' : List Expr}
      (ha : Encodes N S Te Γ a a' .bool u) (hr : Encodes N S Te Γ (.And as) (.And as') .bool u) :
      Encodes N S Te Γ (.And (a :: as)) (.And (a' :: as')) .bool u
  | orNil {Γ : Id → Option Kind} {u : Bool} : Encodes N S Te Γ (.Or []) (.Or []) .bool u
  | orCons {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {as as' : List Expr}
      (ha : Encodes N S Te Γ a a' .bool u) (hr : Encodes N S Te Γ (.Or as) (.Or as') .bool u) :
      Encodes N S Te Γ (.Or (a :: as)) (.Or (a' :: as')) .bool u
  | implies {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .bool u) (hb : Encodes N S Te Γ b b' .bool u) :
      Encodes N S Te Γ (.Implies a b) (.Implies a' b') .bool u
  | ite {Γ : Id → Option Kind} {u : Bool} {c c' a a' b b' : Expr} {k : Kind}
      (hc : Encodes N S Te Γ c c' .bool u) (ha : Encodes N S Te Γ a a' k u)
      (hb : Encodes N S Te Γ b b' k u) : Encodes N S Te Γ (.IfExpr c a b) (.IfExpr c' a' b') k u
  | let_ {Γ : Id → Option Kind} {u : Bool} (x : Id) {a a' b b' : Expr} {kx k : Kind}
      (ha : Encodes N S Te Γ a a' kx u)
      (hb : Encodes N S Te (fun y => if y = x then some kx else Γ y) b b' k u) :
      Encodes N S Te Γ (.Let x a b) (.Let x a' b') k u
  | assume {Γ : Id → Option Kind} {u : Bool} {p p' b b' : Expr} {k : Kind}
      (hp : Encodes N S Te Γ p p' .bool u) (hb : Encodes N S Te Γ b b' k u) :
      Encodes N S Te Γ (.Assume p b) (.Assume p' b') k u
  | empty {Γ : Id → Option Kind} (base : Ty) :
      Encodes N S Te Γ (.FiniteBag [] base) (.ADT N.wrap [Te] [.ADT N.leaf [Te] []]) .bag false
  | single {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} (base : Ty) (n : Int) (hn : 0 < n)
      (hk : BagKind S.elemKind k) (he : Encodes N S Te Γ e e' k false) :
      Encodes N S Te Γ (.FiniteBag [.ExprPair e (.IntegerLiteral n)] base)
        (.ADT N.wrap [Te] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [Te] [])
          (.ADT N.node [Te] [.IntegerLiteral 0, .ADT N.leaf [Te] [],
            .ADT N.elem [Te] [e', .IntegerLiteral n]])]) .bag false
  /-- A bag of one element with a multiplicity that is a literal that isn't positive is empty,
  and the encoder drops the element. -/
  | singleZero {Γ : Id → Option Kind} {e : Expr} (base : Ty) (n : Int) (hn : n ≤ 0) :
      Encodes N S Te Γ (.FiniteBag [.ExprPair e (.IntegerLiteral n)] base)
        (.ADT N.wrap [Te] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [Te] [])
          (.ADT N.node [Te] [.IntegerLiteral 0, .ADT N.leaf [Te] [],
            .ADT N.leaf [Te] []])]) .bag false
  /-- A bag of one element with a multiplicity that the encoder tests. -/
  | singleIf {Γ : Id → Option Kind} {e e' m m' m'' : Expr} {k : Kind} (base : Ty)
      (hk : BagKind S.elemKind k) (he : Encodes N S Te Γ e e' k false)
      (hm : Encodes N S Te Γ m m' .int false) (hm2 : Encodes N S Te Γ m m'' .int false) :
      Encodes N S Te Γ (.FiniteBag [.ExprPair e m] base)
        (.ADT N.wrap [Te] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [Te] [])
          (.ADT N.node [Te] [.IntegerLiteral 0, .ADT N.leaf [Te] [],
            .IfExpr (.GreaterThan m' (.IntegerLiteral 0)) (.ADT N.elem [Te] [e', m''])
              (.ADT N.leaf [Te] [])])]) .bag false
  | add {Γ : Id → Option Kind} {b b' b'' e e' : Expr} {k : Kind} (hk : BagKind S.elemKind k)
      (hb : Encodes N S Te Γ b b' .bag false) (ob : IsOperand N b' b'')
      (he : Encodes N S Te Γ e e' k false) :
      Encodes N S Te Γ (.BagAdd b e)
        (.ADT N.wrap [Te] [.ADT N.node [Te] [.IntegerLiteral 0, b'',
          .ADT N.elem [Te] [e', .IntegerLiteral 1]]])
        .bag false
  | union {Γ : Id → Option Kind} {a a' a'' b b' b'' : Expr} (ha : Encodes N S Te Γ a a' .bag false)
      (oa : IsOperand N a' a'') (hb : Encodes N S Te Γ b b' .bag false) (ob : IsOperand N b' b'') :
      Encodes N S Te Γ (.BagUnion a b)
        (.ADT N.wrap [Te] [.ADT N.node [Te] [.IntegerLiteral 0, a'', b'']]) .bag false
  | difference {Γ : Id → Option Kind} {a a' a'' b b' b'' : Expr}
      (ha : Encodes N S Te Γ a a' .bag false) (oa : IsOperand N a' a'')
      (hb : Encodes N S Te Γ b b' .bag false) (ob : IsOperand N b' b'') :
      Encodes N S Te Γ (.BagDifference a b)
        (.ADT N.wrap [Te] [.ADT N.node [Te] [.IntegerLiteral 1, a'', b'']]) .bag false
  | intersection {Γ : Id → Option Kind} {a a' a'' b b' b'' : Expr}
      (ha : Encodes N S Te Γ a a' .bag false) (oa : IsOperand N a' a'')
      (hb : Encodes N S Te Γ b b' .bag false) (ob : IsOperand N b' b'') :
      Encodes N S Te Γ (.BagIntersection a b)
        (.ADT N.wrap [Te] [.ADT N.node [Te] [.IntegerLiteral 2, a'', b'']]) .bag false
  | mult {Γ : Id → Option Kind} {e e' b b' b'' : Expr} {k : Kind} (hk : BagKind S.elemKind k)
      (he : Encodes N S Te Γ e e' k false) (hb : Encodes N S Te Γ b b' .bag false)
      (ob : IsOperand N b' b'') :
      Encodes N S Te Γ (.MultiplicityInBag e b) (.FunctionInvocation N.get [Te] [b'', e'])
        .int false
  | tupleNil {Γ : Id → Option Kind} {u : Bool} :
      Encodes N S Te Γ (.Tuple []) (.Tuple []) (.tuple []) u
  | tupleCons {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {es es' : List Expr} {k : Kind}
      {ks : List Kind} (he : Encodes N S Te Γ e e' k u)
      (hr : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te Γ (.Tuple (e :: es)) (.Tuple (e' :: es')) (.tuple (k :: ks)) u
  | tupleSelect {Γ : Id → Option Kind} {u : Bool} {t t' : Expr} {ks : List Kind} {k : Kind}
      (i : Int) (ht : Encodes N S Te Γ t t' (.tuple ks) u) (hk : nthKind ks i = some k) :
      Encodes N S Te Γ (.TupleSelect t i) (.TupleSelect t' i) k u
  | adt {Γ : Id → Option Kind} {u : Bool} {c s : Id} {fs : List (Id × Kind)}
      (tps : List Ty) {es es' : List Expr} (hc : S.ctors c = some (s, fs))
      (htps : ∀ t ∈ tps, t = Te)
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple (fs.map Prod.snd)) u) :
      Encodes N S Te Γ (.ADT c tps es) (.ADT c tps es') (.adt s) u
  | sel {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} (sel : Id) {k : Kind}
      (he : Encodes N S Te Γ e e' (.adt s) u)
      (hk : ∀ c fs, S.ctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' → k' = k) :
      Encodes N S Te Γ (.ADTSelector e sel) (.ADTSelector e' sel) k u
  | isCtor {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} (c : Id)
      (he : Encodes N S Te Γ e e' (.adt s) u) :
      Encodes N S Te Γ (.IsConstructor e c) (.IsConstructor e' c) .bool u
  | adtApp {Γ : Id → Option Kind} {u : Bool} {c s : Id} {fs : List (Id × Kind)} {ks : List Kind}
      (tps tps' : List Ty) {es es' : List Expr} (hc : S.pctors c = some (s, fs))
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple ((substFields ks fs).map Prod.snd))
        u) (htps : tps' = encTys N tps) (hnb : noBags N tps = true) :
      Encodes N S Te Γ (.ADT c tps es) (.ADT c tps' es') (.app s ks) u
  | selApp {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} {ks : List Kind} (sel : Id)
      {k : Kind} (he : Encodes N S Te Γ e e' (.app s ks) u)
      (hk : ∀ c fs, S.pctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' →
        substKind ks k' = k) :
      Encodes N S Te Γ (.ADTSelector e sel) (.ADTSelector e' sel) k u
  | isCtorApp {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {s : Id} {ks : List Kind}
      (c : Id) (he : Encodes N S Te Γ e e' (.app s ks) u) :
      Encodes N S Te Γ (.IsConstructor e c) (.IsConstructor e' c) .bool u
  | callPoly {Γ : Id → Option Kind} {u : Bool} {f A : Id} {ks : List Kind} {k : Kind}
      {es es' : List Expr} (hf : S.funs f = some ([A], .TypeParameter A, ks, k))
      (hu : u = true → S.flat f = true)
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te Γ (.FunctionInvocation f [Te] es) (.FunctionInvocation f [Te] es') k u
  | callMono {Γ : Id → Option Kind} {u : Bool} {f : Id} {Tf : Ty} {ks : List Kind} {k : Kind}
      (tps : List Ty) {es es' : List Expr} (hf : S.funs f = some ([], Tf, ks, k))
      (hu : u = true → S.flat f = true)
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple ks) u) (htps : tps = []) :
      Encodes N S Te Γ (.FunctionInvocation f tps es) (.FunctionInvocation f [] es') k u
  | callAt {Γ : Id → Option Kind} {f : Id} {tps : List Ty} {Tf : Ty} {ks : List Kind}
      {k : Kind} {es es' : List Expr} (hf : S.funsAt f tps = some (Tf, ks, k))
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple ks) false)
      (htps : encTys N tps = tps) (hnb : noBags N tps = true) :
      Encodes N S Te Γ (.FunctionInvocation f tps es) (.FunctionInvocation f tps es') k false
  | mapMerge {Γ : Id → Option Kind} {f g : Id} {kk kv : Kind} {tps : List Ty}
      {m m' a a' b b' : Expr} (hS : S.merge = some (f, g)) (hk : setKind kk = true)
      (hv : setKind kv = true) (hm : Encodes N S Te Γ m m' (.set kk) false)
      (ha : Encodes N S Te Γ a a' (.map kk kv) false)
      (hb : Encodes N S Te Γ b b' (.map kk kv) false) :
      Encodes N S Te Γ (.MapMerge m a b) (.FunctionInvocation f tps [m', a', b']) (.map kk kv)
        false
  | lambda {Γ : Id → Option Kind} {u : Bool} (Γ0 : List (Id × Kind)) {ps ps' : List Param}
      {body body' : Expr} {ks : List Kind} {k : Kind} (hΓ : ∀ p ∈ Γ0, Γ p.1 = some p.2)
      (hfree : ∀ p ∈ Γ0, occurs_free p.1 (.Lambda ps body) = true)
      (hfree' : ∀ p ∈ Γ0, occurs_free p.1 (.Lambda ps' body') = true)
      (hp : param_ids ps = param_ids ps')
      (hb : Encodes N S Te (fun x => ((param_ids ps).zip ks ++ Γ0).lookup x) body body' k true)
      (hps : ps' = encParams N ps) (hnb : noBagPs N ps = true) :
      Encodes N S Te Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) u
  | app {Γ : Id → Option Kind} {u : Bool} {f f' : Expr} {es es' : List Expr} {ks : List Kind}
      {k : Kind} (hf : Encodes N S Te Γ f f' (.fn ks k) u)
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te Γ (.Application f es) (.Application f' es') k u
  | forall_ {Γ : Id → Option Kind} {u : Bool} {ps : List Param} {body body' : Expr}
      {ks : List Kind} {kb : Kind} (hk : ParamsOk S Te ps ks)
      (hkb : kb = .bool ∨ Inox.FMono.propForm body = true)
      (hb : Encodes N S Te (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body'
        kb true) :
      Encodes N S Te Γ (.Forall ps body) (.Forall ps body') .prop u
  | forallUnused {Γ : Id → Option Kind} {u : Bool} {ps : List Param} {body body' : Expr}
      {kb : Kind} (hps : ∀ p ∈ ps, Inhab Te (paramTy p)) (hnf : ¬ HasFn ps)
      (hkb : kb = .bool ∨ Inox.FMono.propForm body = true)
      (hb : Encodes N S Te (fun x => if x ∈ param_ids ps then none else Γ x) body body'
        kb true) :
      Encodes N S Te Γ (.Forall ps body) (.Forall ps body') .prop u
  | propNot {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {ka : Kind}
      (hka : ka = .bool ∨ Inox.FMono.propForm a = true) (ha : Encodes N S Te Γ a a' ka u) :
      Encodes N S Te Γ (.PropNot a) (.PropNot a') .prop u
  | propImplies {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr} {ka kb : Kind}
      (hka : ka = .bool ∨ Inox.FMono.propForm a = true) (ha : Encodes N S Te Γ a a' ka u)
      (hkb : kb = .bool ∨ Inox.FMono.propForm b = true) (hb : Encodes N S Te Γ b b' kb u) :
      Encodes N S Te Γ (.PropImplies a b) (.PropImplies a' b') .prop u
  | propEquals {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr} {ka kb : Kind}
      (hka : ka = .bool ∨ Inox.FMono.propForm a = true) (ha : Encodes N S Te Γ a a' ka u)
      (hkb : kb = .bool ∨ Inox.FMono.propForm b = true) (hb : Encodes N S Te Γ b b' kb u) :
      Encodes N S Te Γ (.PropEquals a b) (.PropEquals a' b') .prop u
  | propIf {Γ : Id → Option Kind} {u : Bool} {c c' a a' b b' : Expr} {kc ka kb : Kind}
      (hkc : kc = .bool ∨ Inox.FMono.propForm c = true) (hc : Encodes N S Te Γ c c' kc u)
      (hka : ka = .bool ∨ Inox.FMono.propForm a = true) (ha : Encodes N S Te Γ a a' ka u)
      (hkb : kb = .bool ∨ Inox.FMono.propForm b = true) (hb : Encodes N S Te Γ b b' kb u) :
      Encodes N S Te Γ (.PropIf c a b) (.PropIf c' a' b') .prop u
  | propAndNil {Γ : Id → Option Kind} {u : Bool} :
      Encodes N S Te Γ (.PropAnd []) (.PropAnd []) .prop u
  | propAndCons {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {es es' : List Expr} {ka : Kind}
      (hka : ka = .bool ∨ Inox.FMono.propForm a = true) (ha : Encodes N S Te Γ a a' ka u)
      (hr : Encodes N S Te Γ (.PropAnd es) (.PropAnd es') .prop u) :
      Encodes N S Te Γ (.PropAnd (a :: es)) (.PropAnd (a' :: es')) .prop u
  | propOrNil {Γ : Id → Option Kind} {u : Bool} :
      Encodes N S Te Γ (.PropOr []) (.PropOr []) .prop u
  | propOrCons {Γ : Id → Option Kind} {u : Bool} {a a' : Expr} {es es' : List Expr} {ka : Kind}
      (hka : ka = .bool ∨ Inox.FMono.propForm a = true) (ha : Encodes N S Te Γ a a' ka u)
      (hr : Encodes N S Te Γ (.PropOr es) (.PropOr es') .prop u) :
      Encodes N S Te Γ (.PropOr (a :: es)) (.PropOr (a' :: es')) .prop u
  | propAssume {Γ : Id → Option Kind} {u : Bool} {p p' b b' : Expr} {kp k : Kind}
      (hkp : kp = .bool ∨ Inox.FMono.propForm p = true) (hp : Encodes N S Te Γ p p' kp u)
      (hb : Encodes N S Te Γ b b' k u) :
      Encodes N S Te Γ (.PropAssume p b) (.PropAssume p' b') k u
  | uninterp {Γ : Id → Option Kind} {u p : Bool} {f : Id} {ks : List Kind} {k : Kind}
      {es es' : List Expr} (hf : S.unint f = some (p, ks, k))
      (hu : u = true → S.flat f = true)
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple ks) u) :
      Encodes N S Te Γ (.UninterpretedCall f (if p then [Te] else []) es)
        (.UninterpretedCall f (if p then [Te] else []) es') k u
  | error {Γ : Id → Option Kind} {u : Bool} (k : Kind) : Encodes N S Te Γ .Error .Error k u
  | frac {Γ : Id → Option Kind} {u : Bool} (n d : Int) :
      Encodes N S Te Γ (.FractionLiteral n d) (.FractionLiteral n d) .prim u
  | bvLit {Γ : Id → Option Kind} {u : Bool} (sg : Bool) (w x : Int) :
      Encodes N S Te Γ (.BVLiteral sg w x) (.BVLiteral sg w x) .prim u
  | div {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .prim u) (hb : Encodes N S Te Γ b b' .prim u) :
      Encodes N S Te Γ (.Division a b) (.Division a' b') .prim u
  | toSigned {Γ : Id → Option Kind} {u : Bool} {a a' : Expr}
      (ha : Encodes N S Te Γ a a' .prim u) :
      Encodes N S Te Γ (.BVUnsignedToSigned a) (.BVUnsignedToSigned a') .prim u
  | strLit {Γ : Id → Option Kind} {u : Bool} (cs : List Int) :
      Encodes N S Te Γ (.StringLiteral cs) (.StringLiteral cs) .prim u
  | strConcat {Γ : Id → Option Kind} {u : Bool} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' .prim u) (hb : Encodes N S Te Γ b b' .prim u) :
      Encodes N S Te Γ (.StringConcat a b) (.StringConcat a' b') .prim u
  | strLen {Γ : Id → Option Kind} {u : Bool} {a a' : Expr}
      (ha : Encodes N S Te Γ a a' .prim u) :
      Encodes N S Te Γ (.StringLength a) (.StringLength a') .int u
  | substr {Γ : Id → Option Kind} {u : Bool} {a a' b b' c c' : Expr}
      (ha : Encodes N S Te Γ a a' .prim u) (hb : Encodes N S Te Γ b b' .int u)
      (hc : Encodes N S Te Γ c c' .int u) :
      Encodes N S Te Γ (.SubString a b c) (.SubString a' b' c') .prim u
  | toUnsigned {Γ : Id → Option Kind} {u : Bool} {a a' : Expr}
      (ha : Encodes N S Te Γ a a' .prim u) :
      Encodes N S Te Γ (.BVSignedToUnsigned a) (.BVSignedToUnsigned a') .prim u
  /-- The operators on primitive values, which the encoders keep: their operands are encoded at
  their kinds. -/
  | primOp {Γ : Id → Option Kind} {u : Bool} {e e' : Expr} {es es' : List Expr}
      {ks : List Inox.Prim.PrimK} {k : Inox.Prim.PrimK} (hp : Inox.Prim.PrimOp e e' es es' ks k)
      (ha : Encodes N S Te Γ (.Tuple es) (.Tuple es') (.tuple (ks.map primKind)) u)
      {kk : Kind} (hk : kk = primKind k) : Encodes N S Te Γ e e' kk u
  | mapEmpty {Γ : Id → Option Kind} {u : Bool} {kk kv : Kind} {d d' : Expr} {kt vt : Ty}
      (hk : setKind kk = true) (hv : setKind kv = true) (hkt : ClosedTy Te kt)
      (hvt : ClosedTy Te vt) (hd : Encodes N S Te Γ d d' kv u) :
      Encodes N S Te Γ (.FiniteMap [] d kt vt) (.FiniteMap [] d' kt vt) (.map kk kv) u
  | mapApply {Γ : Id → Option Kind} {u : Bool} {kk kv : Kind} {m m' k k' : Expr}
      (hm : Encodes N S Te Γ m m' (.map kk kv) u) (hk : Encodes N S Te Γ k k' kk u) :
      Encodes N S Te Γ (.MapApply m k) (.MapApply m' k') kv u
  | mapUpdated {Γ : Id → Option Kind} {u : Bool} {kk kv : Kind} {m m' k k' w w' : Expr}
      (hm : Encodes N S Te Γ m m' (.map kk kv) u) (hk : Encodes N S Te Γ k k' kk u)
      (hw : Encodes N S Te Γ w w' kv u) :
      Encodes N S Te Γ (.MapUpdated m k w) (.MapUpdated m' k' w') (.map kk kv) u
  | setEmpty {Γ : Id → Option Kind} {u : Bool} {k : Kind} (hk : setKind k = true) :
      Encodes N S Te Γ (.FiniteSet [] Te) (.FiniteSet [] Te) (.set k) u
  | setAdd {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' e e' : Expr}
      (ha : Encodes N S Te Γ a a' (.set k) u) (he : Encodes N S Te Γ e e' k u) :
      Encodes N S Te Γ (.SetAdd a e) (.SetAdd a' e') (.set k) u
  | member {Γ : Id → Option Kind} {u : Bool} {k : Kind} {e e' a a' : Expr}
      (he : Encodes N S Te Γ e e' k u) (ha : Encodes N S Te Γ a a' (.set k) u) :
      Encodes N S Te Γ (.ElementOfSet e a) (.ElementOfSet e' a') .bool u
  | subset {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' (.set k) u) (hb : Encodes N S Te Γ b b' (.set k) u) :
      Encodes N S Te Γ (.SubsetOf a b) (.SubsetOf a' b') .bool u
  | setUnion {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' (.set k) u) (hb : Encodes N S Te Γ b b' (.set k) u) :
      Encodes N S Te Γ (.SetUnion a b) (.SetUnion a' b') (.set k) u
  | setInter {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' (.set k) u) (hb : Encodes N S Te Γ b b' (.set k) u) :
      Encodes N S Te Γ (.SetIntersection a b) (.SetIntersection a' b') (.set k) u
  | setDiff {Γ : Id → Option Kind} {u : Bool} {k : Kind} {a a' b b' : Expr}
      (ha : Encodes N S Te Γ a a' (.set k) u) (hb : Encodes N S Te Γ b b' (.set k) u) :
      Encodes N S Te Γ (.SetDifference a b) (.SetDifference a' b') (.set k) u

/-- The value `v` of the input and the value `v'` of the encoded program are of the kind `k`
and the same, up to the bags in them, which `v'` has the encodings of. Functions are the same
when the body of one is what the encoder makes of the body of the other and the values of
their variables are the same in this sense. The values of other type parameters than that of
the elements are those of `Ko`. -/
inductive Rel (O : Oracle) (P : Program) (N : Names) (K : Value → Prop)
    (E : Value → Value → Bool) (T0 : Ty) (Ko : Value → Prop) (S : Sig) :
    Kind → Value → Value → Prop where
  | elem (v : Value) (h : K v) : Rel O P N K E T0 Ko S .elem v v
  | int (n : Int) : Rel O P N K E T0 Ko S .int (.IntV n) (.IntV n)
  | bool (b : Bool) : Rel O P N K E T0 Ko S .bool (.BoolV b) (.BoolV b)
  | bag (t : Ty) (xs : List BagEntry) (c : Id) (args : List Value) (hxs : Canon E K xs)
      (henc : Enc O P N K E xs (.ADTV c [T0] args))
      (hc : c = N.node ∨ c = N.elem ∨ c = N.leaf) :
      Rel O P N K E T0 Ko S .bag (.BagV t xs) (.ADTV N.wrap [T0] [.ADTV c [T0] args])
  | tupleNil : Rel O P N K E T0 Ko S (.tuple []) (.TupleV []) (.TupleV [])
  | tupleCons {k : Kind} {ks : List Kind} {v v' : Value} {vs vs' : List Value}
      (h : Rel O P N K E T0 Ko S k v v')
      (hr : Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs')) :
      Rel O P N K E T0 Ko S (.tuple (k :: ks)) (.TupleV (v :: vs)) (.TupleV (v' :: vs'))
  | adt {c s : Id} {fs : List (Id × Kind)} {tps : List Ty} {vs vs' : List Value}
      (h : S.ctors c = some (s, fs))
      (hr : Rel O P N K E T0 Ko S (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV vs')) :
      Rel O P N K E T0 Ko S (.adt s) (.ADTV c tps vs) (.ADTV c tps vs')
  | closure {Te : Ty} (Γ0 : List (Id × Kind)) {ps ps' : List Param} {body body' : Expr}
      {ks : List Kind} {k : Kind} {tys tys' : List TypeBinding} {vars vars' : List Binding}
      {vs vs' : List Value} (hp : param_ids ps = param_ids ps')
      (hT : O.resolve_all tys [Te] = [T0] ∧ O.resolve_all tys' [Te] = [T0] ∧ TysRel N tys tys')
      (hb : Encodes N S Te (fun x => ((param_ids ps).zip ks ++ Γ0).lookup x) body body' k true)
      (hr : Rel O P N K E T0 Ko S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs'))
      (hv : (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok)
      (hv' : (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok)
      (hps : ps' = encParams N ps) (hnb : noBagPs N ps = true) :
      Rel O P N K E T0 Ko S (.fn ks k) (.ClosureV ps body (.Env tys vars))
        (.ClosureV ps' body' (.Env tys' vars'))
  | prim (v : Value) (h : IsPrim v = true) : Rel O P N K E T0 Ko S .prim v v
  | other (a : Id) (v : Value) (h : Ko v) : Rel O P N K E T0 Ko S (.other a) v v
  | app {c s : Id} {fs : List (Id × Kind)} {ks : List Kind} {tps tps' : List Ty}
      {vs vs' : List Value} (h : S.pctors c = some (s, fs))
      (hr : Rel O P N K E T0 Ko S (.tuple ((substFields ks fs).map Prod.snd)) (.TupleV vs)
        (.TupleV vs')) (htps : tps' = encTys N tps) (hnb : noBags N tps = true) :
      Rel O P N K E T0 Ko S (.app s ks) (.ADTV c tps vs) (.ADTV c tps' vs')
  | map {kk kv : Kind} (kt vt : Ty) (xs : List MapEntry) (d : Value) (hk : setKind kk = true)
      (hv : setKind kv = true)
      (hks : ∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kk k k)
      (hws : ∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kv w w)
      (hd : Rel O P N K E T0 Ko S kv d d) :
      Rel O P N K E T0 Ko S (.map kk kv) (.MapV kt vt xs d) (.MapV kt vt xs d)
  | set {k : Kind} (t : Ty) (xs : List Value) (hk : setKind k = true)
      (h : ∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) :
      Rel O P N K E T0 Ko S (.set k) (.SetV t xs) (.SetV t xs)
  /-- A proposition relates to what the encoder makes of it, in environments whose type bindings
  relate and whose values of the variables of both relate. -/
  | prop {Te : Ty} {Γ : Id → Option Kind} {u : Bool} (p p' : Expr) {tys tys' : List TypeBinding}
      {vars vars' : List Binding} (he : Encodes N S Te Γ p p' .prop u) (hT : TysRel N tys tys')
      (hd : ∀ x k, Γ x = some k → occurs_free x p = true → ∃ v, lookup_var vars x = .Ok v)
      (hd' : ∀ x k, Γ x = some k → occurs_free x p' = true → ∃ v', lookup_var vars' x = .Ok v')
      (hr : ∀ x k v v', Γ x = some k → occurs_free x p = true → occurs_free x p' = true →
        lookup_var vars x = .Ok v → lookup_var vars' x = .Ok v' → Rel O P N K E T0 Ko S k v v') :
      Rel O P N K E T0 Ko S .prop (.PropV p (.Env tys vars)) (.PropV p' (.Env tys' vars'))

/-- The names of parameters. -/
def paramNames : List Param → List Id
  | [] => []
  | .Param x _ :: rest => x :: paramNames rest

/-- The program has the constructor `c` of the sort `s`, a sort without an invariant nor an
equality, with the fields `fs`. -/
def CtorIn (c s : Id) (fs : List (Id × Kind)) : Program → Prop
  | .Program _ cs ss _ _ _ => ∃ params tps, lookup_ctor cs c = .Ok (.Constructor c s params) ∧
      paramNames params = fs.map Prod.fst ∧ lookup_sort ss s = .Ok (.Sort s tps none none)

/-- The program has the function `f`. -/
def FunIn (f : Id) (tparams params : List Id) (body : Expr) : Program → Prop
  | .Program fs _ _ _ _ _ => ∃ pts r, lookup_fun fs f = .Ok (.FunDef f tparams params pts r body)

/-- The program interprets the uninterpreted function `f` at the type arguments `tps`. -/
def InterpIn (f : Id) (tps : List Ty) (params : List Id) (body : Expr) : Program → Prop
  | .Program _ _ _ is _ _ =>
    lookup_interpretation is f tps = .Ok (.Interpretation f tps params body)

/-- The program has the function `f` of the encoder of merges of maps, whose body calls the
uninterpreted function `g`, which it interprets as the merge. -/
def MergeIn (f g : Id) (Q : Program) : Prop :=
  ∃ (A B x y z q0 q1 q2 : Id), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧
    FunIn f [A, B] [x, y, z] (.UninterpretedCall g [.TypeParameter A, .TypeParameter B]
      [.Variable x, .Variable y, .Variable z]) Q ∧
    ∀ tps, InterpIn g tps [q0, q1, q2] (.MapMerge (.Variable q0) (.Variable q1) (.Variable q2)) Q

/-- What the theorems assume of the program `Ps` of the input and of the encoded program `P`,
other than of their functions: `P` defines the datatype of the encoder as the encoder does,
both have the same equality on the elements and on the values of other type parameters, and
the constructors of the signature, `P` has the function of the encoder of merges of maps, and
`Ps` has no equality on functions unless the signature says that it may (`extEq`). -/
structure Base (O : Oracle) (Ps P : Program) (N : Names) (K : Value → Prop)
    (E : Value → Value → Bool) (T0 : Ty) (Ko : Value → Prop) (S : Sig) (inv bi eq b1 b2 : Id) :
    Prop where
  sound : O.Sound
  typing : O.TypingWF P
  names : N.Distinct
  bags : HasBags N P
  sort : HasSort N inv bi P
  wrap : HasWrap N eq P
  equals : HasEquals N eq b1 b2 P
  h12 : b1 ≠ b2
  keyS : KeyEq O Ps K E
  key : KeyEq O P K E
  keyOS : KeyEq O Ps Ko E
  keyO : KeyEq O P Ko E
  elems : ∀ bs vs, O.params_have_types P (Env.Env (bind_types [N.T] [T0] []) bs) vs
    [.Param N.x (.TypeParameter N.T)] = true ↔ ∃ v, vs = [v] ∧ K v
  ctorS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs Ps
  ctor : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs P
  pctorS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs Ps
  merge : ∀ f g, S.merge = some (f, g) → MergeIn f g P
  pctor : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs P
  simple : SimpleTy T0
  elemsS : ∀ v, O.has_type Ps (.Env [] []) v T0 = true ↔ K v
  ints : S.elemKind = .int → T0 = .IntegerType
  sortK : ∀ s, S.elemKind = .adt s → ∀ v, Rel O P N K E T0 Ko S (.adt s) v v → K v
  noFunEq : S.extEq = false → ∃ fns cs ss is ft, Ps = .Program fns cs ss is .NoFunctionEquality ft
  sortsS : SortsIn S.sorts S.invs Ps
  sortsP : SortsIn S.sorts S.invs P

theorem simple_leaf_wf {O : Oracle} {P : Program} {T0 : Ty} (hs : SimpleTy T0) (v : Value) :
    O.WF (.has_type P (.Env [] []) v T0) := by
  cases T0 <;> simp [SimpleTy] at hs <;> wf_leaf

theorem tparam_wf {O : Oracle} {P : Program} {N : Names} {T0 : Ty} (hs : SimpleTy T0)
    (bs : List Binding) (v : Value) :
    O.WF (.has_type P (.Env (bind_types [N.T] [T0] []) bs) v (.TypeParameter N.T)) := by
  obtain ⟨β, d⟩ := simple_leaf_wf (O := O) (P := P) hs v
  exact ⟨β, Oracle.Det.tparam (env := .Env (bind_types [N.T] [T0] []) bs) (y := N.T)
    (by simp [bind_types, env_types, lookup_type]) d⟩

theorem params_tparam_wf {O : Oracle} {P : Program} {N : Names} {T0 : Ty} (hs : SimpleTy T0)
    (bs : List Binding) (vs : List Value) :
    O.WF (.params_have_types P (.Env (bind_types [N.T] [T0] []) bs) vs
      [.Param N.x (.TypeParameter N.T)]) := by
  cases vs with
  | nil => wf_leaf
  | cons v rest =>
    obtain ⟨β, h⟩ := tparam_wf (O := O) (P := P) (N := N) hs bs v
    exact wf_params_cons h fun _ => by cases rest <;> wf_leaf

/-- Discharges the well-foundedness of the typing questions of simple types. -/
macro "ewf" : tactic => `(tactic| first | wf_leaf | assumption | exact tparam_wf ‹_› _ _ | exact params_tparam_wf ‹_› _ _ | exact simple_leaf_wf ‹_› _ | exact tparam_wf (by assumption) _ _ | exact tparam_wf ‹Base _ _ _ _ _ _ _ _ _ _ _ _ _ _›.simple _ _ | exact params_tparam_wf ‹Base _ _ _ _ _ _ _ _ _ _ _ _ _ _›.simple _ _ | exact simple_leaf_wf ‹Base _ _ _ _ _ _ _ _ _ _ _ _ _ _›.simple _)

section Values
variable {O : Oracle} {Ps P : Program} {N : Names} {K : Value → Prop}
  {E : Value → Value → Bool}
  {T0 : Ty} {Ko : Value → Prop} {S : Sig} {inv bi eq b1 b2 : Id} {fuel : Int}

/-- The equality of values with more fuel. -/
theorem ve_up {O : Oracle} (hO : O.Sound) {Q : Program} {n m : Int} (h : n ≤ m) :
    ∀ a b, Inox.Bridge.VeLe O Q n m a b := fun a b => Inox.Bridge.value_eq_mono_all hO h a b

theorem sort_equality_ctor {c s : Id} {fs : List (Id × Kind)} {Q : Program}
    (h : CtorIn c s fs Q) : sort_equality Q c = none := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tps, hc, _, hs⟩ := h
  simp [sort_equality, hc, hs]

/-- Elements of sets are equal in the input when they are in the encoded program. -/
theorem elem_value_eq (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) :
    ∀ {k : Kind}, setKind k = true → ∀ {a b : Value}, Rel O P N K E T0 Ko S k a a →
      Rel O P N K E T0 Ko S k b b → O.value_eq Ps fuel a b = O.value_eq P fuel a b
  | .elem, _, _, _, ha, hb => by
    cases ha with
    | elem _ hv => cases hb with
      | elem _ hw => rw [hB.keyS.eq _ _ _ hv hw, hB.key.eq _ _ _ hv hw]
  | .int, _, _, _, ha, hb => by cases ha; cases hb; simp only [hB.sound.value_eq]
  | .bool, _, _, _, ha, hb => by cases ha; cases hb; simp only [hB.sound.value_eq]
  | .prim, _, a, _, ha, _ => by
    cases ha with
    | prim _ hv =>
      rw [hB.sound.value_eq, hB.sound.value_eq (P := P)]
      cases a <;> simp_all [IsPrim]
  | .other _, _, _, _, ha, hb => by
    cases ha with
    | other _ _ hv => cases hb with
      | other _ _ hw => rw [hB.keyOS.eq _ _ _ hv hw, hB.keyO.eq _ _ _ hv hw]
  | .set k, hk, _, _, ha, hb => by
    have hk : setKind k = true := by simpa [setKind] using hk
    cases ha with
    | set t xs _ hxs =>
    cases hb with
    | set u ys _ hys =>
    have hc : ∀ (w : Value), Rel O P N K E T0 Ko S k w w → ∀ (zs : List Value),
        (∀ z ∈ zs, Rel O P N K E T0 Ko S k z z) →
          O.set_contains Ps fuel zs w = O.set_contains P fuel zs w := by
      intro w hw zs hzs
      induction zs with
      | nil => rw [hB.sound.set_contains, hB.sound.set_contains (P := P)]
      | cons z zs ih =>
        rw [hB.sound.set_contains, hB.sound.set_contains (P := P)]
        simp only []
        rw [elem_value_eq hB hk (hzs z List.mem_cons_self) hw,
          ih (fun y hy => hzs y (List.mem_cons_of_mem _ hy))]
    have hs : ∀ (as bs : List Value), (∀ z ∈ as, Rel O P N K E T0 Ko S k z z) →
        (∀ z ∈ bs, Rel O P N K E T0 Ko S k z z) →
          O.subset Ps fuel as bs = O.subset P fuel as bs := by
      intro as bs has hbs
      induction as with
      | nil => rw [hB.sound.subset, hB.sound.subset (P := P)]
      | cons z as ih =>
        rw [hB.sound.subset, hB.sound.subset (P := P)]
        simp only []
        rw [hc z (has z List.mem_cons_self) bs hbs,
          ih (fun y hy => has y (List.mem_cons_of_mem _ hy))]
    rw [hB.sound.value_eq, hB.sound.value_eq (P := P)]
    simp only []
    rw [hs xs ys hxs hys, hs ys xs hys hxs]
  | .bag, hk, _, _, _, _ | .adt _, hk, _, _, _, _ | .tuple _, hk, _, _, _, _
  | .fn _ _, hk, _, _, _, _ | .app _ _, hk, _, _, _, _ | .param _, hk, _, _, _, _
  | .map _ _, hk, _, _, _, _ | .prop, hk, _, _, _, _ => by simp [setKind] at hk

theorem rel_set_elem {k : Kind} (hk : setKind k = true) {v v' : Value}
    (h : Rel O P N K E T0 Ko S k v v') : v' = v := by
  cases h <;> simp_all [setKind]

theorem set_contains_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {k : Kind}
    (hk : setKind k = true) {v : Value} (hv : Rel O P N K E T0 Ko S k v v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) →
      O.set_contains Ps fuel xs v = O.set_contains P fuel xs v
  | [], _ => by rw [hB.sound.set_contains, hB.sound.set_contains (P := P)]
  | x :: xs, h => by
    rw [hB.sound.set_contains, hB.sound.set_contains (P := P)]
    simp only []
    rw [elem_value_eq hB hk (h x (List.mem_cons_self ..)) hv,
      set_contains_same hB hk hv (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem set_insert_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {k : Kind}
    (hk : setKind k = true) {v : Value} (hv : Rel O P N K E T0 Ko S k v v) {xs : List Value}
    (h : ∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) :
    set_insert O Ps fuel xs v = set_insert O P fuel xs v := by
  simp only [set_insert, set_contains_same hB hk hv h]

theorem set_insert_rel {Q : Program} {k : Kind} {v : Value} (hv : Rel O P N K E T0 Ko S k v v)
    {xs ys : List Value} (h : ∀ x ∈ xs, Rel O P N K E T0 Ko S k x x)
    (hi : set_insert O Q fuel xs v = .Ok ys) : ∀ y ∈ ys, Rel O P N K E T0 Ko S k y y := by
  simp only [set_insert] at hi
  split at hi
  · cases hi
    intro y hy
    cases List.mem_cons.1 hy with
    | inl e => subst e; exact hv
    | inr e => exact h y e
  split at hi
  · split at hi
    · cases hi; exact h
    · cases hi
      intro y hy
      cases List.mem_cons.1 hy with
      | inl e => subst e; exact hv
      | inr e => exact h y e
  · cases hi
  · cases hi

theorem set_insert_all_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {k : Kind}
    (hk : setKind k = true) :
    ∀ {vs xs : List Value}, (∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) →
      (∀ x ∈ vs, Rel O P N K E T0 Ko S k x x) →
      set_insert_all O Ps fuel xs vs = set_insert_all O P fuel xs vs
  | [], _, _, _ => by simp only [set_insert_all]
  | v :: vs, xs, h, hvs => by
    have hv := hvs v (List.mem_cons_self ..)
    simp only [set_insert_all, set_insert_same hB hk hv h]
    split
    · next ys hys =>
      exact set_insert_all_same hB hk (set_insert_rel hv h hys)
        (fun y hy => hvs y (List.mem_cons_of_mem _ hy))
    · rfl
    · rfl

theorem set_insert_all_rel {Q : Program} {k : Kind} :
    ∀ {vs xs zs : List Value}, (∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) →
      (∀ x ∈ vs, Rel O P N K E T0 Ko S k x x) → set_insert_all O Q fuel xs vs = .Ok zs →
      ∀ z ∈ zs, Rel O P N K E T0 Ko S k z z
  | [], xs, zs, h, _, hi => by simp only [set_insert_all] at hi; cases hi; exact h
  | v :: vs, xs, zs, h, hvs, hi => by
    have hv := hvs v (List.mem_cons_self ..)
    simp only [set_insert_all] at hi
    split at hi
    · next ys hys =>
      exact set_insert_all_rel (set_insert_rel hv h hys)
        (fun y hy => hvs y (List.mem_cons_of_mem _ hy)) hi
    · cases hi
    · cases hi

theorem set_filter_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {k : Kind}
    (hk : setKind k = true) {ys : List Value} (hys : ∀ y ∈ ys, Rel O P N K E T0 Ko S k y y)
    (keep : Bool) :
    ∀ {xs : List Value}, (∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) →
      set_filter O Ps fuel xs ys keep = set_filter O P fuel xs ys keep
  | [], _ => by simp only [set_filter]
  | x :: xs, h => by
    simp only [set_filter, set_contains_same hB hk (h x (List.mem_cons_self ..)) hys,
      set_filter_same hB hk hys keep (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem set_filter_rel {Q : Program} {k : Kind} {ys : List Value} {keep : Bool} :
    ∀ {xs zs : List Value}, (∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) →
      set_filter O Q fuel xs ys keep = .Ok zs → ∀ z ∈ zs, Rel O P N K E T0 Ko S k z z
  | [], zs, _, hf => by simp only [set_filter] at hf; cases hf; simp
  | x :: xs, zs, h, hf => by
    simp only [set_filter] at hf
    split at hf
    · split at hf
      · next ws hws =>
        have ih := set_filter_rel (fun y hy => h y (List.mem_cons_of_mem _ hy)) hws
        split at hf
        · cases hf
          intro z hz
          cases List.mem_cons.1 hz with
          | inl e => subst e; exact h _ (List.mem_cons_self ..)
          | inr e => exact ih z e
        · cases hf; exact ih
      · cases hf
      · cases hf
    · cases hf
    · cases hf

theorem subset_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {k : Kind}
    (hk : setKind k = true) {ys : List Value} (hys : ∀ y ∈ ys, Rel O P N K E T0 Ko S k y y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, Rel O P N K E T0 Ko S k x x) →
      O.subset Ps fuel xs ys = O.subset P fuel xs ys
  | [], _ => by rw [hB.sound.subset, hB.sound.subset (P := P)]
  | x :: xs, h => by
    rw [hB.sound.subset, hB.sound.subset (P := P)]
    simp only [set_contains_same hB hk (h x (List.mem_cons_self ..)) hys,
      subset_same hB hk hys (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem map_get_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {kk : Kind}
    (hk : setKind kk = true) {key : Value} (hkey : Rel O P N K E T0 Ko S kk key key) (d : Value) :
    ∀ {xs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kk k k) →
      O.map_get Ps fuel xs key d = O.map_get P fuel xs key d
  | [], _ => by rw [hB.sound.map_get, hB.sound.map_get (P := P)]
  | .MapEntry x w :: xs, h => by
    rw [hB.sound.map_get, hB.sound.map_get (P := P)]
    simp only []
    rw [elem_value_eq hB hk (h x w List.mem_cons_self) hkey,
      map_get_same hB hk hkey d (fun k w' hm => h k w' (List.mem_cons_of_mem _ hm))]

theorem map_get_rel (hO : O.Sound) {Q : Program} {kv : Kind} {key d : Value}
    (hd : Rel O P N K E T0 Ko S kv d d) :
    ∀ {xs : List MapEntry} {w : Value},
      (∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kv w w) →
      O.map_get Q fuel xs key d = .Ok w → Rel O P N K E T0 Ko S kv w w
  | [], w, _, hg => by rw [hO.map_get] at hg; cases hg; exact hd
  | .MapEntry x v :: xs, w, h, hg => by
    rw [hO.map_get] at hg
    simp only [] at hg
    split at hg
    · split at hg
      · cases hg; exact h x _ List.mem_cons_self
      · exact map_get_rel hO hd (fun k w' hm => h k w' (List.mem_cons_of_mem _ hm)) hg
    · cases hg
    · cases hg

theorem map_remove_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {kk : Kind}
    (hk : setKind kk = true) {key : Value} (hkey : Rel O P N K E T0 Ko S kk key key) :
    ∀ {xs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kk k k) →
      map_remove O Ps fuel xs key = map_remove O P fuel xs key
  | [], _ => by simp only [map_remove]
  | .MapEntry x w :: xs, h => by
    simp only [map_remove]
    rw [elem_value_eq hB hk (h x w List.mem_cons_self) hkey,
      map_remove_same hB hk hkey (fun k w' hm => h k w' (List.mem_cons_of_mem _ hm))]

theorem map_remove_sub {Q : Program} {key : Value} :
    ∀ {xs ys : List MapEntry}, map_remove O Q fuel xs key = .Ok ys → ∀ e ∈ ys, e ∈ xs
  | [], ys, h => by simp only [map_remove] at h; cases h; simp
  | .MapEntry x w :: xs, ys, h => by
    simp only [map_remove] at h
    split at h
    · split at h
      · cases h; intro e he; exact List.mem_cons_of_mem _ he
      · split at h
        · next zs hzs =>
          cases h
          intro e he
          cases List.mem_cons.1 he with
          | inl e1 => subst e1; exact List.mem_cons_self
          | inr e1 => exact List.mem_cons_of_mem _ (map_remove_sub hzs e e1)
        · cases h
        · cases h
    · cases h
    · cases h

theorem map_put_sub {Q : Program} {key w : Value} {xs ys : List MapEntry}
    (h : map_put O Q fuel xs key w = .Ok ys) : ∀ e ∈ ys, e = .MapEntry key w ∨ e ∈ xs := by
  simp only [map_put] at h
  split at h
  · next zs hzs =>
    cases h
    intro e he
    cases List.mem_cons.1 he with
    | inl e1 => exact .inl e1
    | inr e1 => exact .inr (map_remove_sub hzs e e1)
  · cases h
  · cases h

theorem map_without_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {kk : Kind}
    (hk : setKind kk = true) {ks : List Value} (hks : ∀ x ∈ ks, Rel O P N K E T0 Ko S kk x x) :
    ∀ {xs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kk k k) →
      map_without O Ps fuel xs ks = map_without O P fuel xs ks
  | [], _ => by simp only [map_without]
  | .MapEntry x w :: xs, h => by
    simp only [map_without]
    rw [set_contains_same hB hk (h x w List.mem_cons_self) hks,
      map_without_same hB hk hks (fun k w' hm => h k w' (List.mem_cons_of_mem _ hm))]

theorem map_without_sub {Q : Program} {ks : List Value} :
    ∀ {xs ys : List MapEntry}, map_without O Q fuel xs ks = .Ok ys → ∀ e ∈ ys, e ∈ xs
  | [], ys, h => by simp only [map_without] at h; cases h; simp
  | .MapEntry x w :: xs, ys, h => by
    simp only [map_without] at h
    split at h
    · split at h
      · next zs hzs =>
        split at h
        · cases h; intro e he; exact List.mem_cons_of_mem _ (map_without_sub hzs e he)
        · cases h
          intro e he
          cases List.mem_cons.1 he with
          | inl e1 => rw [e1]; exact List.mem_cons_self
          | inr e1 => exact List.mem_cons_of_mem _ (map_without_sub hzs e e1)
      · cases h
      · cases h
    · cases h
    · cases h

theorem map_take_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {kk : Kind}
    (hk : setKind kk = true) {xs : List MapEntry}
    (hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kk k k) (d : Value) :
    ∀ {ks : List Value}, (∀ x ∈ ks, Rel O P N K E T0 Ko S kk x x) → ∀ {acc : List MapEntry},
      (∀ k w, MapEntry.MapEntry k w ∈ acc → Rel O P N K E T0 Ko S kk k k) →
      map_take O Ps fuel acc ks xs d = map_take O P fuel acc ks xs d
  | [], _, acc, _ => by simp only [map_take]
  | x :: ks, hks, acc, hacc => by
    simp only [map_take]
    have hx := hks x List.mem_cons_self
    rw [map_get_same hB hk hx d hxs]
    cases hg : O.map_get P fuel xs x d with
    | Ok w =>
      simp only [map_put]
      rw [map_remove_same hB hk hx hacc]
      cases hr : map_remove O P fuel acc x with
      | Ok zs =>
        simp only []
        refine map_take_same hB hk hxs d (fun y hy => hks y (List.mem_cons_of_mem _ hy)) ?_
        intro k w' hm
        cases List.mem_cons.1 hm with
        | inl e => cases e; exact hx
        | inr e => exact hacc k w' (map_remove_sub hr _ e)
      | Stuck => rfl
      | OutOfFuel => rfl
    | Stuck => rfl
    | OutOfFuel => rfl

theorem map_take_rel (hO : O.Sound) {Q : Program} {kk kv : Kind} {xs : List MapEntry} {d : Value}
    (hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kv w w)
    (hd : Rel O P N K E T0 Ko S kv d d) :
    ∀ {ks : List Value}, (∀ x ∈ ks, Rel O P N K E T0 Ko S kk x x) → ∀ {acc zs : List MapEntry},
      (∀ k w, MapEntry.MapEntry k w ∈ acc → Rel O P N K E T0 Ko S kk k k ∧
        Rel O P N K E T0 Ko S kv w w) →
      map_take O Q fuel acc ks xs d = .Ok zs →
      ∀ k w, MapEntry.MapEntry k w ∈ zs → Rel O P N K E T0 Ko S kk k k ∧
        Rel O P N K E T0 Ko S kv w w
  | [], _, acc, zs, hacc, h => by simp only [map_take] at h; cases h; exact hacc
  | x :: ks, hks, acc, zs, hacc, h => by
    simp only [map_take] at h
    split at h
    · next w hg =>
      split at h
      · next acc2 hp =>
        refine map_take_rel hO hxs hd (fun y hy => hks y (List.mem_cons_of_mem _ hy)) ?_ h
        intro k w' hm
        rcases map_put_sub hp _ hm with e | e
        · cases e; exact ⟨hks x List.mem_cons_self, map_get_rel hO hd hxs hg⟩
        · exact hacc k w' e
      · cases h
      · cases h
    · cases h
    · cases h


theorem same_entries_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {kk kv : Kind}
    (hk : setKind kk = true) (hv : setKind kv = true) {xs ys : List MapEntry} {d e : Value}
    (hxk : ∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kk k k)
    (hxw : ∀ k w, MapEntry.MapEntry k w ∈ xs → Rel O P N K E T0 Ko S kv w w)
    (hyk : ∀ k w, MapEntry.MapEntry k w ∈ ys → Rel O P N K E T0 Ko S kk k k)
    (hyw : ∀ k w, MapEntry.MapEntry k w ∈ ys → Rel O P N K E T0 Ko S kv w w)
    (hd : Rel O P N K E T0 Ko S kv d d) (he : Rel O P N K E T0 Ko S kv e e) :
    ∀ {ks : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks → Rel O P N K E T0 Ko S kk k k) →
      O.same_entries Ps fuel ks xs d ys e = O.same_entries P fuel ks xs d ys e
  | [], _ => by rw [hB.sound.same_entries, hB.sound.same_entries (P := P)]
  | .MapEntry k w :: ks, h => by
    have hkk := h k w List.mem_cons_self
    rw [hB.sound.same_entries, hB.sound.same_entries (P := P)]
    simp only []
    rw [map_get_same hB hk hkk d hxk, map_get_same hB hk hkk e hyk]
    cases ha : O.map_get P fuel xs k d with
    | Ok a =>
      cases hb : O.map_get P fuel ys k e with
      | Ok b =>
        simp only []
        rw [elem_value_eq hB hv (map_get_rel hB.sound hd hxw ha) (map_get_rel hB.sound he hyw hb),
          same_entries_same hB hk hv hxk hxw hyk hyw hd he
            (fun k' w' hm => h k' w' (List.mem_cons_of_mem _ hm))]
      | Stuck => rfl
      | OutOfFuel => rfl
    | Stuck => rfl
    | OutOfFuel => rfl

theorem closed_resolve (hO : O.Sound) {Te t : Ty} (hc : ClosedTy Te t) {tys tys' : List TypeBinding}
    (h1 : O.resolve_all tys [Te] = [T0]) (h2 : O.resolve_all tys' [Te] = [T0]) :
    O.resolve tys t = O.resolve tys' t := by
  rcases hc with rfl | rfl | rfl
  · simp only [hO.resolve_all, List.cons.injEq, and_true] at h1 h2
    rw [h1, h2]
  · rw [hO.resolve, hO.resolve]
  · rw [hO.resolve, hO.resolve]

/-- A proposition and what the encoder makes of it, captured in related environments, relate. -/
theorem rel_prop {Te : Ty} {Γ : Id → Option Kind} {u : Bool} {p p' : Expr} {env env' : Env}
    (he : Encodes N S Te Γ p p' .prop u) (hT : TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') :
    Rel O P N K E T0 Ko S .prop (.PropV p (capture env p)) (.PropV p' (capture env' p')) := by
  cases env with
  | Env tys vars =>
  cases env' with
  | Env tys' vars' =>
  simp only [capture]
  refine .prop p p' he hT (fun x k hx hf => ?_) (fun x k hx hf => ?_)
    (fun x k v v' hx hf hf' e1 e2 => ?_)
  · obtain ⟨v, _, e1, _, _⟩ := hΓ x k hx
    exact ⟨v, by rw [Inox.Canon.lookup_sort_trim hf]; exact e1⟩
  · obtain ⟨_, v', _, e2, _⟩ := hΓ x k hx
    exact ⟨v', by rw [Inox.Canon.lookup_sort_trim hf]; exact e2⟩
  · obtain ⟨w, w', g1, g2, hR⟩ := hΓ x k hx
    rw [Inox.Canon.lookup_sort_trim hf] at e1
    rw [Inox.Canon.lookup_sort_trim hf'] at e2
    simp only [env_vars] at g1 g2
    rw [g1] at e1
    rw [g2] at e2
    cases e1
    cases e2
    exact hR

/-- Values that relate are equal in the encoded program when they are in the input, which
compares no functions unless `S.extEq`, and then values of kinds without functions: with enough
fuel, and with that of the input for values of kinds without bags, which the encoded program
compares by calling their equality. -/
theorem rel_value_eq (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {A : Id → Bool}
    (hS : S.extEq = true → S.fo A) {B : Id → Bool} (hN : S.nb B) :
    ∀ {k : Kind} {a a' : Value}, Rel O P N K E T0 Ko S k a a' →
      S.extEq = false ∨ foKind A k = true → ∀ {b b' : Value}, Rel O P N K E T0 Ko S k b b' →
        ∀ {r : Bool}, O.value_eq Ps fuel a b = .Ok r →
          ∃ m : Int, (nbKind B k = true → m ≤ fuel) ∧
            ∀ f, m ≤ f → O.value_eq P f a' b' = .Ok r := by
  have same : ∀ {k : Kind} {a' b' : Value} {r : Bool}, O.value_eq P fuel a' b' = .Ok r →
      ∃ m : Int, (nbKind B k = true → m ≤ fuel) ∧
        ∀ f, m ≤ f → O.value_eq P f a' b' = .Ok r := fun h =>
    ⟨fuel, fun _ => Int.le_refl _, fun f hf =>
      (Inox.Bridge.value_eq_mono_all hB.sound hf _ _).ok h⟩
  intro k a a' h
  induction h with
  | closure _ _ _ _ _ _ _ =>
    intro hfo b b' _ r he
    rcases hfo with hx | hk
    · obtain ⟨fns, cs, ss, is, ft, hP⟩ := hB.noFunEq hx
      subst hP
      rw [hB.sound.value_eq] at he
      cases he
    · simp [foKind] at hk
  | prop =>
    intro hfo b b' _ r he
    rw [hB.sound.value_eq] at he
    cases he
  | prim v hv =>
    intro hfo b b' hb r he
    cases hb with
    | prim _ hw =>
      refine same ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
      cases v <;> simp_all [IsPrim]
  | set t xs hk hxs _ =>
    intro hfo b b' hb r he
    cases hb with
    | set u ys _ hys =>
      refine same ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
      simp only [subset_same hB hk hys hxs, subset_same hB hk hxs hys]
  | map kt vt xs d hk hv hks hws hd _ _ _ =>
    intro hfo b b' hb r he
    cases hb with
    | map kt2 vt2 ys e _ _ hks2 hws2 he2 =>
      refine same ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
      simp only [elem_value_eq hB hv hd he2,
        same_entries_same hB hk hv hks hws hks2 hws2 hd he2 hks,
        same_entries_same hB hk hv hks hws hks2 hws2 hd he2 hks2]
  | elem v hv =>
    intro hfo b b' hb r he
    cases hb with
    | elem _ hw => exact same (by rw [← he, hB.keyS.eq _ _ _ hv hw, hB.key.eq _ _ _ hv hw])
  | other a v hv =>
    intro hfo b b' hb r he
    cases hb with
    | other _ _ hw => exact same (by rw [← he, hB.keyOS.eq _ _ _ hv hw, hB.keyO.eq _ _ _ hv hw])
  | int n =>
    intro hfo b b' hb r he
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bool n =>
    intro hfo b b' hb r he
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bag t xs c args hxs henc hc =>
    intro hfo b b' hb r he
    cases hb with
    | bag u ys c2 args2 hys henc2 hc2 =>
      rw [bag_value_eq hB.sound hB.keyS hxs hys] at he
      cases he
      obtain ⟨_, m, hm⟩ := enc_equal hB.sound hB.names hB.bags hB.equals hB.h12 hB.key
        (tps := [T0]) hxs hys henc henc2
      refine ⟨m, fun hk => by simp [nbKind] at hk, fun f hf => ?_⟩
      rw [hB.sound.value_eq]
      simp only [sort_equality_bag hB.wrap, Inox.FMono.fcall_sound (hm f hf)]
  | tupleNil =>
    intro hfo b b' hb r he
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq, hB.sound.values_eq]
  | tupleCons h hr ih ihr =>
    intro hfo b b' hb r he
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      rw [hB.sound.value_eq] at he
      simp only [] at he
      rw [hB.sound.values_eq] at he
      simp only [] at he
      split at he
      · next sm h1 =>
        obtain ⟨m1, bd1, e1⟩ := ih (hfo.imp id fun h => by
          simp only [foKind, foKinds, Bool.and_eq_true] at h; exact h.1) h2 h1
        split at he
        · next hs =>
          obtain ⟨m2, bd2, e2⟩ := @ihr (hfo.imp id fun h => by
            simp only [foKind, foKinds, Bool.and_eq_true] at h; simpa [foKind] using h.2) _ _ hr2
            r (by rw [hB.sound.value_eq]; exact he)
          refine ⟨max m1 m2, fun hk => ?_, fun f hf => ?_⟩
          · simp only [nbKind, nbKinds, Bool.and_eq_true] at hk
            have := bd1 hk.1
            have := bd2 (by simpa [nbKind] using hk.2)
            omega
          · have e2' := e2 f (by omega)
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
          · rw [hB.sound.value_eq (P := P)]
            simp only []
            rw [hB.sound.values_eq (P := P)]
            simp only [e1 f hf]
            rw [dite_eq_right_of_eq_false (eq_false hs)]
      · cases he
      · cases he
  | @adt c s fs tps vs vs' h hr ih =>
    intro hfo b b' hb r he
    cases hb with
    | @adt d _ fs2 _ ws ws' h2 hr2 =>
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.ctorS _ _ _ h)] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        have hk' : S.extEq = false ∨ foKind A (.tuple (fs.map Prod.snd)) = true := by
          cases hx : S.extEq
          · exact .inl rfl
          · refine .inr ?_
            have hs : A s = true := by
              rcases hfo with h' | h'
              · rw [hx] at h'; cases h'
              · simpa [foKind] using h'
            simpa [foKind] using hS hx _ _ _ h hs
        obtain ⟨m, bd, em⟩ := @ih hk' _ _ hr2 r (by rw [hB.sound.value_eq]; exact he)
        refine ⟨m, fun hk => bd (by simpa [nbKind] using hN _ _ _ h (by simpa [nbKind] using hk)),
          fun f hf => ?_⟩
        have e := em f hf
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.ctor _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he
        refine same ?_
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.ctor _ _ _ h), hcd, dite_false]
  | @app c s fs ks tps tps' vs vs' h hr _ _ ih =>
    intro hfo b b' hb r he
    cases hb with
    | @app d _ fs2 _ _ _ ws ws' h2 hr2 =>
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.pctorS _ _ _ h)] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        have hk' : S.extEq = false := by
          rcases hfo with h' | h'
          · exact h'
          · simp [foKind] at h'
        obtain ⟨m, _, em⟩ := @ih (.inl hk') _ _ hr2 r (by rw [hB.sound.value_eq]; exact he)
        refine ⟨m, fun hk => by simp [nbKind] at hk, fun f hf => ?_⟩
        have e := em f hf
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.pctor _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he
        refine same ?_
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.pctor _ _ _ h), hcd, dite_false]

theorem rel_tuple_inv {k : Kind} {v v' : Value} {ks : List Kind}
    (h : Rel O P N K E T0 Ko S k v v') (hk : k = .tuple ks) :
    ∃ vs vs', v = .TupleV vs ∧ v' = .TupleV vs' := by
  cases h <;> first | exact ⟨_, _, rfl, rfl⟩ | cases hk

theorem rel_nth : ∀ {vs vs' : List Value} {ks : List Kind},
    Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {i : Int} {v : Value}, nth vs i = .Ok v →
      ∃ v' k, nthKind ks i = some k ∧ nth vs' i = .Ok v' ∧ Rel O P N K E T0 Ko S k v v'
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
    Rel O P N K E T0 Ko S (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV vs') →
    ∀ {sel : Id} {v : Value}, select_field ps vs sel = .Ok v →
      ∃ v' k, fieldKind fs sel = some k ∧ select_field ps' vs' sel = .Ok v' ∧
        Rel O P N K E T0 Ko S k v v'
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
    Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {bs : List Binding}, bind_all params vs = .Ok bs →
      ∃ bs', bind_all params vs' = .Ok bs' ∧
        ∀ x k, (params.zip ks).lookup x = some k → ∃ v v', lookup_var bs x = .Ok v ∧
          lookup_var bs' x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v'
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
    Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    ∀ {bs : List Binding}, bind_all params vs = .Ok bs →
      ∃ bs', bind_all params vs' = .Ok bs' ∧
        (∀ x k, (params.zip ks).lookup x = some k →
          ∃ v v', lookup_var (append_env bs vars) x = .Ok v ∧
            lookup_var (append_env bs' vars') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') ∧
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
    Rel O P N K E T0 Ko S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs') →
    (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok →
    (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok →
    ∀ x k, Γ0.lookup x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
      lookup_var vars' x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v'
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
      Rel O P N K E T0 Ko S p.2 v v') →
    ∃ vs vs', Rel O P N K E T0 Ko S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs') ∧
      (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok ∧
      (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok
  | [], _ => ⟨[], [], .tupleNil, rfl, rfl⟩
  | p :: Γ0, h => by
    obtain ⟨v, v', h1, h2, hR⟩ := h p (by simp)
    obtain ⟨vs, vs', hr, e1, e2⟩ := rel_capture Γ0 (fun q hq => h q (by simp [hq]))
    exact ⟨v :: vs, v' :: vs', .tupleCons hR hr, by simp [h1, e1], by simp [h2, e2]⟩

end Values


/-- The functions of the encoded program are what the encoder makes of those of the input, and
so are the interpretations of its uninterpreted functions. -/
def Funs (O : Oracle) (Ps P : Program) (N : Names) (T0 : Ty) (S : Sig) : Prop :=
  (∀ f tparams Tf ks k, S.funs f = some (tparams, Tf, ks, k) →
    ∃ params body body', FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
      Encodes N S Tf (fun x => (params.zip ks).lookup x) body body' k (S.flat f) ∧
      (tparams = [] → O.resolve_all [] [Tf] = [T0])) ∧
  (∀ f p ks k, S.unint f = some (p, ks, k) →
    ∃ params body body' Tu, InterpIn f (if p then [T0] else []) params body Ps ∧
      InterpIn f (if p then [T0] else []) params body' P ∧
      Encodes N S Tu (fun x => (params.zip ks).lookup x) body body' k (S.flat f) ∧
      O.resolve_all [] [Tu] = [T0]) ∧
  (∀ f tps Tf ks k, S.funsAt f tps = some (Tf, ks, k) →
    ∃ tparams params body body', FunIn f tparams params body Ps ∧
      FunIn f tparams params body' P ∧
      Encodes N S Tf (fun x => (params.zip ks).lookup x) body body' k false ∧
      ∀ tys, O.resolve_all (bind_types tparams tps tys) [Tf] = [T0]) ∧
  Inox.CallPred.Same S.calls Ps P

section Evaluation
variable {A : Asm} {O : Oracle} {Ps P : Program} {N : Names} {K : Value → Prop}
  {E : Value → Value → Bool}
  {T0 : Ty} {Ko : Value → Prop} {S : Sig} {inv bi eq b1 b2 : Id}

/-- A type that resolves to a simple type is its own encoding, and doesn't use the datatype of
the encoder. -/
theorem teOk_of_simple (hO : O.Sound) {N : Names} {Te T0 : Ty} {tenv : List TypeBinding}
    (hs : SimpleTy T0) (h : O.resolve_all tenv [Te] = [T0]) : encTy N Te = Te ∧ noBag N Te = true := by
  rw [hO.resolve_all] at h
  simp only [List.cons.injEq] at h
  replace h := h.1
  cases Te <;> rw [hO.resolve] at h <;> simp only [encTy, noBag] <;> simp <;>
    (subst h; simp [SimpleTy] at hs)

/-- Types that are all the type of the elements resolve alike where it does. -/
theorem resolve_all_te (hO : O.Sound) {Te T0 : Ty} {tenv : List TypeBinding}
    (h : O.resolve_all tenv [Te] = [T0]) :
    ∀ tps : List Ty, (∀ t ∈ tps, t = Te) → O.resolve_all tenv tps = tps.map fun _ => T0 := by
  have h1 : O.resolve tenv Te = T0 := by
    rw [hO.resolve_all] at h
    simp only [List.cons.injEq] at h
    exact h.1
  intro tps htps
  induction tps with
  | nil => rw [hO.resolve_all]; rfl
  | cons t ts ih =>
    rw [hO.resolve_all]
    simp only [List.map_cons]
    rw [htps t (by simp), h1]
    have := ih fun u hu => htps u (by simp [hu])
    rw [← this]

/-- Values of a flat kind relate only to themselves. -/
theorem rel_flat {k : Kind} {v v' : Value} (h : Rel O P N K E T0 Ko S k v v') :
    FlatKind S k → v = v' := by
  induction h with
  | int | bool | prim | tupleNil => intro _; rfl
  | tupleCons _ _ ih ihr =>
    intro hf
    cases hf with
    | tuple hks =>
      have h1 := ih (hks _ (by simp))
      have h2 := ihr (.tuple fun k hk => hks k (by simp [hk]))
      cases h2
      rw [h1]
  | adt hc _ ih =>
    intro hf
    cases hf with
    | adt hfs =>
      have h2 := ih (.tuple fun k hk => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
        exact hfs _ _ hc p hp)
      cases h2
      rfl
  | _ => intro hf; cases hf

theorem rel_bagKind (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok) {k : Kind}
    (hk : BagKind S.elemKind k) {v v' : Value} (h : Rel O P N K E T0 Ko S k v v') :
    v = v' ∧ K v := by
  rcases hk with rfl | ⟨rfl, hκ⟩ | ⟨s, rfl, hκ⟩
  · cases h with
    | elem _ hv => exact ⟨rfl, hv⟩
  · cases h with
    | int n =>
      have h0 := hB.ints hκ
      subst h0
      exact ⟨rfl, (hB.elemsS _).1 (by (rw [hB.sound.has_type] <;> first | ewf | rfl))⟩
  · have e := rel_flat h (hSo.2.2.2 s hκ)
    subst e
    exact ⟨rfl, hB.sortK s hκ v h⟩

theorem real_prim {n d : Int} {v : Value} (h : real n d = .Ok v) : IsPrim v = true := by
  unfold real at h
  split at h
  · cases h
  · cases h; rfl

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

theorem arith_div_prim {a b v : Value} (h : arith_div a b = .Ok v) : IsPrim v = true := by
  unfold arith_div at h
  simp only [] at h
  repeat' split at h
  all_goals first
    | exact real_prim h
    | (cases h; simp [bv, IsPrim])
    | cases h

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

theorem construct_ctor {Q : Program} {c s : Id} {fs : List (Id × Kind)} (h : CtorIn c s fs Q)
    (fuel : Int) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstructA A noGraph O Q fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc, _, hs⟩ := h
  rw [fconstructA]
  simp only [hc, hs]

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

theorem sel_eval {Q : Program} {c s : Id} {fs : List (Id × Kind)} (h : CtorIn c s fs Q)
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
  have h : lookup_interpretation is f tps0 = .Ok (.Interpretation f tps0 params body) := h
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
  have h : lookup_interpretation is f tps0 = .Ok (.Interpretation f tps0 params body) := h
  rw [fevalA, hvs]
  simp only []
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hr, h, hbs]

theorem resolve_bind (hO : O.Sound) (A : Id) (Te : Ty) (tenv : List TypeBinding) :
    O.resolve_all (bind_types [A] [Te] tenv) [.TypeParameter A] = O.resolve_all tenv [Te] := by
  simp only [hO.resolve_all]
  rw [hO.resolve (bind_types [A] [Te] tenv) (.TypeParameter A)]
  simp [bind_types, lookup_type]

theorem has_type_simple_wf (hO : O.Sound) (Q : Program) {T0 : Ty} (hs : SimpleTy T0)
    (v : Value) : ∀ (tenv : List TypeBinding) (vars : List Binding) (T : Ty),
      O.resolve tenv T = T0 → O.WF (.has_type Q (.Env tenv vars) v T)
  | tenv, vars, T, h => by
    rw [hO.resolve] at h
    cases T <;> simp only [] at h
    case TypeParameter x =>
      cases hl : lookup_type tenv x with
      | none =>
        have hl' : lookup_type (env_types (.Env tenv vars)) x = none := hl
        exact Oracle.WF.intro fun qa hqa => by
          rw [Oracle.rhsWith_tparam_none _ hl', Oracle.rhsWith_tparam_none _ hl']
      | some b =>
        cases b with
        | TypeBinding y u uenv =>
        rw [hl] at h
        have := lookup_type_size hl
        obtain ⟨β, d⟩ := has_type_simple_wf hO Q hs v uenv [] u h
        exact ⟨β, Oracle.Det.tparam (env := .Env tenv vars) hl d⟩
    all_goals first
      | (subst h; simp [SimpleTy] at hs; done)
      | wf_leaf
termination_by tenv => sizeOf tenv

/-- Values of a simple type have it in an environment whatever the environment, when the type
resolves to it there. -/
theorem has_type_simple (hO : O.Sound) (Q : Program) {T0 : Ty} (hs : SimpleTy T0) (v : Value) :
    ∀ (tenv : List TypeBinding) (vars : List Binding) (T : Ty), O.resolve tenv T = T0 →
      O.has_type Q (.Env tenv vars) v T = O.has_type Q (.Env [] []) v T0
  | tenv, vars, T, h => by
    have hw := has_type_simple_wf hO Q hs v tenv vars T h
    rw [hO.resolve] at h
    cases T <;> simp only [] at h
    case TypeParameter x =>
      cases hl : lookup_type tenv x with
      | none =>
        rw [hl] at h
        subst h
        rw [hO.has_type _ _ _ _ hw, hO.has_type _ _ _ _ (by wf_leaf)]
        simp [env_types, hl, lookup_type]
      | some b =>
        cases b with
        | TypeBinding y u uenv =>
        rw [hl] at h
        have := lookup_type_size hl
        rw [hO.has_type _ _ _ _ hw]
        simp only [env_types, hl]
        exact has_type_simple hO Q hs v uenv [] u h
    all_goals first
      | (subst h; simp [SimpleTy] at hs; done)
      | (subst h; (rw [hO.has_type, hO.has_type] <;> ewf))
termination_by tenv => sizeOf tenv

/-- The values of the type of elements in the encoded program are the elements. -/
theorem elems_typed (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (v : Value) :
    O.has_type P (.Env [] []) v T0 = true ↔ K v := by
  have h := hB.elems [] [v]
  (rw [hB.sound.params_have_types] at h <;> try ewf)
  simp only [Bool.and_eq_true] at h
  (rw [hB.sound.params_have_types, hB.sound.has_type] at h <;> try ewf)
  simpa [env_types, bind_types, lookup_type, env_bind] using h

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

theorem flat_setKind {κ : Kind} : ∀ {t : Ty}, FlatTy t → setKind (pureKind κ t) = true
  | _, .int => rfl
  | _, .bool => rfl
  | _, .prim h => by cases h <;> rfl
  | .RefinementType _ _ _, .refine h => by simpa [pureKind] using flat_setKind (κ := κ) h

theorem invCalls (hSo : S.Ok) {Q : Program} (hQ : SortsIn S.sorts S.invs Q) :
    Inox.CallPred.InvCalls S.sorts S.calls Q := by
  intro s tps ctors hs f hf
  rw [sortInv_of hQ hs] at hf
  exact hSo.2.2.1 s f hf

/-- Values of types of `PureTy` relate to themselves. -/
theorem rel_pure (hO : O.Sound) (hSo : S.Ok) {Q : Program} (hQ : SortsIn S.sorts S.invs Q)
    (hR : PredWF O S.sorts (Inox.CallPred.Pred S.calls) Q) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv : List TypeBinding} (vars : List Binding),
        PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B T →
        Cond S.sorts S.ok (Inox.CallPred.Pred S.calls) n B tenv tenv → O.has_type Q (.Env tenv vars) v T = true →
          Rel O P N K E T0 Ko S (pureKind S.elemKind T) v v := by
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
      (cases v <;> simp at h) <;> exact .prim _ rfl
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
      obtain ⟨fs, hlc, _, hps, -⟩ := (has_type_adt hO hQ hs tenv vars c vtps vs args (by pwf)).1 hty
      have hc := hSo.2.1 s tps ctors hs c fs (mem_of_lookup' hlc)
      have hC2 := cond_bind (tenv := tenv) (tenv' := tenv) ha hok hl hC
      have hfs := hSo.1 s tps ctors hs c fs (mem_of_lookup' hlc)
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      simp only [pureKind]
      refine .adt hc ?_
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
  | @map kt0 t hk0 hkf ht hf ihk ih =>
    intro hC hty
    cases v
    case MapV kt vt xs d =>
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [Bool.and_eq_true] at hty
      obtain ⟨_, hdt, hmt, _⟩ := hty
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have hent := map_has_type_mem hO (by pwf) hmt
      simp only [pureKind]
      exact .map kt vt xs d (flat_setKind hkf) (flat_setKind hf)
        (fun k w hm => ihs (sizeOf k) (hsz.2 k w hm).1 k (Nat.le_refl _) n vars hk0 hC
          (hent k w hm).1)
        (fun k w hm => ihs (sizeOf w) (hsz.2 k w hm).2 w (Nat.le_refl _) n vars ht hC
          (hent k w hm).2)
        (ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars ht hC hdt)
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
              Rel O P N K E T0 Ko S (pureKind S.elemKind t) w w ∧ Good (DCtor S.sorts) w := by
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
                Rel O P N K E T0 Ko S (.tuple (pureKindsP S.elemKind qs ++ [pureKind S.elemKind u]))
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
      have hsz : ∀ w ∈ xs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega
      simp only [pureKind]
      refine .set base xs (flat_setKind hf) fun x hx => ?_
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

/-- The typing of the parameters of a quantifier is well-founded. -/
theorem params_ok_wf (hO : O.Sound) {Q : Program} (hQ : SortsIn S.sorts S.invs Q)
    (hW : SortsWF S.sorts S.ok (Inox.CallPred.Pred S.calls))
    (hD : Inox.CallPred.Defines S.calls Q) (hI : Inox.CallPred.InvCalls S.sorts S.calls Q)
    {Te T0 : Ty} (hs : SimpleTy T0) :
    ∀ {ps : List Param} {ks : List Kind}, ParamsOk S Te ps ks →
      ∀ (tys : List TypeBinding) (vars : List Binding), O.resolve_all tys [Te] = [T0] →
        ∀ vs, O.WF (.params_have_types Q (.Env tys vars) vs ps) := by
  intro ps ks h
  induction h with
  | nil => intro _ _ _ vs; cases vs <;> wf_leaf
  | @cons x t ps k ks hk hr ih =>
    intro tys vars hT vs
    cases vs with
    | nil => wf_leaf
    | cons v rest =>
      have hw : O.WF (.has_type Q (.Env tys vars) v t) := by
        cases hk with
        | @elem a h =>
          subst h
          exact has_type_simple_wf hO Q hs v tys vars _ (by
            simp only [hO.resolve_all, List.cons.injEq] at hT
            exact hT.1)
        | pure h =>
          exact pure_wf hO hQ hW (Inox.CallPred.pred_wf hD hI) (n := 0) (tenv' := tys) vars h
            (by simp [Cond]) v
      exact wf_params_cons (hO.det_answer hw) fun _ => ih tys _ hT rest

/-- The parameters of a quantifier are typed alike in both programs, and their values relate to
themselves. -/
theorem params_same (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Ty} :
    ∀ {ps : List Param} {ks : List Kind}, ParamsOk S Te ps ks →
      ∀ (tys tys' : List TypeBinding) (vars vars' : List Binding),
        O.resolve_all tys [Te] = [T0] → O.resolve_all tys' [Te] = [T0] → ∀ vs,
          O.params_have_types Ps (.Env tys vars) vs ps =
              O.params_have_types P (.Env tys' vars') vs ps ∧
            (O.params_have_types Ps (.Env tys vars) vs ps = true →
              Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs)) := by
  have hO := hB.sound
  intro ps ks h
  induction h with
  | nil =>
    intro tys tys' vars vars' _ _ vs
    cases vs with
    | nil =>
      (rw [hO.params_have_types, hO.params_have_types] <;> try ewf)
      exact ⟨rfl, fun _ => .tupleNil⟩
    | cons _ _ =>
      (rw [hO.params_have_types, hO.params_have_types] <;> try ewf)
      simp
  | @cons x t ps k ks hk hr ih =>
    intro tys tys' vars vars' hT hT' vs
    cases vs with
    | nil =>
      (rw [hO.params_have_types, hO.params_have_types] <;> try ewf)
      simp
    | cons v rest =>
      have hw1 := params_ok_wf hO hB.sortsS hSo.1 hC.1 (invCalls hSo hB.sortsS) hB.simple (.cons (x := x) hk hr) tys vars hT
        (v :: rest)
      have hw2 := params_ok_wf hO hB.sortsP hSo.1 hC.2 (invCalls hSo hB.sortsP) hB.simple (.cons (x := x) hk hr) tys' vars' hT'
        (v :: rest)
      (rw [hO.params_have_types, hO.params_have_types] <;> try ewf)
      simp only [env_bind]
      obtain ⟨e2, r2⟩ := ih tys tys' (.Binding x v :: vars) (.Binding x v :: vars') hT hT' rest
      have h1 : O.has_type Ps (.Env tys vars) v t = O.has_type P (.Env tys' vars') v t ∧
          (O.has_type Ps (.Env tys vars) v t = true → Rel O P N K E T0 Ko S k v v) := by
        cases hk with
        | @elem a h =>
          subst h
          have g1 : O.resolve tys (.TypeParameter a) = T0 := by
            simp only [hO.resolve_all, List.cons.injEq] at hT
            exact hT.1
          have g2 : O.resolve tys' (.TypeParameter a) = T0 := by
            simp only [hO.resolve_all, List.cons.injEq] at hT'
            exact hT'.1
          rw [has_type_simple hO Ps hB.simple v tys vars _ g1,
            has_type_simple hO P hB.simple v tys' vars' _ g2]
          exact ⟨Bool.eq_iff_iff.2 ((hB.elemsS v).trans (elems_typed hB v).symm),
            fun h => .elem v ((hB.elemsS v).1 h)⟩
        | pure h =>
          exact ⟨has_type_same hO hB.sortsS hB.sortsP hSo.1
              (Inox.CallPred.pred_wf hC.1 (invCalls hSo hB.sortsS))
              (Inox.CallPred.pred_wf hC.2 (invCalls hSo hB.sortsP))
              (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v) v
              (Nat.le_refl _) 0
              vars vars' h (by simp [Cond]),
            fun hty => rel_pure hO hSo hB.sortsS
              (Inox.CallPred.pred_wf hC.1 (invCalls hSo hB.sortsS)) (sizeOf v) v
              (Nat.le_refl _) 0 vars h
              (by simp [Cond]) hty⟩
      refine ⟨by rw [h1.1, e2], fun h => ?_⟩
      simp only [Bool.and_eq_true] at h
      exact .tupleCons (h1.2 h.1) (r2 h.2)

theorem param_ids_length : ∀ (ps : List Param), (param_ids ps).length = ps.length
  | [] => by simp [param_ids]
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length ps]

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

/-- A value of a simple type, and a literal of it. -/
def valOf : Ty → Value
  | .BooleanType => .BoolV true
  | _ => .IntV 0

def litOf : Ty → Expr
  | .BooleanType => .BooleanLiteral true
  | _ => .IntegerLiteral 0

theorem valOf_typed (hO : O.Sound) (Q : Program) {T0 : Ty} (hs : SimpleTy T0) :
    O.has_type Q (.Env [] []) (valOf T0) T0 = true := by
  cases T0 <;> simp [SimpleTy] at hs <;> (rw [hO.has_type] <;> try ewf) <;> simp [valOf, env_types, lookup_type]

theorem litOf_eval (Q : Program) (fuel : Int) (env : Env) (T : Ty) :
    eval O Q true fuel env (litOf T) = .Ok (valOf T) := by
  cases T <;> simp [litOf, valOf, eval]

theorem litOf_eval_with (qa : Question → Bool) (Q : Program) (fuel : Int) (env : Env) (T : Ty) :
    eval_with O qa Q true fuel env (litOf T) = .Ok (valOf T) := by
  cases T <;> simp [litOf, valOf, eval_with]

theorem param_types_map : ∀ (ts : List Ty), param_types (ts.map (Param.Param "_")) = ts
  | [] => by simp [param_types]
  | t :: ts => by simp [param_types, param_types_map ts]

/-- A type that the type arguments make simple has no refinements to erase. -/
theorem erase_of_simple (hO : O.Sound) {T0 : Ty} (hs : SimpleTy T0) :
    ∀ (tenv : List TypeBinding) (T : Ty), O.resolve tenv T = T0 → erase T = T
  | tenv, T, h => by
    rw [hO.resolve] at h
    cases T <;> simp only [] at h <;>
      first | rfl | (simp [erase]; done) | (subst h; simp [SimpleTy] at hs)

open Classical in
/-- Types of `Inhab` have values in any program, of a determined typing. -/
theorem inhab_det (hO : O.Sound) {Te T0 : Ty} (hs : SimpleTy T0) {t : Ty} (h : Inhab Te t)
    (Q : Program) (tys : List TypeBinding) (vars : List Binding) (hT : O.resolve tys Te = T0) :
    ∃ v, O.Det (.has_type Q (.Env tys vars) v t) true := by
  have hel : ∀ Q, O.Det (.has_type Q (.Env tys vars) (valOf T0) Te) true := fun Q =>
    hO.det_true (has_type_simple_wf hO Q hs _ tys vars _ hT)
      (by rw [Oracle.answer, has_type_simple hO Q hs _ tys vars _ hT]; exact valOf_typed hO Q hs)
  cases h with
  | int => exact ⟨.IntV 0, Oracle.Det.leaf fun _ _ => rfl⟩
  | bool => exact ⟨.BoolV true, Oracle.Det.leaf fun _ _ => rfl⟩
  | @elem a h => subst h; exact ⟨valOf T0, hel Q⟩

/-- Types of `Inhab` have values in any program. -/
theorem inhab_typed (hO : O.Sound) {Te T0 : Ty} (hs : SimpleTy T0) {t : Ty} (h : Inhab Te t)
    (Q : Program) (tys : List TypeBinding) (vars : List Binding) (hT : O.resolve tys Te = T0) :
    ∃ v, O.has_type Q (.Env tys vars) v t = true :=
  let ⟨v, hv⟩ := inhab_det hO hs h Q tys vars hT; ⟨v, hO.det hv⟩

theorem params_inhab_det (hO : O.Sound) {Te T0 : Ty} (hs : SimpleTy T0) (Q : Program)
    (tys : List TypeBinding) (hT : O.resolve tys Te = T0) :
    ∀ (ps : List Param), (∀ p ∈ ps, Inhab Te (paramTy p)) → ∀ (vars : List Binding),
      ∃ vs, O.Det (.params_have_types Q (.Env tys vars) vs ps) true
  | [], _, vars => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | .Param x t :: ps, h, vars => by
    obtain ⟨v, hv⟩ := inhab_det hO hs (by simpa [paramTy] using h (.Param x t) (by simp)) Q tys
      vars hT
    obtain ⟨vs, hvs⟩ := params_inhab_det hO hs Q tys hT ps (fun p hp => h p (by simp [hp]))
      (.Binding x v :: vars)
    refine ⟨v :: vs, Oracle.Det.step fun qa hqa => ?_⟩
    simp only [Oracle.rhsWith, env_bind, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]

theorem params_inhab (hO : O.Sound) {Te T0 : Ty} (hs : SimpleTy T0) (Q : Program)
    (tys : List TypeBinding) (hT : O.resolve tys Te = T0) (ps : List Param)
    (h : ∀ p ∈ ps, Inhab Te (paramTy p)) (vars : List Binding) :
    ∃ vs, O.params_have_types Q (.Env tys vars) vs ps = true :=
  let ⟨vs, hvs⟩ := params_inhab_det hO hs Q tys hT ps h vars; ⟨vs, hO.det hvs⟩

/-- The bound on the fuel of an encoding without operations of bags, from those of its parts. -/
local macro "bnd" hu:ident : tactic => `(tactic| first
  | exact absurd $hu (by decide)
  | (subst $hu; (try simp only [eq_self_iff_true, true_implies, forall_const] at *); omega))

theorem inhab_wf (hO : O.Sound) (Q : Program) {Te T0 : Ty} (hs : SimpleTy T0) {t : Ty}
    (h : Inhab Te t) (hn : ∀ ts u, t ≠ .FunctionType ts u) (tys : List TypeBinding)
    (vars : List Binding) (hT : O.resolve tys Te = T0) (v : Value) :
    O.WF (.has_type Q (.Env tys vars) v t) := by
  cases h with
  | int => wf_leaf
  | bool => wf_leaf
  | @elem a h => subst h; exact has_type_simple_wf hO Q hs v tys vars _ hT

theorem params_inhab_wf (hO : O.Sound) (Q : Program) {Te T0 : Ty} (hs : SimpleTy T0)
    (tys : List TypeBinding) (hT : O.resolve tys Te = T0) :
    ∀ (ps : List Param), (∀ p ∈ ps, Inhab Te (paramTy p)) → ¬ HasFn ps →
      ∀ (vars : List Binding) (vs : List Value), O.WF (.params_have_types Q (.Env tys vars) vs ps)
  | [], _, _, vars, vs => by cases vs <;> wf_leaf
  | .Param x t :: ps, h, hn, vars, vs => by
    cases vs with
    | nil => wf_leaf
    | cons v rest =>
      have hw := inhab_wf hO Q hs (by simpa [paramTy] using h (.Param x t) (by simp))
        (fun ts u e => hn ⟨.Param x t, by simp, ts, u, by simpa [paramTy] using e⟩) tys vars hT v
      exact wf_params_cons (hO.det_answer hw) fun _ =>
        params_inhab_wf hO Q hs tys hT ps (fun p hp => h p (by simp [hp]))
          (fun ⟨p, hp, r⟩ => hn ⟨p, by simp [hp], r⟩) _ rest

/-- The operand of a bag evaluates to the tree of the bag. -/
theorem operand_eval {O : Oracle} {Q : Program} {N : Names} {eq : Id} (hW : HasWrap N eq Q)
    {fuel : Int} {env : Env} :
    ∀ {e t : Expr}, IsOperand N e t → ∀ {tps : List Ty} {tv : Value},
      feval noGraph O Q fuel env e = .Ok (.ADTV N.wrap tps [tv]) →
      feval noGraph O Q fuel env t = .Ok tv := by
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
        Rel O P N K E T0 Ko S ka v v' ∧
        ∀ fuel' : Int, m ≤ fuel' → feval noGraph O P fuel' env' a' = .Ok v')
    (h2 : Inox.FMono.propForm a = true → ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool),
      ftruthA A noGraph O Ps fuel env a = .Ok r →
        ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
          ∀ f : Int, m ≤ f → ftruth noGraph O P f env' a' = .Ok r) :
    ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A noGraph O Ps fuel env a = .Ok r →
      ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
        ∀ f : Int, m ≤ f → ftruth noGraph O P f env' a' = .Ok r := by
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

open Classical in
/-- Values that relate at the kinds of the operators on primitive values are equal. -/
theorem rel_primKind {k : Inox.Prim.PrimK} {v v' : Value}
    (h : Rel O P N K E T0 Ko S (primKind k) v v') : v' = v := by
  cases k <;> simp only [primKind] at h <;> cases h <;> rfl

theorem rel_primKinds : ∀ {ks : List Inox.Prim.PrimK} {vs vs' : List Value},
    Rel O P N K E T0 Ko S (.tuple (ks.map primKind)) (.TupleV vs) (.TupleV vs') → vs' = vs
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by
    cases h with
    | tupleCons h hr => rw [rel_primKind h, rel_primKinds hr]

/-- A value of a kind of the operators on primitive values relates to itself. -/
theorem rel_of_has {k : Inox.Prim.PrimK} {v : Value} (h : k.Has v) :
    Rel O P N K E T0 Ko S (primKind k) v v := by
  cases k with
  | int => obtain ⟨n, rfl⟩ := h; exact .int n
  | bool => obtain ⟨b, rfl⟩ := h; exact .bool b
  | prim => exact .prim v (by cases v <;> simp_all [Inox.Prim.PrimK.Has, IsPrim])

theorem primOp_propForm {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK}
    {k : Inox.Prim.PrimK} (hp : Inox.Prim.PrimOp e e' es es' ks k) :
    Inox.FMono.propForm e = false := by
  cases hp <;> rfl

/-- An encoded expression evaluates, with enough fuel, to a value that relates to the value of
the expression, and with no more fuel than it does when it has no operations of bags. An encoded
proposition holds when the proposition does, and fails when it does. The quantifiers of the
input are read with any assignment `A` that says no more of them than the truth of quantifiers
says of the encoded ones (`hA`). -/
theorem encodes_both (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S)
    (hA : ∀ {Te : Ty} {Γ : Id → Option Kind} {ps : List Param} {body body' : Expr} {u : Bool},
      Encodes N S Te Γ (.Forall ps body) (.Forall ps body') .prop u →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ r, A env ps body = some r → asmC noGraph O P env' ps body' = some r)
    (hAs : ∀ {Te : Ty} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te Γ p p' kp u → (kp = .bool ∨ Inox.FMono.propForm p = true) →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ r, A.as env p = some r → (asmC noGraph O P).as env' p' = some r) :
    ∀ (n : Nat) {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te Γ e e' k u →
      (∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A noGraph O Ps fuel env e = .Ok v →
          ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧
            Rel O P N K E T0 Ko S k v v' ∧
            ∀ fuel' : Int, m ≤ fuel' → fevalA (asmC noGraph O P) noGraph O P fuel' env' e' = .Ok v') ∧
      (Inox.FMono.propForm e = true → ∀ (env env' : Env),
        O.resolve_all (env_types env) [Te] = [T0] ∧
          O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A noGraph O Ps fuel env e = .Ok r →
          ∃ m : Int, (u = true → m ≤ max fuel 0) ∧
            ∀ f : Int, m ≤ f → ftruth noGraph O P f env' e' = .Ok r) := by
  have hO := hB.sound
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Te Γ e e' k u h
  induction h with
  | var x k hx =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨w, w', h1, h2, hR⟩ := hΓ x k hx
    simp only [fevalA, h1] at hv
    cases hv
    exact ⟨w', 0, fun hu => by bnd hu, hR, fun _ _ => by simp only [fevalA, h2]⟩
  | int n =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .int n, fun _ _ => by simp only [fevalA]⟩
  | bool b =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool b, fun _ _ => by simp only [fevalA]⟩
  | plus _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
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
  | eq hS hk hN hub _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
          obtain ⟨n3, bd3, e3⟩ := rel_value_eq hB hS hN hR1 hk hR2 hsame
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hub hu); bnd hu, .bool _,
            fun f hf => by
              simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega)]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | not _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool _, fun _ _ => by simp only [fevalA]; rw [feval_andA]⟩
  | andCons _ _ iha ihr =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihr := ihr.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    rw [feval_orA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool _, fun _ _ => by simp only [fevalA]; rw [feval_orA]⟩
  | orCons _ _ iha ihr =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihr := ihr.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihc := ihc.1
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihp := ihp.1
    replace ihb := ihb.1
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
  | empty base =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA, feval_bag_entriesA] at hv
    cases hv
    refine ⟨.ADTV N.wrap [T0] [.ADTV N.leaf [T0] []], 1, fun hu => by bnd hu,
      .bag _ [] N.leaf [] trivial (enc_empty _)
      (Or.inr (Or.inr rfl)), fun f hf => ?_⟩
    simp only [fevalA, feval_listA, construct_leaf hB.names hB.sort (show 0 < f by omega),
      construct_wrap hB.wrap, hT, hB.simple.erase_all]
  | single base n hn hek _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      cases hv
      simp only [feval_bag_entriesA] at hxs
      split at hxs
      · next ve he =>
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        obtain ⟨rfl, hk⟩ := rel_bagKind hB hSo hek hR2
        simp only [feval_intA, fevalA, bag_set_eq hB.keyS (xs := []) trivial hk,
          Bags.set, Bags.remove, ite_eq_left hn, Result.Ok.injEq] at hxs
        subst hxs
        refine ⟨.ADTV N.wrap [T0]
            [.ADTV N.node [T0] [.IntV 0, .ADTV N.leaf [T0] [], .ADTV N.elem [T0] [ve, .IntV n]]],
          max n2 1, fun hu => by bnd hu,
          .bag _ _ N.node _ ⟨hk, hn, rfl, trivial⟩ (enc_single hB.key hk n _ _ _) (Or.inl rfl),
          fun f hf => ?_⟩
        simp only [fevalA, feval_boolA, feval_listA, e2 f (by omega),
          construct_leaf hB.names hB.sort (show 0 < f by omega),
          construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [Te] ve
            (show (0 : Int) ≤ n by omega),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, hT, hB.simple.erase_all]
        rfl
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | singleZero base n hn =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      cases hv
      simp only [feval_bag_entriesA] at hxs
      split at hxs
      · next ve he =>
        simp only [feval_intA, fevalA, bag_set, bag_remove, dite_eq_right (show ¬ 0 < n by omega)] at hxs
        cases hxs
        refine ⟨.ADTV N.wrap [T0]
            [.ADTV N.node [T0] [.IntV 0, .ADTV N.leaf [T0] [], .ADTV N.leaf [T0] []]],
          1, fun hu => by bnd hu,
          .bag _ _ N.node _ trivial (enc_union hB.key (xs := []) (ys := []) trivial trivial (enc_empty _) (enc_empty _) _)
            (Or.inl rfl), fun f hf => ?_⟩
        simp only [fevalA, feval_boolA, feval_listA,
          construct_leaf hB.names hB.sort (show 0 < f by omega),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
            construct_wrap hB.wrap, hT, hB.simple.erase_all]
        rfl
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | singleIf base hek _ _ _ ihe ihm ihm2 =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    replace ihm := ihm.1
    replace ihm2 := ihm2.1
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
          obtain ⟨rfl, hk⟩ := rel_bagKind hB hSo hek hR2
          obtain ⟨vm', n3, bd3, hR3, e3⟩ :=
            ihm env env' hT hΓ fuel hfn _ (Inox.Prim.intA_ok hn)
          cases hR3
          obtain ⟨vm'', n4, bd4, hR4, e4⟩ :=
            ihm2 env env' hT hΓ fuel hfn _ (Inox.Prim.intA_ok hn)
          cases hR4
          simp only [bag_set_eq hB.keyS (xs := []) trivial hk, Bags.set, Bags.remove,
            Result.Ok.injEq] at hxs
          subst hxs
          by_cases hpos : 0 < n
          · rw [ite_eq_left hpos]
            refine ⟨.ADTV N.wrap [T0]
              [.ADTV N.node [T0] [.IntV 0, .ADTV N.leaf [T0] [], .ADTV N.elem [T0] [ve, .IntV n]]],
              max (max (max n2 n3) n4) 1, fun hu => by bnd hu,
              .bag _ _ N.node _ ⟨hk, hpos, rfl, trivial⟩ (enc_single hB.key hk n _ _ _) (Or.inl rfl),
              fun f hf => ?_⟩
            simp only [fevalA, feval_boolA, feval_listA, e2 f (by omega), e3 f (by omega),
              e4 f (by omega), arith_lt, hpos, decide_true,
              construct_leaf hB.names hB.sort (show 0 < f by omega),
              construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [Te] ve
                (show (0 : Int) ≤ n by omega),
              construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
            construct_wrap hB.wrap, hT, hB.simple.erase_all]
            rfl
          · rw [ite_eq_right hpos]
            refine ⟨.ADTV N.wrap [T0]
            [.ADTV N.node [T0] [.IntV 0, .ADTV N.leaf [T0] [], .ADTV N.leaf [T0] []]],
              max n3 1, fun hu => by bnd hu,
              .bag _ _ N.node _ trivial (enc_union hB.key (xs := []) (ys := []) trivial trivial (enc_empty _) (enc_empty _) _)
                (Or.inl rfl), fun f hf => ?_⟩
            simp only [fevalA, feval_boolA, feval_listA, e3 f (by omega),
              arith_lt, hpos, decide_false,
              construct_leaf hB.names hB.sort (show 0 < f by omega),
              construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
            construct_wrap hB.wrap, hT, hB.simple.erase_all]
            rfl
        · cases hxs
        · cases hxs
      · cases hxs
      · cases hxs
    · cases hv
    · cases hv
  | add hek _ ob _ ihb ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihb := ihb.1
    replace ihe := ihe.1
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
        | bag t xs c args hxs henc hc =>
        obtain ⟨rfl, hk⟩ := rel_bagKind hB hSo hek hR2
        simp only [bag_entries, bag_get_eq hO hB.keyS hxs hk, bag_set_eq hB.keyS hxs hk,
          bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [T0]
            [.ADTV N.node [T0] [.IntV 0, .ADTV c [T0] args, .ADTV N.elem [T0] [ve, .IntV 1]]],
          max (max n1 n2) 1, fun hu => by bnd hu, .bag _ _ N.node _ (canon_set hB.key hxs hk _)
            (enc_add hB.key hxs henc hk _ _) (Or.inl rfl), fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap ob (e1 f (by omega)), e2 f (by omega),
          construct_elem hB.names hB.bags hB.sort (show 0 < f by omega) env' [Te] ve
            (show (0 : Int) ≤ 1 by omega),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, hT, hB.simple.erase_all]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | union _ oa _ ob iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        | bag t xs c args hxs hea hc =>
        cases hR2 with
        | bag u ys c2 args2 hys heb hc2 =>
        simp only [bag_entries, bag_add_all_eq hO hB.keyS hxs hys, bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [T0] [.ADTV N.node [T0] [.IntV 0, .ADTV c [T0] args, .ADTV c2 [T0] args2]],
          max (max n1 n2) 1, fun hu => by bnd hu, .bag _ _ N.node _ (canon_addAll hB.key hxs hys)
            (enc_union hB.key hxs hys hea heb _) (Or.inl rfl), fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap oa (e1 f (by omega)),
          operand_eval hB.wrap ob (e2 f (by omega)),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, hT, hB.simple.erase_all]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | difference _ oa _ ob iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        | bag t xs c args hxs hea hc =>
        cases hR2 with
        | bag u ys c2 args2 hys heb hc2 =>
        simp only [bag_entries,
          bag_merge_eq hO hB.keyS .DifferenceOp hys (acc := []) trivial hxs, bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [T0] [.ADTV N.node [T0] [.IntV 1, .ADTV c [T0] args, .ADTV c2 [T0] args2]],
          max (max n1 n2) 1, fun hu => by bnd hu,
              .bag _ _ N.node _ (canon_merge hB.key _ ys (acc := []) trivial hxs)
            (enc_difference hB.key hxs hys hea heb _) (Or.inl rfl), fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap oa (e1 f (by omega)),
          operand_eval hB.wrap ob (e2 f (by omega)),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, hT, hB.simple.erase_all]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | intersection _ oa _ ob iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        | bag t xs c args hxs hea hc =>
        cases hR2 with
        | bag u ys c2 args2 hys heb hc2 =>
        simp only [bag_entries,
          bag_merge_eq hO hB.keyS .IntersectionOp hys (acc := []) trivial hxs, bag_with] at hv
        cases hv
        refine ⟨.ADTV N.wrap [T0] [.ADTV N.node [T0] [.IntV 2, .ADTV c [T0] args, .ADTV c2 [T0] args2]],
          max (max n1 n2) 1, fun hu => by bnd hu,
              .bag _ _ N.node _ (canon_merge hB.key _ ys (acc := []) trivial hxs)
            (enc_intersection hB.key hxs hys hea heb _) (Or.inl rfl), fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap oa (e1 f (by omega)),
          operand_eval hB.wrap ob (e2 f (by omega)),
          construct_node hB.names hB.bags hB.sort (show 0 < f by omega),
          construct_wrap hB.wrap, hT, hB.simple.erase_all]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mult hek _ _ ob ihe ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    replace ihb := ihb.1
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
        | bag t xs c args hxs henc hc =>
        obtain ⟨rfl, hk⟩ := rel_bagKind hB hSo hek hR2
        obtain ⟨_, d, hd⟩ := henc
        simp only [bag_entries, bag_get_eq hO hB.keyS hxs hk] at hv
        cases hv
        refine ⟨_, max (max n1 n2) (d + 1), fun hu => by bnd hu, .int _, fun f hf => ?_⟩
        simp only [fevalA, feval_listA, operand_eval hB.wrap ob (e1 f (by omega)), e2 f (by omega)]
        exact get_eval hO hB.names hB.bags (hd ve hk) f _ _ (by omega)
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | tupleNil =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA, feval_listA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .tupleNil, fun _ _ => by simp only [fevalA, feval_listA]⟩
  | tupleCons _ _ ihe ihr =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    replace ihr := ihr.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iht := iht.1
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
  | adt tps hc htps _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      rw [construct_ctor (hB.ctorS _ _ _ hc)] at hv
      cases hv
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      have hr : O.resolve_all (env_types env') tps = O.resolve_all (env_types env) tps := by
        rw [resolve_all_te hO hT.2.1 tps htps, resolve_all_te hO hT.1 tps htps]
      exact ⟨.ADTV _ (erase_all (O.resolve_all (env_types env) tps)) vs', n1, fun hu => by bnd hu,
          .adt hc hR, fun f hf => by
        simp only [fevalA, eval_tuple_inv (e1 f hf), construct_ctor (hB.ctor _ _ _ hc), hr]⟩
    · cases hv
    · cases hv
  | sel sel _ hk ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨w, hw⟩ := sel_inv hv
    obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
    cases hR with
    | @adt c _ fs tps vs vs' hc hr =>
    obtain ⟨hps, hsel⟩ := sel_eval (hB.ctorS _ _ _ hc) hw sel
    rw [hsel] at hv
    obtain ⟨hps', _⟩ := sel_eval (hB.ctor _ _ _ hc) (e1 n1 (Int.le_refl _)) sel
    obtain ⟨v', k2, hk2, hs', hRv⟩ := rel_select hps hps' hr hv
    cases hk c fs hc k2 hk2
    refine ⟨v', n1, fun hu => by bnd hu, hRv, fun f hf => ?_⟩
    rw [(sel_eval (hB.ctor _ _ _ hc) (e1 f hf) sel).2]
    exact hs'
  | isCtor c _ ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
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
  | adtApp tps tps' hc _ htps hnb iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      rw [construct_ctor (hB.pctorS _ _ _ hc)] at hv
      cases hv
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      exact ⟨.ADTV _ (erase_all (O.resolve_all (env_types env') tps')) vs', n1, fun hu => by bnd hu,
          .app hc hR (by rw [htps]; exact (tps_enc hO N hT.2.2 hnb).1) (tps_enc hO N hT.2.2 hnb).2,
          fun f hf => by
        simp only [fevalA, eval_tuple_inv (e1 f hf), construct_ctor (hB.pctor _ _ _ hc)]⟩
    · cases hv
    · cases hv
  | @selApp Γ u e e' s ks sel k _ hk ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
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
  | @callPoly Γ u f A ks k es es' hf hu0 _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨params, body, body', hFS, hFP, hEnc, _⟩ := hF.1 _ _ _ _ _ hf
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
      obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc).1
        (Env.Env (bind_types [A] [Te] (env_types env)) bs)
        (Env.Env (bind_types [A] [Te] (env_types env')) bs')
        (by
          have hte := teOk_of_simple (N := N) hO hB.simple hT.1
          have hb := TysRel.bind hT.2.2 [A] (tps := [Te]) (by simp [noBags, hte.2])
          simp only [encTys, hte.1] at hb
          simpa [env_types, resolve_bind hO] using And.intro hT.1 (And.intro hT.2.1 hb))
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
      refine ⟨v', max (max n1 (m2 + 1)) 1,
        fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [call_fun hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | @callMono Γ u f Tf ks k tps es es' hf hu0 _ _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ _ hf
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
      obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc).1
        (Env.Env (bind_types [] tps (env_types env)) bs)
        (Env.Env (bind_types [] [] (env_types env')) bs')
        ⟨by simpa [env_types, bind_types] using hTf rfl, by simpa [env_types, bind_types] using hTf rfl,
          by simp only [env_types, bind_types]; exact TysRel.nil N⟩
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
      refine ⟨v', max (max n1 (m2 + 1)) 1,
        fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [call_fun hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv

  | @callAt Γ f tps Tf ks k es es' hf _ htps hnb iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.2.2.1 _ _ _ _ _ hf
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
      obtain ⟨v', m2, _, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc).1
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types tparams tps (env_types env')) bs')
        ⟨hTf _, hTf _, by
          simp only [env_types]
          have hb := TysRel.bind hT.2.2 tparams hnb
          rwa [htps] at hb⟩
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
      refine ⟨v', max (max n1 (m2 + 1)) 1,
        fun (hu : false = true) => absurd hu Bool.false_ne_true, hRv, fun f' hf' => ?_⟩
      simp only [fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [call_fun hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | @mapMerge Γ f g kk kv tps m m' a a' b b' hS hk hv _ _ _ ihm iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := ihm.1
    replace iha := iha.1
    replace ihb := ihb.1
    intro env env' hT hΓ fuel hfn v hv'
    obtain ⟨A, B, x, y, z, q0, q1, q2, hxy, hxz, hyz, h01, h02, h12, hFP, hI⟩ :=
      hB.merge f g hS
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
              cases hR1 with
              | set _ _ _ hks =>
              split at hv'
              · next kt1 vt1 xs d1 =>
                cases hR2 with
                | map _ _ _ _ _ _ hxk hxw hd1 =>
                split at hv'
                · next kt vt ys d2 =>
                  cases hR3 with
                  | map _ _ _ _ _ _ hyk hyw hd2 =>
                  split at hv'
                  · next rest hrest =>
                    split at hv'
                    · next zs hzs =>
                      cases hv'
                      simp only [set_elems] at hrest hzs
                      have hrest' := hrest
                      rw [map_without_same hB hk hks hyk] at hrest'
                      have hzs' := hzs
                      rw [map_take_same hB hk hxk d1 hks (fun k w hm =>
                        hyk k w (map_without_sub hrest _ hm))] at hzs'
                      have hz := map_take_rel hO hxw hd1 hks (fun k w hm =>
                        ⟨hyk k w (map_without_sub hrest _ hm),
                          hyw k w (map_without_sub hrest _ hm)⟩) hzs
                      refine ⟨_, max (max (max n1 n2) n3) (max fuel 0 + 2),
                        fun (hu : false = true) => absurd hu Bool.false_ne_true,
                        .map kt vt zs d2 hk hv (fun k w hm => (hz k w hm).1)
                          (fun k w hm => (hz k w hm).2) hd2, fun f' hf' => ?_⟩
                      have hargs : feval_listA (asmC noGraph O P) noGraph O P f' env' [m', a', b'] =
                          .Ok [.SetV t0 ks, .MapV kt1 vt1 xs d1, .MapV kt vt ys d2] := by
                        simp only [feval_listA, e1 f' (by omega), e2 f' (by omega),
                          e3 f' (by omega)]
                      simp only [fevalA, hargs]
                      rw [call_fun hFP (by omega) _ _ rfl]
                      rw [uninterp_fun (hI _) rfl
                        (vs := [.SetV t0 ks, .MapV kt1 vt1 xs d1, .MapV kt vt ys d2]) (by
                          simp only [feval_listA, fevalA, env_vars, lookup_var, hxy, hxz, hyz,
                            dite_true, dite_false, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz])
                        (by omega) rfl]
                      have hrest' := (Inox.Bridge.le_map_without hO
                        (ve_up hO (by omega : fuel ≤ f' - 1 - 1))).ok hrest'
                      have hzs' := (Inox.Bridge.le_map_take hO
                        (ve_up hO (by omega : fuel ≤ f' - 1 - 1))).ok hzs'
                      simp only [fevalA, feval_setA, env_vars, lookup_var, h01, h02, h12, dite_true,
                        dite_false, Ne.symm h01, Ne.symm h02, Ne.symm h12, set_elems, hrest',
                        hzs']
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
  | @lambda Γ u Γ0 ps ps' body body' ks k hΓ0 hfree hfree' hp _ hps hnb _ =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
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
        .closure Γ0 hp (by simpa [env_types] using hT) (by assumption) hr h1 h2 hps hnb,
      fun _ _ => by rw [fevalA]; rfl⟩
  | app _ _ ihf iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihf := ihf.1
    replace iha := iha.1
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
        | @closure Tc Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
            hv1 hv2 =>
          rw [fapplyA] at hv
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
              obtain ⟨v', m2, bdm, hRv, e3⟩ := (ihn m (Nat.lt_succ_self m) hb).1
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
                fun hu => by have := bd1 hu; have := bd2 hu; have := bdm rfl; omega, hRv,
                fun f' hf' => ?_⟩
              simp only [fevalA, e1 f' (by omega), eval_tuple_inv (e2 f' (by omega))]
              rw [fapplyA, dite_eq_right_of_eq_false (eq_false (by omega))]
              simp only [← hp, hbs']
              exact e3 (f' - 1) (by omega)
            · cases hv
            · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

  | @uninterp Γ u p f ks k es es' hf hu0 _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨params, body, body', Tu, hIS, hIP, hEnc, hTu⟩ := hF.2.1 _ _ _ _ hf
    have hr : ∀ tys, O.resolve_all tys [Te] = [T0] →
        O.resolve_all tys (if p then [Te] else []) = if p then [T0] else [] := by
      intro tys h
      cases p
      · simp [hO.resolve_all]
      · exact h
    have hr' : ∀ tys, O.resolve_all tys [Te] = [T0] →
        erase_all (O.resolve_all tys (if p then [Te] else [])) = if p then [T0] else [] := by
      intro tys h
      rw [hr tys h]
      cases p
      · simp
      · exact SimpleTy.erase_all hB.simple
    obtain ⟨vs, hvs, hpos, bs, hbs, hbody⟩ := uninterp_inv hIS (hr' _ hT.1) hv
    obtain ⟨t', n1, bd1, hR, e1⟩ :=
      iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
    obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
    cases h1
    obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
    cases n with
    | zero => omega
    | succ m =>
    obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc).1
      (Env.Env [] bs) (Env.Env [] bs') ⟨hTu, hTu, TysRel.nil N⟩
      (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
    refine ⟨v', max (max n1 (m2 + 1)) 1,
      fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
    rw [uninterp_fun hIP (hr' _ hT.2.1) (eval_tuple_inv (e1 f' (by omega))) (by omega) hbs']
    exact e2 (f' - 1) (by omega)
  | error k =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
  | setUnion _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_insert_all_same hB hk hxs hys] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_insert_all_rel hxs hys hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_insert_all hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | setInter _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_filter_same hB hk hys true hxs] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_filter_rel hxs hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_filter hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | subset _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems] at hv
        split at hv
        · next b hsb =>
          cases hv
          rw [subset_same hB hk hys hxs] at hsb
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu, .bool b, fun f hf => by
            have hsb := (Inox.Bridge.le_subset' hO (ve_up hO (by omega : fuel ≤ f))).ok hsb
            simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hsb]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | setDiff _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_filter_same hB hk hys false hxs] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_filter_rel hxs hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_filter hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | frac n d =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ (real_prim hv), fun _ _ => by simp only [fevalA, hv]⟩
  | bvLit sg w x =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ rfl, fun _ _ => by simp only [fevalA]⟩
  | div _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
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
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .prim _ (arith_div_prim hv), fun f hf => by
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | strLit cs =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ rfl, fun _ _ => by simp only [fevalA]⟩
  | strConcat _ _ iha ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next x hx =>
      split at hv
      · next y hy =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn _ (estr_of hx)
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn _ (estr_of hy)
        cases hR1
        cases hR2
        cases hv
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .prim _ rfl, fun f hf => by
          simp only [fevalA, feval_stringA, e1 f (by omega), e2 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | strLen _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihb := ihb.1
    replace ihc := ihc.1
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
          cases hR1
          cases hR2
          cases hR3
          have hp : IsPrim v = true := by split at hv <;> (cases hv; rfl)
          exact ⟨_, max n1 (max n2 n3), fun hu => by bnd hu, .prim _ hp, fun f hf => by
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
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1
      split at hv
      · cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .prim _ rfl, fun f hf => by
          simp only [fevalA, e1 f hf]⟩
      · cases hv
    · cases hv
    · cases hv
  | toUnsigned _ iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1
      split at hv
      · cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .prim _ rfl, fun f hf => by
          simp only [fevalA, e1 f hf]⟩
      · cases hv
    · cases hv
    · cases hv
  | primOp hp _ hk iha =>
    subst hk
    refine ⟨?_, fun h => by simp [primOp_propForm hp] at h⟩
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨ws, hws⟩ := Inox.Prim.primOp_args hp hv
    obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn (.TupleV ws)
      (by simp only [fevalA, hws])
    obtain ⟨_, ws', h1, rfl⟩ := rel_tuple_inv hR1 rfl
    cases h1
    cases rel_primKinds hR1
    exact ⟨_, n1, fun hu => by bnd hu, rel_of_has (Inox.Prim.primOp_has hp hv), fun f hf =>
      Inox.Prim.primOp_cong hp hws (eval_tuple_inv (e1 f hf)) hv⟩
  | mapEmpty hk hv hkt hvt _ ihd =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihd := ihd.1
    intro env env' hT hΓ fuel hfn v hv'
    simp only [fevalA, feval_map_entriesA] at hv'
    split at hv'
    · next dv hd =>
      cases hv'
      obtain ⟨dv', n1, bd1, hR, e1⟩ := ihd env env' hT hΓ fuel hfn dv hd
      have h1 := rel_set_elem hv hR
      subst h1
      rw [closed_resolve hO hkt hT.1 hT.2.1, closed_resolve hO hvt hT.1 hT.2.1]
      exact ⟨_, n1, fun hu => by bnd hu, .map _ _ [] _ hk hv (by simp) (by simp) hR,
        fun f hf => by simp only [fevalA, feval_map_entriesA, e1 f hf]⟩
    · cases hv'
    · cases hv'
  | mapApply _ _ ihm ihk =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := ihm.1
    replace ihk := ihk.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next kv hk =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := ihm env env' hT hΓ fuel hfn mv hm
        obtain ⟨kv', n2, bd2, hR2, e2⟩ := ihk env env' hT hΓ fuel hfn kv hk
        cases hR1 with
        | map kt vt xs d hkk hkv hks hws hd =>
        have h2 := rel_set_elem hkk hR2
        subst h2
        simp only [] at hv
        rw [map_get_same hB hkk hR2 d hks] at hv
        exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu, map_get_rel hO hd hws hv, fun f hf => by
          have hv := (Inox.Bridge.le_map_get' hO (ve_up hO (by omega : fuel ≤ f))).ok hv
          simp only [fevalA, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mapUpdated _ _ _ ihm ihk ihw =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihm := ihm.1
    replace ihk := ihk.1
    replace ihw := ihw.1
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
          cases hR1 with
          | map kt vt xs d hkk hkv hks hws hd =>
          have h2 := rel_set_elem hkk hR2
          subst h2
          have h3 := rel_set_elem hkv hR3
          subst h3
          simp only [] at hv
          split at hv
          · next ys hys =>
            cases hv
            simp only [map_put] at hys
            rw [map_remove_same hB hkk hR2 hks] at hys
            have hput : map_put O P fuel xs kv' wv' = .Ok ys := by
              simp only [map_put]; exact hys
            have hsub := map_put_sub (Q := P) hput
            refine ⟨_, max (max (max n1 n2) n3) fuel, fun hu => by bnd hu,
              .map kt vt ys d hkk hkv (fun k w hm => ?_) (fun k w hm => ?_) hd,
              fun f hf => by
                have hput := (Inox.Bridge.le_map_put (ve_up hO (by omega : fuel ≤ f))).ok hput
                simp only [fevalA, e1 f (by omega), e2 f (by omega), e3 f (by omega), hput]⟩
            · rcases hsub _ hm with e | e
              · cases e; exact hR2
              · exact hks k w e
            · rcases hsub _ hm with e | e
              · cases e; exact hR3
              · exact hws k w e
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @setEmpty Γ u k hk =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA, feval_listA, set_insert_all] at hv
    cases hv
    have h1 := hT.1
    have h2 := hT.2.1
    simp only [hO.resolve_all, List.cons.injEq, and_true] at h1 h2
    rw [h1]
    exact ⟨_, 0, fun hu => by bnd hu, .set T0 [] hk (by simp), fun f hf => by
      simp only [fevalA, feval_listA, set_insert_all, h2]⟩
  | setAdd _ _ iha ihe =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace iha := iha.1
    replace ihe := ihe.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next ve he =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        cases hR1 with
        | set t xs hk hxs =>
        have hR2' : ve' = ve := rel_set_elem hk hR2
        subst hR2'
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_insert_same hB hk hR2 hxs] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_insert_rel hR2 hxs hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_insert hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | member _ _ ihe iha =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    replace ihe := ihe.1
    replace iha := iha.1
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next ve he =>
      split at hv
      · next va ha =>
        obtain ⟨ha, _⟩ := eval_set_ok ha
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        cases hR1 with
        | set t xs hk hxs =>
        have hR2' : ve' = ve := rel_set_elem hk hR2
        subst hR2'
        simp only [set_elems] at hv
        split at hv
        · next b hb =>
          cases hv
          rw [set_contains_same hB hk hR2 hxs] at hb
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu, .bool b, fun f hf => by
            have hb := (Inox.Bridge.le_set_contains' hO (ve_up hO (by omega : fuel ≤ f))).ok hb
            simp only [fevalA, feval_setA, e1 f (by omega), e2 f (by omega), set_elems, hb]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

  | @forall_ Γ u ps body body' ks kb hk hkb hb _ =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.forall_ (u := u) hk hkb hb) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      cases hq : A env ps body with
      | none => rw [hq] at hr; cases hr
      | some c =>
        rw [hq] at hr
        cases hr
        have := hA (.forall_ (u := u) hk hkb hb) env env' hT hΓ r hq
        exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, this]⟩
  | @forallUnused Γ u ps body body' kb hps hnf hkb hb _ =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.forallUnused (u := u) hps hnf hkb hb) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      cases hq : A env ps body with
      | none => rw [hq] at hr; cases hr
      | some c =>
        rw [hq] at hr
        cases hr
        have := hA (.forallUnused (u := u) hps hnf hkb hb) env env' hT hΓ r hq
        exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, this]⟩
  | @propNot Γ u a a' ka hka ha0 iha =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propNot hka ha0) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        cases hr
        obtain ⟨m, bd, em⟩ := operand_truth hka (iha.1 env env' hT hΓ)
          (fun hp => iha.2 hp env env' hT hΓ) fuel hfn c hc
        exact ⟨m, bd, fun f hf => by rw [ftruthA, em f hf]⟩
      · cases hr
      · cases hr
  | @propImplies Γ u a a' b b' ka kb hka ha0 hkb hb0 iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propImplies hka ha0 hkb hb0) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        obtain ⟨m1, bd1, e1⟩ := operand_truth hka (iha.1 env env' hT hΓ)
          (fun hp => iha.2 hp env env' hT hΓ) fuel hfn c hc
        split at hr
        · next hct =>
          subst hct
          obtain ⟨m2, bd2, e2⟩ := operand_truth hkb (ihb.1 env env' hT hΓ)
            (fun hp => ihb.2 hp env env' hT hΓ) fuel hfn r hr
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
        · next hct =>
          cases hr
          exact ⟨m1, bd1, fun f hf => by rw [ftruthA, e1 f hf]; simp [hct]⟩
      · cases hr
      · cases hr
  | @propEquals Γ u a a' b b' ka kb hka ha0 hkb hb0 iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propEquals hka ha0 hkb hb0) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next c hc =>
        split at hr
        · next d hd =>
          cases hr
          obtain ⟨m1, bd1, e1⟩ := operand_truth hka (iha.1 env env' hT hΓ)
            (fun hp => iha.2 hp env env' hT hΓ) fuel hfn c hc
          obtain ⟨m2, bd2, e2⟩ := operand_truth hkb (ihb.1 env env' hT hΓ)
            (fun hp => ihb.2 hp env env' hT hΓ) fuel hfn d hd
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega), e2 f (by omega)]⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
  | @propIf Γ u c c' a a' b b' kc ka kb hkc hc0 hka ha0 hkb hb0 ihc iha ihb =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propIf hkc hc0 hka ha0 hkb hb0) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA] at hr
      split at hr
      · next t ht =>
        obtain ⟨m1, bd1, e1⟩ := operand_truth hkc (ihc.1 env env' hT hΓ)
          (fun hp => ihc.2 hp env env' hT hΓ) fuel hfn t ht
        split at hr
        · next htt =>
          subst htt
          obtain ⟨m2, bd2, e2⟩ := operand_truth hka (iha.1 env env' hT hΓ)
            (fun hp => iha.2 hp env env' hT hΓ) fuel hfn r hr
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
        · next htt =>
          obtain ⟨m2, bd2, e2⟩ := operand_truth hkb (ihb.1 env env' hT hΓ)
            (fun hp => ihb.2 hp env env' hT hΓ) fuel hfn r hr
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by rw [ftruthA, e1 f (by omega)]; simp only [htt]; exact e2 f (by omega)⟩
      · cases hr
      · cases hr
  | @propAndNil Γ u =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propAndNil (Γ := Γ) (u := u)) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_allA] at hr
      cases hr
      exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_allA]⟩
  | @propAndCons Γ u a a' es es' ka hka ha0 hr0 iha ihr =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propAndCons hka ha0 hr0) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_allA] at hr
      split at hr
      · next c hc =>
        obtain ⟨m1, bd1, e1⟩ := operand_truth hka (iha.1 env env' hT hΓ)
          (fun hp => iha.2 hp env env' hT hΓ) fuel hfn c hc
        split at hr
        · next hct =>
          subst hct
          obtain ⟨m2, bd2, e2⟩ := ihr.2 rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr)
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
  | @propOrNil Γ u =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propOrNil (Γ := Γ) (u := u)) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_anyA] at hr
      cases hr
      exact ⟨0, fun _ => by omega, fun f _ => by rw [ftruthA, ftruth_anyA]⟩
  | @propOrCons Γ u a a' es es' ka hka ha0 hr0 iha ihr =>
    refine ⟨?_, fun _ => ?_⟩
    · intro env env' hT hΓ fuel hfn v hv
      simp only [fevalA] at hv
      cases hv
      exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propOrCons hka ha0 hr0) hT.2.2 hΓ, fun f _ => by rw [fevalA]⟩
    · intro env env' hT hΓ fuel hfn r hr
      rw [ftruthA, ftruth_anyA] at hr
      split at hr
      · next c hc =>
        obtain ⟨m1, bd1, e1⟩ := operand_truth hka (iha.1 env env' hT hΓ)
          (fun hp => iha.2 hp env env' hT hΓ) fuel hfn c hc
        split at hr
        · next hct =>
          cases hr
          exact ⟨m1, bd1, fun f hf => by rw [ftruthA, ftruth_anyA, e1 f hf]; simp [hct]⟩
        · next hct =>
          obtain ⟨m2, bd2, e2⟩ := ihr.2 rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr)
          exact ⟨max m1 m2, fun hu => by have := bd1 hu; have := bd2 hu; omega,
            fun f hf => by
              have e2' := e2 f (by omega)
              rw [ftruthA] at e2'
              rw [ftruthA, ftruth_anyA, e1 f (by omega)]
              simp only [hct]
              exact e2'⟩
      · cases hr
      · cases hr
  | @propAssume Γ u p p' b b' kp k hkp hpE _ _ ihb =>
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v hv
    simp only [fevalA] at hv
    split at hv
    · next hc =>
      obtain ⟨v', m2, bd2, hR, e2⟩ := ihb.1 env env' hT hΓ fuel hfn v hv
      have hc' := hAs hpE hkp env env' hT hΓ true hc
      exact ⟨v', m2, bd2, hR, fun f hf => by simp only [fevalA, hc', e2 f hf]⟩
    · cases hv
    · cases hv

/-- An encoded expression evaluates, with enough fuel, to a value that relates to the value of
the expression, and with no more fuel than it does when it has no operations of bags
(`encodes_both`). -/
theorem encodes_evalA (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S)
    (hA : ∀ {Te : Ty} {Γ : Id → Option Kind} {ps : List Param} {body body' : Expr} {u : Bool},
      Encodes N S Te Γ (.Forall ps body) (.Forall ps body') .prop u →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ r, A env ps body = some r → asmC noGraph O P env' ps body' = some r)
    (hAs : ∀ {Te : Ty} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te Γ p p' kp u → (kp = .bool ∨ Inox.FMono.propForm p = true) →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ r, A.as env p = some r → (asmC noGraph O P).as env' p' = some r) :
    ∀ (n : Nat) {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te Γ e e' k u →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), fevalA A noGraph O Ps fuel env e = .Ok v →
          ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧
            Rel O P N K E T0 Ko S k v v' ∧
            ∀ fuel' : Int, m ≤ fuel' → feval noGraph O P fuel' env' e' = .Ok v' :=
  fun n _ _ _ _ _ _ h => (encodes_both hB hSo hF hA hAs n h).1


/-- The truth of the quantifiers of the input at a depth is that of the encoded ones: the
hypothesis of `encodes_both`, by induction on the depth, with `encodes_both` for the instances,
which are read at the depths below. -/
theorem encodes_asm (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) :
    ∀ (d : Depth), (∀ {Te : Ty} {Γ : Id → Option Kind} {ps : List Param} {body body' : Expr}
      {u : Bool}, Encodes N S Te Γ (.Forall ps body) (.Forall ps body') .prop u →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ r, asmD noGraph O Ps d env ps body = some r →
          asmC noGraph O P env' ps body' = some r) ∧
    (∀ {Te : Ty} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te Γ p p' kp u → (kp = .bool ∨ Inox.FMono.propForm p = true) →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ r, (asmD noGraph O Ps d).as env p = some r → (asmC noGraph O P).as env' p' = some r) := by
  have hO := hB.sound
  intro d
  induction d with
  | zero =>
    exact ⟨fun _ _ _ _ _ r hr => by simp [asmD] at hr,
      fun _ _ _ _ _ _ r hr => by simp [asmD] at hr⟩
  | node g ih =>
    refine ⟨?fa, ?as⟩
    case as =>
      intro Te Γ p p' kp u henc hkp env env' hT hΓ r hr
      obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv hr
      rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
      have both := encodes_both (A := asmD noGraph O Ps (g (capture env p) [] p []))
        hB hSo hF (ih _ _ _ []).1 (ih _ _ _ []).2 m.toNat henc
      obtain ⟨m', _, em⟩ := operand_truth hkp (both.1 env env' hT hΓ)
        (fun hp => both.2 hp env env' hT hΓ) m (Int.self_le_toNat m) r hm
      exact (Inox.FMono.asmC_as_iff hO).2 ⟨m', em m' (Int.le_refl _)⟩
    intro Te Γ ps body body' u henc env env' hT hΓ r hr
    have hc := Inox.FMono.asmD_node_inv hr
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    cases henc with
    | @forall_ _ _ _ _ _ ks kb hk hkb hb =>
      have g' := params_same hB hSo hF.2.2.2 hk tys tys' (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars')) hT.1 hT.2.1
      have hwP := params_ok_wf hO hB.sortsP hSo.1 hF.2.2.2.2 (invCalls hSo hB.sortsP) hB.simple hk tys'
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars')) hT.2.1
      have inst : ∀ vs, Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs) →
          ∀ (c : Bool) (m : Int),
            ftinstanceA (asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs)) noGraph O Ps m
              (.Env tys vars) ps vs body = .Ok c →
            ∃ m', ftinstance noGraph O P m' (.Env tys' vars') ps vs body' = .Ok c := by
        intro vs hg c m hm
        simp only [ftinstanceA] at hm ⊢
        split at hm
        · next bs hbs =>
          obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hg hbs
          have both := encodes_both (A := asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs))
            hB hSo hF (ih _ _ _ vs).1 (ih _ _ _ vs).2 m.toNat hb
          have hΓ' : ∀ x k, (((param_ids ps).zip ks).lookup x).or (Γ x) = some k →
              ∃ v v', lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v ∧
                lookup_var (env_vars (.Env tys' (append_env bs' vars'))) x = .Ok v' ∧
                Rel O P N K E T0 Ko S k v v' := by
            intro x kx hx
            simp only [env_vars]
            rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
            · exact hl x _ hz
            · obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              obtain ⟨g1, g2⟩ := hn x hz
              exact ⟨u1, u1', by rw [g1]; exact h1, by rw [g2]; exact h2, h3⟩
          obtain ⟨m', _, em⟩ := operand_truth hkb
            (both.1 (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars'))
              (by simpa [env_types] using hT) hΓ')
            (fun hp => both.2 hp (.Env tys (append_env bs vars))
              (.Env tys' (append_env bs' vars')) (by simpa [env_types] using hT) hΓ')
            m (Int.self_le_toNat m) c hm
          exact ⟨m', by rw [hbs] at hbs'; cases hbs'; exact em m' (Int.le_refl _)⟩
        · cases hm
        · cases hm
      rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
      · rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        simp only [capture] at hvs
        obtain ⟨m', hm'⟩ := inst vs ((g' vs).2 hvs) _ _ hm
        refine (Inox.FMono.asmC_false_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        exact ⟨vs, hB.typing.wfc (hwP vs), by rw [← (g' vs).1]; exact hvs, m', hm'⟩
      · refine (Inox.FMono.asmC_true_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        refine fun vs hvs => ?_
        have hvs' : O.params_have_types Ps (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps
            = true := by
          rw [(g' vs).1]; exact hvs (hB.typing.wfc (hwP vs))
        obtain ⟨m, hm⟩ := hall vs (fun _ => by simpa only [capture] using hvs')
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        exact inst vs ((g' vs).2 hvs') _ _ hm
    | primOp hp _ _ => cases hp
    | @forallUnused _ _ _ _ _ kb hps hnf hkb hb =>
      have r1 : O.resolve tys Te = T0 := by
        have := hT.1
        simp only [hO.resolve_all, env_types, List.cons.injEq] at this
        exact this.1
      have r2 : O.resolve tys' Te = T0 := by
        have := hT.2.1
        simp only [hO.resolve_all, env_types, List.cons.injEq] at this
        exact this.1
      obtain ⟨vsS, hvsS⟩ := params_inhab hO hB.simple Ps tys r1 ps hps
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))
      obtain ⟨vsP, hvsP⟩ := params_inhab hO hB.simple P tys' r2 ps hps
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars'))
      have hwP := fun vs => params_inhab_wf hO P hB.simple tys' r2 ps hps hnf
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars')) vs
      have inst : ∀ vs vs', O.params_have_types P (.Env tys' (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars')))
          vs' ps = true →
          ∀ (c : Bool) (m : Int),
            ftinstanceA (asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs)) noGraph O Ps m
              (.Env tys vars) ps vs body = .Ok c →
            ∃ m', ftinstance noGraph O P m' (.Env tys' vars') ps vs' body' = .Ok c := by
        intro vs vs' hg c m hm
        obtain ⟨bs', hbs'⟩ := bind_len (param_ids ps) vs'
          (by rw [param_ids_length, pht_len hO P _ vs' ps hg])
        simp only [ftinstanceA] at hm ⊢
        split at hm
        · next bs hbs =>
          have both := encodes_both (A := asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs))
            hB hSo hF (ih _ _ _ vs).1 (ih _ _ _ vs).2 m.toNat hb
          have hΓ' : ∀ x k, (if x ∈ param_ids ps then none else Γ x) = some k →
              ∃ v v', lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v ∧
                lookup_var (env_vars (.Env tys' (append_env bs' vars'))) x = .Ok v' ∧
                Rel O P N K E T0 Ko S k v v' := by
            intro x kx hx
            simp only [env_vars]
            split at hx
            · cases hx
            · next hxn =>
              obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              exact ⟨u1, u1', by rw [lookup_other hbs vars x hxn]; exact h1,
                by rw [lookup_other hbs' vars' x hxn]; exact h2, h3⟩
          obtain ⟨m', _, em⟩ := operand_truth hkb
            (both.1 (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars'))
              (by simpa [env_types] using hT) hΓ')
            (fun hp => both.2 hp (.Env tys (append_env bs vars))
              (.Env tys' (append_env bs' vars')) (by simpa [env_types] using hT) hΓ')
            m (Int.self_le_toNat m) c hm
          exact ⟨m', by rw [hbs']; exact em m' (Int.le_refl _)⟩
        · cases hm
        · cases hm
      rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
      · rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        obtain ⟨m', hm'⟩ := inst vs vsP hvsP _ _ hm
        refine (Inox.FMono.asmC_false_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        exact ⟨vsP, hB.typing.wfc (hwP vsP), hvsP, m', hm'⟩
      · refine (Inox.FMono.asmC_true_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        refine fun vs hvs => ?_
        obtain ⟨m, hm⟩ := hall vsS (fun _ => by simpa only [capture] using hvsS)
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        exact inst vsS vs (hvs (hB.typing.wfc (hwP vs))) _ _ hm

/-- An encoded expression evaluates, with enough fuel, to a value that relates to the value of
the expression, and with no more fuel than it does when it has no operations of bags, where the
propositions that the evaluations assume hold. -/
theorem encodes_eval (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) :
    ∀ (n : Nat) {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te Γ e e' k u →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), feval noGraph O Ps fuel env e = .Ok v →
          ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧
            Rel O P N K E T0 Ko S k v v' ∧
            ∀ fuel' : Int, m ≤ fuel' → feval noGraph O P fuel' env' e' = .Ok v' :=
  encodes_evalA hB hSo hF (encodes_asm hB hSo hF (dstar noGraph O Ps)).1
    (encodes_asm hB hSo hF (dstar noGraph O Ps)).2

/-- An encoded proposition holds where the proposition does, and fails where it does. -/
theorem encodes_truth (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
    {u : Bool} (h : Encodes N S Te Γ e e' k u)
    (hk : k = .bool ∨ Inox.FMono.propForm e = true) {env env' : Env}
    (hT : O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v')
    {fuel : Int} {r : Bool} (hr : ftruth noGraph O Ps fuel env e = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth noGraph O P f env' e' = .Ok r := by
  have both := encodes_both (A := asmC noGraph O Ps) hB hSo hF
    (encodes_asm hB hSo hF (dstar noGraph O Ps)).1 (encodes_asm hB hSo hF (dstar noGraph O Ps)).2
    fuel.toNat h
  obtain ⟨m, _, em⟩ := operand_truth hk (both.1 env env' hT hΓ)
    (fun hp => both.2 hp env env' hT hΓ) fuel (Int.self_le_toNat fuel) r hr
  exact ⟨m, em⟩

end Evaluation

end Inox.Encoded
