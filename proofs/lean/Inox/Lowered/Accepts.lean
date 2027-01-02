/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Lower
import all Inox.Semantics

@[expose] public section

/-!
# The lowering is total on the well-typed expressions

`Lowered/LowerSound.lean` proves that what `lower` gives an expression is a lowering of it, and says
nothing of the expressions to which `lower` gives nothing, whose queries the link refuses. This
module proves the converse: `lower` gives every well-typed expression something, at the kind of its
type (`lower_accepts`).

`WT S lc Δ e T` is the typing of the expressions of Inox, whose variables have the types of `Δ`. Its
rules are those of `getType` in Inox, with two other sorts of premises. Those whose name starts with
`sig` say that the signature `S` names what the expression uses, such as the function that a call is
lowered to: the link is to give them for the names of its input. Those whose name starts with `gap`
say where the lowering isn't total yet, and an operation without a rule is a gap too.
-/

namespace Inox.Lowered

open Inox.Semantics

mutual
/-- Each kind is in itself. -/
theorem sub_refl : ∀ k : LK, Sub k k = true
  | .int | .prim | .any | .bool | .real | .str | .char | .unit | .rm | .truth => rfl
  | .data _ | .code _ | .wrap _ | .bv _ _ | .sbv _ | .fn _ _ | .fp _ _ => by simp [Sub]
  | .mset A e => by simp [Sub, optTyEq_refl, sub_refl e]
  | .mmap A B k w => by simp [Sub, optTyEq_refl, sub_refl k, sub_refl w]
  | .tuple ks => by simp [Sub, subs_refl ks]
  | .tupd _ ks => by simp [Sub, subs_refl ks]
/-- `sub_refl` of each kind. -/
theorem subs_refl : ∀ ks : List LK, Subs ks ks = true
  | [] => rfl
  | k :: ks => by simp [Subs, sub_refl k, subs_refl ks]
end

/-- A lowering of the kind `k` is one at this kind. -/
theorem atK_self (e : Expr) (k : LK) : atK (some (e, k)) k = some e := by
  simp [atK, sub_refl]

/-- The numbers, which arithmetic applies to. -/
inductive NumTy : Ty → Prop
  | int : NumTy .IntegerType
  | real : NumTy .RealType
  | bv (s : Bool) (w : Int) : NumTy (.BVType s w)

/-- The types whose values the comparisons order: the numbers and the characters. -/
inductive OrdTy : Ty → Prop
  | num {T : Ty} (h : NumTy T) : OrdTy T
  | char : OrdTy .CharType

/-- The operations of two numbers of a type that give a number of this type. -/
inductive ArithOp : (Expr → Expr → Expr) → Prop
  | plus : ArithOp .Plus
  | minus : ArithOp .Minus
  | times : ArithOp .Times
  | division : ArithOp .Division

/-- The operations of two integers or bit-vectors that give one of their type. -/
inductive RemOp : (Expr → Expr → Expr) → Prop
  | remainder : RemOp .Remainder
  | modulo : RemOp .Modulo

/-- The comparisons. -/
inductive OrdOp : (Expr → Expr → Expr) → Prop
  | lt : OrdOp .LessThan
  | gt : OrdOp .GreaterThan
  | le : OrdOp .LessEquals
  | ge : OrdOp .GreaterEquals

/-- The operations on the bits of two bit-vectors. -/
inductive BitwiseOp : (Expr → Expr → Expr) → Prop
  | and : BitwiseOp .BVAnd
  | or : BitwiseOp .BVOr
  | xor : BitwiseOp .BVXor
  | shl : BitwiseOp .BVShiftLeft
  | ashr : BitwiseOp .BVAShiftRight
  | lshr : BitwiseOp .BVLShiftRight

/-- The comparisons of floating-point numbers. -/
inductive FpCmpOp : (Expr → Expr → Expr) → FpCmp → Prop
  | eq : FpCmpOp .FPEquals .eq
  | lt : FpCmpOp .FPLessThan .lt
  | gt : FpCmpOp .FPGreaterThan .gt
  | le : FpCmpOp .FPLessEquals .le
  | ge : FpCmpOp .FPGreaterEquals .ge

/-- The tests of a floating-point number. -/
inductive FpClsOp : (Expr → Expr) → FPClass → Prop
  | zero : FpClsOp .FPIsZero .ZeroClass
  | inf : FpClsOp .FPIsInfinite .InfiniteClass
  | nan : FpClsOp .FPIsNaN .NaNClass
  | neg : FpClsOp .FPIsNegative .NegativeClass
  | pos : FpClsOp .FPIsPositive .PositiveClass
  | normal : FpClsOp .FPIsNormal .NormalClass
  | subnormal : FpClsOp .FPIsSubnormal .SubnormalClass

/-- The exact operations of floating-point numbers, and the rounded ones. -/
inductive FpUnOp : (Expr → Expr) → FpU → Prop
  | neg : FpUnOp .FPUMinus .neg
  | abs : FpUnOp .FPAbs .abs
inductive FpBinOp : (Expr → Expr → Expr) → FpB → Prop
  | min : FpBinOp .FPMin .min
  | max : FpBinOp .FPMax .max
inductive FpRUnOp : (Expr → Expr → Expr) → FpRU → Prop
  | sqrt : FpRUnOp .Sqrt .sqrt
  | round : FpRUnOp .FPRound .rti
inductive FpRBinOp : (Expr → Expr → Expr → Expr) → FpRB → Prop
  | add : FpRBinOp .FPAdd .add
  | sub : FpRBinOp .FPSub .sub
  | mul : FpRBinOp .FPMul .mul
  | div : FpRBinOp .FPDiv .div

/-- What a floating-point number is made from: the type of a number and the function that rounds it. -/
inductive FpOf (e s : Int) : Ty → FpFn → Prop
  | fp (e' s' : Int) : FpOf e s (.FPType e' s') (.cast e s e' s')
  | bv (sg : Bool) (w : Int) : FpOf e s (.BVType sg w) (.ofBv sg w e s)
  | real : FpOf e s .RealType (.ofReal e s)

/-- The literals of rounding modes. -/
inductive RmLit : Expr → Prop
  | rne : RmLit .RoundNearestTiesToEven
  | rna : RmLit .RoundNearestTiesToAway
  | rtp : RmLit .RoundTowardPositive
  | rtn : RmLit .RoundTowardNegative
  | rtz : RmLit .RoundTowardZero

/-- The key of a pair of a finite map. -/
def pairFst : ExprPair → Expr
  | .ExprPair a _ => a

/-- The value of a pair of a finite map. -/
def pairSnd : ExprPair → Expr
  | .ExprPair _ b => b

/-- The types of variables, with `T` for `x`. -/
def bindTy (Δ : Id → Option Ty) (x : Id) (T : Ty) : Id → Option Ty := fun z => if z = x then some T else Δ z

/-- A function that lowers expressions at each fuel: what a step of the lowering gives with what it
gives at a fuel, it gives at the next one. The lowering is one (`lower`), which also lowers
expressions that no step does, and the steps alone are another one (`lowerPlain`). -/
class LowerFn (S : LSig) (lc : outParam (List Param → Expr → Option Id))
    (L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)) : Prop where
  step : ∀ {n Γ e r}, bitsOf (shaped Γ e (lowerStep S lc (L n) Γ e)) = some r → L (n + 1) Γ e = some r

/-- The steps of the lowering alone. -/
def lowerPlain (S : LSig) (lc : List Param → Expr → Option Id) :
    Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)
  | 0, _, _ => none
  | n + 1, Γ, e => bitsOf (shaped Γ e (lowerStep S lc (lowerPlain S lc n) Γ e))

instance {S : LSig} {lc : List Param → Expr → Option Id} : LowerFn S lc (lower S lc) := ⟨lower_step⟩

instance {S : LSig} {lc : List Param → Expr → Option Id} : LowerFn S lc (lowerPlain S lc) := ⟨id⟩

/-- The invariant of the constructor `c`, whose fields are of the kinds `ks`, has a lowering, whatever
variables stand for the fields and whichever function lowers it. -/
def InvLw (S : LSig) (lc : List Param → Expr → Option Id) (c : Id) (ks : List LK) : Prop :=
  ∃ p fields B, S.invs c = some (p, fields, B) ∧ S.plainFields fields = true ∧ ∀ L, LowerFn S lc L →
    ∃ N, ∀ xs : List Id, xs.Nodup → xs.length = ks.length →
      ∀ n, N ≤ n → ∃ I, instInv c p fields (xs.map .Variable) 1000 B = some I ∧
        ∃ J, atK (L n (varsCtx xs ks) I) .prim = some J

/-- The expression `e` of Inox is of the type `T`, where its variables are of the types of `Δ`. -/
inductive WT (S : LSig) (lc : List Param → Expr → Option Id) : (Id → Option Ty) → Expr → Ty → Prop
  /-- Types of one kind differ in their refinements only. -/
  | conv {Δ e T T'} (he : WT S lc Δ e T) (hT : S.kindAt T = S.kindAt T') : WT S lc Δ e T'
  | var {Δ x T} (h : Δ x = some T) : WT S lc Δ (.Variable x) T
  | letE {Δ x a b T U} (hT : (S.kindAt T).isSome) (ha : WT S lc Δ a T)
      (hb : WT S lc (bindTy Δ x T) b U) : WT S lc Δ (.Let x a b) U
  | int {Δ} (i : Int) : WT S lc Δ (.IntegerLiteral i) .IntegerType
  | bool {Δ} (b : Bool) : WT S lc Δ (.BooleanLiteral b) .BooleanType
  | real {Δ} (a b : Int) : WT S lc Δ (.FractionLiteral a b) .RealType
  | unit {Δ} : WT S lc Δ .UnitLiteral .UnitType
  | char {Δ c} (h0 : 0 ≤ c) (h : c < 65536) : WT S lc Δ (.CharLiteral c) .CharType
  | str {Δ cs} (h : ∀ c ∈ cs, 0 ≤ c ∧ c < 196608) : WT S lc Δ (.StringLiteral cs) .StringType
  | bv {Δ s w x} (h : bvBitsOk w x = true) : WT S lc Δ (.BVLiteral s w x) (.BVType s w)
  | concat {Δ a b} (ha : WT S lc Δ a .StringType) (hb : WT S lc Δ b .StringType) :
      WT S lc Δ (.StringConcat a b) .StringType
  | substr {Δ a b c} (ha : WT S lc Δ a .StringType) (hb : WT S lc Δ b .IntegerType)
      (hc : WT S lc Δ c .IntegerType) : WT S lc Δ (.SubString a b c) .StringType
  | strlen {Δ a} (ha : WT S lc Δ a .StringType) : WT S lc Δ (.StringLength a) .IntegerType
  | arith {Δ o a b T} (ho : ArithOp o) (hT : NumTy T) (ha : WT S lc Δ a T) (hb : WT S lc Δ b T) :
      WT S lc Δ (o a b) T
  | rem {Δ o a b T} (ho : RemOp o) (hT : T = .IntegerType ∨ ∃ s w, T = .BVType s w)
      (ha : WT S lc Δ a T) (hb : WT S lc Δ b T) : WT S lc Δ (o a b) T
  | neg {Δ a T} (hT : NumTy T) (ha : WT S lc Δ a T) : WT S lc Δ (.UMinus a) T
  | ord {Δ o a b T} (ho : OrdOp o) (hT : OrdTy T) (ha : WT S lc Δ a T) (hb : WT S lc Δ b T) :
      WT S lc Δ (o a b) .BooleanType
  | bitwise {Δ o a b s w} (ho : BitwiseOp o) (ha : WT S lc Δ a (.BVType s w))
      (hb : WT S lc Δ b (.BVType s w)) : WT S lc Δ (o a b) (.BVType s w)
  | bvnot {Δ a s w} (ha : WT S lc Δ a (.BVType s w)) : WT S lc Δ (.BVNot a) (.BVType s w)
  | widen {Δ a s w v} (ha : WT S lc Δ a (.BVType s w)) (hw : 0 < w) (hv : w < v) :
      WT S lc Δ (.BVWideningCast a v) (.BVType s v)
  | narrow {Δ a s w v} (ha : WT S lc Δ a (.BVType s w)) (hv : 0 < v) (hw : v < w) :
      WT S lc Δ (.BVNarrowingCast a v) (.BVType s v)
  | toSigned {Δ a w} (ha : WT S lc Δ a (.BVType false w)) :
      WT S lc Δ (.BVUnsignedToSigned a) (.BVType true w)
  | toUnsigned {Δ a w} (ha : WT S lc Δ a (.BVType true w)) :
      WT S lc Δ (.BVSignedToUnsigned a) (.BVType false w)
  | toInt {Δ a s w} (ha : WT S lc Δ a (.BVType s w)) : WT S lc Δ (.BVToInt a) .IntegerType
  | ofInt {Δ a s w} (ha : WT S lc Δ a .IntegerType) (hw : 0 < w) :
      WT S lc Δ (.IntToBV w s a) (.BVType s w)
  | not {Δ a} (ha : WT S lc Δ a .BooleanType) : WT S lc Δ (.Not a) .BooleanType
  | and {Δ es} (h : ∀ e ∈ es, WT S lc Δ e .BooleanType) : WT S lc Δ (.And es) .BooleanType
  | or {Δ es} (h : ∀ e ∈ es, WT S lc Δ e .BooleanType) : WT S lc Δ (.Or es) .BooleanType
  | implies {Δ a b} (ha : WT S lc Δ a .BooleanType) (hb : WT S lc Δ b .BooleanType) :
      WT S lc Δ (.Implies a b) .BooleanType
  | ite {Δ c a b T} (hc : WT S lc Δ c .BooleanType)
      (ha : WT S lc Δ a T) (hb : WT S lc Δ b T) : WT S lc Δ (.IfExpr c a b) T
  /-- An error has the type of the other branch. -/
  | iteErrorL {Δ c b T} (hc : WT S lc Δ c .BooleanType) (hb : WT S lc Δ b T) :
      WT S lc Δ (.IfExpr c .Error b) T
  | iteErrorR {Δ c a T} (hc : WT S lc Δ c .BooleanType) (ha : WT S lc Δ a T) :
      WT S lc Δ (.IfExpr c a .Error) T
  | assume {Δ p a T} (hp : WT S lc Δ p .BooleanType) (ha : WT S lc Δ a T) : WT S lc Δ (.Assume p a) T
  | tuple {Δ es Ts} (hl : es.length = Ts.length)
      (h : ∀ (i : Nat) (hi : i < es.length), WT S lc Δ es[i] (Ts[i]'(hl ▸ hi))) :
      WT S lc Δ (.Tuple es) (.TupleType Ts)
  | select {Δ a Ts i T} (sigT : (S.kindAt (.TupleType Ts)).isSome) (ha : WT S lc Δ a (.TupleType Ts))
      (hi : 0 < i) (hT : Ts[(i - 1).toNat]? = some T) : WT S lc Δ (.TupleSelect a i) T
  /-- An equality of two values of a type whose values the lowering tells apart. -/
  | eq {Δ a b T} (gapEq : ∃ k, S.kindAt T = some k ∧ S.eqOk k.weak = true) (ha : WT S lc Δ a T)
      (hb : WT S lc Δ b T) : WT S lc Δ (.Equals a b) .BooleanType
  | call {Δ f tps es g ks} {Ts : List Ty} {T : Ty} {k : LK} (sig : S.funAt f tps = some (g, ks, k))
      (sigT : S.kindAt T = some k) (hl : es.length = Ts.length) (hl' : es.length = ks.length)
      (sigK : ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length), S.kindAt Ts[i] = some ks[i])
      (h : ∀ (i : Nat) (hi : i < es.length), WT S lc Δ es[i] (Ts[i]'(hl ▸ hi))) :
      WT S lc Δ (.FunctionInvocation f tps es) T
  /-- An application of a function value, whose type has a function that applies the codes of its
  values. -/
  | app {Δ f es g ks} {Ts : List Ty} {F T : Ty} {k : LK} (hf : WT S lc Δ f F)
      (sigF : S.kindAt F = some (.code g)) (sig : S.apps g = some (ks, k))
      (sigT : S.kindAt T = some k) (hl : es.length = Ts.length) (hl' : es.length = ks.length)
      (sigK : ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length), S.kindAt Ts[i] = some ks[i])
      (h : ∀ (i : Nat) (hi : i < es.length), WT S lc Δ es[i] (Ts[i]'(hl ▸ hi))) :
      WT S lc Δ (.Application f es) T
  /-- A call of an uninterpreted function. -/
  | unint {Δ f tps es c g ks} {Ts : List Ty} {T : Ty} {k : LK}
      (sigU : (tps = [] ∧ S.unints f = some (c, g)) ∨ ((tps = [] → S.unints f = none) ∧ S.unintAt f tps = some (c, g)))
      (sig : S.apps g = some (ks, k))
      (sigT : S.kindAt T = some k) (hl : es.length = Ts.length) (hl' : es.length = ks.length)
      (sigK : ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length), S.kindAt Ts[i] = some ks[i])
      (h : ∀ (i : Nat) (hi : i < es.length), WT S lc Δ es[i] (Ts[i]'(hl ▸ hi))) :
      WT S lc Δ (.UninterpretedCall f tps es) T
  /-- A lambda, which the query has a constant for, whose arguments are the variables that the lambda
  captures. -/
  | lam {Δ ps b c T k} (sigC : lc ps b = some c) (sig : S.lamOf c (.Lambda ps b) = some k)
      (sigT : S.kindAt T = some k)
      (hfree : ∀ p ∈ S.lamArgs c, occurs_free p.1 (.Lambda ps b) = true)
      (sigK : ∀ p ∈ S.lamArgs c, ∃ U, Δ p.1 = some U ∧ S.kindAt U = some (S.lamKind c p.1)) :
      WT S lc Δ (.Lambda ps b) T
  | adt {Δ c tps es c' s ks} {Ts : List Ty} {T : Ty} (hq : S.absAt c tps = none)
      (gapInv : (S.isPartial && (S.invs c).isSome) = false) (sig : S.ctorAt c tps = some c')
      (sigS : S.kindsAt c tps = some (s, ks)) (sigT : S.kindAt T = some (.data s))
      (hl : es.length = Ts.length) (hl' : es.length = ks.length)
      (sigK : ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length), S.kindAt Ts[i] = some ks[i])
      (h : ∀ (i : Nat) (hi : i < es.length), WT S lc Δ es[i] (Ts[i]'(hl ▸ hi))) :
      WT S lc Δ (.ADT c tps es) T
  /-- A construction of a constructor with an invariant, which the lowering checks under partial
  functions. -/
  | adtInv {Δ c tps es c' s ks} {Ts : List Ty} {T : Ty} (hq : S.absAt c tps = none)
      (hp : S.isPartial = true) (sigI : InvLw S lc c ks) (sig : S.ctorAt c tps = some c')
      (sigS : S.kindsAt c tps = some (s, ks)) (sigT : S.kindAt T = some (.data s))
      (hl : es.length = Ts.length) (hl' : es.length = ks.length)
      (sigK : ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length), S.kindAt Ts[i] = some ks[i])
      (h : ∀ (i : Nat) (hi : i < es.length), WT S lc Δ es[i] (Ts[i]'(hl ▸ hi))) :
      WT S lc Δ (.ADT c tps es) T
  /-- A construction of a value of a quotient. -/
  | quot {Δ c tps a g s k} {U T : Ty} (sig : S.absAt c tps = some (g, s, k))
      (gapInv : (S.isPartial && (S.invs c).isSome) = false)
      (sigC : (S.ctors c (erase_all (tps.map (tyAt S.tenv)))).isSome = true)
      (sigT : S.kindAt T = some (.data s))
      (sigK : S.kindAt U = some k) (ha : WT S lc Δ a U) : WT S lc Δ (.ADT c tps [a]) T
  | sel {Δ a f f' s kf T U} (ha : WT S lc Δ a T) (sigS : S.kindAt T = some (.data s))
      (hq : S.quotf f = false) (sig : S.fields s f = some f') (sigK : S.fieldKinds s f = some kf)
      (sigT : S.kindAt U = some kf) : WT S lc Δ (.ADTSelector a f) U
  | isCtor {Δ a c c' s T} (ha : WT S lc Δ a T) (sigS : S.kindAt T = some (.data s))
      (sig : S.ctors c (S.dtargs s) = some c') : WT S lc Δ (.IsConstructor a c) .BooleanType
  | set {Δ es A} (gapEl : ∃ k, S.kindAt A = some k ∧ S.insOk k = true)
      (h : ∀ e ∈ es, WT S lc Δ e A) : WT S lc Δ (.FiniteSet es A) (.SetType A)
  | setAdd {Δ t a A} (gapEl : ∃ k, S.kindAt A = some k ∧ S.insOk k = true)
      (ht : WT S lc Δ t (.SetType A)) (ha : WT S lc Δ a A) : WT S lc Δ (.SetAdd t a) (.SetType A)
  | elem {Δ t a A} (gapEl : ∃ k, S.kindAt A = some k ∧ S.clOk k = true)
      (ha : WT S lc Δ a A) (ht : WT S lc Δ t (.SetType A)) :
      WT S lc Δ (.ElementOfSet a t) .BooleanType
  | subset {Δ a b A} (gapEl : ∃ k, S.kindAt A = some k ∧ S.clOk k.weak = true)
      (ha : WT S lc Δ a (.SetType A)) (hb : WT S lc Δ b (.SetType A)) :
      WT S lc Δ (.SubsetOf a b) .BooleanType
  | union {Δ a b A} (gapEl : ∃ k, S.kindAt A = some k ∧ S.insOk k = true)
      (ha : WT S lc Δ a (.SetType A)) (hb : WT S lc Δ b (.SetType A)) :
      WT S lc Δ (.SetUnion a b) (.SetType A)
  | inter {Δ a b A} (gapEl : ∃ k, S.kindAt A = some k ∧ S.clOk k = true)
      (ha : WT S lc Δ a (.SetType A)) (hb : WT S lc Δ b (.SetType A)) :
      WT S lc Δ (.SetIntersection a b) (.SetType A)
  | diff {Δ a b A} (gapEl : ∃ k, S.kindAt A = some k ∧ S.clOk k = true)
      (ha : WT S lc Δ a (.SetType A)) (hb : WT S lc Δ b (.SetType A)) :
      WT S lc Δ (.SetDifference a b) (.SetType A)
  /-- A finite map, whose pairs are inserted in the constant map of its default value. -/
  | map {Δ ps d A B g} (sig : S.constOf A B = some g)
      (sigC : (S.consts g && (S.constKey g).any (S.keyTyB (S.storedTy A))) = true)
      (sigB : (S.kindAt B).isSome)
      (gapKey : ∃ k, S.kindAt A = some k ∧ (ps ≠ [] → elK S.eqSorts k = true))
      (hd : WT S lc Δ d B)
      (hx : ∀ (i : Nat) (hi : i < ps.length), WT S lc Δ (pairFst ps[i]) A)
      (hy : ∀ (i : Nat) (hi : i < ps.length), WT S lc Δ (pairSnd ps[i]) B) :
      WT S lc Δ (.FiniteMap ps d A B) (.MapType A B)
  | get {Δ m x A B} (gapKey : ∃ k, S.kindAt A = some k ∧ elK S.eqSorts k = true)
      (hm : WT S lc Δ m (.MapType A B)) (hx : WT S lc Δ x A) : WT S lc Δ (.MapApply m x) B
  | upd {Δ m x y A B} (gapKey : ∃ k, S.kindAt A = some k ∧ elK S.eqSorts k = true)
      (hm : WT S lc Δ m (.MapType A B)) (hx : WT S lc Δ x A) (hy : WT S lc Δ y B) :
      WT S lc Δ (.MapUpdated m x y) (.MapType A B)
  | merge {Δ t a b A B g} (gapKey : ∃ kk w, S.kindAt A = some kk ∧ S.kindAt B = some w ∧
        kk.key = true ∧ w.key = true ∧ S.mergeOf kk w = some g ∧ S.merges g kk = true ∧
        tabAtB (S.storedTy A) kk = false)
      (ht : WT S lc Δ t (.SetType A)) (ha : WT S lc Δ a (.MapType A B))
      (hb : WT S lc Δ b (.MapType A B)) : WT S lc Δ (.MapMerge t a b) (.MapType A B)
  | rm {Δ e} (h : RmLit e) : WT S lc Δ e .RoundingModeType
  | fp {Δ e s x} (h : bvBitsOk (e + s) (fp_canonical e s x) = true) :
      WT S lc Δ (.FPLiteral e s x) (.FPType e s)
  | fpCmp {Δ o c a b e s g} (ho : FpCmpOp o c) (sig : fpLookup S (.cmp c e s) = some g)
      (ha : WT S lc Δ a (.FPType e s)) (hb : WT S lc Δ b (.FPType e s)) :
      WT S lc Δ (o a b) .BooleanType
  | fpCls {Δ o c a e s g} (ho : FpClsOp o c) (sig : fpLookup S (.cls c e s) = some g)
      (ha : WT S lc Δ a (.FPType e s)) : WT S lc Δ (o a) .BooleanType
  | fpUn {Δ o u a e s g} (ho : FpUnOp o u) (he : 1 ≤ e) (hs : 2 ≤ s)
      (sig : fpLookup S (.un u e s) = some g) (ha : WT S lc Δ a (.FPType e s)) :
      WT S lc Δ (o a) (.FPType e s)
  | fpBin {Δ o u a b e s g} (ho : FpBinOp o u) (he : 1 ≤ e) (hs : 2 ≤ s)
      (sig : fpLookup S (.bin u e s) = some g) (ha : WT S lc Δ a (.FPType e s))
      (hb : WT S lc Δ b (.FPType e s)) : WT S lc Δ (o a b) (.FPType e s)
  | fpRUn {Δ o u r a e s g} (ho : FpRUnOp o u) (he : 1 ≤ e) (hs : 2 ≤ s)
      (sig : fpLookup S (.run u e s) = some g) (hr : WT S lc Δ r .RoundingModeType)
      (ha : WT S lc Δ a (.FPType e s)) : WT S lc Δ (o r a) (.FPType e s)
  | fpRBin {Δ o u r a b e s g} (ho : FpRBinOp o u) (he : 1 ≤ e) (hs : 2 ≤ s)
      (sig : fpLookup S (.rbin u e s) = some g) (hr : WT S lc Δ r .RoundingModeType)
      (ha : WT S lc Δ a (.FPType e s)) (hb : WT S lc Δ b (.FPType e s)) :
      WT S lc Δ (o r a b) (.FPType e s)
  | fpFma {Δ r a b c e s g} (he : 1 ≤ e) (hs : 2 ≤ s)
      (sig : fpLookup S (.fma e s) = some g) (hr : WT S lc Δ r .RoundingModeType)
      (ha : WT S lc Δ a (.FPType e s)) (hb : WT S lc Δ b (.FPType e s))
      (hc : WT S lc Δ c (.FPType e s)) : WT S lc Δ (.FPFMA r a b c) (.FPType e s)
  | fpCast {Δ r a e s T f g} (hf : FpOf e s T f) (he : 1 ≤ e) (hs : 2 ≤ s)
      (sig : fpLookup S f = some g) (hr : WT S lc Δ r .RoundingModeType) (ha : WT S lc Δ a T) :
      WT S lc Δ (.FPCast e s r a) (.FPType e s)
  | fpBits {Δ a e s sg g} (he : 1 ≤ e) (hs : 2 ≤ s) (sig : fpLookup S (.fromBits e s) = some g)
      (ha : WT S lc Δ a (.BVType sg (e + s))) : WT S lc Δ (.FPFromBinary e s a) (.FPType e s)
  | fpReal {Δ a e s g} (sig : fpLookup S (.toReal e s) = some g)
      (ha : WT S lc Δ a (.FPType e s)) : WT S lc Δ (.FPToReal a) .RealType
  | fpBv {Δ r a e s w sg g} (he : 1 ≤ e) (hs : 2 ≤ s) (hw : 0 < w)
      (sig : fpLookup S (.toBv sg w e s) = some g) (hr : WT S lc Δ r .RoundingModeType)
      (ha : WT S lc Δ a (.FPType e s)) : WT S lc Δ (.FPToBV w sg r a) (.BVType sg w)

/-- The variables are lowered at the kinds of their types: what the lowering reads of what a variable
is lowered to (`bitsOf`) is of the kind of its type. A variable may be lowered at another kind that the
lowering reads as that one, as the link lowers one of signed bit-vectors to the signed view of the bits
of a variable of the query (`.bv true w`), which the lowering reads as these bits (`.sbv w`). -/
def CtxAt (S : LSig) (Δ : Id → Option Ty) (Γ : Id → Option (Expr × LK)) : Prop :=
  ∀ x T, Δ x = some T → ∃ r e' k, Γ x = some r ∧ bitsOf (some r) = some (e', k) ∧ S.kindAt T = some k

/-- `L`, with enough fuel, gives `e` something of the kind `k`, however the variables of the types
of `Δ` are lowered. -/
def Lw (S : LSig) (_lc : List Param → Expr → Option Id)
    (L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK))
    (Δ : Id → Option Ty) (e : Expr) (k : LK) : Prop :=
  ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ n, N ≤ n → ∃ e', L n Γ e = some (e', k)

theorem Lw.step {S : LSig} {lc : List Param → Expr → Option Id}
    {L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)} [LowerFn S lc L]
    {Δ : Id → Option Ty} {e : Expr} {k : LK} (N : Nat) (h : ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (L m) Γ e)) = some (e', k)) : Lw S lc L Δ e k :=
  ⟨N + 1, fun Γ hΓ n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e', h⟩ := h Γ hΓ m (by omega)
    exact ⟨e', LowerFn.step (lc := lc) h⟩⟩

theorem bitsOf_self {e : Expr} {k : LK} (h : ∀ w, k ≠ .bv true w) :
    bitsOf (some (e, k)) = some (e, k) := by
  unfold bitsOf
  split
  · next h' => cases h'; exact absurd rfl (h _)
  · rfl

section
variable {S : LSig} {lc : List Param → Expr → Option Id} {Δ : Id → Option Ty}
  {L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)} [LowerFn S lc L]
  {Γ : Id → Option (Expr × LK)}

theorem Lw.leaf {e e' : Expr} {k : LK}
    (h : ∀ Γ m, bitsOf (shaped Γ e (lowerStep S lc (L m) Γ e)) = some (e', k)) :
    Lw S lc L Δ e k := .step 0 fun Γ _ m _ => ⟨e', h Γ m⟩

theorem Lw.un {e a : Expr} {ka k : LK} (ha : Lw S lc L Δ a ka)
    (h : ∀ Γ m a', L m Γ a = some (a', ka) → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (L m) Γ e)) = some (e', k)) : Lw S lc L Δ e k := by
  obtain ⟨N, ha⟩ := ha
  exact .step N fun Γ hΓ m hm => let ⟨a', ha⟩ := ha Γ hΓ m hm; h Γ m a' ha

theorem Lw.bin {e a b : Expr} {ka kb k : LK} (ha : Lw S lc L Δ a ka) (hb : Lw S lc L Δ b kb)
    (h : ∀ Γ m a' b', L m Γ a = some (a', ka) → L m Γ b = some (b', kb) → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (L m) Γ e)) = some (e', k)) : Lw S lc L Δ e k := by
  obtain ⟨N, ha⟩ := ha
  obtain ⟨M, hb⟩ := hb
  exact .step (N + M) fun Γ hΓ m hm =>
    let ⟨a', ha⟩ := ha Γ hΓ m (by omega); let ⟨b', hb⟩ := hb Γ hΓ m (by omega)
    h Γ m a' b' ha hb

theorem Lw.ter {e a b c : Expr} {ka kb kc k : LK} (ha : Lw S lc L Δ a ka) (hb : Lw S lc L Δ b kb)
    (hc : Lw S lc L Δ c kc)
    (h : ∀ Γ m a' b' c', L m Γ a = some (a', ka) → L m Γ b = some (b', kb) →
      L m Γ c = some (c', kc) → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (L m) Γ e)) = some (e', k)) : Lw S lc L Δ e k := by
  obtain ⟨N, ha⟩ := ha
  obtain ⟨M, hb⟩ := hb
  obtain ⟨P, hc⟩ := hc
  exact .step (N + M + P) fun Γ hΓ m hm =>
    let ⟨a', ha⟩ := ha Γ hΓ m (by omega); let ⟨b', hb⟩ := hb Γ hΓ m (by omega)
    let ⟨c', hc⟩ := hc Γ hΓ m (by omega); h Γ m a' b' c' ha hb hc

/-- The kind of the bit-vectors of the signedness `s` and of the width `w`. -/
def bvK (s : Bool) (w : Int) : LK := if s then .sbv w else .bv false w

theorem kindAt_bv (s : Bool) (w : Int) : S.kindAt (.BVType s w) = some (bvK s w) := by
  cases s <;> rfl

/-- What an operation on primitive values gives a value of the kind `bvK s w` from is its bits, or
its signed view. -/
theorem atK_bvK {a' : Expr} {s : Bool} {w : Int} {k : LK} (hk : k = .prim ∨ k = .any) :
    ∃ e', atK (some (a', bvK s w)) k = some e' := by
  rcases hk with rfl | rfl <;> cases s <;> simp [bvK, atK, Sub]

theorem opK_cases (S : LSig) : opK S = .prim ∨ opK S = .any := by
  unfold opK; split <;> simp

theorem signedPrim_bvK (a' : Expr) (s : Bool) (w : Int) :
    ∃ r, signedPrim (some (a', bvK s w)) = r ∧ (s = true → r = some a') := by
  refine ⟨_, rfl, fun h => ?_⟩
  subst h; simp [signedPrim, bvK, atK, Sub]

/-- What an operation gives as a primitive value, at the kind of the bit-vectors of its operand. -/
theorem bitsOf_shaped_bv (e' e : Expr) (s : Bool) (w : Int) (h : s = true → ∃ a, e' = .BVUnsignedToSigned a) :
    ∃ e'', bitsOf (shaped Γ e (some (e', .bv s w))) = some (e'', bvK s w) := by
  cases s with
  | false => exact ⟨e', bitsOf_self (by simp)⟩
  | true => obtain ⟨a, rfl⟩ := h rfl; exact ⟨a, rfl⟩

/-- An operation that gives a kind that isn't that of any primitive value, nor a signed view. -/
theorem out_self (e' e : Expr) {k : LK} (hk : k ≠ .prim) (h : ∀ w, k ≠ .bv true w) :
    bitsOf (shaped Γ e (some (e', k))) = some (e', k) := by
  have : shaped Γ e (some (e', k)) = some (e', k) := by
    unfold shaped; split
    · next h' => cases h'; exact absurd rfl hk
    · rfl
  rw [this, bitsOf_self h]

/-- An operation whose Boolean value is given as a primitive one. -/
theorem out_bool (e' : Expr) {e : Expr} (h : shapeK Γ e = some .bool) :
    bitsOf (shaped Γ e (some (e', .prim))) = some (e', .bool) := by
  simp [shaped, h, bitsOf]

theorem bvK_ne (s : Bool) (w : Int) : bvK s w ≠ .prim ∧ ∀ w', bvK s w ≠ .bv true w' := by
  cases s <;> simp [bvK]

theorem atK_opK {a' : Expr} {T : Ty} (hT : NumTy T) {k : LK} (hk : S.kindAt T = some k) :
    ∃ e', atK (some (a', k)) (opK S) = some e' := by
  cases hT with
  | int => cases hk; rcases opK_cases S with h | h <;> simp [h, atK, Sub]
  | real => cases hk; rcases opK_cases S with h | h <;> simp [h, atK, Sub]
  | bv s w => rw [kindAt_bv] at hk; cases hk; exact atK_bvK (opK_cases S)

/-- Two bit-vectors are neither integers nor real numbers. -/
theorem not_bin2_bv {s : Bool} {w : Int} {a' b' : Expr} (o : Expr → Expr → Expr) :
    bin2 (some (a', bvK s w)) (some (b', bvK s w)) .int .int o .int = none ∧
    bin2 (some (a', bvK s w)) (some (b', bvK s w)) .real .real o .real = none ∧
    notIntReal (some (a', bvK s w)) = true := by
  cases s <;> simp [bvK, bin2, atK, Sub, notIntReal]

theorem lowers_bvDiv {s : Bool} {w : Int} {a' b' : Expr} (e : Expr) (o : Expr → Expr → Expr) :
    ∃ e', bitsOf (shaped Γ e (opBvK (some (a', bvK s w)) (none, none)
      (match signedPrim (some (a', bvK s w)) with
      | some a0 => (atK (some (b', bvK s w)) (opK S)).map fun b' =>
        (.BVUnsignedToSigned (.BVSignedToUnsigned (o (.BVUnsignedToSigned a0) b')), .prim)
      | none => bin2 (some (a', bvK s w)) (some (b', bvK s w)) (opK S) (opK S) o .prim))) =
      some (e', bvK s w) := by
  obtain ⟨a1, ha1⟩ := atK_bvK (a' := a') (s := s) (w := w) (opK_cases S)
  obtain ⟨b1, hb1⟩ := atK_bvK (a' := b') (s := s) (w := w) (opK_cases S)
  obtain ⟨r, hr, hs⟩ := signedPrim_bvK a' s w
  rw [hr, hb1]
  have ho : ∀ x, opBvK (some (a', bvK s w)) (none, none) (some (x, .prim)) = some (x, .bv s w) := by
    intro x; cases s <;> rfl
  cases r with
  | some a0 => simp only [Option.map_some, ho]; exact bitsOf_shaped_bv _ _ _ _ fun _ => ⟨_, rfl⟩
  | none =>
    simp only [bin2, ha1, hb1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ho]
    exact bitsOf_shaped_bv _ _ _ _ fun h => by cases hs h

theorem lowers_arith {o : Expr → Expr → Expr} (ho : ArithOp o) {T : Ty} (hT : NumTy T) {a b : Expr}
    {k : LK} (hk : S.kindAt T = some k) (ha : Lw S lc L Δ a k) (hb : Lw S lc L Δ b k) :
    Lw S lc L Δ (o a b) k := by
  refine ha.bin hb fun Γ m a' b' ha hb => ?_
  cases hT with
  | int => cases hk; cases ho <;> simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  | real => cases hk; cases ho <;> simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  | bv s w =>
    rw [kindAt_bv] at hk; cases hk
    cases ho
    case division =>
      have h := lowers_bvDiv (S := S) (Γ := Γ) (s := s) (w := w) (a' := a') (b' := b')
        (.Division a b) .Division
      obtain ⟨h1, h2, h3⟩ := not_bin2_bv (s := s) (w := w) (a' := a') (b' := b') .Division
      obtain ⟨-, -, h4⟩ := not_bin2_bv (s := s) (w := w) (a' := b') (b' := b') .Division
      simp only [lowerStep, ha, hb, h1, h2, h3, h4, Bool.and_self, ite_true]
      exact h
    all_goals cases s <;>
      simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf, bvK, notIntReal, lowerBvBin, asSbv]

theorem lowers_rem {o : Expr → Expr → Expr} (ho : RemOp o) {T : Ty}
    (hT : T = .IntegerType ∨ ∃ s w, T = .BVType s w) {a b : Expr}
    {k : LK} (hk : S.kindAt T = some k) (ha : Lw S lc L Δ a k) (hb : Lw S lc L Δ b k) :
    Lw S lc L Δ (o a b) k := by
  refine ha.bin hb fun Γ m a' b' ha hb => ?_
  rcases hT with rfl | ⟨s, w, rfl⟩
  · cases hk; cases ho <;> simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  · rw [kindAt_bv] at hk; cases hk
    have h := lowers_bvDiv (S := S) (Γ := Γ) (s := s) (w := w) (a' := a') (b' := b') (o a b) o
    obtain ⟨h1, -, h3⟩ := not_bin2_bv (s := s) (w := w) (a' := a') (b' := b') o
    obtain ⟨-, -, h4⟩ := not_bin2_bv (s := s) (w := w) (a' := b') (b' := b') o
    cases ho <;>
      (simp only [lowerStep, ha, hb, h1, h3, h4, Bool.and_self, ite_true]; exact h)

theorem lowers_neg {T : Ty} (hT : NumTy T) {a : Expr} {k : LK} (hk : S.kindAt T = some k)
    (ha : Lw S lc L Δ a k) : Lw S lc L Δ (.UMinus a) k := by
  refine ha.un fun Γ m a' ha => ?_
  cases hT with
  | int => cases hk; simp [lowerStep, ha, shaped, bitsOf]
  | real => cases hk; simp [lowerStep, ha, shaped, bitsOf]
  | bv s w => rw [kindAt_bv] at hk; cases hk; cases s <;> simp [lowerStep, ha, bvK, shaped, bitsOf]

theorem lowerOrd_num {a' b' : Expr} {T : Ty} (hT : OrdTy T) {k : LK} (hk : S.kindAt T = some k)
    (mk : Expr → Expr → Expr) :
    ∃ e', lowerOrd (some (a', k)) (some (b', k)) (opK S) mk = some (e', .prim) := by
  cases hT with
  | char => cases hk; exact ⟨_, rfl⟩
  | num hT =>
    obtain ⟨a1, ha1⟩ := atK_opK (S := S) (a' := a') hT hk
    obtain ⟨b1, hb1⟩ := atK_opK (S := S) (a' := b') hT hk
    unfold lowerOrd
    split
    · exact ⟨_, rfl⟩
    · exact ⟨mk a1 b1, by simp [bin2, ha1, hb1]⟩

theorem lowers_ord {o : Expr → Expr → Expr} (ho : OrdOp o) {T : Ty} (hT : OrdTy T) {a b : Expr}
    {k : LK} (hk : S.kindAt T = some k) (ha : Lw S lc L Δ a k) (hb : Lw S lc L Δ b k) :
    Lw S lc L Δ (o a b) .bool ∧ Lw S lc L Δ (.Not (o a b)) .bool := by
  refine ⟨ha.bin hb fun Γ m a' b' ha hb => ?_, ha.bin hb fun Γ m a' b' ha hb => ?_⟩ <;>
    (obtain ⟨e1, h1⟩ := lowerOrd_num (S := S) (a' := a') (b' := b') hT hk .LessThan
     obtain ⟨e2, h2⟩ := lowerOrd_num (S := S) (a' := a') (b' := b') hT hk .GreaterThan
     obtain ⟨e3, h3⟩ := lowerOrd_num (S := S) (a' := a') (b' := b') hT hk .LessEquals
     obtain ⟨e4, h4⟩ := lowerOrd_num (S := S) (a' := a') (b' := b') hT hk .GreaterEquals
     cases ho <;> simp only [lowerStep, lowerNot, ha, hb, h1, h2, h3, h4] <;>
       exact ⟨_, out_bool _ rfl⟩)

theorem lowers_bitwise {o : Expr → Expr → Expr} (ho : BitwiseOp o) {a b : Expr} {s : Bool} {w : Int}
    (ha : Lw S lc L Δ a (bvK s w)) (hb : Lw S lc L Δ b (bvK s w)) : Lw S lc L Δ (o a b) (bvK s w) := by
  refine ha.bin hb fun Γ m a' b' ha hb => ?_
  cases ho <;> cases s <;>
    simp [lowerStep, ha, hb, shaped, bitsOf, bvK, lowerBvBin, asSbv]

theorem lowers_widen {a : Expr} {s : Bool} {w v : Int} (hv : 0 < v) (ha : Lw S lc L Δ a (bvK s w)) :
    Lw S lc L Δ (.BVWideningCast a v) (bvK s v) := by
  refine ha.un fun Γ m a' ha => ?_
  cases s <;> simp [lowerStep, ha, bvK, hv, shaped, bitsOf, opBvK, signedPrim, atK, Sub]

theorem lowers_narrow {a : Expr} {s : Bool} {w v : Int} (hv : 0 < v) (hw : v ≤ w)
    (ha : Lw S lc L Δ a (bvK s w)) : Lw S lc L Δ (.BVNarrowingCast a v) (bvK s v) := by
  refine ha.un fun Γ m a' ha => ?_
  cases s <;> simp [lowerStep, ha, bvK, hv, hw, shaped, bitsOf]

omit [LowerFn S lc L] in
/-- The lowerings of lists of Booleans. -/
theorem lowers_all {es : List Expr} (h : ∀ e ∈ es, Lw S lc L Δ e .bool) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es', anyAll (L m Γ) es = some es' := by
  induction es with
  | nil => exact ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | cons e es ih =>
    obtain ⟨N, hN⟩ := h e (by simp)
    obtain ⟨M, hM⟩ := ih fun e he => h e (by simp [he])
    refine ⟨N + M, fun Γ hΓ m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ m (by omega)
    exact ⟨e' :: es', by simp [anyAll, he, hes, atK, Sub]⟩

omit [LowerFn S lc L] in
/-- The lowerings of the components of a tuple. -/
theorem accepts_tuple : ∀ {es : List Expr} {ks : List LK} (_ : es.length = ks.length),
    (∀ (i : Nat) (h : i < es.length) (h' : i < ks.length), Lw S lc L Δ es[i] ks[i]) →
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es', lowerTuple (L m Γ) es = some (es', ks)
  | [], [], _, _ => ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | e :: es, k :: ks, hl, h => by
    obtain ⟨N, hN⟩ := h 0 (by simp) (by simp)
    obtain ⟨M, hM⟩ := accepts_tuple (es := es) (ks := ks) (by simpa using hl)
      fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2)
    refine ⟨N + M, fun Γ hΓ m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ m (by omega)
    simp only [List.getElem_cons_zero] at he
    exact ⟨e' :: es', by simp [lowerTuple, he, hes]⟩

/-- The kinds that the lowering gives types. -/
def TyK (k : LK) : Prop := k ≠ .prim ∧ k ≠ .any ∧ ∀ w, k ≠ .bv true w

theorem kindOfTy_tyK : ∀ {T : Ty} {k : LK}, kindOfTy S T = some k → TyK k
  | .RefinementType _ U _, _, h => kindOfTy_tyK (T := U) (by simpa only [kindOfTy] using h)
  | .BVType s w, _, h => by cases s <;> (simp [kindOfTy] at h; subst h; simp [TyK])
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h | .CharType, _, h
  | .UnitType, _, h | .FPType _ _, _, h | .RoundingModeType, _, h | .ADTType _ _, _, h => by
    simp [kindOfTy] at h; subst h; simp [TyK]
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .MapType _ _, _, h
  | .FunctionType _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp only [kindOfTy, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    first
      | (obtain ⟨_, _, rfl⟩ := h; simp [TyK])
      | (obtain ⟨_, _, _, _, rfl⟩ := h; simp [TyK])
  | .PropType, _, h | .BagType _, _, h => by simp [kindOfTy] at h

theorem kindsOfTys_get : ∀ {Ts : List Ty} {ks : List LK}, kindsOfTys S (instTys S.tenv Ts) = some ks →
    ks.length = Ts.length ∧ ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length),
      S.kindAt Ts[i] = some ks[i]
  | [], ks, h => by simp [instTys, kindsOfTys] at h; subst h; simp
  | T :: Ts, ks, h => by
    simp only [instTys, kindsOfTys, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, ks, hks, rfl⟩ := h
    obtain ⟨hl, hi⟩ := kindsOfTys_get hks
    refine ⟨by simp [hl], fun i h h' => ?_⟩
    cases i with
    | zero => exact hk
    | succ i => exact hi i (by simpa using h) (by simpa using h')

/-- A lowering at the kind of a type is read at that kind. -/
theorem bitsOf_kindAt {e' : Expr} {T : Ty} {k : LK} (hk : S.kindAt T = some k) :
    bitsOf (some (e', k)) = some (e', k) :=
  bitsOf_self (kindOfTy_tyK hk).2.2

/-- The variables lowered at the kinds of their types themselves are of `CtxAt`. -/
theorem CtxAt.of_exact (h : ∀ x T, Δ x = some T → ∃ e' k, Γ x = some (e', k) ∧ S.kindAt T = some k) :
    CtxAt S Δ Γ := by
  intro x T hx
  obtain ⟨e', k, he, hk⟩ := h x T hx
  exact ⟨(e', k), e', k, he, bitsOf_kindAt hk, hk⟩

/-- What the lowering reads at a kind of a type is left as it is by `shaped`. -/
theorem shaped_of_bitsOf {Γ : Id → Option (Expr × LK)} {e : Expr} {r : Expr × LK} {e' : Expr} {k : LK}
    (hb : bitsOf (some r) = some (e', k)) (hk : TyK k) : shaped Γ e (some r) = some r := by
  obtain ⟨a, ka⟩ := r
  cases ka
  case prim =>
    simp only [bitsOf, Option.some.injEq, Prod.mk.injEq] at hb
    exact absurd hb.2.symm hk.1
  all_goals rfl

theorem ctxAt_bind (hΓ : CtxAt S Δ Γ) {x : Id} {T : Ty} {e' : Expr} {k : LK}
    (hk : S.kindAt T = some k) : CtxAt S (bindTy Δ x T) (bindCtx Γ x (some (e', k))) := by
  intro z U hU
  unfold bindTy at hU
  unfold bindCtx
  split at hU
  · cases hU; exact ⟨(e', k), e', k, by simp_all, bitsOf_kindAt hk, hk⟩
  · next hz => simpa [hz] using hΓ z U hU

theorem isTab_weak (k : LK) : k.weak.isTab = k.isTab := by cases k <;> rfl

mutual
/-- A kind is in its `LK.weak`. -/
theorem sub_weak : ∀ k : LK, Sub k k.weak = true
  | .int | .prim | .any | .bool | .real | .str | .char | .unit | .rm | .truth => rfl
  | .data _ | .code _ | .wrap _ | .bv _ _ | .sbv _ | .fn _ _ | .fp _ _ => by simp [LK.weak, Sub]
  | .mset A e => by simp [LK.weak, Sub, sub_weak e]
  | .mmap A B k w => by simp [LK.weak, Sub, optTyEq_refl, sub_weak k, sub_weak w, tabAtB, isTab_weak]
  | .tuple ks => by simp [LK.weak, Sub, subs_weak ks]
  | .tupd _ ks => by simp [LK.weak, Sub, subs_weak ks]
/-- `sub_weak` of each kind. -/
theorem subs_weak : ∀ ks : List LK, Subs ks (LK.weaks ks) = true
  | [] => rfl
  | k :: ks => by simp [LK.weaks, Subs, sub_weak k, subs_weak ks]
end

/-- The lowering knows the stored type of the elements of a type whenever its instance is closed. -/
theorem storedTy_eq (A : Ty) : S.storedTy A = closedErase (instTy S.tenv A) := by
  simp [LSig.storedTy, storedAtB, optTyEq_refl]

theorem kindAt_set {A : Ty} {k : LK} (h : S.kindAt A = some k) :
    S.kindAt (.SetType A) = some (.mset (S.storedTy A) k) := by
  have h : kindOfTy S (instTy S.tenv A) = some k := h
  simp [LSig.kindAt, instTy, kindOfTy, h, storedTy_eq]

theorem kindAt_map {A B : Ty} {k w : LK} (h : S.kindAt A = some k) (h' : S.kindAt B = some w) :
    S.kindAt (.MapType A B) = some (.mmap (S.storedTy A) (S.storedTy B) k w) := by
  have h : kindOfTy S (instTy S.tenv A) = some k := h
  have h' : kindOfTy S (instTy S.tenv B) = some w := h'
  simp [LSig.kindAt, instTy, kindOfTy, h, h', storedTy_eq]

theorem kindAt_map_inv {A B : Ty} {k : LK} (h : S.kindAt (.MapType A B) = some k) :
    ∃ w, S.kindAt B = some w := by
  simp only [LSig.kindAt, instTy, kindOfTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, w, hw, _⟩ := h
  exact ⟨w, hw⟩

theorem setBinOp_same {ok : LK → Bool} {a' b' : Expr} {A : Option Ty} {k : LK}
    {mk : Expr → Expr → Expr} (h : ok k = true) :
    setBinOp ok (some (a', .mset A k)) (some (b', .mset A k)) mk = some (mk a' b', .mset A k) := by
  simp [setBinOp, LK.eqB_refl, h, bin2, atK, Sub, sub_refl, optTyEq_refl]

omit [LowerFn S lc L] in
/-- The lowerings of arguments at their kinds. -/
theorem lowers_args : ∀ {es : List Expr} {ks : List LK} (_ : es.length = ks.length),
    (∀ (i : Nat) (h : i < es.length) (h' : i < ks.length), Lw S lc L Δ es[i] ks[i]) →
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es', argsAt (L m Γ) es ks = some es'
  | [], [], _, _ => ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | e :: es, k :: ks, hl, h => by
    obtain ⟨N, hN⟩ := h 0 (by simp) (by simp)
    obtain ⟨M, hM⟩ := lowers_args (es := es) (ks := ks) (by simpa using hl)
      fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2)
    refine ⟨N + M, fun Γ hΓ m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ m (by omega)
    simp only [List.getElem_cons_zero] at he
    exact ⟨e' :: es', by simp [argsAt, he, hes, atK_self]⟩

theorem nthE_get : ∀ (es : List Expr) {i : Int}, 0 < i → (h : (i - 1).toNat < es.length) →
    nthE es i = some es[(i - 1).toNat]
  | [], _, _, h => by simp at h
  | e :: es, i, hi, h => by
    unfold nthE
    split
    · next h1 => subst h1; rfl
    · next h1 =>
      obtain ⟨j, hj⟩ : ∃ j, (i - 1).toNat = j + 1 := ⟨(i - 1).toNat - 1, by omega⟩
      have hj' : (i - 1 - 1).toNat = j := by omega
      rw [nthE_get es (i := i - 1) (by omega) (by simp at h; omega)]
      simp only [hj, hj', List.getElem_cons_succ]

theorem nthK_get : ∀ (ks : List LK) {i : Int}, 0 < i → (h : (i - 1).toNat < ks.length) →
    nthK ks i = some ks[(i - 1).toNat]
  | [], _, _, h => by simp at h
  | k :: ks, i, hi, h => by
    unfold nthK
    split
    · next h1 => subst h1; rfl
    · next h1 =>
      obtain ⟨j, hj⟩ : ∃ j, (i - 1).toNat = j + 1 := ⟨(i - 1).toNat - 1, by omega⟩
      have hj' : (i - 1 - 1).toNat = j := by omega
      rw [nthK_get ks (i := i - 1) (by omega) (by simp at h; omega)]
      simp only [hj, hj', List.getElem_cons_succ]

omit [LowerFn S lc L] in
/-- The insertions of the pairs of a finite map. -/
theorem lowers_pairs : ∀ {ps : List ExprPair} {kk w : LK},
    (∀ (i : Nat) (h : i < ps.length), Lw S lc L Δ (pairFst ps[i]) kk) →
    (∀ (i : Nat) (h : i < ps.length), Lw S lc L Δ (pairSnd ps[i]) w) →
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∀ acc, ∃ e',
      lowerMapPairs S (L m Γ) kk w acc ps = some e'
  | [], _, _, _, _ => ⟨0, fun _ _ _ _ acc => ⟨acc, rfl⟩⟩
  | .ExprPair x y :: ps, kk, w, hx, hy => by
    obtain ⟨N, hN⟩ := hx 0 (by simp)
    obtain ⟨M, hM⟩ := hy 0 (by simp)
    obtain ⟨P, hL⟩ := lowers_pairs (ps := ps) (fun i h => hx (i + 1) (by simpa using h))
      (fun i h => hy (i + 1) (by simpa using h))
    refine ⟨N + M + P, fun Γ hΓ m hm acc => ?_⟩
    obtain ⟨x', h1⟩ := hN Γ hΓ m (by omega)
    obtain ⟨y', h2⟩ := hM Γ hΓ m (by omega)
    obtain ⟨e', h3⟩ := hL Γ hΓ m (by omega) (.MapUpdated acc x' y')
    simp only [List.getElem_cons_zero, pairFst, pairSnd] at h1 h2
    exact ⟨e', by simp [lowerMapPairs, h1, h2, h3, atK_self]⟩

omit [LowerFn S lc L] in
/-- The lowerings of the keys, the values and the default of a finite map. -/
theorem lowers_pairArgs {d : Expr} : ∀ {ps : List ExprPair} {kk w : LK},
    (∀ (i : Nat) (h : i < ps.length), Lw S lc L Δ (pairFst ps[i]) kk) →
    (∀ (i : Nat) (h : i < ps.length), Lw S lc L Δ (pairSnd ps[i]) w) → Lw S lc L Δ d w →
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es',
      argsAt (L m Γ) (pairArgs ps ++ [d]) (pairKs kk w ps ++ [w]) = some es'
  | [], _, _, _, _, ⟨N, hd⟩ => ⟨N, fun Γ hΓ m hm => by
      obtain ⟨d', hd⟩ := hd Γ hΓ m hm
      exact ⟨[d'], by simp [pairArgs, pairKs, argsAt, hd, atK_self]⟩⟩
  | .ExprPair x y :: ps, kk, w, hx, hy, hd => by
    obtain ⟨N, hN⟩ := hx 0 (by simp)
    obtain ⟨M, hM⟩ := hy 0 (by simp)
    obtain ⟨P, hL⟩ := lowers_pairArgs (ps := ps) (fun i h => hx (i + 1) (by simpa using h))
      (fun i h => hy (i + 1) (by simpa using h)) hd
    refine ⟨N + M + P, fun Γ hΓ m hm => ?_⟩
    obtain ⟨x', h1⟩ := hN Γ hΓ m (by omega)
    obtain ⟨y', h2⟩ := hM Γ hΓ m (by omega)
    obtain ⟨es', h3⟩ := hL Γ hΓ m (by omega)
    simp only [List.getElem_cons_zero, pairFst, pairSnd] at h1 h2
    exact ⟨x' :: y' :: es', by simp [pairArgs, pairKs, argsAt, h1, h2, h3, atK_self]⟩

theorem lookup_zip_nodup {k : LK} {x : Id} : ∀ {xs : List Id} {ks : List LK}, xs.Nodup →
    (x, k) ∈ xs.zip ks → (xs.zip ks).lookup x = some k
  | y :: xs, k' :: ks, hn, h => by
    rw [List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have hne : x ≠ y := fun e => (List.nodup_cons.mp hn).1 (e ▸ (List.of_mem_zip h).1)
      have hb : (x == y) = false := by simpa using hne
      rw [List.lookup_cons, hb]
      exact lookup_zip_nodup (List.nodup_cons.mp hn).2 h

/-- The pairs of variables of the kinds of the keys and of the values have lowerings. -/
theorem lowers_pairVars {Γ : Id → Option (Expr × LK)} {kk w : LK} : ∀ {ps : List ExprPair}
    {ws : List Id}, ws.length = 2 * ps.length →
    (∀ p ∈ ws.zip (pairKs kk w ps), Γ p.1 = some (.Variable p.1, p.2)) → ∀ acc,
    ∃ m', lowerMapPairs S (varsRec Γ) kk w acc (pairVars ws) = some m'
  | [], [], _, _, acc => ⟨acc, rfl⟩
  | _ :: ps, x :: y :: ws, hl, h, acc => by
    simp only [pairKs, List.zip_cons_cons, List.forall_mem_cons] at h
    obtain ⟨m', hm⟩ := lowers_pairVars (ps := ps) (ws := ws) (by simp at hl; omega) h.2.2
      (.MapUpdated acc (.Variable x) (.Variable y))
    exact ⟨m', by simp [pairVars, lowerMapPairs, varsRec, h.1, h.2.1, atK_self, hm]⟩
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | _ :: _, [_], hl, _, _ => by simp at hl; omega

theorem lowerMapLet_some {rec : Expr → Option (Expr × LK)} {kk w : LK} {g : Id} {ps : List ExprPair}
    {d : Expr} {es' : List Expr}
    (h : argsAt rec (pairArgs ps ++ [d]) (pairKs kk w ps ++ [w]) = some es') :
    ∃ e', lowerMapLet S rec kk w g ps d = some e' := by
  have hlen := offVars_length es' (2 * ps.length + 1)
  have hnd := offVars_nodup es' (2 * ps.length + 1)
  cases hz : offVars es' (2 * ps.length + 1) with
  | nil => rw [hz] at hlen; simp at hlen
  | cons z ws =>
    rw [hz] at hlen hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    obtain ⟨m', hm⟩ := lowers_pairVars (S := S) (kk := kk) (w := w)
      (Γ := varsCtx (ws ++ [z]) (pairKs kk w ps ++ [w])) hlen
      (fun p hp => by
        have := lookup_zip_nodup (x := p.1) (k := p.2) (xs := ws ++ [z])
          (ks := pairKs kk w ps ++ [w]) ((List.perm_append_singleton z ws).nodup_iff.mpr hnd)
          (by rw [List.zip_append (by simp [hlen, pairKs_length])]; exact List.mem_append_left _ hp)
        simp [varsCtx, this])
      (.FunctionInvocation g [] [.Variable z])
    exact ⟨lets (ws ++ [z]) es' m', by
      simp only [lowerMapLet, h, hz, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

theorem fpToBvDirect_some {w e s : Int} {sg : Bool} {r' a' : Expr} {g : Id} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hw : 0 < w) (h : fpLookup S (.toBv sg w e s) = some g) :
    fpToBvDirect S w sg e s r' a' = some (.FunctionInvocation g [] [r', a'], bvK sg w) := by
  cases sg <;> simp [fpToBvDirect, he, hs, hw, h, bvK]

/-- The encoding of a conversion to bit-vectors is of the kind of the conversion. -/
theorem lowerFpToBvEnc_kind {w e s : Int} {sg : Bool} {r' a' e' : Expr} {k : LK}
    (h : lowerFpToBvEnc S w sg e s r' a' = some (e', k)) : k = bvK sg w := by
  simp only [lowerFpToBvEnc] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd, _, rfl⟩ := h
    unfold fpToBvDirect at hd
    split at hd
    · split at hd
      · split at hd <;> (cases hd; simp_all [bvK])
      · cases hd
    · cases hd
  · cases h

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) →
    ∃ l', l.mapM f = some l'
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl⟩ := mapM_some (l := l) fun x hx => h x (by simp [hx])
    exact ⟨b :: l', by simp [List.mapM_cons, hb, hl]⟩

theorem asSbv_none {e : Expr} {k : LK} (hk : TyK k) (h : ∀ w, k ≠ .sbv w) : asSbv (e, k) = none := by
  unfold asSbv
  split
  · next h' => cases h'; exact absurd rfl (h _)
  · next h' => cases h'; exact absurd rfl (hk.2.2 _)
  · rfl

theorem joinK_self (k : LK) : joinK k k = some k := by simp [joinK, sub_refl]

theorem lowerIte_errorL {rec : Expr → Option (Expr × LK)} {c' b b' : Expr} {k : LK}
    (hb : rec b = some (b', k)) : ∃ e', lowerIte rec c' .Error b = some (e', k) := by
  simp [lowerIte, hb]

theorem lowerIte_errorR {rec : Expr → Option (Expr × LK)} {c' a a' : Expr} {k : LK}
    (ha : rec a = some (a', k)) : ∃ e', lowerIte rec c' a .Error = some (e', k) := by
  unfold lowerIte
  split
  · simp [ha]
  · simp [ha]
  · next h => exact (h rfl).elim

/-- A conditional whose branches are of one kind. -/
theorem lowerIte_same {rec : Expr → Option (Expr × LK)} {c' a b a' b' : Expr} {k : LK} (hk : TyK k)
    (ha : rec a = some (a', k)) (hb : rec b = some (b', k)) :
    ∃ e', lowerIte rec c' a b = some (e', k) := by
  unfold lowerIte
  split
  · simp [hb]
  · simp [ha]
  · by_cases hs : ∃ w, k = .sbv w
    · obtain ⟨w, rfl⟩ := hs; simp [ha, hb, asSbv]
    · have h : ∀ e, asSbv (e, k) = none := fun e => asSbv_none hk fun w h => hs ⟨w, h⟩
      simp [ha, hb, h, joinK_self]

/-- Whether the lowering negates `e` as `lowerNot` does any other proposition. -/
def plainNot : Expr → Bool
  | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .And _
  | .Implies _ _ | .Tuple _ => false
  | _ => true

/-- `lower` gives the components of `e`, where it is the construction of a tuple, something of the
components of `k`. -/
def AccT (S : LSig) (lc : List Param → Expr → Option Id)
    (L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK))
    (Δ : Id → Option Ty) (e : Expr) (k : LK) :
    Prop :=
  ∀ es ks, e = .Tuple es → k = .tuple ks → es.length = ks.length ∧
    ∀ (i : Nat) (h : i < es.length) (h' : i < ks.length), Lw S lc L Δ es[i] ks[i]

/-- `lower` gives `e` something of the kind of the type `T`, its negation too where it is a Boolean,
and its components where it is a tuple. -/
def Acc (S : LSig) (lc : List Param → Expr → Option Id)
    (L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK))
    (Δ : Id → Option Ty) (e : Expr) (T : Ty) :
    Prop :=
  ∀ k, S.kindAt T = some k → Lw S lc L Δ e k ∧ (k = .bool → Lw S lc L Δ (.Not e) .bool) ∧ AccT S lc L Δ e k

theorem Acc.of {e : Expr} {T : Ty} (hp : plainNot e = true)
    (h : ∀ k, S.kindAt T = some k → Lw S lc L Δ e k) : Acc S lc L Δ e T := by
  intro k hk
  refine ⟨h k hk, ?_, fun es ks he => by subst he; cases hp⟩
  · rintro rfl
    exact (h _ hk).un fun Γ m a' ha => ⟨.Not a', by
      have hn : lowerNot (L m Γ) (opK S) e = un1 (L m Γ e) .any .Not .prim := by
        cases e <;> first | rfl | cases hp
      simp only [lowerStep, hn, ha, un1, atK, Sub]
      exact out_bool _ rfl⟩

omit [LowerFn S lc L] in
/-- The negations of the operands of a conjunction. -/
theorem lowers_negAll {es : List Expr} (h : ∀ e ∈ es, Lw S lc L Δ (.Not e) .bool) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es', negAll (L m Γ) es = some es' := by
  induction es with
  | nil => exact ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | cons e es ih =>
    obtain ⟨N, hN⟩ := h e (by simp)
    obtain ⟨M, hM⟩ := ih fun e he => h e (by simp [he])
    refine ⟨N + M, fun Γ hΓ m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ m (by omega)
    exact ⟨e' :: es', by simp [negAll, he, hes, atK, Sub]⟩

end

/-- **The lowering accepts every well-typed expression**: where the variables are lowered at the
kinds of their types, `lower` gives an expression of the type `T` something of the kind of `T`. -/
theorem lower_accepts {S : LSig} {lc : List Param → Expr → Option Id}
    {L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)} [LowerFn S lc L] {Δ : Id → Option Ty} {e : Expr}
    {T : Ty} (h : WT S lc Δ e T) : Acc S lc L Δ e T := by
  induction h with
  | conv he hT ih => intro k hk; exact ih k (hT ▸ hk)
  | var h =>
    refine .of rfl fun k hk => ?_
    refine .step 0 fun Γ hΓ m _ => ?_
    obtain ⟨r, e', k', he, hb, hk'⟩ := hΓ _ _ h
    cases hk.symm.trans hk'
    have := kindOfTy_tyK hk
    exact ⟨e', by simp only [lowerStep, he]; rw [shaped_of_bitsOf hb this]; exact hb⟩
  | @letE Δ x a b T U hUn _ _ iha ihb =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.mp hUn
    obtain ⟨N, ha⟩ := (iha _ hka).1
    obtain ⟨M, hb⟩ := (ihb _ hk).1
    refine .step (N + M) fun Γ hΓ m hm => ?_
    obtain ⟨a', ha⟩ := ha Γ hΓ m (by omega)
    obtain ⟨b', hb⟩ := hb _ (ctxAt_bind hΓ (e' := a') hka) m (by omega)
    have : ∃ e', lowerStep S lc (L m) Γ (.Let x a b) = some (e', k) := by
      cases hp : (S.strict && !totalB 1000 Γ a .any)
      · exact ⟨b', by simp only [lowerStep, hp, ha, hb, Bool.false_eq_true, ite_false,
          Option.bind_eq_bind, Option.bind_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse]⟩
      · refine ⟨.Let (offVar b') a' b', ?_⟩
        have hp' := LSig.strict_partial (Bool.and_eq_true_iff.mp hp).1
        cases a
        case Lambda => exact absurd (Bool.and_eq_true_iff.mp hp).2 (by simp [totalB, Sub])
        all_goals
          simp only [lowerStep, hp, ha, hb, ite_true, Option.bind_eq_bind, Option.bind_some,
            Option.bind_none, Option.pure_def, HOrElse.hOrElse, OrElse.orElse, Option.orElse]
          simp only [hp', ite_true]
    obtain ⟨e', h⟩ := this
    exact ⟨e', by rw [h]; exact out_self _ _ ht.1 ht.2.2⟩
  | int | bool | real | unit => refine .of rfl fun k hk => ?_; cases hk; exact .leaf fun _ _ => rfl
  | char h0 h => refine .of rfl fun k hk => ?_; cases hk; exact .leaf fun _ _ => by simp [lowerStep, h0, h, shaped, bitsOf]; rfl
  | @str _ cs h =>
    refine .of rfl fun k hk => ?_; cases hk
    have : (cs.all fun c => decide (0 ≤ c ∧ c < 196608)) = true :=
      List.all_eq_true.mpr fun c hc => decide_eq_true (h c hc)
    exact .leaf (e' := .StringLiteral cs) fun _ _ => by simp only [lowerStep, this, ite_true]; rfl
  | @bv _ s w x h =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    cases s <;> exact .leaf fun _ _ => by simp [lowerStep, h, shaped, bitsOf, bvK]; rfl
  | concat _ _ iha ihb =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.bin (ihb _ rfl).1 fun _ _ _ _ ha hb => by
      simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  | substr _ _ _ iha ihb ihc =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.ter (ihb _ rfl).1 (ihc _ rfl).1 fun _ _ _ _ _ ha hb hc => by
      simp [lowerStep, ha, hb, hc, substrAt, atK, Sub, shaped, bitsOf]
  | strlen _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by simp [lowerStep, ha, un1, atK, Sub, shaped, bitsOf]
  | arith ho hT _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k hk => ?_; exact lowers_arith ho hT hk (iha _ hk).1 (ihb _ hk).1
  | rem ho hT _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k hk => ?_; exact lowers_rem ho hT hk (iha _ hk).1 (ihb _ hk).1
  | neg hT _ iha => refine .of rfl fun k hk => ?_; exact lowers_neg hT hk (iha _ hk).1
  | @ord _ _ _ _ T ho hT _ _ iha ihb =>
    intro k hk; cases hk
    obtain ⟨k, hk⟩ : ∃ k, S.kindAt T = some k := by
      cases hT with
      | char => exact ⟨_, rfl⟩
      | num hT => cases hT with
        | int | real => exact ⟨_, rfl⟩
        | bv s w => exact ⟨_, kindAt_bv s w⟩
    obtain ⟨h1, h2⟩ := lowers_ord (lc := lc) ho hT hk (iha _ hk).1 (ihb _ hk).1
    exact ⟨h1, fun _ => h2, fun _ _ he => by cases ho <;> cases he⟩
  | bitwise ho _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact lowers_bitwise ho (iha _ (kindAt_bv _ _)).1 (ihb _ (kindAt_bv _ _)).1
  | @bvnot _ _ s w _ iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact (iha _ (kindAt_bv _ _)).1.un fun _ _ _ ha => by
      cases s <;> simp [lowerStep, ha, bvK, shaped, bitsOf]
  | widen _ hw hv iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact lowers_widen (by omega) (iha _ (kindAt_bv _ _)).1
  | narrow _ hw hv iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact lowers_narrow hw (by omega) (iha _ (kindAt_bv _ _)).1
  | toSigned _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by
      simp [lowerStep, ha, shaped, bitsOf]
  | toUnsigned _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by
      simp [lowerStep, ha, shaped, bitsOf, opBvK, atK, Sub]
  | @toInt _ _ s w _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ (kindAt_bv _ _)).1.un fun _ _ _ ha => by
      cases s <;> simp [lowerStep, ha, un1, atK, Sub, bvK, shaped, bitsOf]
  | @ofInt _ _ s w _ hw iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by
      cases s <;> simp [lowerStep, ha, un1, atK, Sub, bvK, shaped, bitsOf, shapeK, bvShape, hw]
  | not _ iha => refine .of rfl fun k hk => ?_; cases hk; exact (iha _ rfl).2.1 rfl
  | and _ ih =>
    intro k hk; cases hk
    obtain ⟨N, h⟩ := lowers_all fun e he => (ih e he _ rfl).1
    obtain ⟨M, h'⟩ := lowers_negAll fun e he => (ih e he _ rfl).2.1 rfl
    refine ⟨.step N fun Γ hΓ m hm => ?_, fun _ => .step M fun Γ hΓ m hm => ?_, fun _ _ he => by cases he⟩
    · obtain ⟨es', h⟩ := h Γ hΓ m hm
      exact ⟨.And es', by simp [lowerStep, h, shaped, bitsOf, shapeK]⟩
    · obtain ⟨es', h⟩ := h' Γ hΓ m hm
      exact ⟨.Or es', by simp [lowerStep, lowerNot, h, shaped, bitsOf, shapeK]⟩
  | or _ ih =>
    refine .of rfl fun k hk => ?_; cases hk
    obtain ⟨N, h⟩ := lowers_all fun e he => (ih e he _ rfl).1
    refine .step N fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m hm
    exact ⟨.Or es', by simp [lowerStep, h, shaped, bitsOf, shapeK]⟩
  | implies _ _ iha ihb =>
    intro k hk; cases hk
    refine ⟨(iha _ rfl).1.bin (ihb _ rfl).1 fun _ _ _ _ ha hb => ?_,
      fun _ => (iha _ rfl).1.bin ((ihb _ rfl).2.1 rfl) fun _ _ _ _ ha hb => ?_,
      fun _ _ he => by cases he⟩
    · simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf, shapeK]
    · simp [lowerStep, lowerNot, ha, hb, bin2, atK, Sub, shaped, bitsOf, shapeK]
  | iteErrorL _ _ ihc ihb =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    exact (ihc _ rfl).1.bin (ihb _ hk).1 fun Γ m c' b' hc hb => by
      obtain ⟨e', h⟩ := lowerIte_errorL (c' := c') hb
      refine ⟨e', ?_⟩
      simp only [lowerStep, hc, atK, Sub, Option.bind_eq_bind, Option.bind_some, ite_true, h]
      exact out_self _ _ ht.1 ht.2.2
  | iteErrorR _ _ ihc iha =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    exact (ihc _ rfl).1.bin (iha _ hk).1 fun Γ m c' a' hc ha => by
      obtain ⟨e', h⟩ := lowerIte_errorR (c' := c') ha
      refine ⟨e', ?_⟩
      simp only [lowerStep, hc, atK, Sub, Option.bind_eq_bind, Option.bind_some, ite_true, h]
      exact out_self _ _ ht.1 ht.2.2
  | ite _ _ _ ihc iha ihb =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    exact (ihc _ rfl).1.ter (iha _ hk).1 (ihb _ hk).1 fun Γ m c' a' b' hc ha hb => by
      obtain ⟨e', h⟩ := lowerIte_same (c' := c') ht ha hb
      refine ⟨e', ?_⟩
      simp only [lowerStep, hc, atK, Sub, Option.bind_eq_bind, Option.bind_some, ite_true, h]
      exact out_self _ _ ht.1 ht.2.2
  | assume _ _ ihp iha =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    exact (ihp _ rfl).1.bin (iha _ hk).1 fun Γ _ p' a' hp ha => by
      refine ⟨.Assume p' a', ?_⟩
      simp only [lowerStep, hp, ha, atK, Sub, Option.bind_eq_bind, Option.bind_some, ite_true,
        Option.pure_def]
      exact out_self _ _ ht.1 ht.2.2
  | @tuple Δ es Ts hl _ ih =>
    intro k hk
    have hk0 := hk
    simp only [LSig.kindAt, instTy, kindOfTy, Option.map_eq_some_iff] at hk0
    obtain ⟨ks, hks, rfl⟩ := hk0
    obtain ⟨hl', hi⟩ := kindsOfTys_get hks
    have hall : ∀ (i : Nat) (h : i < es.length) (h' : i < ks.length), Lw S lc L Δ es[i] ks[i] :=
      fun i h1 h2 => (ih i h1 _ (hi i (by omega) h2)).1
    obtain ⟨N, h⟩ := accepts_tuple (S := S) (lc := lc) (Δ := Δ) (es := es) (ks := ks) (by omega) hall
    refine ⟨.step N fun Γ hΓ m hm => ?_, fun h => (by cases h), fun _ _ he hk => ?_⟩
    · obtain ⟨es', h⟩ := h Γ hΓ m hm
      exact ⟨.Tuple es', by simp [lowerStep, h, shaped, bitsOf]⟩
    · cases he; cases hk; exact ⟨by omega, hall⟩
  | @select Δ a Ts i T sigT _ hi hT iha =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    obtain ⟨hlt, hT⟩ := List.getElem?_eq_some_iff.mp hT
    subst hT
    obtain ⟨kt, hkt⟩ := Option.isSome_iff_exists.mp sigT
    have hk0 := hkt
    simp only [LSig.kindAt, instTy, kindOfTy, Option.map_eq_some_iff] at hk0
    obtain ⟨ks, hks, rfl⟩ := hk0
    obtain ⟨hl', hget⟩ := kindsOfTys_get hks
    have hki := hget _ hlt (by omega)
    cases hki.symm.trans hk
    by_cases hes : ∃ es, a = .Tuple es
    · obtain ⟨es, rfl⟩ := hes
      obtain ⟨hl, hall⟩ := (iha _ hkt).2.2 es ks rfl rfl
      have hlt' : (i - 1).toNat < es.length := by omega
      exact (iha _ hkt).1.bin (hall _ hlt' (by omega)) fun Γ m t' a' ht' ha => by
        have hn := nthE_get es hi hlt'
        have hk' := nthK_get ks hi (by omega)
        have : ∃ e', lowerStep S lc (L m) Γ (.TupleSelect (.Tuple es) i) =
            some (e', ks[(i - 1).toNat]) := by
          simp only [lowerStep, hn, ht', ha, selectAt, hk']
          split <;> exact ⟨_, rfl⟩
        obtain ⟨e', h⟩ := this
        exact ⟨e', by rw [h]; exact out_self _ _ ht.1 ht.2.2⟩
    · exact (iha _ hkt).1.un fun Γ m a' ha => ⟨.TupleSelect a' i, by
        have hn := nthK_get ks hi (by omega)
        have : lowerStep S lc (L m) Γ (.TupleSelect a i) =
            some (.TupleSelect a' i, ks[(i - 1).toNat]) := by
          cases a <;> first | exact absurd ⟨_, rfl⟩ hes | simp only [lowerStep, selectAt, ha, hn]
        rw [this]; exact out_self _ _ ht.1 ht.2.2⟩
  | @eq Δ a b T hE _ _ iha ihb =>
    refine .of rfl fun k hk => ?_
    cases hk
    obtain ⟨k, hk, hE⟩ := hE
    exact (iha _ hk).1.bin (ihb _ hk).1 fun Γ m a' b' ha hb => by
      have hw : bin2 (some (a', k)) (some (b', k)) k.weak k.weak .Equals .prim =
          some (.Equals a' b', .prim) := by simp [bin2, atK, sub_weak]
      have : ∃ e', lowerStep S lc (L m) Γ (.Equals a b) = some (e', .prim) := by
        simp only [lowerStep, ha, hb]
        split
        · exact ⟨_, rfl⟩
        · simp [lowerEq, hE, hw, Option.orElse]
      obtain ⟨e', h⟩ := this
      exact ⟨e', by rw [h]; exact out_bool _ rfl⟩
  | @call Δ f tps es g ks Ts T k sig sigT hl hl' sigK _ ih =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    have ht := kindOfTy_tyK hk
    obtain ⟨N, h⟩ := lowers_args hl' fun i h1 h2 => (ih i h1 _ (sigK i (by omega) h2)).1
    refine .step N fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m hm
    refine ⟨.FunctionInvocation g [] es', ?_⟩
    simp only [lowerStep, sig, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact out_self _ _ ht.1 ht.2.2
  | @app Δ f es g ks Ts F T k _ sigF sig sigT hl hl' sigK _ ihf ih =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    have ht := kindOfTy_tyK hk
    obtain ⟨N, h⟩ := lowers_args hl' fun i h1 h2 => (ih i h1 _ (sigK i (by omega) h2)).1
    obtain ⟨M, hf⟩ := (ihf _ sigF).1
    refine .step (N + M) fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m (by omega)
    obtain ⟨f', hf⟩ := hf Γ hΓ m (by omega)
    refine ⟨.FunctionInvocation g [] (f' :: es'), ?_⟩
    simp only [lowerStep, sig, hf, h, lowerApp, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    exact out_self _ _ ht.1 ht.2.2
  | @unint Δ f tps es c g ks Ts T k sigU sig sigT hl hl' sigK _ ih =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    have ht := kindOfTy_tyK hk
    obtain ⟨N, h⟩ := lowers_args hl' fun i h1 h2 => (ih i h1 _ (sigK i (by omega) h2)).1
    refine .step N fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m hm
    refine ⟨.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), ?_⟩
    have : lowerStep S lc (L m) Γ (.UninterpretedCall f tps es) =
        some (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k) := by
      rcases sigU with ⟨rfl, hU⟩ | ⟨hN, hU⟩
      · simp [lowerStep, lowerUnint, hU, sig, h]
      · cases tps with
        | nil => simp [lowerStep, lowerUnint, hN rfl, hU, sig, h]
        | cons t ts => simp [lowerStep, lowerUnint, hU, sig, h]
    rw [this]; exact out_self _ _ ht.1 ht.2.2
  | @lam Δ ps b c T k sigC sig sigT hfree sigK =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    have ht := kindOfTy_tyK hk
    refine .step 0 fun Γ hΓ m _ => ?_
    obtain ⟨as, has⟩ : ∃ as, capArgs S c Γ (S.lamArgs c) = some as := by
      refine mapM_some fun p hp => ?_
      obtain ⟨U, hU, hkU⟩ := sigK p hp
      obtain ⟨⟨a, ka⟩, a', k, ha, hb, hk⟩ := hΓ _ _ hU
      cases hkU.symm.trans hk
      refine ⟨a', ?_⟩
      simp only [ha]
      rcases bitsOf_inv hb with h | ⟨w, hw, h⟩
      · cases h; simp [capAt, LK.eqB_refl]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hw]
        simp [capAt, LK.eqB]
    have hf : freeOk (.Lambda ps b) (S.lamArgs c) = true := List.all_eq_true.mpr hfree
    refine ⟨.FunctionInvocation c [] as, ?_⟩
    simp only [lowerStep, sigC, sig, hf, ite_true, has, Option.map_some]
    exact out_self _ _ ht.1 ht.2.2
  | @adt Δ c tps es c' s ks Ts T hq hInv sig sigS sigT hl hl' sigK _ ih =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    obtain ⟨N, h⟩ := lowers_args hl' fun i h1 h2 => (ih i h1 _ (sigK i (by omega) h2)).1
    refine .step N fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m hm
    refine ⟨.ADT c' [] es', ?_⟩
    simp only [lowerStep, hq, hInv, sig, sigS, h, Bool.false_eq_true, ite_false]
    exact out_self _ _ (by simp) (by simp)
  | @adtInv Δ c tps es c' s ks Ts T hq hp hI sig sigS sigT hl hl' sigK _ ih =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    obtain ⟨p, fields, B, hv, hpf, hI⟩ := hI
    obtain ⟨M, hI⟩ := hI L inferInstance
    obtain ⟨N, h⟩ := lowers_args hl' fun i h1 h2 => (ih i h1 _ (sigK i (by omega) h2)).1
    refine .step (N + M) fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m (by omega)
    obtain ⟨I, hI, J, hJ⟩ := hI (offVars es' ks.length) (offVars_nodup _ _) (offVars_length _ _) m
      (by omega)
    refine ⟨lets (offVars es' ks.length) es'
      (.Assume J (.ADT c' [] ((offVars es' ks.length).map .Variable))), ?_⟩
    simp only [lowerStep, hq, hp, hv, hpf, sig, Option.isSome_some, Bool.and_self, ite_true, lowerInv,
      sigS, h, hI, hJ, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact out_self _ _ (by simp) (by simp)
  | @quot Δ c tps a g s k U T sig hInv sigC sigT sigK _ iha =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp sigC
    exact (iha _ sigK).1.un fun Γ m a' ha => ⟨.FunctionInvocation g [] [.ADT c' [] [a']], by
      simp only [lowerStep, sig, hInv, hc', ha, un1, atK_self, Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_self _ _ (by simp) (by simp)⟩
  | @sel Δ a f f' s kf T U _ sigS hq sig sigK sigT iha =>
    refine .of rfl fun k' hk => ?_
    cases sigT.symm.trans hk
    have ht := kindOfTy_tyK hk
    exact (iha _ sigS).1.un fun Γ m a' ha => ⟨.ADTSelector a' f', by
      simp only [lowerStep, hq, LSig.instsAt, ha, List.findSome?_cons, sig, sigK, un1, atK_self, Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_self _ _ ht.1 ht.2.2⟩
  | @isCtor Δ a c c' s T _ sigS sig iha =>
    refine .of rfl fun k' hk => ?_
    cases hk
    exact (iha _ sigS).1.un fun Γ m a' ha => ⟨.IsConstructor a' c', by
      simp only [lowerStep, LSig.instsAt, ha, List.findSome?_cons, sig, un1, atK_self,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_bool _ rfl⟩
  | @set Δ es A hE _ ih =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, hkA, hE⟩ := hE
    rw [kindAt_set hkA] at hk; cases hk
    obtain ⟨N, h⟩ := lowers_args (es := es) (ks := es.map fun _ => k) (by simp) fun i h1 h2 => by
      simpa using (ih _ (List.getElem_mem h1) _ hkA).1
    refine .step N fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m hm
    refine ⟨.FiniteSet es' (lowSetTy S (instTy S.tenv A)), ?_⟩
    simp only [lowerStep, hkA, hE, h, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact out_self _ _ (by simp) (by simp)
  | @setAdd Δ t a A hE _ _ iht iha =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, hkA, hE⟩ := hE
    have hks := hk
    rw [kindAt_set hkA] at hk; cases hk
    exact (iht _ hks).1.bin (iha _ hkA).1 fun Γ m t' a' ht ha => by
      have : ∃ e', lowerStep S lc (L m) Γ (.SetAdd t a) = some (e', .mset (S.storedTy A) k) := by
        simp only [lowerStep, ht, ha, hE, atK_self, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        split
        · split <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨e', h⟩ := this
      exact ⟨e', by rw [h]; exact out_self _ _ (by simp) (by simp)⟩
  | elem hE _ _ iha iht =>
    refine .of rfl fun k' hk => ?_
    cases hk
    obtain ⟨k, hkA, hE⟩ := hE
    exact (iht _ (kindAt_set hkA)).1.bin (iha _ hkA).1 fun Γ m t' a' ht ha => ⟨.ElementOfSet a' t', by
      simp only [lowerStep, ht, ha, hE, atK_self, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_bool _ rfl⟩
  | @subset Δ a b A hE _ _ iha ihb =>
    refine .of rfl fun k' hk => ?_
    cases hk
    obtain ⟨k, hkA, hE⟩ := hE
    exact (iha _ (kindAt_set hkA)).1.bin (ihb _ (kindAt_set hkA)).1 fun Γ m a' b' ha hb => ⟨.SubsetOf a' b', by
      have : ∀ x, atK (some (x, .mset (S.storedTy A) k)) (.mset none k.weak) = some x := fun x => by
        simp [atK, Sub, sub_weak]
      simp only [lowerStep, ha, hb, LK.weak, hE, bin2, this, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_bool _ rfl⟩
  | union hE _ _ iha ihb =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, hkA, hE⟩ := hE
    rw [kindAt_set hkA] at hk; cases hk
    exact (iha _ (kindAt_set hkA)).1.bin (ihb _ (kindAt_set hkA)).1 fun Γ m a' b' ha hb => ⟨.SetUnion a' b', by
      simp only [lowerStep, ha, hb]; rw [setBinOp_same hE]
      exact out_self _ _ (by simp) (by simp)⟩
  | inter hE _ _ iha ihb =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, hkA, hE⟩ := hE
    rw [kindAt_set hkA] at hk; cases hk
    exact (iha _ (kindAt_set hkA)).1.bin (ihb _ (kindAt_set hkA)).1 fun Γ m a' b' ha hb => ⟨.SetIntersection a' b', by
      simp only [lowerStep, ha, hb]; rw [setBinOp_same hE]
      exact out_self _ _ (by simp) (by simp)⟩
  | diff hE _ _ iha ihb =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, hkA, hE⟩ := hE
    rw [kindAt_set hkA] at hk; cases hk
    exact (iha _ (kindAt_set hkA)).1.bin (ihb _ (kindAt_set hkA)).1 fun Γ m a' b' ha hb => ⟨.SetDifference a' b', by
      simp only [lowerStep, ha, hb]; rw [setBinOp_same hE]
      exact out_self _ _ (by simp) (by simp)⟩
  | @map Δ ps d A B g sig sigC hB hK _ _ _ ihd ihx ihy =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, hkA, hK⟩ := hK
    obtain ⟨w, hkB⟩ := kindAt_map_inv hk
    rw [kindAt_map hkA hkB] at hk; cases hk
    obtain ⟨N, hd⟩ := (ihd _ hkB).1
    obtain ⟨M, h⟩ := lowers_pairs (S := S) (lc := lc) (Δ := Δ) (ps := ps) (kk := k) (w := w)
      (fun i hi => (ihx i hi _ hkA).1) (fun i hi => (ihy i hi _ hkB).1)
    obtain ⟨P, hs⟩ := lowers_pairArgs (S := S) (lc := lc) (Δ := Δ) (ps := ps) (kk := k) (w := w)
      (fun i hi => (ihx i hi _ hkA).1) (fun i hi => (ihy i hi _ hkB).1) (ihd _ hkB).1
    refine .step (N + M + P) fun Γ hΓ m hm => ?_
    obtain ⟨d', hd⟩ := hd Γ hΓ m (by omega)
    obtain ⟨m', h⟩ := h Γ hΓ m (by omega) (.FunctionInvocation g [] [d'])
    obtain ⟨es', hs⟩ := hs Γ hΓ m (by omega)
    obtain ⟨l', hl⟩ := lowerMapLet_some (S := S) (g := g) hs
    have : ∃ e', lowerStep S lc (L m) Γ (.FiniteMap ps d A B) =
        some (e', .mmap (S.storedTy A) (S.storedTy B) k w) := by
      cases ps with
      | nil => simp [lowerStep, hkA, hkB, sig, sigC, hd, atK_self]
      | cons p ps =>
        cases hp : (!S.isPartial || defTotalB S Γ d)
        · exact ⟨l', by simp only [lowerStep, hkA, hkB, sig, sigC, hd, atK_self, hK (by simp), hp, hl,
            Bool.false_eq_true, ite_true, ite_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
        · exact ⟨m', by simp only [lowerStep, hkA, hkB, sig, sigC, hd, atK_self, hK (by simp), hp, h,
            ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
    obtain ⟨e', h⟩ := this
    exact ⟨e', by rw [h]; exact out_self _ _ (by simp) (by simp)⟩
  | @get Δ m x A B hK _ _ ihm ihx =>
    refine .of rfl fun k' hk => ?_
    have ht := kindOfTy_tyK hk
    obtain ⟨k, hkA, hK⟩ := hK
    exact (ihm _ (kindAt_map hkA hk)).1.bin (ihx _ hkA).1 fun Γ m a' b' ha hb => ⟨.MapApply a' b', by
      simp only [lowerStep, ha, hb, hK, atK_self, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_self _ _ ht.1 ht.2.2⟩
  | @upd Δ m x y A B hK _ _ _ ihm ihx ihy =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, hkA, hK⟩ := hK
    obtain ⟨w, hkB⟩ := kindAt_map_inv hk
    have hkm := hk
    rw [kindAt_map hkA hkB] at hk; cases hk
    exact (ihm _ hkm).1.ter (ihx _ hkA).1 (ihy _ hkB).1 fun Γ m a' b' c' ha hb hc => ⟨.MapUpdated a' b' c', by
      simp only [lowerStep, ha, hb, hc, hK, atK_self, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_self _ _ (by simp) (by simp)⟩
  | @merge Δ t a b A B g hK _ _ _ iht iha ihb =>
    refine .of rfl fun k' hk => ?_
    obtain ⟨k, w, hkA, hkB, h1, h2, h3, h4, h5⟩ := hK
    have hkm := hk
    rw [kindAt_map hkA hkB] at hk; cases hk
    exact (iht _ (kindAt_set hkA)).1.ter (iha _ hkm).1 (ihb _ hkm).1 fun Γ m a' b' c' ha hb hc =>
      ⟨.FunctionInvocation g [] [a', b', c'], by
      have e1 : atK (some (a', .mset (S.storedTy A) k)) (.mset none k) = some a' := by
        simp [atK, Sub, sub_refl]
      have e2 : atK (some (b', .mmap (S.storedTy A) (S.storedTy B) k w)) (.mmap none none k w) = some b' := by
        simp [atK, Sub, sub_refl, show tabAtB (S.storedTy A) k = tabAtB none k from h5]
      simp only [lowerStep, ha, hb, hc, h1, h2, h3, h4, h5, e1, e2, Bool.not_false, Bool.and_self, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact out_self _ _ (by simp) (by simp)⟩
  | rm h =>
    refine .of (by cases h <;> rfl) fun k' hk => ?_
    cases hk; cases h <;> exact .leaf fun _ _ => rfl
  | fp h =>
    refine .of rfl fun k' hk => ?_
    cases hk; exact .leaf fun _ _ => by simp only [lowerStep, h, ite_true]; rfl
  | fpCmp ho sig _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k' hk => ?_
    cases hk
    refine (iha _ rfl).1.bin (ihb _ rfl).1 fun Γ m a' b' ha hb => ?_
    cases ho <;> simp [lowerStep, ha, hb, atK_self, sig, shaped, bitsOf]
  | fpCls ho sig _ iha =>
    refine .of (by cases ho <;> rfl) fun k' hk => ?_
    cases hk
    refine (iha _ rfl).1.un fun Γ m a' ha => ?_
    cases ho <;> simp [lowerStep, ha, sig, shaped, bitsOf]
  | fpUn ho he hs sig _ iha =>
    refine .of (by cases ho <;> rfl) fun k' hk => ?_
    cases hk
    refine (iha _ rfl).1.un fun Γ m a' ha => ?_
    cases ho <;> simp [lowerStep, ha, he, hs, sig, shaped, bitsOf]
  | fpBin ho he hs sig _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k' hk => ?_
    cases hk
    refine (iha _ rfl).1.bin (ihb _ rfl).1 fun Γ m a' b' ha hb => ?_
    cases ho <;> simp [lowerStep, ha, hb, he, hs, atK_self, sig, shaped, bitsOf]
  | fpRUn ho he hs sig _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k' hk => ?_
    cases hk
    refine (iha _ rfl).1.bin (ihb _ rfl).1 fun Γ m a' b' ha hb => ?_
    cases ho <;> simp [lowerStep, ha, hb, he, hs, atK_self, sig, shaped, bitsOf]
  | fpRBin ho he hs sig _ _ _ ihr iha ihb =>
    refine .of (by cases ho <;> rfl) fun k' hk => ?_
    cases hk
    refine (ihr _ rfl).1.ter (iha _ rfl).1 (ihb _ rfl).1 fun Γ m r' a' b' hr ha hb => ?_
    cases ho <;> simp [lowerStep, hr, ha, hb, he, hs, atK_self, sig, shaped, bitsOf]
  | fpFma he hs sig _ _ _ _ ihr iha ihb ihc =>
    refine .of rfl fun k' hk => ?_
    cases hk
    obtain ⟨N, hr⟩ := (ihr _ rfl).1
    obtain ⟨M, ha⟩ := (iha _ rfl).1
    obtain ⟨P, hb⟩ := (ihb _ rfl).1
    obtain ⟨K, hc⟩ := (ihc _ rfl).1
    refine .step (N + M + P + K) fun Γ hΓ m hm => ?_
    obtain ⟨r', hr⟩ := hr Γ hΓ m (by omega)
    obtain ⟨a', ha⟩ := ha Γ hΓ m (by omega)
    obtain ⟨b', hb⟩ := hb Γ hΓ m (by omega)
    obtain ⟨c', hc⟩ := hc Γ hΓ m (by omega)
    simp [lowerStep, hr, ha, hb, hc, he, hs, atK_self, sig, shaped, bitsOf]
  | fpCast hf he hs sig _ _ ihr iha =>
    refine .of rfl fun k' hk => ?_
    cases hk
    cases hf with
    | fp e' s' =>
      exact (ihr _ rfl).1.bin (iha _ rfl).1 fun Γ m r' a' hr ha => by
        simp [lowerStep, hr, ha, he, hs, atK_self, sig, shaped, bitsOf]
    | real =>
      exact (ihr _ rfl).1.bin (iha _ rfl).1 fun Γ m r' a' hr ha => by
        simp [lowerStep, hr, ha, he, hs, atK_self, sig, shaped, bitsOf]
    | bv sg w =>
      refine (ihr _ rfl).1.bin (iha _ (kindAt_bv _ _)).1 fun Γ m r' a' hr ha => ?_
      cases sg <;> simp [lowerStep, hr, ha, bvK, he, hs, atK_self, sig, shaped, bitsOf]
  | @fpBits _ _ _ _ sg _ he hs sig _ iha =>
    refine .of rfl fun k' hk => ?_
    cases hk
    refine (iha _ (kindAt_bv _ _)).1.un fun Γ m a' ha => ?_
    cases sg <;> simp [lowerStep, ha, bvK, he, hs, sig, shaped, bitsOf]
  | fpReal sig _ iha =>
    refine .of rfl fun k' hk => ?_
    cases hk
    exact (iha _ rfl).1.un fun Γ m a' ha => by simp [lowerStep, ha, sig, shaped, bitsOf]
  | @fpBv Δ r a e s w sg g he hs hw sig _ _ ihr iha =>
    refine .of rfl fun k' hk => ?_
    rw [kindAt_bv] at hk; cases hk
    refine (ihr _ rfl).1.bin (iha _ rfl).1 fun Γ m r' a' hr ha => ?_
    have : ∃ e', lowerStep S lc (L m) Γ (.FPToBV w sg r a) = some (e', bvK sg w) := by
      simp only [lowerStep, hr, ha, atK_self, Option.bind_eq_bind, Option.bind_some,
        fpToBvDirect_some he hs hw sig]
      split
      · next res hres =>
        obtain ⟨e', k⟩ := res
        split at hres
        · exact ⟨e', by rw [lowerFpToBvEnc_kind hres]⟩
        · cases hres
      · exact ⟨_, rfl⟩
    obtain ⟨e', h⟩ := this
    exact ⟨e', by rw [h]; exact out_self _ _ (bvK_ne _ _).1 (bvK_ne _ _).2⟩

end Inox.Lowered
