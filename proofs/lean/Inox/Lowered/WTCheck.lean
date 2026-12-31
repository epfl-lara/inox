/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.AcceptsProps
import all Inox.Semantics

@[expose] public section

/-!
# A checker of the well-typedness that `lower_accepts` needs

`inferWT` computes a type of an expression of Inox and `checkWT` compares it with an expected one.
Both name the condition of `WT` (`Lowered/Accepts.lean`) that fails, and succeed only if `WT` holds
(`inferWT_sound`, `checkWT_sound`); `checkWP_sound` says the same of propositions. Nothing is said
of the converse: the checker may refuse an expression of which `WT` holds.

`WT` types an expression up to the kinds of types (`WT.conv`), and gives the result of a call, of a
lambda or of a construction any type of its kind. The checker picks it among the built-in types
and the types `tys` that the caller gives, such as those of the input.

The only condition that isn't decided here is `InvLw`, of the invariants that constructions check
under partial functions: the caller gives a test `invOk` that implies it, such as `invOkB`
(`Lowered/WTCheckInv.lean`).
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The conditions of `WT` and `WP` that the checker may find not to hold. -/
inductive WTCond where
  /-- no rule of `WT` is about this expression -/
  | noRule
  /-- a variable without a type -/
  | unbound
  /-- a literal out of the range of its type -/
  | literal
  /-- an operand that isn't of a type that the operation applies to -/
  | operand
  /-- an expression that isn't of the kind of the type expected of it -/
  | mismatch
  /-- a type without a kind -/
  | noKind
  /-- no known type has the kind of the result -/
  | noTypeOfKind
  /-- values that the lowering doesn't compare -/
  | compared
  /-- the signature doesn't name the function, constructor, field or operation -/
  | signature
  /-- arguments that don't have the number or the kinds that the signature says -/
  | arguments
  /-- a lambda without a constant in the query, or whose constant doesn't fit it -/
  | lambda
  /-- an invariant that `invOk` doesn't accept -/
  | invariant
  /-- a width or a format of floating-point numbers out of range -/
  | width
  /-- a proposition that the lowering has no sort for: its quantifier or its names -/
  | quantifier
  deriving DecidableEq, Repr

/-- A failure: the condition and the expression at which it fails. -/
structure WTFail where
  cond : WTCond
  expr : Expr

abbrev WTM := Except WTFail

/-- `b`, or else the failure of `c` at `e`. -/
def req (b : Bool) (c : WTCond) (e : Expr) : WTM Unit := if b then .ok () else .error ⟨c, e⟩

/-- The value of `o`, or else the failure of `c` at `e`. -/
def orFail {α : Type} (o : Option α) (c : WTCond) (e : Expr) : WTM α :=
  match o with
  | some a => .ok a
  | none => .error ⟨c, e⟩

theorem bind_ok {α β : Type} {x : WTM α} {f : α → WTM β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem req_ok {b : Bool} {c : WTCond} {e : Expr} {u : Unit} : req b c e = .ok u ↔ b = true := by
  cases b <;> simp [req]

theorem orFail_ok {α : Type} {o : Option α} {c : WTCond} {e : Expr} {a : α} :
    orFail o c e = .ok a ↔ o = some a := by
  cases o <;> simp [orFail]

/-- The equality of kinds that may not be. -/
def optKEq : Option LK → Option LK → Bool
  | none, none => true
  | some a, some b => LK.eqB a b
  | _, _ => false

theorem optKEq_eq : ∀ {a b : Option LK}, optKEq a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by rw [LK.eqB_eq a b h]
  | none, some _, h | some _, none, h => by simp [optKEq] at h

/-- `T` without its outer refinements. -/
def stripRef : Ty → Ty
  | .RefinementType _ U _ => stripRef U
  | T => T

section
variable (S : LSig) (lc : List Param → Expr → Option Id) (tys : List Ty)
  (invOk : Id → List LK → Bool)

/-- `T` without its refinements, if it is of the same kind. -/
def viewTy (T : Ty) : Ty :=
  if optKEq (S.kindAt (stripRef T)) (S.kindAt T) then stripRef T else T

/-- The built-in types of the kind `k`. -/
def builtinTys : LK → List Ty
  | .int => [.IntegerType]
  | .bool => [.BooleanType]
  | .real => [.RealType]
  | .str => [.StringType]
  | .char => [.CharType]
  | .unit => [.UnitType]
  | .rm => [.RoundingModeType]
  | .bv s w => [.BVType s w]
  | .sbv w => [.BVType true w]
  | .fp e s => [.FPType e s]
  | _ => []

/-- A type of the kind `k`. -/
def repTy (k : LK) (e : Expr) : WTM Ty :=
  orFail ((builtinTys k ++ tys).find? fun T => optKEq (S.kindAt T) (some k)) .noTypeOfKind e

/-- The type `U` of `e` fits the type `T`. -/
def fits (U T : Ty) (e : Expr) : WTM Unit := req (optKEq (S.kindAt U) (S.kindAt T)) .mismatch e

/-- The types `Ts` are of the kinds `ks`. -/
def kindsFit : List Ty → List LK → Bool
  | [], [] => true
  | T :: Ts, k :: ks => optKEq (S.kindAt T) (some k) && kindsFit Ts ks
  | _, _ => false

/-- The types `Us` of `es` all fit `T`. -/
def allFit (T : Ty) (Us : List Ty) : Bool := Us.all fun U => optKEq (S.kindAt U) (S.kindAt T)

variable {S lc tys invOk}

theorem repTy_ok {k : LK} {e : Expr} {T : Ty} (h : repTy S tys k e = .ok T) :
    S.kindAt T = some k := by
  have := List.find?_some (orFail_ok.mp h)
  exact optKEq_eq this

theorem viewTy_kind (T : Ty) : S.kindAt (viewTy S T) = S.kindAt T := by
  unfold viewTy
  split
  · next h => exact optKEq_eq h
  · rfl

theorem WT.view {Δ : Id → Option Ty} {e : Expr} {T V : Ty} (h : WT S lc Δ e T)
    (hv : viewTy S T = V) : WT S lc Δ e V := .conv h (by rw [← hv, viewTy_kind])

theorem WT.fit {Δ : Id → Option Ty} {e a : Expr} {U T : Ty} {u : Unit} (h : WT S lc Δ a U)
    (hf : fits S U T e = .ok u) : WT S lc Δ a T := .conv h (optKEq_eq (req_ok.mp hf))

theorem kindsFit_spec : ∀ {Ts : List Ty} {ks : List LK}, kindsFit S Ts ks = true →
    Ts.length = ks.length ∧ ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length),
      S.kindAt Ts[i] = some ks[i]
  | [], [], _ => by simp
  | T :: Ts, k :: ks, h => by
    simp only [kindsFit, Bool.and_eq_true] at h
    obtain ⟨hl, hi⟩ := kindsFit_spec h.2
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact optKEq_eq h.1
    | succ i => exact hi i (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [kindsFit] at h

/-- The expressions `es` are of the types `Ts`. -/
def WTs (S : LSig) (lc : List Param → Expr → Option Id) (Δ : Id → Option Ty) (es : List Expr)
    (Ts : List Ty) : Prop :=
  ∃ hl : es.length = Ts.length,
    ∀ (i : Nat) (hi : i < es.length), WT S lc Δ es[i] (Ts[i]'(hl ▸ hi))

theorem WTs.all {Δ : Id → Option Ty} {es : List Expr} {Us : List Ty} {T : Ty}
    (h : WTs S lc Δ es Us) (hf : allFit S T Us = true) : ∀ e ∈ es, WT S lc Δ e T := by
  intro e he
  obtain ⟨hl, h⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact .conv (h i hi) (optKEq_eq (List.all_eq_true.mp hf _ (List.getElem_mem (hl ▸ hi))))

end

/-! ## The rules, from the types of the operands -/

section
variable (S : LSig)

def isNumTy : Ty → Bool
  | .IntegerType | .RealType | .BVType _ _ => true
  | _ => false

def isOrdTy : Ty → Bool
  | .CharType => true
  | T => isNumTy T

def isRemTy : Ty → Bool
  | .IntegerType | .BVType _ _ => true
  | _ => false

def arithR (e : Expr) (U V : Ty) : WTM Ty := do
  req (isNumTy (viewTy S U)) .operand e
  fits S V (viewTy S U) e
  pure (viewTy S U)

def remR (e : Expr) (U V : Ty) : WTM Ty := do
  req (isRemTy (viewTy S U)) .operand e
  fits S V (viewTy S U) e
  pure (viewTy S U)

def ordR (e : Expr) (U V : Ty) : WTM Ty := do
  req (isOrdTy (viewTy S U)) .operand e
  fits S V (viewTy S U) e
  pure .BooleanType

def bvTyOf (e : Expr) (U : Ty) : WTM (Bool × Int) :=
  match viewTy S U with
  | .BVType s w => .ok (s, w)
  | _ => .error ⟨.operand, e⟩

def bitR (e : Expr) (U V : Ty) : WTM Ty := do
  let (s, w) ← bvTyOf S e U
  fits S V (.BVType s w) e
  pure (.BVType s w)

def fpOfTy (e : Expr) (U : Ty) : WTM (Int × Int) :=
  match viewTy S U with
  | .FPType eb sb => .ok (eb, sb)
  | _ => .error ⟨.operand, e⟩

def setOf (e : Expr) (U : Ty) : WTM Ty :=
  match viewTy S U with
  | .SetType A => .ok A
  | _ => .error ⟨.operand, e⟩

def mapOf (e : Expr) (U : Ty) : WTM (Ty × Ty) :=
  match viewTy S U with
  | .MapType A B => .ok (A, B)
  | _ => .error ⟨.operand, e⟩

def tupleOf (e : Expr) (U : Ty) : WTM (List Ty) :=
  match viewTy S U with
  | .TupleType Ts => .ok Ts
  | _ => .error ⟨.operand, e⟩

def dataOf (e : Expr) (U : Ty) : WTM Id :=
  match S.kindAt U with
  | some (.data s) => .ok s
  | _ => .error ⟨.operand, e⟩

/-- The kind of the type `A` of elements or keys, where it passes `ok`. -/
def kindIf (e : Expr) (A : Ty) (ok : LK → Bool) : WTM Unit := do
  let k ← orFail (S.kindAt A) .noKind e
  req (ok k) .compared e

def fpSig (e : Expr) (o : FpFn) : WTM Unit := do
  let _ ← orFail (fpLookup S o) .signature e
  pure ()

def fpFormat (e : Expr) (eb sb : Int) : WTM Unit := req (decide (1 ≤ eb) && decide (2 ≤ sb)) .width e

def fpCmpR (c : FpCmp) (e : Expr) (U V : Ty) : WTM Ty := do
  let (eb, sb) ← fpOfTy S e U
  fpSig S e (.cmp c eb sb)
  fits S V (.FPType eb sb) e
  pure .BooleanType

def fpClsR (c : FPClass) (e : Expr) (U : Ty) : WTM Ty := do
  let (eb, sb) ← fpOfTy S e U
  fpSig S e (.cls c eb sb)
  pure .BooleanType

def fpUnR (u : FpU) (e : Expr) (U : Ty) : WTM Ty := do
  let (eb, sb) ← fpOfTy S e U
  fpFormat e eb sb
  fpSig S e (.un u eb sb)
  pure (.FPType eb sb)

def fpBinR (u : FpB) (e : Expr) (U V : Ty) : WTM Ty := do
  let (eb, sb) ← fpOfTy S e U
  fpFormat e eb sb
  fpSig S e (.bin u eb sb)
  fits S V (.FPType eb sb) e
  pure (.FPType eb sb)

def fpRUnR (u : FpRU) (e : Expr) (R U : Ty) : WTM Ty := do
  let (eb, sb) ← fpOfTy S e U
  fpFormat e eb sb
  fpSig S e (.run u eb sb)
  fits S R .RoundingModeType e
  pure (.FPType eb sb)

def fpRBinR (u : FpRB) (e : Expr) (R U V : Ty) : WTM Ty := do
  let (eb, sb) ← fpOfTy S e U
  fpFormat e eb sb
  fpSig S e (.rbin u eb sb)
  fits S R .RoundingModeType e
  fits S V (.FPType eb sb) e
  pure (.FPType eb sb)

/-- The operation that rounds a number of the type `T`, which is `viewTy` of its type. -/
def fpFrom (eb sb : Int) : Ty → Option FpFn
  | .FPType e' s' => some (.cast eb sb e' s')
  | .BVType sg w => some (.ofBv sg w eb sb)
  | .RealType => some (.ofReal eb sb)
  | _ => none

end

def isError : Expr → Bool
  | .Error => true
  | _ => false

theorem isError_eq {e : Expr} (h : isError e = true) : e = .Error := by
  cases e <;> simp [isError] at h ⊢

/-! ## The checker -/

section
variable (S : LSig) (lc : List Param → Expr → Option Id) (tys : List Ty)
  (invOk : Id → List LK → Bool)

-- The equations of `inferWT`, a match on all the constructors of `Expr`, take long to derive: they
-- are derived with the options of its definition.
set_option maxHeartbeats 2000000

mutual
/-- A type of the expression `e`, where its variables are of the types of `Δ`. -/
def inferWT (Δ : Id → Option Ty) : Expr → WTM Ty
  | .Variable x => orFail (Δ x) .unbound (.Variable x)
  | .Let x a b => do
    let T ← inferWT Δ a
    req (S.kindAt T).isSome .noKind (.Let x a b)
    inferWT (bindTy Δ x T) b
  | .IntegerLiteral _ => pure .IntegerType
  | .BooleanLiteral _ => pure .BooleanType
  | .FractionLiteral _ _ => pure .RealType
  | .UnitLiteral => pure .UnitType
  | .CharLiteral c => do
    req (decide (0 ≤ c) && decide (c < 65536)) .literal (.CharLiteral c)
    pure .CharType
  | .StringLiteral cs => do
    req (cs.all fun c => decide (0 ≤ c ∧ c < 196608)) .literal (.StringLiteral cs)
    pure .StringType
  | .BVLiteral s w x => do
    req (bvBitsOk w x) .literal (.BVLiteral s w x)
    pure (.BVType s w)
  | .StringConcat a b => do
    let e := Expr.StringConcat a b
    let U ← inferWT Δ a
    fits S U .StringType e
    let V ← inferWT Δ b
    fits S V .StringType e
    pure .StringType
  | .SubString a b c => do
    let e := Expr.SubString a b c
    let U ← inferWT Δ a
    fits S U .StringType e
    let V ← inferWT Δ b
    fits S V .IntegerType e
    let W ← inferWT Δ c
    fits S W .IntegerType e
    pure .StringType
  | .StringLength a => do
    let U ← inferWT Δ a
    fits S U .StringType (.StringLength a)
    pure .IntegerType
  | .Plus a b => do arithR S (.Plus a b) (← inferWT Δ a) (← inferWT Δ b)
  | .Minus a b => do arithR S (.Minus a b) (← inferWT Δ a) (← inferWT Δ b)
  | .Times a b => do arithR S (.Times a b) (← inferWT Δ a) (← inferWT Δ b)
  | .Division a b => do arithR S (.Division a b) (← inferWT Δ a) (← inferWT Δ b)
  | .Remainder a b => do remR S (.Remainder a b) (← inferWT Δ a) (← inferWT Δ b)
  | .Modulo a b => do remR S (.Modulo a b) (← inferWT Δ a) (← inferWT Δ b)
  | .UMinus a => do
    let U ← inferWT Δ a
    req (isNumTy (viewTy S U)) .operand (.UMinus a)
    pure (viewTy S U)
  | .LessThan a b => do ordR S (.LessThan a b) (← inferWT Δ a) (← inferWT Δ b)
  | .GreaterThan a b => do ordR S (.GreaterThan a b) (← inferWT Δ a) (← inferWT Δ b)
  | .LessEquals a b => do ordR S (.LessEquals a b) (← inferWT Δ a) (← inferWT Δ b)
  | .GreaterEquals a b => do ordR S (.GreaterEquals a b) (← inferWT Δ a) (← inferWT Δ b)
  | .BVAnd a b => do bitR S (.BVAnd a b) (← inferWT Δ a) (← inferWT Δ b)
  | .BVOr a b => do bitR S (.BVOr a b) (← inferWT Δ a) (← inferWT Δ b)
  | .BVXor a b => do bitR S (.BVXor a b) (← inferWT Δ a) (← inferWT Δ b)
  | .BVShiftLeft a b => do bitR S (.BVShiftLeft a b) (← inferWT Δ a) (← inferWT Δ b)
  | .BVAShiftRight a b => do bitR S (.BVAShiftRight a b) (← inferWT Δ a) (← inferWT Δ b)
  | .BVLShiftRight a b => do bitR S (.BVLShiftRight a b) (← inferWT Δ a) (← inferWT Δ b)
  | .BVNot a => do
    let (s, w) ← bvTyOf S (.BVNot a) (← inferWT Δ a)
    pure (.BVType s w)
  | .BVWideningCast a v => do
    let (s, w) ← bvTyOf S (.BVWideningCast a v) (← inferWT Δ a)
    req (decide (0 < w) && decide (w < v)) .width (.BVWideningCast a v)
    pure (.BVType s v)
  | .BVNarrowingCast a v => do
    let (s, w) ← bvTyOf S (.BVNarrowingCast a v) (← inferWT Δ a)
    req (decide (0 < v) && decide (v < w)) .width (.BVNarrowingCast a v)
    pure (.BVType s v)
  | .BVUnsignedToSigned a => do
    let (s, w) ← bvTyOf S (.BVUnsignedToSigned a) (← inferWT Δ a)
    req (!s) .operand (.BVUnsignedToSigned a)
    pure (.BVType true w)
  | .BVSignedToUnsigned a => do
    let (s, w) ← bvTyOf S (.BVSignedToUnsigned a) (← inferWT Δ a)
    req s .operand (.BVSignedToUnsigned a)
    pure (.BVType false w)
  | .BVToInt a => do
    let _ ← bvTyOf S (.BVToInt a) (← inferWT Δ a)
    pure .IntegerType
  | .IntToBV w s a => do
    let U ← inferWT Δ a
    fits S U .IntegerType (.IntToBV w s a)
    req (decide (0 < w)) .width (.IntToBV w s a)
    pure (.BVType s w)
  | .Not a => do
    let U ← inferWT Δ a
    fits S U .BooleanType (.Not a)
    pure .BooleanType
  | .And es => do
    let Us ← inferWTs Δ es
    req (allFit S .BooleanType Us) .mismatch (.And es)
    pure .BooleanType
  | .Or es => do
    let Us ← inferWTs Δ es
    req (allFit S .BooleanType Us) .mismatch (.Or es)
    pure .BooleanType
  | .Implies a b => do
    let U ← inferWT Δ a
    fits S U .BooleanType (.Implies a b)
    let V ← inferWT Δ b
    fits S V .BooleanType (.Implies a b)
    pure .BooleanType
  | .IfExpr c a b => do
    let e := Expr.IfExpr c a b
    let U ← inferWT Δ c
    fits S U .BooleanType e
    if isError a then inferWT Δ b
    else if isError b then inferWT Δ a
    else do
      let T ← inferWT Δ a
      let V ← inferWT Δ b
      fits S V T e
      pure T
  | .Assume p a => do
    let U ← inferWT Δ p
    fits S U .BooleanType (.Assume p a)
    inferWT Δ a
  | .Tuple es => do
    let Ts ← inferWTs Δ es
    pure (.TupleType Ts)
  | .TupleSelect a i => do
    let e := Expr.TupleSelect a i
    let Ts ← tupleOf S e (← inferWT Δ a)
    req (S.kindAt (.TupleType Ts)).isSome .noKind e
    req (decide (0 < i)) .operand e
    orFail (Ts[(i - 1).toNat]?) .operand e
  | .Equals a b => do
    let e := Expr.Equals a b
    let T ← inferWT Δ a
    kindIf S e T (fun k => S.eqOk k.weak)
    let V ← inferWT Δ b
    fits S V T e
    pure .BooleanType
  | .FunctionInvocation f tps es => do
    let e := Expr.FunctionInvocation f tps es
    let (_, ks, k) ← orFail (S.funAt f tps) .signature e
    let Ts ← inferWTs Δ es
    req (kindsFit S Ts ks) .arguments e
    repTy S tys k e
  | .Application f es => do
    let e := Expr.Application f es
    let F ← inferWT Δ f
    match S.kindAt F with
    | some (.code g) =>
      let (ks, k) ← orFail (S.apps g) .signature e
      let Ts ← inferWTs Δ es
      req (kindsFit S Ts ks) .arguments e
      repTy S tys k e
    | _ => .error ⟨.operand, e⟩
  | .UninterpretedCall f tps es => do
    let e := Expr.UninterpretedCall f tps es
    let (_, g) ← orFail (if tps.isEmpty then (S.unints f).or (S.unintAt f tps) else S.unintAt f tps)
      .signature e
    let (ks, k) ← orFail (S.apps g) .signature e
    let Ts ← inferWTs Δ es
    req (kindsFit S Ts ks) .arguments e
    repTy S tys k e
  | .Lambda ps b => do
    let e := Expr.Lambda ps b
    let c ← orFail (lc ps b) .lambda e
    let k ← orFail (S.lamOf c e) .lambda e
    req ((S.lamArgs c).all fun p => occurs_free p.1 e) .lambda e
    req ((S.lamArgs c).all fun p => match Δ p.1 with
      | some U => optKEq (S.kindAt U) (some (S.lamKind c p.1))
      | none => false) .lambda e
    repTy S tys k e
  | .ADT c tps es => do
    let e := Expr.ADT c tps es
    let Ts ← inferWTs Δ es
    match S.absAt c tps with
    | some (_, s, k) =>
      req (!(S.isPartial && (S.invs c).isSome)) .signature e
      req (S.ctors c (erase_all (tps.map (tyAt S.tenv)))).isSome .signature e
      match Ts with
      | [U] =>
        req (optKEq (S.kindAt U) (some k)) .arguments e
        repTy S tys (.data s) e
      | _ => .error ⟨.arguments, e⟩
    | none =>
      let _ ← orFail (S.ctorAt c tps) .signature e
      let (s, ks) ← orFail (S.kindsAt c tps) .signature e
      req (kindsFit S Ts ks) .arguments e
      req (!(S.isPartial && (S.invs c).isSome) || (S.isPartial && invOk c ks)) .invariant e
      repTy S tys (.data s) e
  | .ADTSelector a f => do
    let e := Expr.ADTSelector a f
    let s ← dataOf S e (← inferWT Δ a)
    req (!S.quotf f) .signature e
    let _ ← orFail (S.fields s f) .signature e
    let kf ← orFail (S.fieldKinds s f) .signature e
    repTy S tys kf e
  | .IsConstructor a c => do
    let e := Expr.IsConstructor a c
    let s ← dataOf S e (← inferWT Δ a)
    let _ ← orFail (S.ctors c (S.dtargs s)) .signature e
    pure .BooleanType
  | .FiniteSet es A => do
    let e := Expr.FiniteSet es A
    kindIf S e A S.insOk
    let Us ← inferWTs Δ es
    req (allFit S A Us) .mismatch e
    pure (.SetType A)
  | .SetAdd t a => do
    let e := Expr.SetAdd t a
    let A ← setOf S e (← inferWT Δ t)
    kindIf S e A S.insOk
    let V ← inferWT Δ a
    fits S V A e
    pure (.SetType A)
  | .ElementOfSet a t => do
    let e := Expr.ElementOfSet a t
    let A ← setOf S e (← inferWT Δ t)
    kindIf S e A S.clOk
    let V ← inferWT Δ a
    fits S V A e
    pure .BooleanType
  | .SubsetOf a b => do
    let e := Expr.SubsetOf a b
    let A ← setOf S e (← inferWT Δ a)
    kindIf S e A (fun k => S.clOk k.weak)
    let V ← inferWT Δ b
    fits S V (.SetType A) e
    pure .BooleanType
  | .SetUnion a b => do
    let e := Expr.SetUnion a b
    let A ← setOf S e (← inferWT Δ a)
    kindIf S e A S.insOk
    let V ← inferWT Δ b
    fits S V (.SetType A) e
    pure (.SetType A)
  | .SetIntersection a b => do
    let e := Expr.SetIntersection a b
    let A ← setOf S e (← inferWT Δ a)
    kindIf S e A S.clOk
    let V ← inferWT Δ b
    fits S V (.SetType A) e
    pure (.SetType A)
  | .SetDifference a b => do
    let e := Expr.SetDifference a b
    let A ← setOf S e (← inferWT Δ a)
    kindIf S e A S.clOk
    let V ← inferWT Δ b
    fits S V (.SetType A) e
    pure (.SetType A)
  | .FiniteMap ps d A B => do
    let e := Expr.FiniteMap ps d A B
    let g ← orFail (S.constOf A B) .signature e
    req (S.consts g && (S.constKey g).any (S.keyTyB (S.storedTy A))) .signature e
    req (S.kindAt B).isSome .noKind e
    kindIf S e A (fun k => ps.isEmpty || elK S.eqSorts k)
    let V ← inferWT Δ d
    fits S V B e
    let Us ← inferWTPairs Δ ps
    req (allFit S A (Us.map (·.1))) .mismatch e
    req (allFit S B (Us.map (·.2))) .mismatch e
    pure (.MapType A B)
  | .MapApply m x => do
    let e := Expr.MapApply m x
    let (A, B) ← mapOf S e (← inferWT Δ m)
    kindIf S e A (elK S.eqSorts)
    let V ← inferWT Δ x
    fits S V A e
    pure B
  | .MapUpdated m x y => do
    let e := Expr.MapUpdated m x y
    let (A, B) ← mapOf S e (← inferWT Δ m)
    kindIf S e A (elK S.eqSorts)
    let V ← inferWT Δ x
    fits S V A e
    let W ← inferWT Δ y
    fits S W B e
    pure (.MapType A B)
  | .MapMerge t a b => do
    let e := Expr.MapMerge t a b
    let (A, B) ← mapOf S e (← inferWT Δ a)
    let kk ← orFail (S.kindAt A) .noKind e
    let w ← orFail (S.kindAt B) .noKind e
    req (kk.key && w.key && !tabAtB (S.storedTy A) kk) .compared e
    let g ← orFail (S.mergeOf kk w) .signature e
    req (S.merges g kk) .signature e
    let T ← inferWT Δ t
    fits S T (.SetType A) e
    let V ← inferWT Δ b
    fits S V (.MapType A B) e
    pure (.MapType A B)
  | .RoundNearestTiesToEven => pure .RoundingModeType
  | .RoundNearestTiesToAway => pure .RoundingModeType
  | .RoundTowardPositive => pure .RoundingModeType
  | .RoundTowardNegative => pure .RoundingModeType
  | .RoundTowardZero => pure .RoundingModeType
  | .FPLiteral eb sb x => do
    req (bvBitsOk (eb + sb) (fp_canonical eb sb x)) .literal (.FPLiteral eb sb x)
    pure (.FPType eb sb)
  | .FPEquals a b => do fpCmpR S .eq (.FPEquals a b) (← inferWT Δ a) (← inferWT Δ b)
  | .FPLessThan a b => do fpCmpR S .lt (.FPLessThan a b) (← inferWT Δ a) (← inferWT Δ b)
  | .FPGreaterThan a b => do fpCmpR S .gt (.FPGreaterThan a b) (← inferWT Δ a) (← inferWT Δ b)
  | .FPLessEquals a b => do fpCmpR S .le (.FPLessEquals a b) (← inferWT Δ a) (← inferWT Δ b)
  | .FPGreaterEquals a b => do
    fpCmpR S .ge (.FPGreaterEquals a b) (← inferWT Δ a) (← inferWT Δ b)
  | .FPIsZero a => do fpClsR S .ZeroClass (.FPIsZero a) (← inferWT Δ a)
  | .FPIsInfinite a => do fpClsR S .InfiniteClass (.FPIsInfinite a) (← inferWT Δ a)
  | .FPIsNaN a => do fpClsR S .NaNClass (.FPIsNaN a) (← inferWT Δ a)
  | .FPIsNegative a => do fpClsR S .NegativeClass (.FPIsNegative a) (← inferWT Δ a)
  | .FPIsPositive a => do fpClsR S .PositiveClass (.FPIsPositive a) (← inferWT Δ a)
  | .FPIsNormal a => do fpClsR S .NormalClass (.FPIsNormal a) (← inferWT Δ a)
  | .FPIsSubnormal a => do fpClsR S .SubnormalClass (.FPIsSubnormal a) (← inferWT Δ a)
  | .FPUMinus a => do fpUnR S .neg (.FPUMinus a) (← inferWT Δ a)
  | .FPAbs a => do fpUnR S .abs (.FPAbs a) (← inferWT Δ a)
  | .FPMin a b => do fpBinR S .min (.FPMin a b) (← inferWT Δ a) (← inferWT Δ b)
  | .FPMax a b => do fpBinR S .max (.FPMax a b) (← inferWT Δ a) (← inferWT Δ b)
  | .Sqrt r a => do fpRUnR S .sqrt (.Sqrt r a) (← inferWT Δ r) (← inferWT Δ a)
  | .FPRound r a => do fpRUnR S .rti (.FPRound r a) (← inferWT Δ r) (← inferWT Δ a)
  | .FPAdd r a b => do
    fpRBinR S .add (.FPAdd r a b) (← inferWT Δ r) (← inferWT Δ a) (← inferWT Δ b)
  | .FPSub r a b => do
    fpRBinR S .sub (.FPSub r a b) (← inferWT Δ r) (← inferWT Δ a) (← inferWT Δ b)
  | .FPMul r a b => do
    fpRBinR S .mul (.FPMul r a b) (← inferWT Δ r) (← inferWT Δ a) (← inferWT Δ b)
  | .FPDiv r a b => do
    fpRBinR S .div (.FPDiv r a b) (← inferWT Δ r) (← inferWT Δ a) (← inferWT Δ b)
  | .FPFMA r a b c => do
    let e := Expr.FPFMA r a b c
    let R ← inferWT Δ r
    let U ← inferWT Δ a
    let (eb, sb) ← fpOfTy S e U
    fpFormat e eb sb
    fpSig S e (.fma eb sb)
    fits S R .RoundingModeType e
    let V ← inferWT Δ b
    fits S V (.FPType eb sb) e
    let W ← inferWT Δ c
    fits S W (.FPType eb sb) e
    pure (.FPType eb sb)
  | .FPCast eb sb r a => do
    let e := Expr.FPCast eb sb r a
    let R ← inferWT Δ r
    fits S R .RoundingModeType e
    let U ← inferWT Δ a
    let f ← orFail (fpFrom eb sb (viewTy S U)) .operand e
    fpFormat e eb sb
    fpSig S e f
    pure (.FPType eb sb)
  | .FPFromBinary eb sb a => do
    let e := Expr.FPFromBinary eb sb a
    let (_, w) ← bvTyOf S e (← inferWT Δ a)
    req (decide (w = eb + sb)) .width e
    fpFormat e eb sb
    fpSig S e (.fromBits eb sb)
    pure (.FPType eb sb)
  | .FPToReal a => do
    let e := Expr.FPToReal a
    let (eb, sb) ← fpOfTy S e (← inferWT Δ a)
    fpSig S e (.toReal eb sb)
    pure .RealType
  | .FPToBV w sg r a => do
    let e := Expr.FPToBV w sg r a
    let R ← inferWT Δ r
    fits S R .RoundingModeType e
    let (eb, sb) ← fpOfTy S e (← inferWT Δ a)
    fpFormat e eb sb
    req (decide (0 < w)) .width e
    fpSig S e (.toBv sg w eb sb)
    pure (.BVType sg w)
  | e@(.Forall _ _) => .error ⟨.noRule, e⟩
  | e@(.Error) => .error ⟨.noRule, e⟩
  | e@(.FiniteBag _ _) => .error ⟨.noRule, e⟩
  | e@(.BagAdd _ _) => .error ⟨.noRule, e⟩
  | e@(.MultiplicityInBag _ _) => .error ⟨.noRule, e⟩
  | e@(.BagIntersection _ _) => .error ⟨.noRule, e⟩
  | e@(.BagUnion _ _) => .error ⟨.noRule, e⟩
  | e@(.BagDifference _ _) => .error ⟨.noRule, e⟩
  | e@(.PropAnd _) => .error ⟨.noRule, e⟩
  | e@(.PropOr _) => .error ⟨.noRule, e⟩
  | e@(.PropImplies _ _) => .error ⟨.noRule, e⟩
  | e@(.PropNot _) => .error ⟨.noRule, e⟩
  | e@(.PropEquals _ _) => .error ⟨.noRule, e⟩
  | e@(.PropIf _ _ _) => .error ⟨.noRule, e⟩
  | e@(.PropAssume _ _) => .error ⟨.noRule, e⟩
  | e@(.ExtEquals _ _) => .error ⟨.noRule, e⟩
  | e@(.ExtElementOfSet _ _) => .error ⟨.noRule, e⟩
  | e@(.ExtSubsetOf _ _) => .error ⟨.noRule, e⟩
/-- A type of each expression. -/
def inferWTs (Δ : Id → Option Ty) : List Expr → WTM (List Ty)
  | [] => pure []
  | e :: es => do
    let T ← inferWT Δ e
    let Ts ← inferWTs Δ es
    pure (T :: Ts)
/-- A type of the key and of the value of each pair. -/
def inferWTPairs (Δ : Id → Option Ty) : List ExprPair → WTM (List (Ty × Ty))
  | [] => pure []
  | .ExprPair a b :: ps => do
    let A ← inferWT Δ a
    let B ← inferWT Δ b
    let Ts ← inferWTPairs Δ ps
    pure ((A, B) :: Ts)
end

/-- Whether `e` is of the type `T`. -/
def checkWT (Δ : Id → Option Ty) (e : Expr) (T : Ty) : WTM Unit := do
  let U ← inferWT S lc tys invOk Δ e
  fits S U T e

end

-- The cases of the soundness proofs share their `simp` sets, and the lists' recursions don't use
-- the assumption on `invOk` themselves.
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Soundness of each rule -/

section
variable {S : LSig} {lc : List Param → Expr → Option Id} {Δ : Id → Option Ty}

theorem fits_ok {U T : Ty} {e : Expr} {u : Unit} (h : fits S U T e = .ok u) :
    S.kindAt U = S.kindAt T := optKEq_eq (req_ok.mp h)

theorem numTy_of {T : Ty} (h : isNumTy T = true) : NumTy T := by
  cases T <;> simp [isNumTy] at h <;> constructor

theorem ordTy_of {T : Ty} (h : isOrdTy T = true) : OrdTy T := by
  cases T <;> simp [isOrdTy, isNumTy] at h <;> first | exact .char | exact .num (by constructor)

theorem remTy_of {T : Ty} (h : isRemTy T = true) :
    T = .IntegerType ∨ ∃ s w, T = .BVType s w := by
  cases T <;> simp [isRemTy] at h <;> simp

theorem arithR_sound {o : Expr → Expr → Expr} (ho : ArithOp o) {a b : Expr} {U V T : Ty}
    (ha : WT S lc Δ a U) (hb : WT S lc Δ b V) (h : arithR S (o a b) U V = .ok T) :
    WT S lc Δ (o a b) T := by
  simp only [arithR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, h1, _, h2, rfl⟩ := h
  exact .arith ho (numTy_of (req_ok.mp h1)) (ha.view rfl) (hb.fit h2)

theorem remR_sound {o : Expr → Expr → Expr} (ho : RemOp o) {a b : Expr} {U V T : Ty}
    (ha : WT S lc Δ a U) (hb : WT S lc Δ b V) (h : remR S (o a b) U V = .ok T) :
    WT S lc Δ (o a b) T := by
  simp only [remR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, h1, _, h2, rfl⟩ := h
  exact .rem ho (remTy_of (req_ok.mp h1)) (ha.view rfl) (hb.fit h2)

theorem ordR_sound {o : Expr → Expr → Expr} (ho : OrdOp o) {a b : Expr} {U V T : Ty}
    (ha : WT S lc Δ a U) (hb : WT S lc Δ b V) (h : ordR S (o a b) U V = .ok T) :
    WT S lc Δ (o a b) T := by
  simp only [ordR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, h1, _, h2, rfl⟩ := h
  exact .ord ho (ordTy_of (req_ok.mp h1)) (ha.view rfl) (hb.fit h2)

theorem bvTyOf_ok {e : Expr} {U : Ty} {r : Bool × Int} (h : bvTyOf S e U = .ok r) :
    viewTy S U = .BVType r.1 r.2 := by
  unfold bvTyOf at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem fpOfTy_ok {e : Expr} {U : Ty} {r : Int × Int} (h : fpOfTy S e U = .ok r) :
    viewTy S U = .FPType r.1 r.2 := by
  unfold fpOfTy at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem setOf_ok {e : Expr} {U A : Ty} (h : setOf S e U = .ok A) : viewTy S U = .SetType A := by
  unfold setOf at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem mapOf_ok {e : Expr} {U : Ty} {r : Ty × Ty} (h : mapOf S e U = .ok r) :
    viewTy S U = .MapType r.1 r.2 := by
  unfold mapOf at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem tupleOf_ok {e : Expr} {U : Ty} {Ts : List Ty} (h : tupleOf S e U = .ok Ts) :
    viewTy S U = .TupleType Ts := by
  unfold tupleOf at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem dataOf_ok {e : Expr} {U : Ty} {s : Id} (h : dataOf S e U = .ok s) :
    S.kindAt U = some (.data s) := by
  unfold dataOf at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem kindIf_ok {e : Expr} {A : Ty} {ok : LK → Bool} {u : Unit} (h : kindIf S e A ok = .ok u) :
    ∃ k, S.kindAt A = some k ∧ ok k = true := by
  simp only [kindIf, bind_ok, orFail_ok, req_ok] at h
  exact h

theorem fpSig_ok {e : Expr} {o : FpFn} {u : Unit} (h : fpSig S e o = .ok u) :
    ∃ g, fpLookup S o = some g := by
  simp only [fpSig, bind_ok, orFail_ok] at h
  obtain ⟨g, h, _⟩ := h
  exact ⟨g, h⟩

theorem fpFormat_ok {e : Expr} {eb sb : Int} {u : Unit} (h : fpFormat e eb sb = .ok u) :
    1 ≤ eb ∧ 2 ≤ sb := by
  simpa [fpFormat, req_ok] using h

theorem bitR_sound {o : Expr → Expr → Expr} (ho : BitwiseOp o) {a b : Expr} {U V T : Ty}
    (ha : WT S lc Δ a U) (hb : WT S lc Δ b V) (h : bitR S (o a b) U V = .ok T) :
    WT S lc Δ (o a b) T := by
  simp only [bitR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨s, w⟩, h1, _, h2, rfl⟩ := h
  exact .bitwise ho (ha.view (bvTyOf_ok h1)) (hb.fit h2)

theorem fpCmpR_sound {o : Expr → Expr → Expr} {c : FpCmp} (ho : FpCmpOp o c) {a b : Expr}
    {U V T : Ty} (ha : WT S lc Δ a U) (hb : WT S lc Δ b V) (h : fpCmpR S c (o a b) U V = .ok T) :
    WT S lc Δ (o a b) T := by
  simp only [fpCmpR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨eb, sb⟩, h1, _, h2, _, h3, rfl⟩ := h
  obtain ⟨g, h2⟩ := fpSig_ok h2
  exact .fpCmp ho h2 (ha.view (fpOfTy_ok h1)) (hb.fit h3)

theorem fpClsR_sound {o : Expr → Expr} {c : FPClass} (ho : FpClsOp o c) {a : Expr} {U T : Ty}
    (ha : WT S lc Δ a U) (h : fpClsR S c (o a) U = .ok T) : WT S lc Δ (o a) T := by
  simp only [fpClsR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨eb, sb⟩, h1, _, h2, rfl⟩ := h
  obtain ⟨g, h2⟩ := fpSig_ok h2
  exact .fpCls ho h2 (ha.view (fpOfTy_ok h1))

theorem fpUnR_sound {o : Expr → Expr} {u : FpU} (ho : FpUnOp o u) {a : Expr} {U T : Ty}
    (ha : WT S lc Δ a U) (h : fpUnR S u (o a) U = .ok T) : WT S lc Δ (o a) T := by
  simp only [fpUnR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨eb, sb⟩, h1, _, h2, _, h3, rfl⟩ := h
  obtain ⟨g, h3⟩ := fpSig_ok h3
  have hf := fpFormat_ok h2
  exact .fpUn ho hf.1 hf.2 h3 (ha.view (fpOfTy_ok h1))

theorem fpBinR_sound {o : Expr → Expr → Expr} {u : FpB} (ho : FpBinOp o u) {a b : Expr}
    {U V T : Ty} (ha : WT S lc Δ a U) (hb : WT S lc Δ b V) (h : fpBinR S u (o a b) U V = .ok T) :
    WT S lc Δ (o a b) T := by
  simp only [fpBinR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨eb, sb⟩, h1, _, h2, _, h3, _, h4, rfl⟩ := h
  obtain ⟨g, h3⟩ := fpSig_ok h3
  have hf := fpFormat_ok h2
  exact .fpBin ho hf.1 hf.2 h3 (ha.view (fpOfTy_ok h1)) (hb.fit h4)

theorem fpRUnR_sound {o : Expr → Expr → Expr} {u : FpRU} (ho : FpRUnOp o u) {r a : Expr}
    {R U T : Ty} (hr : WT S lc Δ r R) (ha : WT S lc Δ a U) (h : fpRUnR S u (o r a) R U = .ok T) :
    WT S lc Δ (o r a) T := by
  simp only [fpRUnR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨eb, sb⟩, h1, _, h2, _, h3, _, h4, rfl⟩ := h
  obtain ⟨g, h3⟩ := fpSig_ok h3
  have hf := fpFormat_ok h2
  exact .fpRUn ho hf.1 hf.2 h3 (hr.fit h4) (ha.view (fpOfTy_ok h1))

theorem fpRBinR_sound {o : Expr → Expr → Expr → Expr} {u : FpRB} (ho : FpRBinOp o u)
    {r a b : Expr} {R U V T : Ty} (hr : WT S lc Δ r R) (ha : WT S lc Δ a U) (hb : WT S lc Δ b V)
    (h : fpRBinR S u (o r a b) R U V = .ok T) : WT S lc Δ (o r a b) T := by
  simp only [fpRBinR, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨⟨eb, sb⟩, h1, _, h2, _, h3, _, h4, _, h5, rfl⟩ := h
  obtain ⟨g, h3⟩ := fpSig_ok h3
  have hf := fpFormat_ok h2
  exact .fpRBin ho hf.1 hf.2 h3 (hr.fit h4) (ha.view (fpOfTy_ok h1)) (hb.fit h5)

theorem fpFrom_of {eb sb : Int} {T : Ty} {f : FpFn} (h : fpFrom eb sb T = some f) :
    FpOf eb sb T f := by
  cases T <;> simp [fpFrom] at h <;> subst h <;> constructor

end

/-! ## Soundness of the checker -/

section
variable {S : LSig} {lc : List Param → Expr → Option Id} {tys : List Ty}
  {invOk : Id → List LK → Bool}
  (hInv : ∀ c ks, invOk c ks = true → InvLw S lc c ks)
include hInv

mutual
/-- The type that the checker gives an expression is one of it. -/
theorem inferWT_sound : ∀ (e : Expr) (Δ : Id → Option Ty) (T : Ty),
    inferWT S lc tys invOk Δ e = .ok T → WT S lc Δ e T
  | .Variable x, Δ, T, h => by
    simp only [inferWT, orFail_ok] at h
    exact .var h
  | .Let x a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, hk, hb⟩ := h
    exact .letE (req_ok.mp hk) (inferWT_sound a Δ A ha) (inferWT_sound b _ T hb)
  | .IntegerLiteral i, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .int i
  | .BooleanLiteral v, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .bool v
  | .FractionLiteral a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .real a b
  | .UnitLiteral, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .unit
  | .CharLiteral n, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, h1, rfl⟩ := h
    simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact .char h1.1 h1.2
  | .StringLiteral cs, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, h1, rfl⟩ := h
    rw [req_ok, List.all_eq_true] at h1
    exact .str fun c hc => of_decide_eq_true (h1 c hc)
  | .BVLiteral s w x, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, h1, rfl⟩ := h
    exact .bv (req_ok.mp h1)
  | .StringConcat a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, B, hb, _, h2, rfl⟩ := h
    exact .concat ((inferWT_sound a Δ A ha).fit h1) ((inferWT_sound b Δ B hb).fit h2)
  | .SubString a b c, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, B, hb, _, h2, C, hc, _, h3, rfl⟩ := h
    exact .substr ((inferWT_sound a Δ A ha).fit h1) ((inferWT_sound b Δ B hb).fit h2)
      ((inferWT_sound c Δ C hc).fit h3)
  | .StringLength a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, rfl⟩ := h
    exact .strlen ((inferWT_sound a Δ A ha).fit h1)
  | .Plus a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact arithR_sound .plus (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .Minus a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact arithR_sound .minus (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .Times a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact arithR_sound .times (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .Division a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact arithR_sound .division (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .Remainder a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact remR_sound .remainder (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .Modulo a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact remR_sound .modulo (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .LessThan a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact ordR_sound .lt (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .GreaterThan a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact ordR_sound .gt (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .LessEquals a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact ordR_sound .le (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .GreaterEquals a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact ordR_sound .ge (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .BVAnd a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact bitR_sound .and (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .BVOr a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact bitR_sound .or (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .BVXor a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact bitR_sound .xor (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .BVShiftLeft a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact bitR_sound .shl (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .BVAShiftRight a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact bitR_sound .ashr (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .BVLShiftRight a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact bitR_sound .lshr (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .UMinus a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, rfl⟩ := h
    exact .neg (numTy_of (req_ok.mp h1)) ((inferWT_sound a Δ A ha).view rfl)
  | .BVNot a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨s, w⟩, h1, rfl⟩ := h
    exact .bvnot ((inferWT_sound a Δ A ha).view (bvTyOf_ok h1))
  | .BVWideningCast a v, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨s, w⟩, h1, _, h2, rfl⟩ := h
    simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact .widen ((inferWT_sound a Δ A ha).view (bvTyOf_ok h1)) h2.1 h2.2
  | .BVNarrowingCast a v, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨s, w⟩, h1, _, h2, rfl⟩ := h
    simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact .narrow ((inferWT_sound a Δ A ha).view (bvTyOf_ok h1)) h2.1 h2.2
  | .BVUnsignedToSigned a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨s, w⟩, h1, _, h2, rfl⟩ := h
    have hs : s = false := by simpa [req_ok] using h2
    subst hs
    exact .toSigned ((inferWT_sound a Δ A ha).view (bvTyOf_ok h1))
  | .BVSignedToUnsigned a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨s, w⟩, h1, _, h2, rfl⟩ := h
    have hs : s = true := by simpa [req_ok] using h2
    subst hs
    exact .toUnsigned ((inferWT_sound a Δ A ha).view (bvTyOf_ok h1))
  | .BVToInt a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨s, w⟩, h1, rfl⟩ := h
    exact .toInt ((inferWT_sound a Δ A ha).view (bvTyOf_ok h1))
  | .IntToBV w s a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, _, h2, rfl⟩ := h
    exact .ofInt ((inferWT_sound a Δ A ha).fit h1) (by simpa [req_ok] using h2)
  | .Not a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, rfl⟩ := h
    exact .not ((inferWT_sound a Δ A ha).fit h1)
  | .And es, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨Us, hes, _, h1, rfl⟩ := h
    exact .and ((inferWTs_sound es Δ Us hes).all (req_ok.mp h1))
  | .Or es, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨Us, hes, _, h1, rfl⟩ := h
    exact .or ((inferWTs_sound es Δ Us hes).all (req_ok.mp h1))
  | .Implies a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, B, hb, _, h2, rfl⟩ := h
    exact .implies ((inferWT_sound a Δ A ha).fit h1) ((inferWT_sound b Δ B hb).fit h2)
  | .IfExpr c a b, Δ, T, h => by
    simp only [inferWT, bind_ok] at h
    obtain ⟨C, hc, _, h1, h⟩ := h
    have hc := (inferWT_sound c Δ C hc).fit h1
    split at h
    · next he =>
      cases isError_eq he
      exact .iteErrorL hc (inferWT_sound b Δ T h)
    · split at h
      · next he =>
        cases isError_eq he
        exact .iteErrorR hc (inferWT_sound a Δ T h)
      · simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨A, ha, B, hb, _, h2, rfl⟩ := h
        exact .ite hc (inferWT_sound a Δ A ha) ((inferWT_sound b Δ B hb).fit h2)
  | .Assume p a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨P, hp, _, h1, ha⟩ := h
    exact .assume ((inferWT_sound p Δ P hp).fit h1) (inferWT_sound a Δ T ha)
  | .Tuple es, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨Ts, hes, rfl⟩ := h
    obtain ⟨hl, hw⟩ := inferWTs_sound es Δ Ts hes
    exact .tuple hl hw
  | .TupleSelect a i, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, Ts, h1, _, h2, _, h3, h4⟩ := h
    exact .select (req_ok.mp h2) ((inferWT_sound a Δ A ha).view (tupleOf_ok h1))
      (of_decide_eq_true (req_ok.mp h3)) (orFail_ok.mp h4)
  | .Equals a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, _, h1, B, hb, _, h2, rfl⟩ := h
    exact .eq (kindIf_ok h1) (inferWT_sound a Δ A ha) ((inferWT_sound b Δ B hb).fit h2)
  | .FunctionInvocation f tps es, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨⟨g, ks, k⟩, h1, Ts, hes, _, h2, h3⟩ := h
    obtain ⟨hl, hw⟩ := inferWTs_sound es Δ Ts hes
    obtain ⟨hl', hk⟩ := kindsFit_spec (req_ok.mp h2)
    exact .call (orFail_ok.mp h1) (repTy_ok h3) hl (hl.trans hl') hk hw
  | .Application f es, Δ, T, h => by
    simp only [inferWT, bind_ok] at h
    obtain ⟨F, hf, h⟩ := h
    split at h
    · next g hF =>
      simp only [bind_ok] at h
      obtain ⟨⟨ks, k⟩, h1, Ts, hes, _, h2, h3⟩ := h
      obtain ⟨hl, hw⟩ := inferWTs_sound es Δ Ts hes
      obtain ⟨hl', hk⟩ := kindsFit_spec (req_ok.mp h2)
      exact .app (inferWT_sound f Δ F hf) hF (orFail_ok.mp h1) (repTy_ok h3) hl (hl.trans hl') hk hw
    · cases h
  | .UninterpretedCall f tps es, Δ, T, h => by
    simp only [inferWT, bind_ok] at h
    obtain ⟨⟨c, g⟩, h0, ⟨ks, k⟩, h1, Ts, hes, _, h2, h3⟩ := h
    obtain ⟨hl, hw⟩ := inferWTs_sound es Δ Ts hes
    obtain ⟨hl', hk⟩ := kindsFit_spec (req_ok.mp h2)
    refine .unint (c := c) ?_ (orFail_ok.mp h1) (repTy_ok h3) hl (hl.trans hl') hk hw
    have h0 := orFail_ok.mp h0
    cases tps with
    | nil =>
      cases hu : S.unints f with
      | some r => simp [hu] at h0; exact .inl ⟨rfl, by rw [h0]⟩
      | none => simp [hu] at h0; exact .inr ⟨fun _ => rfl, h0⟩
    | cons t tps => exact .inr ⟨fun h => by simp at h, by simpa using h0⟩
  | .Lambda ps b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨c, h1, k, h2, _, h3, _, h4, h5⟩ := h
    refine .lam (orFail_ok.mp h1) (orFail_ok.mp h2) (repTy_ok h5) (List.all_eq_true.mp (req_ok.mp h3)) ?_
    intro p hp
    have := List.all_eq_true.mp (req_ok.mp h4) p hp
    split at this
    · next U hU => exact ⟨U, hU, optKEq_eq this⟩
    · cases this
  | .ADT c tps es, Δ, T, h => by
    simp only [inferWT, bind_ok] at h
    obtain ⟨Ts, hes, h⟩ := h
    obtain ⟨hl, hw⟩ := inferWTs_sound es Δ Ts hes
    split at h
    · next g s k hq =>
      simp only [bind_ok] at h
      obtain ⟨_, h1, _, h1c, h⟩ := h
      split at h
      · next U =>
        simp only [bind_ok] at h
        obtain ⟨_, h2, h3⟩ := h
        match es, hl, hw with
        | [a], _, hw =>
          exact .quot hq (by simpa only [req_ok, Bool.not_eq_true'] using h1) (req_ok.mp h1c) (repTy_ok h3) (optKEq_eq (req_ok.mp h2))
            (hw 0 (by simp))
      · cases h
    · next hq =>
      simp only [bind_ok] at h
      obtain ⟨c', h1, ⟨s, ks⟩, h2, _, h3, _, h4, h5⟩ := h
      obtain ⟨hl', hk⟩ := kindsFit_spec (req_ok.mp h3)
      cases hi : (S.isPartial && (S.invs c).isSome) with
      | false =>
        exact .adt hq hi (orFail_ok.mp h1) (orFail_ok.mp h2) (repTy_ok h5) hl (hl.trans hl') hk hw
      | true =>
        simp only [req_ok, hi, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h4
        exact .adtInv hq h4.1 (hInv c ks h4.2) (orFail_ok.mp h1) (orFail_ok.mp h2) (repTy_ok h5) hl
          (hl.trans hl') hk hw
  | .ADTSelector a f, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, s, h1, _, h2, f', h3, kf, h4, h5⟩ := h
    exact .sel (inferWT_sound a Δ A ha) (dataOf_ok h1) (by simpa [req_ok] using h2) (orFail_ok.mp h3)
      (orFail_ok.mp h4) (repTy_ok h5)
  | .IsConstructor a c, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, s, h1, c', h2, rfl⟩ := h
    exact .isCtor (inferWT_sound a Δ A ha) (dataOf_ok h1) (orFail_ok.mp h2)
  | .FiniteSet es A, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, h1, Us, hes, _, h2, rfl⟩ := h
    exact .set (kindIf_ok h1) ((inferWTs_sound es Δ Us hes).all (req_ok.mp h2))
  | .SetAdd t a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, ht, A, h1, _, h2, V, ha, _, h3, rfl⟩ := h
    exact .setAdd (kindIf_ok h2) ((inferWT_sound t Δ U ht).view (setOf_ok h1))
      ((inferWT_sound a Δ V ha).fit h3)
  | .ElementOfSet a t, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, ht, A, h1, _, h2, V, ha, _, h3, rfl⟩ := h
    exact .elem (kindIf_ok h2) ((inferWT_sound a Δ V ha).fit h3)
      ((inferWT_sound t Δ U ht).view (setOf_ok h1))
  | .SubsetOf a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, ha, A, h1, _, h2, V, hb, _, h3, rfl⟩ := h
    exact .subset (kindIf_ok h2) ((inferWT_sound a Δ U ha).view (setOf_ok h1))
      ((inferWT_sound b Δ V hb).fit h3)
  | .SetUnion a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, ha, A, h1, _, h2, V, hb, _, h3, rfl⟩ := h
    exact .union (kindIf_ok h2) ((inferWT_sound a Δ U ha).view (setOf_ok h1))
      ((inferWT_sound b Δ V hb).fit h3)
  | .SetIntersection a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, ha, A, h1, _, h2, V, hb, _, h3, rfl⟩ := h
    exact .inter (kindIf_ok h2) ((inferWT_sound a Δ U ha).view (setOf_ok h1))
      ((inferWT_sound b Δ V hb).fit h3)
  | .SetDifference a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, ha, A, h1, _, h2, V, hb, _, h3, rfl⟩ := h
    exact .diff (kindIf_ok h2) ((inferWT_sound a Δ U ha).view (setOf_ok h1))
      ((inferWT_sound b Δ V hb).fit h3)
  | .FiniteMap ps d A B, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨g, h1, _, h2, _, h3, _, h4, V, hd, _, h5, Us, hps, _, h6, _, h7, rfl⟩ := h
    obtain ⟨k, hk, hek⟩ := kindIf_ok h4
    obtain ⟨hl, hw⟩ := inferWTPairs_sound ps Δ Us hps
    refine .map (orFail_ok.mp h1) (req_ok.mp h2) (req_ok.mp h3) ⟨k, hk, fun hne => ?_⟩
      ((inferWT_sound d Δ V hd).fit h5) (fun i hi => ?_) (fun i hi => ?_)
    · cases ps with
      | nil => exact absurd rfl hne
      | cons _ _ => simpa using hek
    · refine .conv (hw i hi).1 (optKEq_eq (List.all_eq_true.mp (req_ok.mp h6) _ ?_))
      exact List.mem_map_of_mem (List.getElem_mem (hl ▸ hi))
    · refine .conv (hw i hi).2 (optKEq_eq (List.all_eq_true.mp (req_ok.mp h7) _ ?_))
      exact List.mem_map_of_mem (List.getElem_mem (hl ▸ hi))
  | .MapApply m x, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, hm, ⟨A, B⟩, h1, _, h2, V, hx, _, h3, rfl⟩ := h
    exact .get (kindIf_ok h2) ((inferWT_sound m Δ U hm).view (mapOf_ok h1))
      ((inferWT_sound x Δ V hx).fit h3)
  | .MapUpdated m x y, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, hm, ⟨A, B⟩, h1, _, h2, V, hx, _, h3, W, hy, _, h4, rfl⟩ := h
    exact .upd (kindIf_ok h2) ((inferWT_sound m Δ U hm).view (mapOf_ok h1))
      ((inferWT_sound x Δ V hx).fit h3) ((inferWT_sound y Δ W hy).fit h4)
  | .MapMerge t a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨U, ha, ⟨A, B⟩, h1, kk, h2, w, h3, _, h4, g, h5, _, h6, V, ht, _, h7, W, hb, _, h8, rfl⟩ := h
    simp only [req_ok, Bool.and_eq_true, Bool.not_eq_true'] at h4
    exact .merge ⟨kk, w, orFail_ok.mp h2, orFail_ok.mp h3, h4.1.1, h4.1.2, orFail_ok.mp h5, req_ok.mp h6, h4.2⟩
      ((inferWT_sound t Δ V ht).fit h7) ((inferWT_sound a Δ U ha).view (mapOf_ok h1))
      ((inferWT_sound b Δ W hb).fit h8)
  | .RoundNearestTiesToEven, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .rm .rne
  | .RoundNearestTiesToAway, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .rm .rna
  | .RoundTowardPositive, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .rm .rtp
  | .RoundTowardNegative, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .rm .rtn
  | .RoundTowardZero, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .rm .rtz
  | .FPLiteral eb sb x, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, h1, rfl⟩ := h
    exact .fp (req_ok.mp h1)
  | .FPEquals a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact fpCmpR_sound .eq (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .FPLessThan a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact fpCmpR_sound .lt (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .FPGreaterThan a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact fpCmpR_sound .gt (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .FPLessEquals a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact fpCmpR_sound .le (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .FPGreaterEquals a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact fpCmpR_sound .ge (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .FPIsZero a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpClsR_sound .zero (inferWT_sound a Δ A ha) h
  | .FPIsInfinite a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpClsR_sound .inf (inferWT_sound a Δ A ha) h
  | .FPIsNaN a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpClsR_sound .nan (inferWT_sound a Δ A ha) h
  | .FPIsNegative a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpClsR_sound .neg (inferWT_sound a Δ A ha) h
  | .FPIsPositive a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpClsR_sound .pos (inferWT_sound a Δ A ha) h
  | .FPIsNormal a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpClsR_sound .normal (inferWT_sound a Δ A ha) h
  | .FPIsSubnormal a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpClsR_sound .subnormal (inferWT_sound a Δ A ha) h
  | .FPUMinus a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpUnR_sound .neg (inferWT_sound a Δ A ha) h
  | .FPAbs a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, h⟩ := h
    exact fpUnR_sound .abs (inferWT_sound a Δ A ha) h
  | .FPMin a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact fpBinR_sound .min (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .FPMax a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    exact fpBinR_sound .max (inferWT_sound a Δ A ha) (inferWT_sound b Δ B hb) h
  | .Sqrt r a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, A, ha, h⟩ := h
    exact fpRUnR_sound .sqrt (inferWT_sound r Δ R hr) (inferWT_sound a Δ A ha) h
  | .FPRound r a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, A, ha, h⟩ := h
    exact fpRUnR_sound .round (inferWT_sound r Δ R hr) (inferWT_sound a Δ A ha) h
  | .FPAdd r a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, A, ha, B, hb, h⟩ := h
    exact fpRBinR_sound .add (inferWT_sound r Δ R hr) (inferWT_sound a Δ A ha)
      (inferWT_sound b Δ B hb) h
  | .FPSub r a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, A, ha, B, hb, h⟩ := h
    exact fpRBinR_sound .sub (inferWT_sound r Δ R hr) (inferWT_sound a Δ A ha)
      (inferWT_sound b Δ B hb) h
  | .FPMul r a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, A, ha, B, hb, h⟩ := h
    exact fpRBinR_sound .mul (inferWT_sound r Δ R hr) (inferWT_sound a Δ A ha)
      (inferWT_sound b Δ B hb) h
  | .FPDiv r a b, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, A, ha, B, hb, h⟩ := h
    exact fpRBinR_sound .div (inferWT_sound r Δ R hr) (inferWT_sound a Δ A ha)
      (inferWT_sound b Δ B hb) h
  | .FPFMA r a b c, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, A, ha, ⟨eb, sb⟩, h1, _, h2, _, h3, _, h4, V, hb, _, h5, W, hc, _, h6, rfl⟩ := h
    obtain ⟨g, h3⟩ := fpSig_ok h3
    have hf := fpFormat_ok h2
    exact .fpFma hf.1 hf.2 h3 ((inferWT_sound r Δ R hr).fit h4)
      ((inferWT_sound a Δ A ha).view (fpOfTy_ok h1)) ((inferWT_sound b Δ V hb).fit h5)
      ((inferWT_sound c Δ W hc).fit h6)
  | .FPCast eb sb r a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, _, h1, A, ha, f, h2, _, h3, _, h4, rfl⟩ := h
    obtain ⟨g, h4⟩ := fpSig_ok h4
    have hf := fpFormat_ok h3
    exact .fpCast (fpFrom_of (orFail_ok.mp h2)) hf.1 hf.2 h4 ((inferWT_sound r Δ R hr).fit h1)
      ((inferWT_sound a Δ A ha).view rfl)
  | .FPFromBinary eb sb a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨s, w⟩, h1, _, h2, _, h3, _, h4, rfl⟩ := h
    obtain ⟨g, h4⟩ := fpSig_ok h4
    have hf := fpFormat_ok h3
    have hw : w = eb + sb := by simpa [req_ok] using h2
    subst hw
    exact .fpBits hf.1 hf.2 h4 ((inferWT_sound a Δ A ha).view (bvTyOf_ok h1))
  | .FPToReal a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, ⟨eb, sb⟩, h1, _, h2, rfl⟩ := h
    obtain ⟨g, h2⟩ := fpSig_ok h2
    exact .fpReal h2 ((inferWT_sound a Δ A ha).view (fpOfTy_ok h1))
  | .FPToBV w sg r a, Δ, T, h => by
    simp only [inferWT, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨R, hr, _, h1, A, ha, ⟨eb, sb⟩, h2, _, h3, _, h4, _, h5, rfl⟩ := h
    obtain ⟨g, h5⟩ := fpSig_ok h5
    have hf := fpFormat_ok h3
    exact .fpBv hf.1 hf.2 (of_decide_eq_true (req_ok.mp h4)) h5 ((inferWT_sound r Δ R hr).fit h1)
      ((inferWT_sound a Δ A ha).view (fpOfTy_ok h2))
  | .Forall _ _, Δ, T, h => by
    simp [inferWT] at h
  | .Error, Δ, T, h => by
    simp [inferWT] at h
  | .FiniteBag _ _, Δ, T, h => by
    simp [inferWT] at h
  | .BagAdd _ _, Δ, T, h => by
    simp [inferWT] at h
  | .MultiplicityInBag _ _, Δ, T, h => by
    simp [inferWT] at h
  | .BagIntersection _ _, Δ, T, h => by
    simp [inferWT] at h
  | .BagUnion _ _, Δ, T, h => by
    simp [inferWT] at h
  | .BagDifference _ _, Δ, T, h => by
    simp [inferWT] at h
  | .PropAnd _, Δ, T, h => by
    simp [inferWT] at h
  | .PropOr _, Δ, T, h => by
    simp [inferWT] at h
  | .PropImplies _ _, Δ, T, h => by
    simp [inferWT] at h
  | .PropNot _, Δ, T, h => by
    simp [inferWT] at h
  | .PropEquals _ _, Δ, T, h => by
    simp [inferWT] at h
  | .PropIf _ _ _, Δ, T, h => by
    simp [inferWT] at h
  | .PropAssume _ _, Δ, T, h => by
    simp [inferWT] at h
  | .ExtEquals _ _, Δ, T, h => by
    simp [inferWT] at h
  | .ExtElementOfSet _ _, Δ, T, h => by
    simp [inferWT] at h
  | .ExtSubsetOf _ _, Δ, T, h => by
    simp [inferWT] at h
/-- `inferWT_sound` of each expression. -/
theorem inferWTs_sound : ∀ (es : List Expr) (Δ : Id → Option Ty) (Ts : List Ty),
    inferWTs S lc tys invOk Δ es = .ok Ts → WTs S lc Δ es Ts
  | [], Δ, Ts, h => by
    simp only [inferWTs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi => by simp at hi⟩
  | e :: es, Δ, Ts, h => by
    simp only [inferWTs, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, As, has, rfl⟩ := h
    obtain ⟨hl, hw⟩ := inferWTs_sound es Δ As has
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact inferWT_sound e Δ A ha
    | succ i => exact hw i (by simpa using hi)
/-- `inferWT_sound` of the key and of the value of each pair. -/
theorem inferWTPairs_sound : ∀ (ps : List ExprPair) (Δ : Id → Option Ty) (Ts : List (Ty × Ty)),
    inferWTPairs S lc tys invOk Δ ps = .ok Ts → ∃ hl : ps.length = Ts.length,
      ∀ (i : Nat) (hi : i < ps.length), WT S lc Δ (pairFst ps[i]) (Ts[i]'(hl ▸ hi)).1 ∧
        WT S lc Δ (pairSnd ps[i]) (Ts[i]'(hl ▸ hi)).2
  | [], Δ, Ts, h => by
    simp only [inferWTPairs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi => by simp at hi⟩
  | .ExprPair a b :: ps, Δ, Ts, h => by
    simp only [inferWTPairs, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨A, ha, B, hb, As, has, rfl⟩ := h
    obtain ⟨hl, hw⟩ := inferWTPairs_sound ps Δ As has
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨inferWT_sound a Δ A ha, inferWT_sound b Δ B hb⟩
    | succ i => exact hw i (by simpa using hi)
end

/-- **The checker succeeds only if the expression is well typed**, at the type that is expected. -/
theorem checkWT_sound {Δ : Id → Option Ty} {e : Expr} {T : Ty} {u : Unit}
    (h : checkWT S lc tys invOk Δ e T = .ok u) : WT S lc Δ e T := by
  simp only [checkWT, bind_ok] at h
  obtain ⟨U, hU, h⟩ := h
  exact (inferWT_sound hInv e Δ U hU).fit h

end

/-! ## Propositions -/

/-- `ParamKinds`, decided. -/
def paramKindsB (S : LSig) : List Param → List LK → Bool
  | [], [] => true
  | .Param _ T :: ps, k :: ks => optKEq (S.kindAt T) (some k) && paramKindsB S ps ks
  | _, _ => false

theorem paramKindsB_spec {S : LSig} : ∀ {ps : List Param} {ks : List LK},
    paramKindsB S ps ks = true → ParamKinds S ps ks
  | [], [], _ => trivial
  | .Param _ _ :: ps, _ :: ks, h => by
    simp only [paramKindsB, Bool.and_eq_true] at h
    exact ⟨optKEq_eq h.1, paramKindsB_spec h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [paramKindsB] at h

section
variable (S : LSig) (lc : List Param → Expr → Option Id) (tys : List Ty)
  (invOk : Id → List LK → Bool) (Q : Id → Bool)

/-- Whether `e` is a Boolean, as a proposition. -/
def checkBoolP (Δ : Id → Option Ty) (e : Expr) : WTM Unit :=
  checkWT S lc tys invOk Δ e .BooleanType

mutual
/-- Whether `e` is a well-formed proposition, under quantifiers over the parameters `B`, where the
names of the parameters are those of which `Q` holds. -/
def checkWP (Δ : Id → Option Ty) (B : List Id) : Expr → WTM Unit
  | .Forall ps b => do
    let e := Expr.Forall ps b
    req (!S.loose) .quantifier e
    let (ks, _) ← orFail (quantKs S ps (S.quantParams ps (param_ids ps))) .quantifier e
    req (paramKindsB S ps ks) .quantifier e
    req (decide (param_ids (S.quantParams ps (param_ids ps)) = param_ids ps)) .quantifier e
    req (decide (param_ids ps).Nodup) .quantifier e
    req ((param_ids ps).all fun x => Q x && !B.contains x) .quantifier e
    checkWP (bindPs Δ ps) (param_ids ps ++ B) b
  | .PropNot a => checkWP Δ B a
  | .PropAnd es => checkWPs Δ B es
  | .PropOr es => checkWPs Δ B es
  | .PropImplies a b => do
    checkWP Δ B a
    checkWP Δ B b
  | .PropEquals a b => do
    checkWP Δ B a
    checkWP Δ B b
  | .PropIf c a b => do
    checkWP Δ B c
    checkWP Δ B a
    checkWP Δ B b
  | e => checkBoolP S lc tys invOk Δ e
/-- `checkWP` of each proposition. -/
def checkWPs (Δ : Id → Option Ty) (B : List Id) : List Expr → WTM Unit
  | [] => pure ()
  | e :: es => do
    checkWP Δ B e
    checkWPs Δ B es
end

end

section
variable {S : LSig} {lc : List Param → Expr → Option Id} {tys : List Ty}
  {invOk : Id → List LK → Bool} {Q : Id → Bool}
  (hInv : ∀ c ks, invOk c ks = true → InvLw S lc c ks)
include hInv

theorem checkBoolP_sound {Δ : Id → Option Ty} {B : List Id} {e : Expr} {u : Unit}
    (h : checkBoolP S lc tys invOk Δ e = .ok u) : WP S lc (fun x => Q x = true) Δ B e :=
  .bool (checkWT_sound hInv h)

mutual
/-- **The checker succeeds only if the proposition is well formed.** -/
theorem checkWP_sound : ∀ (e : Expr) (Δ : Id → Option Ty) (B : List Id),
    checkWP S lc tys invOk Q Δ B e = .ok () → WP S lc (fun x => Q x = true) Δ B e
  | .Forall ps b, Δ, B, h => by
    simp only [checkWP, bind_ok, orFail_ok] at h
    obtain ⟨_, h0, ks, h1, _, h2, _, h3, _, h4, _, h5, h6⟩ := h
    refine .all (by simpa using req_ok.mp h0) h1 (paramKindsB_spec (req_ok.mp h2)) (of_decide_eq_true (req_ok.mp h3))
      (of_decide_eq_true (req_ok.mp h4)) (fun x hx => ?_) (checkWP_sound b _ _ h6)
    have := List.all_eq_true.mp (req_ok.mp h5) x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      at this
    exact this
  | .PropNot a, Δ, B, h => by
    simp only [checkWP] at h
    exact .not (checkWP_sound a Δ B h)
  | .PropAnd es, Δ, B, h => by
    simp only [checkWP] at h
    exact .and (checkWPs_sound es Δ B h)
  | .PropOr es, Δ, B, h => by
    simp only [checkWP] at h
    exact .or (checkWPs_sound es Δ B h)
  | .PropImplies a b, Δ, B, h => by
    simp only [checkWP, bind_ok] at h
    obtain ⟨_, ha, hb⟩ := h
    exact .implies (checkWP_sound a Δ B ha) (checkWP_sound b Δ B hb)
  | .PropEquals a b, Δ, B, h => by
    simp only [checkWP, bind_ok] at h
    obtain ⟨_, ha, hb⟩ := h
    exact .equals (checkWP_sound a Δ B ha) (checkWP_sound b Δ B hb)
  | .PropIf c a b, Δ, B, h => by
    simp only [checkWP, bind_ok] at h
    obtain ⟨_, hc, _, ha, hb⟩ := h
    exact .ite (checkWP_sound c Δ B hc) (checkWP_sound a Δ B ha) (checkWP_sound b Δ B hb)
  | .Assume _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Variable _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Let _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Application _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Lambda _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .UninterpretedCall _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Error, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FunctionInvocation _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .IfExpr _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .CharLiteral _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVLiteral _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .IntegerLiteral _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FractionLiteral _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPLiteral _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BooleanLiteral _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .StringLiteral _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .UnitLiteral, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .RoundNearestTiesToEven, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .RoundNearestTiesToAway, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .RoundTowardPositive, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .RoundTowardNegative, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .RoundTowardZero, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .ADT _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .IsConstructor _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .ADTSelector _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Equals _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .And _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Or _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Implies _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Not _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .StringConcat _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .SubString _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .StringLength _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Plus _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Minus _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .UMinus _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Times _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Division _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Remainder _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Modulo _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .LessThan _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .GreaterThan _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .LessEquals _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .GreaterEquals _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVNot _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVAnd _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVOr _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVXor _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVShiftLeft _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVAShiftRight _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVLShiftRight _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVNarrowingCast _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVWideningCast _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVUnsignedToSigned _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVSignedToUnsigned _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BVToInt _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .IntToBV _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPEquals _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPAdd _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPSub _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPUMinus _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPFMA _ _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPMul _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPDiv _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPAbs _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPMax _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPMin _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPRound _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Sqrt _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPCast _ _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPFromBinary _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPToBV _ _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPToReal _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPLessThan _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPGreaterThan _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPLessEquals _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPGreaterEquals _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPIsZero _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPIsInfinite _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPIsNaN _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPIsNegative _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPIsPositive _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPIsNormal _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FPIsSubnormal _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .Tuple _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .TupleSelect _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FiniteSet _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .SetAdd _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .ElementOfSet _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .SubsetOf _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .SetIntersection _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .SetUnion _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .SetDifference _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FiniteBag _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BagAdd _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .MultiplicityInBag _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BagIntersection _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BagUnion _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .BagDifference _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .FiniteMap _ _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .MapApply _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .MapUpdated _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .MapMerge _ _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .PropAssume _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .ExtEquals _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .ExtElementOfSet _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
  | .ExtSubsetOf _ _, Δ, B, h => by
    simp only [checkWP] at h
    exact checkBoolP_sound hInv h
/-- `checkWP_sound` of each proposition. -/
theorem checkWPs_sound : ∀ (es : List Expr) (Δ : Id → Option Ty) (B : List Id),
    checkWPs S lc tys invOk Q Δ B es = .ok () → ∀ e ∈ es, WP S lc (fun x => Q x = true) Δ B e
  | [], _, _, _ => fun _ he => by cases he
  | a :: es, Δ, B, h => by
    simp only [checkWPs, bind_ok] at h
    obtain ⟨_, ha, has⟩ := h
    exact List.forall_mem_cons.mpr ⟨checkWP_sound a Δ B ha, checkWPs_sound es Δ B has⟩
end

end

end Inox.Lowered
