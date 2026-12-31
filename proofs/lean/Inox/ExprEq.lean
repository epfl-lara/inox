/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# Structural equality of types and expressions

`tyBeq` and `exprBeq` decide the syntactic equality of the types and the expressions of the
semantics (`tyBeq_eq`, `exprBeq_eq`), on all their constructors. The semantics derives no
`DecidableEq` for them (its handler doesn't apply to the nested mutual block), so this is the one
equality that the checks use. It compares through `tyFullEqFuel` and `exprEqFuel`, with as much
fuel as the depth of the first operand.
-/

namespace Inox

open Inox.Semantics

/-- Computable equality on `List Int`. -/
def intsBeq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && intsBeq xs ys
  | _, _ => false

mutual
/-- Structural AST depth of a `Ty`, for bounding fuel in computable checks. -/
def tyDepth : Ty → Nat
  | .TupleType ts => 1 + tysDepth ts
  | .SetType t | .BagType t => 1 + tyDepth t
  | .MapType k v => 1 + max (tyDepth k) (tyDepth v)
  | .FunctionType ts t => 1 + max (tysDepth ts) (tyDepth t)
  | .ADTType _ ts => 1 + tysDepth ts
  | .RefinementType _ t p => 1 + max (tyDepth t) (exprDepth p)
  | .PiType ps t | .SigmaType ps t => 1 + max (paramsDepth ps) (tyDepth t)
  | _ => 1

/-- Max depth over `List Ty`. -/
def tysDepth : List Ty → Nat
  | [] => 0
  | t :: ts => max (tyDepth t) (tysDepth ts)

/-- Depth of `Param`. -/
def paramDepth : Param → Nat
  | .Param _ t => tyDepth t

/-- Max depth over `List Param`. -/
def paramsDepth : List Param → Nat
  | [] => 0
  | p :: ps => max (paramDepth p) (paramsDepth ps)

/-- Structural AST depth of an `Expr`, for bounding fuel in computable checks. -/
def exprDepth : Expr → Nat
  | .Assume p b => 1 + max (exprDepth p) (exprDepth b)
  | .Variable _ => 1
  | .Let _ v b => 1 + max (exprDepth v) (exprDepth b)
  | .Application f as => 1 + max (exprDepth f) (exprsDepth as)
  | .Lambda ps b | .Forall ps b => 1 + max (paramsDepth ps) (exprDepth b)
  | .UninterpretedCall _ ts as | .FunctionInvocation _ ts as | .ADT _ ts as =>
    1 + max (tysDepth ts) (exprsDepth as)
  | .Error => 1
  | .IfExpr c t e | .SubString c t e | .FPAdd c t e | .FPSub c t e
  | .FPMul c t e | .FPDiv c t e | .MapUpdated c t e | .MapMerge c t e
  | .PropIf c t e => 1 + max (exprDepth c) (max (exprDepth t) (exprDepth e))
  | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => 1
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e | .UMinus e
  | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _ | .BVUnsignedToSigned e
  | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e | .FPUMinus e | .FPAbs e
  | .FPFromBinary _ _ e | .FPToReal e | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e
  | .FPIsNegative e | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => 1 + exprDepth e
  | .Equals l r | .Implies l r | .StringConcat l r | .Plus l r | .Minus l r
  | .Times l r | .Division l r | .Remainder l r | .Modulo l r | .LessThan l r
  | .GreaterThan l r | .LessEquals l r | .GreaterEquals l r | .BVAnd l r | .BVOr l r
  | .BVXor l r | .BVShiftLeft l r | .BVAShiftRight l r | .BVLShiftRight l r
  | .FPEquals l r | .FPMax l r | .FPMin l r | .FPRound l r | .Sqrt l r
  | .FPCast _ _ l r | .FPToBV _ _ l r | .FPLessThan l r | .FPGreaterThan l r
  | .FPLessEquals l r | .FPGreaterEquals l r | .SetAdd l r | .ElementOfSet l r
  | .SubsetOf l r | .SetIntersection l r | .SetUnion l r | .SetDifference l r
  | .BagAdd l r | .MultiplicityInBag l r | .BagIntersection l r | .BagUnion l r
  | .BagDifference l r | .MapApply l r | .PropImplies l r | .PropEquals l r
  | .PropAssume l r | .ExtEquals l r | .ExtElementOfSet l r | .ExtSubsetOf l r =>
    1 + max (exprDepth l) (exprDepth r)
  | .And es | .Or es | .Tuple es | .PropAnd es | .PropOr es => 1 + exprsDepth es
  | .FPFMA r a b c => 1 + max (exprDepth r) (max (exprDepth a) (max (exprDepth b) (exprDepth c)))
  | .FiniteSet es t => 1 + max (exprsDepth es) (tyDepth t)
  | .FiniteBag ps t => 1 + max (exprPairsDepth ps) (tyDepth t)
  | .FiniteMap ps d k v =>
    1 + max (exprPairsDepth ps) (max (exprDepth d) (max (tyDepth k) (tyDepth v)))

/-- Max depth over `List Expr`. -/
def exprsDepth : List Expr → Nat
  | [] => 0
  | e :: es => max (exprDepth e) (exprsDepth es)

/-- Depth of `ExprPair`. -/
def exprPairDepth : ExprPair → Nat
  | .ExprPair a b => max (exprDepth a) (exprDepth b)

/-- Max depth over `List ExprPair`. -/
def exprPairsDepth : List ExprPair → Nat
  | [] => 0
  | p :: ps => max (exprPairDepth p) (exprPairsDepth ps)
end

/-- Three-valued conjunction (`none` = out of fuel), of values of which the first isn't `some false`. -/
def optAndThen : Option Bool → Option Bool → Option Bool
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Three-valued conjunction (`none` = out of fuel). The second value isn't computed where the first is
`some false`. -/
@[macro_inline] def optAnd (a b : Option Bool) : Option Bool :=
  match a with
  | some false => some false
  | a => optAndThen a b

private theorem optAnd_spec {o1 o2 : Option Bool} {P Q : Prop}
    (h1 : ∀ b, o1 = some b → (b = true ↔ P))
    (h2 : ∀ b, o2 = some b → (b = true ↔ Q)) :
    ∀ b, optAnd o1 o2 = some b → (b = true ↔ P ∧ Q) := by
  intro b h
  cases o1 with
  | none =>
    cases o2 with
    | none => simp [optAnd, optAndThen] at h
    | some y =>
      cases y
      · simp only [optAnd, optAndThen, Option.some.injEq] at h
        subst h
        exact ⟨(fun hf => Bool.noConfusion hf), fun ⟨_, hq⟩ => (h2 false rfl).mpr hq⟩
      · simp [optAnd, optAndThen] at h
  | some x =>
    cases x
    · simp only [optAnd, Option.some.injEq] at h
      subst h
      exact ⟨(fun hf => Bool.noConfusion hf), fun ⟨hp, _⟩ => (h1 false rfl).mpr hp⟩
    · cases o2 with
      | none => simp [optAnd, optAndThen] at h
      | some y =>
        cases y
        · simp only [optAnd, optAndThen, Option.some.injEq] at h
          subst h
          exact ⟨(fun hf => Bool.noConfusion hf), fun ⟨_, hq⟩ => (h2 false rfl).mpr hq⟩
        · simp only [optAnd, optAndThen, Option.some.injEq] at h
          subst h
          exact ⟨fun _ => ⟨(h1 true rfl).mp rfl, (h2 true rfl).mp rfl⟩, fun _ => rfl⟩

private theorem optBool_iff_true {r : Bool} {P : Prop} (hP : P)
    (h : some true = some r) : r = true ↔ P := by
  cases h; exact ⟨fun _ => hP, fun _ => rfl⟩

private theorem optBool_iff_false {r : Bool} {P : Prop} (hP : ¬ P)
    (h : some false = some r) : r = true ↔ P := by
  cases h; exact ⟨(fun hf => Bool.noConfusion hf), fun hp => absurd hp hP⟩

private theorem beq_spec {α : Type} [BEq α] [LawfulBEq α] (x y : α) (r : Bool)
    (h : some (x == y) = some r) : r = true ↔ x = y := by
  cases h; exact beq_iff_eq

private theorem pairBeq_spec {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (x x' : α) (y y' : β) (r : Bool) (h : some (x == x' && y == y') = some r) :
    r = true ↔ x = x' ∧ y = y' := by
  cases h; simp [Bool.and_eq_true, beq_iff_eq]

theorem intsBeq_spec (xs ys : List Int) (r : Bool)
    (h : some (intsBeq xs ys) = some r) : r = true ↔ xs = ys := by
  cases h
  induction xs generalizing ys with
  | nil => cases ys <;> simp [intsBeq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [intsBeq]
    | cons y ys => simp [intsBeq, Bool.and_eq_true, beq_iff_eq, ih ys]

/-- Three-valued list equality. -/
def listEqM {α : Type} (eq : α → α → Option Bool) : List α → List α → Option Bool
  | [], [] => some true
  | x :: xs, y :: ys => optAnd (eq x y) (listEqM eq xs ys)
  | _, _ => some false

theorem listEqM_spec {α : Type} {eq : α → α → Option Bool}
    (heq : ∀ x y b, eq x y = some b → (b = true ↔ x = y)) :
    ∀ (xs ys : List α) (b : Bool), listEqM eq xs ys = some b → (b = true ↔ xs = ys)
  | [], [], b, h => by cases h; simp
  | [], _ :: _, b, h => by cases h; simp
  | _ :: _, [], b, h => by cases h; simp
  | x :: xs, y :: ys, b, h => by
    dsimp only [listEqM] at h
    exact Iff.trans
      (optAnd_spec (fun r hr => heq x y r hr) (fun r hr => listEqM_spec heq xs ys r hr) b h)
      ⟨fun ⟨hxy, htl⟩ => by rw [hxy, htl], fun he => by cases he; exact ⟨rfl, rfl⟩⟩

/-- One step of `Param` structural equality (`Option Bool`). -/
def paramEqMWith (tyF : Ty → Ty → Option Bool) (a b : Param) : Option Bool :=
  match a, b with
  | .Param x t, .Param y u => optAnd (some (x == y)) (tyF t u)

theorem paramEqMWith_spec {tyF : Ty → Ty → Option Bool}
    (ht : ∀ a b r, tyF a b = some r → (r = true ↔ a = b)) (a b : Param) (r : Bool)
    (h : paramEqMWith tyF a b = some r) : r = true ↔ a = b := by
  cases a with
  | Param x t =>
    cases b with
    | Param y u =>
      dsimp only [paramEqMWith] at h
      exact Iff.trans (optAnd_spec (beq_spec x y) (ht t u) r h)
        ⟨fun ⟨hx, htu⟩ => by rw [hx, htu], fun he => by cases he; exact ⟨rfl, rfl⟩⟩

/-- One step of `ExprPair` structural equality (`Option Bool`). -/
def exprPairEqMWith (exF : Expr → Expr → Option Bool) (a b : ExprPair) : Option Bool :=
  match a, b with
  | .ExprPair x y, .ExprPair x' y' => optAnd (exF x x') (exF y y')

theorem exprPairEqMWith_spec {exF : Expr → Expr → Option Bool}
    (he : ∀ a b r, exF a b = some r → (r = true ↔ a = b)) (a b : ExprPair) (r : Bool)
    (h : exprPairEqMWith exF a b = some r) : r = true ↔ a = b := by
  cases a with
  | ExprPair x y =>
    cases b with
    | ExprPair x' y' =>
      dsimp only [exprPairEqMWith] at h
      exact Iff.trans (optAnd_spec (he x x') (he y y') r h)
        ⟨fun ⟨hx, hy⟩ => by rw [hx, hy], fun he => by cases he; exact ⟨rfl, rfl⟩⟩

/-- One step of structural equality on all `Ty` values (`Option Bool`). -/
def tyFullEqStep (tyF : Ty → Ty → Option Bool) (exF : Expr → Expr → Option Bool)
    (a b : Ty) : Option Bool :=
  match a with
  | .IntegerType => match b with | .IntegerType => some true | _ => some false
  | .BooleanType => match b with | .BooleanType => some true | _ => some false
  | .UnitType => match b with | .UnitType => some true | _ => some false
  | .CharType => match b with | .CharType => some true | _ => some false
  | .RealType => match b with | .RealType => some true | _ => some false
  | .StringType => match b with | .StringType => some true | _ => some false
  | .BVType s w => match b with | .BVType s' w' => some (s == s' && w == w') | _ => some false
  | .FPType e s => match b with | .FPType e' s' => some (e == e' && s == s') | _ => some false
  | .RoundingModeType => match b with | .RoundingModeType => some true | _ => some false
  | .TypeParameter x => match b with | .TypeParameter y => some (x == y) | _ => some false
  | .TupleType ts => match b with | .TupleType us => listEqM tyF ts us | _ => some false
  | .SetType t => match b with | .SetType u => tyF t u | _ => some false
  | .BagType t => match b with | .BagType u => tyF t u | _ => some false
  | .MapType k v => match b with | .MapType k' v' => optAnd (tyF k k') (tyF v v') | _ => some false
  | .FunctionType ts t => match b with | .FunctionType us u => optAnd (listEqM tyF ts us) (tyF t u) | _ => some false
  | .ADTType s ts => match b with | .ADTType s' us => optAnd (some (s == s')) (listEqM tyF ts us) | _ => some false
  | .RefinementType x t p => match b with | .RefinementType y u q => optAnd (optAnd (some (x == y)) (tyF t u)) (exF p q) | _ => some false
  | .PropType => match b with | .PropType => some true | _ => some false
  | .PiType ps t => match b with | .PiType qs u => optAnd (listEqM (paramEqMWith tyF) ps qs) (tyF t u) | _ => some false
  | .SigmaType ps t => match b with | .SigmaType qs u => optAnd (listEqM (paramEqMWith tyF) ps qs) (tyF t u) | _ => some false

theorem tyFullEqStep_spec {tyF : Ty → Ty → Option Bool} {exF : Expr → Expr → Option Bool}
    (ht : ∀ a b r, tyF a b = some r → (r = true ↔ a = b))
    (he : ∀ a b r, exF a b = some r → (r = true ↔ a = b))
    (a b : Ty) (r : Bool) (h : tyFullEqStep tyF exF a b = some r) : r = true ↔ a = b := by
  cases a
  · -- IntegerType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- BooleanType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- UnitType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- CharType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- RealType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- StringType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- BVType
    dsimp only [tyFullEqStep] at h; split at h
    · next s' w' => cases h; simp [Bool.and_eq_true, beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- FPType
    dsimp only [tyFullEqStep] at h; split at h
    · next e' s' => cases h; simp [Bool.and_eq_true, beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- RoundingModeType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- TypeParameter
    dsimp only [tyFullEqStep] at h; split at h
    · next y => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- TupleType
    rename_i ts
    dsimp only [tyFullEqStep] at h; split at h
    · next us => exact Iff.trans (listEqM_spec ht ts us r h) ⟨fun h => congrArg Ty.TupleType h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- SetType
    rename_i t
    dsimp only [tyFullEqStep] at h; split at h
    · next u => exact Iff.trans (ht t u r h) ⟨fun h => congrArg Ty.SetType h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- BagType
    rename_i t
    dsimp only [tyFullEqStep] at h; split at h
    · next u => exact Iff.trans (ht t u r h) ⟨fun h => congrArg Ty.BagType h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- MapType
    rename_i k v
    dsimp only [tyFullEqStep] at h; split at h
    · next k' v' =>
      exact Iff.trans (optAnd_spec (ht k k') (ht v v') r h)
        ⟨fun ⟨hk, hv⟩ => by rw [hk, hv], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- FunctionType
    rename_i ts t
    dsimp only [tyFullEqStep] at h; split at h
    · next us u =>
      exact Iff.trans (optAnd_spec (listEqM_spec ht ts us) (ht t u) r h)
        ⟨fun ⟨hts, ht⟩ => by rw [hts, ht], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- ADTType
    rename_i s ts
    dsimp only [tyFullEqStep] at h; split at h
    · next s' us =>
      exact Iff.trans (optAnd_spec (beq_spec s s') (listEqM_spec ht ts us) r h)
        ⟨fun ⟨hs, hts⟩ => by rw [hs, hts], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- RefinementType
    rename_i x t p
    dsimp only [tyFullEqStep] at h; split at h
    · next y u q =>
      exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec x y) (ht t u)) (he p q) r h)
        ⟨fun ⟨⟨hx, htu⟩, hpq⟩ => by rw [hx, htu, hpq], fun heq => by cases heq; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  · -- PropType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- PiType
    rename_i ps t
    dsimp only [tyFullEqStep] at h; split at h
    · next qs u =>
      exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (ht t u) r h)
        ⟨fun ⟨hps, ht⟩ => by rw [hps, ht], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- SigmaType
    rename_i ps t
    dsimp only [tyFullEqStep] at h; split at h
    · next qs u =>
      exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (ht t u) r h)
        ⟨fun ⟨hps, ht⟩ => by rw [hps, ht], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h

/-- One step of structural equality on all `Expr` values (`Option Bool`). -/
def exprEqStep (tyF : Ty → Ty → Option Bool) (exF : Expr → Expr → Option Bool)
    (a b : Expr) : Option Bool :=
  match a with
  | .Assume p1 b1 => match b with | .Assume p2 b2 => optAnd (exF p1 p2) (exF b1 b2) | _ => some false
  | .Variable x => match b with | .Variable y => some (x == y) | _ => some false
  | .Let x v b1 => match b with | .Let y w b2 => optAnd (optAnd (some (x == y)) (exF v w)) (exF b1 b2) | _ => some false
  | .Application f as => match b with | .Application g bs => optAnd (exF f g) (listEqM exF as bs) | _ => some false
  | .Lambda ps b1 => match b with | .Lambda qs b2 => optAnd (listEqM (paramEqMWith tyF) ps qs) (exF b1 b2) | _ => some false
  | .Forall ps b1 => match b with | .Forall qs b2 => optAnd (listEqM (paramEqMWith tyF) ps qs) (exF b1 b2) | _ => some false
  | .UninterpretedCall f ts as => match b with | .UninterpretedCall g us bs => optAnd (optAnd (some (f == g)) (listEqM tyF ts us)) (listEqM exF as bs) | _ => some false
  | .Error => match b with | .Error => some true | _ => some false
  | .FunctionInvocation f ts as => match b with | .FunctionInvocation g us bs => optAnd (optAnd (some (f == g)) (listEqM tyF ts us)) (listEqM exF as bs) | _ => some false
  | .IfExpr c t e => match b with | .IfExpr c' t' e' => optAnd (optAnd (exF c c') (exF t t')) (exF e e') | _ => some false
  | .CharLiteral c => match b with | .CharLiteral c' => some (c == c') | _ => some false
  | .BVLiteral s w v => match b with | .BVLiteral s' w' v' => some (s == s' && w == w' && v == v') | _ => some false
  | .IntegerLiteral v => match b with | .IntegerLiteral v' => some (v == v') | _ => some false
  | .FractionLiteral n d => match b with | .FractionLiteral n' d' => some (n == n' && d == d') | _ => some false
  | .FPLiteral e s v => match b with | .FPLiteral e' s' v' => some (e == e' && s == s' && v == v') | _ => some false
  | .BooleanLiteral v => match b with | .BooleanLiteral v' => some (v == v') | _ => some false
  | .StringLiteral cs => match b with | .StringLiteral cs' => some (intsBeq cs cs') | _ => some false
  | .UnitLiteral => match b with | .UnitLiteral => some true | _ => some false
  | .RoundNearestTiesToEven => match b with | .RoundNearestTiesToEven => some true | _ => some false
  | .RoundNearestTiesToAway => match b with | .RoundNearestTiesToAway => some true | _ => some false
  | .RoundTowardPositive => match b with | .RoundTowardPositive => some true | _ => some false
  | .RoundTowardNegative => match b with | .RoundTowardNegative => some true | _ => some false
  | .RoundTowardZero => match b with | .RoundTowardZero => some true | _ => some false
  | .ADT x ts as => match b with | .ADT y us bs => optAnd (optAnd (some (x == y)) (listEqM tyF ts us)) (listEqM exF as bs) | _ => some false
  | .IsConstructor e x => match b with | .IsConstructor e' y => optAnd (exF e e') (some (x == y)) | _ => some false
  | .ADTSelector e x => match b with | .ADTSelector e' y => optAnd (exF e e') (some (x == y)) | _ => some false
  | .Equals l r => match b with | .Equals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .And es => match b with | .And fs => listEqM exF es fs | _ => some false
  | .Or es => match b with | .Or fs => listEqM exF es fs | _ => some false
  | .Implies l r => match b with | .Implies l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Not e => match b with | .Not e' => exF e e' | _ => some false
  | .StringConcat l r => match b with | .StringConcat l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SubString e s t => match b with | .SubString e' s' t' => optAnd (optAnd (exF e e') (exF s s')) (exF t t') | _ => some false
  | .StringLength e => match b with | .StringLength e' => exF e e' | _ => some false
  | .Plus l r => match b with | .Plus l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Minus l r => match b with | .Minus l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .UMinus e => match b with | .UMinus e' => exF e e' | _ => some false
  | .Times l r => match b with | .Times l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Division l r => match b with | .Division l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Remainder l r => match b with | .Remainder l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Modulo l r => match b with | .Modulo l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .LessThan l r => match b with | .LessThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .GreaterThan l r => match b with | .GreaterThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .LessEquals l r => match b with | .LessEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .GreaterEquals l r => match b with | .GreaterEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVNot e => match b with | .BVNot e' => exF e e' | _ => some false
  | .BVAnd l r => match b with | .BVAnd l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVOr l r => match b with | .BVOr l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVXor l r => match b with | .BVXor l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVShiftLeft l r => match b with | .BVShiftLeft l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVAShiftRight l r => match b with | .BVAShiftRight l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVLShiftRight l r => match b with | .BVLShiftRight l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVNarrowingCast e w => match b with | .BVNarrowingCast e' w' => optAnd (exF e e') (some (w == w')) | _ => some false
  | .BVWideningCast e w => match b with | .BVWideningCast e' w' => optAnd (exF e e') (some (w == w')) | _ => some false
  | .BVUnsignedToSigned e => match b with | .BVUnsignedToSigned e' => exF e e' | _ => some false
  | .BVSignedToUnsigned e => match b with | .BVSignedToUnsigned e' => exF e e' | _ => some false
  | .BVToInt e => match b with | .BVToInt e' => exF e e' | _ => some false
  | .IntToBV w s e => match b with | .IntToBV w' s' e' => optAnd (some (w == w' && s == s')) (exF e e') | _ => some false
  | .FPEquals l r => match b with | .FPEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPAdd rm l r => match b with | .FPAdd rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPSub rm l r => match b with | .FPSub rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPUMinus e => match b with | .FPUMinus e' => exF e e' | _ => some false
  | .FPFMA rm e1 e2 e3 => match b with | .FPFMA rm' e1' e2' e3' => optAnd (optAnd (optAnd (exF rm rm') (exF e1 e1')) (exF e2 e2')) (exF e3 e3') | _ => some false
  | .FPMul rm l r => match b with | .FPMul rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPDiv rm l r => match b with | .FPDiv rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPAbs e => match b with | .FPAbs e' => exF e e' | _ => some false
  | .FPMax l r => match b with | .FPMax l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPMin l r => match b with | .FPMin l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPRound rm e => match b with | .FPRound rm' e' => optAnd (exF rm rm') (exF e e') | _ => some false
  | .Sqrt rm e => match b with | .Sqrt rm' e' => optAnd (exF rm rm') (exF e e') | _ => some false
  | .FPCast ex sg rm e => match b with | .FPCast ex' sg' rm' e' => optAnd (optAnd (some (ex == ex' && sg == sg')) (exF rm rm')) (exF e e') | _ => some false
  | .FPFromBinary ex sg e => match b with | .FPFromBinary ex' sg' e' => optAnd (some (ex == ex' && sg == sg')) (exF e e') | _ => some false
  | .FPToBV w s rm e => match b with | .FPToBV w' s' rm' e' => optAnd (optAnd (some (w == w' && s == s')) (exF rm rm')) (exF e e') | _ => some false
  | .FPToReal e => match b with | .FPToReal e' => exF e e' | _ => some false
  | .FPLessThan l r => match b with | .FPLessThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPGreaterThan l r => match b with | .FPGreaterThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPLessEquals l r => match b with | .FPLessEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPGreaterEquals l r => match b with | .FPGreaterEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPIsZero e => match b with | .FPIsZero e' => exF e e' | _ => some false
  | .FPIsInfinite e => match b with | .FPIsInfinite e' => exF e e' | _ => some false
  | .FPIsNaN e => match b with | .FPIsNaN e' => exF e e' | _ => some false
  | .FPIsNegative e => match b with | .FPIsNegative e' => exF e e' | _ => some false
  | .FPIsPositive e => match b with | .FPIsPositive e' => exF e e' | _ => some false
  | .FPIsNormal e => match b with | .FPIsNormal e' => exF e e' | _ => some false
  | .FPIsSubnormal e => match b with | .FPIsSubnormal e' => exF e e' | _ => some false
  | .Tuple es => match b with | .Tuple fs => listEqM exF es fs | _ => some false
  | .TupleSelect e i => match b with | .TupleSelect e' j => optAnd (exF e e') (some (i == j)) | _ => some false
  | .FiniteSet es t => match b with | .FiniteSet fs u => optAnd (listEqM exF es fs) (tyF t u) | _ => some false
  | .SetAdd s e => match b with | .SetAdd s' e' => optAnd (exF s s') (exF e e') | _ => some false
  | .ElementOfSet e s => match b with | .ElementOfSet e' s' => optAnd (exF e e') (exF s s') | _ => some false
  | .SubsetOf l r => match b with | .SubsetOf l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SetIntersection l r => match b with | .SetIntersection l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SetUnion l r => match b with | .SetUnion l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SetDifference l r => match b with | .SetDifference l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FiniteBag ps t => match b with | .FiniteBag qs u => optAnd (listEqM (exprPairEqMWith exF) ps qs) (tyF t u) | _ => some false
  | .BagAdd bg e => match b with | .BagAdd bg' e' => optAnd (exF bg bg') (exF e e') | _ => some false
  | .MultiplicityInBag e bg => match b with | .MultiplicityInBag e' bg' => optAnd (exF e e') (exF bg bg') | _ => some false
  | .BagIntersection l r => match b with | .BagIntersection l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BagUnion l r => match b with | .BagUnion l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BagDifference l r => match b with | .BagDifference l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FiniteMap ps d k v => match b with | .FiniteMap qs d' k' v' => optAnd (optAnd (optAnd (listEqM (exprPairEqMWith exF) ps qs) (exF d d')) (tyF k k')) (tyF v v') | _ => some false
  | .MapApply m k => match b with | .MapApply m' k' => optAnd (exF m m') (exF k k') | _ => some false
  | .MapUpdated m k v => match b with | .MapUpdated m' k' v' => optAnd (optAnd (exF m m') (exF k k')) (exF v v') | _ => some false
  | .MapMerge m a1 a2 => match b with | .MapMerge m' b1 b2 => optAnd (optAnd (exF m m') (exF a1 b1)) (exF a2 b2) | _ => some false
  | .PropAnd es => match b with | .PropAnd fs => listEqM exF es fs | _ => some false
  | .PropOr es => match b with | .PropOr fs => listEqM exF es fs | _ => some false
  | .PropImplies l r => match b with | .PropImplies l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .PropNot e => match b with | .PropNot e' => exF e e' | _ => some false
  | .PropEquals l r => match b with | .PropEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .PropIf c t e => match b with | .PropIf c' t' e' => optAnd (optAnd (exF c c') (exF t t')) (exF e e') | _ => some false
  | .PropAssume p b1 => match b with | .PropAssume q b2 => optAnd (exF p q) (exF b1 b2) | _ => some false
  | .ExtEquals l r => match b with | .ExtEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .ExtElementOfSet e s => match b with | .ExtElementOfSet e' s' => optAnd (exF e e') (exF s s') | _ => some false
  | .ExtSubsetOf l r => match b with | .ExtSubsetOf l' r' => optAnd (exF l l') (exF r r') | _ => some false

theorem exprEqStep_spec {tyF : Ty → Ty → Option Bool} {exF : Expr → Expr → Option Bool}
    (ht : ∀ a b r, tyF a b = some r → (r = true ↔ a = b))
    (he : ∀ a b r, exF a b = some r → (r = true ↔ a = b))
    (a b : Expr) (r : Bool) (h : exprEqStep tyF exF a b = some r) : r = true ↔ a = b := by
  cases a with
  | Assume p1 b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next p2 b2 => exact Iff.trans (optAnd_spec (he p1 p2) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Variable x =>
    dsimp only [exprEqStep] at h; split at h
    · next y => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Let x v b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next y w b2 => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec x y) (he v w)) (he b1 b2) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | Application f as =>
    dsimp only [exprEqStep] at h; split at h
    · next g bs => exact Iff.trans (optAnd_spec (he f g) (listEqM_spec he as bs) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Lambda ps b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next qs b2 => exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Forall ps b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next qs b2 => exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | UninterpretedCall f ts as =>
    dsimp only [exprEqStep] at h; split at h
    · next g us bs => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec f g) (listEqM_spec ht ts us)) (listEqM_spec he as bs) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | Error =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | FunctionInvocation f ts as =>
    dsimp only [exprEqStep] at h; split at h
    · next g us bs => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec f g) (listEqM_spec ht ts us)) (listEqM_spec he as bs) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | IfExpr c t e =>
    dsimp only [exprEqStep] at h; split at h
    · next c' t' e' => exact Iff.trans (optAnd_spec (optAnd_spec (he c c') (he t t')) (he e e') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | CharLiteral c =>
    dsimp only [exprEqStep] at h; split at h
    · next c' => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVLiteral s w v =>
    dsimp only [exprEqStep] at h; split at h
    · next s' w' v' => cases h; simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | IntegerLiteral v =>
    dsimp only [exprEqStep] at h; split at h
    · next v' => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FractionLiteral n d =>
    dsimp only [exprEqStep] at h; split at h
    · next n' d' => cases h; simp [Bool.and_eq_true, beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPLiteral e s v =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' v' => cases h; simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | BooleanLiteral v =>
    dsimp only [exprEqStep] at h; split at h
    · next v' => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | StringLiteral cs =>
    dsimp only [exprEqStep] at h; split at h
    · next cs' =>
      cases h
      exact Iff.trans (intsBeq_spec cs cs' _ rfl)
        ⟨fun hcs => congrArg Expr.StringLiteral hcs, fun he => by cases he; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | UnitLiteral =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundNearestTiesToEven =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundNearestTiesToAway =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundTowardPositive =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundTowardNegative =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundTowardZero =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | ADT x ts as =>
    dsimp only [exprEqStep] at h; split at h
    · next y us bs => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec x y) (listEqM_spec ht ts us)) (listEqM_spec he as bs) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | IsConstructor e x =>
    dsimp only [exprEqStep] at h; split at h
    · next e' y => exact Iff.trans (optAnd_spec (he e e') (beq_spec x y) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ADTSelector e x =>
    dsimp only [exprEqStep] at h; split at h
    · next e' y => exact Iff.trans (optAnd_spec (he e e') (beq_spec x y) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Equals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | And es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.And h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Or es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.Or h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Implies l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Not e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.Not h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | StringConcat l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SubString e s t =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' t' => exact Iff.trans (optAnd_spec (optAnd_spec (he e e') (he s s')) (he t t') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | StringLength e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.StringLength h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Plus l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Minus l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | UMinus e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.UMinus h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Times l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Division l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Remainder l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Modulo l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | LessThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | GreaterThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | LessEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | GreaterEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVNot e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVNot h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVAnd l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVOr l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVXor l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVShiftLeft l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVAShiftRight l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVLShiftRight l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVNarrowingCast e w =>
    dsimp only [exprEqStep] at h; split at h
    · next e' w' => exact Iff.trans (optAnd_spec (he e e') (beq_spec w w') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVWideningCast e w =>
    dsimp only [exprEqStep] at h; split at h
    · next e' w' => exact Iff.trans (optAnd_spec (he e e') (beq_spec w w') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVUnsignedToSigned e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVUnsignedToSigned h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVSignedToUnsigned e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVSignedToUnsigned h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVToInt e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVToInt h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | IntToBV w s e =>
    dsimp only [exprEqStep] at h; split at h
    · next w' s' e' =>
      exact Iff.trans (optAnd_spec (pairBeq_spec _ _ _ _) (he e e') r h)
        ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPAdd rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPSub rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPUMinus e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPUMinus h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPFMA rm e1 e2 e3 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' e1' e2' e3' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (optAnd_spec (he rm rm') (he e1 e1')) (he e2 e2')) (he e3 e3') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | FPMul rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPDiv rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPAbs e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPAbs h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPMax l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPMin l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPRound rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' e' => exact Iff.trans (optAnd_spec (he rm rm') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Sqrt rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' e' => exact Iff.trans (optAnd_spec (he rm rm') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPCast ex sg rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next ex' sg' rm' e' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (pairBeq_spec _ _ _ _) (he rm rm')) (he e e') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | FPFromBinary ex sg e =>
    dsimp only [exprEqStep] at h; split at h
    · next ex' sg' e' =>
      exact Iff.trans (optAnd_spec (pairBeq_spec _ _ _ _) (he e e') r h)
        ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPToBV w s rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next w' s' rm' e' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (pairBeq_spec _ _ _ _) (he rm rm')) (he e e') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | FPToReal e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPToReal h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPLessThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPGreaterThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPLessEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPGreaterEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPIsZero e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsZero h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsInfinite e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsInfinite h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsNaN e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsNaN h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsNegative e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsNegative h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsPositive e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsPositive h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsNormal e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsNormal h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsSubnormal e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsSubnormal h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Tuple es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.Tuple h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | TupleSelect e i =>
    dsimp only [exprEqStep] at h; split at h
    · next e' j => exact Iff.trans (optAnd_spec (he e e') (beq_spec i j) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FiniteSet es t =>
    dsimp only [exprEqStep] at h; split at h
    · next fs u => exact Iff.trans (optAnd_spec (listEqM_spec he es fs) (ht t u) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetAdd s e =>
    dsimp only [exprEqStep] at h; split at h
    · next s' e' => exact Iff.trans (optAnd_spec (he s s') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ElementOfSet e s =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' => exact Iff.trans (optAnd_spec (he e e') (he s s') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SubsetOf l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetIntersection l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetUnion l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetDifference l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FiniteBag ps t =>
    dsimp only [exprEqStep] at h; split at h
    · next qs u => exact Iff.trans (optAnd_spec (listEqM_spec (exprPairEqMWith_spec he) ps qs) (ht t u) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagAdd bg e =>
    dsimp only [exprEqStep] at h; split at h
    · next bg' e' => exact Iff.trans (optAnd_spec (he bg bg') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | MultiplicityInBag e bg =>
    dsimp only [exprEqStep] at h; split at h
    · next e' bg' => exact Iff.trans (optAnd_spec (he e e') (he bg bg') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagIntersection l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagUnion l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagDifference l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FiniteMap ps d k v =>
    dsimp only [exprEqStep] at h; split at h
    · next qs d' k' v' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (optAnd_spec (listEqM_spec (exprPairEqMWith_spec he) ps qs) (he d d')) (ht k k')) (ht v v') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | MapApply m k =>
    dsimp only [exprEqStep] at h; split at h
    · next m' k' => exact Iff.trans (optAnd_spec (he m m') (he k k') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | MapUpdated m k v =>
    dsimp only [exprEqStep] at h; split at h
    · next m' k' v' => exact Iff.trans (optAnd_spec (optAnd_spec (he m m') (he k k')) (he v v') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | MapMerge m a1 a2 =>
    dsimp only [exprEqStep] at h; split at h
    · next m' b1 b2 => exact Iff.trans (optAnd_spec (optAnd_spec (he m m') (he a1 b1)) (he a2 b2) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | PropAnd es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.PropAnd h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | PropOr es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.PropOr h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | PropImplies l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | PropNot e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.PropNot h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | PropEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | PropIf c t e =>
    dsimp only [exprEqStep] at h; split at h
    · next c' t' e' => exact Iff.trans (optAnd_spec (optAnd_spec (he c c') (he t t')) (he e e') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | PropAssume p b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next q b2 => exact Iff.trans (optAnd_spec (he p q) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ExtEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ExtElementOfSet e s =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' => exact Iff.trans (optAnd_spec (he e e') (he s s') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ExtSubsetOf l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h

mutual
/-- Fuel-bounded computable equality on `Ty`. -/
def tyFullEqFuel : Nat → Ty → Ty → Option Bool
  | 0, _, _ => none
  | n + 1, a, b => tyFullEqStep (tyFullEqFuel n) (exprEqFuel n) a b

/-- Fuel-bounded computable equality on `Expr`. -/
def exprEqFuel : Nat → Expr → Expr → Option Bool
  | 0, _, _ => none
  | n + 1, a, b => exprEqStep (tyFullEqFuel n) (exprEqFuel n) a b
end

theorem fullEqFuel_spec : ∀ n : Nat,
    (∀ a b r, tyFullEqFuel n a b = some r → (r = true ↔ a = b)) ∧
    (∀ a b r, exprEqFuel n a b = some r → (r = true ↔ a = b))
  | 0 => ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | n + 1 =>
    let ⟨ht, he⟩ := fullEqFuel_spec n
    ⟨fun a b r h => tyFullEqStep_spec ht he a b r h, fun a b r h => exprEqStep_spec ht he a b r h⟩

/-- Computable structural equality on `Expr`. -/
def exprBeq (a b : Expr) : Bool :=
  match exprEqFuel (exprDepth a + 1) a b with
  | some true => true
  | _ => false

theorem exprBeq_eq (a b : Expr) (h : exprBeq a b = true) : a = b := by
  unfold exprBeq at h
  split at h
  · next heq => exact ((fullEqFuel_spec (exprDepth a + 1)).2 a b true heq).mp rfl
  · cases h

/-- Computable structural equality on `Ty`. -/
def tyBeq (a b : Ty) : Bool :=
  match tyFullEqFuel (tyDepth a + 1) a b with
  | some true => true
  | _ => false

theorem tyBeq_eq (a b : Ty) (h : tyBeq a b = true) : a = b := by
  unfold tyBeq at h
  split at h
  · next heq => exact ((fullEqFuel_spec (tyDepth a + 1)).1 a b true heq).mp rfl
  · cases h

theorem optAnd_true {o1 o2 : Option Bool} (h1 : o1 = some true) (h2 : o2 = some true) :
    optAnd o1 o2 = some true := by rw [h1, h2]; rfl

theorem intsBeq_refl : ∀ xs : List Int, intsBeq xs xs = true
  | [] => rfl
  | x :: xs => by simp [intsBeq, intsBeq_refl xs]

theorem listEqM_refl {α : Type} {eq : α → α → Option Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, eq x x = some true) → listEqM eq xs xs = some true
  | [], _ => rfl
  | x :: _, h => optAnd_true (h x (.head _)) (listEqM_refl fun y hy => h y (.tail _ hy))

theorem tysDepth_mem : ∀ {ts : List Ty} {t : Ty}, t ∈ ts → tyDepth t ≤ tysDepth ts
  | _ :: _, _, .head _ => by simp only [tysDepth]; omega
  | _ :: _, _, .tail _ h => by have := tysDepth_mem h; simp only [tysDepth]; omega

theorem paramsDepth_mem : ∀ {ps : List Param} {p : Param}, p ∈ ps → paramDepth p ≤ paramsDepth ps
  | _ :: _, _, .head _ => by simp only [paramsDepth]; omega
  | _ :: _, _, .tail _ h => by have := paramsDepth_mem h; simp only [paramsDepth]; omega

theorem exprsDepth_mem : ∀ {es : List Expr} {e : Expr}, e ∈ es → exprDepth e ≤ exprsDepth es
  | _ :: _, _, .head _ => by simp only [exprsDepth]; omega
  | _ :: _, _, .tail _ h => by have := exprsDepth_mem h; simp only [exprsDepth]; omega

theorem exprPairsDepth_mem : ∀ {ps : List ExprPair} {p : ExprPair}, p ∈ ps →
    exprPairDepth p ≤ exprPairsDepth ps
  | _ :: _, _, .head _ => by simp only [exprPairsDepth]; omega
  | _ :: _, _, .tail _ h => by have := exprPairsDepth_mem h; simp only [exprPairsDepth]; omega

set_option maxHeartbeats 2000000 in
/-- With as much fuel as the depth of a type or an expression, the equality finds it equal to
itself. -/
theorem fullEqFuel_refl : ∀ n : Nat, (∀ a, tyDepth a < n → tyFullEqFuel n a a = some true) ∧
    (∀ e, exprDepth e < n → exprEqFuel n e e = some true)
  | 0 => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | n + 1 => by
    obtain ⟨ht, he⟩ := fullEqFuel_refl n
    have hts : ∀ ts, tysDepth ts < n → listEqM (tyFullEqFuel n) ts ts = some true := fun ts h =>
      listEqM_refl fun t hm => ht t (by have := tysDepth_mem hm; omega)
    have hes : ∀ es, exprsDepth es < n → listEqM (exprEqFuel n) es es = some true := fun es h =>
      listEqM_refl fun e hm => he e (by have := exprsDepth_mem hm; omega)
    have hps : ∀ ps, paramsDepth ps < n →
        listEqM (paramEqMWith (tyFullEqFuel n)) ps ps = some true := fun ps h =>
      listEqM_refl fun p hm => by
        have := paramsDepth_mem hm
        cases p with
        | Param x t => exact optAnd_true (by simp) (ht t (by simp only [paramDepth] at this; omega))
    have hqs : ∀ ps, exprPairsDepth ps < n →
        listEqM (exprPairEqMWith (exprEqFuel n)) ps ps = some true := fun ps h =>
      listEqM_refl fun p hm => by
        have := exprPairsDepth_mem hm
        cases p with
        | ExprPair x y =>
          simp only [exprPairDepth] at this
          exact optAnd_true (he x (by omega)) (he y (by omega))
    constructor
    · intro a h
      cases a <;> simp only [tyDepth] at h <;> simp only [tyFullEqFuel, tyFullEqStep] <;>
        repeat' first
          | rfl | apply optAnd_true
          | (simp; done)
          | (first | apply ht | apply he | apply hts | apply hps); omega
    · intro e h
      cases e <;> simp only [exprDepth] at h <;> simp only [exprEqFuel, exprEqStep] <;>
        repeat' first
          | rfl | apply optAnd_true
          | (simp [intsBeq_refl]; done)
          | (first | apply ht | apply he | apply hts | apply hps | apply hes | apply hqs); omega

theorem tyBeq_refl (a : Ty) : tyBeq a a = true := by
  simp only [tyBeq, (fullEqFuel_refl (tyDepth a + 1)).1 a (by omega)]

theorem exprBeq_refl (a : Expr) : exprBeq a a = true := by
  simp only [exprBeq, (fullEqFuel_refl (exprDepth a + 1)).2 a (by omega)]

/-- The answer `r` whether the types `a` and `b` are equal, not asked for where they are the same in
memory. -/
@[inline] def tyPtrBy (a b : Ty) (r : Unit → { r : Bool // r = true ↔ a = b }) :
    { r : Bool // r = true ↔ a = b } :=
  ⟨withPtrEq a b (fun u => (r u).1) fun h => (r ()).2.mpr h, (r ()).2⟩

/-- `tyPtrBy`, of expressions. -/
@[inline] def exprPtrBy (a b : Expr) (r : Unit → { r : Bool // r = true ↔ a = b }) :
    { r : Bool // r = true ↔ a = b } :=
  ⟨withPtrEq a b (fun u => (r u).1) fun h => (r ()).2.mpr h, (r ()).2⟩

mutual
/-- Equality of types that doesn't compare a type, nor a part of it, with itself in memory, to the depth
`n`. -/
def tyEqPtr : Nat → (a b : Ty) → { r : Bool // r = true ↔ a = b }
  | 0, a, b => ⟨tyBeq a b, tyBeq_eq a b, fun h => h ▸ tyBeq_refl a⟩
  | n + 1, a, b =>
    tyPtrBy a b fun _ => match h : tyFullEqStep (fun a b => some (tyEqPtr n a b).1)
        (fun a b => some (exprEqPtr n a b).1) a b with
      | some r => ⟨r, tyFullEqStep_spec (fun a b _ h => by cases h; exact (tyEqPtr n a b).2)
          (fun a b _ h => by cases h; exact (exprEqPtr n a b).2) a b r h⟩
      | none => ⟨tyBeq a b, tyBeq_eq a b, fun h => h ▸ tyBeq_refl a⟩

/-- `tyEqPtr`, of expressions. -/
def exprEqPtr : Nat → (a b : Expr) → { r : Bool // r = true ↔ a = b }
  | 0, a, b => ⟨exprBeq a b, exprBeq_eq a b, fun h => h ▸ exprBeq_refl a⟩
  | n + 1, a, b =>
    exprPtrBy a b fun _ => match h : exprEqStep (fun a b => some (tyEqPtr n a b).1)
        (fun a b => some (exprEqPtr n a b).1) a b with
      | some r => ⟨r, exprEqStep_spec (fun a b _ h => by cases h; exact (tyEqPtr n a b).2)
          (fun a b _ h => by cases h; exact (exprEqPtr n a b).2) a b r h⟩
      | none => ⟨exprBeq a b, exprBeq_eq a b, fun h => h ▸ exprBeq_refl a⟩
end

/-- `tyBeq`, where the parts that both types hold in memory aren't compared. The bound of the depth is a
fixed one: where a type is deeper, `tyBeq` compares its parts below. -/
def tyBeqFast (a b : Ty) : Bool := (tyEqPtr 1000000 a b).1

@[csimp] theorem tyBeq_eq_fast : @tyBeq = @tyBeqFast := by
  funext a b
  exact Bool.eq_iff_iff.mpr (Iff.trans ⟨tyBeq_eq a b, fun h => h ▸ tyBeq_refl a⟩ (tyEqPtr _ a b).2.symm)

/-- `exprBeq`, where the parts that both expressions hold in memory aren't compared (`tyBeqFast`), nor the
depth of an expression read first. -/
def exprBeqFast (a b : Expr) : Bool := (exprEqPtr 1000000 a b).1

@[csimp] theorem exprBeq_eq_fast : @exprBeq = @exprBeqFast := by
  funext a b
  exact Bool.eq_iff_iff.mpr (Iff.trans ⟨exprBeq_eq a b, fun h => h ▸ exprBeq_refl a⟩ (exprEqPtr _ a b).2.symm)

/-- Computable structural equality on lists of types. -/
def tysBeq : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => tyBeq a b && tysBeq as bs
  | _, _ => false

theorem tysBeq_eq : ∀ (as bs : List Ty), tysBeq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [tysBeq, Bool.and_eq_true] at h
    rw [tyBeq_eq a b h.1, tysBeq_eq as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tysBeq] at h

namespace Input

/-- The equality of types of `PureTy` (`tyBeq`). -/
def tyEq (a b : Ty) : Bool := tyBeq a b
/-- The equality of lists of types (`tysBeq`). -/
def tysEq (as bs : List Ty) : Bool := tysBeq as bs

theorem tyEq_eq {a b : Ty} (h : tyEq a b = true) : a = b := tyBeq_eq a b h
theorem tysEq_eq {a b : List Ty} (h : tysEq a b = true) : a = b := tysBeq_eq a b h

/-- The equality of the predicates of `PureExpr` (`exprBeq`). -/
def exprEq (a b : Expr) : Bool := exprBeq a b

theorem exprEq_eq {a b : Expr} (h : exprEq a b = true) : a = b := exprBeq_eq a b h

theorem mem_of_lookup {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      simp [List.lookup] at h
      simp [h]
    · have hb : (c == d) = false := by simpa using hcd
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

end Input

end Inox
