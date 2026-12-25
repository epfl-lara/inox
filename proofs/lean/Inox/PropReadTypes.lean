/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.PropRead
import all Inox.PropRead
import all Inox.Semantics

@[expose] public section

/-!
# The types that the reader infers

Where an equality, a membership or an inclusion compares values of a type with functions, the
reader makes it extensional (`Inox.PropRead.propify`), and where it can't tell the type of the
values compared, it refuses it (`Inox.PropRead.gaps`). Both go by the types that
`Inox.PropRead.tyOfE` infers. This file states the types of Inox's expressions (`WT`): those of
the variables of the context, of the functions, of the uninterpreted functions and of the fields
of the constructors at their type arguments, of the operations at the types of their operands, and
of the literals and operations whose types are of their own (`headTy`). `tyOf_wt` proves that the
reader infers the type of every expression that has one.

The rules leave out what the type doesn't depend on: the arguments of calls, the conditions of
conditionals and the operands of comparisons. The application of a function of a dependent type
is of its result as declared, whose refinements may name its parameters, as that of the functions
does in Inox.
-/

namespace Inox.PropReadTypes

open Inox.Semantics Inox.PropRead

/-- The type that the head of `e` gives on its own: of the literals, of the comparisons and
connectives, of the propositions, of the strings, of the conversions to integers, bit-vectors,
floating-point numbers and reals, and of the sets, bags and maps of their types. -/
def headTy : Expr → Option Ty
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .CharLiteral _ => some .CharType
  | .StringLiteral _ => some .StringType
  | .UnitLiteral => some .UnitType
  | .FractionLiteral _ _ => some .RealType
  | .BVLiteral s w _ => some (.BVType s w)
  | .FPLiteral ex sg _ => some (.FPType ex sg)
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some .RoundingModeType
  | .Equals .. | .And _ | .Or _ | .Implies .. | .Not _ | .IsConstructor .. | .LessThan ..
  | .GreaterThan .. | .LessEquals .. | .GreaterEquals .. | .ElementOfSet .. | .SubsetOf ..
  | .FPEquals .. | .FPLessThan .. | .FPGreaterThan .. | .FPLessEquals .. | .FPGreaterEquals ..
  | .FPIsZero _ | .FPIsInfinite _ | .FPIsNaN _ | .FPIsNegative _ | .FPIsPositive _
  | .FPIsNormal _ | .FPIsSubnormal _ => some .BooleanType
  | .PropAnd _ | .PropOr _ | .PropImplies .. | .PropNot _ | .PropEquals .. | .PropIf ..
  | .PropAssume .. | .Forall .. | .ExtEquals .. | .ExtElementOfSet .. | .ExtSubsetOf .. =>
    some .PropType
  | .StringConcat .. | .SubString .. => some .StringType
  | .StringLength _ | .BVToInt _ | .MultiplicityInBag .. => some .IntegerType
  | .IntToBV w s _ => some (.BVType s w)
  | .FPCast ex sg _ _ | .FPFromBinary ex sg _ => some (.FPType ex sg)
  | .FPToBV w s _ _ => some (.BVType s w)
  | .FPToReal _ => some .RealType
  | .FiniteSet _ T => some (.SetType T)
  | .FiniteBag _ T => some (.BagType T)
  | .FiniteMap _ _ K V => some (.MapType K V)
  | _ => none

/-- The operands of an operation of two operands of the type of its result: of arithmetic, of
bit-vectors, of floating-point numbers, of sets, of bags and of the merges of maps. -/
def binOps : Expr → Option (Expr × Expr)
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .FPAdd _ a b | .FPSub _ a b | .FPMul _ a b | .FPDiv _ a b
  | .FPMax a b | .FPMin a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b
  | .BagUnion a b | .BagIntersection a b | .BagDifference a b | .MapMerge _ a b => some (a, b)
  | _ => none

/-- The operand of an operation of one operand of the type of its result, and the body of an
assumption. -/
def unOp : Expr → Option Expr
  | .UMinus a | .BVNot a | .FPUMinus a | .FPAbs a | .FPRound _ a | .Sqrt _ a | .Assume _ a => some a
  | _ => none

mutual
/-- `e` is of the type `T`, where the variables of `Γ` are of their types, and the constructors,
the functions and the uninterpreted functions of `S` of theirs. -/
inductive WT (S : TySig) : List (Id × Ty) → Expr → Ty → Prop where
  | var {Γ x T} : Γ.lookup x = some T → WT S Γ (.Variable x) T
  | head {Γ e T} : headTy e = some T → WT S Γ e T
  | bin {Γ e a b T} : binOps e = some (a, b) → WT S Γ a T → WT S Γ b T → WT S Γ e T
  | un {Γ e a T} : unOp e = some a → WT S Γ a T → WT S Γ e T
  | lam {Γ ps b U} : WT S (ps.map (fun | .Param x T => (x, T)) ++ Γ) b U →
      WT S Γ (.Lambda ps b) (.FunctionType (param_types ps) U)
  | app {Γ f args Ts U} : WT S Γ f (.FunctionType Ts U) → WT S Γ (.Application f args) U
  | appPi {Γ f args ps U} : WT S Γ f (.PiType ps U) → WT S Γ (.Application f args) U
  | call {Γ f tps args tparams U} : S.fns.lookup f = some (tparams, U) →
      tparams.length = tps.length →
      WT S Γ (.FunctionInvocation f tps args) (instTy (tparams.zip tps) U)
  | ucall {Γ f tps args tparams U} : S.fns.lookup f = some (tparams, U) →
      tparams.length = tps.length →
      WT S Γ (.UninterpretedCall f tps args) (instTy (tparams.zip tps) U)
  | adt {Γ c tps args s tparams} : ctorSort S.ctors c = some s → S.sorts.lookup s = some tparams →
      tparams.length = tps.length → WT S Γ (.ADT c tps args) (.ADTType s tps)
  | sel {Γ a sel s tps tparams F} : WT S Γ a (.ADTType s tps) → S.sorts.lookup s = some tparams →
      tparams.length = tps.length →
      fieldTy (S.ctors.filter fun | .Constructor _ s' _ => s' == s) sel = some F →
      WT S Γ (.ADTSelector a sel) (instTy (tparams.zip tps) F)
  | tuple {Γ es Ts} : WTs S Γ es Ts → WT S Γ (.Tuple es) (.TupleType Ts)
  | tsel {Γ t i Ts T} : WT S Γ t (.TupleType Ts) → Ts[(i - 1).toNat]? = some T →
      WT S Γ (.TupleSelect t i) T
  | ite {Γ c a b T} : WT S Γ a T → WT S Γ b T → WT S Γ (.IfExpr c a b) T
  | let_ {Γ x a b A T} : WT S Γ a A → WT S ((x, A) :: Γ) b T → WT S Γ (.Let x a b) T
  | narrow {Γ a w s w'} : WT S Γ a (.BVType s w') → WT S Γ (.BVNarrowingCast a w) (.BVType s w)
  | widen {Γ a w s w'} : WT S Γ a (.BVType s w') → WT S Γ (.BVWideningCast a w) (.BVType s w)
  | u2s {Γ a s w} : WT S Γ a (.BVType s w) → WT S Γ (.BVUnsignedToSigned a) (.BVType true w)
  | s2u {Γ a s w} : WT S Γ a (.BVType s w) → WT S Γ (.BVSignedToUnsigned a) (.BVType false w)
  | fma {Γ rm a b c T} : WT S Γ a T → WT S Γ b T → WT S Γ c T → WT S Γ (.FPFMA rm a b c) T
  | mapApply {Γ m k K V} : WT S Γ m (.MapType K V) → WT S Γ (.MapApply m k) V
  | setAdd {Γ s x A} : WT S Γ s (.SetType A) → WT S Γ x A → WT S Γ (.SetAdd s x) (.SetType A)
  | bagAdd {Γ s x A} : WT S Γ s (.BagType A) → WT S Γ x A → WT S Γ (.BagAdd s x) (.BagType A)
  | mapUpdated {Γ m k v K V} : WT S Γ m (.MapType K V) → WT S Γ k K → WT S Γ v V →
      WT S Γ (.MapUpdated m k v) (.MapType K V)
/-- The expressions `es` are of the types `Ts`. -/
inductive WTs (S : TySig) : List (Id × Ty) → List Expr → List Ty → Prop where
  | nil {Γ} : WTs S Γ [] []
  | cons {Γ e es T Ts} : WT S Γ e T → WTs S Γ es Ts → WTs S Γ (e :: es) (T :: Ts)
end

theorem tyOfE_head {S : TySig} {n : Nat} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : headTy e = some T) : tyOfE S (n + 1) Γ e = some T := by
  cases e <;> simp_all [headTy, tyOfE]

theorem tyOfE_bin {S : TySig} {n : Nat} {Γ : List (Id × Ty)} {e a b : Expr}
    (h : binOps e = some (a, b)) : tyOfE S (n + 1) Γ e = (tyOfE S n Γ a <|> tyOfE S n Γ b) := by
  cases e <;> simp_all [binOps, tyOfE]

theorem tyOfE_un {S : TySig} {n : Nat} {Γ : List (Id × Ty)} {e a : Expr}
    (h : unOp e = some a) : tyOfE S (n + 1) Γ e = tyOfE S n Γ a := by
  cases e <;> simp_all [unOp, tyOfE]

mutual
/-- The reader infers the type of every expression that has one, from some fuel on. -/
theorem tyOf_wt {S : TySig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty} :
    WT S Γ e T → ∃ N, ∀ n, N ≤ n → tyOfE S n Γ e = some T
  | .var h => ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simpa [tyOfE] using h⟩
  | .head h => ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact tyOfE_head h⟩
  | .bin h ha _ => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [tyOfE_bin h, hN k (by omega)]
      rfl
  | .un h ha => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [tyOfE_un h, hN k (by omega)]
  | .lam hb => by
      obtain ⟨N, hN⟩ := tyOf_wt hb
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [tyOfE]
      erw [hN k (by omega)]
      rfl
  | .app hf => by
      obtain ⟨N, hN⟩ := tyOf_wt hf
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .appPi hf => by
      obtain ⟨N, hN⟩ := tyOf_wt hf
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .call hf hl => ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, resultAt, hf, hl]⟩
  | .ucall hf hl => ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, resultAt, hf, hl]⟩
  | .adt hc hs hl => ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hc, hs, hl]⟩
  | .sel ha hs hl hF => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega), fieldTyAt, hs, hl, hF]
  | .tuple hs => by
      obtain ⟨N, hN⟩ := tyOfs_wts hs
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .tsel ht hi => by
      obtain ⟨N, hN⟩ := tyOf_wt ht
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [tyOfE, hN k (by omega)]
      exact hi
  | .ite ha _ => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .let_ ha hb => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      obtain ⟨M, hM⟩ := tyOf_wt hb
      refine ⟨N + M + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega), hM k (by omega)]
  | .narrow ha => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .widen ha => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .u2s ha => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .s2u ha => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .fma ha _ _ => by
      obtain ⟨N, hN⟩ := tyOf_wt ha
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .mapApply hm => by
      obtain ⟨N, hN⟩ := tyOf_wt hm
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .setAdd hs _ => by
      obtain ⟨N, hN⟩ := tyOf_wt hs
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .bagAdd hs _ => by
      obtain ⟨N, hN⟩ := tyOf_wt hs
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]
  | .mapUpdated hm _ _ => by
      obtain ⟨N, hN⟩ := tyOf_wt hm
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [tyOfE, hN k (by omega)]

/-- The reader infers the types of the expressions that have them, from some fuel on. -/
theorem tyOfs_wts {S : TySig} {Γ : List (Id × Ty)} {es : List Expr} {Ts : List Ty} :
    WTs S Γ es Ts → ∃ N, ∀ n, N ≤ n → es.mapM (tyOfE S n Γ) = some Ts
  | .nil => ⟨0, fun _ _ => rfl⟩
  | .cons h hs => by
      obtain ⟨N, hN⟩ := tyOf_wt h
      obtain ⟨M, hM⟩ := tyOfs_wts hs
      refine ⟨N + M, fun n hn => ?_⟩
      simp [List.mapM_cons, hN n (by omega), hM n (by omega)]
end

/-- Whether the values of an expression of a type contain functions is what the reader infers
(`fnOf`), where it has enough fuel for that expression. -/
theorem fnOf_wt {S : TySig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : WT S Γ e T)
    (fn : Bool) (q : Id → Bool) (tp : Bool) :
    ∃ N, ∀ n, N ≤ n →
      (tyOfE S n Γ e).map (hasFn S.ctors fn q tp 100 []) = some (hasFn S.ctors fn q tp 100 [] T) := by
  obtain ⟨N, hN⟩ := tyOf_wt h
  exact ⟨N, fun n hn => by rw [hN n hn]; rfl⟩

end Inox.PropReadTypes
