/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypeOfBridge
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
# The instances of the functions that an expression calls

The type check of an expression (`tcE`) reads the types of the functions that it calls at their type
arguments. `gtOf` computes these instances, and those that their bodies call, and checks that the
bodies type check (`gtOf_ok`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The calls of functions, at their type arguments with those of `σ` substituted, in the forms
of `e` that `tcE` reads, the invariants and equalities of the sorts of constructed data values included. -/
def tcCallsE (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (e : Expr) : List (Id × List Ty) :=
  match e with
  | .Let _ v b | .Assume v b => tcCallsE cs ss σ v ++ tcCallsE cs ss σ b
  | .PropAssume a b | .PropImplies a b | .PropEquals a b | .ExtEquals a b =>
    tcCallsE cs ss σ a ++ tcCallsE cs ss σ b
  | .And es | .Or es | .PropAnd es | .PropOr es => tcCallsL cs ss σ es
  | .IfExpr c t f | .PropIf c t f => tcCallsE cs ss σ c ++ tcCallsE cs ss σ t ++ tcCallsE cs ss σ f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsE cs ss σ c
  | .FPFMA a b c d => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsE cs ss σ c ++ tcCallsE cs ss σ d
  | .Forall _ a | .PropNot a | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .ADTSelector a _ => tcCallsE cs ss σ a
  | .Tuple es | .FiniteSet es _ => tcCallsL cs ss σ es
  | .FiniteBag ps _ => tcCallsP cs ss σ ps
  | .FiniteMap ps d _ _ => tcCallsP cs ss σ ps ++ tcCallsE cs ss σ d
  | .ADT c tps args =>
    let inv := match ctorSortP cs c with
      | some s => match lookup_sort ss s with
        | .Ok (.Sort _ _ g q) => (g.toList ++ q.toList).map (·, erase_all (tps.map (esubst fun x => σ.lookup x)))
        | _ => []
      | none => []
    inv ++ tcCallsL cs ss σ args
  | .Lambda _ b => tcCallsE cs ss σ b
  | .Application f args => tcCallsE cs ss σ f ++ tcCallsL cs ss σ args
  | .FunctionInvocation g tps args =>
    (g, erase_all (tps.map (esubst fun x => σ.lookup x))) :: tcCallsL cs ss σ args
  | .UninterpretedCall _ _ args => tcCallsL cs ss σ args
  | _ => []
/-- `tcCallsE` of each expression. -/
def tcCallsL (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (es : List Expr) : List (Id × List Ty) :=
  match es with
  | [] => []
  | e :: rest => tcCallsE cs ss σ e ++ tcCallsL cs ss σ rest
/-- `tcCallsE` of each expression of each pair. -/
def tcCallsP (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (es : List ExprPair) : List (Id × List Ty) :=
  match es with
  | [] => []
  | .ExprPair a b :: rest => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsP cs ss σ rest
end

/-- The instance of the function `g` at the type arguments `tps`, from its declared types, as
`instances-ok` takes them (`esubst`). -/
def tcInstOf (fs : List FunDef) (g : Id) (tps : List Ty) : Option ((Callee × List Ty × List Ty × Ty) × Expr × List (Id × Ty)) :=
  match lookup_fun fs g with
  | .Ok (.FunDef _ tparams _ pts r body) =>
    let σ := tparams.zip tps
    let s := esubst fun x => σ.lookup x
    some ((.DefinedFun g, tps, pts.map s, s r), body, σ)
  | _ => none

/-- `k` rounds of adding the instances of the calls of the bodies of the instances. -/
def tcInstIter (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × List Ty) →
    List (Callee × List Ty × List Ty × Ty)
  | 0, GT, _ => GT
  | k + 1, GT, todo =>
    let new := todo.filter fun (g, tps) => !GT.any fun q => q.1 == .DefinedFun g && Inox.Lowered.tysEqB q.2.1 tps
    let insts := new.filterMap fun (g, tps) => tcInstOf fs g tps
    if insts.isEmpty then GT
    else tcInstIter fs cs ss k (GT ++ insts.map (·.1))
      (insts.flatMap fun (_, body, σ) => tcCallsE cs ss σ body)

/-- The instance `q` is of a function of the program at its declared types, and its body type checks
at its result type, given the instances `GT`. -/
def tcGtOne (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (q : Callee × List Ty × List Ty × Ty) : Bool :=
  match q.1 with
  | .UninterpretedFun _ | .Assumption .. => false
  | .DefinedFun g => match lookup_fun fs g with
  | .Ok (.FunDef _ tparams ids pts r body) =>
    let s := esubst fun x => (tparams.zip q.2.1).lookup x
    ids.length == q.2.2.1.length && etysEq q.2.2.1 (pts.map s) && etyEq q.2.2.2 (s r) &&
      declared_types ss q.2.1 && tparams.length == q.2.1.length &&
      match tcE cs ss GT (tparams.zip q.2.1)
        (ids.zip q.2.2.1) body with
      | some U => ebeq U (erase q.2.2.2)
      | none => false
  | _ => false

/-- The instances of `GT` whose bodies type check, given those that are kept: those that don't are
removed, `n` times. -/
def tcGtKeep (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) :
    Nat → List (Callee × List Ty × List Ty × Ty) → List (Callee × List Ty × List Ty × Ty)
  | 0, _ => []
  | n + 1, GT => if GT.all (tcGtOne fs cs ss GT) then GT
    else tcGtKeep fs cs ss n (GT.filter (tcGtOne fs cs ss GT))

theorem tcGtOne_ok {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : GT.all (tcGtOne (progFuns P) (pCs P) (pSs P) GT) = true) : GTOk P GT := by
  intro q hq
  have := List.all_eq_true.mp h q hq
  obtain ⟨k, tps, Ts, U⟩ := q
  cases k with
  | UninterpretedFun => cases this
  | Assumption => cases this
  | DefinedFun g =>
  unfold tcGtOne at this
  dsimp only at this
  split at this
  rotate_left
  · cases this
  rename_i nm tparams ids pts r body hl
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨hlen, hts⟩, hu⟩, hd⟩, hlt⟩, hty⟩ := this
  refine ⟨nm, tparams, ids, pts, r, body, hl, hlen, ⟨ebeqs_sound hts, ebeq_sound hu, hd, hlt⟩, ?_⟩
  split at hty
  · rename_i U hU
    rw [ebeq_sound hty] at hU
    exact hU
  · cases hty

/-- The instances that `b` calls and that these call, whose bodies type check. -/
def gtOf (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (b : Expr) : List (Callee × List Ty × List Ty × Ty) :=
  let GT := tcInstIter fs cs ss (fs.length * 4 + 8) [] (tcCallsE cs ss [] b)
  tcGtKeep fs cs ss (GT.length + 1) GT

/-- The instances of the uninterpreted functions without type parameters that `us` declares, at the types that
it declares, without refinements: the first declaration of each function counts. -/
def unintInsts (us : List (Id × List Id × Ty)) : List (Callee × List Ty × List Ty × Ty) :=
  us.filterMap fun (f, _, _) => match us.find? (·.1 == f) with
    | some (_, [], .FunctionType Ts U) => some (.UninterpretedFun f, [], erase_all Ts, erase U)
    | some (_, [], .PiType ps U) => some (.UninterpretedFun f, [], erase_all (param_types ps), erase U)
    | _ => none

/-- `tcGtKeep`, where the bodies call the uninterpreted functions of the instances `D` too, which are
added to those that are kept. -/
def tcGtKeepU (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (D : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Callee × List Ty × List Ty × Ty) → List (Callee × List Ty × List Ty × Ty)
  | 0, _ => D
  | n + 1, GT => if GT.all (tcGtOne fs cs ss (GT ++ D)) then GT ++ D
    else tcGtKeepU fs cs ss D n (GT.filter (tcGtOne fs cs ss (GT ++ D)))

/-- `gtOf`, with the instances of the uninterpreted functions that `us` declares. -/
def gtOfU (us : List (Id × List Id × Ty)) (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (b : Expr) : List (Callee × List Ty × List Ty × Ty) :=
  let GT := tcInstIter fs cs ss (fs.length * 4 + 8) [] (tcCallsE cs ss [] b)
  tcGtKeepU fs cs ss (unintInsts us) (GT.length + 1) GT

theorem tcGtKeep_ok {P : Program} : ∀ (n : Nat) (GT : List (Callee × List Ty × List Ty × Ty)),
    GTOk P (tcGtKeep (progFuns P) (pCs P) (pSs P) n GT)
  | 0, _ => gtOk_nil
  | n + 1, GT => by
    unfold tcGtKeep
    split
    · next h => exact tcGtOne_ok h
    · exact tcGtKeep_ok n _

theorem gtOf_ok (P : Program) (b : Expr) :
    GTOk P (gtOf (progFuns P) (pCs P) (pSs P) b) := tcGtKeep_ok _ _

end Inox.Joined
