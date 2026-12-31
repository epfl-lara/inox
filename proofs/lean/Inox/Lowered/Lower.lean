/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
public import Inox.Lowered.Shape
public import Inox.Lowered.Known
public import Inox.Lowered.SubstA
public import Inox.Lowered.OffVars
import all Inox.Semantics

@[expose] public section


/-!
# The lowering of the input, as a function

`lower S lc n Γ e` is what the query has in place of the expression `e` of the input: what Inox's
template generator makes of it, as Logos reads it back, with the names of `S` and the variables
of `Γ`, and the kind of its values. It is a function, so that the link checks that the query is
the lowering of the input by equality, rather than looking for a relation between them
(`doc/lowering.md`). `Lowered/LowerSound.lean` proves that it is a lowering (`lower_lowers`):
what it gives is related to the expression by `Lowers`, whose evaluation lemma (`lowers_eval`)
then says that it evaluates to the same values.

It is type-directed through the kinds: the kind of each subexpression, which `Γ` gives for the
variables and `S` for the calls, decides what an operation is lowered to, such as the sum of two
integers, which Logos reads as `a + (b + 0)`. Where a construct isn't lowered yet, it gives
`none`, and the check fails there.

This module covers the first-order core, function values (applications through dispatchers or
`mkClo` closures, lambdas, uninterpreted calls), and the theories supported by `Lowers`: unit,
characters, strings, reals, bit-vectors, tuples, sets (direct and member-by-member), maps,
floating-point numbers, selectors at datatype kinds, and non-primitive equalities.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The kind of a conditional whose branches are of the kinds `ka` and `kb`. -/
def joinK (ka kb : LK) : Option LK :=
  if Sub ka kb && Sub kb kb then some kb else if Sub kb ka && Sub ka ka then some ka
  else if Sub ka .any && Sub kb .any then some .any else none

theorem joinK_spec {ka kb k : LK} (h : joinK ka kb = some k) : Sub ka k = true ∧ Sub kb k = true := by
  unfold joinK at h
  split at h
  · cases h; simp_all
  · split at h
    · cases h; simp_all
    · split at h
      · cases h; simp_all
      · cases h

/-- What the lowering gives `e`, `r`, at the kind `k`: where the kind of `r` is one of `k`. -/
def atK (r : Option (Expr × LK)) (k : LK) : Option Expr :=
  match r with
  | some (e', k') =>
    if Sub k' k then some e'
    else match k', k with
      | .sbv w, _ => if Sub (.bv true w) k then some (.BVUnsignedToSigned e') else none
      | .bv true w, .sbv w' => if w == w' then match e' with
        | .BVUnsignedToSigned e'' => some e''
        | _ => none
        else none
      | _, _ => none
  | none => none

/-- The arguments `es`, lowered by `rec` at the kinds `ks`. -/
def argsAt (rec : Expr → Option (Expr × LK)) : List Expr → List LK → Option (List Expr)
  | [], [] => some []
  | e :: es, k :: ks => do
    let e' ← atK (rec e) k
    let es' ← argsAt rec es ks
    pure (e' :: es')
  | _, _ => none

/-- The operands `es` of a conjunction or a disjunction, lowered by `rec` at any kind. -/
def anyAll (rec : Expr → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← atK (rec e) .any
    let es' ← anyAll rec es
    pure (e' :: es')

/-- The propositions `es`, each lowered by `rec` at its kind (`propK`). -/
def propAll (rec : Expr → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← atK (rec e) (propK e)
    let es' ← propAll rec es
    pure (e' :: es')

/-- The negations of the operands `es` of a conjunction, lowered by `rec` at any kind. -/
def negAll (rec : Expr → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← atK (rec (.Not e)) .any
    let es' ← negAll rec es
    pure (e' :: es')

/-- An expression of the type of `e` that isn't larger: `e` without its conditionals and its
assumptions. -/
def leafOf : Expr → Expr
  | .IfExpr _ a _ => leafOf a
  | .Assume _ a => leafOf a
  | e => e

/-- What an error next to a branch lowered to `b'`, of the kind `k`, is lowered to: an assumption that
never holds of a value that Logos reads (`Lowering.lean`) at the type of that branch. A leaf of the
branch is one at every type, and it keeps the size of nested conditionals linear. -/
def errorAt : LK → Expr → Expr
  | .int, _ => .Assume (.BooleanLiteral false) (.IntegerLiteral 0)
  | .bool, _ => .Assume (.BooleanLiteral false) (.BooleanLiteral false)
  | _, b' => .Assume (.BooleanLiteral false) (leafOf b')

def isPlus : Expr → Bool
  | .Plus _ _ => true
  | _ => false

def isTimes : Expr → Bool
  | .Times _ _ => true
  | _ => false

/-- A binary operation: its operands, lowered by `ra` at `ka` and by `rb` at `kb`, put
together by `mk`, of the kind `k`. -/
def bin2 (ra rb : Option (Expr × LK)) (ka kb : LK) (mk : Expr → Expr → Expr) (k : LK) :
    Option (Expr × LK) := do
  let a' ← atK ra ka
  let b' ← atK rb kb
  pure (mk a' b', k)

/-- A unary operation: its operand, lowered by `ra` at `ka`, put together by `mk`, of the kind
`k`. -/
def un1 (ra : Option (Expr × LK)) (ka : LK) (mk : Expr → Expr) (k : LK) : Option (Expr × LK) := do
  let a' ← atK ra ka
  pure (mk a', k)

/-- The substring of a string between two integers, lowered by `ra`, `rb` and `rc`, of the kind
`k` of the string. -/
def substrAt (ra rb rc : Option (Expr × LK)) (k : LK) : Option (Expr × LK) := do
  let a' ← atK ra k
  let b' ← atK rb .int
  let c' ← atK rc .int
  pure (.SubString a' b' c', k)

/-- Unwraps a lowered signed bit-vector of width `w` to its unsigned bits at kind `.sbv w`. -/
def asSbv : Expr × LK → Option (Expr × Int)
  | (e', .sbv w) => some (e', w)
  | (.BVUnsignedToSigned e', .bv true w) => some (e', w)
  | _ => none

/-- Unwraps a lowered value at `.prim` when it has the signed-view wrapper `.BVUnsignedToSigned`. -/
def signedPrim (r : Option (Expr × LK)) : Option Expr :=
  match atK r .prim with
  | some (.BVUnsignedToSigned a') => some a'
  | _ => none

/-- Whether a lowered result is neither an integer nor a real number. -/
def notIntReal : Option (Expr × LK) → Bool
  | some (_, .int) | some (_, .real) => false
  | some _ => true
  | none => false

/-- The known width of a lowered bit-vector expression (`widthE` in `Lowered/Relation.lean`). -/
def bvWidthE : Expr → Option Int
  | .BVLiteral _ w _ => some w
  | .BVWideningCast _ v | .BVNarrowingCast _ v => some v
  | .BVSignedToUnsigned a | .BVUnsignedToSigned a => bvWidthE a
  | _ => none

/-- Whether `x` are the bits of a bit-vector of the width `w`. -/
def bvBitsOk (w x : Int) : Bool := 0 < w && 0 ≤ x && x < 2 ^ w.toNat

/-- A binary operation on bit-vectors: of unsigned or signed bit-vectors of matching width, adding
its neutral element where `unit?` gives it and `flatten` does not suppress it, or at `.prim` for
signed views or general bit-vectors. -/
def lowerBvBin (ra rb : Option (Expr × LK)) (mk : Expr → Expr → Expr) (flatten : Bool)
    (unit? : Option (Int → Int)) (ko : LK) : Option (Expr × LK) :=
  match ra, rb with
  | some (a', .bv false w), some (b', .bv false w') =>
    if w == w' then
      let b'' := if flatten then b' else match unit? with
        | some u => mk b' (.BVLiteral false w (u w))
        | none => b'
      some (mk a' b'', .bv false w)
    else none
  | _, _ => match ra.bind asSbv, rb.bind asSbv with
    | some (a0, w), some (b0, w') =>
      if w == w' then
        let b'' := if flatten then b0 else match unit? with
          | some u => mk b0 (.BVLiteral false w (u w))
          | none => b0
        some (mk a0 b'', .sbv w)
      else none
    | _, _ => match signedPrim ra, signedPrim rb with
      | some a0, some b0 => some (.BVUnsignedToSigned (mk a0 b0), .prim)
      | _, _ => bin2 ra rb ko ko mk .prim

/-- The sum of two integers, as Logos reads it: Inox prints a sum whose second operand is a sum
as one sum of all the operands, which Logos reads back as nested sums that end with `+ 0`. -/
def plusE (b : Expr) (a' b' : Expr) : Expr :=
  if isPlus b then .Plus a' b' else .Plus a' (.Plus b' (.IntegerLiteral 0))

/-- The product of two integers, as Logos reads it, which ends with `* 1`. -/
def timesE (b : Expr) (a' b' : Expr) : Expr :=
  if isTimes b then .Times a' b' else .Times a' (.Times b' (.IntegerLiteral 1))

/-- The sum of two real numbers, as Logos reads it: nested sums ending in `+ 0/(-1)`. -/
def plusRealE (b : Expr) (a' b' : Expr) : Expr :=
  if isPlus b then .Plus a' b' else .Plus a' (.Plus b' (.FractionLiteral 0 (-1)))

/-- The product of two real numbers, as Logos reads it: nested products ending in `* (-1)/(-1)`. -/
def timesRealE (b : Expr) (a' b' : Expr) : Expr :=
  if isTimes b then .Times a' b' else .Times a' (.Times b' (.FractionLiteral (-1) (-1)))

/-- A comparison: of two characters, by their codes, or of two numbers, which are of the kind `ko`. -/
def lowerOrd (ra rb : Option (Expr × LK)) (ko : LK) (mk : Expr → Expr → Expr) : Option (Expr × LK) :=
  match ra, rb with
  | some (a', .char), some (b', .char) => some (mk a' b', .prim)
  | _, _ => bin2 ra rb ko ko mk .prim

/-- The negation of `a`, as Logos reads it back: the opposite comparison, the disjunction of the
negations of a conjunction, and the conjunction of the premise and the negation of the
conclusion of an implication. -/
def lowerNot (rec : Expr → Option (Expr × LK)) (ko : LK) : Expr → Option (Expr × LK)
  | .LessThan x y => lowerOrd (rec x) (rec y) ko .GreaterEquals
  | .GreaterThan x y => lowerOrd (rec x) (rec y) ko .LessEquals
  | .LessEquals x y => lowerOrd (rec x) (rec y) ko .GreaterThan
  | .GreaterEquals x y => lowerOrd (rec x) (rec y) ko .LessThan
  | .And es => do
    let es' ← negAll rec es
    pure (.Or es', .prim)
  | .Implies x y => bin2 (rec x) (rec (.Not y)) .any .any (fun x' ny => .And [x', ny]) .prim
  | a => un1 (rec a) .any .Not .prim

/-- A conditional, its condition lowered to `c'`: its branches, an error of the kind of the other
branch, or of the kind of both. -/
def lowerIte (rec : Expr → Option (Expr × LK)) (c' : Expr) : Expr → Expr → Option (Expr × LK)
  | .Error, b => do
    let (b', kb) ← rec b
    pure (.IfExpr c' (errorAt kb b') b', kb)
  | a, .Error => do
    let (a', ka) ← rec a
    pure (.IfExpr c' a' (errorAt ka a'), ka)
  | a, b => do
    let (a', ka) ← rec a
    let (b', kb) ← rec b
    match asSbv (a', ka), asSbv (b', kb) with
    | some (a0, w), some (b0, w') =>
      if w == w' then pure (.IfExpr c' a0 b0, .sbv w)
      else match joinK ka kb with
        | some k => pure (.IfExpr c' a' b', k)
        | none => none
    | _, _ => match joinK ka kb with
      | some k => pure (.IfExpr c' a' b', k)
      | none =>
        let (a1, ka1) : Expr × LK := match ka with
          | .sbv w => (.BVUnsignedToSigned a', .bv true w)
          | _ => (a', ka)
        let (b1, kb1) : Expr × LK := match kb with
          | .sbv w => (.BVUnsignedToSigned b', .bv true w)
          | _ => (b', kb)
        match joinK ka1 kb1 with
        | some k => pure (.IfExpr c' a1 b1, k)
        | none => none

/-- Lowers the components of a tuple in order, keeping each component's kind. -/
def lowerTuple (rec : Expr → Option (Expr × LK)) : List Expr → Option (List Expr × List LK)
  | [] => some ([], [])
  | e :: es => do
    let (e', k) ← rec e
    let (es', ks) ← lowerTuple rec es
    pure (e' :: es', k :: ks)

mutual
/-- The type of the lowering of the values of the type `T`, where the elements of the lowering of a
finite set are of it. -/
def lowSetTy (S : LSig) : Ty → Ty
  | .TypeParameter a => match S.wraps a with
    | some (_, s) => .ADTType s []
    | none => .TypeParameter a
  | .CharType => .BVType false 16
  | .UnitType => .TupleType []
  | .FPType e s => .BVType false (e + s)
  | .RoundingModeType => .BVType false 3
  | .TupleType ts => .TupleType (lowSetTys S ts)
  | .SetType A => .SetType (lowSetTy S A)
  | .MapType A B => .MapType (lowSetTy S A) (lowSetTy S B)
  | .RefinementType _ U _ => lowSetTy S U
  | T => T
/-- `lowSetTy` of each type. -/
def lowSetTys (S : LSig) : List Ty → List Ty
  | [] => []
  | t :: ts => lowSetTy S t :: lowSetTys S ts
end

/-- The stored type of the kinds of sets and maps of elements of the type `T`. -/
def LSig.storedTy (S : LSig) (T : Ty) : Option Ty :=
  let A := closedErase (instTy S.tenv T)
  if storedAtB S.tenv A T then A else none

theorem storedTy_ok (S : LSig) (T : Ty) : storedAtB S.tenv (S.storedTy T) T = true := by
  simp only [LSig.storedTy]
  split
  · next h => exact h
  · rfl

/-- Whether any variable occurs in `e`, used to distinguish ground singleton sets (`set.singleton`)
from non-ground single-element insertions (`set.insert`). -/
def hasVar : Expr → Bool
  | .Variable _ => true
  | .Let _ a b | .Assume a b | .StringConcat a b | .Plus a b | .Minus a b | .Times a b
  | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .Equals a b | .Implies a b
  | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b
  | .FPGreaterEquals a b | .FPMax a b | .FPMin a b | .Sqrt a b | .FPRound a b
  | .ElementOfSet a b | .SubsetOf a b | .SetAdd a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b | .BagAdd a b
  | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b
  | .BagDifference a b | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b
  | .PropImplies a b | .PropEquals a b | .PropAssume a b => hasVar a || hasVar b
  | .UMinus a | .Not a | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a
  | .StringLength a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
  | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
  | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a | .PropNot a => hasVar a
  | .IfExpr c a b | .SubString c a b | .FPAdd c a b | .FPSub c a b | .FPMul c a b
  | .FPDiv c a b | .MapUpdated c a b | .MapMerge c a b | .PropIf c a b =>
    hasVar c || hasVar a || hasVar b
  | .FPCast _ _ r a | .FPToBV _ _ r a => hasVar r || hasVar a
  | .FPFMA r a b c => hasVar r || hasVar a || hasVar b || hasVar c
  | .And es | .Or es | .Tuple es | .ADT _ _ es | .FunctionInvocation _ _ es
  | .UninterpretedCall _ _ es | .FiniteSet es _ | .PropAnd es | .PropOr es => es.any hasVar
  | .Application f es => hasVar f || es.any hasVar
  | .Lambda _ b | .Forall _ b => hasVar b
  | _ => false

/-- What the lowering gives an operation of `bvOf` on the operand `ra`, with the signedness and the
width `o` of its result where they aren't those of the operand, at the kind of these bit-vectors. -/
def opBvK (ra : Option (Expr × LK)) (o : Option Bool × Option Int) : Option (Expr × LK) → Option (Expr × LK)
  | some (e', .prim) => match ra with
    | some (_, .bv s w) => some (e', .bv (o.1.getD s) (o.2.getD w))
    | some (_, .sbv w) => some (e', .bv (o.1.getD true) (o.2.getD w))
    | _ => some (e', .prim)
  | r => r

/-- Lowers a binary operation on sets (`SetUnion`, `SetIntersection`, `SetDifference`): the first
operand at its kind and the second as a set of the same elements, of any stored type, where `ok`
holds of their kind. -/
def setBinOp (ok : LK → Bool) (ra rb : Option (Expr × LK)) (mk : Expr → Expr → Expr) :
    Option (Expr × LK) :=
  match ra, rb with
  | some (_, .mset A ea), some (_, .mset _ eb) =>
    let e := if LK.eqB ea eb then ea else ea.weak
    if ok e then bin2 ra rb (.mset A e) (.mset none e) mk (.mset A e) else none
  | _, _ => none

/-- Lowers the equality of the operands `ra` and `rb`, at the kind of either of them, where the
lowering keeps the equality of its values, or as primitive values. -/
def lowerEq (S : LSig) (ra rb : Option (Expr × LK)) : Option (Expr × LK) :=
  let at_ (k : LK) := if S.eqOk k then bin2 ra rb k k .Equals .prim else none
  match ra, rb with
  | some (_, ka), some (_, kb) =>
    ((at_ ka.weak).orElse fun _ => at_ kb.weak).orElse fun _ => at_ .prim
  | _, _ => none

/-- Looks up the lowered function for the floating-point operation `o`, verifying `S.fps`. -/
def fpLookup (S : LSig) (o : FpFn) : Option Id :=
  match S.fpOf o with
  | some g => match S.fps g with
    | some o' => if fpFnEqB o o' then some g else none
    | none => none
  | none => none

/-- Direct SMT-LIB lowering of `FPToBV` via `fp.to_ubv` / `fp.to_sbv`. -/
def fpToBvDirect (S : LSig) (w : Int) (sg : Bool) (e s : Int) (r' a' : Expr) :
    Option (Expr × LK) :=
  if 1 ≤ e && 2 ≤ s && 0 < w then
    match fpLookup S (.toBv sg w e s) with
    | some g =>
      if sg then some (.FunctionInvocation g [] [r', a'], .sbv w)
      else some (.FunctionInvocation g [] [r', a'], .bv false w)
    | none => none
  else none

/-- Saturation-guarded lowering of `FPToBV` (`fpToBvEnc` in `Lowered/Kinds.lean`). -/
def lowerFpToBvEnc (S : LSig) (w : Int) (sg : Bool) (e s : Int) (r' a' : Expr) :
    Option (Expr × LK) :=
  let hi := fpToBvHi sg w % pow2 (w + 2)
  let lo := fpToBvLo sg w % pow2 (w + 2)
  let hiM := (fpToBvHi sg w - 1) % pow2 w
  let loM := fpToBvLo sg w % pow2 w
  if 1 ≤ e && 2 ≤ s && s - 1 ≤ fp_bias e && 1 ≤ w &&
      bvBitsOk w 0 && bvBitsOk w hiM && bvBitsOk w loM &&
      bvBitsOk (w + 2) hi && bvBitsOk (w + 2) lo then do
    let gNan ← fpLookup S (.cls .NaNClass e s)
    let gRti ← fpLookup S (.run .rti e s)
    let gGe ← fpLookup S (.cmp .ge e s)
    let gLt ← fpLookup S (.cmp .lt e s)
    let gOfBv ← fpLookup S (.ofBv true (w + 2) e s)
    let (conv, k) ← fpToBvDirect S w sg e s r' a'
    let rti := Expr.FunctionInvocation gRti [] [r', a']
    let hiFp := Expr.FunctionInvocation gOfBv []
      [.BVLiteral false 3 (rmCode .RTP), .BVUnsignedToSigned (.BVLiteral false (w + 2) hi)]
    let loFp := Expr.FunctionInvocation gOfBv []
      [.BVLiteral false 3 (rmCode .RTN), .BVUnsignedToSigned (.BVLiteral false (w + 2) lo)]
    let e' := Expr.IfExpr (.FunctionInvocation gNan [] [a']) (.BVLiteral false w 0)
      (.IfExpr (.FunctionInvocation gGe [] [rti, hiFp]) (.BVLiteral false w hiM)
        (.IfExpr (.FunctionInvocation gLt [] [rti, loFp]) (.BVLiteral false w loM) conv))
    pure (e', k)
  else none

/-- The variables of `ps` occur free in `e`. -/
def freeOk (e : Expr) (ps : List (Id × Id)) : Bool := ps.all fun p => occurs_free p.1 e

/-- The lowerings in `Γ` of the variables `args` that the lambda of the constant `c` of `lams`
captures, of their kinds `lamKind`, which the call of the constant takes as its arguments:
variables of the query in the query, and the lowerings of the parameters and the lets of a function
in its body. -/
def capArgs (S : LSig) (c : Id) (Γ : Id → Option (Expr × LK)) (args : List (Id × Id)) :
    Option (List Expr) :=
  args.mapM fun p => match Γ p.1 with
    | some (a, k) => capAt a k (S.lamKind c p.1)
    | none => none

/-- An application of a function value lowered to `f'` of the kind `k`, to arguments that `rec`
lowers: under a code, the call of the function that applies the function values of that code
(the dispatcher), with the code first; under a closure of `mkClo`, the application of the
closure. -/
def lowerApp (S : LSig) (rec : Expr → Option (Expr × LK)) (f' : Expr) (k : LK) (es : List Expr) :
    Option (Expr × LK) :=
  match k with
  | .code g => match S.apps g with
    | some (ks, k0) => (argsAt rec es ks).map fun es' => (.FunctionInvocation g [] (f' :: es'), k0)
    | none => none
  | .fn h m => match S.apps h with
    | some (ks, k0) =>
      if ks.length = m then (argsAt rec es ks).map fun es' => (.Application f' es', k0)
      else none
    | none => none
  | _ => none

/-- A call of an uninterpreted function: without type arguments (`unints`), or at its type
arguments (`unintsT`), as the call of the dispatcher of the code of its interpretation on
that code and the arguments. -/
def lowerUnint (S : LSig) (rec : Expr → Option (Expr × LK)) (f : Id) :
    List Ty → List Expr → Option (Expr × LK)
  | [], es => match S.unints f with
    | some (c, g) => match S.apps g with
      | some (ks, k) => (argsAt rec es ks).map fun es' =>
        (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k)
      | none => none
    | none => match S.unintAt f [] with
      | some (c, g) => match S.apps g with
        | some (ks, k) => (argsAt rec es ks).map fun es' =>
          (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k)
        | none => none
      | none => none
  | tps, es => match S.unintAt f tps with
    | some (c, g) => match S.apps g with
      | some (ks, k) => (argsAt rec es ks).map fun es' =>
        (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k)
      | none => none
    | none => none

/-- Lowers each key-value pair of a finite map left-to-right, wrapping a base lowered map
expression in `.MapUpdated` calls so later entries take precedence (matching `eval_map_entries`). -/
def lowerMapPairs (S : LSig) (rec : Expr → Option (Expr × LK)) (kk w : LK) :
    Expr → List ExprPair → Option Expr
  | acc, [] => pure acc
  | acc, .ExprPair x y :: ps => do
    let x' ← atK (rec x) kk
    let y' ← atK (rec y) w
    lowerMapPairs S rec kk w (.MapUpdated acc x' y') ps

/-- The lowering of the variables of `Γ`. -/
def varsRec (Γ : Id → Option (Expr × LK)) : Expr → Option (Expr × LK)
  | .Variable x => Γ x
  | _ => none

/-- The lowering of the finite map of the pairs `ps` and the default `d` to lets of their lowerings, in
the order in which the map evaluates them, around the map of the variables of the lets. The function
`g` gives the constant maps. -/
def lowerMapLet (S : LSig) (rec : Expr → Option (Expr × LK)) (kk w : LK) (g : Id) (ps : List ExprPair)
    (d : Expr) : Option Expr := do
  let ks := pairKs kk w ps ++ [w]
  let es' ← argsAt rec (pairArgs ps ++ [d]) ks
  match offVars es' (2 * ps.length + 1) with
  | z :: ws => do
    let m' ← lowerMapPairs S (varsRec (varsCtx (ws ++ [z]) ks)) kk w
      (.FunctionInvocation g [] [.Variable z]) (pairVars ws)
    pure (lets (ws ++ [z]) es' m')
  | [] => none

/-- The lowering of a construction of a constructor with an invariant to lets of its lowered
arguments, around the check of the invariant of the variables of the lets. -/
def lowerInv (S : LSig) (rec : (Id → Option (Expr × LK)) → Expr → Option (Expr × LK))
    (Γ : Id → Option (Expr × LK)) (c c' : Id) (tps : List Ty) (es : List Expr) :
    Option (Expr × LK) :=
  match S.kindsAt c tps, S.invs c with
  | some (s, ks), some (p, fields, B) => if S.plainFields fields then do
      let es' ← argsAt (rec Γ) es ks
      let xs := offVars es' ks.length
      let I ← instInv c p fields (xs.map .Variable) 1000 B
      let J ← atK (rec (varsCtx xs ks) I) .prim
      pure (lets xs es' (.Assume J (.ADT c' [] (xs.map .Variable))), .data s)
    else none
  | _, _ => none

/-- The selection of the component `i` of a lowered tuple: of a tuple of Logos, or of a construction
of the constructor `c` of its components (`tupd`), the selection of the field of `c` at its position. -/
def selectAt (S : LSig) (ra : Option (Expr × LK)) (i : Int) : Option (Expr × LK) :=
  match ra with
  | some (a', .tuple ks) => match nthK ks i with
    | some k => some (.TupleSelect a' i, k)
    | none => none
  | some (a', .tupd c ks) => match S.tctors c, nthK ks i with
    | some fs, some k => (nthI fs i).map fun f' => (.ADTSelector a' f', k)
    | _, _ => none
  | _ => un1 ra .any (fun a' => .TupleSelect a' i) .any

/-- The type of the parameter of a quantifier of the query for one of the type `T` of the input
(`LSig.qtys`). -/
def LSig.quantTy (S : LSig) (T : Ty) : Ty :=
  match S.qtys (tyAt S.tenv T) with
  | some (T', _, _) => if keptTy (tyAt S.tenv T) then tyAt S.tenv T else T'
  | none => tyAt S.tenv T

/-- The parameters of the quantifier of the query for those, `ps`, of a quantifier of the input, under
the names `xs`. -/
def LSig.quantParams (S : LSig) : List Param → List Id → List Param
  | .Param _ T :: ps, x :: xs => .Param x (S.quantTy T) :: S.quantParams ps xs
  | _, _ => []

/-- What the lowering gives `e`, at the kind of what its operation gives (`shapeK`) in place of that
of any primitive value. -/
def shaped (Γ : Id → Option (Expr × LK)) (e : Expr) : Option (Expr × LK) → Option (Expr × LK)
  | some (e', .prim) => some (e', (shapeK Γ e).getD .prim)
  | r => r

theorem shaped_inv {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} {r : Option (Expr × LK)} (h : shaped Γ e r = some (e', k)) :
    r = some (e', k) ∨ r = some (e', .prim) ∧ shapeK Γ e = some k := by
  unfold shaped at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases hs : shapeK Γ e with
    | none => rw [hs] at h; exact .inl (by rw [← h]; rfl)
    | some k' => rw [hs] at h; exact .inr ⟨rfl, by rw [← h]; rfl⟩
  · exact .inl h

/-- The instances of datatypes that the values of what the lowering gives `r` may be of, which have a
constructor or a field of the name `f`: that of its kind. -/
def LSig.instsAt (S : LSig) (r : Option (Expr × LK)) (f : Id) : List Id :=
  match r with
  | some (_, .data s) => [s]
  | _ => S.insts f

/-- What the lowering gives, with the bits of a signed bit-vector in place of its signed view: each
type has one kind, so that a value lowered inside of another one, such as a tuple, is of the kind that
the type of the latter gives it (`Lowered/Accepts.lean`). -/
def bitsOf : Option (Expr × LK) → Option (Expr × LK)
  | some (.BVUnsignedToSigned a, .bv true w) => some (a, .sbv w)
  | r => r

theorem bitsOf_inv {r : Option (Expr × LK)} {e' : Expr} {k : LK} (h : bitsOf r = some (e', k)) :
    r = some (e', k) ∨ ∃ w, k = .sbv w ∧ r = some (.BVUnsignedToSigned e', .bv true w) := by
  unfold bitsOf at h
  split at h
  · cases h; exact .inr ⟨_, rfl, rfl⟩
  · exact .inl h

/-- `lower` of `e`, where `rec` lowers the expressions in it. -/
def lowerStep (S : LSig) (lc : List Param → Expr → Option Id)
    (rec : (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)) (Γ : Id → Option (Expr × LK))
    (e : Expr) : Option (Expr × LK) :=
  match e with
  | .Variable x => Γ x
  | .Let x a b =>
    (do
      if S.strict && !totalB 1000 Γ a .any then none
      let (a', ka) ← rec Γ a
      rec (bindCtx Γ x (some (a', ka))) b) <|>
    (match a with
      | .Lambda _ _ =>
        if isLetsLam b then none else (Inox.Simplified.substL x a 1000 b).bind (rec Γ)
      | _ =>
        if S.isPartial then do
          let (a', ka) ← rec Γ a
          let (e', k) ← rec (bindCtx Γ x (some (a', ka))) b
          pure (.Let (offVar e') a' e', k)
        else none)
  | .IntegerLiteral i => some (.IntegerLiteral i, .int)
  | .BooleanLiteral b => some (.BooleanLiteral b, .bool)
  | .FractionLiteral a b => some (.FractionLiteral a b, .real)
  | .UnitLiteral => some (.Tuple [], .unit)
  | .CharLiteral c =>
    if 0 ≤ c && c < 65536 then some (.BVLiteral false 16 c, .char) else none
  | .StringLiteral cs => some (.StringLiteral cs,
      if cs.all (fun c => decide (0 ≤ c ∧ c < 196608)) then .str else .prim)
  | .StringConcat a b =>
    let mk := fun a' b' : Expr => Expr.StringConcat a' (.StringConcat b' (.StringLiteral []))
    let ra := rec Γ a
    let rb := rec Γ b
    match bin2 ra rb .str .str mk .str with
    | some r => some r
    | none => bin2 ra rb .prim .prim mk .prim
  | .StringLength a => un1 (rec Γ a) .prim .StringLength .int
  | .SubString a b c =>
    let ra := rec Γ a
    let rb := rec Γ b
    let rc := rec Γ c
    match substrAt ra rb rc .str with
    | some r => some r
    | none => substrAt ra rb rc .prim
  | .BVLiteral s w x =>
    if !s then
      if bvBitsOk w x then some (.BVLiteral false w x, .bv false w)
      else some (.BVLiteral false w x, .prim)
    else
      if bvBitsOk w x then some (.BVLiteral false w x, .sbv w)
      else some (.BVUnsignedToSigned (.BVLiteral false w x), .prim)
  | .BVSignedToUnsigned a =>
    opBvK (rec Γ a) (some false, none) (match atK (rec Γ a) .prim with
    | some (.BVUnsignedToSigned a') => some (a', .prim)
    | _ => none)
  | .BVUnsignedToSigned a => match rec Γ a with
    | some (a', .bv false w) => some (.BVUnsignedToSigned a', .bv true w)
    | r => if S.isPartial then match bvTy Γ a with
        | some (false, _w) => un1 r .prim .BVUnsignedToSigned .prim
        | _ => none
      else un1 r .any .BVUnsignedToSigned .prim
  | .BVToInt a => match rec Γ a with
    -- the integer of a signed bit-vector, as Inox prints it
    | some (a', .sbv w) => some (signedInt a' w, .int)
    | some (.BVUnsignedToSigned a', .bv true w) => some (signedInt a' w, .int)
    | r => un1 r .any .BVToInt .int
  | .IntToBV w s a =>
    if s then un1 (rec Γ a) .int (fun a' => .BVUnsignedToSigned (.IntToBV w false a')) .prim
    else un1 (rec Γ a) .int (.IntToBV w false) .prim
  | .BVNot a =>
    let ra := rec Γ a
    match ra with
    | some (a', .bv false u) => some (.BVNot a', .bv false u)
    | some (a', .sbv u) => some (.BVNot a', .sbv u)
    | some (.BVUnsignedToSigned a0, .bv true u) => some (.BVNot a0, .sbv u)
    | _ => match signedPrim ra with
      | some a0 => some (.BVUnsignedToSigned (.BVNot a0), .prim)
      | none => un1 ra (opK S) .BVNot .prim
  | .BVAnd a b =>
    lowerBvBin (rec Γ a) (rec Γ b) .BVAnd false (some fun w => 2 ^ w.toNat - 1) (opK S)
  | .BVOr a b =>
    lowerBvBin (rec Γ a) (rec Γ b) .BVOr false (some fun _ => 0) (opK S)
  | .BVXor a b =>
    lowerBvBin (rec Γ a) (rec Γ b) .BVXor false (some fun _ => 0) (opK S)
  | .BVShiftLeft a b =>
    lowerBvBin (rec Γ a) (rec Γ b) .BVShiftLeft false none (opK S)
  | .BVAShiftRight a b =>
    lowerBvBin (rec Γ a) (rec Γ b) .BVAShiftRight false none (opK S)
  | .BVLShiftRight a b =>
    lowerBvBin (rec Γ a) (rec Γ b) .BVLShiftRight false none (opK S)
  | .BVWideningCast a v =>
    let ra := rec Γ a
    match ra with
    | some (a', .bv false _) => if 0 < v then some (.BVWideningCast a' v, .bv false v) else none
    | _ => (if 0 < v then opBvK ra (none, some v) else id) (match signedPrim ra with
      | some a0 =>
        some (.BVUnsignedToSigned (.BVSignedToUnsigned (.BVWideningCast (.BVUnsignedToSigned a0) v)), .prim)
      | none => un1 ra (opK S) (fun a' => .BVWideningCast a' v) .prim)
  | .BVNarrowingCast a v =>
    let ra := rec Γ a
    match ra with
    | some (a', .bv false _) => if 0 < v then some (.BVNarrowingCast a' v, .bv false v) else none
    | some (a', .sbv u) =>
      if 0 < v && v ≤ u then some (.BVNarrowingCast a' v, .sbv v) else none
    | some (.BVUnsignedToSigned a0, .bv true u) =>
      if 0 < v && v ≤ u then some (.BVNarrowingCast a0 v, .sbv v) else none
    | _ => match signedPrim ra with
      | some a0 => match bvWidthE a0 with
        | some u => if v ≤ u then some (.BVUnsignedToSigned (.BVNarrowingCast a0 v), .prim) else none
        | none => none
      | none => un1 ra (opK S) (fun a' => .BVNarrowingCast a' v) .prim
  | .Plus a b =>
    let ra := rec Γ a
    let rb := rec Γ b
    match bin2 ra rb .int .int (plusE b) .int with
    | some r => some r
    | none => match bin2 ra rb .real .real (plusRealE b) .real with
      | some r => some r
      | none =>
        if notIntReal ra && notIntReal rb then
          lowerBvBin ra rb .Plus (isPlus b) (some fun _ => 0) (opK S)
        else none
  | .Times a b =>
    let ra := rec Γ a
    let rb := rec Γ b
    match bin2 ra rb .int .int (timesE b) .int with
    | some r => some r
    | none => match bin2 ra rb .real .real (timesRealE b) .real with
      | some r => some r
      | none =>
        if notIntReal ra && notIntReal rb then
          lowerBvBin ra rb .Times (isTimes b) (some fun _ => 1) (opK S)
        else none
  | .Minus a b =>
    let ra := rec Γ a
    let rb := rec Γ b
    match bin2 ra rb .int .int .Minus .int with
    | some r => some r
    | none => match bin2 ra rb .real .real .Minus .real with
      | some r => some r
      | none =>
        if notIntReal ra && notIntReal rb then lowerBvBin ra rb .Minus false none (opK S)
        else none
  | .Division a b =>
    let ra := rec Γ a
    let rb := rec Γ b
    match bin2 ra rb .int .int .Division .int with
    | some r => some r
    | none => match bin2 ra rb .real .real .Division .real with
      | some r => some r
      | none =>
        if notIntReal ra && notIntReal rb then
          opBvK ra (none, none) (match signedPrim ra with
          | some a0 => (atK rb (opK S)).map fun b' =>
            (.BVUnsignedToSigned (.BVSignedToUnsigned (.Division (.BVUnsignedToSigned a0) b')), .prim)
          | none => bin2 ra rb (opK S) (opK S) .Division .prim)
        else none
  | .Modulo a b =>
    let ra := rec Γ a
    let rb := rec Γ b
    match bin2 ra rb .int .int .Modulo .int with
    | some r => some r
    | none =>
      if notIntReal ra && notIntReal rb then
        opBvK ra (none, none) (match signedPrim ra with
        | some a0 => (atK rb (opK S)).map fun b' =>
          (.BVUnsignedToSigned (.BVSignedToUnsigned (.Modulo (.BVUnsignedToSigned a0) b')), .prim)
        | none => bin2 ra rb (opK S) (opK S) .Modulo .prim)
      else none
  | .Remainder a b =>
    let ra := rec Γ a
    let rb := rec Γ b
    match bin2 ra rb .int .int .Remainder .int with
    | some r => some r
    | none =>
      if notIntReal ra && notIntReal rb then
        opBvK ra (none, none) (match signedPrim ra with
        | some a0 => (atK rb (opK S)).map fun b' =>
          (.BVUnsignedToSigned (.BVSignedToUnsigned (.Remainder (.BVUnsignedToSigned a0) b')), .prim)
        | none => bin2 ra rb (opK S) (opK S) .Remainder .prim)
      else none
  | .UMinus a =>
    let ra := rec Γ a
    match ra with
    | some (a', .int) => some (.UMinus a', .int)
    | some (a', .real) => some (.UMinus a', .real)
    | some (a', .bv false w) => some (.UMinus a', .bv false w)
    | some (a', .sbv w) => some (.UMinus a', .sbv w)
    | some (.BVUnsignedToSigned a0, .bv true w) => some (.UMinus a0, .sbv w)
    | _ => match signedPrim ra with
      | some a0 => some (.BVUnsignedToSigned (.UMinus a0), .prim)
      | none => un1 ra (opK S) .UMinus .prim
  | .LessThan a b => lowerOrd (rec Γ a) (rec Γ b) (opK S) .LessThan
  | .GreaterThan a b => lowerOrd (rec Γ a) (rec Γ b) (opK S) .GreaterThan
  | .LessEquals a b => lowerOrd (rec Γ a) (rec Γ b) (opK S) .LessEquals
  | .GreaterEquals a b => lowerOrd (rec Γ a) (rec Γ b) (opK S) .GreaterEquals
  | .Equals a b =>
    let ra := rec Γ a
    let rb := rec Γ b
    match signedPrim ra, signedPrim rb with
    | some a0, some b0 => some (.Equals a0 b0, .prim)
    | _, _ => lowerEq S ra rb
  | .Not a => lowerNot (rec Γ) (opK S) a
  | .And es => do
    let es' ← anyAll (rec Γ) es
    pure (.And es', .prim)
  | .Or es => do
    let es' ← anyAll (rec Γ) es
    pure (.Or es', .prim)
  | .Implies a b => bin2 (rec Γ a) (rec Γ b) .any .any .Implies .prim
  | .IfExpr c a b => do
    let c' ← atK (rec Γ c) .any
    lowerIte (rec Γ) c' a b
  | .Assume p a => do
    let p' ← atK (rec Γ p) .any
    let (a', k) ← rec Γ a
    pure (.Assume p' a', k)
  | .FunctionInvocation f tps es => match S.funAt f tps with
    | some (g, ks, k) => do
      let es' ← argsAt (rec Γ) es ks
      pure (.FunctionInvocation g [] es', k)
    | none => match S.gfuns f with
      | some (g, ks, k) =>
        if k.primLike && ks.all LK.primLike then do
          let es' ← argsAt (rec Γ) es ks
          pure (.FunctionInvocation g [] es', k)
        else none
      | none => match es with
        | [a] => (S.instsAt (rec Γ a) f).findSome? fun s => match S.reads f s with
          | some (f', k) => un1 (rec Γ a) (.data s) (fun a' => .ADTSelector a' f') k
          | none => none
        | _ => none
  | .ADT c tps es => match S.absAt c tps with
    | some (g, s, k) => if S.isPartial && (S.invs c).isSome then none else match es with
      | [a] => match S.ctors c (erase_all (tps.map (tyAt S.tenv))) with
        | some c' =>
          un1 (rec Γ a) k (fun a' => .FunctionInvocation g [] [.ADT c' [] [a']]) (.data s)
        | none => none
      | _ => none
    | none => match S.ctorAt c tps with
    | some c' => if S.isPartial && (S.invs c).isSome then lowerInv S rec Γ c c' tps es else
      let asAny := (argsAt (rec Γ) es (es.map fun _ => .any)).map
        fun es' => (Expr.ADT c' [] es', LK.any)
      match S.kindsAt c tps with
      | some (s, ks) =>
        match argsAt (rec Γ) es ks with
        | some es' => some (.ADT c' [] es', .data s)
        | none => asAny
      | none => asAny
    | none => none
  | .IsConstructor a c =>
    match (S.instsAt (rec Γ a) c).findSome? fun s => match S.ctors c (S.dtargs s) with
      | some c' => un1 (rec Γ a) (.data s) (fun a' => .IsConstructor a' c') .prim
      | none => none with
    | some r => some r
    | none => match S.ctors1 c with
      | some c' => un1 (rec Γ a) .any (fun a' => .IsConstructor a' c') .prim
      | none => none
  | .ADTSelector a f => if S.quotf f then
      (S.instsOf Γ a f).findSome? fun s => match S.selReads f s with
        | some (f', k) => un1 (rec Γ a) (.data s) (fun a' => .ADTSelector a' f') k
        | none => none
    else
    match (S.instsAt (rec Γ a) f).findSome? fun s => match S.fields s f, S.fieldKinds s f with
      | some f', some kf =>
        un1 (rec Γ a) (.data s) (fun a' => .ADTSelector a' f') kf
      | _, _ => none with
    | some r => some r
    | none => match S.fields1 f with
      | some f' => un1 (rec Γ a) .any (fun a' => .ADTSelector a' f') .any
      | none => none
  | .Tuple es => do
    let (es', ks) ← lowerTuple (rec Γ) es
    pure (.Tuple es', .tuple ks)
  | .TupleSelect (.Tuple es) i => match nthE es i with
    | some ei =>
      if S.strict && !(es.all fun a => exprEq 1000 a ei || totalB 1000 Γ a .any) then
        selectAt S (rec Γ (.Tuple es)) i
      else rec Γ ei
    | none => none
  | .TupleSelect a i => selectAt S (rec Γ a) i
  | .FiniteSet es T =>
    let mkSet (ek : LK) : Option (Expr × LK) :=
      if S.insOk ek then do
        let es' ← argsAt (rec Γ) es (es.map fun _ => ek)
        pure (.FiniteSet es' (lowSetTy S (instTy S.tenv T)), .mset (S.storedTy T) ek)
      else none
    match S.kindAt T with
    | some ek => mkSet ek
    | none => match es with
      | a :: _ => match rec Γ a with
        | some (_, ka) => mkSet ka
        | none => none
      | [] => none
  | .SetAdd t a => do
    let (t', kt) ← rec Γ t
    match kt with
    | .mset A ek =>
      if S.insOk ek then do
        let a' ← atK (rec Γ a) ek
        match t with
        | .FiniteSet [] T =>
          if !hasVar a && storedAtB S.tenv A T then
            pure (.FiniteSet [a'] (lowSetTy S (instTy S.tenv T)), .mset A ek)
          else pure (.SetAdd t' a', .mset A ek)
        | _ => pure (.SetAdd t' a', .mset A ek)
      else none
    | _ => none
  | .ElementOfSet a t => do
    let (t', kt) ← rec Γ t
    match kt with
    | .mset _ ek =>
      if S.clOk ek then do
        let a' ← atK (rec Γ a) ek
        pure (.ElementOfSet a' t', .prim)
      else none
    | _ => none
  | .SubsetOf a b => do
    let ra := rec Γ a
    let rb := rec Γ b
    let (_, ka) ← ra
    match ka.weak with
    | .mset _ ek =>
      if S.clOk ek then bin2 ra rb (.mset none ek) (.mset none ek) .SubsetOf .prim
      else none
    | _ => none
  | .SetUnion a b => setBinOp S.insOk (rec Γ a) (rec Γ b) .SetUnion
  | .SetIntersection a b => setBinOp S.clOk (rec Γ a) (rec Γ b) .SetIntersection
  | .SetDifference a b => setBinOp S.clOk (rec Γ a) (rec Γ b) .SetDifference
  | .FiniteMap ps d K V =>
    match S.kindAt K, S.kindAt V, S.constOf K V with
    | some kk, some w, some g =>
      if S.consts g && (S.constKey g).any (S.keyTyB (S.storedTy K)) then do
        let d' ← atK (rec Γ d) w
        let base := Expr.FunctionInvocation g [] [d']
        let km := LK.mmap (S.storedTy K) (S.storedTy V) kk w
        match ps with
        | [] => pure (base, km)
        | _ :: _ =>
          if elK S.eqSorts kk then
            if !S.isPartial || defTotalB S Γ d then do
              let m' ← lowerMapPairs S (rec Γ) kk w base ps
              pure (m', km)
            else do
              let e' ← lowerMapLet S (rec Γ) kk w g ps d
              pure (e', km)
          else none
      else none
    | _, _, _ => none
  | .MapApply m x => do
    let (m', km) ← rec Γ m
    match km with
    | .mmap _ _ kk w =>
      if elK S.eqSorts kk then do
        let x' ← atK (rec Γ x) kk
        pure (.MapApply m' x', w)
      else none
    | _ => none
  | .MapUpdated m x y => do
    let (m', km) ← rec Γ m
    match km with
    | .mmap A B kk w =>
      if elK S.eqSorts kk then do
        let x' ← atK (rec Γ x) kk
        let y' ← atK (rec Γ y) w
        pure (.MapUpdated m' x' y', .mmap A B kk w)
      else none
    | _ => none
  | .MapMerge t a b => do
    let (b', kb) ← rec Γ b
    match kb with
    | .mmap A B kk w =>
      if kk.key && w.key && !tabAtB A kk then
        match S.mergeOf kk w with
        | some g =>
          if S.merges g kk then do
            let t' ← atK (rec Γ t) (.mset none kk)
            let a' ← atK (rec Γ a) (.mmap none none kk w)
            pure (.FunctionInvocation g [] [t', a', b'], .mmap A B kk w)
          else none
        | none => none
      else none
    | _ => none
  | .FPLiteral e s x =>
    let y := fp_canonical e s x
    if bvBitsOk (e + s) y then some (.BVLiteral false (e + s) y, .fp e s) else none
  | .RoundNearestTiesToEven => some (.BVLiteral false 3 (rmCode .RNE), .rm)
  | .RoundNearestTiesToAway => some (.BVLiteral false 3 (rmCode .RNA), .rm)
  | .RoundTowardPositive => some (.BVLiteral false 3 (rmCode .RTP), .rm)
  | .RoundTowardNegative => some (.BVLiteral false 3 (rmCode .RTN), .rm)
  | .RoundTowardZero => some (.BVLiteral false 3 (rmCode .RTZ), .rm)
  | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b
  | .FPGreaterEquals a b => do
    let c := match e with
      | .FPEquals _ _ => FpCmp.eq
      | .FPLessThan _ _ => .lt
      | .FPGreaterThan _ _ => .gt
      | .FPLessEquals _ _ => .le
      | _ => .ge
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss => do
      let b' ← atK (rec Γ b) (.fp es ss)
      let g ← fpLookup S (.cmp c es ss)
      pure (.FunctionInvocation g [] [a', b'], .bool)
    | _ => none
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
  | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a => do
    let c := match e with
      | .FPIsZero _ => FPClass.ZeroClass
      | .FPIsInfinite _ => .InfiniteClass
      | .FPIsNaN _ => .NaNClass
      | .FPIsNegative _ => .NegativeClass
      | .FPIsPositive _ => .PositiveClass
      | .FPIsNormal _ => .NormalClass
      | _ => .SubnormalClass
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss => do
      let g ← fpLookup S (.cls c es ss)
      pure (.FunctionInvocation g [] [a'], .bool)
    | _ => none
  | .FPUMinus a | .FPAbs a => do
    let u := match e with
      | .FPUMinus _ => FpU.neg
      | _ => .abs
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss =>
      if 1 ≤ es && 2 ≤ ss then do
        let g ← fpLookup S (.un u es ss)
        pure (.FunctionInvocation g [] [a'], .fp es ss)
      else none
    | _ => none
  | .FPMin a b | .FPMax a b => do
    let o := match e with
      | .FPMin _ _ => FpB.min
      | _ => .max
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss =>
      if 1 ≤ es && 2 ≤ ss then do
        let b' ← atK (rec Γ b) (.fp es ss)
        let g ← fpLookup S (.bin o es ss)
        pure (.FunctionInvocation g [] [a', b'], .fp es ss)
      else none
    | _ => none
  | .Sqrt r a | .FPRound r a => do
    let u := match e with
      | .Sqrt _ _ => FpRU.sqrt
      | _ => .rti
    let r' ← atK (rec Γ r) .rm
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss =>
      if 1 ≤ es && 2 ≤ ss then do
        let g ← fpLookup S (.run u es ss)
        pure (.FunctionInvocation g [] [r', a'], .fp es ss)
      else none
    | _ => none
  | .FPAdd r a b | .FPSub r a b | .FPMul r a b | .FPDiv r a b => do
    let o := match e with
      | .FPAdd _ _ _ => FpRB.add
      | .FPSub _ _ _ => .sub
      | .FPMul _ _ _ => .mul
      | _ => .div
    let r' ← atK (rec Γ r) .rm
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss =>
      if 1 ≤ es && 2 ≤ ss then do
        let b' ← atK (rec Γ b) (.fp es ss)
        let g ← fpLookup S (.rbin o es ss)
        pure (.FunctionInvocation g [] [r', a', b'], .fp es ss)
      else none
    | _ => none
  | .FPFMA r a b c => do
    let r' ← atK (rec Γ r) .rm
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss =>
      if 1 ≤ es && 2 ≤ ss then do
        let b' ← atK (rec Γ b) (.fp es ss)
        let c' ← atK (rec Γ c) (.fp es ss)
        let g ← fpLookup S (.fma es ss)
        pure (.FunctionInvocation g [] [r', a', b', c'], .fp es ss)
      else none
    | _ => none
  | .FPCast es ss r a =>
    if 1 ≤ es && 2 ≤ ss then do
      let r' ← atK (rec Γ r) .rm
      let (a', ka) ← rec Γ a
      match ka with
      | .fp e2 s2 => do
        let g ← fpLookup S (.cast es ss e2 s2)
        pure (.FunctionInvocation g [] [r', a'], .fp es ss)
      | .bv sg w => do
        let g ← fpLookup S (.ofBv sg w es ss)
        pure (.FunctionInvocation g [] [r', a'], .fp es ss)
      | .sbv w => do
        let g ← fpLookup S (.ofBv true w es ss)
        pure (.FunctionInvocation g [] [r', .BVUnsignedToSigned a'], .fp es ss)
      | .real => do
        let g ← fpLookup S (.ofReal es ss)
        pure (.FunctionInvocation g [] [r', a'], .fp es ss)
      | _ => none
    else none
  | .FPFromBinary es ss a =>
    if 1 ≤ es && 2 ≤ ss then do
      let (a', ka) ← rec Γ a
      match ka with
      | .bv _ w =>
        if w == es + ss then do
          let g ← fpLookup S (.fromBits es ss)
          pure (.FunctionInvocation g [] [a'], .fp es ss)
        else none
      | .sbv w =>
        if w == es + ss then do
          let g ← fpLookup S (.fromBits es ss)
          pure (.FunctionInvocation g [] [.BVUnsignedToSigned a'], .fp es ss)
        else none
      | _ => none
    else none
  | .FPToReal a => do
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss => do
      let g ← fpLookup S (.toReal es ss)
      pure (.FunctionInvocation g [] [a'], .real)
    | _ => none
  | .FPToBV w sg r a => do
    let r' ← atK (rec Γ r) .rm
    let (a', ka) ← rec Γ a
    match ka with
    | .fp es ss =>
      match (if !S.isPartial || rmLit r then lowerFpToBvEnc S w sg es ss r' a' else none) with
      | some res => some res
      | none => fpToBvDirect S w sg es ss r' a'
    | _ => none
  | .Application f es => do
    let (f', k) ← rec Γ f
    lowerApp S (rec Γ) f' k es
  | .UninterpretedCall f tps es => lowerUnint S (rec Γ) f tps es
  | .Lambda ps b => match lc ps b with
    | some c => match S.lamOf c (.Lambda ps b) with
      | some k =>
        if freeOk (.Lambda ps b) (S.lamArgs c) then
          (capArgs S c Γ (S.lamArgs c)).map fun as => (.FunctionInvocation c [] as, k)
        else none
      | none => none
    | none => none
  | .Forall ps b =>
    match if S.loose then none else quantKs S ps (S.quantParams ps (param_ids ps)) with
    | some (ks, gs) =>
      (atK (rec (forallsCtx Γ (param_ids ps)
          (param_ids (S.quantParams ps (param_ids ps))) ks) b) (propK b)).map
        fun b' => (.Forall (S.quantParams ps (param_ids ps)) (quantBody (Inox.FMono.propForm b)
          (guardsE (param_ids (S.quantParams ps (param_ids ps))) gs) b'), .any)
    | none => none
  | .PropAssume p a => do
    let p' ← if S.propAsm then atK (rec Γ p) (propK p) else none
    let (a', k) ← rec Γ a
    pure (.PropAssume p' a', k)
  | .PropNot a => un1 (rec Γ a) (propK a) .PropNot .any
  | .PropImplies a b =>
    bin2 (rec Γ a) (rec Γ b) (propK a) (propK b) .PropImplies .any
  | .PropEquals a b =>
    bin2 (rec Γ a) (rec Γ b) (propK a) (propK b) .PropEquals .any
  | .PropIf c a b => do
    let c' ← atK (rec Γ c) (propK c)
    let a' ← atK (rec Γ a) (propK a)
    let b' ← atK (rec Γ b) (propK b)
    pure (.PropIf c' a' b', .any)
  | .PropAnd es => (propAll (rec Γ) es).map fun es' => (.PropAnd es', .any)
  | .PropOr es => (propAll (rec Γ) es).map fun es' => (.PropOr es', .any)
  | _ => none

/-- What the parameters `ps` of a function that the lowering inlines at the arguments `es` are lowered
to: what `r` lowers their arguments to. -/
def inlArgs (r : Expr → Option (Expr × LK)) (ps : List Id) (es : List Expr) : List (Id × Expr × LK) :=
  ps.filterMap fun p => ((ps.zip es).lookup p).bind fun a => (r a).map (p, ·)

theorem inlArgs_spec {r : Expr → Option (Expr × LK)} {ps : List Id} {es : List Expr} {p : Id}
    {v : Expr × LK} (h : (inlArgs r ps es).lookup p = some v) :
    ∃ a, (ps.zip es).lookup p = some a ∧ r a = some v := by
  obtain ⟨l1, l2, hl, -⟩ := List.lookup_eq_some_iff.mp h
  obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp (show (p, v) ∈ inlArgs r ps es by rw [hl]; simp)
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
  obtain ⟨a, ha, w, hw, he⟩ := hq
  cases he
  exact ⟨a, ha, hw⟩

/-- The body of the function that `e` calls and its context, where the lowering has no function
that it lowers the call to and the function isn't one of `X`, which are being inlined: its name, the
types of its type parameters, the context of its parameters, whose arguments `r` lowers, and its
body. Under partial functions, no argument may get stuck. -/
def inlCall (S : LSig) (X : List Id) (r : Expr → Option (Expr × LK)) (Γ : Id → Option (Expr × LK)) :
    Expr → Option (Id × List (Id × Ty) × (Id → Option (Expr × LK)) × Expr)
  | .FunctionInvocation f tps es =>
    if X.contains f || (S.funAt f tps).isSome || (S.gfuns f).isSome then none
    else match S.inl f with
      | some (ps, b) =>
        if ps.length == es.length && (!S.strict || es.all (totalB 1000 Γ · .any)) then
          some (f, S.inlEnv S.tenv f tps, argsCtx Γ ps es ((inlArgs r ps es).lookup ·), b)
        else none
      | none => none
  | _ => none

/-- `lower`, inside of the bodies of the functions `X` that are being inlined. -/
def lowerIn (S : LSig) (lc : List Param → Expr → Option Id) :
    Nat → List Id → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)
  | 0, _, _, _ => none
  | n + 1, X, Γ, e => ((bitsOf (shaped Γ e (lowerStep S lc (lowerIn S lc n X) Γ e))).or
    -- without the branches that the conditions around them leave out
    ((known? S Γ e).bind (lowerIn S lc n X Γ))).or
    -- the body of a function that the query has inlined
    ((inlCall S X (lowerIn S lc n X Γ) Γ e).bind fun (f, Θ, Γ', b) =>
      lowerIn (S.at Θ) lc n (f :: X) Γ' b)

/-- The lowering of the expression `e` of the input, with `n` fuel, where the variables are
lowered as `Γ` says: what the query has in its place, and the kind of its values. A lambda is
lowered to the constant that `lc` names for it, which the lambdas of `S` check. -/
def lower (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (e : Expr) : Option (Expr × LK) :=
  lowerIn S lc n [] Γ e

/-- What one step of the lowering gives is what the lowering does. -/
theorem lower_step {S : LSig} {lc : List Param → Expr → Option Id} {n : Nat}
    {Γ : Id → Option (Expr × LK)} {e : Expr} {r : Expr × LK}
    (h : bitsOf (shaped Γ e (lowerStep S lc (lower S lc n) Γ e)) = some r) :
    lower S lc (n + 1) Γ e = some r := by
  have h : bitsOf (shaped Γ e (lowerStep S lc (lowerIn S lc n []) Γ e)) = some r := h
  simp [lower, lowerIn, h]

end Inox.Lowered
