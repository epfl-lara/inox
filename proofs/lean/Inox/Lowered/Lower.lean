/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Kinds
import Inox.Lowered.SubstA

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

/-- The arguments `es`, lowered by `rec` at any kind. -/
def anyAll (rec : Expr → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← atK (rec e) .any
    let es' ← anyAll rec es
    pure (e' :: es')

/-- The negations of `es`, lowered by `rec` at any kind. -/
def negAll (rec : Expr → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← atK (rec (.Not e)) .any
    let es' ← negAll rec es
    pure (e' :: es')

/-- What an error of the kind `k` is lowered to: an assumption that never holds of a value that
Logos reads (`Lowering.lean`). -/
def errorAt : LK → Option Expr
  | .int => some (.Assume (.BooleanLiteral false) (.IntegerLiteral 0))
  | .bool => some (.Assume (.BooleanLiteral false) (.BooleanLiteral false))
  | _ => none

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
    (unit? : Option (Int → Int)) : Option (Expr × LK) :=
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
      | _, _ => bin2 ra rb .any .any mk .prim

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

/-- The negation of `a`, as Logos reads it back: the opposite comparison, the disjunction of the
negations of a conjunction, and the conjunction of the premise and the negation of the
conclusion of an implication. -/
def lowerNot (rec : Expr → Option (Expr × LK)) : Expr → Option (Expr × LK)
  | .LessThan x y => bin2 (rec x) (rec y) .any .any .GreaterEquals .prim
  | .GreaterThan x y => bin2 (rec x) (rec y) .any .any .LessEquals .prim
  | .LessEquals x y => bin2 (rec x) (rec y) .any .any .GreaterThan .prim
  | .GreaterEquals x y => bin2 (rec x) (rec y) .any .any .LessThan .prim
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
    let a' ← errorAt kb
    pure (.IfExpr c' a' b', kb)
  | a, .Error => do
    let (a', ka) ← rec a
    let b' ← errorAt ka
    pure (.IfExpr c' a' b', ka)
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

/-- The element kind of a type for sets and maps. -/
def ekOfTy (S : LSig) : Ty → Option EK
  | .IntegerType => some (.prim .int)
  | .BooleanType => some (.prim .bool)
  | .RealType => some (.prim .real)
  | .BVType s w => some (.prim (.bv s w))
  | .StringType => some (.prim .str)
  | .TypeParameter a => (S.wraps a).map fun (c, _) => .wrap c
  | .ADTType s _ => if S.eqSorts s then some (.data s) else none
  | .SetType A => (ekOfTy S A).map .set
  | .RefinementType _ U _ => ekOfTy S U
  | _ => none

/-- The lowered element type of a finite set literal. -/
def lowSetTy (S : LSig) : Ty → Ty
  | .TypeParameter a => match S.wraps a with
    | some (_, s) => .ADTType s []
    | none => .TypeParameter a
  | .SetType A => .SetType (lowSetTy S A)
  | .RefinementType _ U _ => lowSetTy S U
  | T => T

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

/-- The kinds of the keys and values of a map of the kind `k`. -/
def mapKindsOf : LK → Option (EK × EK)
  | .map kk w | .mmap kk w => some (kk, w)
  | _ => none

/-- The set kind `(e, direct?)` of a lowered set expression. -/
def setKindOf : LK → Option (EK × Bool)
  | .set e => some (e, true)
  | .mset e => some (e, false)
  | _ => none

/-- Lowers a binary operation on sets (`SetUnion`, `SetIntersection`, `SetDifference`), preserving
`.set e` when both operands have `.set e` and widening to `.mset e` when either has `.mset e`. -/
def setBinOp (S : LSig) (ra rb : Option (Expr × LK)) (mk : Expr → Expr → Expr) :
    Option (Expr × LK) := do
  let (a', ka) ← ra
  let (b', kb) ← rb
  let (ea, da) ← setKindOf ka
  let (eb, db) ← setKindOf kb
  if ea == eb && ea.ok S.eqSorts then
    if da && db then pure (mk a' b', .set ea)
    else bin2 ra rb (.mset ea) (.mset ea) mk (.mset ea)
  else none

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

/-- The captures `caps` of a lambda are variables of `Γ` of primitive values, each lowered to the
call of its constant. -/
def capsOk (Γ : Id → Option (Expr × LK)) (caps : List (Id × Id)) : Bool :=
  caps.all fun p => match Γ p.1 with
    | some (.FunctionInvocation c [] [], k) => c == p.2 && (k matches .int | .prim | .bool)
    | _ => false

/-- The variables of `ps` occur free in `e`. -/
def freeOk (e : Expr) (ps : List (Id × Id)) : Bool := ps.all fun p => occurs_free p.1 e

/-- The lowerings in `Γ` of the integer variables `args` that a lambda captures, which the call of
its constant takes as its arguments: variables of the query in the query, and the lowerings of the
parameters and the lets of a function in its body. -/
def capArgs (Γ : Id → Option (Expr × LK)) (args : List (Id × Id)) : Option (List Expr) :=
  args.mapM fun p => match Γ p.1 with
    | some (a, .int) => some a
    | _ => none

/-- The lowerings in `Γ` of the variables `args` captured by the lambda of the constant `c` of
`lamsC`: of integers, or, where `lamFn` says so, of codes of function values. -/
def capArgsC (S : LSig) (c : Id) (Γ : Id → Option (Expr × LK)) (args : List (Id × Id)) :
    Option (List Expr) :=
  args.mapM fun p => match Γ p.1, S.lamFn c p.1 with
    | some (a, .int), none => some a
    | some (a, .code g), some g' => if g == g' then some a else none
    | _, _ => none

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

/-- A call of an uninterpreted function: without type arguments (`unints`), or at its one instance
of type arguments (`unintsT`), as the call of the dispatcher of the code of its interpretation on
that code and the arguments. -/
def lowerUnint (S : LSig) (rec : Expr → Option (Expr × LK)) (f : Id) :
    List Ty → List Expr → Option (Expr × LK)
  | [], es => match S.unints f with
    | some (c, g) => match S.apps g with
      | some (ks, k) => (argsAt rec es ks).map fun es' =>
        (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k)
      | none => none
    | none => match S.unintsT f with
      | some (θ, c, g) =>
        if tysAtB S.tenv [] θ then match S.apps g with
          | some (ks, k) => (argsAt rec es ks).map fun es' =>
            (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k)
          | none => none
        else none
      | none => none
  | tps, es => match S.unintsT f with
    | some (θ, c, g) =>
      if tysAtB S.tenv tps θ then match S.apps g with
        | some (ks, k) => (argsAt rec es ks).map fun es' =>
          (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k)
        | none => none
      else none
    | none => none

/-- Lowers each key-value pair of a finite map left-to-right, wrapping a base lowered map
expression in `.MapUpdated` calls so later entries take precedence (matching `eval_map_entries`). -/
def lowerMapPairs (S : LSig) (rec : Expr → Option (Expr × LK)) (kk w : EK) :
    Expr → List ExprPair → Option Expr
  | acc, [] => pure acc
  | acc, .ExprPair x y :: ps => do
    let x' ← atK (rec x) kk.lk
    let y' ← atK (rec y) w.lk
    lowerMapPairs S rec kk w (.MapUpdated acc x' y') ps

/-- The parameters `ps` of a quantifier of the input, under the names `xs`, at the instance `Θ`
of the type parameters. -/
def renameParams (Θ : List (Id × Ty)) : List Param → List Id → List Param
  | .Param _ T :: ps, x :: xs => .Param x (tyAt Θ T) :: renameParams Θ ps xs
  | _, _ => []

/-- The lowering of the expression `e` of the input, with `n` fuel, where the variables are
lowered as `Γ` says: what the query has in its place, and the kind of its values. A lambda is
lowered to the constant that `lc` names for it, which the lambdas of `S` check. -/
def lower (S : LSig) (lc : List Param → Expr → Option Id) : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .Variable x => Γ x
    | .Let x a b =>
      (do
        let (a', ka) ← lower S lc n Γ a
        lower S lc n (bindCtx Γ x (some (a', ka))) b) <|>
      (match a with
        | .Lambda _ _ => (Inox.Simplified.subst x a 1000 b).bind (lower S lc n Γ)
        | _ => none)
    | .IntegerLiteral i => some (.IntegerLiteral i, .int)
    | .BooleanLiteral b => some (.BooleanLiteral b, .bool)
    | .FractionLiteral a b => some (.FractionLiteral a b, .real)
    | .UnitLiteral => some (.Tuple [], .unit)
    | .CharLiteral c =>
      if 0 ≤ c && c < 65536 then some (.BVLiteral false 16 c, .char) else none
    | .StringLiteral cs => some (.StringLiteral cs, .prim)
    | .StringConcat a b =>
      bin2 (lower S lc n Γ a) (lower S lc n Γ b) .prim .prim
        (fun a' b' => .StringConcat a' (.StringConcat b' (.StringLiteral []))) .prim
    | .StringLength a => un1 (lower S lc n Γ a) .prim .StringLength .int
    | .SubString a b c => do
      let a' ← atK (lower S lc n Γ a) .prim
      let b' ← atK (lower S lc n Γ b) .int
      let c' ← atK (lower S lc n Γ c) .int
      pure (.SubString a' b' c', .prim)
    | .BVLiteral s w x =>
      if !s then
        if bvBitsOk w x then some (.BVLiteral false w x, .bv false w)
        else some (.BVLiteral false w x, .prim)
      else
        if bvBitsOk w x then some (.BVLiteral false w x, .sbv w)
        else some (.BVUnsignedToSigned (.BVLiteral false w x), .prim)
    | .BVSignedToUnsigned a =>
      match atK (lower S lc n Γ a) .prim with
      | some (.BVUnsignedToSigned a') => some (a', .prim)
      | _ => none
    | .BVUnsignedToSigned a => un1 (lower S lc n Γ a) .any .BVUnsignedToSigned .prim
    | .BVToInt a => un1 (lower S lc n Γ a) .any .BVToInt .int
    | .IntToBV w s a =>
      if s then un1 (lower S lc n Γ a) .int (fun a' => .BVUnsignedToSigned (.IntToBV w false a')) .prim
      else un1 (lower S lc n Γ a) .int (.IntToBV w false) .prim
    | .BVNot a =>
      let ra := lower S lc n Γ a
      match ra with
      | some (a', .bv false u) => some (.BVNot a', .bv false u)
      | some (a', .sbv u) => some (.BVNot a', .sbv u)
      | some (.BVUnsignedToSigned a0, .bv true u) => some (.BVNot a0, .sbv u)
      | _ => match signedPrim ra with
        | some a0 => some (.BVUnsignedToSigned (.BVNot a0), .prim)
        | none => un1 ra .any .BVNot .prim
    | .BVAnd a b =>
      lowerBvBin (lower S lc n Γ a) (lower S lc n Γ b) .BVAnd false (some fun w => 2 ^ w.toNat - 1)
    | .BVOr a b =>
      lowerBvBin (lower S lc n Γ a) (lower S lc n Γ b) .BVOr false (some fun _ => 0)
    | .BVXor a b =>
      lowerBvBin (lower S lc n Γ a) (lower S lc n Γ b) .BVXor false (some fun _ => 0)
    | .BVShiftLeft a b =>
      lowerBvBin (lower S lc n Γ a) (lower S lc n Γ b) .BVShiftLeft false none
    | .BVAShiftRight a b =>
      lowerBvBin (lower S lc n Γ a) (lower S lc n Γ b) .BVAShiftRight false none
    | .BVLShiftRight a b =>
      lowerBvBin (lower S lc n Γ a) (lower S lc n Γ b) .BVLShiftRight false none
    | .BVWideningCast a v =>
      let ra := lower S lc n Γ a
      match ra with
      | some (a', .bv false _) => if 0 < v then some (.BVWideningCast a' v, .bv false v) else none
      | _ => match signedPrim ra with
        | some a0 =>
          some (.BVUnsignedToSigned (.BVSignedToUnsigned (.BVWideningCast (.BVUnsignedToSigned a0) v)), .prim)
        | none => un1 ra .any (fun a' => .BVWideningCast a' v) .prim
    | .BVNarrowingCast a v =>
      let ra := lower S lc n Γ a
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
        | none => un1 ra .any (fun a' => .BVNarrowingCast a' v) .prim
    | .Plus a b =>
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      match bin2 ra rb .int .int (plusE b) .int with
      | some r => some r
      | none => match bin2 ra rb .real .real (plusRealE b) .real with
        | some r => some r
        | none =>
          if notIntReal ra && notIntReal rb then
            lowerBvBin ra rb .Plus (isPlus b) (some fun _ => 0)
          else none
    | .Times a b =>
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      match bin2 ra rb .int .int (timesE b) .int with
      | some r => some r
      | none => match bin2 ra rb .real .real (timesRealE b) .real with
        | some r => some r
        | none =>
          if notIntReal ra && notIntReal rb then
            lowerBvBin ra rb .Times (isTimes b) (some fun _ => 1)
          else none
    | .Minus a b =>
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      match bin2 ra rb .int .int .Minus .int with
      | some r => some r
      | none => match bin2 ra rb .real .real .Minus .real with
        | some r => some r
        | none =>
          if notIntReal ra && notIntReal rb then lowerBvBin ra rb .Minus false none
          else none
    | .Division a b =>
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      match bin2 ra rb .int .int .Division .int with
      | some r => some r
      | none => match bin2 ra rb .real .real .Division .real with
        | some r => some r
        | none =>
          if notIntReal ra && notIntReal rb then
            match signedPrim ra with
            | some a0 => (atK rb .any).map fun b' =>
              (.BVUnsignedToSigned (.BVSignedToUnsigned (.Division (.BVUnsignedToSigned a0) b')), .prim)
            | none => bin2 ra rb .any .any .Division .prim
          else none
    | .Modulo a b =>
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      match bin2 ra rb .int .int .Modulo .int with
      | some r => some r
      | none =>
        if notIntReal ra && notIntReal rb then
          match signedPrim ra with
          | some a0 => (atK rb .any).map fun b' =>
            (.BVUnsignedToSigned (.BVSignedToUnsigned (.Modulo (.BVUnsignedToSigned a0) b')), .prim)
          | none => bin2 ra rb .any .any .Modulo .prim
        else none
    | .Remainder a b =>
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      match bin2 ra rb .int .int .Remainder .int with
      | some r => some r
      | none =>
        if notIntReal ra && notIntReal rb then
          match signedPrim ra with
          | some a0 => (atK rb .any).map fun b' =>
            (.BVUnsignedToSigned (.BVSignedToUnsigned (.Remainder (.BVUnsignedToSigned a0) b')), .prim)
          | none => bin2 ra rb .any .any .Remainder .prim
        else none
    | .UMinus a =>
      let ra := lower S lc n Γ a
      match ra with
      | some (a', .int) => some (.UMinus a', .int)
      | some (a', .real) => some (.UMinus a', .real)
      | some (a', .bv false w) => some (.UMinus a', .bv false w)
      | some (a', .sbv w) => some (.UMinus a', .sbv w)
      | some (.BVUnsignedToSigned a0, .bv true w) => some (.UMinus a0, .sbv w)
      | _ => match signedPrim ra with
        | some a0 => some (.BVUnsignedToSigned (.UMinus a0), .prim)
        | none => un1 ra .any .UMinus .prim
    | .LessThan a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .LessThan .prim
    | .GreaterThan a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .GreaterThan .prim
    | .LessEquals a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .LessEquals .prim
    | .GreaterEquals a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .GreaterEquals .prim
    | .Equals a b =>
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      match signedPrim ra, signedPrim rb with
      | some a0, some b0 => some (.Equals a0 b0, .prim)
      | _, _ => match ra, rb with
        | some (a', .char), some (b', .char) => some (.Equals a' b', .prim)
        | some (a', .unit), some (b', .unit) => some (.Equals a' b', .prim)
        | some (a', .fp e s), some (b', .fp e' s') =>
          if e == e' && s == s' then some (.Equals a' b', .prim) else none
        | some (a', .rm), some (b', .rm) => some (.Equals a' b', .prim)
        | some (a', .wrap c), some (b', .wrap c') =>
          if c == c' then some (.Equals a' b', .prim) else none
        | some (a', .data s), some (b', .data s') =>
          if s == s' && S.eqSorts s then some (.Equals a' b', .prim) else none
        | some (a', .tuple ka), some (b', .tuple kb) =>
          if LK.eqBs ka kb && eqLKs S.eqSorts ka then some (.Equals a' b', .prim) else none
        | some (_, ka), some (_, kb) =>
          match setKindOf ka, setKindOf kb with
          | some (ea, _), some (eb, _) =>
            if ea == eb && ea.ok S.eqSorts then bin2 ra rb (.mset ea) (.mset ea) .Equals .prim
            else none
          | _, _ => match mapKindsOf ka, mapKindsOf kb with
            | some (ka1, wa), some (kb1, wb) =>
              if ka1 == kb1 && wa == wb && ka1.ok S.eqSorts && wa.ok S.eqSorts then
                bin2 ra rb (.mmap ka1 wa) (.mmap ka1 wa) .Equals .prim
              else none
            | _, _ => bin2 ra rb .prim .prim .Equals .prim
        | _, _ => none
    | .Not a => lowerNot (lower S lc n Γ) a
    | .And es => do
      let es' ← anyAll (lower S lc n Γ) es
      pure (.And es', .prim)
    | .Or es => do
      let es' ← anyAll (lower S lc n Γ) es
      pure (.Or es', .prim)
    | .Implies a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .Implies .prim
    | .IfExpr c a b => do
      let c' ← atK (lower S lc n Γ c) .any
      lowerIte (lower S lc n Γ) c' a b
    | .Assume p a => do
      let p' ← atK (lower S lc n Γ p) .any
      let (a', k) ← lower S lc n Γ a
      pure (.Assume p' a', k)
    | .FunctionInvocation f tps es => match S.funs f with
      | some (g, ks, k) =>
        if finstOk S f tps then do
          let es' ← argsAt (lower S lc n Γ) es ks
          pure (.FunctionInvocation g [] es', k)
        else none
      | none => match S.gfuns f with
        | some (g, ks, k) =>
          if k.primLike && ks.all LK.primLike then do
            let es' ← argsAt (lower S lc n Γ) es ks
            pure (.FunctionInvocation g [] es', k)
          else none
        | none => none
    | .ADT c tps es => match S.ctors c with
      | some c' =>
        let asAny := (argsAt (lower S lc n Γ) es (es.map fun _ => .any)).map
          fun es' => (Expr.ADT c' [] es', LK.any)
        match S.kinds c with
        | some (s, tps0, ks) =>
          if closedTys (tps.map (tyAt S.tenv)) && tysEqB (erase_all (tps.map (tyAt S.tenv))) tps0 &&
              ks.all LK.plain then
            match argsAt (lower S lc n Γ) es ks with
            | some es' => some (.ADT c' [] es', .data s)
            | none => asAny
          else asAny
        | none => asAny
      | none => none
    | .IsConstructor a c => match S.ctors c with
      | some c' => un1 (lower S lc n Γ a) .any (fun a' => .IsConstructor a' c') .prim
      | none => none
    | .ADTSelector a f => match S.fields f with
      | some f' =>
        let fallback := un1 (lower S lc n Γ a) .any (fun a' => .ADTSelector a' f') .any
        match S.fieldKinds f with
        | some (s, kf) =>
          if kf.plain then
            match atK (lower S lc n Γ a) (.data s) with
            | some a' => some (.ADTSelector a' f', kf)
            | none => fallback
          else fallback
        | none => fallback
      | none => none
    | .Tuple es => do
      let (es', ks) ← lowerTuple (lower S lc n Γ) es
      pure (.Tuple es', .tuple ks)
    | .TupleSelect (.Tuple es) i => match nthE es i with
      | some ei => lower S lc n Γ ei
      | none => none
    | .TupleSelect a i =>
      let ra := lower S lc n Γ a
      match ra with
      | some (a', .tuple ks) => match nthK ks i with
        | some k => some (.TupleSelect a' i, k)
        | none => none
      | _ => un1 ra .any (fun a' => .TupleSelect a' i) .any
    | .FiniteSet es T =>
      let mkSet (ek : EK) : Option (Expr × LK) :=
        if ek.ok S.eqSorts && ek.storedOkB T then do
          let es' ← argsAt (lower S lc n Γ) es (es.map fun _ => ek.lk)
          pure (.FiniteSet es' (lowSetTy S T), .set ek)
        else none
      match ekOfTy S T with
      | some ek => mkSet ek
      | none => match es with
        | a :: _ => match lower S lc n Γ a with
          | some (_, ka) => match ekOfLK S ka with
            | some ek => mkSet ek
            | none => none
          | none => none
        | [] => none
    | .SetAdd t a => do
      let (t', kt) ← lower S lc n Γ t
      let (ek, direct) ← setKindOf kt
      if ek.ok S.eqSorts then do
        let a' ← atK (lower S lc n Γ a) ek.lk
        if direct then
          match t with
          | .FiniteSet [] T =>
            if !hasVar a && ek.storedOkB T then pure (.FiniteSet [a'] (lowSetTy S T), .set ek)
            else pure (.SetAdd t' a', .set ek)
          | _ => pure (.SetAdd t' a', .set ek)
        else pure (.SetAdd t' a', .mset ek)
      else none
    | .ElementOfSet a t => do
      let (t', kt) ← lower S lc n Γ t
      let (ek, _) ← setKindOf kt
      if ek.ok S.eqSorts then do
        let a' ← atK (lower S lc n Γ a) ek.lk
        pure (.ElementOfSet a' t', .prim)
      else none
    | .SubsetOf a b => do
      let ra := lower S lc n Γ a
      let rb := lower S lc n Γ b
      let (_, ka) ← ra
      let (ek, _) ← setKindOf ka
      if ek.ok S.eqSorts then bin2 ra rb (.mset ek) (.mset ek) .SubsetOf .prim
      else none
    | .SetUnion a b => setBinOp S (lower S lc n Γ a) (lower S lc n Γ b) .SetUnion
    | .SetIntersection a b => setBinOp S (lower S lc n Γ a) (lower S lc n Γ b) .SetIntersection
    | .SetDifference a b => setBinOp S (lower S lc n Γ a) (lower S lc n Γ b) .SetDifference
    | .FiniteMap ps d K V =>
      match ekOfTy S K, ekOfTy S V, S.constOf K V with
      | some kk, some w, some g =>
        if S.consts g then do
          let d' ← atK (lower S lc n Γ d) w.lk
          let base := Expr.FunctionInvocation g [] [d']
          match ps with
          | [] => pure (base, .map kk w)
          | _ :: _ =>
            if kk.ok S.eqSorts then do
              let m' ← lowerMapPairs S (lower S lc n Γ) kk w base ps
              pure (m', .map kk w)
            else none
        else none
      | _, _, _ => none
    | .MapApply m x => do
      let (m', km) ← lower S lc n Γ m
      match km with
      | .map kk w =>
        if kk.ok S.eqSorts then do
          let x' ← atK (lower S lc n Γ x) kk.lk
          pure (.MapApply m' x', w.lk)
        else none
      | .mmap kk w =>
        if kk.ok S.eqSorts then do
          let x' ← atK (lower S lc n Γ x) kk.lk
          pure (.MapApply m' x', w.lk)
        else none
      | _ => none
    | .MapUpdated m x y => do
      let (m', km) ← lower S lc n Γ m
      match km with
      | .map kk w =>
        if kk.ok S.eqSorts then do
          let x' ← atK (lower S lc n Γ x) kk.lk
          let y' ← atK (lower S lc n Γ y) w.lk
          pure (.MapUpdated m' x' y', .map kk w)
        else none
      | .mmap kk w =>
        if kk.ok S.eqSorts then do
          let x' ← atK (lower S lc n Γ x) kk.lk
          let y' ← atK (lower S lc n Γ y) w.lk
          pure (.MapUpdated m' x' y', .mmap kk w)
        else none
      | _ => none
    | .MapMerge t a b => do
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .map kk w =>
        if kk.key && w.key then
          match S.mergeOf kk w with
          | some g =>
            if S.merges g kk then do
              let t' ← atK (lower S lc n Γ t) (.set kk)
              let b' ← atK (lower S lc n Γ b) (.map kk w)
              pure (.FunctionInvocation g [] [t', a', b'], .map kk w)
            else none
          | none => none
        else none
      | .mmap kk w =>
        if kk.key && w.key then
          match S.mergeOf kk w with
          | some g =>
            if S.merges g kk then do
              let t' ← atK (lower S lc n Γ t) (.set kk)
              let b' ← atK (lower S lc n Γ b) (.mmap kk w)
              pure (.FunctionInvocation g [] [t', a', b'], .mmap kk w)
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
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .fp es ss => do
        let b' ← atK (lower S lc n Γ b) (.fp es ss)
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
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .fp es ss => do
        let g ← fpLookup S (.cls c es ss)
        pure (.FunctionInvocation g [] [a'], .bool)
      | _ => none
    | .FPUMinus a | .FPAbs a => do
      let u := match e with
        | .FPUMinus _ => FpU.neg
        | _ => .abs
      let (a', ka) ← lower S lc n Γ a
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
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .fp es ss =>
        if 1 ≤ es && 2 ≤ ss then do
          let b' ← atK (lower S lc n Γ b) (.fp es ss)
          let g ← fpLookup S (.bin o es ss)
          pure (.FunctionInvocation g [] [a', b'], .fp es ss)
        else none
      | _ => none
    | .Sqrt r a | .FPRound r a => do
      let u := match e with
        | .Sqrt _ _ => FpRU.sqrt
        | _ => .rti
      let r' ← atK (lower S lc n Γ r) .rm
      let (a', ka) ← lower S lc n Γ a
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
      let r' ← atK (lower S lc n Γ r) .rm
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .fp es ss =>
        if 1 ≤ es && 2 ≤ ss then do
          let b' ← atK (lower S lc n Γ b) (.fp es ss)
          let g ← fpLookup S (.rbin o es ss)
          pure (.FunctionInvocation g [] [r', a', b'], .fp es ss)
        else none
      | _ => none
    | .FPFMA r a b c => do
      let r' ← atK (lower S lc n Γ r) .rm
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .fp es ss =>
        if 1 ≤ es && 2 ≤ ss then do
          let b' ← atK (lower S lc n Γ b) (.fp es ss)
          let c' ← atK (lower S lc n Γ c) (.fp es ss)
          let g ← fpLookup S (.fma es ss)
          pure (.FunctionInvocation g [] [r', a', b', c'], .fp es ss)
        else none
      | _ => none
    | .FPCast es ss r a =>
      if 1 ≤ es && 2 ≤ ss then do
        let r' ← atK (lower S lc n Γ r) .rm
        let (a', ka) ← lower S lc n Γ a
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
        let (a', ka) ← lower S lc n Γ a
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
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .fp es ss => do
        let g ← fpLookup S (.toReal es ss)
        pure (.FunctionInvocation g [] [a'], .real)
      | _ => none
    | .FPToBV w sg r a => do
      let r' ← atK (lower S lc n Γ r) .rm
      let (a', ka) ← lower S lc n Γ a
      match ka with
      | .fp es ss =>
        match lowerFpToBvEnc S w sg es ss r' a' with
        | some res => some res
        | none => fpToBvDirect S w sg es ss r' a'
      | _ => none
    | .Application f es => do
      let (f', k) ← lower S lc n Γ f
      lowerApp S (lower S lc n Γ) f' k es
    | .UninterpretedCall f tps es => lowerUnint S (lower S lc n Γ) f tps es
    | .Lambda ps b => match lc ps b with
      | some c => match S.lams c with
        | some (ps', b', h, m, caps) =>
          if paramsEq 1000 ps ps' && exprEq 1000 b b' && capsOk Γ caps &&
              freeOk (.Lambda ps b) (caps ++ S.lamArgs c) then
            (capArgs Γ (S.lamArgs c)).map fun as => (.FunctionInvocation c [] as, .fn h m)
          else none
        | none => match S.lamsC c with
          | some (ps', b', h) =>
            if paramsEq 1000 ps ps' && exprEq 1000 b b' && freeOk (.Lambda ps b) (S.lamArgs c) then
              (capArgsC S c Γ (S.lamArgs c)).map fun as => (.FunctionInvocation c [] as, .code h)
            else none
          | none => none
      | none => none
    | .Forall ps b =>
      if S.urefs.isEmpty then
        match primKs S.tenv ps (renameParams S.tenv ps (param_ids ps)) with
        | some ks =>
          (atK (lower S lc n (forallsCtx Γ (param_ids ps)
              (param_ids (renameParams S.tenv ps (param_ids ps))) ks) b) (propK b)).map
            fun b' => (.Forall (renameParams S.tenv ps (param_ids ps)) b', .any)
        | none => none
      else none
    | .PropAssume p a => do
      let p' ← atK (lower S lc n Γ p) (propK p)
      let (a', k) ← lower S lc n Γ a
      pure (.PropAssume p' a', k)
    | _ => none

end Inox.Lowered
