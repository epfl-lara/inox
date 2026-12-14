/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Kinds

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

This module covers the first-order core: variables, lets, integer and Boolean literals,
arithmetic on integers, comparisons, equalities of primitive values, the connectives with the
negations that Logos reads back pushed in, conditionals, assumptions, errors, calls of the
functions of `S`, and constructions, testers and selectors of datatypes.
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
  | some (e', k') => if Sub k' k then some e' else none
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

/-- The sum of two integers, as Logos reads it: Inox prints a sum whose second operand is a sum
as one sum of all the operands, which Logos reads back as nested sums that end with `+ 0`. -/
def plusE (b : Expr) (a' b' : Expr) : Expr :=
  if isPlus b then .Plus a' b' else .Plus a' (.Plus b' (.IntegerLiteral 0))

/-- The product of two integers, as Logos reads it, which ends with `* 1`. -/
def timesE (b : Expr) (a' b' : Expr) : Expr :=
  if isTimes b then .Times a' b' else .Times a' (.Times b' (.IntegerLiteral 1))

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
    let k ← joinK ka kb
    pure (.IfExpr c' a' b', k)

/-- The captures `caps` of a lambda are variables of `Γ` of primitive values, each lowered to the
call of its constant. -/
def capsOk (Γ : Id → Option (Expr × LK)) (caps : List (Id × Id)) : Bool :=
  caps.all fun p => match Γ p.1 with
    | some (.FunctionInvocation c [] [], k) => c == p.2 && (k matches .int | .prim | .bool)
    | _ => false

/-- The variables of `ps` occur free in `e`. -/
def freeOk (e : Expr) (ps : List (Id × Id)) : Bool := ps.all fun p => occurs_free p.1 e

/-- The variables of `args` are integer variables of the query, under the names that `args`
gives. -/
def argsOk (Γ : Id → Option (Expr × LK)) (args : List (Id × Id)) : Bool :=
  args.all fun p => match Γ p.1 with
    | some (.Variable y, .int) => y == p.2
    | _ => false

/-- The variables of `args` captured by the lambda of the constant `c` of `lamsC` are integer
variables of the query, or, where `lamFn` says so, variables of codes of function values, under
the names that `args` gives. -/
def argsOkC (S : LSig) (c : Id) (Γ : Id → Option (Expr × LK)) (args : List (Id × Id)) : Bool :=
  args.all fun p => match Γ p.1, S.lamFn c p.1 with
    | some (.Variable y, .int), none => y == p.2
    | some (.Variable y, .code g), some g' => y == p.2 && g == g'
    | _, _ => false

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

/-- A call of the uninterpreted function `f` without type arguments: the call of the dispatcher of
the code of its interpretation, which a constant gives, on that code and the arguments. -/
def lowerUnint (S : LSig) (rec : Expr → Option (Expr × LK)) (f : Id) :
    List Ty → List Expr → Option (Expr × LK)
  | [], es => match S.unints f with
    | some (c, g) => match S.apps g with
      | some (ks, k) => (argsAt rec es ks).map fun es' =>
        (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k)
      | none => none
    | none => none
  | _ :: _, _ => none

/-- The lowering of the expression `e` of the input, with `n` fuel, where the variables are
lowered as `Γ` says: what the query has in its place, and the kind of its values. A lambda is
lowered to the constant that `lc` names for it, which the lambdas of `S` check. -/
def lower (S : LSig) (lc : List Param → Expr → Option Id) : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .Variable x => Γ x
    | .Let x a b => do
      let (a', ka) ← lower S lc n Γ a
      lower S lc n (bindCtx Γ x (some (a', ka))) b
    | .IntegerLiteral i => some (.IntegerLiteral i, .int)
    | .BooleanLiteral b => some (.BooleanLiteral b, .bool)
    | .Plus a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .int .int (plusE b) .int
    | .Times a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .int .int (timesE b) .int
    | .Minus a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .int .int .Minus .int
    | .Division a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .int .int .Division .int
    | .Modulo a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .int .int .Modulo .int
    | .Remainder a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .int .int .Remainder .int
    | .UMinus a => un1 (lower S lc n Γ a) .int .UMinus .int
    | .LessThan a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .LessThan .prim
    | .GreaterThan a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .GreaterThan .prim
    | .LessEquals a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .LessEquals .prim
    | .GreaterEquals a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .any .any .GreaterEquals .prim
    | .Equals a b => bin2 (lower S lc n Γ a) (lower S lc n Γ b) .prim .prim .Equals .prim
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
      | none => none
    | .ADT c tps es => match S.ctors c with
      | some c' =>
        let asAny := (argsAt (lower S lc n Γ) es (es.map fun _ => .any)).map
          fun es' => (Expr.ADT c' [] es', LK.any)
        match S.kinds c with
        | some (s, tps0, ks) =>
          if closedTys tps && tysEqB (erase_all tps) tps0 && ks.all LK.plain then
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
      | some f' => un1 (lower S lc n Γ a) .any (fun a' => .ADTSelector a' f') .any
      | none => none
    | .Application f es => do
      let (f', k) ← lower S lc n Γ f
      lowerApp S (lower S lc n Γ) f' k es
    | .UninterpretedCall f tps es => lowerUnint S (lower S lc n Γ) f tps es
    | .Lambda ps b => match lc ps b with
      | some c => match S.lams c with
        | some (ps', b', h, m, caps) =>
          if paramsEq 1000 ps ps' && exprEq 1000 b b' && capsOk Γ caps &&
              freeOk (.Lambda ps b) (caps ++ S.lamArgs c) && argsOk Γ (S.lamArgs c) then
            some (.FunctionInvocation c [] ((S.lamArgs c).map fun p => .Variable p.2), .fn h m)
          else none
        | none => match S.lamsC c with
          | some (ps', b', h) =>
            if paramsEq 1000 ps ps' && exprEq 1000 b b' && freeOk (.Lambda ps b) (S.lamArgs c) &&
                argsOkC S c Γ (S.lamArgs c) then
              some (.FunctionInvocation c [] ((S.lamArgs c).map fun p => .Variable p.2), .code h)
            else none
          | none => none
      | none => none
    | _ => none

end Inox.Lowered
