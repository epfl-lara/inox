/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBack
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
# Printed expressions with every let marked

The template rules read the bodies of the functions with every let marked (`markLets` of
`Inox/Terms.lean`), where the generator's template has a symbol of its own for the value of a let,
while the link reads them with only the lets of the source expressions around assumptions marked
(`markAssumes`, `trM`). `trMAll` is the term that Inox prints of an expression in that reading: it is
`trM`, but that it keeps every `let`.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics
open Inox.Fresh

variable [FunTyping] [FunCodes]

mutual
/-- The term that the template rules read of the expression `e` (`markLets` of `Inox/Terms.lean`): that
of `trM`, with its assumptions marked, but where every `let` is kept, with its value and its body marked
(`markV`, `markB`), as Logos has it once it substitutes the value for the variable. -/
def trMAll (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → SmtTerm
  | .Variable x =>
    match Γ.lookup x with
    | some T => .UConst (nm x) (trT D T)
    | none => .Boolean false
  | .IntegerLiteral i => .Numeral i
  | .BVToInt a => if isSigned D S Γ a then .sbv_to_int (trMAll D S Γ a) else .ubv_to_int (trMAll D S Γ a)
  | .IntToBV w _ a => .int_to_bv (.Numeral w) (trMAll D S Γ a)
  | .StringLiteral cs => .String (cs.map Int.toNat)
  | .StringConcat a b => .str_concat (trMAll D S Γ a) (trMAll D S Γ b)
  | .StringLength a => .str_len (trMAll D S Γ a)
  | .SubString a b c => .str_substr (trMAll D S Γ a) (trMAll D S Γ b) (.neg (trMAll D S Γ c) (trMAll D S Γ b))
  | .BooleanLiteral b => .Boolean b
  | .IfExpr c a b => .ite (trMAll D S Γ c) (trMAll D S Γ a) (trMAll D S Γ b)
  | .And es => andT (trsMAll D S Γ es)
  | .Or es => orT (trsMAll D S Γ es)
  | .Not a => .not (trMAll D S Γ a)
  | .Implies a b => .imp (trMAll D S Γ a) (trMAll D S Γ b)
  | .Equals a b => .eq (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVLiteral _ w x => .Binary w x
  -- a fraction of a negative denominator, which Inox doesn't write, is a rational literal of
  -- Logos, which ends its sums and products of reals (`back`)
  | .FractionLiteral n d => if d < 0 then .Rational (native_mk_rational (-n) (-d))
    else .qdiv (lit n) (lit d)
  | .Plus a b =>
    if isBv D S Γ a then .bvadd (trMAll D S Γ a) (trMAll D S Γ b) else .plus (trMAll D S Γ a) (trMAll D S Γ b)
  | .Minus a b =>
    if isBv D S Γ a then .bvsub (trMAll D S Γ a) (trMAll D S Γ b) else .neg (trMAll D S Γ a) (trMAll D S Γ b)
  | .Times a b =>
    if isBv D S Γ a then .bvmul (trMAll D S Γ a) (trMAll D S Γ b) else .mult (trMAll D S Γ a) (trMAll D S Γ b)
  | .Division a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsdiv (trMAll D S Γ a) (trMAll D S Γ b)
      else .bvudiv (trMAll D S Γ a) (trMAll D S Γ b)
    else if isReal D S Γ a then .qdiv (trMAll D S Γ a) (trMAll D S Γ b)
    else .div (trMAll D S Γ a) (trMAll D S Γ b)
  | .Remainder a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsrem (trMAll D S Γ a) (trMAll D S Γ b)
      else .bvurem (trMAll D S Γ a) (trMAll D S Γ b)
    else .mod (trMAll D S Γ a) (trMAll D S Γ b)
  | .Modulo a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsmod (trMAll D S Γ a) (trMAll D S Γ b)
      else .bvurem (trMAll D S Γ a) (trMAll D S Γ b)
    else .mod (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a => trMAll D S Γ a
  | .UMinus a => if isBv D S Γ a then .bvneg (trMAll D S Γ a) else .uneg (trMAll D S Γ a)
  | .BVNot a => .bvnot (trMAll D S Γ a)
  | .BVAnd a b => .bvand (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVOr a b => .bvor (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVXor a b => .bvxor (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVShiftLeft a b => .bvshl (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVAShiftRight a b => .bvashr (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVLShiftRight a b => .bvlshr (trMAll D S Γ a) (trMAll D S Γ b)
  | .BVNarrowingCast a v => .extract (.Numeral (v - 1)) (.Numeral 0) (trMAll D S Γ a)
  | .BVWideningCast a v =>
    if isSigned D S Γ a then .sign_extend (.Numeral (v - width D S Γ a)) (trMAll D S Γ a)
    else .zero_extend (.Numeral (v - width D S Γ a)) (trMAll D S Γ a)
  | .LessThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvslt (trMAll D S Γ a) (trMAll D S Γ b)
      else .bvult (trMAll D S Γ a) (trMAll D S Γ b)
    else .lt (trMAll D S Γ a) (trMAll D S Γ b)
  | .GreaterThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsgt (trMAll D S Γ a) (trMAll D S Γ b)
      else .bvugt (trMAll D S Γ a) (trMAll D S Γ b)
    else .gt (trMAll D S Γ a) (trMAll D S Γ b)
  | .LessEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsle (trMAll D S Γ a) (trMAll D S Γ b)
      else .bvule (trMAll D S Γ a) (trMAll D S Γ b)
    else .leq (trMAll D S Γ a) (trMAll D S Γ b)
  | .GreaterEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsge (trMAll D S Γ a) (trMAll D S Γ b)
      else .bvuge (trMAll D S Γ a) (trMAll D S Γ b)
    else .geq (trMAll D S Γ a) (trMAll D S Γ b)
  | .FunctionInvocation f _ args =>
    match findSig S f with
    | some s => spine (.UConst (nm f) (s.toDef D).ty) (trsMAll D S Γ args)
    | none => .Boolean false
  | .Application f args =>
    match tyE D S Γ f with
    | .FunctionType As B =>
      match findApp S As B with
      | some s => spine (.UConst (nm s.name) (s.toDef D).ty) (trMAll D S Γ f :: trsMAll D S Γ args)
      | none => .Boolean false
    | _ => .Boolean false
  | .Assume p b | .PropAssume p b =>
    .ite (.xor (trMAll D S Γ p) (.Boolean false)) (trMAll D S Γ b) (trMAll D S Γ b)
  | .Let x v b =>
    substSmt [(nm x, trT D (tyE D S Γ v), markV (nm x) (trMAll D S Γ v))]
      (markB (nm x) (trT D (tyE D S Γ v)) (trMAll D S ((x, tyE D S Γ v) :: Γ) b))
  | .ADT c _ args =>
    match findCtor D c with
    | some (d, i, _) => spine (.DtCons (nm d.name) d.decl i) (trsMAll D S Γ args)
    | none => .Boolean false
  | .IsConstructor a c =>
    match findCtor D c with
    | some (d, i, _) => .Apply (.DtTester (nm d.name) d.decl i) (trMAll D S Γ a)
    | none => .Boolean false
  | .ADTSelector a x =>
    match findSel D x with
    | some (d, i, j, _) => .Apply (.DtSel (nm d.name) d.decl i j) (trMAll D S Γ a)
    | none => .Boolean false
  | .Tuple es =>
    match trT D (.TupleType (tyEs D S Γ es)) with
    | .Datatype s dd => spine (.DtCons s dd 0) (trsMAll D S Γ es)
    | _ => .Boolean false
  | .TupleSelect e i =>
    match trT D (tyE D S Γ e) with
    | .Datatype s dd => .Apply (.DtSel s dd 0 (i - 1).toNat) (trMAll D S Γ e)
    | _ => .Boolean false
  | .FiniteSet es A =>
    match trsMAll D S Γ es with
    | [] => .set_empty (trT D A)
    | [t] => .set_singleton t
    | _ => .Boolean false
  | .SetAdd s a => .set_union (.set_singleton (trMAll D S Γ a)) (trMAll D S Γ s)
  | .ElementOfSet a s => .set_member (trMAll D S Γ a) (trMAll D S Γ s)
  | .SubsetOf s u => .set_subset (trMAll D S Γ s) (trMAll D S Γ u)
  | .SetUnion s u => .set_union (trMAll D S Γ s) (trMAll D S Γ u)
  | .SetIntersection s u => .set_inter (trMAll D S Γ s) (trMAll D S Γ u)
  | .SetDifference s u => .set_minus (trMAll D S Γ s) (trMAll D S Γ u)
  | .MapApply m k => .select (trMAll D S Γ m) (trMAll D S Γ k)
  | .MapUpdated m k w => .store (trMAll D S Γ m) (trMAll D S Γ k) (trMAll D S Γ w)
  | .Forall ps b =>
    .not (exs (ptys D (paramPairs ps)) (.not (substSmt (boundSubst (ptys D (paramPairs ps)))
      (trMAll D S (paramPairs ps ++ Γ) b))))
  | .PropAnd es => andT (trsMAll D S Γ es)
  | .PropOr es => orT (trsMAll D S Γ es)
  | .PropNot a => .not (trMAll D S Γ a)
  | .PropImplies a b => .imp (trMAll D S Γ a) (trMAll D S Γ b)
  | .PropEquals a b => .eq (trMAll D S Γ a) (trMAll D S Γ b)
  | .PropIf c a b => .ite (trMAll D S Γ c) (trMAll D S Γ a) (trMAll D S Γ b)
  | _ => .Boolean false

def trsMAll (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → List SmtTerm
  | [] => []
  | e :: es => trMAll D S Γ e :: trsMAll D S Γ es
end

omit [FunTyping] [FunCodes] in
theorem trsMAll_eq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ es : List Expr, trsMAll D S Γ es = es.map (trMAll D S Γ)
  | [] => by simp [trsMAll]
  | e :: es => by simp [trsMAll, trsMAll_eq D S Γ es]

end Inox.Bridge
