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
# Printed expressions, with the lets that are kept given by a predicate

`trMK kp` is `trM`, but that it keeps the `let`s of the variables `x` of bodies `b` for which `kp x b` holds:
`trM` is `trMK keepLet` (`trM_eq_trMK`), and the reading of the template rules, where every `let` is marked, is
`trMK fun _ _ => true`. The results on the marked translation are stated once, for `trMK`.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics
open Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable [FunTyping] [FunCodes]

mutual
/-- `trM`, where the `let`s that are kept are those of `kp`. -/
def trMK (kp : Id → Expr → Bool) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → SmtTerm
  | .Variable x =>
    match Γ.lookup x with
    | some T => .UConst (nm x) (trT D T)
    | none => .Boolean false
  | .IntegerLiteral i => .Numeral i
  | .BVToInt a => if isSigned D S Γ a then .sbv_to_int (trMK kp D S Γ a) else .ubv_to_int (trMK kp D S Γ a)
  | .IntToBV w _ a => .int_to_bv (.Numeral w) (trMK kp D S Γ a)
  | .StringLiteral cs => .String (cs.map Int.toNat)
  | .StringConcat a b => .str_concat (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .StringLength a => .str_len (trMK kp D S Γ a)
  | .SubString a b c => .str_substr (trMK kp D S Γ a) (trMK kp D S Γ b) (.neg (trMK kp D S Γ c) (trMK kp D S Γ b))
  | .BooleanLiteral b => .Boolean b
  | .IfExpr c a b => .ite (trMK kp D S Γ c) (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .And es => andT (trsMK kp D S Γ es)
  | .Or es => orT (trsMK kp D S Γ es)
  | .Not a => .not (trMK kp D S Γ a)
  | .Implies a b => .imp (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .Equals a b => .eq (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVLiteral _ w x => .Binary w x
  -- a fraction of a negative denominator, which Inox doesn't write, is a rational literal of
  -- Logos, which ends its sums and products of reals (`back`)
  | .FractionLiteral n d => if d < 0 then .Rational (native_mk_rational (-n) (-d))
    else .qdiv (lit n) (lit d)
  | .Plus a b =>
    if isBv D S Γ a then .bvadd (trMK kp D S Γ a) (trMK kp D S Γ b) else .plus (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .Minus a b =>
    if isBv D S Γ a then .bvsub (trMK kp D S Γ a) (trMK kp D S Γ b) else .neg (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .Times a b =>
    if isBv D S Γ a then .bvmul (trMK kp D S Γ a) (trMK kp D S Γ b) else .mult (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .Division a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsdiv (trMK kp D S Γ a) (trMK kp D S Γ b)
      else .bvudiv (trMK kp D S Γ a) (trMK kp D S Γ b)
    else if isReal D S Γ a then .qdiv (trMK kp D S Γ a) (trMK kp D S Γ b)
    else .div (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .Remainder a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsrem (trMK kp D S Γ a) (trMK kp D S Γ b)
      else .bvurem (trMK kp D S Γ a) (trMK kp D S Γ b)
    else .mod (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .Modulo a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsmod (trMK kp D S Γ a) (trMK kp D S Γ b)
      else .bvurem (trMK kp D S Γ a) (trMK kp D S Γ b)
    else .mod (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a => trMK kp D S Γ a
  | .UMinus a => if isBv D S Γ a then .bvneg (trMK kp D S Γ a) else .uneg (trMK kp D S Γ a)
  | .BVNot a => .bvnot (trMK kp D S Γ a)
  | .BVAnd a b => .bvand (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVOr a b => .bvor (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVXor a b => .bvxor (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVShiftLeft a b => .bvshl (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVAShiftRight a b => .bvashr (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVLShiftRight a b => .bvlshr (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .BVNarrowingCast a v => .extract (.Numeral (v - 1)) (.Numeral 0) (trMK kp D S Γ a)
  | .BVWideningCast a v =>
    if isSigned D S Γ a then .sign_extend (.Numeral (v - width D S Γ a)) (trMK kp D S Γ a)
    else .zero_extend (.Numeral (v - width D S Γ a)) (trMK kp D S Γ a)
  | .LessThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvslt (trMK kp D S Γ a) (trMK kp D S Γ b)
      else .bvult (trMK kp D S Γ a) (trMK kp D S Γ b)
    else .lt (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .GreaterThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsgt (trMK kp D S Γ a) (trMK kp D S Γ b)
      else .bvugt (trMK kp D S Γ a) (trMK kp D S Γ b)
    else .gt (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .LessEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsle (trMK kp D S Γ a) (trMK kp D S Γ b)
      else .bvule (trMK kp D S Γ a) (trMK kp D S Γ b)
    else .leq (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .GreaterEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsge (trMK kp D S Γ a) (trMK kp D S Γ b)
      else .bvuge (trMK kp D S Γ a) (trMK kp D S Γ b)
    else .geq (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .FunctionInvocation f _ args =>
    match findSig S f with
    | some s => spine (.UConst (nm f) (s.toDef D).ty) (trsMK kp D S Γ args)
    | none => .Boolean false
  | .Application f args =>
    match tyE D S Γ f with
    | .FunctionType As B =>
      match findApp S As B with
      | some s => spine (.UConst (nm s.name) (s.toDef D).ty) (trMK kp D S Γ f :: trsMK kp D S Γ args)
      | none => .Boolean false
    | _ => .Boolean false
  | .Assume p b | .PropAssume p b =>
    .ite (.xor (trMK kp D S Γ p) (.Boolean false)) (trMK kp D S Γ b) (trMK kp D S Γ b)
  | .Let x v b =>
    if kp x b then
      substSmt [(nm x, trT D (tyE D S Γ v), markV (nm x) (trMK kp D S Γ v))]
        (markB (nm x) (trT D (tyE D S Γ v)) (trMK kp D S ((x, tyE D S Γ v) :: Γ) b))
    else
      substSmt [(nm x, trT D (tyE D S Γ v), trMK kp D S Γ v)] (trMK kp D S ((x, tyE D S Γ v) :: Γ) b)
  | .ADT c _ args =>
    match findCtor D c with
    | some (d, i, _) => spine (.DtCons (nm d.name) d.decl i) (trsMK kp D S Γ args)
    | none => .Boolean false
  | .IsConstructor a c =>
    match findCtor D c with
    | some (d, i, _) => .Apply (.DtTester (nm d.name) d.decl i) (trMK kp D S Γ a)
    | none => .Boolean false
  | .ADTSelector a x =>
    match findSel D x with
    | some (d, i, j, _) => .Apply (.DtSel (nm d.name) d.decl i j) (trMK kp D S Γ a)
    | none => .Boolean false
  | .Tuple es =>
    match trT D (.TupleType (tyEs D S Γ es)) with
    | .Datatype s dd => spine (.DtCons s dd 0) (trsMK kp D S Γ es)
    | _ => .Boolean false
  | .TupleSelect e i =>
    match trT D (tyE D S Γ e) with
    | .Datatype s dd => .Apply (.DtSel s dd 0 (i - 1).toNat) (trMK kp D S Γ e)
    | _ => .Boolean false
  | .FiniteSet es A =>
    match trsMK kp D S Γ es with
    | [] => .set_empty (trT D A)
    | [t] => .set_singleton t
    | _ => .Boolean false
  | .SetAdd s a => .set_union (.set_singleton (trMK kp D S Γ a)) (trMK kp D S Γ s)
  | .ElementOfSet a s => .set_member (trMK kp D S Γ a) (trMK kp D S Γ s)
  | .SubsetOf s u => .set_subset (trMK kp D S Γ s) (trMK kp D S Γ u)
  | .SetUnion s u => .set_union (trMK kp D S Γ s) (trMK kp D S Γ u)
  | .SetIntersection s u => .set_inter (trMK kp D S Γ s) (trMK kp D S Γ u)
  | .SetDifference s u => .set_minus (trMK kp D S Γ s) (trMK kp D S Γ u)
  | .MapApply m k => .select (trMK kp D S Γ m) (trMK kp D S Γ k)
  | .MapUpdated m k w => .store (trMK kp D S Γ m) (trMK kp D S Γ k) (trMK kp D S Γ w)
  | .Forall ps b =>
    .not (exs (ptys D (paramPairs ps)) (.not (substSmt (boundSubst (ptys D (paramPairs ps)))
      (trMK kp D S (paramPairs ps ++ Γ) b))))
  | .PropAnd es => andT (trsMK kp D S Γ es)
  | .PropOr es => orT (trsMK kp D S Γ es)
  | .PropNot a => .not (trMK kp D S Γ a)
  | .PropImplies a b => .imp (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .PropEquals a b => .eq (trMK kp D S Γ a) (trMK kp D S Γ b)
  | .PropIf c a b => .ite (trMK kp D S Γ c) (trMK kp D S Γ a) (trMK kp D S Γ b)
  | _ => .Boolean false

def trsMK (kp : Id → Expr → Bool) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → List SmtTerm
  | [] => []
  | e :: es => trMK kp D S Γ e :: trsMK kp D S Γ es
end

theorem trsMK_eq (kp : Id → Expr → Bool) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ es : List Expr, trsMK kp D S Γ es = es.map (trMK kp D S Γ)
  | [] => by simp [trsMK]
  | e :: es => by simp [trsMK, trsMK_eq kp D S Γ es]

/-- `trM` keeps the `let`s of `keepLet`. -/
theorem trM_eq_trMK (D : List Data) (S : List Sig) : ∀ (n : Nat) (Γ : List (Id × Ty)) (e : Expr), sizeOf e < n →
    trM D S Γ e = trMK keepLet D S Γ e
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, Γ, e, h => by
    have ih : ∀ Γ a, sizeOf a < sizeOf e → trM D S Γ a = trMK keepLet D S Γ a :=
      fun Γ a ha => trM_eq_trMK D S n Γ a (by omega)
    have ihl : ∀ Γ (es : List Expr), (∀ a ∈ es, sizeOf a < sizeOf e) → es.map (trM D S Γ) = es.map (trMK keepLet D S Γ) :=
      fun Γ es hs => List.map_congr_left fun a ha => ih Γ a (hs a ha)
    have hl : ∀ (es : List Expr), sizeOf es < sizeOf e → ∀ a ∈ es, sizeOf a < sizeOf e :=
      fun _ h _ ha => Nat.lt_trans (List.sizeOf_lt_of_mem ha) h
    cases e <;> simp only [trM, trMK, trsM_eq, trsMK_eq]
    all_goals (try simp (disch := first | (simp <;> omega) | (apply hl; simp <;> omega))
      only [ih, ihl])
    all_goals (repeat' split)
    all_goals (try (simp (disch := first | (simp <;> omega) | (apply hl; simp <;> omega))
      only [ih, ihl]))
    all_goals (clear ih ihl hl; simp_all)

theorem trM_eq_trMK' (D : List Data) (S : List Sig) : trM D S = trMK keepLet D S :=
  funext fun Γ => funext fun e => trM_eq_trMK D S (sizeOf e + 1) Γ e (by omega)

end Inox.Bridge
