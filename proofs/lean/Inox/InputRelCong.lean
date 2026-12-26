/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelTr
public import Inox.InputNormEval
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelOps
import all Inox.InputRelData
import all Inox.InputRelTr
import all Inox.InputNormEval

@[expose] public section

/-!
# The congruences of translations up to the relation of values

The congruences of `InputNormEval` for `TrR`: every construct of the language is translated into
itself where its operands are translated.
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}

theorem simPairsR_of {fuel : Int} {ps ps' : List ExprPair}
    (h : TrPairs (SimR R As As' O P P' fuel) ps ps') : SimPairsR R As As' O P P' fuel ps ps' := by
  induction h with
  | nil => trivial
  | cons ha hb _ ih => exact ⟨ha, hb, ih⟩

/-! ## The congruences of translations -/

theorem trR_of_sim {a a' : Expr} (h : ∀ fuel, SimR R As As' O P P' fuel a a') :
    TrR R As As' O P P' a a' :=
  TrR.lift (as := []) (as' := []) (fun _ => a) (fun _ => a') (fun fuel _ => h fuel) rfl
    (by intro p hp; simp at hp)

theorem trR_liftL {C C' : List Expr → Expr}
    (hC : ∀ fuel {as as' : List Expr}, List.Forall₂ (SimR R As As' O P P' fuel) as as' →
      SimR R As As' O P P' fuel (C as) (C' as'))
    {as as' : List Expr} (h : Trs (TrR R As As' O P P') as as') :
    TrR R As As' O P P' (C as) (C' as') :=
  TrR.lift C C' (fun fuel hs => hC fuel hs) (trs_length h) (trs_zip h)

theorem trR_lift1 {C C' : Expr → Expr}
    (hC : ∀ fuel {a a' : Expr}, SimR R As As' O P P' fuel a a' →
      SimR R As As' O P P' fuel (C a) (C' a'))
    {a a' : Expr} (h : TrR R As As' O P P' a a') : TrR R As As' O P P' (C a) (C' a') :=
  trR_liftL (C := fun l => C (l.getD 0 .Error)) (C' := fun l => C' (l.getD 0 .Error))
    (fun fuel {as as'} hs => by
      cases hs with
      | nil => exact hC fuel (rcong_Error)
      | cons h1 _ => exact hC fuel h1)
    (.cons h .nil)

theorem trR_lift2 {C C' : Expr → Expr → Expr}
    (hC : ∀ fuel {a a' b b' : Expr}, SimR R As As' O P P' fuel a a' →
      SimR R As As' O P P' fuel b b' → SimR R As As' O P P' fuel (C a b) (C' a' b'))
    {a a' b b' : Expr} (ha : TrR R As As' O P P' a a') (hb : TrR R As As' O P P' b b') :
    TrR R As As' O P P' (C a b) (C' a' b') := by
  have := TrR.lift (as := [a, b]) (as' := [a', b'])
    (fun l => C (l.getD 0 .Error) (l.getD 1 .Error)) (fun l => C' (l.getD 0 .Error) (l.getD 1 .Error))
    (fun fuel hs => by
      cases hs with
      | cons h1 hs => cases hs with
        | cons h2 _ => exact hC fuel h1 h2)
    rfl (trs_zip (.cons ha (.cons hb .nil)))
  exact this

theorem trR_lift3 {C C' : Expr → Expr → Expr → Expr}
    (hC : ∀ fuel {a a' b b' c c' : Expr}, SimR R As As' O P P' fuel a a' →
      SimR R As As' O P P' fuel b b' → SimR R As As' O P P' fuel c c' →
      SimR R As As' O P P' fuel (C a b c) (C' a' b' c'))
    {a a' b b' c c' : Expr} (ha : TrR R As As' O P P' a a') (hb : TrR R As As' O P P' b b')
    (hc : TrR R As As' O P P' c c') :
    TrR R As As' O P P' (C a b c) (C' a' b' c') := by
  have := TrR.lift (as := [a, b, c]) (as' := [a', b', c'])
    (fun l => C (l.getD 0 .Error) (l.getD 1 .Error) (l.getD 2 .Error))
    (fun l => C' (l.getD 0 .Error) (l.getD 1 .Error) (l.getD 2 .Error))
    (fun fuel hs => by
      cases hs with
      | cons h1 hs => cases hs with
        | cons h2 hs => cases hs with
          | cons h3 _ => exact hC fuel h1 h2 h3)
    rfl (trs_zip (.cons ha (.cons hb (.cons hc .nil))))
  exact this

theorem trR_lift4 {C C' : Expr → Expr → Expr → Expr → Expr}
    (hC : ∀ fuel {a a' b b' c c' d d' : Expr}, SimR R As As' O P P' fuel a a' →
      SimR R As As' O P P' fuel b b' → SimR R As As' O P P' fuel c c' →
      SimR R As As' O P P' fuel d d' → SimR R As As' O P P' fuel (C a b c d) (C' a' b' c' d'))
    {a a' b b' c c' d d' : Expr} (ha : TrR R As As' O P P' a a') (hb : TrR R As As' O P P' b b')
    (hc : TrR R As As' O P P' c c') (hd : TrR R As As' O P P' d d') :
    TrR R As As' O P P' (C a b c d) (C' a' b' c' d') := by
  have := TrR.lift (as := [a, b, c, d]) (as' := [a', b', c', d'])
    (fun l => C (l.getD 0 .Error) (l.getD 1 .Error) (l.getD 2 .Error) (l.getD 3 .Error))
    (fun l => C' (l.getD 0 .Error) (l.getD 1 .Error) (l.getD 2 .Error) (l.getD 3 .Error))
    (fun fuel hs => by
      cases hs with
      | cons h1 hs => cases hs with
        | cons h2 hs => cases hs with
          | cons h3 hs => cases hs with
            | cons h4 _ => exact hC fuel h1 h2 h3 h4)
    rfl (trs_zip (.cons ha (.cons hb (.cons hc (.cons hd .nil)))))
  exact this

/-- Shows that a literal, a variable or an error is translated into itself. -/
macro "trR_lit" : tactic => `(tactic| first
  | exact trR_of_sim fun _ => rcong_Variable _
  | exact trR_of_sim fun _ => rcong_Error
  | exact trR_of_sim fun _ => rcong_CharLiteral
  | exact trR_of_sim fun _ => rcong_BVLiteral
  | exact trR_of_sim fun _ => rcong_IntegerLiteral
  | exact trR_of_sim fun _ => rcong_FractionLiteral
  | exact trR_of_sim fun _ => rcong_FPLiteral
  | exact trR_of_sim fun _ => rcong_BooleanLiteral
  | exact trR_of_sim fun _ => rcong_StringLiteral
  | exact trR_of_sim fun _ => rcong_UnitLiteral
  | exact trR_of_sim fun _ => rcong_RoundNearestTiesToEven
  | exact trR_of_sim fun _ => rcong_RoundNearestTiesToAway
  | exact trR_of_sim fun _ => rcong_RoundTowardPositive
  | exact trR_of_sim fun _ => rcong_RoundTowardNegative
  | exact trR_of_sim fun _ => rcong_RoundTowardZero)

theorem rtcong_And {es es' : List Expr} (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.And es) (.And es') :=
  trR_liftL (C := .And) (C' := .And) (fun _ {_ _} hs => rcong_And hs) h

theorem rtcong_Or {es es' : List Expr} (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.Or es) (.Or es') :=
  trR_liftL (C := .Or) (C' := .Or) (fun _ {_ _} hs => rcong_Or hs) h

theorem rtcong_Tuple {es es' : List Expr} (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.Tuple es) (.Tuple es') :=
  trR_liftL (C := .Tuple) (C' := .Tuple) (fun _ {_ _} hs => rcong_Tuple (simsR_of_forall₂ hs)) h

theorem rtcong_FiniteSet (hN : RespR R O P P') {t : Ty} {es es' : List Expr}
    (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.FiniteSet es t) (.FiniteSet es' t) :=
  trR_liftL (C := (.FiniteSet · t)) (C' := (.FiniteSet · t))
    (fun _ {_ _} hs => rcong_FiniteSet hN t (simsR_of_forall₂ hs)) h

theorem rtcong_ADT {k : Id} {tps : List Ty} {es es' : List Expr}
    (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.ADT k tps es) (.ADT k tps es') :=
  TrR.adt k tps (trs_length h) (trs_zip h)

theorem rtcong_FunctionInvocation {g : Id} {tps : List Ty} {es es' : List Expr}
    (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.FunctionInvocation g tps es) (.FunctionInvocation g tps es') :=
  TrR.call g tps (trs_length h) (trs_zip h)

theorem rtcong_UninterpretedCall {g : Id} {tps : List Ty} {es es' : List Expr}
    (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.UninterpretedCall g tps es) (.UninterpretedCall g tps es') :=
  TrR.ucall g tps (trs_length h) (trs_zip h)

theorem rtcong_Application {g g' : Expr} {es es' : List Expr} (hg : TrR R As As' O P P' g g')
    (h : Trs (TrR R As As' O P P') es es') :
    TrR R As As' O P P' (.Application g es) (.Application g' es') :=
  TrR.app hg (trs_length h) (trs_zip h)

theorem rtcong_FiniteBag (hN : RespR R O P P') {t : Ty} {ps ps' : List ExprPair}
    (h : TrPairs (TrR R As As' O P P') ps ps') :
    TrR R As As' O P P' (.FiniteBag ps t) (.FiniteBag ps' t) := by
  have := TrR.lift (as := flat ps) (as' := flat ps') (fun l => .FiniteBag (unflat l) t)
    (fun l => .FiniteBag (unflat l) t)
    (fun fuel hs => by
      simp only [unflat_flat]
      exact rcong_FiniteBag hN t (simPairsR_of (pairs_of_flat h hs)))
    (trs_length (trs_flat h)) (trs_zip (trs_flat h))
  simpa only [unflat_flat] using this

theorem rtcong_FiniteMap (hN : RespR R O P P') {kt vt : Ty} {ps ps' : List ExprPair} {d d' : Expr}
    (h : TrPairs (TrR R As As' O P P') ps ps') (hd : TrR R As As' O P P' d d') :
    TrR R As As' O P P' (.FiniteMap ps d kt vt) (.FiniteMap ps' d' kt vt) := by
  have := TrR.lift (as := d :: flat ps) (as' := d' :: flat ps')
    (fun l => .FiniteMap (unflat l.tail) (l.headD .Error) kt vt)
    (fun l => .FiniteMap (unflat l.tail) (l.headD .Error) kt vt)
    (fun fuel hs => by
      cases hs with
      | cons h1 hs =>
        simp only [List.tail_cons, List.headD_cons, unflat_flat]
        exact rcong_FiniteMap hN kt vt (simPairsR_of (pairs_of_flat h hs)) h1)
    (by simp only [List.length_cons, trs_length (trs_flat h)]) (trs_zip (.cons hd (trs_flat h)))
  simpa only [List.tail_cons, List.headD_cons, unflat_flat] using this

theorem rtcong_PropAssume {p p' a a' : Expr} (hp : AsHoldsR R As As' p p')
    (h : TrR R As As' O P P' a a') :
    TrR R As As' O P P' (.PropAssume p a) (.PropAssume p' a') :=
  trR_lift1 (C := (.PropAssume p ·)) (C' := (.PropAssume p' ·))
    (fun _ {_ _} h => rcong_PropAssume hp h) h

theorem rtcong_IsConstructor {id : Id} {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.IsConstructor expr id) (.IsConstructor expr' id) :=
  trR_lift1 (fun _ => rcong_IsConstructor) h_expr

theorem rtcong_Not {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.Not expr) (.Not expr') :=
  trR_lift1 (fun _ => rcong_Not) h_expr

theorem rtcong_StringLength {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.StringLength expr) (.StringLength expr') :=
  trR_lift1 (fun _ => rcong_StringLength) h_expr

theorem rtcong_UMinus {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.UMinus expr) (.UMinus expr') :=
  trR_lift1 (fun _ => rcong_UMinus) h_expr

theorem rtcong_BVNot {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.BVNot expr) (.BVNot expr') :=
  trR_lift1 (fun _ => rcong_BVNot) h_expr

theorem rtcong_BVNarrowingCast {width : Int} {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.BVNarrowingCast expr width) (.BVNarrowingCast expr' width) :=
  trR_lift1 (fun _ => rcong_BVNarrowingCast) h_expr

theorem rtcong_BVWideningCast {width : Int} {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.BVWideningCast expr width) (.BVWideningCast expr' width) :=
  trR_lift1 (fun _ => rcong_BVWideningCast) h_expr

theorem rtcong_BVUnsignedToSigned {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.BVUnsignedToSigned expr) (.BVUnsignedToSigned expr') :=
  trR_lift1 (fun _ => rcong_BVUnsignedToSigned) h_expr

theorem rtcong_BVSignedToUnsigned {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.BVSignedToUnsigned expr) (.BVSignedToUnsigned expr') :=
  trR_lift1 (fun _ => rcong_BVSignedToUnsigned) h_expr

theorem rtcong_BVToInt {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.BVToInt expr) (.BVToInt expr') :=
  trR_lift1 (fun _ => rcong_BVToInt) h_expr

theorem rtcong_IntToBV {width : Int} {signed : Bool} {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.IntToBV width signed expr) (.IntToBV width signed expr') :=
  trR_lift1 (fun _ => rcong_IntToBV) h_expr

theorem rtcong_FPUMinus {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPUMinus expr) (.FPUMinus expr') :=
  trR_lift1 (fun _ => rcong_FPUMinus) h_expr

theorem rtcong_FPAbs {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPAbs expr) (.FPAbs expr') :=
  trR_lift1 (fun _ => rcong_FPAbs) h_expr

theorem rtcong_FPFromBinary {exponent : Int} {significand : Int} {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPFromBinary exponent significand expr) (.FPFromBinary exponent significand expr') :=
  trR_lift1 (fun _ => rcong_FPFromBinary) h_expr

theorem rtcong_FPToReal {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPToReal expr) (.FPToReal expr') :=
  trR_lift1 (fun _ => rcong_FPToReal) h_expr

theorem rtcong_FPIsZero {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPIsZero expr) (.FPIsZero expr') :=
  trR_lift1 (fun _ => rcong_FPIsZero) h_expr

theorem rtcong_FPIsInfinite {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPIsInfinite expr) (.FPIsInfinite expr') :=
  trR_lift1 (fun _ => rcong_FPIsInfinite) h_expr

theorem rtcong_FPIsNaN {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPIsNaN expr) (.FPIsNaN expr') :=
  trR_lift1 (fun _ => rcong_FPIsNaN) h_expr

theorem rtcong_FPIsNegative {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPIsNegative expr) (.FPIsNegative expr') :=
  trR_lift1 (fun _ => rcong_FPIsNegative) h_expr

theorem rtcong_FPIsPositive {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPIsPositive expr) (.FPIsPositive expr') :=
  trR_lift1 (fun _ => rcong_FPIsPositive) h_expr

theorem rtcong_FPIsNormal {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPIsNormal expr) (.FPIsNormal expr') :=
  trR_lift1 (fun _ => rcong_FPIsNormal) h_expr

theorem rtcong_FPIsSubnormal {expr expr' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPIsSubnormal expr) (.FPIsSubnormal expr') :=
  trR_lift1 (fun _ => rcong_FPIsSubnormal) h_expr

theorem rtcong_ADTSelector (hP : ProgR R P P') {selector : Id} {adt adt' : Expr}
    (h_adt : TrR R As As' O P P' adt adt') :
    TrR R As As' O P P' (.ADTSelector adt selector) (.ADTSelector adt' selector) :=
  trR_lift1 (fun _ => rcong_ADTSelector hP selector) h_adt

theorem rtcong_TupleSelect {index : Int} {tuple tuple' : Expr}
    (h_tuple : TrR R As As' O P P' tuple tuple') :
    TrR R As As' O P P' (.TupleSelect tuple index) (.TupleSelect tuple' index) :=
  trR_lift1 (fun _ => rcong_TupleSelect index) h_tuple

theorem rtcong_StringConcat {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.StringConcat lhs rhs) (.StringConcat lhs' rhs') :=
  trR_lift2 (fun _ => rcong_StringConcat) h_lhs h_rhs

theorem rtcong_Plus {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Plus lhs rhs) (.Plus lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Plus) h_lhs h_rhs

theorem rtcong_Minus {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Minus lhs rhs) (.Minus lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Minus) h_lhs h_rhs

theorem rtcong_Times {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Times lhs rhs) (.Times lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Times) h_lhs h_rhs

theorem rtcong_Division {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Division lhs rhs) (.Division lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Division) h_lhs h_rhs

theorem rtcong_Remainder {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Remainder lhs rhs) (.Remainder lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Remainder) h_lhs h_rhs

theorem rtcong_Modulo {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Modulo lhs rhs) (.Modulo lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Modulo) h_lhs h_rhs

theorem rtcong_LessThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.LessThan lhs rhs) (.LessThan lhs' rhs') :=
  trR_lift2 (fun _ => rcong_LessThan) h_lhs h_rhs

theorem rtcong_GreaterThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.GreaterThan lhs rhs) (.GreaterThan lhs' rhs') :=
  trR_lift2 (fun _ => rcong_GreaterThan) h_lhs h_rhs

theorem rtcong_LessEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.LessEquals lhs rhs) (.LessEquals lhs' rhs') :=
  trR_lift2 (fun _ => rcong_LessEquals) h_lhs h_rhs

theorem rtcong_GreaterEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.GreaterEquals lhs rhs) (.GreaterEquals lhs' rhs') :=
  trR_lift2 (fun _ => rcong_GreaterEquals) h_lhs h_rhs

theorem rtcong_BVAnd {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BVAnd lhs rhs) (.BVAnd lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BVAnd) h_lhs h_rhs

theorem rtcong_BVOr {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BVOr lhs rhs) (.BVOr lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BVOr) h_lhs h_rhs

theorem rtcong_BVXor {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BVXor lhs rhs) (.BVXor lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BVXor) h_lhs h_rhs

theorem rtcong_BVShiftLeft {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BVShiftLeft lhs rhs) (.BVShiftLeft lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BVShiftLeft) h_lhs h_rhs

theorem rtcong_BVAShiftRight {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BVAShiftRight lhs rhs) (.BVAShiftRight lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BVAShiftRight) h_lhs h_rhs

theorem rtcong_BVLShiftRight {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BVLShiftRight lhs rhs) (.BVLShiftRight lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BVLShiftRight) h_lhs h_rhs

theorem rtcong_FPEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPEquals lhs rhs) (.FPEquals lhs' rhs') :=
  trR_lift2 (fun _ => rcong_FPEquals) h_lhs h_rhs

theorem rtcong_FPMax {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPMax lhs rhs) (.FPMax lhs' rhs') :=
  trR_lift2 (fun _ => rcong_FPMax) h_lhs h_rhs

theorem rtcong_FPMin {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPMin lhs rhs) (.FPMin lhs' rhs') :=
  trR_lift2 (fun _ => rcong_FPMin) h_lhs h_rhs

theorem rtcong_FPRound {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPRound rm expr) (.FPRound rm' expr') :=
  trR_lift2 (fun _ => rcong_FPRound) h_rm h_expr

theorem rtcong_Sqrt {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.Sqrt rm expr) (.Sqrt rm' expr') :=
  trR_lift2 (fun _ => rcong_Sqrt) h_rm h_expr

theorem rtcong_FPCast {exponent : Int} {significand : Int} {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPCast exponent significand rm expr) (.FPCast exponent significand rm' expr') :=
  trR_lift2 (fun _ => rcong_FPCast) h_rm h_expr

theorem rtcong_FPToBV {width : Int} {signed : Bool} {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_expr : TrR R As As' O P P' expr expr') :
    TrR R As As' O P P' (.FPToBV width signed rm expr) (.FPToBV width signed rm' expr') :=
  trR_lift2 (fun _ => rcong_FPToBV) h_rm h_expr

theorem rtcong_FPLessThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPLessThan lhs rhs) (.FPLessThan lhs' rhs') :=
  trR_lift2 (fun _ => rcong_FPLessThan) h_lhs h_rhs

theorem rtcong_FPGreaterThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPGreaterThan lhs rhs) (.FPGreaterThan lhs' rhs') :=
  trR_lift2 (fun _ => rcong_FPGreaterThan) h_lhs h_rhs

theorem rtcong_FPLessEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPLessEquals lhs rhs) (.FPLessEquals lhs' rhs') :=
  trR_lift2 (fun _ => rcong_FPLessEquals) h_lhs h_rhs

theorem rtcong_FPGreaterEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPGreaterEquals lhs rhs) (.FPGreaterEquals lhs' rhs') :=
  trR_lift2 (fun _ => rcong_FPGreaterEquals) h_lhs h_rhs

theorem rtcong_Assume {pred pred' : Expr} {body body' : Expr}
    (h_pred : TrR R As As' O P P' pred pred') (h_body : TrR R As As' O P P' body body') :
    TrR R As As' O P P' (.Assume pred body) (.Assume pred' body') :=
  trR_lift2 (fun _ => rcong_Assume) h_pred h_body

theorem rtcong_Implies {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Implies lhs rhs) (.Implies lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Implies) h_lhs h_rhs

theorem rtcong_Let {id : Id} {value value' : Expr} {body body' : Expr}
    (h_value : TrR R As As' O P P' value value') (h_body : TrR R As As' O P P' body body') :
    TrR R As As' O P P' (.Let id value body) (.Let id value' body') :=
  trR_lift2 (fun _ => rcong_Let id) h_value h_body

theorem rtcong_SubString {expr expr' : Expr} {start start' : Expr} {end_ end_' : Expr}
    (h_expr : TrR R As As' O P P' expr expr') (h_start : TrR R As As' O P P' start start') (h_end_ : TrR R As As' O P P' end_ end_') :
    TrR R As As' O P P' (.SubString expr start end_) (.SubString expr' start' end_') :=
  trR_lift3 (fun _ => rcong_SubString) h_expr h_start h_end_

theorem rtcong_FPAdd {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPAdd rm lhs rhs) (.FPAdd rm' lhs' rhs') :=
  trR_lift3 (fun _ => rcong_FPAdd) h_rm h_lhs h_rhs

theorem rtcong_FPSub {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPSub rm lhs rhs) (.FPSub rm' lhs' rhs') :=
  trR_lift3 (fun _ => rcong_FPSub) h_rm h_lhs h_rhs

theorem rtcong_FPMul {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPMul rm lhs rhs) (.FPMul rm' lhs' rhs') :=
  trR_lift3 (fun _ => rcong_FPMul) h_rm h_lhs h_rhs

theorem rtcong_FPDiv {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.FPDiv rm lhs rhs) (.FPDiv rm' lhs' rhs') :=
  trR_lift3 (fun _ => rcong_FPDiv) h_rm h_lhs h_rhs

theorem rtcong_IfExpr {cond cond' : Expr} {thenn thenn' : Expr} {elze elze' : Expr}
    (h_cond : TrR R As As' O P P' cond cond') (h_thenn : TrR R As As' O P P' thenn thenn') (h_elze : TrR R As As' O P P' elze elze') :
    TrR R As As' O P P' (.IfExpr cond thenn elze) (.IfExpr cond' thenn' elze') :=
  trR_lift3 (fun _ => rcong_IfExpr) h_cond h_thenn h_elze

theorem rtcong_FPFMA {rm rm' : Expr} {e1 e1' : Expr} {e2 e2' : Expr} {e3 e3' : Expr}
    (h_rm : TrR R As As' O P P' rm rm') (h_e1 : TrR R As As' O P P' e1 e1') (h_e2 : TrR R As As' O P P' e2 e2') (h_e3 : TrR R As As' O P P' e3 e3') :
    TrR R As As' O P P' (.FPFMA rm e1 e2 e3) (.FPFMA rm' e1' e2' e3') :=
  trR_lift4 (fun _ => rcong_FPFMA) h_rm h_e1 h_e2 h_e3

theorem rtcong_Equals (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.Equals lhs rhs) (.Equals lhs' rhs') :=
  trR_lift2 (fun _ => rcong_Equals hN) h_lhs h_rhs

theorem rtcong_SetAdd (hN : RespR R O P P') {set set' : Expr} {elem elem' : Expr}
    (h_set : TrR R As As' O P P' set set') (h_elem : TrR R As As' O P P' elem elem') :
    TrR R As As' O P P' (.SetAdd set elem) (.SetAdd set' elem') :=
  trR_lift2 (fun _ => rcong_SetAdd hN) h_set h_elem

theorem rtcong_ElementOfSet (hN : RespR R O P P') {elem elem' : Expr} {set set' : Expr}
    (h_elem : TrR R As As' O P P' elem elem') (h_set : TrR R As As' O P P' set set') :
    TrR R As As' O P P' (.ElementOfSet elem set) (.ElementOfSet elem' set') :=
  trR_lift2 (fun _ => rcong_ElementOfSet hN) h_elem h_set

theorem rtcong_SubsetOf (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.SubsetOf lhs rhs) (.SubsetOf lhs' rhs') :=
  trR_lift2 (fun _ => rcong_SubsetOf hN) h_lhs h_rhs

theorem rtcong_SetIntersection (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.SetIntersection lhs rhs) (.SetIntersection lhs' rhs') :=
  trR_lift2 (fun _ => rcong_SetIntersection hN) h_lhs h_rhs

theorem rtcong_SetUnion (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.SetUnion lhs rhs) (.SetUnion lhs' rhs') :=
  trR_lift2 (fun _ => rcong_SetUnion hN) h_lhs h_rhs

theorem rtcong_SetDifference (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.SetDifference lhs rhs) (.SetDifference lhs' rhs') :=
  trR_lift2 (fun _ => rcong_SetDifference hN) h_lhs h_rhs

theorem rtcong_BagAdd (hN : RespR R O P P') {bag bag' : Expr} {elem elem' : Expr}
    (h_bag : TrR R As As' O P P' bag bag') (h_elem : TrR R As As' O P P' elem elem') :
    TrR R As As' O P P' (.BagAdd bag elem) (.BagAdd bag' elem') :=
  trR_lift2 (fun _ => rcong_BagAdd hN) h_bag h_elem

theorem rtcong_MultiplicityInBag (hN : RespR R O P P') {elem elem' : Expr} {bag bag' : Expr}
    (h_elem : TrR R As As' O P P' elem elem') (h_bag : TrR R As As' O P P' bag bag') :
    TrR R As As' O P P' (.MultiplicityInBag elem bag) (.MultiplicityInBag elem' bag') :=
  trR_lift2 (fun _ => rcong_MultiplicityInBag hN) h_elem h_bag

theorem rtcong_BagIntersection (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BagIntersection lhs rhs) (.BagIntersection lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BagIntersection hN) h_lhs h_rhs

theorem rtcong_BagUnion (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BagUnion lhs rhs) (.BagUnion lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BagUnion hN) h_lhs h_rhs

theorem rtcong_BagDifference (hN : RespR R O P P') {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : TrR R As As' O P P' lhs lhs') (h_rhs : TrR R As As' O P P' rhs rhs') :
    TrR R As As' O P P' (.BagDifference lhs rhs) (.BagDifference lhs' rhs') :=
  trR_lift2 (fun _ => rcong_BagDifference hN) h_lhs h_rhs

theorem rtcong_MapUpdated (hN : RespR R O P P') {map map' : Expr} {key key' : Expr} {value value' : Expr}
    (h_map : TrR R As As' O P P' map map') (h_key : TrR R As As' O P P' key key') (h_value : TrR R As As' O P P' value value') :
    TrR R As As' O P P' (.MapUpdated map key value) (.MapUpdated map' key' value') :=
  trR_lift3 (fun _ => rcong_MapUpdated hN) h_map h_key h_value

theorem rtcong_MapApply (hN : RespR R O P P') {map map' : Expr} {key key' : Expr}
    (h_map : TrR R As As' O P P' map map') (h_key : TrR R As As' O P P' key key') :
    TrR R As As' O P P' (.MapApply map key) (.MapApply map' key') :=
  trR_lift2 (fun _ => rcong_MapApply hN) h_map h_key

theorem rtcong_MapMerge (hN : RespR R O P P') {mask mask' : Expr} {map1 map1' : Expr} {map2 map2' : Expr}
    (h_mask : TrR R As As' O P P' mask mask') (h_map1 : TrR R As As' O P P' map1 map1') (h_map2 : TrR R As As' O P P' map2 map2') :
    TrR R As As' O P P' (.MapMerge mask map1 map2) (.MapMerge mask' map1' map2') :=
  trR_lift3 (fun _ => rcong_MapMerge hN) h_mask h_map1 h_map2
end

end Inox.InputNorm
