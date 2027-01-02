/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormTr
public import Inox.InputEval
public import Inox.InputReadFree
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormOps
import all Inox.InputNormCtrl
import all Inox.InputNormCalls
import all Inox.InputNormData
import all Inox.InputNormTr
import all Inox.InputEval
import all Inox.InputPrint
import all Inox.InputReadFree

@[expose] public section

/-!
# The read-back form of an expression, up to the rewriting of the bodies of its lambdas

`Inox.InputEval` shows that the read-back form of an expression has its value where the body of
each lambda and each proposition in value position read back as themselves, since the values hold
them. Here they may read back otherwise: the read-back form is a translation (`Tr`) of the
expression, whose values are the expression's values with every expression that they hold read
back (`normV (readBack N c)`), in the read-back program (`normP (readBack N c) P`). The conditions
(`EvalOk3`) are those of `EvalOk` with, in place of the reading back of a body as itself, that its
bags of one pair have the type that the reader gives them (`BagTysOk`), so that its read-back form
has its free variables (`fv_readBack`), and, for a proposition in value position, that its
read-back form is a proposition too; the conditions on the values of operands are on
their read-back forms in the read-back program.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputPrint Inox.InputEval

/-! ## Lists of translations -/

inductive Trs (R : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : Trs R [] []
  | cons {e e' : Expr} {es es' : List Expr} : R e e' → Trs R es es' → Trs R (e :: es) (e' :: es')

inductive TrPairs (R : Expr → Expr → Prop) : List ExprPair → List ExprPair → Prop where
  | nil : TrPairs R [] []
  | cons {a a' b b' : Expr} {ps ps' : List ExprPair} : R a a' → R b b' → TrPairs R ps ps' →
      TrPairs R (.ExprPair a b :: ps) (.ExprPair a' b' :: ps')

theorem trs_length {R : Expr → Expr → Prop} {es es' : List Expr} (h : Trs R es es') :
    es.length = es'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem trs_zip {R : Expr → Expr → Prop} {es es' : List Expr} (h : Trs R es es') :
    ∀ p ∈ es.zip es', R p.1 p.2 := by
  induction h with
  | nil => intro p hp; simp at hp
  | cons he _ ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact he
    · exact ih p hp

/-- The keys and the values of pairs, in order. -/
def flat : List ExprPair → List Expr
  | [] => []
  | .ExprPair a b :: ps => a :: b :: flat ps

/-- The pairs of keys and values that `flat` lists. -/
def unflat : List Expr → List ExprPair
  | a :: b :: es => .ExprPair a b :: unflat es
  | _ => []

theorem unflat_flat : ∀ ps : List ExprPair, unflat (flat ps) = ps
  | [] => rfl
  | .ExprPair _ _ :: ps => by simp only [flat, unflat, unflat_flat ps]

theorem trs_flat {R : Expr → Expr → Prop} {ps ps' : List ExprPair} (h : TrPairs R ps ps') :
    Trs R (flat ps) (flat ps') := by
  induction h with
  | nil => exact .nil
  | cons ha hb _ ih => exact .cons ha (.cons hb ih)

theorem pairs_of_flat {R S : Expr → Expr → Prop} {ps ps' : List ExprPair} (h : TrPairs R ps ps')
    (hs : List.Forall₂ S (flat ps) (flat ps')) : TrPairs S ps ps' := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ ih =>
    simp only [flat] at hs
    cases hs with
    | cons h1 hs => cases hs with
      | cons h2 hs => exact .cons h1 h2 (ih hs)

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}

theorem simPairs_of {fuel : Int} {ps ps' : List ExprPair}
    (h : TrPairs (SimAt f Good As As' O P fuel) ps ps') : SimPairs f Good As As' O P fuel ps ps' := by
  induction h with
  | nil => trivial
  | cons ha hb _ ih => exact ⟨ha, hb, ih⟩

/-! ## The congruences of translations -/

theorem tr_of_sim {a a' : Expr} (h : ∀ fuel, SimAt f Good As As' O P fuel a a') :
    Tr f Good As As' O P a a' :=
  Tr.lift (as := []) (as' := []) (fun _ => a) (fun _ => a') (fun fuel _ => h fuel) rfl
    (by intro p hp; simp at hp)

theorem tr_liftL {C C' : List Expr → Expr}
    (hC : ∀ fuel {as as' : List Expr}, List.Forall₂ (SimAt f Good As As' O P fuel) as as' →
      SimAt f Good As As' O P fuel (C as) (C' as'))
    {as as' : List Expr} (h : Trs (Tr f Good As As' O P) as as') :
    Tr f Good As As' O P (C as) (C' as') :=
  Tr.lift C C' (fun fuel hs => hC fuel hs) (trs_length h) (trs_zip h)

theorem tr_lift1 {C C' : Expr → Expr}
    (hC : ∀ fuel {a a' : Expr}, SimAt f Good As As' O P fuel a a' →
      SimAt f Good As As' O P fuel (C a) (C' a'))
    {a a' : Expr} (h : Tr f Good As As' O P a a') : Tr f Good As As' O P (C a) (C' a') :=
  tr_liftL (C := fun l => C (l.getD 0 .Error)) (C' := fun l => C' (l.getD 0 .Error))
    (fun fuel {as as'} hs => by
      cases hs with
      | nil => exact hC fuel (scong_Error)
      | cons h1 _ => exact hC fuel h1)
    (.cons h .nil)

theorem tr_lift2 {C C' : Expr → Expr → Expr}
    (hC : ∀ fuel {a a' b b' : Expr}, SimAt f Good As As' O P fuel a a' →
      SimAt f Good As As' O P fuel b b' → SimAt f Good As As' O P fuel (C a b) (C' a' b'))
    {a a' b b' : Expr} (ha : Tr f Good As As' O P a a') (hb : Tr f Good As As' O P b b') :
    Tr f Good As As' O P (C a b) (C' a' b') := by
  have := Tr.lift (as := [a, b]) (as' := [a', b'])
    (fun l => C (l.getD 0 .Error) (l.getD 1 .Error)) (fun l => C' (l.getD 0 .Error) (l.getD 1 .Error))
    (fun fuel hs => by
      cases hs with
      | cons h1 hs => cases hs with
        | cons h2 _ => exact hC fuel h1 h2)
    rfl (trs_zip (.cons ha (.cons hb .nil)))
  exact this

theorem tr_lift3 {C C' : Expr → Expr → Expr → Expr}
    (hC : ∀ fuel {a a' b b' c c' : Expr}, SimAt f Good As As' O P fuel a a' →
      SimAt f Good As As' O P fuel b b' → SimAt f Good As As' O P fuel c c' →
      SimAt f Good As As' O P fuel (C a b c) (C' a' b' c'))
    {a a' b b' c c' : Expr} (ha : Tr f Good As As' O P a a') (hb : Tr f Good As As' O P b b')
    (hc : Tr f Good As As' O P c c') :
    Tr f Good As As' O P (C a b c) (C' a' b' c') := by
  have := Tr.lift (as := [a, b, c]) (as' := [a', b', c'])
    (fun l => C (l.getD 0 .Error) (l.getD 1 .Error) (l.getD 2 .Error))
    (fun l => C' (l.getD 0 .Error) (l.getD 1 .Error) (l.getD 2 .Error))
    (fun fuel hs => by
      cases hs with
      | cons h1 hs => cases hs with
        | cons h2 hs => cases hs with
          | cons h3 _ => exact hC fuel h1 h2 h3)
    rfl (trs_zip (.cons ha (.cons hb (.cons hc .nil))))
  exact this

theorem tr_lift4 {C C' : Expr → Expr → Expr → Expr → Expr}
    (hC : ∀ fuel {a a' b b' c c' d d' : Expr}, SimAt f Good As As' O P fuel a a' →
      SimAt f Good As As' O P fuel b b' → SimAt f Good As As' O P fuel c c' →
      SimAt f Good As As' O P fuel d d' → SimAt f Good As As' O P fuel (C a b c d) (C' a' b' c' d'))
    {a a' b b' c c' d d' : Expr} (ha : Tr f Good As As' O P a a') (hb : Tr f Good As As' O P b b')
    (hc : Tr f Good As As' O P c c') (hd : Tr f Good As As' O P d d') :
    Tr f Good As As' O P (C a b c d) (C' a' b' c' d') := by
  have := Tr.lift (as := [a, b, c, d]) (as' := [a', b', c', d'])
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
macro "tr_lit" : tactic => `(tactic| first
  | exact tr_of_sim fun _ => scong_Variable _
  | exact tr_of_sim fun _ => scong_Error
  | exact tr_of_sim fun _ => scong_CharLiteral
  | exact tr_of_sim fun _ => scong_BVLiteral
  | exact tr_of_sim fun _ => scong_IntegerLiteral
  | exact tr_of_sim fun _ => scong_FractionLiteral
  | exact tr_of_sim fun _ => scong_FPLiteral
  | exact tr_of_sim fun _ => scong_BooleanLiteral
  | exact tr_of_sim fun _ => scong_StringLiteral
  | exact tr_of_sim fun _ => scong_UnitLiteral
  | exact tr_of_sim fun _ => scong_RoundNearestTiesToEven
  | exact tr_of_sim fun _ => scong_RoundNearestTiesToAway
  | exact tr_of_sim fun _ => scong_RoundTowardPositive
  | exact tr_of_sim fun _ => scong_RoundTowardNegative
  | exact tr_of_sim fun _ => scong_RoundTowardZero)

theorem tcong_And {es es' : List Expr} (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.And es) (.And es') :=
  tr_liftL (C := .And) (C' := .And) (fun _ {_ _} hs => scong_And hs) h

theorem tcong_Or {es es' : List Expr} (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.Or es) (.Or es') :=
  tr_liftL (C := .Or) (C' := .Or) (fun _ {_ _} hs => scong_Or hs) h

theorem tcong_Tuple {es es' : List Expr} (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.Tuple es) (.Tuple es') :=
  tr_liftL (C := .Tuple) (C' := .Tuple) (fun _ {_ _} hs => scong_Tuple (sims_of_forall2 hs)) h

theorem tcong_FiniteSet (hN : NormResp f O P) {t : Ty} {es es' : List Expr}
    (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.FiniteSet es t) (.FiniteSet es' t) :=
  tr_liftL (C := (.FiniteSet · t)) (C' := (.FiniteSet · t))
    (fun _ {_ _} hs => scong_FiniteSet hN t (sims_of_forall2 hs)) h

theorem tcong_ADT {k : Id} {tps : List Ty} {es es' : List Expr}
    (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.ADT k tps es) (.ADT k tps es') :=
  Tr.adt k tps (trs_length h) (trs_zip h)

theorem tcong_FunctionInvocation {g : Id} {tps : List Ty} {es es' : List Expr}
    (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.FunctionInvocation g tps es) (.FunctionInvocation g tps es') :=
  Tr.call g tps (trs_length h) (trs_zip h)

theorem tcong_UninterpretedCall {g : Id} {tps : List Ty} {es es' : List Expr}
    (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.UninterpretedCall g tps es) (.UninterpretedCall g tps es') :=
  Tr.ucall g tps (trs_length h) (trs_zip h)

theorem tcong_Application {g g' : Expr} {es es' : List Expr} (hg : Tr f Good As As' O P g g')
    (h : Trs (Tr f Good As As' O P) es es') :
    Tr f Good As As' O P (.Application g es) (.Application g' es') :=
  Tr.app hg (trs_length h) (trs_zip h)

theorem tcong_FiniteBag (hN : NormResp f O P) {t : Ty} {ps ps' : List ExprPair}
    (h : TrPairs (Tr f Good As As' O P) ps ps') :
    Tr f Good As As' O P (.FiniteBag ps t) (.FiniteBag ps' t) := by
  have := Tr.lift (as := flat ps) (as' := flat ps') (fun l => .FiniteBag (unflat l) t)
    (fun l => .FiniteBag (unflat l) t)
    (fun fuel hs => by
      simp only [unflat_flat]
      exact scong_FiniteBag hN t (simPairs_of (pairs_of_flat h hs)))
    (trs_length (trs_flat h)) (trs_zip (trs_flat h))
  simpa only [unflat_flat] using this

theorem tcong_FiniteMap (hN : NormResp f O P) {kt vt : Ty} {ps ps' : List ExprPair} {d d' : Expr}
    (h : TrPairs (Tr f Good As As' O P) ps ps') (hd : Tr f Good As As' O P d d') :
    Tr f Good As As' O P (.FiniteMap ps d kt vt) (.FiniteMap ps' d' kt vt) := by
  have := Tr.lift (as := d :: flat ps) (as' := d' :: flat ps')
    (fun l => .FiniteMap (unflat l.tail) (l.headD .Error) kt vt)
    (fun l => .FiniteMap (unflat l.tail) (l.headD .Error) kt vt)
    (fun fuel hs => by
      cases hs with
      | cons h1 hs =>
        simp only [List.tail_cons, List.headD_cons, unflat_flat]
        exact scong_FiniteMap hN kt vt (simPairs_of (pairs_of_flat h hs)) h1)
    (by simp only [List.length_cons, trs_length (trs_flat h)]) (trs_zip (.cons hd (trs_flat h)))
  simpa only [List.tail_cons, List.headD_cons, unflat_flat] using this

/-- Where the source's assumptions hold `p`, the target's hold `p'` in the rewritten
environment. -/
def AsHoldsAll (f : Expr → Expr) (As As' : Asm) (p p' : Expr) : Prop :=
  ∀ env, As.as env p = some true → As'.as (normEnv f env) p' = some true

/-- Where the source's assumptions give a quantifier a truth, the target's give its translation the
same truth in the rewritten environment. -/
def AsFaAll (f : Expr → Expr) (As As' : Asm) (ps : List Param) (b b' : Expr) : Prop :=
  ∀ env r, As env ps b = some r → As' (normEnv f env) ps b' = some r

theorem tcong_PropAssume {p p' a a' : Expr} (hp : AsHoldsAll f As As' p p')
    (h : Tr f Good As As' O P a a') :
    Tr f Good As As' O P (.PropAssume p a) (.PropAssume p' a') :=
  tr_lift1 (C := (.PropAssume p ·)) (C' := (.PropAssume p' ·))
    (fun _ {_ _} h => scong_PropAssume (fun env _ e => hp env e) h) h

theorem tcong_IsConstructor {id : Id} {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.IsConstructor expr id) (.IsConstructor expr' id) :=
  tr_lift1 (fun _ => scong_IsConstructor) h_expr

theorem tcong_Not {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.Not expr) (.Not expr') :=
  tr_lift1 (fun _ => scong_Not) h_expr

theorem tcong_StringLength {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.StringLength expr) (.StringLength expr') :=
  tr_lift1 (fun _ => scong_StringLength) h_expr

theorem tcong_UMinus {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.UMinus expr) (.UMinus expr') :=
  tr_lift1 (fun _ => scong_UMinus) h_expr

theorem tcong_BVNot {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.BVNot expr) (.BVNot expr') :=
  tr_lift1 (fun _ => scong_BVNot) h_expr

theorem tcong_BVNarrowingCast {width : Int} {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.BVNarrowingCast expr width) (.BVNarrowingCast expr' width) :=
  tr_lift1 (fun _ => scong_BVNarrowingCast) h_expr

theorem tcong_BVWideningCast {width : Int} {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.BVWideningCast expr width) (.BVWideningCast expr' width) :=
  tr_lift1 (fun _ => scong_BVWideningCast) h_expr

theorem tcong_BVUnsignedToSigned {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.BVUnsignedToSigned expr) (.BVUnsignedToSigned expr') :=
  tr_lift1 (fun _ => scong_BVUnsignedToSigned) h_expr

theorem tcong_BVSignedToUnsigned {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.BVSignedToUnsigned expr) (.BVSignedToUnsigned expr') :=
  tr_lift1 (fun _ => scong_BVSignedToUnsigned) h_expr

theorem tcong_BVToInt {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.BVToInt expr) (.BVToInt expr') :=
  tr_lift1 (fun _ => scong_BVToInt) h_expr

theorem tcong_IntToBV {width : Int} {signed : Bool} {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.IntToBV width signed expr) (.IntToBV width signed expr') :=
  tr_lift1 (fun _ => scong_IntToBV) h_expr

theorem tcong_FPUMinus {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPUMinus expr) (.FPUMinus expr') :=
  tr_lift1 (fun _ => scong_FPUMinus) h_expr

theorem tcong_FPAbs {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPAbs expr) (.FPAbs expr') :=
  tr_lift1 (fun _ => scong_FPAbs) h_expr

theorem tcong_FPFromBinary {exponent : Int} {significand : Int} {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPFromBinary exponent significand expr) (.FPFromBinary exponent significand expr') :=
  tr_lift1 (fun _ => scong_FPFromBinary) h_expr

theorem tcong_FPToReal {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPToReal expr) (.FPToReal expr') :=
  tr_lift1 (fun _ => scong_FPToReal) h_expr

theorem tcong_FPIsZero {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPIsZero expr) (.FPIsZero expr') :=
  tr_lift1 (fun _ => scong_FPIsZero) h_expr

theorem tcong_FPIsInfinite {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPIsInfinite expr) (.FPIsInfinite expr') :=
  tr_lift1 (fun _ => scong_FPIsInfinite) h_expr

theorem tcong_FPIsNaN {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPIsNaN expr) (.FPIsNaN expr') :=
  tr_lift1 (fun _ => scong_FPIsNaN) h_expr

theorem tcong_FPIsNegative {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPIsNegative expr) (.FPIsNegative expr') :=
  tr_lift1 (fun _ => scong_FPIsNegative) h_expr

theorem tcong_FPIsPositive {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPIsPositive expr) (.FPIsPositive expr') :=
  tr_lift1 (fun _ => scong_FPIsPositive) h_expr

theorem tcong_FPIsNormal {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPIsNormal expr) (.FPIsNormal expr') :=
  tr_lift1 (fun _ => scong_FPIsNormal) h_expr

theorem tcong_FPIsSubnormal {expr expr' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPIsSubnormal expr) (.FPIsSubnormal expr') :=
  tr_lift1 (fun _ => scong_FPIsSubnormal) h_expr

theorem tcong_ADTSelector {selector : Id} {adt adt' : Expr}
    (h_adt : Tr f Good As As' O P adt adt') :
    Tr f Good As As' O P (.ADTSelector adt selector) (.ADTSelector adt' selector) :=
  tr_lift1 (fun _ => scong_ADTSelector selector) h_adt

theorem tcong_TupleSelect {index : Int} {tuple tuple' : Expr}
    (h_tuple : Tr f Good As As' O P tuple tuple') :
    Tr f Good As As' O P (.TupleSelect tuple index) (.TupleSelect tuple' index) :=
  tr_lift1 (fun _ => scong_TupleSelect index) h_tuple

theorem tcong_StringConcat {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.StringConcat lhs rhs) (.StringConcat lhs' rhs') :=
  tr_lift2 (fun _ => scong_StringConcat) h_lhs h_rhs

theorem tcong_Plus {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Plus lhs rhs) (.Plus lhs' rhs') :=
  tr_lift2 (fun _ => scong_Plus) h_lhs h_rhs

theorem tcong_Minus {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Minus lhs rhs) (.Minus lhs' rhs') :=
  tr_lift2 (fun _ => scong_Minus) h_lhs h_rhs

theorem tcong_Times {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Times lhs rhs) (.Times lhs' rhs') :=
  tr_lift2 (fun _ => scong_Times) h_lhs h_rhs

theorem tcong_Division {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Division lhs rhs) (.Division lhs' rhs') :=
  tr_lift2 (fun _ => scong_Division) h_lhs h_rhs

theorem tcong_Remainder {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Remainder lhs rhs) (.Remainder lhs' rhs') :=
  tr_lift2 (fun _ => scong_Remainder) h_lhs h_rhs

theorem tcong_Modulo {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Modulo lhs rhs) (.Modulo lhs' rhs') :=
  tr_lift2 (fun _ => scong_Modulo) h_lhs h_rhs

theorem tcong_LessThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.LessThan lhs rhs) (.LessThan lhs' rhs') :=
  tr_lift2 (fun _ => scong_LessThan) h_lhs h_rhs

theorem tcong_GreaterThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.GreaterThan lhs rhs) (.GreaterThan lhs' rhs') :=
  tr_lift2 (fun _ => scong_GreaterThan) h_lhs h_rhs

theorem tcong_LessEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.LessEquals lhs rhs) (.LessEquals lhs' rhs') :=
  tr_lift2 (fun _ => scong_LessEquals) h_lhs h_rhs

theorem tcong_GreaterEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.GreaterEquals lhs rhs) (.GreaterEquals lhs' rhs') :=
  tr_lift2 (fun _ => scong_GreaterEquals) h_lhs h_rhs

theorem tcong_BVAnd {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BVAnd lhs rhs) (.BVAnd lhs' rhs') :=
  tr_lift2 (fun _ => scong_BVAnd) h_lhs h_rhs

theorem tcong_BVOr {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BVOr lhs rhs) (.BVOr lhs' rhs') :=
  tr_lift2 (fun _ => scong_BVOr) h_lhs h_rhs

theorem tcong_BVXor {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BVXor lhs rhs) (.BVXor lhs' rhs') :=
  tr_lift2 (fun _ => scong_BVXor) h_lhs h_rhs

theorem tcong_BVShiftLeft {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BVShiftLeft lhs rhs) (.BVShiftLeft lhs' rhs') :=
  tr_lift2 (fun _ => scong_BVShiftLeft) h_lhs h_rhs

theorem tcong_BVAShiftRight {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BVAShiftRight lhs rhs) (.BVAShiftRight lhs' rhs') :=
  tr_lift2 (fun _ => scong_BVAShiftRight) h_lhs h_rhs

theorem tcong_BVLShiftRight {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BVLShiftRight lhs rhs) (.BVLShiftRight lhs' rhs') :=
  tr_lift2 (fun _ => scong_BVLShiftRight) h_lhs h_rhs

theorem tcong_FPEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPEquals lhs rhs) (.FPEquals lhs' rhs') :=
  tr_lift2 (fun _ => scong_FPEquals) h_lhs h_rhs

theorem tcong_FPMax {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPMax lhs rhs) (.FPMax lhs' rhs') :=
  tr_lift2 (fun _ => scong_FPMax) h_lhs h_rhs

theorem tcong_FPMin {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPMin lhs rhs) (.FPMin lhs' rhs') :=
  tr_lift2 (fun _ => scong_FPMin) h_lhs h_rhs

theorem tcong_FPRound {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPRound rm expr) (.FPRound rm' expr') :=
  tr_lift2 (fun _ => scong_FPRound) h_rm h_expr

theorem tcong_Sqrt {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.Sqrt rm expr) (.Sqrt rm' expr') :=
  tr_lift2 (fun _ => scong_Sqrt) h_rm h_expr

theorem tcong_FPCast {exponent : Int} {significand : Int} {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPCast exponent significand rm expr) (.FPCast exponent significand rm' expr') :=
  tr_lift2 (fun _ => scong_FPCast) h_rm h_expr

theorem tcong_FPToBV {width : Int} {signed : Bool} {rm rm' : Expr} {expr expr' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_expr : Tr f Good As As' O P expr expr') :
    Tr f Good As As' O P (.FPToBV width signed rm expr) (.FPToBV width signed rm' expr') :=
  tr_lift2 (fun _ => scong_FPToBV) h_rm h_expr

theorem tcong_FPLessThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPLessThan lhs rhs) (.FPLessThan lhs' rhs') :=
  tr_lift2 (fun _ => scong_FPLessThan) h_lhs h_rhs

theorem tcong_FPGreaterThan {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPGreaterThan lhs rhs) (.FPGreaterThan lhs' rhs') :=
  tr_lift2 (fun _ => scong_FPGreaterThan) h_lhs h_rhs

theorem tcong_FPLessEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPLessEquals lhs rhs) (.FPLessEquals lhs' rhs') :=
  tr_lift2 (fun _ => scong_FPLessEquals) h_lhs h_rhs

theorem tcong_FPGreaterEquals {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPGreaterEquals lhs rhs) (.FPGreaterEquals lhs' rhs') :=
  tr_lift2 (fun _ => scong_FPGreaterEquals) h_lhs h_rhs

theorem tcong_Assume {pred pred' : Expr} {body body' : Expr}
    (h_pred : Tr f Good As As' O P pred pred') (h_body : Tr f Good As As' O P body body') :
    Tr f Good As As' O P (.Assume pred body) (.Assume pred' body') :=
  tr_lift2 (fun _ => scong_Assume) h_pred h_body

theorem tcong_Implies {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Implies lhs rhs) (.Implies lhs' rhs') :=
  tr_lift2 (fun _ => scong_Implies) h_lhs h_rhs

theorem tcong_Let {id : Id} {value value' : Expr} {body body' : Expr}
    (h_value : Tr f Good As As' O P value value') (h_body : Tr f Good As As' O P body body') :
    Tr f Good As As' O P (.Let id value body) (.Let id value' body') :=
  tr_lift2 (fun _ => scong_Let id) h_value h_body

theorem tcong_SubString {expr expr' : Expr} {start start' : Expr} {end_ end_' : Expr}
    (h_expr : Tr f Good As As' O P expr expr') (h_start : Tr f Good As As' O P start start') (h_end_ : Tr f Good As As' O P end_ end_') :
    Tr f Good As As' O P (.SubString expr start end_) (.SubString expr' start' end_') :=
  tr_lift3 (fun _ => scong_SubString) h_expr h_start h_end_

theorem tcong_FPAdd {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPAdd rm lhs rhs) (.FPAdd rm' lhs' rhs') :=
  tr_lift3 (fun _ => scong_FPAdd) h_rm h_lhs h_rhs

theorem tcong_FPSub {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPSub rm lhs rhs) (.FPSub rm' lhs' rhs') :=
  tr_lift3 (fun _ => scong_FPSub) h_rm h_lhs h_rhs

theorem tcong_FPMul {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPMul rm lhs rhs) (.FPMul rm' lhs' rhs') :=
  tr_lift3 (fun _ => scong_FPMul) h_rm h_lhs h_rhs

theorem tcong_FPDiv {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.FPDiv rm lhs rhs) (.FPDiv rm' lhs' rhs') :=
  tr_lift3 (fun _ => scong_FPDiv) h_rm h_lhs h_rhs

theorem tcong_IfExpr {cond cond' : Expr} {thenn thenn' : Expr} {elze elze' : Expr}
    (h_cond : Tr f Good As As' O P cond cond') (h_thenn : Tr f Good As As' O P thenn thenn') (h_elze : Tr f Good As As' O P elze elze') :
    Tr f Good As As' O P (.IfExpr cond thenn elze) (.IfExpr cond' thenn' elze') :=
  tr_lift3 (fun _ => scong_IfExpr) h_cond h_thenn h_elze

theorem tcong_FPFMA {rm rm' : Expr} {e1 e1' : Expr} {e2 e2' : Expr} {e3 e3' : Expr}
    (h_rm : Tr f Good As As' O P rm rm') (h_e1 : Tr f Good As As' O P e1 e1') (h_e2 : Tr f Good As As' O P e2 e2') (h_e3 : Tr f Good As As' O P e3 e3') :
    Tr f Good As As' O P (.FPFMA rm e1 e2 e3) (.FPFMA rm' e1' e2' e3') :=
  tr_lift4 (fun _ => scong_FPFMA) h_rm h_e1 h_e2 h_e3

theorem tcong_Equals (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.Equals lhs rhs) (.Equals lhs' rhs') :=
  tr_lift2 (fun _ => scong_Equals hN) h_lhs h_rhs

theorem tcong_SetAdd (hN : NormResp f O P) {set set' : Expr} {elem elem' : Expr}
    (h_set : Tr f Good As As' O P set set') (h_elem : Tr f Good As As' O P elem elem') :
    Tr f Good As As' O P (.SetAdd set elem) (.SetAdd set' elem') :=
  tr_lift2 (fun _ => scong_SetAdd hN) h_set h_elem

theorem tcong_ElementOfSet (hN : NormResp f O P) {elem elem' : Expr} {set set' : Expr}
    (h_elem : Tr f Good As As' O P elem elem') (h_set : Tr f Good As As' O P set set') :
    Tr f Good As As' O P (.ElementOfSet elem set) (.ElementOfSet elem' set') :=
  tr_lift2 (fun _ => scong_ElementOfSet hN) h_elem h_set

theorem tcong_SubsetOf (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.SubsetOf lhs rhs) (.SubsetOf lhs' rhs') :=
  tr_lift2 (fun _ => scong_SubsetOf hN) h_lhs h_rhs

theorem tcong_SetIntersection (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.SetIntersection lhs rhs) (.SetIntersection lhs' rhs') :=
  tr_lift2 (fun _ => scong_SetIntersection hN) h_lhs h_rhs

theorem tcong_SetUnion (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.SetUnion lhs rhs) (.SetUnion lhs' rhs') :=
  tr_lift2 (fun _ => scong_SetUnion hN) h_lhs h_rhs

theorem tcong_SetDifference (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.SetDifference lhs rhs) (.SetDifference lhs' rhs') :=
  tr_lift2 (fun _ => scong_SetDifference hN) h_lhs h_rhs

theorem tcong_BagAdd (hN : NormResp f O P) {bag bag' : Expr} {elem elem' : Expr}
    (h_bag : Tr f Good As As' O P bag bag') (h_elem : Tr f Good As As' O P elem elem') :
    Tr f Good As As' O P (.BagAdd bag elem) (.BagAdd bag' elem') :=
  tr_lift2 (fun _ => scong_BagAdd hN) h_bag h_elem

theorem tcong_MultiplicityInBag (hN : NormResp f O P) {elem elem' : Expr} {bag bag' : Expr}
    (h_elem : Tr f Good As As' O P elem elem') (h_bag : Tr f Good As As' O P bag bag') :
    Tr f Good As As' O P (.MultiplicityInBag elem bag) (.MultiplicityInBag elem' bag') :=
  tr_lift2 (fun _ => scong_MultiplicityInBag hN) h_elem h_bag

theorem tcong_BagIntersection (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BagIntersection lhs rhs) (.BagIntersection lhs' rhs') :=
  tr_lift2 (fun _ => scong_BagIntersection hN) h_lhs h_rhs

theorem tcong_BagUnion (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BagUnion lhs rhs) (.BagUnion lhs' rhs') :=
  tr_lift2 (fun _ => scong_BagUnion hN) h_lhs h_rhs

theorem tcong_BagDifference (hN : NormResp f O P) {lhs lhs' : Expr} {rhs rhs' : Expr}
    (h_lhs : Tr f Good As As' O P lhs lhs') (h_rhs : Tr f Good As As' O P rhs rhs') :
    Tr f Good As As' O P (.BagDifference lhs rhs) (.BagDifference lhs' rhs') :=
  tr_lift2 (fun _ => scong_BagDifference hN) h_lhs h_rhs

theorem tcong_MapUpdated (hN : NormResp f O P) {map map' : Expr} {key key' : Expr} {value value' : Expr}
    (h_map : Tr f Good As As' O P map map') (h_key : Tr f Good As As' O P key key') (h_value : Tr f Good As As' O P value value') :
    Tr f Good As As' O P (.MapUpdated map key value) (.MapUpdated map' key' value') :=
  tr_lift3 (fun _ => scong_MapUpdated hN) h_map h_key h_value

theorem tcong_MapApply (hN : NormResp f O P) (hM : MapGetIn O) {map map' : Expr} {key key' : Expr}
    (h_map : Tr f Good As As' O P map map') (h_key : Tr f Good As As' O P key key') :
    Tr f Good As As' O P (.MapApply map key) (.MapApply map' key') :=
  tr_lift2 (fun _ => scong_MapApply hN hM) h_map h_key

theorem tcong_MapMerge (hN : NormResp f O P) (hM : MapGetIn O) {mask mask' : Expr} {map1 map1' : Expr} {map2 map2' : Expr}
    (h_mask : Tr f Good As As' O P mask mask') (h_map1 : Tr f Good As As' O P map1 map1') (h_map2 : Tr f Good As As' O P map2 map2') :
    Tr f Good As As' O P (.MapMerge mask map1 map2) (.MapMerge mask' map1' map2') :=
  tr_lift3 (fun _ => scong_MapMerge hN hM) h_mask h_map1 h_map2
end

/-! ## The conditions and the theorem -/

theorem refs_refl {As : Asm} {O : Oracle} {P : Program} : ∀ {es : List Expr}, Refs As O P es es
  | [] => .nil
  | _ :: _ => .cons ref_refl refs_refl

theorem refPairs_refl {As : Asm} {O : Oracle} {P : Program} :
    ∀ {ps : List ExprPair}, RefPairs As O P ps ps
  | [] => .nil
  | .ExprPair _ _ :: _ => .cons ref_refl ref_refl refPairs_refl

section
variable (As As' : Asm) (O : Oracle) (P : Program)

mutual
/-- The conditions under which the read-back form of an expression is simulated by it, up to the
rewriting of the expressions that values hold by `readBack`. -/
def EvalOk3 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : Expr → Prop
  -- the reader reads the condition as a Boolean, not as a proposition
  | .Assume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .Assume (readBack N c p) (readBack N c b) ∧ EvalOk3 N c p ∧ EvalOk3 N c b
  | .Variable _ => True
  | .Let _ value body => EvalOk3 N c value ∧ EvalOk3 N c body
  | .Application f as => EvalOk3 N c f ∧ EvalOks3 N c as
  -- the body of a lambda, which its value holds, has bags of one pair of the context's type
  | .Lambda _ b => EvalOk3 N c b ∧ BagTysOk N c b
  -- a quantifier in value position, which a value holds: its body has bags of one pair of the
  -- context's type, and its truth is the same on the read-back side
  | .Forall ps b => BagTysOk N c b ∧ AsFaAll (readBack N c) As As' ps b (readBack N c b)
  | .UninterpretedCall _ _ as => EvalOks3 N c as
  | .Error => True
  | .FunctionInvocation _ _ as => EvalOks3 N c as
  -- the reader reads the condition as a Boolean, not as a proposition
  | .IfExpr i a b => NoChain N (.IfExpr i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .IfExpr (readBack N c i) (readBack N c a) (readBack N c b) ∧
      EvalOk3 N c i ∧ EvalOk3 N c a ∧ EvalOk3 N c b
  | .CharLiteral _ => True
  | .BVLiteral _ _ _ => True
  | .IntegerLiteral _ => True
  | .FractionLiteral _ _ => True
  | .FPLiteral _ _ _ => True
  | .BooleanLiteral _ => True
  | .StringLiteral _ => True
  | .UnitLiteral => True
  | .RoundNearestTiesToEven => True
  | .RoundNearestTiesToAway => True
  | .RoundTowardPositive => True
  | .RoundTowardNegative => True
  | .RoundTowardZero => True
  | .ADT _ _ as => EvalOks3 N c as
  | .IsConstructor expr _ => EvalOk3 N c expr
  | .ADTSelector adt _ => EvalOk3 N c adt
  -- the reader reads the operands as Booleans or other values, not as propositions
  | .Equals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk3 N c a ∧ EvalOk3 N c b
  | .And es => Inox.Input.mkAnd (readBacks N c es) = .And (readBacks N c es) ∧ EvalOks3 N c es
  | .Or es => Inox.Input.mkOr (readBacks N c es) = .Or (readBacks N c es) ∧ EvalOks3 N c es
  | .Implies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .Implies (readBack N c a) (readBack N c b) ∧ EvalOk3 N c a ∧ EvalOk3 N c b
  | .Not a => Inox.Input.mkNot (readBack N c a) = .Not (readBack N c a) ∧ EvalOk3 N c a
  | .StringConcat lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SubString expr start end_ => EvalOk3 N c expr ∧ EvalOk3 N c start ∧ EvalOk3 N c end_
  | .StringLength expr => EvalOk3 N c expr
  | .Plus a b => EvalOk3 N c a ∧ EvalOk3 N c b
  | .Minus lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .UMinus expr => EvalOk3 N c expr
  | .Times a b => EvalOk3 N c a ∧ EvalOk3 N c b
  | .Division lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  -- the remainder of integers, which the reader reads as their modulo, is their modulo
  | .Remainder a b => EvalOk3 N c a ∧ EvalOk3 N c b ∧
      (N.ty a = .IntegerType → RemIsMod As' O (normP (readBack N c) P) (readBack N c a) (readBack N c b))
  -- the modulo of unsigned bit-vectors, which the reader reads as their remainder, is their
  -- remainder
  | .Modulo a b => EvalOk3 N c a ∧ EvalOk3 N c b ∧
      (∀ w, N.ty a = .BVType false w → RemIsMod As' O (normP (readBack N c) P) (readBack N c a) (readBack N c b))
  | .LessThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .GreaterThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .LessEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .GreaterEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVNot expr => EvalOk3 N c expr
  | .BVAnd lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVOr lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVXor lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVShiftLeft lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVAShiftRight lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVLShiftRight lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVNarrowingCast expr _ => EvalOk3 N c expr
  | .BVWideningCast expr _ => EvalOk3 N c expr
  | .BVUnsignedToSigned expr => EvalOk3 N c expr
  | .BVSignedToUnsigned expr => EvalOk3 N c expr
  | .BVToInt expr => EvalOk3 N c expr
  | .IntToBV _ _ a => EvalOk3 N c a
  | .FPEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPAdd rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPSub rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPUMinus expr => EvalOk3 N c expr
  | .FPFMA rm e1 e2 e3 => EvalOk3 N c rm ∧ EvalOk3 N c e1 ∧ EvalOk3 N c e2 ∧ EvalOk3 N c e3
  | .FPMul rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPDiv rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPAbs expr => EvalOk3 N c expr
  | .FPMax lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPMin lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPRound rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .Sqrt rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .FPCast _ _ rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .FPFromBinary _ _ expr => EvalOk3 N c expr
  | .FPToBV _ _ rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .FPToReal expr => EvalOk3 N c expr
  | .FPLessThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPGreaterThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPLessEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPGreaterEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPIsZero expr => EvalOk3 N c expr
  | .FPIsInfinite expr => EvalOk3 N c expr
  | .FPIsNaN expr => EvalOk3 N c expr
  | .FPIsNegative expr => EvalOk3 N c expr
  | .FPIsPositive expr => EvalOk3 N c expr
  | .FPIsNormal expr => EvalOk3 N c expr
  | .FPIsSubnormal expr => EvalOk3 N c expr
  | .Tuple es => EvalOks3 N c es
  | .TupleSelect tuple _ => EvalOk3 N c tuple
  | .FiniteSet es _ => EvalOks3 N c es
  | .SetAdd set elem => EvalOk3 N c set ∧ EvalOk3 N c elem
  | .ElementOfSet elem set => EvalOk3 N c elem ∧ EvalOk3 N c set
  | .SubsetOf lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SetIntersection lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SetUnion lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SetDifference lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  -- a bag of one element, which the reader reads of the type of the elements that the context
  -- gives (`bagElemTy`), is of that type
  | .FiniteBag ps t => EvalOkPairs3 N c ps ∧ (ps.length = 1 → bagElemTy c = t)
  | .BagAdd bag elem => EvalOk3 N c bag ∧ EvalOk3 N c elem
  | .MultiplicityInBag elem bag => EvalOk3 N c elem ∧ EvalOk3 N c bag
  | .BagIntersection lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BagUnion lhs rhs => NoChain N (.BagUnion lhs rhs) ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BagDifference lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FiniteMap ps d _ _ => EvalOkPairs3 N c ps ∧ EvalOk3 N c d
  | .MapApply map key => EvalOk3 N c map ∧ EvalOk3 N c key
  | .MapUpdated map key value => EvalOk3 N c map ∧ EvalOk3 N c key ∧ EvalOk3 N c value
  | .MapMerge mask map1 map2 => EvalOk3 N c mask ∧ EvalOk3 N c map1 ∧ EvalOk3 N c map2
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropAnd es => BagTysOk N c (.PropAnd es) ∧ Inox.Input.mkAnd (readBacks N c es) = .PropAnd (readBacks N c es) ∧ TruthOks3 N c es
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropOr es => BagTysOk N c (.PropOr es) ∧ Inox.Input.mkOr (readBacks N c es) = .PropOr (readBacks N c es) ∧ TruthOks3 N c es
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropImplies a b => BagTysOk N c (.PropImplies a b) ∧ Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .PropImplies (readBack N c a) (readBack N c b) ∧ TruthOk3 N c a ∧ TruthOk3 N c b
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropNot a => BagTysOk N c (.PropNot a) ∧ Inox.Input.mkNot (readBack N c a) = .PropNot (readBack N c a) ∧ TruthOk3 N c a
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropEquals a b => BagTysOk N c (.PropEquals a b) ∧ Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .PropEquals (readBack N c a) (readBack N c b) ∧ TruthOk3 N c a ∧ TruthOk3 N c b
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropIf i a b => BagTysOk N c (.PropIf i a b) ∧ Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
      .PropIf (readBack N c i) (readBack N c a) (readBack N c b) ∧
      TruthOk3 N c i ∧ TruthOk3 N c a ∧ TruthOk3 N c b
  -- the reader reads the condition as a proposition, which is the one that it is
  | .PropAssume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .PropAssume (readBack N c p) (readBack N c b) ∧ AsHoldsAll (readBack N c) As As' p (readBack N c p) ∧
      EvalOk3 N c b
  -- the reader reads an extensional relation as a Boolean one
  | .ExtEquals _ _ => False
  -- the reader reads an extensional relation as a Boolean one
  | .ExtElementOfSet _ _ => False
  -- the reader reads an extensional relation as a Boolean one
  | .ExtSubsetOf _ _ => False

/-- The conditions under which the read-back form of a proposition is simulated by it, as a
proposition; those of `EvalOk3` where it isn't a proposition of its own. -/
def TruthOk3 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : Expr → Prop
  -- the reader reads the condition as a Boolean, not as a proposition
  | .Assume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .Assume (readBack N c p) (readBack N c b) ∧ EvalOk3 N c p ∧ EvalOk3 N c b
  | .Variable _ => True
  | .Let _ value body => EvalOk3 N c value ∧ EvalOk3 N c body
  | .Application f as => EvalOk3 N c f ∧ EvalOks3 N c as
  -- the body of a lambda, which its value holds, has bags of one pair of the context's type
  | .Lambda _ b => EvalOk3 N c b ∧ BagTysOk N c b
  -- the truth of a quantifier, which the assumptions give, is the same on the read-back side
  | .Forall ps b => AsFaAll (readBack N c) As As' ps b (readBack N c b)
  | .UninterpretedCall _ _ as => EvalOks3 N c as
  | .Error => True
  | .FunctionInvocation _ _ as => EvalOks3 N c as
  -- the reader reads the condition as a Boolean, not as a proposition
  | .IfExpr i a b => NoChain N (.IfExpr i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .IfExpr (readBack N c i) (readBack N c a) (readBack N c b) ∧
      EvalOk3 N c i ∧ EvalOk3 N c a ∧ EvalOk3 N c b
  | .CharLiteral _ => True
  | .BVLiteral _ _ _ => True
  | .IntegerLiteral _ => True
  | .FractionLiteral _ _ => True
  | .FPLiteral _ _ _ => True
  | .BooleanLiteral _ => True
  | .StringLiteral _ => True
  | .UnitLiteral => True
  | .RoundNearestTiesToEven => True
  | .RoundNearestTiesToAway => True
  | .RoundTowardPositive => True
  | .RoundTowardNegative => True
  | .RoundTowardZero => True
  | .ADT _ _ as => EvalOks3 N c as
  | .IsConstructor expr _ => EvalOk3 N c expr
  | .ADTSelector adt _ => EvalOk3 N c adt
  -- the reader reads the operands as Booleans or other values, not as propositions
  | .Equals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk3 N c a ∧ EvalOk3 N c b
  | .And es => Inox.Input.mkAnd (readBacks N c es) = .And (readBacks N c es) ∧ EvalOks3 N c es
  | .Or es => Inox.Input.mkOr (readBacks N c es) = .Or (readBacks N c es) ∧ EvalOks3 N c es
  | .Implies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .Implies (readBack N c a) (readBack N c b) ∧ EvalOk3 N c a ∧ EvalOk3 N c b
  | .Not a => Inox.Input.mkNot (readBack N c a) = .Not (readBack N c a) ∧ EvalOk3 N c a
  | .StringConcat lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SubString expr start end_ => EvalOk3 N c expr ∧ EvalOk3 N c start ∧ EvalOk3 N c end_
  | .StringLength expr => EvalOk3 N c expr
  | .Plus a b => EvalOk3 N c a ∧ EvalOk3 N c b
  | .Minus lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .UMinus expr => EvalOk3 N c expr
  | .Times a b => EvalOk3 N c a ∧ EvalOk3 N c b
  | .Division lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  -- the remainder of integers, which the reader reads as their modulo, is their modulo
  | .Remainder a b => EvalOk3 N c a ∧ EvalOk3 N c b ∧
      (N.ty a = .IntegerType → RemIsMod As' O (normP (readBack N c) P) (readBack N c a) (readBack N c b))
  -- the modulo of unsigned bit-vectors, which the reader reads as their remainder, is their
  -- remainder
  | .Modulo a b => EvalOk3 N c a ∧ EvalOk3 N c b ∧
      (∀ w, N.ty a = .BVType false w → RemIsMod As' O (normP (readBack N c) P) (readBack N c a) (readBack N c b))
  | .LessThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .GreaterThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .LessEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .GreaterEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVNot expr => EvalOk3 N c expr
  | .BVAnd lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVOr lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVXor lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVShiftLeft lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVAShiftRight lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVLShiftRight lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BVNarrowingCast expr _ => EvalOk3 N c expr
  | .BVWideningCast expr _ => EvalOk3 N c expr
  | .BVUnsignedToSigned expr => EvalOk3 N c expr
  | .BVSignedToUnsigned expr => EvalOk3 N c expr
  | .BVToInt expr => EvalOk3 N c expr
  | .IntToBV _ _ a => EvalOk3 N c a
  | .FPEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPAdd rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPSub rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPUMinus expr => EvalOk3 N c expr
  | .FPFMA rm e1 e2 e3 => EvalOk3 N c rm ∧ EvalOk3 N c e1 ∧ EvalOk3 N c e2 ∧ EvalOk3 N c e3
  | .FPMul rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPDiv rm lhs rhs => EvalOk3 N c rm ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPAbs expr => EvalOk3 N c expr
  | .FPMax lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPMin lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPRound rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .Sqrt rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .FPCast _ _ rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .FPFromBinary _ _ expr => EvalOk3 N c expr
  | .FPToBV _ _ rm expr => EvalOk3 N c rm ∧ EvalOk3 N c expr
  | .FPToReal expr => EvalOk3 N c expr
  | .FPLessThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPGreaterThan lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPLessEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPGreaterEquals lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FPIsZero expr => EvalOk3 N c expr
  | .FPIsInfinite expr => EvalOk3 N c expr
  | .FPIsNaN expr => EvalOk3 N c expr
  | .FPIsNegative expr => EvalOk3 N c expr
  | .FPIsPositive expr => EvalOk3 N c expr
  | .FPIsNormal expr => EvalOk3 N c expr
  | .FPIsSubnormal expr => EvalOk3 N c expr
  | .Tuple es => EvalOks3 N c es
  | .TupleSelect tuple _ => EvalOk3 N c tuple
  | .FiniteSet es _ => EvalOks3 N c es
  | .SetAdd set elem => EvalOk3 N c set ∧ EvalOk3 N c elem
  | .ElementOfSet elem set => EvalOk3 N c elem ∧ EvalOk3 N c set
  | .SubsetOf lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SetIntersection lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SetUnion lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .SetDifference lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  -- a bag of one element, which the reader reads of the type of the elements that the context
  -- gives (`bagElemTy`), is of that type
  | .FiniteBag ps t => EvalOkPairs3 N c ps ∧ (ps.length = 1 → bagElemTy c = t)
  | .BagAdd bag elem => EvalOk3 N c bag ∧ EvalOk3 N c elem
  | .MultiplicityInBag elem bag => EvalOk3 N c elem ∧ EvalOk3 N c bag
  | .BagIntersection lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BagUnion lhs rhs => NoChain N (.BagUnion lhs rhs) ∧ EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .BagDifference lhs rhs => EvalOk3 N c lhs ∧ EvalOk3 N c rhs
  | .FiniteMap ps d _ _ => EvalOkPairs3 N c ps ∧ EvalOk3 N c d
  | .MapApply map key => EvalOk3 N c map ∧ EvalOk3 N c key
  | .MapUpdated map key value => EvalOk3 N c map ∧ EvalOk3 N c key ∧ EvalOk3 N c value
  | .MapMerge mask map1 map2 => EvalOk3 N c mask ∧ EvalOk3 N c map1 ∧ EvalOk3 N c map2
  -- the reader reads a connective of propositions as one of propositions
  | .PropAnd es => Inox.Input.mkAnd (readBacks N c es) = .PropAnd (readBacks N c es) ∧ TruthOks3 N c es
  | .PropOr es => Inox.Input.mkOr (readBacks N c es) = .PropOr (readBacks N c es) ∧ TruthOks3 N c es
  | .PropImplies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .PropImplies (readBack N c a) (readBack N c b) ∧ TruthOk3 N c a ∧ TruthOk3 N c b
  | .PropNot a => Inox.Input.mkNot (readBack N c a) = .PropNot (readBack N c a) ∧ TruthOk3 N c a
  | .PropEquals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .PropEquals (readBack N c a) (readBack N c b) ∧ TruthOk3 N c a ∧ TruthOk3 N c b
  | .PropIf i a b => NoChain N (.PropIf i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .PropIf (readBack N c i) (readBack N c a) (readBack N c b) ∧
      TruthOk3 N c i ∧ TruthOk3 N c a ∧ TruthOk3 N c b
  -- the reader reads the condition as a proposition, which is the one that it is
  | .PropAssume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .PropAssume (readBack N c p) (readBack N c b) ∧ AsHoldsAll (readBack N c) As As' p (readBack N c p) ∧
      EvalOk3 N c b
  -- the reader reads an extensional equality as a Boolean one, which is the same where
  -- `value_eq` agrees with it (`ExtAgree`)
  | .ExtEquals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk3 N c a ∧ EvalOk3 N c b ∧
      ExtAgree As O P a b
  | .ExtElementOfSet e t => EvalOk3 N c e ∧ EvalOk3 N c t ∧ ExtMemAgree As O P e t
  | .ExtSubsetOf a b => EvalOk3 N c a ∧ EvalOk3 N c b ∧ ExtSubAgree As O P a b

def EvalOks3 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List Expr → Prop
  | [] => True
  | e :: es => EvalOk3 N c e ∧ EvalOks3 N c es

def EvalOkPairs3 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: ps => EvalOk3 N c a ∧ EvalOk3 N c b ∧ EvalOkPairs3 N c ps
def TruthOks3 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List Expr → Prop
  | [] => True
  | e :: es => TruthOk3 N c e ∧ TruthOks3 N c es
end
end

/-- The translation of an expression into its read-back form, whose good bodies are those that
meet the conditions. -/
abbrev TR (N : Names) (c : Inox.Input.Ctx) (As As' : Asm) (O : Oracle) (P : Program) :
    Expr → Expr → Prop :=
  Tr (readBack N c) (EvalOk3 As As' O P N c) As As' O P

section
variable {As As' : Asm} {O : Oracle} {P : Program}

mutual
/-- An expression that meets the conditions is translated into its read-back form. -/
theorem tr_readBack (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) :
    ∀ (e : Expr), EvalOk3 As As' O P N c e → TR N c As As' O P e (readBack N c e)
  | .Assume p b, h => by
    simp only [EvalOk3] at h
    simp only [readBack, h.1]
    exact tcong_Assume (tr_readBack N c hN hM p h.2.1) (tr_readBack N c hN hM b h.2.2)
  | .Variable _, _ => by simp only [readBack]; tr_lit
  | .Let _ value body, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_Let (tr_readBack N c hN hM value h.1) (tr_readBack N c hN hM body h.2)
  | .Application f as, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_Application (tr_readBack N c hN hM f h.1) (trs_readBacks N c hN hM as h.2)
  | .Lambda ps b, h => by
    simp only [EvalOk3] at h
    have hfv := fun x => fv_readBack N c x (.Lambda ps b) (by simpa only [BagTysOk] using h.2)
    simp only [readBack] at hfv ⊢
    exact tr_of_sim fun _ => scong_Lambda ps h.1 hfv
  | .Forall ps b, h => by
    have h0 := h
    simp only [EvalOk3] at h
    exact tr_of_sim fun _ => scong_propForm trivial (by simp only [readBack, PropForm]) h0
      (fun x => fv_readBack N c x _ (by simpa only [BagTysOk] using h.1))
  | .UninterpretedCall f tps as, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_UninterpretedCall (trs_readBacks N c hN hM as h)
  | .Error , _ => by simp only [readBack]; tr_lit
  | .FunctionInvocation f tps as, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FunctionInvocation (trs_readBacks N c hN hM as h)
  | .IfExpr i a b, h => by
    simp only [EvalOk3] at h
    have e : readBack N c (.IfExpr i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e, h.2.1]
    exact tcong_IfExpr (tr_readBack N c hN hM i h.2.2.1) (tr_readBack N c hN hM a h.2.2.2.1)
      (tr_readBack N c hN hM b h.2.2.2.2)
  | .CharLiteral _, _ => by simp only [readBack]; tr_lit
  | .BVLiteral s w x, _ => by
    cases s
    · simp only [readBack, Bool.false_eq_true, ite_false]; exact Tr.ref (by tr_lit) ref_unsigned_lit
    · simp only [readBack, ite_true]; tr_lit
  | .IntegerLiteral i, _ => by
    by_cases hi : 0 ≤ i
    · simp only [readBack, hi, ite_true]; tr_lit
    · simp only [readBack, hi, ite_false]; exact Tr.ref (by tr_lit) ref_neg_lit
  | .FractionLiteral _ _, _ => by simp only [readBack]; tr_lit
  | .FPLiteral _ _ _, _ => by simp only [readBack]; tr_lit
  | .BooleanLiteral _, _ => by simp only [readBack]; tr_lit
  | .StringLiteral cs, _ => by simp only [readBack]; tr_lit
  | .UnitLiteral , _ => by simp only [readBack]; tr_lit
  | .RoundNearestTiesToEven , _ => by simp only [readBack]; tr_lit
  | .RoundNearestTiesToAway , _ => by simp only [readBack]; tr_lit
  | .RoundTowardPositive , _ => by simp only [readBack]; tr_lit
  | .RoundTowardNegative , _ => by simp only [readBack]; tr_lit
  | .RoundTowardZero , _ => by simp only [readBack]; tr_lit
  | .ADT f tps as, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_ADT (trs_readBacks N c hN hM as h)
  | .IsConstructor expr _, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_IsConstructor (tr_readBack N c hN hM expr h)
  | .ADTSelector adt _, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_ADTSelector (tr_readBack N c hN hM adt h)
  | .Equals a b, h => by
    simp only [EvalOk3] at h
    simp only [readBack, h.1]
    exact tcong_Equals hN (tr_readBack N c hN hM a h.2.1) (tr_readBack N c hN hM b h.2.2)
  | .And es, h => by
    simp only [EvalOk3] at h
    simp only [readBack, h.1]
    exact tcong_And (trs_readBacks N c hN hM es h.2)
  | .Or es, h => by
    simp only [EvalOk3] at h
    simp only [readBack, h.1]
    exact tcong_Or (trs_readBacks N c hN hM es h.2)
  | .Implies a b, h => by
    simp only [EvalOk3] at h
    simp only [readBack, h.1]
    exact tcong_Implies (tr_readBack N c hN hM a h.2.1) (tr_readBack N c hN hM b h.2.2)
  | .Not a, h => by
    simp only [EvalOk3] at h
    simp only [readBack, h.1]
    exact tcong_Not (tr_readBack N c hN hM a h.2)
  | .StringConcat lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_StringConcat (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .SubString expr start end_, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_SubString (tr_readBack N c hN hM expr h.1) (tr_readBack N c hN hM start h.2.1) (tr_readBack N c hN hM end_ h.2.2)
  | .StringLength expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_StringLength (tr_readBack N c hN hM expr h)
  | .Plus a b, h => by
    simp only [EvalOk3] at h
    have ha := tr_readBack N c hN hM a h.1
    have hb := tr_readBack N c hN hM b h.2
    simp only [readBack]
    split
    · have e1 : ∀ (x : Expr) (q : Bool), plusNest (if q then plusSpine x else [x]) = x := by
        intro x q; cases q
        · rfl
        · exact plusNest_spine x
      have n1 : ∀ (x : Expr) (q : Bool), (if q then plusSpine x else [x]) ≠ [] := by
        intro x q; cases q
        · simp
        · exact plusSpine_ne_nil x
      refine Tr.ref (tcong_Plus ?_ ?_) (ref_plusNest (n1 _ _) (n1 _ _))
      · rw [e1]; exact ha
      · rw [e1]; exact hb
    · exact tcong_Plus ha hb
  | .Minus lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_Minus (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .UMinus expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_UMinus (tr_readBack N c hN hM expr h)
  | .Times a b, h => by
    simp only [EvalOk3] at h
    have ha := tr_readBack N c hN hM a h.1
    have hb := tr_readBack N c hN hM b h.2
    simp only [readBack]
    split
    · have e1 : ∀ (x : Expr) (q : Bool), timesNest (if q then timesSpine x else [x]) = x := by
        intro x q; cases q
        · rfl
        · exact timesNest_spine x
      have n1 : ∀ (x : Expr) (q : Bool), (if q then timesSpine x else [x]) ≠ [] := by
        intro x q; cases q
        · simp
        · exact timesSpine_ne_nil x
      refine Tr.ref (tcong_Times ?_ ?_) (ref_timesNest (n1 _ _) (n1 _ _))
      · rw [e1]; exact ha
      · rw [e1]; exact hb
    · exact tcong_Times ha hb
  | .Division lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_Division (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .Remainder a b, h => by
    simp only [EvalOk3] at h
    have ha := tr_readBack N c hN hM a h.1
    have hb := tr_readBack N c hN hM b h.2.1
    simp only [readBack]
    split
    · next e => exact Tr.ref (tcong_Remainder ha hb) (ref_rem_mod (h.2.2 e) ref_refl ref_refl)
    · exact tcong_Remainder ha hb
  | .Modulo a b, h => by
    simp only [EvalOk3] at h
    have ha := tr_readBack N c hN hM a h.1
    have hb := tr_readBack N c hN hM b h.2.1
    simp only [readBack]
    split
    · next w e => exact Tr.ref (tcong_Modulo ha hb) (ref_mod_rem (h.2.2 w e) ref_refl ref_refl)
    · exact tcong_Modulo ha hb
  | .LessThan lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_LessThan (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .GreaterThan lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_GreaterThan (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .LessEquals lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_LessEquals (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .GreaterEquals lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_GreaterEquals (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BVNot expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVNot (tr_readBack N c hN hM expr h)
  | .BVAnd lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVAnd (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BVOr lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVOr (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BVXor lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVXor (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BVShiftLeft lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVShiftLeft (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BVAShiftRight lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVAShiftRight (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BVLShiftRight lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVLShiftRight (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BVNarrowingCast expr _, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVNarrowingCast (tr_readBack N c hN hM expr h)
  | .BVWideningCast expr _, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVWideningCast (tr_readBack N c hN hM expr h)
  | .BVUnsignedToSigned expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVUnsignedToSigned (tr_readBack N c hN hM expr h)
  | .BVSignedToUnsigned expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVSignedToUnsigned (tr_readBack N c hN hM expr h)
  | .BVToInt expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BVToInt (tr_readBack N c hN hM expr h)
  | .IntToBV w s a, h => by
    simp only [EvalOk3] at h
    have ha := tr_readBack N c hN hM a h
    cases s
    · simp only [readBack, Bool.false_eq_true, ite_false]; exact Tr.ref (tcong_IntToBV ha) (ref_unsigned_intToBV ref_refl)
    · simp only [readBack, ite_true]; exact tcong_IntToBV ha
  | .FPEquals lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPEquals (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FPAdd rm lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPAdd (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM lhs h.2.1) (tr_readBack N c hN hM rhs h.2.2)
  | .FPSub rm lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPSub (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM lhs h.2.1) (tr_readBack N c hN hM rhs h.2.2)
  | .FPUMinus expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPUMinus (tr_readBack N c hN hM expr h)
  | .FPFMA rm e1 e2 e3, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPFMA (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM e1 h.2.1) (tr_readBack N c hN hM e2 h.2.2.1) (tr_readBack N c hN hM e3 h.2.2.2)
  | .FPMul rm lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPMul (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM lhs h.2.1) (tr_readBack N c hN hM rhs h.2.2)
  | .FPDiv rm lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPDiv (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM lhs h.2.1) (tr_readBack N c hN hM rhs h.2.2)
  | .FPAbs expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPAbs (tr_readBack N c hN hM expr h)
  | .FPMax lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPMax (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FPMin lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPMin (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FPRound rm expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPRound (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM expr h.2)
  | .Sqrt rm expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_Sqrt (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM expr h.2)
  | .FPCast _ _ rm expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPCast (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM expr h.2)
  | .FPFromBinary _ _ expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPFromBinary (tr_readBack N c hN hM expr h)
  | .FPToBV _ _ rm expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPToBV (tr_readBack N c hN hM rm h.1) (tr_readBack N c hN hM expr h.2)
  | .FPToReal expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPToReal (tr_readBack N c hN hM expr h)
  | .FPLessThan lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPLessThan (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FPGreaterThan lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPGreaterThan (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FPLessEquals lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPLessEquals (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FPGreaterEquals lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPGreaterEquals (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FPIsZero expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPIsZero (tr_readBack N c hN hM expr h)
  | .FPIsInfinite expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPIsInfinite (tr_readBack N c hN hM expr h)
  | .FPIsNaN expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPIsNaN (tr_readBack N c hN hM expr h)
  | .FPIsNegative expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPIsNegative (tr_readBack N c hN hM expr h)
  | .FPIsPositive expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPIsPositive (tr_readBack N c hN hM expr h)
  | .FPIsNormal expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPIsNormal (tr_readBack N c hN hM expr h)
  | .FPIsSubnormal expr, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_FPIsSubnormal (tr_readBack N c hN hM expr h)
  | .Tuple es, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_Tuple (trs_readBacks N c hN hM es h)
  | .TupleSelect tuple _, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_TupleSelect (tr_readBack N c hN hM tuple h)
  | .FiniteSet es t, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact Tr.ref (tcong_FiniteSet hN (trs_readBacks N c hN hM es h)) (ref_finiteSet refs_refl)
  | .SetAdd set elem, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_SetAdd hN (tr_readBack N c hN hM set h.1) (tr_readBack N c hN hM elem h.2)
  | .ElementOfSet elem set, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_ElementOfSet hN (tr_readBack N c hN hM elem h.1) (tr_readBack N c hN hM set h.2)
  | .SubsetOf lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_SubsetOf hN (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .SetIntersection lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_SetIntersection hN (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .SetUnion lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_SetUnion hN (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .SetDifference lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_SetDifference hN (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FiniteBag ps t, h => by
    simp only [EvalOk3] at h
    have hp := trPairs_readBackPairs N c hN hM ps h.1
    have hl := readBackPairs_length N c ps
    rcases hq : readBackPairs N c ps with _ | ⟨p, _ | ⟨p2, qs⟩⟩
    · simp only [readBack, hq]; rw [hq] at hp; exact tcong_FiniteBag hN hp
    · have h1 : ps.length = 1 := by rw [← hl, hq]; rfl
      simp only [readBack, hq]
      rw [hq] at hp
      rw [h.2 h1]
      exact tcong_FiniteBag hN hp
    · simp only [readBack, hq]; rw [hq] at hp; exact tcong_FiniteBag hN hp
  | .BagAdd bag elem, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BagAdd hN (tr_readBack N c hN hM bag h.1) (tr_readBack N c hN hM elem h.2)
  | .MultiplicityInBag elem bag, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_MultiplicityInBag hN (tr_readBack N c hN hM elem h.1) (tr_readBack N c hN hM bag h.2)
  | .BagIntersection lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BagIntersection hN (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .BagUnion lhs rhs, h => by
    simp only [EvalOk3] at h
    have e : readBack N c (.BagUnion lhs rhs) = .BagUnion (readBack N c lhs) (readBack N c rhs) :=
      flatBag_of_noChain _ h.1
    rw [e]
    exact tcong_BagUnion hN (tr_readBack N c hN hM lhs h.2.1) (tr_readBack N c hN hM rhs h.2.2)
  | .BagDifference lhs rhs, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_BagDifference hN (tr_readBack N c hN hM lhs h.1) (tr_readBack N c hN hM rhs h.2)
  | .FiniteMap ps d k v, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact Tr.ref (tcong_FiniteMap hN (trPairs_readBackPairs N c hN hM ps h.1) (tr_readBack N c hN hM d h.2))
      (ref_finiteMap refPairs_refl ref_refl)
  | .MapApply map key, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_MapApply hN hM (tr_readBack N c hN hM map h.1) (tr_readBack N c hN hM key h.2)
  | .MapUpdated map key value, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_MapUpdated hN (tr_readBack N c hN hM map h.1) (tr_readBack N c hN hM key h.2.1) (tr_readBack N c hN hM value h.2.2)
  | .MapMerge mask map1 map2, h => by
    simp only [EvalOk3] at h
    simp only [readBack]
    exact tcong_MapMerge hN hM (tr_readBack N c hN hM mask h.1) (tr_readBack N c hN hM map1 h.2.1) (tr_readBack N c hN hM map2 h.2.2)
  | .PropAnd es, h => by
    have h0 := h
    simp only [EvalOk3] at h
    exact tr_of_sim fun _ => scong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) h0
      (fun x => fv_readBack N c x _ h.1)
  | .PropOr es, h => by
    have h0 := h
    simp only [EvalOk3] at h
    exact tr_of_sim fun _ => scong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) h0
      (fun x => fv_readBack N c x _ h.1)
  | .PropImplies a b, h => by
    have h0 := h
    simp only [EvalOk3] at h
    exact tr_of_sim fun _ => scong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) h0
      (fun x => fv_readBack N c x _ h.1)
  | .PropNot a, h => by
    have h0 := h
    simp only [EvalOk3] at h
    exact tr_of_sim fun _ => scong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) h0
      (fun x => fv_readBack N c x _ h.1)
  | .PropEquals a b, h => by
    have h0 := h
    simp only [EvalOk3] at h
    exact tr_of_sim fun _ => scong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) h0
      (fun x => fv_readBack N c x _ h.1)
  | .PropIf i a b, h => by
    have h0 := h
    simp only [EvalOk3] at h
    have e : readBack N c (.PropIf i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ (by simp only [BagTysOk] at h; exact h.1.1)
    exact tr_of_sim fun _ => scong_propForm trivial (by simp only [e, h.2.1, PropForm]) h0
      (fun x => fv_readBack N c x _ h.1)
  | .PropAssume p b, h => by
    simp only [EvalOk3] at h
    simp only [readBack, h.1]
    exact tcong_PropAssume h.2.1 (tr_readBack N c hN hM b h.2.2)
  | .ExtEquals _ _, h => by simp only [EvalOk3] at h
  | .ExtElementOfSet _ _, h => by simp only [EvalOk3] at h
  | .ExtSubsetOf _ _, h => by simp only [EvalOk3] at h

theorem trs_readBacks (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) :
    ∀ (es : List Expr), EvalOks3 As As' O P N c es → Trs (TR N c As As' O P) es (readBacks N c es)
  | [], _ => by simp only [readBacks]; exact .nil
  | e :: es, h => by
    simp only [EvalOks3] at h
    simp only [readBacks]
    exact .cons (tr_readBack N c hN hM e h.1) (trs_readBacks N c hN hM es h.2)

theorem trPairs_readBackPairs (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) :
    ∀ (ps : List ExprPair), EvalOkPairs3 As As' O P N c ps →
      TrPairs (TR N c As As' O P) ps (readBackPairs N c ps)
  | [], _ => by simp only [readBackPairs]; exact .nil
  | .ExprPair a b :: ps, h => by
    simp only [EvalOkPairs3] at h
    simp only [readBackPairs]
    exact .cons (tr_readBack N c hN hM a h.1) (tr_readBack N c hN hM b h.2.1)
      (trPairs_readBackPairs N c hN hM ps h.2.2)
end

/-- **The read-back form of an expression has its values, up to the reading back of the
expressions that they hold.** Where the expression meets the conditions, the bodies of the
program's functions and interpretations meet them, and the oracle answers about read-back values in
the read-back program as about the values (`NormResp`), wherever the expression has a value in an
environment whose values hold expressions that meet the conditions, its read-back form has the
read-back value, in the read-back environment and program, with the same fuel. -/
theorem readBack_sim (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) (hP : GoodP (EvalOk3 As As' O P N c) P) (hI : InvsBoolP P) {e : Expr}
    (h : EvalOk3 As As' O P N c e) {fuel : Int} {env : Env} {v : Value}
    (he : WFEnv (EvalOk3 As As' O P N c) env) (hv : fevalA As noGraph O P fuel env e = .Ok v) :
    fevalA As' noGraph O (normP (readBack N c) P) fuel (normEnv (readBack N c) env)
      (readBack N c e) = .Ok (normV (readBack N c) v) :=
  (tr_sim hP hI (fun b hb => tr_readBack N c hN hM b hb) (tr_readBack N c hN hM e h) fuel env v he hv).2

end

end Inox.InputNorm
