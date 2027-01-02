/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
public import Inox.TypedTerms.Negation
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The invariant of a construction, from its fields

A term is of a datatype with an invariant where its fields are of their types and the invariant
holds of it. The predicates of the types are translated where the variables that they mention are of
their types, which the term isn't known to be before its invariant is known to hold. So the invariant
is read of the fields instead, which are: `atFields` puts variables of the names of the fields in the
place of their selections from the value, decides which constructor it is of, and reads the bodies of
the functions that take the value (`atFields_le`).

`invExpr` gives the predicate on the fields for the invariant function of a sort, and
`invariant_of_fields` proves that the invariant holds where the predicate does. An invariant has none
where the value itself is a part of a value, is compared, or is captured by a function value or a
quantifier, or where a recursive function takes it.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Semantics Inox.Lowered

/-- `e` is one of the variables `Y`. -/
def varIn (Y : List Id) : Expr → Bool
  | .Variable x => Y.contains x
  | _ => false

/-- `f` of both, where there are both. -/
def two (f : Expr → Expr → Expr) : Option Expr → Option Expr → Option Expr
  | some a, some b => some (f a b)
  | _, _ => none

/-- `f` of the three, where there are all. -/
def three (f : Expr → Expr → Expr → Expr) : Option Expr → Option Expr → Option Expr → Option Expr
  | some a, some b, some c => some (f a b c)
  | _, _, _ => none

/-- The Boolean that `e` is, where it is a literal or the negation of one. -/
def boolLit : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .Not (.BooleanLiteral b) => some !b
  | _ => none

/-- `e` where each variable has the value of its expression, the first bound first. -/
def letsP : List (Id × Expr) → Expr → Expr
  | [], e => e
  | (x, a) :: l, e => .Let x a (letsP l e)

section
variable (fs : List FunDef) (cn : Id) (ns : List Id) (nil : Bool)
  (callee : Bool → List Id → List Id → Expr → Option Expr) (ty : Bool)

mutual
/-- `e` itself where it mentions only `B`, and otherwise `e` with variables of the names `ns` in the
place of the selections of fields from the variables `Y`, which have a value of the constructor `cn`,
where the other variables that it may mention are `B`. `ty` says that both are evaluated in the same types, and `nil` that the result is in none.
`callee` gives the same for the bodies of functions that take the value. -/
def go (Y B : List Id) (e : Expr) : Option Expr :=
  if ty && (Joined.fvE e).all B.contains then some e else match e with
  | .Variable x => if B.contains x then some (.Variable x) else none
  | .BooleanLiteral b => some (.BooleanLiteral b)
  | .IntegerLiteral i => some (.IntegerLiteral i)
  | .CharLiteral i => some (.CharLiteral i)
  | .UnitLiteral => some .UnitLiteral
  | .StringLiteral s => some (.StringLiteral s)
  | .BVLiteral s w x => some (.BVLiteral s w x)
  | .FractionLiteral n d => some (.FractionLiteral n d)
  | .FPLiteral e s x => some (.FPLiteral e s x)
  | .Not a => (go Y B a).map .Not
  | .UMinus a => (go Y B a).map .UMinus
  | .StringLength a => (go Y B a).map .StringLength
  | .BVNot a => (go Y B a).map .BVNot
  | .BVUnsignedToSigned a => (go Y B a).map .BVUnsignedToSigned
  | .BVSignedToUnsigned a => (go Y B a).map .BVSignedToUnsigned
  | .BVToInt a => (go Y B a).map .BVToInt
  | .FPUMinus a => (go Y B a).map .FPUMinus
  | .FPAbs a => (go Y B a).map .FPAbs
  | .FPToReal a => (go Y B a).map .FPToReal
  | .FPIsZero a => (go Y B a).map .FPIsZero
  | .FPIsInfinite a => (go Y B a).map .FPIsInfinite
  | .FPIsNaN a => (go Y B a).map .FPIsNaN
  | .FPIsNegative a => (go Y B a).map .FPIsNegative
  | .FPIsPositive a => (go Y B a).map .FPIsPositive
  | .FPIsNormal a => (go Y B a).map .FPIsNormal
  | .FPIsSubnormal a => (go Y B a).map .FPIsSubnormal
  | .BVNarrowingCast a w => (go Y B a).map (.BVNarrowingCast · w)
  | .BVWideningCast a w => (go Y B a).map (.BVWideningCast · w)
  | .IntToBV w s a => (go Y B a).map (.IntToBV w s)
  | .FPFromBinary w s a => (go Y B a).map (.FPFromBinary w s)
  | .TupleSelect a i => (go Y B a).map (.TupleSelect · i)
  | .Assume a b => two .Assume (go Y B a) (go Y B b)
  | .Equals a b => two .Equals (go Y B a) (go Y B b)
  | .StringConcat a b => two .StringConcat (go Y B a) (go Y B b)
  | .Plus a b => two .Plus (go Y B a) (go Y B b)
  | .Minus a b => two .Minus (go Y B a) (go Y B b)
  | .Times a b => two .Times (go Y B a) (go Y B b)
  | .Division a b => two .Division (go Y B a) (go Y B b)
  | .Remainder a b => two .Remainder (go Y B a) (go Y B b)
  | .Modulo a b => two .Modulo (go Y B a) (go Y B b)
  | .LessThan a b => two .LessThan (go Y B a) (go Y B b)
  | .GreaterThan a b => two .GreaterThan (go Y B a) (go Y B b)
  | .LessEquals a b => two .LessEquals (go Y B a) (go Y B b)
  | .GreaterEquals a b => two .GreaterEquals (go Y B a) (go Y B b)
  | .BVAnd a b => two .BVAnd (go Y B a) (go Y B b)
  | .BVOr a b => two .BVOr (go Y B a) (go Y B b)
  | .BVXor a b => two .BVXor (go Y B a) (go Y B b)
  | .BVShiftLeft a b => two .BVShiftLeft (go Y B a) (go Y B b)
  | .BVAShiftRight a b => two .BVAShiftRight (go Y B a) (go Y B b)
  | .BVLShiftRight a b => two .BVLShiftRight (go Y B a) (go Y B b)
  | .FPEquals a b => two .FPEquals (go Y B a) (go Y B b)
  | .FPMax a b => two .FPMax (go Y B a) (go Y B b)
  | .FPMin a b => two .FPMin (go Y B a) (go Y B b)
  | .FPRound a b => two .FPRound (go Y B a) (go Y B b)
  | .Sqrt a b => two .Sqrt (go Y B a) (go Y B b)
  | .FPLessThan a b => two .FPLessThan (go Y B a) (go Y B b)
  | .FPGreaterThan a b => two .FPGreaterThan (go Y B a) (go Y B b)
  | .FPLessEquals a b => two .FPLessEquals (go Y B a) (go Y B b)
  | .FPGreaterEquals a b => two .FPGreaterEquals (go Y B a) (go Y B b)
  | .SetAdd a b => two .SetAdd (go Y B a) (go Y B b)
  | .ElementOfSet a b => two .ElementOfSet (go Y B a) (go Y B b)
  | .SubsetOf a b => two .SubsetOf (go Y B a) (go Y B b)
  | .SetIntersection a b => two .SetIntersection (go Y B a) (go Y B b)
  | .SetUnion a b => two .SetUnion (go Y B a) (go Y B b)
  | .SetDifference a b => two .SetDifference (go Y B a) (go Y B b)
  | .BagAdd a b => two .BagAdd (go Y B a) (go Y B b)
  | .MultiplicityInBag a b => two .MultiplicityInBag (go Y B a) (go Y B b)
  | .BagIntersection a b => two .BagIntersection (go Y B a) (go Y B b)
  | .BagUnion a b => two .BagUnion (go Y B a) (go Y B b)
  | .BagDifference a b => two .BagDifference (go Y B a) (go Y B b)
  | .MapApply a b => two .MapApply (go Y B a) (go Y B b)
  | .FPCast w s a b => two (.FPCast w s) (go Y B a) (go Y B b)
  | .FPToBV w s a b => two (.FPToBV w s) (go Y B a) (go Y B b)
  | .SubString a b c => three .SubString (go Y B a) (go Y B b) (go Y B c)
  | .FPAdd a b c => three .FPAdd (go Y B a) (go Y B b) (go Y B c)
  | .FPSub a b c => three .FPSub (go Y B a) (go Y B b) (go Y B c)
  | .FPMul a b c => three .FPMul (go Y B a) (go Y B b) (go Y B c)
  | .FPDiv a b c => three .FPDiv (go Y B a) (go Y B b) (go Y B c)
  | .MapUpdated a b c => three .MapUpdated (go Y B a) (go Y B b) (go Y B c)
  | .MapMerge a b c => three .MapMerge (go Y B a) (go Y B b) (go Y B c)
  | .ADTSelector a f =>
    if varIn Y a then (if ns.contains f then some (.Variable f) else none)
    else (go Y B a).map (.ADTSelector · f)
  | .IsConstructor a c =>
    if varIn Y a then some (.BooleanLiteral (decide (c = cn)))
    else (go Y B a).map (.IsConstructor · c)
  | .Let x v b =>
    if ns.contains x then none
    else if varIn Y v then go (x :: Y) (B.filter (· != x)) b
    else two (.Let x) (go Y B v) (go (Y.filter (· != x)) (x :: B) b)
  | .IfExpr c a b => match go Y B c with
    | some (.BooleanLiteral true) => go Y B a
    | some (.BooleanLiteral false) => go Y B b
    | c' => three .IfExpr c' (go Y B a) (go Y B b)
  | .Implies a b => match go Y B a with
    | some (.BooleanLiteral false) => some (.BooleanLiteral true)
    | a' => two .Implies a' (go Y B b)
  | .And es => (atBools false Y B es).map .And
  | .Or es => (atBools true Y B es).map .Or
  | .Tuple es => (atList Y B es).map .Tuple
  | .Application f es => match go Y B f, atList Y B es with
    | some f', some es' => some (.Application f' es')
    | _, _ => none
  | .ADT c tps es => if ty then (atList Y B es).map (.ADT c tps) else none
  | .FiniteSet es T => if ty then (atList Y B es).map (.FiniteSet · T) else none
  | .FunctionInvocation g tps es =>
    match if ty || tps.isEmpty then atList Y B es else none with
    | some es' => some (.FunctionInvocation g tps es')
    | none => match lookup_fun fs g with
      | .Ok (.FunDef _ _ ps _ _ body) =>
        if ps.Nodup ∧ ps.all fun p => !ns.contains p && !B.contains p then
          match atArgs Y B ps es with
          | some (Y', B', l) => (callee (nil && tps.isEmpty) Y' B' body).map (letsP l)
          | none => none
        else none
      | _ => none
  | _ => none
/-- `go` of each expression. -/
def atList (Y B : List Id) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => match go Y B e, atList Y B es with
    | some e', some es' => some (e' :: es')
    | _, _ => none
/-- `go` of each expression, up to the first that is `stop`: the evaluation of a disjunction ends where one
is true, and that of a conjunction where one is false, and those after it may select fields that the
constructor doesn't have. -/
def atBools (stop : Bool) (Y B : List Id) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => match go Y B e with
    | some e' => if boolLit e' = some stop then some [e'] else (atBools stop Y B es).map (e' :: ·)
    | none => none
/-- The parameters `ps` that have the value of `Y` as their arguments, the others, and the arguments
of the latter. -/
def atArgs (Y B : List Id) : List Id → List Expr →
    Option (List Id × List Id × List (Id × Expr))
  | [], [] => some ([], [], [])
  | p :: ps, e :: es =>
    if varIn Y e then (atArgs Y B ps es).map fun (Y', B', l) => (p :: Y', B', l)
    else match go Y B e, atArgs Y B ps es with
      | some e', some (Y', B', l) => some (Y', p :: B', (p, e') :: l)
      | _, _ => none
  | _, _ => none
end

end

/-- `go`, with the bodies of functions to the depth `d`. -/
def atFields (fs : List FunDef) (cn : Id) (ns : List Id) (nil : Bool) :
    Nat → Bool → List Id → List Id → Expr → Option Expr
  | 0 => fun ty => go fs cn ns nil (fun _ _ _ _ => none) ty
  | d + 1 => fun ty => go fs cn ns nil (atFields fs cn ns nil d) ty


section
variable {A : Asm} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
  {cn c0 s0 : Id} {fields : List Param} {tps : List Ty} {vs : List Value} {ns : List Id} {nil : Bool}
  {n m : Int}

/-- `E1` has the value of the constructor `cn` with the fields `vs` for the variables `Y`, and `E2` has
these fields for the names `ns`; both have the same values for the variables `B`, and, where `ty`
says so, the same types. -/
structure AtRel (cn : Id) (fields : List Param) (tps : List Ty) (vs : List Value) (ns : List Id)
    (nil ty : Bool) (Y B : List Id) (E1 E2 : Env) : Prop where
  val : ∀ y ∈ Y, lookup_var (env_vars E1) y = .Ok (.ADTV cn tps vs)
  flds : ∀ f ∈ ns, lookup_var (env_vars E2) f = select_field fields vs f
  same : ∀ x ∈ B, lookup_var (env_vars E1) x = lookup_var (env_vars E2) x
  types : ty = true → env_types E1 = env_types E2
  none : nil = true → env_types E2 = []

theorem env_vars_bind (E : Env) (x : Id) (v : Value) :
    env_vars (env_bind E x v) = .Binding x v :: env_vars E := by cases E; rfl

theorem env_types_bind (E : Env) (x : Id) (v : Value) :
    env_types (env_bind E x v) = env_types E := by cases E; rfl

theorem lookup_bind_self (E : Env) (x : Id) (v : Value) :
    lookup_var (env_vars (env_bind E x v)) x = .Ok v := by
  simp [env_vars_bind, lookup_var]

theorem lookup_bind_ne (E : Env) {x z : Id} (v : Value) (h : z ≠ x) :
    lookup_var (env_vars (env_bind E x v)) z = lookup_var (env_vars E) z := by
  simp [env_vars_bind, lookup_var, h]

variable {ty : Bool} {Y B : List Id} {E1 E2 : Env}

theorem AtRel.bind (h : AtRel cn fields tps vs ns nil ty Y B E1 E2) {x : Id} (hn : x ∉ ns)
    (v : Value) : AtRel cn fields tps vs ns nil ty (Y.filter (· != x)) (x :: B) (env_bind E1 x v)
      (env_bind E2 x v) where
  val y hy := by
    simp only [List.mem_filter, bne_iff_ne] at hy
    rw [lookup_bind_ne _ _ hy.2]; exact h.val y hy.1
  flds f hf := by rw [lookup_bind_ne _ _ (fun e : f = x => hn (e ▸ hf))]; exact h.flds f hf
  same z hz := by
    by_cases hzx : z = x
    · subst hzx; rw [lookup_bind_self, lookup_bind_self]
    · rw [lookup_bind_ne _ _ hzx, lookup_bind_ne _ _ hzx]
      exact h.same z ((List.mem_cons.mp hz).resolve_left hzx)
  types ht := by rw [env_types_bind, env_types_bind]; exact h.types ht
  none hn := by rw [env_types_bind]; exact h.none hn

theorem AtRel.bindVal (h : AtRel cn fields tps vs ns nil ty Y B E1 E2) (x : Id) :
    AtRel cn fields tps vs ns nil ty (x :: Y) (B.filter (· != x))
      (env_bind E1 x (.ADTV cn tps vs)) E2 where
  val y hy := by
    by_cases hyx : y = x
    · subst hyx; exact lookup_bind_self _ _ _
    · rw [lookup_bind_ne _ _ hyx]; exact h.val y ((List.mem_cons.mp hy).resolve_left hyx)
  flds := h.flds
  same z hz := by
    simp only [List.mem_filter, bne_iff_ne] at hz
    rw [lookup_bind_ne _ _ hz.2]; exact h.same z hz.1
  types ht := by rw [env_types_bind]; exact h.types ht
  none := h.none

theorem two_some {f : Expr → Expr → Expr} {a b : Option Expr} {e : Expr} (h : two f a b = some e) :
    ∃ a' b', a = some a' ∧ b = some b' ∧ f a' b' = e := by
  unfold two at h
  split at h
  · exact ⟨_, _, rfl, rfl, by simpa using h⟩
  · cases h

theorem three_some {f : Expr → Expr → Expr → Expr} {a b c : Option Expr} {e : Expr}
    (h : three f a b c = some e) :
    ∃ a' b' c', a = some a' ∧ b = some b' ∧ c = some c' ∧ f a' b' c' = e := by
  unfold three at h
  split at h
  · exact ⟨_, _, _, rfl, rfl, rfl, by simpa using h⟩
  · cases h

theorem varIn_eq {e : Expr} (h : varIn Y e = true) : ∃ y ∈ Y, e = .Variable y := by
  unfold varIn at h
  split at h
  · exact ⟨_, by simpa using h, rfl⟩
  · cases h

section
variable {P : Program} {a b : Expr}
open Inox.Bridge

theorem at_bool (h : Le (fevalA A noGraph O P n E2 b) (fevalA A noGraph O P m E1 a)) :
    Le (feval_boolA A noGraph O P n E2 b) (feval_boolA A noGraph O P m E1 a) := by
  rw [feval_boolA, feval_boolA]; le_step h; exact Le.refl _

theorem at_set (h : Le (fevalA A noGraph O P n E2 b) (fevalA A noGraph O P m E1 a)) :
    Le (feval_setA A noGraph O P n E2 b) (feval_setA A noGraph O P m E1 a) := by
  rw [feval_setA, feval_setA]; le_step h; exact Le.refl _

theorem at_int (h : Le (fevalA A noGraph O P n E2 b) (fevalA A noGraph O P m E1 a)) :
    Le (feval_intA A noGraph O P n E2 b) (feval_intA A noGraph O P m E1 a) := by
  rw [feval_intA, feval_intA]; le_step h; exact Le.refl _

theorem at_rm (h : Le (fevalA A noGraph O P n E2 b) (fevalA A noGraph O P m E1 a)) :
    Le (feval_rmA A noGraph O P n E2 b) (feval_rmA A noGraph O P m E1 a) := by
  rw [feval_rmA, feval_rmA]; le_step h; exact Le.refl _

theorem at_string (h : Le (fevalA A noGraph O P n E2 b) (fevalA A noGraph O P m E1 a)) :
    Le (feval_stringA A noGraph O P n E2 b) (feval_stringA A noGraph O P m E1 a) := by
  rw [feval_stringA, feval_stringA]; le_step h; exact Le.refl _

theorem at_bag (h : Le (fevalA A noGraph O P n E2 b) (fevalA A noGraph O P m E1 a)) :
    Le (feval_bagA A noGraph O P n E2 b) (feval_bagA A noGraph O P m E1 a) := by
  rw [feval_bagA, feval_bagA]; le_step h; exact Le.refl _
end

/-- An expression that `boolLit` reads has that value. -/
theorem boolLit_ok {G : Graph} {P : Program} {E : Env} {e : Expr} {b : Bool} (h : boolLit e = some b) :
    feval_boolA A G O P n E e = .Ok b := by
  unfold boolLit at h
  split at h <;> cases h <;> simp [feval_boolA, fevalA]

/-- Calls of functions without type arguments read no types. -/
theorem fcallA_nil {G : Graph} {P : Program} {f : Id} (t1 t2 : List TypeBinding) (vs : List Value) :
    fcallA A G O P n f [] t1 vs = fcallA A G O P n f [] t2 vs := by
  have : ∀ (xs : List Id) (t : List TypeBinding), bind_types xs [] t = [] := fun xs t => by
    cases xs <;> rfl
  rw [fcallA, fcallA]
  simp only [this]

/-- The variables that `atArgs` gives are parameters. -/
theorem atArgs_mem {callee : Bool → List Id → List Id → Expr → Option Expr} :
    ∀ {es : List Expr} {ps Y' B' : List Id} {l : List (Id × Expr)},
      atArgs fs cn ns nil callee ty Y B ps es = some (Y', B', l) → ∀ z, z ∈ Y' ∨ z ∈ B' → z ∈ ps
  | [], [], _, _, _, h, z, hz => by simp only [atArgs, Option.some.injEq, Prod.mk.injEq] at h; simp_all
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [atArgs] at h
  | e :: es, p :: ps, Y', B', l, h, z, hz => by
    simp only [atArgs] at h
    split at h
    · obtain ⟨⟨Y1, B1, l1⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      have := atArgs_mem h1 z
      simp only [List.mem_cons] at hz ⊢
      grind
    · split at h <;> cases h
      next h1 =>
      have := atArgs_mem h1 z
      simp only [List.mem_cons] at hz ⊢
      grind

set_option hygiene false in
/-- One step of the proof of `go_le`: the expressions are parts of the two. -/
macro "at_auto" : tactic => `(tactic| repeat' (first
  | exact Inox.Bridge.Le.refl _
  | exact Or.inl rfl
  | le_step h1 | le_step h2 | le_step h3
  | le_step (at_bool h1) | le_step (at_bool h2)
  | le_step (at_set h1) | le_step (at_set h2)
  | le_step (at_bag h1) | le_step (at_bag h2)
  | le_step (at_rm h1)
  | le_step (at_string h1) | le_step (at_string h2)
  | le_step (at_int h1) | le_step (at_int h2) | le_step (at_int h3)
  | le_step (hve _ _)
  | le_step (Inox.Bridge.le_set_insert hO hve)
  | le_step (Inox.Bridge.le_set_insert_all hO hve)
  | le_step (Inox.Bridge.le_set_contains' hO hve)
  | le_step (Inox.Bridge.le_subset' hO hve)
  | le_step (Inox.Bridge.le_set_filter hO hve)
  | le_step (Inox.Bridge.le_bag_get' hO hve)
  | le_step (Inox.Bridge.le_bag_set hve)
  | le_step (Inox.Bridge.le_bag_merge hO hve)
  | le_step (Inox.Bridge.le_bag_add_all hO hve)
  | le_step (Inox.Bridge.le_map_get' hO hve)
  | le_step (Inox.Bridge.le_map_put hve)
  | le_step (Inox.Bridge.le_map_remove hve)
  | le_step (Inox.Bridge.le_map_without hO hve)
  | le_step (Inox.Bridge.le_map_take hO hve)
  | exact h1 | exact h2 | exact h3
  | exact Inox.Bridge.le_map_get' hO hve
  | split))

variable (hO : O.Sound) (hA : Inox.FLocal.ALocal A) (hc : lookup_ctor cs cn = .Ok (.Constructor c0 s0 fields))
  (hnm : n ≤ m) {callee : Bool → List Id → List Id → Expr → Option Expr}
  (hcal : ∀ {ty Y B e e' E1 E2}, callee ty Y B e = some e' →
    AtRel cn fields tps vs ns nil ty Y B E1 E2 → 0 < m ∧ Inox.Bridge.Le (fevalA A noGraph O (.Program fs cs ss is fe ft) n E2 e')
      (fevalA A noGraph O (.Program fs cs ss is fe ft) (m - 1) E1 e))
include hO hA hc hnm hcal

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 4000000 in
mutual
/-- `go` keeps the value of an expression, unless its fuel runs out. -/
theorem go_le : ∀ (e : Expr) {ty : Bool} {Y B : List Id} {e' : Expr} {E1 E2 : Env},
    go fs cn ns nil callee ty Y B e = some e' → AtRel cn fields tps vs ns nil ty Y B E1 E2 →
    Inox.Bridge.Le (fevalA A noGraph O (.Program fs cs ss is fe ft) n E2 e')
      (fevalA A noGraph O (.Program fs cs ss is fe ft) m E1 e) := by
  intro e ty Y B e' E1 E2 h hE
  have hve : ∀ a b, Inox.Bridge.VeLe O (.Program fs cs ss is fe ft) n m a b :=
    Inox.Bridge.value_eq_mono_all hO hnm
  by_cases hkeep : (ty && (Joined.fvE e).all B.contains) = true
  · have : e = e' := by unfold go at h; simpa only [hkeep, ↓reduceIte, Option.some.injEq] using h
    subst this
    rw [Bool.and_eq_true, List.all_eq_true] at hkeep
    obtain ⟨t1, v1⟩ := E1
    obtain ⟨t2, v2⟩ := E2
    obtain rfl : t1 = t2 := hE.types hkeep.1
    rw [(Inox.FLocal.flocal_all hA _).1 e (Nat.lt_succ_self _) n t1 v2 v1 fun z hz =>
      (hE.same z (by simpa using hkeep.2 z (Joined.fvE_sound e hz))).symm]
    exact Inox.FMono.feval_mono_all hO hnm e _
  match e with
  | .Variable x =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h
    next hx =>
    rw [fevalA, fevalA, hE.same x (by simpa using hx)]
    exact Inox.Bridge.Le.refl _
  | .BooleanLiteral _
  | .IntegerLiteral _
  | .CharLiteral _
  | .UnitLiteral
  | .StringLiteral _
  | .BVLiteral _ _ _
  | .FractionLiteral _ _
  | .FPLiteral _ _ _ =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h; rw [fevalA, fevalA]; exact Inox.Bridge.Le.refl _
  | .Not a
  | .UMinus a
  | .StringLength a
  | .BVNot a
  | .BVUnsignedToSigned a
  | .BVSignedToUnsigned a
  | .BVToInt a
  | .FPUMinus a
  | .FPAbs a
  | .FPToReal a
  | .FPIsZero a
  | .FPIsInfinite a
  | .FPIsNaN a
  | .FPIsNegative a
  | .FPIsPositive a
  | .FPIsNormal a
  | .FPIsSubnormal a
  | .BVNarrowingCast a w
  | .BVWideningCast a w
  | .IntToBV w s a
  | .FPFromBinary w s a
  | .TupleSelect a i =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := go_le a ha hE
    rw [fevalA, fevalA]; at_auto
  | .Assume a b
  | .Equals a b
  | .StringConcat a b
  | .Plus a b
  | .Minus a b
  | .Times a b
  | .Division a b
  | .Remainder a b
  | .Modulo a b
  | .LessThan a b
  | .GreaterThan a b
  | .LessEquals a b
  | .GreaterEquals a b
  | .BVAnd a b
  | .BVOr a b
  | .BVXor a b
  | .BVShiftLeft a b
  | .BVAShiftRight a b
  | .BVLShiftRight a b
  | .FPEquals a b
  | .FPMax a b
  | .FPMin a b
  | .FPRound a b
  | .Sqrt a b
  | .FPLessThan a b
  | .FPGreaterThan a b
  | .FPLessEquals a b
  | .FPGreaterEquals a b
  | .SetAdd a b
  | .ElementOfSet a b
  | .SubsetOf a b
  | .SetIntersection a b
  | .SetUnion a b
  | .SetDifference a b
  | .BagAdd a b
  | .MultiplicityInBag a b
  | .BagIntersection a b
  | .BagUnion a b
  | .BagDifference a b
  | .MapApply a b
  | .FPCast w s a b
  | .FPToBV w s a b =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some h
    have h1 := go_le a ha hE
    have h2 := go_le b hb hE
    rw [fevalA, fevalA]; at_auto
  | .SubString a b c
  | .FPAdd a b c
  | .FPSub a b c
  | .FPMul a b c
  | .FPDiv a b c
  | .MapUpdated a b c
  | .MapMerge a b c =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a', b', c', ha, hb, hc', rfl⟩ := three_some h
    have h1 := go_le a ha hE
    have h2 := go_le b hb hE
    have h3 := go_le c hc' hE
    rw [fevalA, fevalA]; at_auto
  | .ADTSelector a f =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next hv =>
      obtain ⟨y, hy, rfl⟩ := varIn_eq hv
      split at h <;> cases h
      next hf =>
      rw [fevalA, fevalA, fevalA, hE.val y hy]
      simp only [hc, hE.flds f (by simpa using hf)]
      exact Inox.Bridge.Le.refl _
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := go_le a ha hE
      rw [fevalA, fevalA]; at_auto
  | .IsConstructor a c =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next hv =>
      obtain ⟨y, hy, rfl⟩ := varIn_eq hv
      cases h
      rw [fevalA, fevalA, fevalA, hE.val y hy]
      exact Inox.Bridge.Le.refl _
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := go_le a ha hE
      rw [fevalA, fevalA]; at_auto
  | .Let x v b =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    next hx =>
    split at h
    · next hv =>
      obtain ⟨y, hy, rfl⟩ := varIn_eq hv
      have h1 : fevalA A noGraph O (.Program fs cs ss is fe ft) m E1 (.Variable y) =
          .Ok (.ADTV cn tps vs) := by rw [fevalA]; exact hE.val y hy
      rw [fevalA.eq_def _ _ _ _ m]
      simp only [h1]
      exact go_le b h (hE.bindVal x)
    · obtain ⟨v', b', hv, hb, rfl⟩ := two_some h
      have h1 := go_le v hv hE
      rw [fevalA, fevalA]
      le_step h1
      exact go_le b hb (hE.bind (by simpa using hx) _)
  | .IfExpr c a b =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next hc' =>
      have h1 := (at_bool (go_le c hc' hE)).resolve_left (by simp [feval_boolA, fevalA])
      rw [fevalA.eq_def _ _ _ _ m]
      simp only [h1, feval_boolA, fevalA, ↓reduceDIte]
      exact go_le a h hE
    · next hc' =>
      have h1 := (at_bool (go_le c hc' hE)).resolve_left (by simp [feval_boolA, fevalA])
      rw [fevalA.eq_def _ _ _ _ m]
      simp only [h1, feval_boolA, fevalA, Bool.false_eq_true, ↓reduceDIte]
      exact go_le b h hE
    · obtain ⟨c', a', b', hc', ha, hb, rfl⟩ := three_some h
      have h1 := go_le c hc' hE
      have h2 := go_le a ha hE
      have h3 := go_le b hb hE
      rw [fevalA, fevalA]; at_auto
  | .Implies a b =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next ha =>
      cases h
      have h1 := (at_bool (go_le a ha hE)).resolve_left (by simp [feval_boolA, fevalA])
      rw [fevalA.eq_def _ _ _ _ m, fevalA.eq_def _ _ _ _ n]
      simp only [h1, feval_boolA, fevalA, Bool.false_eq_true, ↓reduceDIte]
      exact Inox.Bridge.Le.refl _
    · obtain ⟨a', b', ha, hb, rfl⟩ := two_some h
      have h1 := go_le a ha hE
      have h2 := go_le b hb hE
      rw [fevalA, fevalA]; at_auto
  | .And es =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fevalA, fevalA]
    exact (atBools_le es hs hE).1 rfl
  | .Or es =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fevalA, fevalA]
    exact (atBools_le es hs hE).2 rfl
  | .Tuple es =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := atList_le es hs hE
    rw [fevalA, fevalA]; at_auto
  | .Application f es =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h
    next f' es' hf hs =>
    have h1 := go_le f hf hE
    have h2 := atList_le es hs hE
    rw [fevalA, fevalA]
    le_step h1
    le_step h2
    exact Inox.FMono.fapply_mono_all hO hnm _ _
  | .ADT c tps' es =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    swap
    · cases h
    next ht =>
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := atList_le es hs hE
    rw [fevalA, fevalA]
    le_step h1
    rw [fconstructA, fconstructA, hE.types ht]
    dsimp only
    split
    · split
      · split
        · exact Inox.Bridge.Le.refl _
        · le_step (Inox.FMono.fcall_mono_all hO hnm _ _ _ _)
          exact Inox.Bridge.Le.refl _
      · exact Inox.Bridge.Le.refl _
      · exact Inox.Bridge.Le.refl _
    · exact Inox.Bridge.Le.refl _
    · exact Inox.Bridge.Le.refl _
  | .FiniteSet es T =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    swap
    · cases h
    next ht =>
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := atList_le es hs hE
    rw [fevalA, fevalA, hE.types ht]; at_auto
  | .FunctionInvocation g tps' es =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next es' hs =>
      cases h
      split at hs
      swap
      · cases hs
      next ht =>
      have h1 := atList_le es hs hE
      rw [fevalA, fevalA]
      le_step h1
      have : ∀ us, fcallA A noGraph O (.Program fs cs ss is fe ft) m g tps' (env_types E1) us =
          fcallA A noGraph O (.Program fs cs ss is fe ft) m g tps' (env_types E2) us := fun us => by
        rcases (Bool.or_eq_true _ _).mp ht with ht | ht
        · rw [hE.types ht]
        · obtain rfl := List.isEmpty_iff.mp ht
          exact fcallA_nil _ _ _
      rw [this]
      exact Inox.FMono.fcall_mono_all hO hnm _ _ _ _
    · split at h
      swap
      · cases h
      next g' tp ps pts res body hg =>
      split at h
      swap
      · cases h
      next hps =>
      split at h
      swap
      · cases h
      next Y' B' l ha =>
      obtain ⟨body', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      have hps2 : ∀ p ∈ ps, p ∉ ns ∧ p ∉ B := by simpa using hps.2
      rw [fevalA.eq_def _ _ _ _ m]
      dsimp only
      have hK : ∀ us, fcallA A noGraph O (.Program fs cs ss is fe ft) m g tps' (env_types E1) us =
          match bind_all ps us with
          | .Ok bs => if m ≤ 0 then .OutOfFuel else fevalA A noGraph O (.Program fs cs ss is fe ft) (m - 1)
              (.Env (bind_types tp tps' (env_types E1)) bs) body
          | .Stuck => if m ≤ 0 then .OutOfFuel else .Stuck
          | .OutOfFuel => .OutOfFuel := fun us => by
        rw [fcallA]
        simp only [hg]
        by_cases hm : m ≤ 0 <;> cases bind_all ps us <;> simp [hm]
      simp only [hK]
      refine atArgs_le es ha hE hps.1 hps2 fun bs vars2 hY hB hv => ?_
      have hrel : AtRel cn fields tps vs ns nil (nil && tps'.isEmpty) Y' B'
          (.Env (bind_types tp tps' (env_types E1)) bs) (.Env (env_types E2) vars2) := {
        val := hY
        flds := fun f hf => (hv f fun hp => (hps2 f hp).1 hf).trans (hE.flds f hf)
        same := hB
        types := fun ht => by
          rw [Bool.and_eq_true, List.isEmpty_iff] at ht
          obtain ⟨hn, rfl⟩ := ht
          show bind_types tp [] _ = env_types E2
          rw [hE.none hn]
          cases tp <;> rfl
        none := hE.none }
      obtain ⟨hm, h1⟩ := hcal hb hrel
      rw [ite_eq_right (by omega)]
      exact h1
  | .Lambda _ _ | .Forall _ _ | .UninterpretedCall _ _ _ | .Error | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero
  | .FiniteBag _ _ | .FiniteMap _ _ _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _
  | .PropEquals _ _ | .PropIf _ _ _ | .PropAssume _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _
  | .ExtSubsetOf _ _ | .FPFMA _ _ _ _ =>
    simp only [go, hkeep, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
/-- `atList` keeps the values of the expressions. -/
theorem atList_le : ∀ (es : List Expr) {ty : Bool} {Y B : List Id} {es' : List Expr} {E1 E2 : Env},
    atList fs cn ns nil callee ty Y B es = some es' → AtRel cn fields tps vs ns nil ty Y B E1 E2 →
    Inox.Bridge.Le (feval_listA A noGraph O (.Program fs cs ss is fe ft) n E2 es')
        (feval_listA A noGraph O (.Program fs cs ss is fe ft) m E1 es)
  | [], ty, Y, B, es', E1, E2, h, hE => by
    simp only [atList, Option.some.injEq] at h
    subst h
    simp only [feval_listA]
    exact .refl _
  | e :: es, ty, Y, B, es', E1, E2, h, hE => by
    simp only [atList] at h
    split at h <;> cases h
    next e' es' he hes =>
    have h1 := go_le e he hE
    have h2 := atList_le es hes hE
    rw [feval_listA, feval_listA]; at_auto
/-- `atBools` keeps the values of the conjunction, and of the disjunction. -/
theorem atBools_le : ∀ (es : List Expr) {stop ty : Bool} {Y B : List Id} {es' : List Expr} {E1 E2 : Env},
    atBools fs cn ns nil callee ty stop Y B es = some es' → AtRel cn fields tps vs ns nil ty Y B E1 E2 →
    (stop = false → Inox.Bridge.Le (feval_andA A noGraph O (.Program fs cs ss is fe ft) n E2 es')
        (feval_andA A noGraph O (.Program fs cs ss is fe ft) m E1 es)) ∧
      (stop = true → Inox.Bridge.Le (feval_orA A noGraph O (.Program fs cs ss is fe ft) n E2 es')
        (feval_orA A noGraph O (.Program fs cs ss is fe ft) m E1 es))
  | [], stop, ty, Y, B, es', E1, E2, h, hE => by
    simp only [atBools, Option.some.injEq] at h
    subst h
    simp only [feval_andA, feval_orA]
    exact ⟨fun _ => .refl _, fun _ => .refl _⟩
  | e :: es, stop, ty, Y, B, es', E1, E2, h, hE => by
    simp only [atBools] at h
    split at h
    · next e' he =>
      have h1 := at_bool (go_le e he hE)
      split at h
      · next hl =>
        cases h
        rw [boolLit_ok hl] at h1
        have h1 := h1.resolve_left (by simp)
        refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> subst hs
        · rw [feval_andA, feval_andA, feval_andA, boolLit_ok hl, h1]; exact .refl _
        · rw [feval_orA, feval_orA, feval_orA, boolLit_ok hl, h1]; exact .refl _
      · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h3, h4⟩ := atBools_le es hes hE
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · rw [feval_andA, feval_andA]
          le_step h1
          split
          · exact h3 hs
          · exact .refl _
        · rw [feval_orA, feval_orA]
          le_step h1
          split
          · exact .refl _
          · exact h4 hs
    · cases h
/-- `letsP` of the arguments of `atArgs` has the value of its body where its variables have the values
of the parameters. -/
theorem atArgs_le : ∀ (es : List Expr) {ty : Bool} {Y B ps Y' B' : List Id} {l : List (Id × Expr)}
    {E1 E2 : Env}, atArgs fs cn ns nil callee ty Y B ps es = some (Y', B', l) →
    AtRel cn fields tps vs ns nil ty Y B E1 E2 → ps.Nodup → (∀ p ∈ ps, p ∉ ns ∧ p ∉ B) →
    ∀ {q : Expr} {K : List Binding → Result Value} {S : Result Value},
    (∀ bs vars2, (∀ y ∈ Y', lookup_var bs y = .Ok (.ADTV cn tps vs)) →
      (∀ x ∈ B', lookup_var bs x = lookup_var vars2 x) →
      (∀ z, z ∉ ps → lookup_var vars2 z = lookup_var (env_vars E2) z) →
      Inox.Bridge.Le (fevalA A noGraph O (.Program fs cs ss is fe ft) n (.Env (env_types E2) vars2) q)
        (K bs)) →
    Inox.Bridge.Le (fevalA A noGraph O (.Program fs cs ss is fe ft) n E2 (letsP l q))
      (match feval_listA A noGraph O (.Program fs cs ss is fe ft) m E1 es with
      | .Ok us => match bind_all ps us with
        | .Ok bs => K bs
        | .Stuck => S
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel)
  | [], ty, Y, B, p :: ps, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [atArgs] at h
  | _ :: _, ty, Y, B, [], _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [atArgs] at h
  | [], ty, Y, B, [], Y', B', l, E1, E2, h, hE, _, _, q, K, S, hq => by
    simp only [atArgs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [feval_listA, bind_all, letsP]
    obtain ⟨t2, v2⟩ := E2
    exact hq [] v2 (fun _ h => by cases h) (fun _ h => by cases h) fun _ _ => rfl
  | e :: es, ty, Y, B, p :: ps, Y', B', l, E1, E2, h, hE, hn, hps, q, K, S, hq => by
    rw [List.nodup_cons] at hn
    simp only [atArgs] at h
    split at h
    · next hv =>
      obtain ⟨⟨Y1, B1, l1⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨y, hy, rfl⟩ := varIn_eq hv
      have ih := atArgs_le es h1 hE hn.2 (fun p hp => hps p (.tail _ hp)) (q := q)
        (K := fun bs => K (.Binding p (.ADTV cn tps vs) :: bs)) (S := S) fun bs vars2 hY hB hv => by
          have hne : ∀ z, z ∈ Y1 ∨ z ∈ B1 → z ≠ p := fun z hz e => hn.1 (e ▸ atArgs_mem h1 z hz)
          refine hq _ vars2 (fun z hz => ?_) (fun z hz => ?_) fun z hz => hv z fun h => hz (.tail _ h)
          · rw [lookup_var]
            split
            · rfl
            · next hzp => exact hY z ((List.mem_cons.mp hz).resolve_left hzp)
          · rw [lookup_var, dite_eq_right_of_eq_false (eq_false (hne z (.inr hz)))]
            exact hB z hz
      rw [feval_listA, fevalA, hE.val y hy]
      refine ih.imp_right fun h => Eq.trans ?_ h
      dsimp only
      cases feval_listA A noGraph O (.Program fs cs ss is fe ft) m E1 es with
      | Ok us => simp only [bind_all]; cases bind_all ps us <;> rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    · split at h <;> cases h
      next e' Y1 B1 l1 he h1 =>
      have hv := go_le e he hE
      rw [letsP, fevalA, feval_listA]
      le_step hv
      next v _ =>
      have hE' : AtRel cn fields tps vs ns nil ty Y B E1 (env_bind E2 p v) := {
        val := hE.val
        flds := fun f hf => by
          rw [lookup_bind_ne _ _ (fun e : f = p => (hps p List.mem_cons_self).1 (e ▸ hf))]
          exact hE.flds f hf
        same := fun z hz => by
          rw [lookup_bind_ne _ _ (fun e : z = p => (hps p List.mem_cons_self).2 (e ▸ hz))]
          exact hE.same z hz
        types := fun ht => by rw [env_types_bind]; exact hE.types ht
        none := fun ht => by rw [env_types_bind]; exact hE.none ht }
      have ih := atArgs_le es h1 hE' hn.2 (fun p hp => hps p (.tail _ hp)) (q := q)
        (K := fun bs => K (.Binding p v :: bs)) (S := S) fun bs vars2 hY hB hv => by
          have hne : ∀ z, z ∈ Y' ∨ z ∈ B1 → z ≠ p := fun z hz e => hn.1 (e ▸ atArgs_mem h1 z hz)
          rw [env_types_bind]
          refine hq _ vars2 (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
          · rw [lookup_var, dite_eq_right_of_eq_false (eq_false (hne z (.inl hz)))]
            exact hY z hz
          · rw [lookup_var]
            split
            · next hzp => subst hzp; rw [hv _ hn.1, lookup_bind_self]
            · next hzp => exact hB z ((List.mem_cons.mp hz).resolve_left hzp)
          · rw [hv z fun h => hz (.tail _ h), lookup_bind_ne _ _ fun e : z = p =>
              hz (e ▸ List.mem_cons_self)]
      refine ih.imp_right fun h => Eq.trans ?_ h
      cases feval_listA A noGraph O (.Program fs cs ss is fe ft) m E1 es with
      | Ok us => simp only [bind_all]; cases bind_all ps us <;> rfl
      | Stuck => rfl
      | OutOfFuel => rfl
end

end


/-- `atFields` keeps the value of an expression, with the fuel of the bodies that it reads. -/
theorem atFields_le {A : Asm} {O : Oracle} (hO : O.Sound) (hA : Inox.FLocal.ALocal A)
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {cn c0 s0 : Id} {fields : List Param}
    (hc : lookup_ctor cs cn = .Ok (.Constructor c0 s0 fields)) {tps : List Ty} {vs : List Value}
    {ns : List Id} {nil : Bool} {n : Int} (hn : 0 ≤ n) : ∀ (d : Nat) {ty : Bool} {Y B : List Id}
    {e e' : Expr} {E1 E2 : Env}, atFields fs cn ns nil d ty Y B e = some e' →
      AtRel cn fields tps vs ns nil ty Y B E1 E2 →
      Inox.Bridge.Le (fevalA A noGraph O (.Program fs cs ss is fe ft) n E2 e')
        (fevalA A noGraph O (.Program fs cs ss is fe ft) (n + d) E1 e)
  | 0, _, _, _, e, _, _, _, h, hE =>
    go_le hO hA hc (by omega) (fun h => by cases h) e h hE
  | d + 1, _, _, _, e, _, _, _, h, hE =>
    go_le hO hA hc (by omega) (fun h hE => ⟨by omega, by
      rw [show n + ((d + 1 : Nat) : Int) - 1 = n + d by omega]
      exact atFields_le hO hA hc hn d h hE⟩) e h hE

/-! ## The predicate of an invariant -/

/-- How deep the bodies of the functions that an invariant calls are read. -/
def invDepth : Nat := 8

/-- The type parameters of the invariant function `f`, and the predicate on the fields `ps` of the
constructor `cn` for it. -/
def invExpr (fs : List FunDef) (f cn : Id) (ps : List Param) : Option (List Id × Expr) :=
  match lookup_fun fs f with
  | .Ok (.FunDef _ tparams [y] _ _ body) =>
    if (param_ids ps).Nodup then
      (atFields fs cn (param_ids ps) tparams.isEmpty invDepth true [y] [] body).map (tparams, ·)
    else none
  | _ => none

/-- The parameters `ps`, of types in the type environment `t1`, with types that are the same in `t2`:
those that they stand for, where these mention nothing that `t2` binds. -/
def paramsAt (t1 t2 : List TypeBinding) : List Param → Option (List Param)
  | [] => some []
  | .Param x T :: ps => match Intended.resolveA t1 [T] with
    | [T'] => if sameClosed t1 T T' && sameClosed t2 T' T' then
        (paramsAt t1 t2 ps).map (.Param x T' :: ·) else none
    | _ => none

theorem paramsAt_ids {t1 t2 : List TypeBinding} : ∀ {ps ps' : List Param},
    paramsAt t1 t2 ps = some ps' → param_ids ps' = param_ids ps
  | [], _, h => by cases h; rfl
  | .Param x T :: ps, _, h => by
    simp only [paramsAt] at h
    split at h
    · split at h
      · obtain ⟨ps1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [param_ids, paramsAt_ids h1]
      · cases h
    · cases h

theorem paramsTyped_nil {O : Oracle} {P : Program} {vs : List Value} {E1 E2 : Env}
    (h : ParamsTyped O P E1 vs []) : ParamsTyped O P E2 vs [] := by
  cases vs with
  | nil => trivial
  | cons _ _ => simp [ParamsTyped] at h

theorem paramsAt_typed {O : Oracle} {P : Program} (hTW : O.Answered) {t1 t2 : List TypeBinding} :
    ∀ {ps ps' : List Param} {vs : List Value} {bs : List Binding}, paramsAt t1 t2 ps = some ps' →
      ParamsTyped O P (.Env t1 bs) vs ps → ParamsTyped O P (.Env t2 bs) vs ps'
  | [], _, vs, _, h, hp => by cases h; exact paramsTyped_nil hp
  | .Param x T :: ps, _, vs, bs, h, hp => by
    simp only [paramsAt] at h
    split at h
    · next T' _ =>
      split at h
      · next hs =>
        obtain ⟨ps1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [Bool.and_eq_true] at hs
        cases vs with
        | nil => simp [ParamsTyped] at hp
        | cons v vs =>
          refine ⟨?_, paramsAt_typed hTW h1 hp.2⟩
          rw [has_type_sameClosed hTW hs.2 bs [], ← has_type_sameClosed hTW hs.1 bs []]
          exact hp.1
      · cases h
    · cases h

/-- The bindings of the parameters `ps` to the values `vs`, the last one first, then `bs`. -/
def fieldBinds : List Binding → List Param → List Value → List Binding
  | bs, .Param x _ :: ps, v :: vs => fieldBinds (.Binding x v :: bs) ps vs
  | bs, _, _ => bs

/-- The variables of the parameters `ps`, of the kinds `ks` and of the types `As` of the query, whose
terms are `sel j`, `sel (j + 1)`, …, the last one first, then `ctx`. -/
def fieldCtx (sel : Nat → SmtTerm) : List CVar → Nat → List LK → List Param → List Ty → List CVar
  | ctx, j, k :: ks, .Param x T :: ps, A :: As =>
    fieldCtx sel (⟨x, k, T, A, sel j⟩ :: ctx) (j + 1) ks ps As
  | ctx, _, _, _, _ => ctx

theorem fieldBinds_ids : ∀ {ps ps' : List Param} {vs : List Value} {bs : List Binding},
    param_ids ps' = param_ids ps → fieldBinds bs ps' vs = fieldBinds bs ps vs
  | [], [], _, _, _ => rfl
  | [], .Param _ _ :: _, _, _, h | .Param _ _ :: _, [], _, _, h => by simp [param_ids] at h
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _ => by simp only [fieldBinds]
  | .Param x _ :: ps, .Param x' _ :: ps', v :: vs, bs, h => by
    simp only [param_ids, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [fieldBinds, fieldBinds_ids h]

theorem lookup_fieldBinds_out {f : Id} : ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
    f ∉ param_ids ps → lookup_var (fieldBinds bs ps vs) f = lookup_var bs f
  | [], _, _, _ => by simp only [fieldBinds]
  | .Param _ _ :: _, [], _, _ => by simp only [fieldBinds]
  | .Param x T :: ps, v :: vs, bs, h => by
    simp only [param_ids, List.mem_cons, not_or] at h
    rw [fieldBinds, lookup_fieldBinds_out h.2, lookup_var,
      dite_eq_right_of_eq_false (eq_false h.1)]

theorem lookup_fieldBinds {f : Id} : ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
    (param_ids ps).Nodup → ps.length = vs.length → f ∈ param_ids ps →
    lookup_var (fieldBinds bs ps vs) f = select_field ps vs f
  | [], _, _, _, _, h => by simp [param_ids] at h
  | .Param _ _ :: _, [], _, _, h, _ => by simp at h
  | .Param x T :: ps, v :: vs, bs, hn, hl, h => by
    simp only [param_ids, List.nodup_cons] at hn
    rw [fieldBinds, select_field]
    by_cases hx : x = f
    · subst hx
      simp [lookup_fieldBinds_out hn.1, lookup_var]
    · simp only [param_ids, List.mem_cons, Ne.symm hx, false_or] at h
      simp only [hx, ↓reduceDIte]
      exact lookup_fieldBinds hn.2 (by simpa using hl) h

section Sound
variable {O : Oracle}

theorem paramsTyped_length {P : Program} : ∀ {ps : List Param} {vs : List Value} {E : Env},
    ParamsTyped O P E vs ps → ps.length = vs.length
  | [], [], _, _ => rfl
  | .Param _ _ :: _, _ :: _, _, h => congrArg (· + 1) (paramsTyped_length h.2)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [ParamsTyped] at h

/-- The fields of a construction are the values of the variables of `fieldCtx`. -/
theorem ctxOk_fields [Bridge.FunTyping] [Bridge.FunCodes] {D : List Bridge.Data} {P : Program}
    {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel} {sel : Nat → SmtTerm}
    {tenv : List TypeBinding} :
    ∀ {ks : List LK} {ps : List Param} {As : List Ty} {ctx : List CVar} {bs : List Binding} {j : Nat}
      {vs ws : List Value}, CtxOk D O P K C CT M tenv ctx bs →
      ParamsTyped O P (.Env tenv bs) vs ps → VKs K C ks vs ws → VKs K C ks vs ws CT →
      List.Forall₂ (Bridge.HasV D) ws As →
      (∀ i w, ws[i]? = some w → __smtx_model_eval M (sel (j + i)) = Bridge.trV D w) →
      CtxOk D O P K C CT M tenv (fieldCtx sel ctx j ks ps As) (fieldBinds bs ps vs)
  | [], [], _, _, _, _, [], _, hc, _, _, _, _, _ => by simpa only [fieldCtx, fieldBinds] using hc
  | k :: ks, .Param x T :: ps, A :: As, ctx, bs, j, v :: vs, w :: ws, hc, hp, hk, hkc, .cons hA hAs,
      hs => by
    rw [fieldCtx, fieldBinds]
    refine ctxOk_fields (j := j + 1) ⟨rfl, ⟨w, hs 0 w rfl, hA, ⟨hp.1, hk.1⟩, hkc.1⟩, hc⟩ hp.2 hk.2 hkc.2
      hAs fun i w' hi => ?_
    rw [show j + 1 + i = j + (i + 1) by omega]
    exact hs (i + 1) w' (by simpa using hi)
  | [], _ :: _, _, _, _, _, [], _, _, h, _, _, _, _ | _ :: _, [], _, _, _, _, _ :: _, _, _, h, _, _, _, _
  | [], [], _, _, _, _, _ :: _, _, _, h, _, _, _, _ => by simp [ParamsTyped] at h
  | [], _ :: _, _, _, _, _, _ :: _, _, _, _, h, _, _, _ | _ :: _, _, _, _, _, _, [], _, _, _, h, _, _, _
  | _ :: _, _, _, _, _, _, _ :: _, [], _, _, h, _, _, _ => by simp [VKs] at h
  | _ :: _, _ :: _, [], _, _, _, _ :: _, _ :: _, _, _, _, _, h, _ => by cases h

/-- The invariant of a value holds where the predicate on its fields does. -/
theorem invariant_of_fields (hO : O.Sound) (hTW : O.Answered) {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality}
    {ft : FunctionTypes} {f cn c1 s1 : Id} {ps : List Param} {tparams : List Id}
    {p : Expr} (hp : invExpr fs f cn ps = some (tparams, p))
    (hc : lookup_ctor cs cn = .Ok (.Constructor c1 s1 ps))
    {vs : List Value} (hl : ps.length = vs.length) {tenv : List TypeBinding} {bs : List Binding}
    {args : List Ty} (h : Evs O (.Program fs cs ss is fe ft)
      (.Env (bind_types tparams args tenv) (fieldBinds bs ps vs)) p (.BoolV true)) (tps : List Ty) :
    O.invariant_holds (.Program fs cs ss is fe ft) f args tenv (.ADTV cn tps vs) = true := by
  unfold invExpr at hp
  split at hp
  swap
  · cases hp
  next f1 tparams' y _ _ body hf =>
  split at hp
  swap
  · cases hp
  next hn =>
  obtain ⟨p', hp, he⟩ := Option.map_eq_some_iff.mp hp
  cases he
  obtain ⟨n, h⟩ := h
  have hv : feval noGraph O (.Program fs cs ss is fe ft) (max n 0 + invDepth)
      (.Env (bind_types tparams args tenv) [.Binding y (.ADTV cn tps vs)]) body =
      .Ok (.BoolV true) := by
    refine (atFields_le (E1 := .Env (bind_types tparams args tenv) [.Binding y (.ADTV cn tps vs)])
      (E2 := .Env (bind_types tparams args tenv) (fieldBinds bs ps vs))
      hO Inox.FLocal.asmC_local hc (tps := tps) (vs := vs) (Int.le_max_right n 0)
      invDepth hp ⟨fun x hx => ?_, fun g hg => ?_, fun x hx => ?_, fun _ => rfl, fun ht => ?_⟩).ok
        (evs_mono hO (Int.le_max_left n 0) h)
    · obtain rfl := List.mem_singleton.mp hx
      simp [env_vars, lookup_var]
    · exact lookup_fieldBinds hn hl hg
    · cases hx
    · rw [List.isEmpty_iff.mp ht]; cases args <;> rfl
  have hcall : feval noGraph O (.Program fs cs ss is fe ft) (max n 0 + invDepth + 1)
      (.Env tenv [.Binding "inv" (.ADTV cn tps vs)])
      (.FunctionInvocation f args [.Variable "inv"]) = .Ok (.BoolV true) := by
    have h0 : ¬ max n 0 + (invDepth : Int) + 1 ≤ 0 := by omega
    show fevalA _ _ _ _ _ _ _ = _
    simp only [fevalA, feval_listA, env_vars, env_types, lookup_var, ↓reduceDIte, fcallA, h0, hf,
      bind_all]
    rw [show max n 0 + (invDepth : Int) + 1 - 1 = max n 0 + invDepth by omega]
    exact hv
  have hh := holds_of_feval hO hTW hcall
  exact hTW.answer_of_step (q := .invariant_holds _ _ _ _ _) fun qa hqa => by
    obtain ⟨E, hE, _, hs⟩ := (hTW.true_detC (.holds _ _ _) (by simp [Question.IsExt]) hh).unfold
    have hi := hs qa hqa.1 fun r γ e => hqa.2 r γ (hE r γ e)
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hi ⊢
    obtain ⟨fuel, r, hr⟩ := hi
    exact ⟨fuel, r, by simpa [eval_with, eval_list_with, lookup_var, env_vars, env_types] using hr⟩

end Sound

end Inox.TypedTerms

