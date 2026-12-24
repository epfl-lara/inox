/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.Lowered.Lower
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Expressions without the assumptions that hold

`dropG gs n e` is the expression `e` without the assumptions, and the premises of implications, whose
conditions, or all of whose conjuncts, are among `gs`, at the positions where `e` is evaluated in its own environment: outside
bindings, lambdas and quantifiers. Where the conditions `gs` are true, both have the same value
(`dropG_eval`). `asmConds n e` are the conditions of the assumptions at these positions, and
`impConds n e` the premises of the implications.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- The conjuncts of `e`, or `e`. -/
def condParts : Expr → List Expr
  | .And es => es
  | e => [e]

/-- `f` of the parts of `e` that are evaluated in the environment of `e`, for the operators that
the query is made of: the others, bindings and quantifiers among them, stay. -/
def mapParts (f : Expr → Expr) : Expr → Expr
  | .Assume a b => .Assume (f a) (f b)
  | .IfExpr c a b => .IfExpr (f c) (f a) (f b)
  | .Not a => .Not (f a)
  | .And es => .And (es.map f)
  | .Or es => .Or (es.map f)
  | .Implies a b => .Implies (f a) (f b)
  | .Equals a b => .Equals (f a) (f b)
  | .Application a es => .Application (f a) (es.map f)
  | .FunctionInvocation g tps es => .FunctionInvocation g tps (es.map f)
  | .ADT c tps es => .ADT c tps (es.map f)
  | .ADTSelector a x => .ADTSelector (f a) x
  | .IsConstructor a c => .IsConstructor (f a) c
  | .Plus a b => .Plus (f a) (f b)
  | .Minus a b => .Minus (f a) (f b)
  | .UMinus a => .UMinus (f a)
  | .Times a b => .Times (f a) (f b)
  | .LessThan a b => .LessThan (f a) (f b)
  | .GreaterThan a b => .GreaterThan (f a) (f b)
  | .LessEquals a b => .LessEquals (f a) (f b)
  | .GreaterEquals a b => .GreaterEquals (f a) (f b)
  | .SetAdd a b => .SetAdd (f a) (f b)
  | .ElementOfSet a b => .ElementOfSet (f a) (f b)
  | .SubsetOf a b => .SubsetOf (f a) (f b)
  | .SetUnion a b => .SetUnion (f a) (f b)
  | .MapApply a b => .MapApply (f a) (f b)
  | .MapUpdated a b c => .MapUpdated (f a) (f b) (f c)
  | e => e

/-- The parts of `e` that `mapParts` maps. -/
def guardPartsOf : Expr → List Expr
  | .Assume a b | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .MapApply a b => [a, b]
  | .IfExpr c a b | .MapUpdated c a b => [c, a, b]
  | .Not a | .ADTSelector a _ | .IsConstructor a _ | .UMinus a => [a]
  | .And es | .Or es | .FunctionInvocation _ _ es | .ADT _ _ es => es
  | .Application a es => a :: es
  | _ => []

/-- The operator of `e` only gives Booleans. -/
def onlyBool : Expr → Bool
  | .Not _ | .And _ | .Or _ | .Implies _ _ | .Equals _ _ => true
  | _ => false

/-- The condition `a` without its conjuncts that `gs` has, where others are left. -/
def dropConj (gs : List Expr) : Expr → Expr
  | .And es => match es.filter fun c => !gs.any (exprEq 1000 c) with
    | [] => .And es
    | [x] => x
    | x :: y :: l => .And (x :: y :: l)
  | a => a

/-- `e` without the assumptions that `gs` has the conditions of, nor the premises of implications that
`gs` has, or without the conjuncts of these that it has, `n` deep. -/
def dropG (gs : List Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .Assume a b =>
    if (condParts a).all fun c => gs.any (exprEq 1000 c) then dropG gs n b
    else .Assume (dropG gs n (dropConj gs a)) (dropG gs n b)
  | n + 1, .Implies a b =>
    if onlyBool b && (condParts a).all fun c => gs.any (exprEq 1000 c) then dropG gs n b
    else .Implies (dropG gs n (dropConj gs a)) (dropG gs n b)
  | n + 1, e => mapParts (dropG gs n) e

/-- The conjuncts of the conditions of the assumptions of `e`, `n` deep. -/
def asmConds : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => (match e with
      | .Assume a _ => condParts a
      | _ => []) ++ (guardPartsOf e).flatMap (asmConds n)

/-- The conjuncts of the premises of the implications of `e`, `n` deep. -/
def impConds : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => (match e with
      | .Implies a _ => condParts a
      | _ => []) ++ (guardPartsOf e).flatMap (impConds n)

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

theorem mapL_eval {f : Expr → Expr} (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) :
    ∀ es, feval_listA A G O P n env (es.map f) = feval_listA A G O P n env es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, feval_listA, h, mapL_eval h es]

theorem mapL_and {f : Expr → Expr} (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) :
    ∀ es, feval_andA A G O P n env (es.map f) = feval_andA A G O P n env es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, feval_andA, feval_boolA, h, mapL_and h es]

theorem mapL_or {f : Expr → Expr} (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) :
    ∀ es, feval_orA A G O P n env (es.map f) = feval_orA A G O P n env es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, feval_orA, feval_boolA, h, mapL_or h es]

/-- An expression has the value of the one with the same operator whose parts have the values of
its own. -/
theorem mapParts_eval {f : Expr → Expr}
    (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) (e : Expr) :
    fevalA A G O P n env (mapParts f e) = fevalA A G O P n env e := by
  cases e <;> simp only [mapParts] <;>
    simp only [fevalA, feval_boolA, feval_setA, h, mapL_eval h, mapL_and h, mapL_or h]

/-- A condition whose conjuncts are true is true. -/
theorem condParts_true {a : Expr}
    (h : ∀ c ∈ condParts a, fevalA A G O P n env c = .Ok (.BoolV true)) :
    feval_boolA A G O P n env a = .Ok true := by
  have hand : ∀ es : List Expr, (∀ c ∈ es, fevalA A G O P n env c = .Ok (.BoolV true)) →
      feval_andA A G O P n env es = .Ok (.BoolV true) := by
    intro es
    induction es with
    | nil => intro _; simp [feval_andA]
    | cons e es ih =>
      intro h
      simp [feval_andA, feval_boolA, h e (.head _), ih fun c hc => h c (.tail _ hc)]
  unfold condParts at h
  split at h
  · simp [feval_boolA, fevalA, hand _ h]
  · simp [feval_boolA, h a (.head _)]

/-- A conjunction without some of its conjuncts that are true has the same value. -/
theorem and_filter {p : Expr → Bool} : ∀ {es : List Expr},
    (∀ c ∈ es, p c = false → fevalA A G O P n env c = .Ok (.BoolV true)) →
      feval_andA A G O P n env (es.filter p) = feval_andA A G O P n env es
  | [], _ => rfl
  | e :: es, h => by
    have ih := and_filter (es := es) fun c hc => h c (.tail _ hc)
    cases hp : p e with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), ih]
      simp only [feval_andA, feval_boolA, h e (.head _) hp, dite_true]
    | true => rw [List.filter_cons_of_pos hp]; simp only [feval_andA, ih]

/-- A condition without some of its conjuncts that are true is as true. -/
theorem dropConj_bool {gs : List Expr} (hg : ∀ g ∈ gs, fevalA A G O P n env g = .Ok (.BoolV true))
    (a : Expr) : feval_boolA A G O P n env (dropConj gs a) = feval_boolA A G O P n env a := by
  unfold dropConj
  split
  · next es =>
    have h := and_filter (A := A) (G := G) (O := O) (P := P) (n := n) (env := env)
      (p := fun c => !gs.any (exprEq 1000 c)) (es := es) fun c _ hc => by
        obtain ⟨g, hgm, he⟩ := List.any_eq_true.mp (by simpa using hc)
        rw [exprEq_eq _ _ _ he]
        exact hg g hgm
    split
    · rfl
    · next x hx =>
      rw [hx] at h
      simp only [feval_boolA, fevalA, ← h, feval_andA]
      cases fevalA A G O P n env x with
      | Ok v => cases v with
        | BoolV b => cases b <;> rfl
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    · next x y l hx =>
      rw [hx] at h
      simp only [feval_boolA, fevalA, h]
  · rfl

/-- The values of an expression of `onlyBool` are Booleans. -/
theorem onlyBool_ok {e : Expr} (h : onlyBool e = true) {v : Value}
    (hv : fevalA A G O P n env e = .Ok v) : ∃ c, v = .BoolV c := by
  unfold onlyBool at h
  split at h
  · rw [fevalA] at hv; repeat' split at hv
    all_goals first | (cases hv; exact ⟨_, rfl⟩) | cases hv
  · rw [fevalA] at hv; exact Inox.Lowered.feval_and_bool _ hv
  · rw [fevalA] at hv; exact Inox.Lowered.feval_or_bool _ hv
  · rw [fevalA] at hv; repeat' split at hv
    all_goals first | (cases hv; exact ⟨_, rfl⟩) | cases hv
  · rw [fevalA] at hv; repeat' split at hv
    all_goals first | (cases hv; exact ⟨_, rfl⟩) | cases hv
  · cases h

/-- An implication whose premise is true has the value of its conclusion, where that is a Boolean. -/
theorem implies_eval {a b : Expr} (ha : feval_boolA A G O P n env a = .Ok true)
    (hb : onlyBool b = true) : fevalA A G O P n env (.Implies a b) = fevalA A G O P n env b := by
  rw [fevalA]
  simp only [ha, dite_true, feval_boolA]
  cases h : fevalA A G O P n env b with
  | Ok v => obtain ⟨c, rfl⟩ := onlyBool_ok hb h; rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- Without the assumptions of conditions that are true, nor premises that are, an expression has the same value. -/
theorem dropG_eval {gs : List Expr} (hg : ∀ g ∈ gs, fevalA A G O P n env g = .Ok (.BoolV true)) :
    ∀ k e, fevalA A G O P n env (dropG gs k e) = fevalA A G O P n env e
  | 0, e => rfl
  | k + 1, e => by
    have ih := dropG_eval hg k
    unfold dropG
    split
    · cases ‹_ = 0›
    · next k' a b hk =>
      cases hk
      split
      · next ha =>
        have := condParts_true (A := A) (G := G) (O := O) (P := P) (n := n) (env := env) (a := a)
          fun c hc => by
            obtain ⟨g, hgm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha c hc)
            rw [exprEq_eq _ _ _ he]
            exact hg g hgm
        rw [ih]
        simp [fevalA, this]
      · rw [show Expr.Assume (dropG gs k (dropConj gs a)) (dropG gs k b) =
          mapParts (dropG gs k) (.Assume (dropConj gs a) b) from rfl, mapParts_eval ih]
        simp only [fevalA, dropConj_bool hg]
    · next k' a b hk =>
      cases hk
      split
      · next hc =>
        rw [Bool.and_eq_true] at hc
        have ha := hc.2
        have := condParts_true (A := A) (G := G) (O := O) (P := P) (n := n) (env := env) (a := a)
          fun c hc => by
            obtain ⟨g, hgm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha c hc)
            rw [exprEq_eq _ _ _ he]
            exact hg g hgm
        rw [ih]
        exact (implies_eval this hc.1).symm
      · rw [show Expr.Implies (dropG gs k (dropConj gs a)) (dropG gs k b) =
          mapParts (dropG gs k) (.Implies (dropConj gs a) b) from rfl, mapParts_eval ih]
        simp only [fevalA, dropConj_bool hg]
    · next k' _ hk =>
      cases (Nat.succ.inj ‹k + 1 = _›)
      exact mapParts_eval ih _

end

end Inox.Joined
