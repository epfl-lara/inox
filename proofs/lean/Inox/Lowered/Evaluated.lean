/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.Lowered.Kinds
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# What an expression evaluates

Where an expression has a value, so do the operands that it evaluates: all of those of a strict
operation, and those of the branches of a connective or a conditional that their conditions reach.
`evaluates K a e` says that `e` evaluates `a` where the expressions `K` hold (`evaluates_ok`), at any
depth and through every operation.

A query of partial functions pairs an expression with a term `m` that says where it has no value,
made of the failures of the applications that the expression evaluates, under the conditions of their
paths. `noFail` checks that `m` is false where the expression has a value (`noFail_false`).
-/

namespace Inox.Lowered.Evaluated

open Inox.Semantics Inox.Bridge

/-- Whether `e` has the value `b` where the expressions `K` hold. -/
def known (K : List Expr) (b : Bool) (e : Expr) : Bool :=
  K.any (exprEq 1000 (if b then e else .Not e)) || match e with
    | .BooleanLiteral c => b == c
    | .Not e => known K (!b) e
    | _ => false

/-- The operands of a conjunction that it evaluates, where `K` hold. -/
def andKids (K : List Expr) : List Expr → List Expr
  | [] => []
  | e :: es => e :: if known K true e then andKids K es else []

/-- The operands of a disjunction that it evaluates, where `K` hold. -/
def orKids (K : List Expr) : List Expr → List Expr
  | [] => []
  | e :: es => e :: if known K false e then orKids K es else []

/-- The operands that `e` evaluates where `K` hold. -/
def kidsAt (K : List Expr) : Expr → List Expr
  | .Assume p b => [p, b]
  | .Let _ v _ => [v]
  | .Application f es => f :: es
  | .UninterpretedCall _ _ es => es
  | .FunctionInvocation _ _ es => es
  | .IfExpr c a b =>
    c :: if known K true c then [a] else if known K false c then [b] else []
  | .ADT _ _ es => es
  | .IsConstructor a _ => [a]
  | .ADTSelector a _ => [a]
  | .Equals a b => [a, b]
  | .And es => andKids K es
  | .Or es => orKids K es
  | .Implies a b => a :: if known K true a then [b] else []
  | .Not a => [a]
  | .StringConcat a b => [a, b]
  | .SubString a b c => [a, b, c]
  | .StringLength a => [a]
  | .Plus a b => [a, b]
  | .Minus a b => [a, b]
  | .UMinus a => [a]
  | .Times a b => [a, b]
  | .Division a b => [a, b]
  | .Remainder a b => [a, b]
  | .Modulo a b => [a, b]
  | .LessThan a b => [a, b]
  | .GreaterThan a b => [a, b]
  | .LessEquals a b => [a, b]
  | .GreaterEquals a b => [a, b]
  | .BVNot a => [a]
  | .BVAnd a b => [a, b]
  | .BVOr a b => [a, b]
  | .BVXor a b => [a, b]
  | .BVShiftLeft a b => [a, b]
  | .BVAShiftRight a b => [a, b]
  | .BVLShiftRight a b => [a, b]
  | .BVNarrowingCast a _ => [a]
  | .BVWideningCast a _ => [a]
  | .BVUnsignedToSigned a => [a]
  | .BVSignedToUnsigned a => [a]
  | .BVToInt a => [a]
  | .IntToBV _ _ a => [a]
  | .Tuple es => es
  | .TupleSelect a _ => [a]
  | .FiniteSet es _ => es
  | .SetAdd a b => [a, b]
  | .ElementOfSet a b => [a, b]
  | .SubsetOf a b => [a, b]
  | .SetIntersection a b => [a, b]
  | .SetUnion a b => [a, b]
  | .SetDifference a b => [a, b]
  | .BagAdd a b => [a, b]
  | .MultiplicityInBag a b => [a, b]
  | .BagIntersection a b => [a, b]
  | .BagUnion a b => [a, b]
  | .BagDifference a b => [a, b]
  | .MapApply a b => [a, b]
  | .MapUpdated a b c => [a, b, c]
  | .MapMerge a b c => [a, b, c]
  | _ => []

/-- Whether `e` evaluates `a` where `K` hold, `n` deep. -/
def evaluates (K : List Expr) (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprEq 1000 a e || (kidsAt K e).any (evaluates K a n)

/-- The operands that `e` evaluates as conditions where `K` hold: their values are Booleans. -/
def condsAt (K : List Expr) : Expr → List Expr
  | .Assume p _ => [p]
  | .IfExpr c _ _ => [c]
  | .And es => andKids K es
  | .Or es => orKids K es
  | .Implies a b => a :: if known K true a then [b] else []
  | .Not a => [a]
  | _ => []

/-- Whether `e` evaluates `a` as a condition where `K` hold, `n` deep. -/
def evaluatesCond (K : List Expr) (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (condsAt K e).any (exprEq 1000 a) || (kidsAt K e).any (evaluatesCond K a n)

/-- Whether `a` has a Boolean value where `e` has a value and `K` hold: as it is built of conditions
that `e` evaluates. -/
def condOf (K : List Expr) (e : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, a => known K true a || known K false a || evaluatesCond K a 1000 e || match a with
    | .Not a => condOf K e n a
    | .And [] | .Or [] => true
    | .And (a :: es) => condOf K e n a && condOf (a :: K) e n (.And es)
    | .Or (a :: es) => condOf K e n a && condOf (.Not a :: K) e n (.Or es)
    | _ => false

/-- Whether `e` holds as `low` says that it does, or that its conjuncts do, `n` deep. -/
def lowHolds (low : Expr → Bool) : Nat → Expr → Bool
  | _, .BooleanLiteral true => true
  | n + 1, .And es => es.all (lowHolds low n) || low (.And es)
  | _, e => low e

/-- Whether `m`, which says where an expression that is lowered to `b` has no value, is false where
`b` has one and `K` hold: `low` says that an expression of the query holds then, and `nf` gives the
function `g` for the one that holds of the arguments at which `g` has no value. -/
def noFail (low : Expr → Bool) (nf : Id → Option Id) (b : Expr) : Nat → List Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, K, m => known K false m || match m with
    | .Not q => low q
    | .And (a :: ms) => noFail low nf b n K a ||
        (condOf K b 1000 a || lowHolds low 100 a) && noFail low nf b n (a :: K) (.And ms)
    | .Or [] => true
    | .Or (a :: ms) => noFail low nf b n K a && noFail low nf b n K (.Or ms)
    | .IfExpr c x y => condOf K b 1000 c && noFail low nf b n (c :: K) x &&
        noFail low nf b n (.Not c :: K) y
    | .FunctionInvocation f _ es => match nf f with
      | some g => evaluates K (.FunctionInvocation g [] es) 1000 b
      | none => false
    | _ => false

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}

theorem bool_ok {e : Expr} {b : Bool} :
    feval_boolA A G O P f env e = .Ok b ↔ fevalA A G O P f env e = .Ok (.BoolV b) := by
  constructor
  · intro h
    rw [feval_boolA] at h
    split at h
    · next v hv =>
      split at h
      · cases h; exact hv
      · cases h
    · cases h
    · cases h
  · intro h
    rw [feval_boolA, h]

theorem not_ok {e : Expr} {b : Bool} :
    fevalA A G O P f env (.Not e) = .Ok (.BoolV b) ↔
      fevalA A G O P f env e = .Ok (.BoolV (!b)) := by
  rw [← bool_ok (e := e)]
  simp only [fevalA]
  cases feval_boolA A G O P f env e with
  | Ok a => cases a <;> cases b <;> simp
  | Stuck => simp
  | OutOfFuel => simp

/-- What `known` says of an expression. -/
theorem known_ok {K : List Expr} (hK : ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true)) :
    ∀ (e : Expr) (b : Bool), known K b e = true → fevalA A G O P f env e = .Ok (.BoolV b)
  | e, b, h => by
    unfold known at h
    rcases Bool.or_eq_true_iff.mp h with h' | h'
    · obtain ⟨k, hk, he⟩ := List.any_eq_true.mp h'
      have := hK k hk
      rw [← exprEq_eq _ _ _ he] at this
      cases b with
      | true => simpa using this
      | false => exact not_ok.mp (by simpa using this)
    · clear h
      split at h'
      · next c =>
        obtain rfl := beq_iff_eq.mp h'
        simp only [fevalA]
      · next e => exact not_ok.mpr (known_ok hK e _ h')
      · cases h'

theorem ex_bool {e : Expr} {b : Bool} (h : feval_boolA A G O P f env e = .Ok b) :
    ∃ v, fevalA A G O P f env e = .Ok v := ⟨_, bool_ok.mp h⟩

theorem ex_int {e : Expr} {b : Int} (h : feval_intA A G O P f env e = .Ok b) :
    ∃ v, fevalA A G O P f env e = .Ok v := by
  rw [feval_intA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ex_string {e : Expr} {b : List Int} (h : feval_stringA A G O P f env e = .Ok b) :
    ∃ v, fevalA A G O P f env e = .Ok v := by
  rw [feval_stringA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ex_set {e : Expr} {b : Value} (h : feval_setA A G O P f env e = .Ok b) :
    ∃ v, fevalA A G O P f env e = .Ok v := by
  rw [feval_setA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ex_bag {e : Expr} {b : Value} (h : feval_bagA A G O P f env e = .Ok b) :
    ∃ v, fevalA A G O P f env e = .Ok v := by
  rw [feval_bagA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ex_list : ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P f env es = .Ok vs →
    ∀ k ∈ es, ∃ v, fevalA A G O P f env k = .Ok v
  | [], _, _, k, hk => absurd hk List.not_mem_nil
  | a :: es, vs, h, k, hk => by
    rw [feval_listA] at h
    split at h
    · next va ha =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨va, ha⟩
        · exact ex_list hws k hk
      · cases h
      · cases h
    · cases h
    · cases h

theorem andKids_ok {K : List Expr} (hK : ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true)) :
    ∀ {es : List Expr} {v : Value}, feval_andA A G O P f env es = .Ok v →
      ∀ k ∈ andKids K es, ∃ b, fevalA A G O P f env k = .Ok (.BoolV b)
  | [], _, _, k, hk => absurd hk List.not_mem_nil
  | a :: es, v, h, k, hk => by
    rw [feval_andA] at h
    unfold andKids at hk
    split at h
    · next b hb =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨_, bool_ok.mp hb⟩
      split at hk
      · next hkn =>
        have := (bool_ok.mpr (known_ok hK a true hkn)).symm.trans hb
        cases this
        exact andKids_ok hK (by simpa using h) k hk
      · cases hk
    · cases h
    · cases h

theorem orKids_ok {K : List Expr} (hK : ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true)) :
    ∀ {es : List Expr} {v : Value}, feval_orA A G O P f env es = .Ok v →
      ∀ k ∈ orKids K es, ∃ b, fevalA A G O P f env k = .Ok (.BoolV b)
  | [], _, _, k, hk => absurd hk List.not_mem_nil
  | a :: es, v, h, k, hk => by
    rw [feval_orA] at h
    unfold orKids at hk
    split at h
    · next b hb =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨_, bool_ok.mp hb⟩
      split at hk
      · next hkn =>
        have := (bool_ok.mpr (known_ok hK a false hkn)).symm.trans hb
        cases this
        exact orKids_ok hK (by simpa using h) k hk
      · cases hk
    · cases h
    · cases h

/-- Closes the goal that an operand has a value with that of its evaluation. -/
local macro "operand" : tactic => `(tactic| first
  | exact ⟨_, ‹_›⟩
  | exact ex_bool ‹_›
  | exact ex_int ‹_›
  | exact ex_string ‹_›
  | exact ex_set ‹_›
  | exact ex_bag ‹_›)

/-- Evaluates the operands of a strict operation, whose evaluation `h` is, for the one of `hk`. -/
local macro "operands" h:ident hk:ident : tactic => `(tactic| (
  simp only [fevalA] at $h:ident
  split at $h:ident
  · first
    | exact ex_list ‹_› _ $hk
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at $hk:ident
       first
       | (subst $hk; operand)
       | (split at $h:ident
          · first
            | (rcases $hk:ident with hq | hq <;> (subst hq; operand))
            | (split at $h:ident
               · rcases $hk:ident with hq | hq | hq <;> (subst hq; operand)
               · cases $h:ident
               · cases $h:ident)
          · cases $h:ident
          · cases $h:ident))
  · cases $h:ident
  · cases $h:ident))

/-- Where an expression has a value and `K` hold, the operands that it evaluates have one. -/
theorem kidsAt_ok {K : List Expr} (hK : ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true))
    {e : Expr} {v : Value} (h : fevalA A G O P f env e = .Ok v) :
    ∀ k ∈ kidsAt K e, ∃ w, fevalA A G O P f env k = .Ok w := by
  intro k hk
  cases e
  case Assume p b =>
    simp only [kidsAt, List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at h
    split at h
    · next c hc =>
      split at h
      · rcases hk with rfl | rfl
        · exact ex_bool hc
        · exact ⟨_, h⟩
      · cases h
    · cases h
    · cases h
  case Application g es =>
    simp only [kidsAt] at hk
    simp only [fevalA] at h
    split at h
    · next w hw =>
      split at h
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨_, hw⟩
        · exact ex_list ‹_› _ hk
      · cases h
      · cases h
    · cases h
    · cases h
  case IfExpr c a b =>
    simp only [kidsAt] at hk
    simp only [fevalA] at h
    split at h
    · next q hq =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ex_bool hq
      split at hk
      · next hkn =>
        cases (bool_ok.mpr (known_ok hK c true hkn)).symm.trans hq
        obtain rfl := List.mem_singleton.mp hk
        exact ⟨v, by simpa using h⟩
      · split at hk
        · next hkn =>
          cases (bool_ok.mpr (known_ok hK c false hkn)).symm.trans hq
          obtain rfl := List.mem_singleton.mp hk
          exact ⟨v, by simpa using h⟩
        · cases hk
    · cases h
    · cases h
  case Implies a b =>
    simp only [kidsAt] at hk
    simp only [fevalA] at h
    split at h
    · next q hq =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ex_bool hq
      split at hk
      · next hkn =>
        cases (bool_ok.mpr (known_ok hK a true hkn)).symm.trans hq
        obtain rfl := List.mem_singleton.mp hk
        simp only [↓reduceDIte] at h
        split at h
        · exact ex_bool ‹_›
        · cases h
        · cases h
      · cases hk
    · cases h
    · cases h
  case And es =>
    obtain ⟨b, hb⟩ := andKids_ok hK (by simpa only [fevalA] using h) k hk
    exact ⟨_, hb⟩
  case Or es =>
    obtain ⟨b, hb⟩ := orKids_ok hK (by simpa only [fevalA] using h) k hk
    exact ⟨_, hb⟩
  all_goals first
    | exact absurd hk List.not_mem_nil
    | (simp only [kidsAt] at hk; operands h hk)

/-- Where an expression has a value and `K` hold, what it evaluates has one. -/
theorem evaluates_ok {K : List Expr} (hK : ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true))
    {a : Expr} : ∀ {n : Nat} {e : Expr} {v : Value}, evaluates K a n e = true →
      fevalA A G O P f env e = .Ok v → ∃ w, fevalA A G O P f env a = .Ok w
  | 0, _, _, h, _ => by cases h
  | n + 1, e, v, h, hv => by
    unfold evaluates at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨v, by rw [exprEq_eq _ _ _ h]; exact hv⟩
    · obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
      obtain ⟨w, hw⟩ := kidsAt_ok hK hv k hk
      exact evaluates_ok hK h hw

/-- Where an expression has a value and `K` hold, the conditions that it evaluates have Boolean
values. -/
theorem condsAt_ok {K : List Expr} (hK : ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true))
    {e : Expr} {v : Value} (h : fevalA A G O P f env e = .Ok v) :
    ∀ k ∈ condsAt K e, ∃ b, fevalA A G O P f env k = .Ok (.BoolV b) := by
  intro k hk
  cases e
  case Assume p b =>
    obtain rfl := List.mem_singleton.mp hk
    simp only [fevalA] at h
    split at h
    · exact ⟨_, bool_ok.mp ‹_›⟩
    · cases h
    · cases h
  case IfExpr c a b =>
    obtain rfl := List.mem_singleton.mp hk
    simp only [fevalA] at h
    split at h
    · exact ⟨_, bool_ok.mp ‹_›⟩
    · cases h
    · cases h
  case Not a =>
    obtain rfl := List.mem_singleton.mp hk
    simp only [fevalA] at h
    split at h
    · exact ⟨_, bool_ok.mp ‹_›⟩
    · cases h
    · cases h
  case Implies a b =>
    simp only [condsAt] at hk
    simp only [fevalA] at h
    split at h
    · next q hq =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨_, bool_ok.mp hq⟩
      split at hk
      · next hkn =>
        cases (bool_ok.mpr (known_ok hK a true hkn)).symm.trans hq
        obtain rfl := List.mem_singleton.mp hk
        simp only [↓reduceDIte] at h
        split at h
        · exact ⟨_, bool_ok.mp ‹_›⟩
        · cases h
        · cases h
      · cases hk
    · cases h
    · cases h
  case And es => exact andKids_ok hK (by simpa only [fevalA] using h) k hk
  case Or es => exact orKids_ok hK (by simpa only [fevalA] using h) k hk
  all_goals exact absurd hk List.not_mem_nil

theorem evaluatesCond_ok {K : List Expr}
    (hK : ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true)) {a : Expr} :
    ∀ {n : Nat} {e : Expr} {v : Value}, evaluatesCond K a n e = true →
      fevalA A G O P f env e = .Ok v → ∃ b, fevalA A G O P f env a = .Ok (.BoolV b)
  | 0, _, _, h, _ => by cases h
  | n + 1, e, v, h, hv => by
    unfold evaluatesCond at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
      rw [exprEq_eq _ _ _ h]
      exact condsAt_ok hK hv k hk
    · obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
      obtain ⟨w, hw⟩ := kidsAt_ok hK hv k hk
      exact evaluatesCond_ok hK h hw

/-- What `condOf` accepts has a Boolean value. -/
theorem condOf_ok {e : Expr} {v : Value} (hv : fevalA A G O P f env e = .Ok v) :
    ∀ {n : Nat} {K : List Expr} {a : Expr},
      (∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true)) → condOf K e n a = true →
      ∃ b, fevalA A G O P f env a = .Ok (.BoolV b)
  | 0, _, _, _, h => by cases h
  | n + 1, K, a, hK, h => by
    unfold condOf at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨_, known_ok hK _ _ h⟩
    · exact ⟨_, known_ok hK _ _ h⟩
    · exact evaluatesCond_ok hK h hv
    split at h
    · next a =>
      obtain ⟨b, hb⟩ := condOf_ok hv hK h
      exact ⟨!b, not_ok.mpr (by simpa using hb)⟩
    · exact ⟨true, by simp only [fevalA, feval_andA]⟩
    · exact ⟨false, by simp only [fevalA, feval_orA]⟩
    · next a es =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨b, hb⟩ := condOf_ok hv hK h1
      simp only [fevalA, feval_andA, bool_ok.mpr hb]
      cases b with
      | false => exact ⟨false, by simp⟩
      | true =>
        obtain ⟨c, hc⟩ := condOf_ok hv (List.forall_mem_cons.mpr ⟨hb, hK⟩) h2
        exact ⟨c, by simpa only [fevalA, dite_true] using hc⟩
    · next a es =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨b, hb⟩ := condOf_ok hv hK h1
      simp only [fevalA, feval_orA, bool_ok.mpr hb]
      cases b with
      | true => exact ⟨true, by simp⟩
      | false =>
        obtain ⟨c, hc⟩ := condOf_ok hv (List.forall_mem_cons.mpr ⟨not_ok.mpr hb, hK⟩) h2
        exact ⟨c, by simpa only [fevalA, Bool.false_eq_true, dite_false] using hc⟩
    · cases h

/-- The function `f` doesn't hold of the arguments at which `g` has a value. -/
def FailsOf (G : Graph) (f g : Id) : Prop :=
  ∃ gg ff, G g = some gg ∧ G f = some ff ∧ ∀ vs v, gg vs = .Ok v → ff vs = .Ok (.BoolV false)

/-- `e` has the value `v` with enough fuel. -/
def Evs (A : Asm) (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) (v : Value) : Prop :=
  ∃ B : Int, ∀ f, B ≤ f → fevalA A G O P f env e = .Ok v

theorem evs_of (hO : O.Sound) {e : Expr} {v : Value} (h : fevalA A G O P f env e = .Ok v) :
    Evs A G O P env e v :=
  ⟨f, fun _ hf => (Inox.FMono.feval_mono_all hO hf e env).ok h⟩

theorem evs_all {K : List Expr} (hK : ∀ k ∈ K, Evs A G O P env k (.BoolV true)) :
    ∃ B : Int, ∀ f, B ≤ f → ∀ k ∈ K, fevalA A G O P f env k = .Ok (.BoolV true) := by
  induction K with
  | nil => exact ⟨0, fun _ _ _ h => absurd h List.not_mem_nil⟩
  | cons k K ih =>
    obtain ⟨B1, h1⟩ := hK k List.mem_cons_self
    obtain ⟨B2, h2⟩ := ih fun k h => hK k (List.mem_cons_of_mem _ h)
    exact ⟨max B1 B2, fun f hf => List.forall_mem_cons.mpr ⟨h1 f (by omega), h2 f (by omega)⟩⟩

theorem lowHolds_ok {low : Expr → Bool}
    (hl : ∀ q, low q = true → Evs A G O P env q (.BoolV true)) :
    ∀ (n : Nat) (e : Expr), lowHolds low n e = true → Evs A G O P env e (.BoolV true)
  | n, e, h => by
    unfold lowHolds at h
    split at h
    · exact ⟨0, fun f _ => by simp only [fevalA]⟩
    · next n es =>
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have hall := fun a ha => lowHolds_ok hl n a (List.all_eq_true.mp h a ha)
        clear h ‹(es.all (lowHolds low n) || low (Expr.And es)) = true›
        induction es with
        | nil => exact ⟨0, fun f _ => by simp only [fevalA, feval_andA]⟩
        | cons a es ih =>
          obtain ⟨B1, h1⟩ := hall a (.head _)
          obtain ⟨B2, h2⟩ := ih fun c hc => hall c (.tail _ hc)
          refine ⟨max B1 B2, fun f hf => ?_⟩
          have hm := h2 f (by omega)
          simp only [fevalA] at hm ⊢
          rw [feval_andA, bool_ok.mpr (h1 f (by omega))]
          simpa using hm
      · exact hl _ h
    · exact hl _ h

/-- Where `b` has a value and `K` hold, what `noFail` accepts is false. -/
theorem noFail_false (hO : O.Sound) {low : Expr → Bool} {nf : Id → Option Id} {b : Expr} {v : Value}
    (hl : ∀ q, low q = true → Evs A G O P env q (.BoolV true))
    (hnf : ∀ f g, nf f = some g → FailsOf G f g) (hv : Evs A G O P env b v) :
    ∀ {n : Nat} {K : List Expr} {m : Expr}, (∀ k ∈ K, Evs A G O P env k (.BoolV true)) →
      noFail low nf b n K m = true → Evs A G O P env m (.BoolV false)
  | 0, _, _, _, h => by cases h
  | n + 1, K, m, hK, h => by
    obtain ⟨B1, h1⟩ := evs_all hK
    obtain ⟨B2, h2⟩ := hv
    have hf0 : 0 < max 1 (max B1 B2) := by omega
    have hK' := h1 (max 1 (max B1 B2)) (by omega)
    have hv' := h2 (max 1 (max B1 B2)) (by omega)
    generalize max 1 (max B1 B2) = f at hf0 hK' hv'
    have hcond : ∀ c, condOf K b 1000 c = true → ∃ q, Evs A G O P env c (.BoolV q) := fun c hc =>
      let ⟨q, hq⟩ := condOf_ok hv' hK' hc
      ⟨q, evs_of hO hq⟩
    have hnot : ∀ c, Evs A G O P env c (.BoolV false) → Evs A G O P env (.Not c) (.BoolV true) :=
      fun c ⟨B, hB⟩ => ⟨B, fun f hf => not_ok.mpr (hB f hf)⟩
    have ih := fun {K m} => noFail_false hO hl hnf ⟨B2, h2⟩ (n := n) (K := K) (m := m)
    unfold noFail at h
    replace h := Bool.or_eq_true_iff.mp h
    rcases h with h | h
    · exact evs_of hO (known_ok hK' _ _ h)
    split at h
    · obtain ⟨B, hB⟩ := hl _ h
      exact ⟨B, fun f hf => not_ok.mpr (hB f hf)⟩
    · next a ms =>
      have : Evs A G O P env a (.BoolV false) ∨ Evs A G O P env a (.BoolV true) ∧
          Evs A G O P env (.And ms) (.BoolV false) := by
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact .inl (ih hK h)
        · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨c, hc⟩ := (Bool.or_eq_true_iff.mp h1).elim (hcond _) fun h1 =>
            ⟨true, lowHolds_ok hl 100 _ h1⟩
          cases c with
          | false => exact .inl hc
          | true => exact .inr ⟨hc, ih (List.forall_mem_cons.mpr ⟨hc, hK⟩) h2⟩
      rcases this with ⟨B, hB⟩ | ⟨⟨B, hB⟩, ⟨B', hB'⟩⟩
      · refine ⟨B, fun f hf => ?_⟩
        simp only [fevalA]
        rw [feval_andA, bool_ok.mpr (hB f hf)]; rfl
      · refine ⟨max B B', fun f hf => ?_⟩
        have hm := hB' f (by omega)
        simp only [fevalA] at hm ⊢
        rw [feval_andA, bool_ok.mpr (hB f (by omega))]; simpa using hm
    · exact ⟨0, fun f _ => by simp only [fevalA, feval_orA]⟩
    · next a ms =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨B, hB⟩ := ih hK h1
      obtain ⟨B', hB'⟩ := ih hK h2
      refine ⟨max B B', fun f hf => ?_⟩
      have hm := hB' f (by omega)
      simp only [fevalA] at hm ⊢
      rw [feval_orA, bool_ok.mpr (hB f (by omega))]
      simpa using hm
    · next c x y =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨q, hq⟩ := hcond _ h1
      cases q with
      | true =>
        obtain ⟨B', hB'⟩ := ih (List.forall_mem_cons.mpr ⟨hq, hK⟩) h2
        obtain ⟨B, hB⟩ := hq
        refine ⟨max B B', fun f hf => ?_⟩
        simp only [fevalA, bool_ok.mpr (hB f (by omega))]
        simpa using hB' f (by omega)
      | false =>
        obtain ⟨B', hB'⟩ := ih (List.forall_mem_cons.mpr ⟨hnot _ hq, hK⟩) h3
        obtain ⟨B, hB⟩ := hq
        refine ⟨max B B', fun f hf => ?_⟩
        simp only [fevalA, bool_ok.mpr (hB f (by omega))]
        simpa using hB' f (by omega)
    · next g tps es =>
      split at h
      · next g' hg =>
        obtain ⟨w, hw⟩ := evaluates_ok hK' h hv'
        obtain ⟨gg, ff, h1, h2, h3⟩ := hnf _ _ hg
        refine evs_of hO (f := f) ?_
        simp only [fevalA] at hw ⊢
        split at hw
        · next vs hvs =>
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h1] at hw
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h2]
          exact h3 _ _ hw
        · cases hw
        · cases hw
      · cases h
    · cases h

end

end Inox.Lowered.Evaluated
