/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEq
public import Inox.Data
import all Inox.FEval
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
# Expressions that have a value, whatever the values of their variables

An expression of the operations on integers, Booleans, reals, bit-vectors, characters and strings
whose operands are of their kinds (`pkind`), given the kinds of its variables, has a value of its
kind wherever its variables have values of theirs (`pkind_eval`). Such an expression divides only
bit-vectors, which the semantics always gives a value, or by a literal that isn't zero.
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle}

/-- The kinds of the values that a predicate computes with, and that of the values of the other
types. -/
inductive ValK where
  | int
  | bool
  | real
  | char
  | str
  | bv (s : Bool) (w : Int)
  | other
  deriving DecidableEq

/-- The values of a kind. -/
def ValK.has : ValK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .real, v => ∃ n d, v = .RealV n d ∧ d ≠ 0
  | .char, v => ∃ c, v = .CharV c
  | .str, v => ∃ cs, v = .StringV cs
  | .bv s w, v => ∃ x, v = .BVV s w x
  | .other, _ => True

/-- The kinds of numbers, which predicates add, subtract and multiply. -/
def ValK.num : ValK → Bool
  | .int | .real | .bv _ _ => true
  | _ => false

/-- The kinds that predicates compare. -/
def ValK.ord : ValK → Bool
  | .int | .real | .bv _ _ | .char => true
  | _ => false

/-- The kind of the values of a type. -/
def valKOf : Ty → ValK
  | .IntegerType => .int
  | .BooleanType => .bool
  | .RealType => .real
  | .CharType => .char
  | .StringType => .str
  | .BVType s w => .bv s w
  | .RefinementType _ T _ => valKOf T
  | _ => .other

/-- The kind that an operation gives where both operands are of the same kind, by `f`. -/
def binK (f : ValK → Option ValK) : Option ValK → Option ValK → Option ValK
  | some a, some b => if a = b then f a else none
  | _, _ => none

theorem binK_spec {f : ValK → Option ValK} {ka kb : Option ValK} {κ : ValK}
    (h : binK f ka kb = some κ) : ∃ k, ka = some k ∧ kb = some k ∧ f k = some κ := by
  unfold binK at h
  split at h
  · split at h
    · next hk => subst hk; exact ⟨_, rfl, rfl, h⟩
    · cases h
  · cases h

/-- The kind of a sum of operands of the kind `k`. -/
def numK (k : ValK) : Option ValK := if k.num then some k else none
/-- The kind of a comparison of operands of the kind `k`. -/
def ordK (k : ValK) : Option ValK := if k.ord then some .bool else none
/-- The kind of an equality of operands of the kind `k`. -/
def eqK (k : ValK) : Option ValK := if k ≠ .other then some .bool else none
/-- The kind of an operation on the bits of operands of the kind `k`. -/
def bvK : ValK → Option ValK
  | .bv s w => some (.bv s w)
  | _ => none
/-- The kind of a connective of operands of the kind `k`. -/
def boolK : ValK → Option ValK
  | .bool => some .bool
  | _ => none
/-- The kind of a concatenation of operands of the kind `k`. -/
def strK : ValK → Option ValK
  | .str => some .str
  | _ => none
/-- The kind of an operation on operands of any kind but `other`. -/
def sameK (k : ValK) : Option ValK := some k

/-- Whether `e` is a literal other than zero. -/
def nzLit : Expr → Bool
  | .IntegerLiteral n => decide (n ≠ 0)
  | .FractionLiteral n d => decide (n ≠ 0 ∧ d ≠ 0)
  | _ => false

/-- The kind of a division by `b` of operands of the kind `k`. -/
def divK (b : Expr) : ValK → Option ValK
  | .bv s w => some (.bv s w)
  | .int => if nzLit b then some .int else none
  | .real => if nzLit b then some .real else none
  | _ => none

/-- The kind of a remainder by `b` of operands of the kind `k`. -/
def remK (b : Expr) : ValK → Option ValK
  | .bv s w => some (.bv s w)
  | .int => if nzLit b then some .int else none
  | _ => none

/-- The kind of the value of an expression whose variables have values of the kinds `kd`, where
each of its operations has operands of its kinds, and a value on all of these. -/
def pkind (kd : Id → Option ValK) : Expr → Option ValK
  | .Variable z => kd z
  | .IntegerLiteral _ => some .int
  | .BooleanLiteral _ => some .bool
  | .CharLiteral _ => some .char
  | .StringLiteral _ => some .str
  | .BVLiteral s w _ => some (.bv s w)
  | .FractionLiteral _ d => if d ≠ 0 then some .real else none
  | .Let z v b => match pkind kd v with
    | some k => pkind (fun y => if y = z then some k else kd y) b
    | none => none
  | .Plus a b | .Minus a b | .Times a b => binK numK (pkind kd a) (pkind kd b)
  | .Division a b => binK (divK b) (pkind kd a) (pkind kd b)
  | .Remainder a b | .Modulo a b => binK (remK b) (pkind kd a) (pkind kd b)
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    binK ordK (pkind kd a) (pkind kd b)
  | .Equals a b => binK eqK (pkind kd a) (pkind kd b)
  | .Implies a b => binK boolK (pkind kd a) (pkind kd b)
  | .StringConcat a b => binK strK (pkind kd a) (pkind kd b)
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b => binK bvK (pkind kd a) (pkind kd b)
  | .UMinus a => (pkind kd a).bind numK
  | .BVNot a => (pkind kd a).bind bvK
  | .Not a => (pkind kd a).bind boolK
  | .StringLength a => match pkind kd a with
    | some .str => some .int
    | _ => none
  | .SubString a b c => match pkind kd a, pkind kd b, pkind kd c with
    | some .str, some .int, some .int => some .str
    | _, _, _ => none
  | .BVNarrowingCast a w | .BVWideningCast a w => match pkind kd a with
    | some (.bv s _) => some (.bv s w)
    | _ => none
  | .BVUnsignedToSigned a => match pkind kd a with
    | some (.bv false w) => some (.bv true w)
    | _ => none
  | .BVSignedToUnsigned a => match pkind kd a with
    | some (.bv true w) => some (.bv false w)
    | _ => none
  | .BVToInt a => match pkind kd a with
    | some (.bv _ _) => some .int
    | _ => none
  | .IntToBV w s a => match pkind kd a with
    | some .int => some (.bv s w)
    | _ => none
  | .IfExpr c a b => match pkind kd c with
    | some .bool => binK sameK (pkind kd a) (pkind kd b)
    | _ => none
  | .And es | .Or es => if es.all (fun e => pkind kd e = some .bool) then some .bool else none
  | _ => none

/-- A fraction has a value, which is zero only where its numerator is. -/
theorem real_total (n : Int) {d : Int} (hd : d ≠ 0) :
    ∃ n' d', real n d = .Ok (.RealV n' d') ∧ d' ≠ 0 ∧ (n ≠ 0 → n' ≠ 0) := by
  let _ : Inox.Bridge.FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  refine ⟨_, _, Inox.Bridge.real_eq hd, by simp, fun hn => ?_⟩
  rw [ne_eq, Rat.num_eq_zero, Inox.Bridge.ratOf, div_eq_zero_iff, not_or]
  exact ⟨by exact_mod_cast hn, by exact_mod_cast hd⟩

theorem pk_num {k : ValK} (hk : k.num = true) {a b : Value} (ha : k.has a) (hb : k.has b) :
    (∃ w, arith_plus a b = .Ok w ∧ k.has w) ∧ (∃ w, arith_minus a b = .Ok w ∧ k.has w) ∧
      ∃ w, arith_times a b = .Ok w ∧ k.has w := by
  cases k <;> simp only [ValK.num, Bool.false_eq_true] at hk
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact ⟨⟨_, rfl, _, rfl⟩, ⟨_, rfl, _, rfl⟩, ⟨_, rfl, _, rfl⟩⟩
  · obtain ⟨n, d, rfl, hd⟩ := ha
    obtain ⟨m, e, rfl, he⟩ := hb
    have key : ∀ x : Int, ∃ w, real x (d * e) = .Ok w ∧ ValK.real.has w := fun x => by
      obtain ⟨n', d', h, h0, -⟩ := real_total x (Int.mul_ne_zero hd he)
      exact ⟨_, h, n', d', rfl, h0⟩
    exact ⟨key _, key _, key _⟩
  · obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    simp [arith_plus, arith_minus, arith_times, same_bv, bv, ValK.has]

theorem pk_ord {k : ValK} (hk : k.ord = true) {a b : Value} (ha : k.has a) (hb : k.has b) :
    ∃ r, arith_lt a b = .Ok r := by
  cases k <;> simp only [ValK.ord, Bool.false_eq_true] at hk
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨n, d, rfl, -⟩ := ha; obtain ⟨m, e, rfl, -⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨_, by simp [arith_lt, same_bv]; rfl⟩

theorem pk_eq (hO : O.SoundRest) {P : Program} {fuel : Int} {k : ValK} (hk : k ≠ .other) {a b : Value}
    (ha : k.has a) (hb : k.has b) : ∃ r, O.value_eq P fuel a b = .Ok r := by
  rw [hO.value_eq]
  cases k
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨n, d, rfl, -⟩ := ha; obtain ⟨m, e, rfl, -⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact ⟨_, rfl⟩
  · obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨_, rfl⟩
  · exact absurd rfl hk

theorem pk_neg {k κ : ValK} (hk : numK k = some κ) {a : Value} (ha : k.has a) :
    ∃ w, arith_neg a = .Ok w ∧ κ.has w := by
  cases k <;> simp only [numK, ValK.num, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq,
    Option.some.injEq] at hk <;> subst hk
  · obtain ⟨i, rfl⟩ := ha; exact ⟨_, rfl, _, rfl⟩
  · obtain ⟨n, d, rfl, hd⟩ := ha; exact ⟨_, rfl, _, _, rfl, hd⟩
  · obtain ⟨x, rfl⟩ := ha; exact ⟨_, rfl, _, rfl⟩

theorem pk_bv (op : BitOp) {k κ : ValK} (hk : bvK k = some κ) {a b : Value} (ha : k.has a)
    (hb : k.has b) : ∃ w, bv_binary op a b = .Ok w ∧ κ.has w := by
  cases k <;> simp only [bvK, reduceCtorEq, Option.some.injEq] at hk
  subst hk
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  cases op <;> simp [bv_binary, same_bv, bit_op, bv, ValK.has]

/-- The value of a literal of `nzLit`, a divisor that isn't zero. -/
def NzV : Value → Prop
  | .IntV n | .RealV n _ => n ≠ 0
  | _ => False

section
variable {A : Asm} {G : Graph} {P : Program} {fuel : Int} {env : Env}

theorem nzLit_eval {e : Expr} (h : nzLit e = true) {v : Value}
    (hv : fevalA A G O P fuel env e = .Ok v) : NzV v := by
  cases e <;> simp only [nzLit, Bool.false_eq_true, decide_eq_true_eq] at h
  case IntegerLiteral => simp only [fevalA, Result.Ok.injEq] at hv; subst hv; exact h
  case FractionLiteral n d =>
    obtain ⟨n', d', hr, -, hn⟩ := real_total n h.2
    simp only [fevalA] at hv; rw [hr] at hv; cases hv; exact hn h.1

theorem pk_div {k κ : ValK} {e : Expr} (hk : divK e k = some κ) {a b : Value} (ha : k.has a)
    (hb : k.has b) (he : fevalA A G O P fuel env e = .Ok b) :
    ∃ w, arith_div a b = .Ok w ∧ κ.has w := by
  cases k <;> simp only [divK, reduceCtorEq, Option.some.injEq] at hk
  · split at hk
    · next hn =>
      cases hk
      obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      have hj : j ≠ 0 := nzLit_eval hn he
      exact ⟨_, by simp [arith_div, hj]; rfl, _, rfl⟩
    · cases hk
  · split at hk
    · next hn =>
      cases hk
      obtain ⟨n, d, rfl, hd⟩ := ha; obtain ⟨m, e', rfl, he'⟩ := hb
      have hj : m ≠ 0 := nzLit_eval hn he
      obtain ⟨n', d', h, h0, -⟩ := real_total (n * e') (Int.mul_ne_zero hd hj)
      exact ⟨_, by simp only [arith_div, hj, dite_false]; exact h, _, _, rfl, h0⟩
    · cases hk
  · subst hk
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    simp only [arith_div, same_bv, decide_true, Bool.and_self, dite_true]
    repeat' split
    all_goals exact ⟨_, rfl, _, rfl⟩

theorem pk_rem {k κ : ValK} {e : Expr} (hk : remK e k = some κ) {a b : Value} (ha : k.has a)
    (hb : k.has b) (he : fevalA A G O P fuel env e = .Ok b) :
    (∃ w, arith_rem a b = .Ok w ∧ κ.has w) ∧ ∃ w, arith_mod a b = .Ok w ∧ κ.has w := by
  cases k <;> simp only [remK, reduceCtorEq, Option.some.injEq] at hk
  · split at hk
    · next hn =>
      cases hk
      obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      have hj : j ≠ 0 := nzLit_eval hn he
      exact ⟨⟨_, by simp [arith_rem, hj]; rfl, _, rfl⟩, _, by simp [arith_mod, hj]; rfl, _, rfl⟩
    · cases hk
  · subst hk
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    simp only [arith_rem, arith_mod, same_bv, decide_true, Bool.and_self, dite_true]
    constructor <;> split <;> exact ⟨_, rfl, _, rfl⟩

/-- A conjunction and a disjunction of expressions that have Booleans have one. -/
theorem andA_bool : ∀ es : List Expr,
    (∀ e ∈ es, ∃ c, fevalA A G O P fuel env e = .Ok (.BoolV c)) →
    (∃ c, feval_andA A G O P fuel env es = .Ok (.BoolV c)) ∧
      ∃ c, feval_orA A G O P fuel env es = .Ok (.BoolV c)
  | [], _ => ⟨⟨true, by simp [feval_andA]⟩, false, by simp [feval_orA]⟩
  | e :: es, h => by
    obtain ⟨c, hc⟩ := h e (by simp)
    obtain ⟨ih1, ih2⟩ := andA_bool es fun e' he' => h e' (List.mem_cons_of_mem _ he')
    constructor
    · cases c
      · exact ⟨false, by simp [feval_andA, feval_boolA, hc]⟩
      · obtain ⟨c', h'⟩ := ih1; exact ⟨c', by simp [feval_andA, feval_boolA, hc, h']⟩
    · cases c
      · obtain ⟨c', h'⟩ := ih2; exact ⟨c', by simp [feval_orA, feval_boolA, hc, h']⟩
      · exact ⟨true, by simp [feval_orA, feval_boolA, hc]⟩

/-- An expression of a kind (`pkind`) has a value of its kind where its variables have values of
theirs. -/
theorem pkind_eval (hO : O.SoundRest) : ∀ (e : Expr) (env : Env) (kd : Id → Option ValK) (κ : ValK),
    (∀ z k, kd z = some k → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ k.has w) →
    pkind kd e = some κ → ∃ w, fevalA A G O P fuel env e = .Ok w ∧ κ.has w
  | e, env, kd, κ, hy, h => by
    have ih := fun (e' : Expr) (_ : sizeOf e' < sizeOf e) => pkind_eval hO e' env kd
    cases e
    case Variable z =>
      simp only [pkind] at h
      simpa only [fevalA] using hy z κ h
    case IntegerLiteral | BooleanLiteral | CharLiteral | StringLiteral | BVLiteral =>
      simp only [pkind, Option.some.injEq] at h; subst h
      exact ⟨_, by rw [fevalA], _, rfl⟩
    case FractionLiteral n d =>
      simp only [pkind] at h
      split at h
      · next hd =>
        cases h
        obtain ⟨n', d', hr, h0, -⟩ := real_total n hd
        exact ⟨_, by rw [fevalA]; exact hr, _, _, rfl, h0⟩
      · cases h
    case Let z v b =>
      simp only [pkind] at h
      split at h
      · next k hk =>
        obtain ⟨wv, ev, sv⟩ := ih v (by simp; omega) _ hy hk
        obtain ⟨w, ew, sw⟩ := pkind_eval hO b (env_bind env z wv) _ κ (fun y k' hy' => by
          obtain ⟨tys, vars⟩ := env
          simp only [env_bind, env_vars, lookup_var]
          by_cases hyz : y = z
          · subst hyz
            simp only [ite_true, Option.some.injEq] at hy'
            subst hy'
            exact ⟨wv, by simp, sv⟩
          · rw [ite_eq_right hyz] at hy'
            obtain ⟨w, h1, h2⟩ := hy y k' hy'
            exact ⟨w, by simpa [hyz, env_vars] using h1, h2⟩) h
        exact ⟨w, by simp only [fevalA, ev, ew], sw⟩
      · cases h
    case Plus a b | Minus a b | Times a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨wb, eb, sb⟩ := ih b (by simp) _ hy hb
      unfold numK at hk
      split at hk
      · next hn =>
        cases hk
        simp only [fevalA, ea, eb]
        first
        | exact (pk_num hn sa sb).1
        | exact (pk_num hn sa sb).2.1
        | exact (pk_num hn sa sb).2.2
      · cases hk
    case Division a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨wb, eb, sb⟩ := ih b (by simp) _ hy hb
      simp only [fevalA, ea, eb]
      exact pk_div hk sa sb eb
    case Remainder a b | Modulo a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨wb, eb, sb⟩ := ih b (by simp) _ hy hb
      simp only [fevalA, ea, eb]
      first
      | exact (pk_rem hk sa sb eb).1
      | exact (pk_rem hk sa sb eb).2
    case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨wb, eb, sb⟩ := ih b (by simp) _ hy hb
      unfold ordK at hk
      split at hk
      · next hn =>
        cases hk
        obtain ⟨r1, h1⟩ := pk_ord hn sa sb
        obtain ⟨r2, h2⟩ := pk_ord hn sb sa
        simp only [fevalA, ea, eb, arith_le, h1, h2]
        exact ⟨_, rfl, _, rfl⟩
      · cases hk
    case Equals a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨wb, eb, sb⟩ := ih b (by simp) _ hy hb
      unfold eqK at hk
      split at hk
      · next hn =>
        cases hk
        obtain ⟨r, hr⟩ := pk_eq hO (P := P) (fuel := fuel) hn sa sb
        simp only [fevalA, ea, eb, hr]
        exact ⟨_, rfl, _, rfl⟩
      · cases hk
    case Implies a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      cases k <;> simp only [boolK, reduceCtorEq, Option.some.injEq] at hk
      subst hk
      obtain ⟨_, ea, ba, rfl⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨_, eb, bb, rfl⟩ := ih b (by simp) _ hy hb
      simp only [fevalA, feval_boolA, ea, eb]
      cases ba <;> exact ⟨_, rfl, _, rfl⟩
    case StringConcat a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      cases k <;> simp only [strK, reduceCtorEq, Option.some.injEq] at hk
      subst hk
      obtain ⟨_, ea, ba, rfl⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨_, eb, bb, rfl⟩ := ih b (by simp) _ hy hb
      simp only [fevalA, feval_stringA, ea, eb]
      exact ⟨_, rfl, _, rfl⟩
    case BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b
        | BVLShiftRight a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp; omega) _ hy ha
      obtain ⟨wb, eb, sb⟩ := ih b (by simp) _ hy hb
      simp only [fevalA, ea, eb]
      exact pk_bv _ hk sa sb
    case UMinus a =>
      simp only [pkind, Option.bind_eq_some_iff] at h
      obtain ⟨k, ha, hk⟩ := h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp) _ hy ha
      simp only [fevalA, ea]
      exact pk_neg hk sa
    case BVNot a =>
      simp only [pkind, Option.bind_eq_some_iff] at h
      obtain ⟨k, ha, hk⟩ := h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp) _ hy ha
      cases k <;> simp only [bvK, reduceCtorEq, Option.some.injEq] at hk
      subst hk
      obtain ⟨x, rfl⟩ := sa
      simp only [fevalA, ea]
      exact ⟨_, rfl, _, rfl⟩
    case Not a =>
      simp only [pkind, Option.bind_eq_some_iff] at h
      obtain ⟨k, ha, hk⟩ := h
      obtain ⟨wa, ea, sa⟩ := ih a (by simp) _ hy ha
      cases k <;> simp only [boolK, reduceCtorEq, Option.some.injEq] at hk
      subst hk
      obtain ⟨x, rfl⟩ := sa
      simp only [fevalA, feval_boolA, ea]
      exact ⟨_, rfl, _, rfl⟩
    case StringLength a | BVNarrowingCast a _ | BVWideningCast a _ | BVUnsignedToSigned a
        | BVSignedToUnsigned a | BVToInt a | IntToBV _ _ a =>
      simp only [pkind] at h
      split at h
      · next ha =>
        cases h
        obtain ⟨_, ea, x, rfl⟩ := ih a (by first | (simp; done) | (simp; omega)) _ hy ha
        simp only [fevalA, feval_stringA, feval_intA, ea, bv_cast, bv]
        exact ⟨_, rfl, _, rfl⟩
      · cases h
    case SubString a b c =>
      simp only [pkind] at h
      split at h
      · next ha hb hc =>
        cases h
        obtain ⟨_, ea, x, rfl⟩ := ih a (by simp; omega) _ hy ha
        obtain ⟨_, eb, y, rfl⟩ := ih b (by simp; omega) _ hy hb
        obtain ⟨_, ec, z, rfl⟩ := ih c (by simp) _ hy hc
        simp only [fevalA, feval_stringA, feval_intA, ea, eb, ec]
        split <;> exact ⟨_, rfl, _, rfl⟩
      · cases h
    case IfExpr c a b =>
      simp only [pkind] at h
      split at h
      · next hc =>
        obtain ⟨k, ha, hb, hk⟩ := binK_spec h
        cases hk
        obtain ⟨_, ec, bc, rfl⟩ := ih c (by simp; omega) _ hy hc
        obtain ⟨wa, ea, sa⟩ := ih a (by simp; omega) _ hy ha
        obtain ⟨wb, eb, sb⟩ := ih b (by simp) _ hy hb
        cases bc
        · exact ⟨wb, by simp [fevalA, feval_boolA, ec, eb], sb⟩
        · exact ⟨wa, by simp [fevalA, feval_boolA, ec, ea], sa⟩
      · cases h
    case And es | Or es =>
      simp only [pkind] at h
      split at h
      · next hc =>
        cases h
        simp only [List.all_eq_true, decide_eq_true_eq] at hc
        have hs : ∀ e ∈ es, ∃ c, fevalA A G O P fuel env e = .Ok (.BoolV c) := fun e he => by
          obtain ⟨_, hw, c, rfl⟩ := ih e (by
            have := List.sizeOf_lt_of_mem he
            simp; omega) _ hy (hc e he)
          exact ⟨c, hw⟩
        obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := andA_bool es hs
        simp only [fevalA, h1, h2]
        exact ⟨_, rfl, _, rfl⟩
      · cases h
    all_goals simp [pkind] at h
termination_by e => sizeOf e
end

/-! ## The renaming of the variables of an expression -/

mutual
/-- `e`, an expression of the operations of `pkind`, where its variables are renamed by `τ`. -/
def renV (τ : Id → Option Id) : Expr → Option Expr
  | .Variable x => (τ x).map .Variable
  | .IntegerLiteral i => some (.IntegerLiteral i)
  | .BooleanLiteral b => some (.BooleanLiteral b)
  | .CharLiteral c => some (.CharLiteral c)
  | .StringLiteral cs => some (.StringLiteral cs)
  | .BVLiteral s w x => some (.BVLiteral s w x)
  | .FractionLiteral n d => some (.FractionLiteral n d)
  | .Plus a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Plus a' b') | _, _ => none
  | .Minus a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Minus a' b') | _, _ => none
  | .Times a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Times a' b') | _, _ => none
  | .Division a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Division a' b') | _, _ => none
  | .Remainder a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Remainder a' b') | _, _ => none
  | .Modulo a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Modulo a' b') | _, _ => none
  | .LessThan a b => match renV τ a, renV τ b with
    | some a', some b' => some (.LessThan a' b') | _, _ => none
  | .GreaterThan a b => match renV τ a, renV τ b with
    | some a', some b' => some (.GreaterThan a' b') | _, _ => none
  | .LessEquals a b => match renV τ a, renV τ b with
    | some a', some b' => some (.LessEquals a' b') | _, _ => none
  | .GreaterEquals a b => match renV τ a, renV τ b with
    | some a', some b' => some (.GreaterEquals a' b') | _, _ => none
  | .Equals a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Equals a' b') | _, _ => none
  | .Implies a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Implies a' b') | _, _ => none
  | .StringConcat a b => match renV τ a, renV τ b with
    | some a', some b' => some (.StringConcat a' b') | _, _ => none
  | .BVAnd a b => match renV τ a, renV τ b with
    | some a', some b' => some (.BVAnd a' b') | _, _ => none
  | .BVOr a b => match renV τ a, renV τ b with
    | some a', some b' => some (.BVOr a' b') | _, _ => none
  | .BVXor a b => match renV τ a, renV τ b with
    | some a', some b' => some (.BVXor a' b') | _, _ => none
  | .BVShiftLeft a b => match renV τ a, renV τ b with
    | some a', some b' => some (.BVShiftLeft a' b') | _, _ => none
  | .BVAShiftRight a b => match renV τ a, renV τ b with
    | some a', some b' => some (.BVAShiftRight a' b') | _, _ => none
  | .BVLShiftRight a b => match renV τ a, renV τ b with
    | some a', some b' => some (.BVLShiftRight a' b') | _, _ => none
  | .Not a => (renV τ a).map .Not
  | .UMinus a => (renV τ a).map .UMinus
  | .BVNot a => (renV τ a).map .BVNot
  | .StringLength a => (renV τ a).map .StringLength
  | .BVUnsignedToSigned a => (renV τ a).map .BVUnsignedToSigned
  | .BVSignedToUnsigned a => (renV τ a).map .BVSignedToUnsigned
  | .BVToInt a => (renV τ a).map .BVToInt
  | .BVNarrowingCast a w => (renV τ a).map (.BVNarrowingCast · w)
  | .BVWideningCast a w => (renV τ a).map (.BVWideningCast · w)
  | .IntToBV w s a => (renV τ a).map (.IntToBV w s)
  | .SubString c a b => match renV τ c, renV τ a, renV τ b with
    | some c', some a', some b' => some (.SubString c' a' b') | _, _, _ => none
  | .IfExpr c a b => match renV τ c, renV τ a, renV τ b with
    | some c', some a', some b' => some (.IfExpr c' a' b') | _, _, _ => none
  | .And es => (renVL τ es).map .And
  | .Or es => (renVL τ es).map .Or
  | _ => none
/-- The expressions `es`, renamed by `renV`. -/
def renVL (τ : Id → Option Id) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => match renV τ e, renVL τ es with
    | some e', some es' => some (e' :: es') | _, _ => none
end


section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {envC envR : Env}
  {τ : Id → Option Id}

mutual
theorem renV_eval (hτ : ∀ x p, τ x = some p →
      lookup_var (env_vars envC) p = lookup_var (env_vars envR) x) :
    ∀ e e', renV τ e = some e' → fevalA A G O P fuel envC e' = fevalA A G O P fuel envR e
  | e, e', h => by
    cases e with
    | Variable x =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      simp only [fevalA, hτ x p hp]
    | IntegerLiteral _ | BooleanLiteral _ | CharLiteral _ | StringLiteral _ | BVLiteral _ _ _
    | FractionLiteral _ _ =>
      simp only [renV, Option.some.injEq] at h; subst h; simp only [fevalA]
    | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | LessThan a b
    | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b | Implies a b | StringConcat a b
    | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [renV] at h
      split at h
      · next a' b' ha hb =>
        cases h
        simp only [fevalA, feval_boolA, feval_stringA, renV_eval hτ a a' ha,
          renV_eval hτ b b' hb]
      · cases h
    | Not a | UMinus a | BVNot a | StringLength a | BVUnsignedToSigned a
    | BVSignedToUnsigned a | BVToInt a | BVNarrowingCast a _ | BVWideningCast a _
    | IntToBV _ _ a =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      simp only [fevalA, feval_boolA, feval_stringA, feval_intA, renV_eval hτ a a' ha]
    | IfExpr c a b | SubString c a b =>
      simp only [renV] at h
      split at h
      · next c' a' b' hc ha hb =>
        cases h
        simp only [fevalA, feval_boolA, feval_stringA, feval_intA, renV_eval hτ c c' hc, renV_eval hτ a a' ha,
          renV_eval hτ b b' hb]
      · cases h
    | And es =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨es', hs, rfl⟩ := h
      simp only [fevalA, (renVL_eval hτ es es' hs).1]
    | Or es =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨es', hs, rfl⟩ := h
      simp only [fevalA, (renVL_eval hτ es es' hs).2]
    | _ => simp [renV] at h
theorem renVL_eval (hτ : ∀ x p, τ x = some p →
      lookup_var (env_vars envC) p = lookup_var (env_vars envR) x) :
    ∀ es es', renVL τ es = some es' →
      feval_andA A G O P fuel envC es' = feval_andA A G O P fuel envR es ∧
      feval_orA A G O P fuel envC es' = feval_orA A G O P fuel envR es
  | [], es', h => by
    simp only [renVL, Option.some.injEq] at h; subst h; simp only [feval_andA, feval_orA, and_self]
  | e :: es, es', h => by
    simp only [renVL] at h
    split at h
    · next e' es'' he hs =>
      cases h
      have h1 := renV_eval hτ e e' he
      have h2 := renVL_eval hτ es es'' hs
      constructor
      · rw [feval_andA, feval_andA]; simp only [feval_boolA, h1, h2.1]
      · rw [feval_orA, feval_orA]; simp only [feval_boolA, h1, h2.2]
    · cases h
end
end

/-- The operands of an operation of `binK` have kinds. -/
theorem binK_isSome {f : ValK → Option ValK} {a b : Option ValK} {κ : ValK}
    (h : binK f a b = some κ) : a.isSome = true ∧ b.isSome = true := by
  obtain ⟨k, rfl, rfl, -⟩ := binK_spec h
  simp

section
variable {A A' : Asm} {G G' : Graph} {O : Oracle} {P : Program} {fuel : Int}

mutual
/-- The value of an expression of `pkind` depends on the values of the variables of `kd` only: it calls
no function, so it is the same on any graph. -/
theorem pkind_eq : ∀ (e : Expr) (kd : Id → Option ValK) (env env' : Env),
    (∀ z, (kd z).isSome = true → lookup_var (env_vars env) z = lookup_var (env_vars env') z) →
    (pkind kd e).isSome = true → fevalA A G O P fuel env e = fevalA A' G' O P fuel env' e
  | e, kd, env, env', hy, h => by
    obtain ⟨κ, h⟩ := Option.isSome_iff_exists.mp h
    cases e with
    | Variable z => simp only [fevalA]; rw [hy z (by simpa [pkind] using Option.isSome_iff_exists.mpr ⟨κ, h⟩)]
    | IntegerLiteral _ | BooleanLiteral _ | CharLiteral _ | StringLiteral _ | BVLiteral _ _ _
    | FractionLiteral _ _ => simp only [fevalA]
    | Let z v b =>
      simp only [pkind] at h
      split at h
      · next k hk =>
        simp only [fevalA, pkind_eq v kd env env' hy (by simp [hk])]
        split
        · next w _ =>
          refine pkind_eq b (fun y => if y = z then some k else kd y) _ _ (fun y hy' => ?_) (by simp [h])
          cases env; cases env'
          simp only [env_bind, env_vars, lookup_var]
          split
          · rfl
          · next hne =>
            split at hy'
            · next he => exact absurd he fun he => hne (by simp [he])
            · exact hy y hy'
        all_goals rfl
      · cases h
    | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | LessThan a b
    | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b | Implies a b | StringConcat a b
    | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [pkind] at h
      obtain ⟨ha, hb⟩ := binK_isSome h
      simp only [fevalA, feval_boolA, feval_stringA, pkind_eq a kd env env' hy ha,
        pkind_eq b kd env env' hy hb]
    | Not a | UMinus a | BVNot a =>
      simp only [pkind, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, -⟩ := h
      simp only [fevalA, feval_boolA, pkind_eq a kd env env' hy (by simp [hk])]
    | StringLength a | BVUnsignedToSigned a | BVSignedToUnsigned a | BVToInt a
    | BVNarrowingCast a _ | BVWideningCast a _ | IntToBV _ _ a =>
      have ha : (pkind kd a).isSome = true := by
        cases hk : pkind kd a <;> simp [pkind, hk] at h ⊢
      simp only [fevalA, feval_stringA, feval_intA, pkind_eq a kd env env' hy ha]
    | IfExpr c a b | SubString c a b =>
      have hc : (pkind kd c).isSome = true ∧ (pkind kd a).isSome = true ∧
          (pkind kd b).isSome = true := by
        cases hk : pkind kd c <;> cases hk1 : pkind kd a <;> cases hk2 : pkind kd b <;>
          simp [pkind, hk, hk1, hk2, binK] at h ⊢ <;> split at h <;> simp at h
      simp only [fevalA, feval_boolA, feval_stringA, feval_intA, pkind_eq c kd env env' hy hc.1,
        pkind_eq a kd env env' hy hc.2.1, pkind_eq b kd env env' hy hc.2.2]
    | And es | Or es =>
      simp only [pkind] at h
      split at h
      · next hs =>
        have := pkindL_eq es kd env env' hy hs
        simp only [fevalA, this.1, this.2]
      · cases h
    | _ => simp [pkind] at h
/-- `pkind_eq` of each conjunct or disjunct. -/
theorem pkindL_eq : ∀ (es : List Expr) (kd : Id → Option ValK) (env env' : Env),
    (∀ z, (kd z).isSome = true → lookup_var (env_vars env) z = lookup_var (env_vars env') z) →
    es.all (fun e => pkind kd e = some .bool) = true →
    feval_andA A G O P fuel env es = feval_andA A' G' O P fuel env' es ∧
      feval_orA A G O P fuel env es = feval_orA A' G' O P fuel env' es
  | [], _, _, _, _, _ => by simp [feval_andA, feval_orA]
  | e :: es, kd, env, env', hy, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := pkind_eq e kd env env' hy (by simp [h.1])
    have h2 := pkindL_eq es kd env env' hy h.2
    constructor
    · rw [feval_andA, feval_andA]; simp only [feval_boolA, h1, h2.1]
    · rw [feval_orA, feval_orA]; simp only [feval_boolA, h1, h2.2]
end
end

end Inox.Joined
