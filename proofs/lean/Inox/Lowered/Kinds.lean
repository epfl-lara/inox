/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Encoded
import Inox.FMono
import Inox.Lowered.Mk

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

section Calls
variable {G : Graph} {O : Oracle}

theorem fcall_inv {Am : Asm} {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (hc : fcallA Am G O Q fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      fevalA Am G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf), hG] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

theorem fcall_fun {Am : Asm} {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel)
    (tps : List Ty) (tenv : List TypeBinding) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    fcallA Am G O Q fuel f tps tenv vs =
      fevalA Am G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hG]
  simp only [h, hbs]

theorem eval_tuple_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : fevalA Am G O Q fuel env (.Tuple es) = .Ok (.TupleV vs)) :
    feval_listA Am G O Q fuel env es = .Ok vs := by
  simp only [fevalA] at h
  split at h
  · next ws hws => cases h; exact hws
  · cases h
  · cases h

theorem eval_bool_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_boolA Am G O Q fuel env e = .Ok b) : fevalA Am G O Q fuel env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem feval_and_bool {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {v : Value}, feval_andA Am G O Q fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], _, h => by rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, _, h => by
    rw [feval_andA] at h
    split at h
    · split at h
      · exact feval_and_bool es h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem feval_or_bool {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {v : Value}, feval_orA Am G O Q fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], _, h => by rw [feval_orA] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, _, h => by
    rw [feval_orA] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact feval_or_bool es h
    · cases h
    · cases h

/-- Expressions whose values are Booleans, by their heads: conjunctions, disjunctions, negations
and Boolean literals. -/
def boolHead : Expr → Bool
  | .And _ | .Or _ | .Not _ | .BooleanLiteral _ => true
  | _ => false

theorem boolHead_bool {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hh : boolHead e = true) (h : fevalA Am G O Q fuel env e = .Ok v) : ∃ b, v = .BoolV b := by
  cases e with
  | And es => simp only [fevalA] at h; exact feval_and_bool _ h
  | Or es => simp only [fevalA] at h; exact feval_or_bool _ h
  | Not a => obtain ⟨b, -, rfl⟩ := not_ok' h; exact ⟨_, rfl⟩
  | BooleanLiteral b => simp only [fevalA] at h; cases h; exact ⟨_, rfl⟩
  | _ => simp [boolHead] at hh
where
  not_ok' {e : Expr} {v : Value} (h : fevalA Am G O Q fuel env (.Not e) = .Ok v) :
      ∃ b, fevalA Am G O Q fuel env e = .Ok (.BoolV b) ∧ v = .BoolV (!b) := by
    simp only [fevalA] at h
    split at h
    · next b hb => cases h; exact ⟨b, eval_bool_ok hb, rfl⟩
    · cases h
    · cases h

theorem fapply_closure {Am : Asm} {Q : Program} {fuel : Int} {w : Value} {vs : List Value} {v : Value}
    (h : fapplyA Am G O Q fuel w vs = .Ok v) :
    0 < fuel ∧ ∃ ps b e, w = .ClosureV ps b e := by
  cases w with
  | ClosureV ps b e =>
    cases e with
    | Env tys vars =>
    refine ⟨?_, ps, b, _, rfl⟩
    rw [fapplyA] at h
    split at h
    · cases h
    · omega
  | _ => simp [fapplyA] at h

theorem zip_lookup_eval {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (ps : List Id) (es : List Expr) {vs : List Value} {bs : List Binding},
      feval_listA Am G O Q fuel env es = .Ok vs → bind_all ps vs = .Ok bs → ∀ p e,
        (ps.zip es).lookup p = some e → ∃ w, lookup_var bs p = .Ok w ∧
          fevalA Am G O Q fuel env e = .Ok w
  | [], _, _, _, _, _, p, e, h => by simp at h
  | _ :: _, [], _, _, _, _, p, e, h => by simp at h
  | q :: ps, a :: es, vs, bs, hl, hb, p, e, h => by
    rw [feval_listA] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [bind_all] at hb
        split at hb
        · next rest hrest =>
          cases hb
          by_cases hpq : p = q
          · subst hpq
            simp at h
            subst h
            exact ⟨w, by simp [lookup_var], hw⟩
          · rw [List.zip_cons_cons, List.lookup, beq_false_of_ne hpq] at h
            obtain ⟨w', h1, h2⟩ := zip_lookup_eval ps es hws hrest p e h
            exact ⟨w', by simp [lookup_var, hpq, h1], h2⟩
        all_goals cases hb
      all_goals cases hl
    all_goals cases hl

/-- The expression at the position `i` of `es`, from 1, as `nth` finds a value. -/
def nthE : List Expr → Int → Option Expr
  | [], _ => none
  | e :: es, i => if i = 1 then some e else nthE es (i - 1)

theorem nth_eval {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {vs : List Value} {i : Int} {e : Expr} {v : Value},
      feval_listA Am G O Q fuel env es = .Ok vs → nthE es i = some e → nth vs i = .Ok v →
        fevalA Am G O Q fuel env e = .Ok v
  | [], _, _, _, _, _, he, _ => by simp [nthE] at he
  | a :: es, vs, i, e, v, hl, he, hn => by
    rw [feval_listA] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [nthE] at he
        rw [nth] at hn
        by_cases hi : i = 1
        · simp only [hi, ↓reduceIte, Option.some.injEq, ↓reduceDIte, Result.Ok.injEq] at he hn
          subst he; subst hn; exact hw
        · simp only [hi, ↓reduceIte, ↓reduceDIte] at he hn
          exact nth_eval es hws he hn
      all_goals cases hl
    all_goals cases hl

end Calls

mutual
/-- A type without type parameters, which resolves to itself in any environment. -/
def closedTy : Ty → Bool
  | .TypeParameter _ => false
  | .TupleType ts => closedTys ts
  | .SetType u | .BagType u => closedTy u
  | .MapType u w => closedTy u && closedTy w
  | .FunctionType ts u => closedTys ts && closedTy u
  | .ADTType _ ts => closedTys ts
  | .RefinementType _ u _ => closedTy u
  | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
/-- `closedTy` of each type. -/
def closedTys : List Ty → Bool
  | [] => true
  | t :: ts => closedTy t && closedTys ts
end

mutual
theorem resolve_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {t : Ty}, closedTy t = true → O.resolve tenv t = t
  | .TypeParameter _, h => by simp [closedTy] at h
  | .TupleType ts, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_all_closed hO tenv h]
  | .SetType u, h => by rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .BagType u, h => by rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .MapType u w, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy, Bool.and_eq_true] at h
    rw [resolve_closed hO tenv h.1, resolve_closed hO tenv h.2]
  | .FunctionType ts u, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy, Bool.and_eq_true] at h
    rw [resolve_all_closed hO tenv h.1, resolve_closed hO tenv h.2]
  | .ADTType _ ts, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_all_closed hO tenv h]
  | .RefinementType _ u _, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .PiType _ _, h => by simp [closedTy] at h
  | .SigmaType _ _, h => by simp [closedTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]
theorem resolve_all_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {ts : List Ty}, closedTys ts = true → O.resolve_all tenv ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]; dsimp only; rw [resolve_closed hO tenv h.1, resolve_all_closed hO tenv h.2]
end

/-- The kinds of primitive elements of sets and of keys and values of maps: the integers, the
Booleans, the reals, and the bit-vectors of the signedness `s` and of the width `w`. The equality
of the semantics compares values of the same kind only. -/
inductive PK where
  | int
  | bool
  | real
  | bv (s : Bool) (w : Int)
deriving DecidableEq

/-- The value `v` is a primitive value of the kind `p`. -/
def PK.ofV : PK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .real, v => ∃ n d, v = .RealV n d
  | .bv s w, v => ∃ x, v = .BVV s w x

/-- The kinds of the elements of sets and of the keys and the values of maps: primitive values,
values of an uninterpreted sort of the input, which are integers lowered to the
construction of the constructor `c` of a datatype that wraps them, or values of the datatype
`s`, lowered as values of datatypes are. The equality of the semantics compares those of a kind
as it compares what they are lowered to (`vh_eq`), where the equality of the datatype is kept
(`EK.ok`). -/
inductive EK where
  /-- primitive values of the kind `p`, which are lowered to themselves -/
  | prim (p : PK)
  | wrap (c : Id)
  | data (s : Id)
  /-- sets of elements of the kind `e` -/
  | set (e : EK)
deriving DecidableEq

/-- The kinds of elements whose equality the lowering keeps: those of a datatype are of `E`. -/
def EK.ok (E : Id → Bool) : EK → Bool
  | .data s => E s
  | .set e => e.ok E
  | _ => true

/-- Whether an element kind is not a set kind (so its lowering is injective on classes). -/
def EK.noSet : EK → Bool
  | .set _ => false
  | _ => true

/-- The kinds of elements that are lowered to keys of the merges of maps: primitive values and
wrapped integers. -/
def EK.key : EK → Bool
  | .data _ | .set _ => false
  | _ => true

theorem EK.ok_of_key {E : Id → Bool} {e : EK} (h : e.key = true) : e.ok E = true := by
  cases e <;> simp_all [EK.key, EK.ok]

/-- The kinds of keys that merges of maps are lowered for: wrapped integers, the values of the
type that the parameter of the quantifier of the function that merges ranges over. -/
def EK.isWrap : EK → Bool
  | .wrap _ => true
  | _ => false

theorem EK.key_of_isWrap {e : EK} (h : e.isWrap = true) : e.key = true := by
  cases e <;> simp_all [EK.isWrap, EK.key]

/-- Whether a lowered key type `T` of a map-merge function matches the key element kind `kk`:
primitive types match their primitive kinds, and any nullary datatype matches a wrapped-integer
kind. -/
def mergeKeyMatch : Ty → EK → Bool
  | .IntegerType, .prim .int => true
  | .BooleanType, .prim .bool => true
  | .RealType, .prim .real => true
  | .BVType s w, .prim (.bv s' w') => s == s' && w == w'
  | .ADTType _ [], .wrap _ => true
  | _, _ => false


/-- The lists `xs` and `xs'` are related by `R`, position by position. -/
def Pw (R : Value → Value → Prop) : List Value → List Value → Prop
  | [], [] => True
  | x :: xs, x' :: xs' => R x x' ∧ Pw R xs xs'
  | _, _ => False

/-- The entries `xs` and `xs'` of maps are related position by position, their keys by `Rk` and
their values by `Rw`. -/
def PwE (Rk Rw : Value → Value → Prop) : List MapEntry → List MapEntry → Prop
  | [], [] => True
  | .MapEntry a b :: xs, .MapEntry a' b' :: xs' => Rk a a' ∧ Rw b b' ∧ PwE Rk Rw xs xs'
  | _, _ => False

/-- The code of a rounding mode, in the order of SMT-LIB and of the semantics: the bit-vector of 3
bits that the abstraction of what Logos doesn't read makes it (`Inox/Opaque.lean`). -/
def rmCode : RoundingMode → Int
  | .RNE => 0
  | .RNA => 1
  | .RTP => 2
  | .RTN => 3
  | .RTZ => 4

/-- The expression of the input of a rounding mode. -/
def rmExpr : RoundingMode → Expr
  | .RNE => .RoundNearestTiesToEven
  | .RNA => .RoundNearestTiesToAway
  | .RTP => .RoundTowardPositive
  | .RTN => .RoundTowardNegative
  | .RTZ => .RoundTowardZero

/-- The comparisons of floating-point numbers of the input. -/
inductive FpCmp where
  | eq | lt | gt | le | ge
  deriving DecidableEq, Repr

/-- The expression of the input of a comparison. -/
def FpCmp.expr : FpCmp → Expr → Expr → Expr
  | .eq => .FPEquals
  | .lt => .FPLessThan
  | .gt => .FPGreaterThan
  | .le => .FPLessEquals
  | .ge => .FPGreaterEquals

/-- What a comparison evaluates to, of the values of its operands, in the semantics. -/
def FpCmp.sem : FpCmp → Value → Value → Result Value
  | .eq, a, b => fp_rel .FPEqRel a b
  | .lt, a, b => fp_rel .FPLtRel a b
  | .gt, a, b => fp_rel .FPLtRel b a
  | .le, a, b => fp_rel .FPLeRel a b
  | .ge, a, b => fp_rel .FPLeRel b a

/-- The expression of the input of a test of the class of a floating-point number. -/
def fpClassExpr : FPClass → Expr → Expr
  | .ZeroClass => .FPIsZero
  | .InfiniteClass => .FPIsInfinite
  | .NaNClass => .FPIsNaN
  | .NegativeClass => .FPIsNegative
  | .PositiveClass => .FPIsPositive
  | .NormalClass => .FPIsNormal
  | .SubnormalClass => .FPIsSubnormal

/-- Boolean equality on floating-point classes. -/
def fpClassEqB : FPClass → FPClass → Bool
  | .ZeroClass, .ZeroClass => true
  | .InfiniteClass, .InfiniteClass => true
  | .NaNClass, .NaNClass => true
  | .NegativeClass, .NegativeClass => true
  | .PositiveClass, .PositiveClass => true
  | .NormalClass, .NormalClass => true
  | .SubnormalClass, .SubnormalClass => true
  | _, _ => false

theorem fpClassEqB_eq {a b : FPClass} (h : fpClassEqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- The rounding mode of a code (`rmCode`). -/
def rmOfCode : Int → Option RoundingMode
  | 0 => some .RNE
  | 1 => some .RNA
  | 2 => some .RTP
  | 3 => some .RTN
  | 4 => some .RTZ
  | _ => none

theorem rmOfCode_rmCode (m : RoundingMode) : rmOfCode (rmCode m) = some m := by
  cases m <;> rfl

/-- The operations of the input on a floating-point number without a rounding mode. -/
inductive FpU where
  | neg | abs
  deriving DecidableEq, Repr

def FpU.expr : FpU → Expr → Expr
  | .neg => .FPUMinus
  | .abs => .FPAbs

def FpU.op : FpU → Int → Int → Int → Int
  | .neg => fp_neg
  | .abs => fp_abs

/-- The operations of the input on two floating-point numbers without a rounding mode. -/
inductive FpB where
  | min | max
  deriving DecidableEq, Repr

def FpB.expr : FpB → Expr → Expr → Expr
  | .min => .FPMin
  | .max => .FPMax

def FpB.op : FpB → FPOp
  | .min => .FPMinOp
  | .max => .FPMaxOp

/-- The operations of the input on a floating-point number with a rounding mode. -/
inductive FpRU where
  | sqrt | rti
  deriving DecidableEq, Repr

def FpRU.expr : FpRU → Expr → Expr → Expr
  | .sqrt => .Sqrt
  | .rti => .FPRound

def FpRU.op : FpRU → RoundingMode → Int → Int → Int → Int
  | .sqrt => fp_sqrt
  | .rti => fp_round_integral

/-- The operations of the input on two floating-point numbers with a rounding mode. -/
inductive FpRB where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def FpRB.expr : FpRB → Expr → Expr → Expr → Expr
  | .add => .FPAdd
  | .sub => .FPSub
  | .mul => .FPMul
  | .div => .FPDiv

def FpRB.op : FpRB → FPOp
  | .add => .FPAddOp
  | .sub => .FPSubOp
  | .mul => .FPMulOp
  | .div => .FPDivOp

/-- An operation on floating-point numbers of the format `e`, `s`, which the input's are lowered
to calls of a function of Logos that stands for it on the bits of its operands, and on the code of
its rounding mode (`Inox/Opaque.lean`): a comparison, a test of a class, and the operations whose
results are floating-point numbers of the format. -/
inductive FpFn where
  | cmp (c : FpCmp) (e s : Int)
  | cls (c : FPClass) (e s : Int)
  | un (u : FpU) (e s : Int)
  | bin (b : FpB) (e s : Int)
  | run (u : FpRU) (e s : Int)
  | rbin (b : FpRB) (e s : Int)
  | fma (e s : Int)
  /-- the conversion of the floating-point numbers of the format `e2`, `s2` to the format -/
  | cast (e s e2 s2 : Int)
  /-- the conversion of the bit-vectors of the signedness `sg` and of the width `w` -/
  | ofBv (sg : Bool) (w e s : Int)
  /-- the conversion of the real numbers to the format -/
  | ofReal (e s : Int)
  /-- the floating-point number of bits of the format -/
  | fromBits (e s : Int)
  /-- the real number of a floating-point number of the format -/
  | toReal (e s : Int)
  /-- the conversion of a floating-point number of the format to the bit-vectors of the signedness
  `sg` and of the width `w`, which saturates, as Inox's semantics has it -/
  | toBv (sg : Bool) (w e s : Int)

/-- Boolean equality on `FpFn`. -/
def fpFnEqB : FpFn → FpFn → Bool
  | .cmp c e s, .cmp c' e' s' => decide (c = c') && e == e' && s == s'
  | .cls c e s, .cls c' e' s' => fpClassEqB c c' && e == e' && s == s'
  | .un u e s, .un u' e' s' => decide (u = u') && e == e' && s == s'
  | .bin b e s, .bin b' e' s' => decide (b = b') && e == e' && s == s'
  | .run u e s, .run u' e' s' => decide (u = u') && e == e' && s == s'
  | .rbin b e s, .rbin b' e' s' => decide (b = b') && e == e' && s == s'
  | .fma e s, .fma e' s' => e == e' && s == s'
  | .cast e s e2 s2, .cast e' s' e2' s2' => e == e' && s == s' && e2 == e2' && s2 == s2'
  | .ofBv sg w e s, .ofBv sg' w' e' s' => sg == sg' && w == w' && e == e' && s == s'
  | .ofReal e s, .ofReal e' s' => e == e' && s == s'
  | .fromBits e s, .fromBits e' s' => e == e' && s == s'
  | .toReal e s, .toReal e' s' => e == e' && s == s'
  | .toBv sg w e s, .toBv sg' w' e' s' => sg == sg' && w == w' && e == e' && s == s'
  | _, _ => false

theorem fpFnEqB_eq {a b : FpFn} (h : fpFnEqB a b = true) : a = b := by
  cases a <;> cases b <;>
    simp only [fpFnEqB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h <;>
    try contradiction
  all_goals first
    | (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
    | (obtain ⟨⟨hc, rfl⟩, rfl⟩ := h; rw [fpClassEqB_eq hc])
    | (obtain ⟨rfl, rfl⟩ := h)
    | (obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h; rfl)

/-- The types of the parameters of the function of Logos that stands for an operation on
floating-point numbers: the bit-vectors of the code of its rounding mode and of the bits of its
operands. -/
def FpFn.params : FpFn → List Ty
  | .cmp _ e s | .bin _ e s => List.replicate 2 (.BVType false (e + s))
  | .cls _ e s | .un _ e s => List.replicate 1 (.BVType false (e + s))
  | .run _ e s => .BVType false 3 :: List.replicate 1 (.BVType false (e + s))
  | .rbin _ e s => .BVType false 3 :: List.replicate 2 (.BVType false (e + s))
  | .fma e s => .BVType false 3 :: List.replicate 3 (.BVType false (e + s))
  | .cast _ _ e2 s2 => .BVType false 3 :: List.replicate 1 (.BVType false (e2 + s2))
  | .ofBv _ w _ _ => .BVType false 3 :: List.replicate 1 (.BVType false w)
  | .ofReal _ _ => [.BVType false 3, .RealType]
  | .fromBits e s | .toReal e s => List.replicate 1 (.BVType false (e + s))
  | .toBv _ _ e s => .BVType false 3 :: List.replicate 1 (.BVType false (e + s))

/-- The type of the result of the function of Logos that stands for an operation on
floating-point numbers. -/
def FpFn.ret : FpFn → Ty
  | .cmp _ _ _ | .cls _ _ _ => .BooleanType
  | .un _ e s | .bin _ e s | .run _ e s | .rbin _ e s | .fma e s | .cast e s _ _ | .ofBv _ _ e s
  | .ofReal e s | .fromBits e s => .BVType false (e + s)
  | .toReal _ _ => .RealType
  | .toBv _ w _ _ => .BVType false w

/-- The bit-vector of the bits `x` of a floating-point number of the format `e`, `s`, where they
are bits of the format. -/
def fpBits (e s x : Int) : Result Value :=
  if 0 < e + s ∧ 0 ≤ x ∧ x < 2 ^ (e + s).toNat then .Ok (.BVV false (e + s) x) else .Stuck

/-- The bit-vector of the bits of the conversion of `v` to the format `e`, `s`. -/
def fpCastBits (m : RoundingMode) (e s : Int) (v : Value) : Result Value :=
  match fp_cast m e s v with
  | .Ok r => fpBits e s r
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The bounds of the saturation of the conversion of a floating-point number to the bit-vectors
of the signedness `sg` and of the width `w`, as Inox prints it: the lower bound, and the upper bound
plus one. -/
def fpToBvLo (sg : Bool) (w : Int) : Int := if sg then 0 - pow2 (w - 1) else 0
def fpToBvHi (sg : Bool) (w : Int) : Int := if sg then pow2 (w - 1) else pow2 w

/-- The integer that Inox's semantics converts the floating-point number of the bits `x` of the
format `e`, `s` to, as a bit-vector of the signedness `sg` and of the width `w`: saturated to the
bounds of the bit-vectors, and `0` for NaN. -/
def fpToInt (m : RoundingMode) (sg : Bool) (w e s x : Int) : Int :=
  fp_to_int m e s x (fpToBvLo sg w) (fpToBvHi sg w - 1)

/-- The conversion of `a`, a floating-point number of the format `e`, `s`, to the bit-vectors of
the signedness `sg` and of the width `w`, as Inox prints it: SMT-LIB leaves the conversion of NaN,
of infinities and of the numbers out of range unspecified, so the conversion of SMT-LIB is guarded
by the saturation of Inox's semantics, with the bounds as bit-vectors of `w + 2` bits converted to
the format. -/
def fpToBvEnc (w : Int) (sg : Bool) (e s : Int) (r a : Expr) : Expr :=
  .IfExpr (.FPIsNaN a) (.BVLiteral sg w 0)
    (.IfExpr (.FPGreaterEquals (.FPRound r a)
        (.FPCast e s (rmExpr .RTP) (.BVLiteral true (w + 2) (fpToBvHi sg w % pow2 (w + 2)))))
      (.BVLiteral sg w ((fpToBvHi sg w - 1) % pow2 w))
      (.IfExpr (.FPLessThan (.FPRound r a)
          (.FPCast e s (rmExpr .RTN) (.BVLiteral true (w + 2) (fpToBvLo sg w % pow2 (w + 2)))))
        (.BVLiteral sg w (fpToBvLo sg w % pow2 w))
        (.FPToBV w sg r a)))

/-- The unsigned bit-vector of the bits `x` of the width `w`, where they are bits of the width. -/
def bvBits (w x : Int) : Result Value :=
  if 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat then .Ok (.BVV false w x) else .Stuck

/-- The real number of the floating-point number of the bits `x` of the format `e`, `s`, as the
semantics converts it. -/
def fpToReal (e s x : Int) : Result Value :=
  if (fp_nan e s x) = true ∨ (fp_inf e s x) = true then .Stuck else
    match fp_rat e s x with
    | .Rat n d => real n d

/-- What the function of Logos that stands for an operation on floating-point numbers evaluates
to: the operation on the floating-point numbers of the bits of its arguments, with the rounding
mode of the code of its first one where it has one. -/
def FpFn.graph : FpFn → List Value → Result Value
  | .cmp c e s, [.BVV _ _ x, .BVV _ _ y] => c.sem (.FPV e s x) (.FPV e s y)
  | .cls c e s, [.BVV _ _ x] => fp_class c (.FPV e s x)
  | .un u e s, [.BVV _ _ x] => fpBits e s (u.op e s x)
  | .bin b e s, [.BVV _ _ x, .BVV _ _ y] => fpBits e s (fp_op b.op .RNE e s x y)
  | .run u e s, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => fpBits e s (u.op m e s x)
    | none => .Stuck
  | .rbin b e s, [.BVV _ _ c, .BVV _ _ x, .BVV _ _ y] => match rmOfCode c with
    | some m => fpBits e s (fp_op b.op m e s x y)
    | none => .Stuck
  | .fma e s, [.BVV _ _ c, .BVV _ _ x, .BVV _ _ y, .BVV _ _ z] => match rmOfCode c with
    | some m => fpBits e s (fp_fma m e s x y z)
    | none => .Stuck
  | .cast e s e2 s2, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => fpCastBits m e s (.FPV e2 s2 x)
    | none => .Stuck
  | .ofBv sg w e s, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => fpCastBits m e s (.BVV sg w x)
    | none => .Stuck
  | .ofReal e s, [.BVV _ _ c, .RealV n d] => match rmOfCode c with
    | some m => fpCastBits m e s (.RealV n d)
    | none => .Stuck
  | .fromBits e s, [.BVV _ _ x] => fpBits e s (fp_canonical e s x)
  | .toReal e s, [.BVV _ _ x] => fpToReal e s x
  | .toBv sg w e s, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => bvBits w (fpToInt m sg w e s x % pow2 w)
    | none => .Stuck
  | _, _ => .Stuck

/-- The kinds of values that the relation follows: integers, which a trailing `+ 0` keeps,
primitive values, whose equality is that of the values whatever the program, any value,
tuples, of the arguments of calls, values of the datatype `s`, whose fields are of their
kinds, codes of the function values whose applications call `g`, values of an
uninterpreted sort of the input, which are integers lowered to the construction of the
constructor `c` of a datatype that wraps them, and sets and maps of elements of the kinds of
`EK`. -/
inductive LK where
  | int
  | prim
  | any
  | tuple (ks : List LK)
  | data (s : Id)
  | code (g : Id)
  | wrap (c : Id)
  /-- the Booleans -/
  | bool
  /-- sets of elements of the kind `e` -/
  | set (e : EK)
  /-- maps of keys of the kind `k` to values of the kind `w` -/
  | map (k w : EK)
  /-- sets of elements of the kind `e`, related to what they are lowered to by their members
  and not by the positions of their elements -/
  | mset (e : EK)
  /-- maps of keys of the kind `k` and values of the kind `w`, related to what they are lowered to
  up to the order of their entries -/
  | mmap (k w : EK)
  /-- bit-vectors of the signedness `s` and of the width `w`, whose bits are below `2 ^ w` -/
  | bv (s : Bool) (w : Int)
  /-- characters, lowered to the unsigned bit-vectors of 16 bits of their codes -/
  | char
  /-- the reals -/
  | real
  /-- the value of the unit type, lowered to the empty tuple -/
  | unit
  /-- signed bit-vectors of the width `w`, lowered to their unsigned bits: the parameters and
  the results of functions -/
  | sbv (w : Int)
  /-- function values of the code kind of `h`, lowered to closures of `n` parameters that apply
  them through `h` (`mkClo`) -/
  | fn (h : Id) (n : Nat)
  /-- floating-point numbers of `e` exponent bits and `s` significand bits, lowered to the
  unsigned bit-vectors of their `e + s` bits -/
  | fp (e s : Int)
  /-- rounding modes, lowered to the unsigned bit-vectors of 3 bits of their codes (`rmCode`) -/
  | rm
  /-- strings, of characters of codes below `196608`, lowered to themselves -/
  | str

mutual
/-- The equality of kinds. -/
def LK.eqB : LK → LK → Bool
  | .int, .int | .prim, .prim | .any, .any | .bool, .bool | .char, .char | .unit, .unit
  | .real, .real | .str, .str => true
  | .tuple ks, .tuple ks' => LK.eqBs ks ks'
  | .data s, .data s' | .code s, .code s' | .wrap s, .wrap s' => s == s'
  | .set e, .set e' | .mset e, .mset e' => decide (e = e')
  | .map k w, .map k' w' | .mmap k w, .mmap k' w' => decide (k = k') && decide (w = w')
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .sbv w, .sbv w' => w == w'
  | .fn h n, .fn h' n' => h == h' && n == n'
  | .fp e s, .fp e' s' => e == e' && s == s'
  | .rm, .rm => true
  | _, _ => false
/-- The equality of lists of kinds. -/
def LK.eqBs : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => LK.eqB k k' && LK.eqBs ks ks'
  | _, _ => false
end

mutual
theorem LK.eqB_eq : ∀ (a b : LK), LK.eqB a b = true → a = b
  | .int, b, h | .prim, b, h | .any, b, h | .bool, b, h | .data _, b, h | .code _, b, h
  | .wrap _, b, h | .set _, b, h | .map _ _, b, h | .mset _, b, h | .mmap _ _, b, h | .bv _ _, b, h
  | .char, b, h | .unit, b, h | .sbv _, b, h | .fn _ _, b, h | .real, b, h | .fp _ _, b, h
  | .rm, b, h | .str, b, h => by
    cases b <;> simp_all [LK.eqB]
  | .tuple ks, b, h => by
    cases b with
    | tuple ks' => rw [LK.eqBs_eq ks ks' (by simpa [LK.eqB] using h)]
    | _ => simp [LK.eqB] at h
theorem LK.eqBs_eq : ∀ (ks ks' : List LK), LK.eqBs ks ks' = true → ks = ks'
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [LK.eqBs, Bool.and_eq_true] at h
    rw [LK.eqB_eq k k' h.1, LK.eqBs_eq ks ks' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [LK.eqBs] at h
end

/-- The kind of the values of the kind `e` of elements. -/
def EK.lk : EK → LK
  | .prim .int => .int
  | .prim .bool => .bool
  | .prim .real => .real
  | .prim (.bv s w) => .bv s w
  | .wrap c => .wrap c
  | .data s => .data s
  | .set e => .mset e

/-- The erased type of the values of the primitive kind `p`. -/
def PK.ty : PK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .bv s w => .BVType s w

/-- The stored type `A` of a set of elements of the kind `e`, or of the keys or the values of a
map, erases to the type of its elements where they are primitive, as Inox's typing asks. -/
def EK.StoredOk : EK → Ty → Prop
  | .prim p, A => erase A = p.ty
  | _, _ => True

/-- The type `T` is the type of the values of the primitive kind `p`. -/
def PK.isTy : PK → Ty → Bool
  | .int, .IntegerType | .bool, .BooleanType | .real, .RealType => true
  | .bv s w, .BVType s' w' => s == s' && w == w'
  | _, _ => false

theorem PK.isTy_eq {p : PK} {T : Ty} (h : p.isTy T = true) : T = p.ty := by
  cases p <;> cases T <;> simp_all [PK.isTy, PK.ty]

/-- `EK.StoredOk`, as a check. -/
def EK.storedOkB : EK → Ty → Bool
  | .prim p, A => p.isTy (erase A)
  | _, _ => true

theorem EK.storedOk_of {e : EK} {A : Ty} (h : e.storedOkB A = true) : e.StoredOk A := by
  cases e with
  | prim p => exact PK.isTy_eq h
  | _ => trivial

/-- The elements `xs` of a set of elements of the kind `e`, or the keys of a map, are distinct
where they are primitive, as Inox's typing asks: the equality of the semantics compares
primitive values as values. -/
def EK.Distinct : EK → List Value → Prop
  | .prim _, xs => xs.Nodup
  | _, _ => True

/-- The keys of the entries of a map, as the semantics lists them. -/
abbrev entryKeys (xs : List MapEntry) : List Value := map_keys xs

/-- A list with the elements of `l`, the same for lists with the same elements: the normal form of
the elements of a set of keys. -/
noncomputable def setRep (l : List Value) : List Value :=
  Classical.epsilon fun r : List Value => ∀ v, v ∈ r ↔ v ∈ l

theorem mem_setRep {l : List Value} {v : Value} : v ∈ setRep l ↔ v ∈ l :=
  Classical.epsilon_spec (p := fun r : List Value => ∀ v, v ∈ r ↔ v ∈ l)
    ⟨l, fun _ => Iff.rfl⟩ v

theorem setRep_eq_iff {L1 L2 : List Value} : setRep L1 = setRep L2 ↔ ∀ v, v ∈ L1 ↔ v ∈ L2 := by
  constructor
  · intro h v
    rw [← mem_setRep, h, mem_setRep]
  · intro h
    have : (fun r : List Value => ∀ v, v ∈ r ↔ v ∈ L1) = fun r => ∀ v, v ∈ r ↔ v ∈ L2 :=
      funext fun r => propext (forall_congr' fun v => iff_congr Iff.rfl (h v))
    simp only [setRep, this]

mutual
/-- A value with the type arguments of its datatype values dropped and the elements of its sets
in a normal form of their normal forms (`setRep`): the equality of the semantics compares the values of the kinds whose
equality the lowering keeps as these. -/
noncomputable def keyNF : Value → Value
  | .ADTV c _ vs => .ADTV c [] (keyNFs vs)
  | .TupleV vs => .TupleV (keyNFs vs)
  | .SetV _ xs => .SetV .UnitType (setRep (keyNFs xs))
  | v => v
/-- `keyNF` of each value. -/
noncomputable def keyNFs : List Value → List Value
  | [] => []
  | v :: vs => keyNF v :: keyNFs vs
end

theorem keyNFs_eq_map : ∀ vs : List Value, keyNFs vs = vs.map keyNF
  | [] => by simp [keyNFs]
  | v :: vs => by simp [keyNFs, keyNFs_eq_map vs]

/-- Sets have the same normal form when each element of one has an element of the other of the
same normal form. -/
theorem keyNF_set_eq {t t' : Ty} {xs ys : List Value} :
    keyNF (.SetV t xs) = keyNF (.SetV t' ys) ↔
      (∀ x ∈ xs, ∃ y ∈ ys, keyNF y = keyNF x) ∧ (∀ y ∈ ys, ∃ x ∈ xs, keyNF x = keyNF y) := by
  simp only [keyNF, Value.SetV.injEq, true_and, setRep_eq_iff, keyNFs_eq_map,
    List.mem_map]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, e⟩ := (h (keyNF x)).mp ⟨x, hx, rfl⟩
      exact ⟨y, hy, e⟩
    · obtain ⟨x, hx, e⟩ := (h (keyNF y)).mpr ⟨y, hy, rfl⟩
      exact ⟨x, hx, e⟩
  · rintro ⟨h1, h2⟩ v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h1 x hx
    · rintro ⟨y, hy, rfl⟩
      exact h2 y hy

/-- The key of an entry of a map. -/
def mapEntryKey : MapEntry → Value
  | .MapEntry k _ => k

open Classical in
/-- `ys` has the entries of `xs`, those of keys equal up to type arguments (`keyNF`) in the order
they come in `xs`: lookups, which find the first entry of an equal key, find the same entry in
both. -/
def KeyStable (ys xs : List MapEntry) : Prop :=
  ∀ v, ys.filter (fun e => decide (keyNF (mapEntryKey e) = v)) =
    xs.filter (fun e => decide (keyNF (mapEntryKey e) = v))

theorem keyStable_refl (xs : List MapEntry) : KeyStable xs xs := fun _ => rfl

theorem keyStable_perm {ys xs : List MapEntry} (h : KeyStable ys xs) : ys.Perm xs := by
  classical
  rw [List.perm_iff_count]
  intro e
  have := congrArg (List.count e) (h (keyNF (mapEntryKey e)))
  rwa [List.count_filter (by simp), List.count_filter (by simp)] at this

section DropDefault
open Classical

/-- The entries of `l` whose key is of the class `v` (of the normal form `v`). -/
noncomputable def keyCls (v : Value) (l : List MapEntry) : List MapEntry :=
  l.filter fun e => decide (keyNF (mapEntryKey e) = v)

/-- The value of an entry of a map. -/
def mapEntryVal : MapEntry → Value
  | .MapEntry _ b => b

/-- The entries of a class of keys, without a lone entry of the value `d`: a lookup of the class
finds `d` either way, and removing its key empties the class either way. -/
noncomputable def dropC (d : Value) : List MapEntry → List MapEntry
  | [e] => if mapEntryVal e = d then [] else [e]
  | l => l

/-- `ys` has the entries of each class of keys of `xs` in their order, but for lone entries of the
value `d` (the default of the map), which a lookup can't tell from no entry. -/
def KeyStableD (d : Value) (ys xs : List MapEntry) : Prop :=
  ∀ v, dropC d (keyCls v ys) = dropC d (keyCls v xs)

/-- The entries of `es` but those alone in their class of keys of the value `d`. -/
noncomputable def dropX (d : Value) (es : List MapEntry) : List MapEntry :=
  es.filter fun e => !decide ((keyCls (keyNF (mapEntryKey e)) es).length = 1 ∧ mapEntryVal e = d)

theorem keyStableD_of {ys xs : List MapEntry} (h : KeyStable ys xs) (d : Value) :
    KeyStableD d ys xs := fun v => by
  simp only [keyCls]
  rw [h v]

theorem keyStableD_refl (d : Value) (xs : List MapEntry) : KeyStableD d xs xs := fun _ => rfl

theorem mem_keyCls {v : Value} {l : List MapEntry} {e : MapEntry} :
    e ∈ keyCls v l ↔ e ∈ l ∧ keyNF (mapEntryKey e) = v := by
  simp [keyCls]

theorem dropC_idem (d : Value) : ∀ l : List MapEntry, dropC d (dropC d l) = dropC d l
  | [] => rfl
  | [e] => by by_cases h : mapEntryVal e = d <;> simp [dropC, h]
  | _ :: _ :: _ => rfl

/-- Classes of the same entries but for lone entries of `d` have the same entries after their
first. -/
theorem dropC_tail {d : Value} : ∀ {C1 C2 : List MapEntry}, dropC d C1 = dropC d C2 →
    C1.tail = C2.tail
  | [], [], _ => rfl
  | [], [_], _ => rfl
  | [_], [], _ => rfl
  | [_], [_], _ => rfl
  | [], _ :: _ :: _, h => by
    simp only [dropC] at h; cases h
  | _ :: _ :: _, [], h => by
    simp only [dropC] at h; cases h
  | [e], _ :: _ :: _, h => by
    simp only [dropC] at h
    split at h <;> simp at h
  | _ :: _ :: _, [e], h => by
    simp only [dropC] at h
    split at h <;> simp at h
  | _ :: _ :: _, _ :: _ :: _, h => by
    simp only [dropC] at h
    rw [h]

theorem keyCls_dropX (d v : Value) (es : List MapEntry) :
    keyCls v (dropX d es) = dropC d (keyCls v es) := by
  have h1 : keyCls v (dropX d es) = (keyCls v es).filter
      (fun e => !decide ((keyCls v es).length = 1 ∧ mapEntryVal e = d)) := by
    simp only [keyCls, dropX, List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases he : keyNF (mapEntryKey e) = v
    · subst he; simp
    · simp [he]
  rw [h1]
  generalize keyCls v es = C
  match C with
  | [] => simp [dropC]
  | [e] => by_cases h : mapEntryVal e = d <;> simp [dropC, h]
  | a :: b :: l => simp [dropC]

theorem dropX_subset (d : Value) (es : List MapEntry) : dropX d es ⊆ es :=
  fun _ h => (List.mem_filter.mp h).1

end DropDefault

theorem entryKeys_eq_map : ∀ xs : List MapEntry,
    entryKeys xs = xs.map fun | .MapEntry k _ => k
  | [] => by simp [map_keys]
  | .MapEntry k _ :: xs => by simp [map_keys, entryKeys_eq_map xs]

/-- The kind at the position `i` of `ks`, from 1, as `nth` finds a value. -/
def nthK : List LK → Int → Option LK
  | [], _ => none
  | k :: ks, i => if i = 1 then some k else nthK ks (i - 1)

/-- The value `v` is of the kind `k`, where the constructors of `T` construct values of their
datatypes from fields of their kinds. -/
inductive Has (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) :
    LK → Value → Prop where
  | int (n : Int) : Has T Cd .int (.IntV n)
  | prim {v : Value} (h : IsPrim v = true) : Has T Cd .prim v
  | any (v : Value) : Has T Cd .any v
  | tupleNil : Has T Cd (.tuple []) (.TupleV [])
  | tupleCons {k : LK} {ks : List LK} {v : Value} {vs : List Value} (h : Has T Cd k v)
      (hr : Has T Cd (.tuple ks) (.TupleV vs)) : Has T Cd (.tuple (k :: ks)) (.TupleV (v :: vs))
  | data {s c : Id} {tps : List Ty} {ks : List LK} {vs : List Value} (hc : T c = some (s, tps, ks))
      (h : Has T Cd (.tuple ks) (.TupleV vs)) : Has T Cd (.data s) (.ADTV c tps vs)
  | code {g : Id} {v : Value} (h : Cd g v) : Has T Cd (.code g) v
  | wrap {c : Id} (i : Int) : Has T Cd (.wrap c) (.IntV i)
  | bool (b : Bool) : Has T Cd .bool (.BoolV b)
  /-- a set of elements of the kind `e`, of a stored type of their type and of distinct elements
  where they are primitive (`EK.StoredOk`, `EK.Distinct`) -/
  | set {e : EK} {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, Has T Cd e.lk x)
      (hA : e.StoredOk A) (hn : e.Distinct xs) :
      Has T Cd (.set e) (.SetV A xs)
  /-- a map of keys of the kind `k` and values of the kind `w`, of stored types of their types
  and of distinct keys where they are primitive -/
  | map {k w : EK} {A B : Ty} {xs : List MapEntry} {d : Value}
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd w.lk b)
      (hd : Has T Cd w.lk d) (hA : k.StoredOk A) (hB : w.StoredOk B)
      (hn : k.Distinct (entryKeys xs)) : Has T Cd (.map k w) (.MapV A B xs d)
  | mset {e : EK} {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, Has T Cd e.lk x)
      (hA : e.StoredOk A) (hn : e.Distinct xs) :
      Has T Cd (.mset e) (.SetV A xs)
  | mmap {k w : EK} {A B : Ty} {xs : List MapEntry} {d : Value}
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd w.lk b)
      (hd : Has T Cd w.lk d) (hA : k.StoredOk A) (hB : w.StoredOk B)
      (hn : k.Distinct (entryKeys xs)) : Has T Cd (.mmap k w) (.MapV A B xs d)
  | bv {s : Bool} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      Has T Cd (.bv s w) (.BVV s w x)
  | char {c : Int} (h : 0 ≤ c ∧ c < 65536) : Has T Cd .char (.CharV c)
  | unit : Has T Cd .unit .UnitV
  /-- the reals, which the semantics reduces: fractions of a positive denominator, reduced -/
  | real {n d : Int} (h : 0 < d ∧ Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
      Has T Cd .real (.RealV n d)
  | sbv {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) : Has T Cd (.sbv w) (.BVV true w x)
  | fn {h : Id} {n : Nat} {v : Value} (hc : Cd h v) : Has T Cd (.fn h n) v
  | fp {e s x : Int} (h : 0 ≤ x ∧ x < 2 ^ (e + s).toNat) (hc : fp_canonical e s x = x) :
      Has T Cd (.fp e s) (.FPV e s x)
  | rm (m : RoundingMode) : Has T Cd .rm (.RoundingModeV m)
  | str {xs : List Int} (h : ∀ c ∈ xs, 0 ≤ c ∧ c < 196608) : Has T Cd .str (.StringV xs)

/-- The kinds that `VK` takes as `VR`: other than tuples and uninterpreted sorts. -/
def LK.plain : LK → Bool
  | .tuple _ | .wrap _ | .set _ | .map _ _ | .mset _ | .mmap _ _ | .char | .unit | .sbv _
  | .fn _ _ | .fp _ _ | .rm => false
  | _ => true

/-- The kinds of the integers and of the Booleans, that `VK` takes as `VR`, whose primitive
values are lowered to themselves. -/
def LK.primLike : LK → Bool
  | .int | .prim | .bool => true
  | _ => false

/-- The kind `k` is in the kind `k'`: a tuple of components of kinds that `VK` takes as `VR` is
of any value. -/
def Sub : LK → LK → Bool
  | .int, .int | .int, .prim | .int, .any | .prim, .prim | .prim, .any | .any, .any => true
  | .data s, .data s' => s == s'
  | .data _, .any => true
  | .code g, .code g' => g == g'
  | .code _, .any => true
  | .wrap c, .wrap c' => c == c'
  | .bool, .bool | .bool, .prim | .bool, .any => true
  | .set e, .set e' => decide (e = e')
  | .set e, .mset e' => decide (e = e')
  | .mset e, .mset e' => decide (e = e')
  | .map k w, .map k' w' => decide (k = k') && decide (w = w')
  | .map k w, .mmap k' w' => decide (k = k') && decide (w = w')
  | .mmap k w, .mmap k' w' => decide (k = k') && decide (w = w')
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .bv _ _, .prim | .bv _ _, .any => true
  | .real, .real | .real, .prim | .real, .any => true
  | .str, .str | .str, .prim | .str, .any => true
  | .char, .char | .unit, .unit => true
  | .sbv w, .sbv w' => w == w'
  | .fn h n, .fn h' n' => h == h' && n == n'
  | .fp e s, .fp e' s' => e == e' && s == s'
  | .rm, .rm => true
  | .tuple ks, .any => ks.all LK.plain
  | .tuple ks, .tuple ks' => LK.eqBs ks ks'
  | _, _ => false

theorem has_sub {T : Id → Option (Id × List Ty × List LK)} {k k' : LK} (hs : Sub k k' = true) {v : Value}
    (h : Has T Cd k v) : Has T Cd k' v := by
  cases k <;> cases k' <;> simp [Sub] at hs
  all_goals first
    | exact h
    | exact .any v
    | (cases h; exact .prim rfl)
    | (subst hs; exact h)
    | (obtain ⟨rfl, rfl⟩ := hs; exact h)
    | (subst hs; cases h with | set h hA hn => exact .mset h hA hn)
    | (obtain ⟨rfl, rfl⟩ := hs; cases h with
        | map hk hw hd hA hB hn => exact .mmap hk hw hd hA hB hn)
    | (obtain rfl := LK.eqBs_eq _ _ hs; exact h)

/-- What the lowering does with the names of the input: each function with the function that
it is lowered to, the kinds of its parameters and the kind of its result, each constructor
with the constructor that it is lowered to, and each field with its field. -/
structure LSig where
  funs : Id → Option (Id × List LK × LK)
  ctors : Id → Option Id
  fields : Id → Option Id
  /-- the datatype of each constructor, with the type arguments of its values, without
  refinements, and the kinds of its fields at these type arguments -/
  kinds : Id → Option (Id × List Ty × List LK) := fun _ => none
  /-- the datatype of each field, with its kind -/
  fieldKinds : Id → Option (Id × LK) := fun _ => none
  /-- the parameter of the invariant of each constructor of a sort with an invariant, its fields
  and the body of the invariant -/
  invs : Id → Option (Id × List Param × Expr) := fun _ => none
  /-- the sorts without type parameters whose values the link relates to values of their
  datatypes as such, where they witness parameters of quantifiers -/
  dsorts : Id → Bool := fun _ => false
  /-- the type arguments, without their refinements, of the instance of each sort of `dsorts` -/
  dtargs : Id → List Ty := fun _ => []
  /-- the kinds of the arguments and of the result of each function that applications of
  function values are lowered to, whose first argument is the code of the function value -/
  apps : Id → Option (List LK × LK) := fun _ => none
  /-- the uninterpreted functions of the input that calls without type arguments call, with
  the function of no parameters of Logos that gives the code of their interpretation and the
  function that applications of function values of that code call -/
  unints : Id → Option (Id × Id) := fun _ => none
  /-- the parameters and the body of each function of the input that the lowering inlines -/
  inl : Id → Option (List Id × Expr) := fun _ => none
  /-- the type parameters of each function of the input that the lowering inlines at an
  instance -/
  inlT : Id → Option (List Id) := fun _ => none
  /-- the constructor and the datatype that wrap the integers of each type parameter -/
  wraps : Id → Option (Id × Id) := fun _ => none
  /-- the types of the type parameters in scope: those of the instance of the function whose
  body is lowered -/
  tenv : List (Id × Ty) := []
  /-- the type arguments of the one instance of each function of the input with type
  parameters that the lowering lowers at an instance -/
  finst : Id → Option (List Ty) := fun _ => none
  /-- the uninterpreted functions of the input that calls with type arguments call, with the
  type arguments of the one instance of the calls, the function of no parameters of Logos that
  gives the code of its interpretation, and the function that applications of function values of
  that code call -/
  unintsT : Id → Option (List Ty × Id × Id) := fun _ => none
  /-- the uninterpreted functions of the input without type arguments whose calls the lowering
  guards by the typing of the code of their interpretation: the typing symbol of the query of that
  code, which holds of it (`hUn`) -/
  utyp : Id → Option Id := fun _ => none
  /-- the uninterpreted functions of the input without type arguments whose refined results the
  lowering also guards by their typing: the typing symbol of the query of the integers or the
  Booleans that they refine, which holds of their results (`hRef`) -/
  rtyp : Id → Option Id := fun _ => none
  /-- the functions of the input whose calls are lowered to calls of a free function of the
  program of Logos that the graph answers as the function of the input (`hGF`), with the kinds of
  its parameters and of its result, integers and Booleans -/
  gfuns : Id → Option (Id × List LK × LK) := fun _ => none
  /-- the typing symbols of the program of Logos of integers, with the types of the input whose
  typing at integers the graph answers them by (`hTI`) -/
  tysI : Id → Option Ty := fun _ => none
  /-- the uninterpreted functions of the input without type arguments whose results are refined,
  with the parameters and the result of the refinement and the refinement, which the lowering
  assumes of their calls -/
  urefs : List (Id × List Id × Id × Expr) := []
  /-- the functions of `funs` whose bodies are lowered without assuming refinements of results
  of calls, which the lowering of these refinements calls -/
  rfuns : Id → Option (Id × List LK × LK) := fun _ => none
  /-- the functions of the lowered program that merges of maps are lowered to calls of, which
  evaluate to the merge of their arguments (`MergeOk`), at the key kinds that their quantifiers
  range over -/
  merges : Id → EK → Bool := fun _ _ => false
  /-- the functions of the lowered program that constant maps are lowered to calls of, which
  evaluate to the constant map of their argument (`ConstOk`) -/
  consts : Id → Bool := fun _ => false
  /-- the functions of the lowered program that operations on floating-point numbers are lowered
  to calls of, which evaluate to the operation on the floating-point numbers of the bits of
  their arguments (`FpOk`) -/
  fps : Id → Option FpFn := fun _ => none
  /-- the function of the lowered program that merges of maps of the given key and value kinds
  are lowered to calls of -/
  mergeOf : EK → EK → Option Id := fun _ _ => none
  /-- the function of the lowered program that constant maps of the given key and value types
  are lowered to calls of -/
  constOf : Ty → Ty → Option Id := fun _ _ => none
  /-- the function of the lowered program that an operation on floating-point numbers is lowered
  to calls of -/
  fpOf : FpFn → Option Id := fun _ => none
  /-- the datatypes of the input whose values the lowering keeps the equality of: those without
  an equality of their own, of fields of the kinds of `eqKind` -/
  eqSorts : Id → Bool := fun _ => false
  /-- the functions of the input whose bodies are held (`Inox.Joined.heldSet`): the predicates
  of the refinements that the checks read are held with them, so that they have the same values
  in the semantics and in the evaluator of the proofs (`Inox.Joined.RefsHeld`) -/
  held : List Id := []
  /-- the typing functions of the instances of datatypes of the input with refined type
  arguments that the lowering guards the quantifiers over them with: each type of the input, with
  its typing function and the datatype of Logos of its values (`Inox.Joined.typFnOk`) -/
  typFns : List (Ty × Id × Id) := []
  /-- the constants of the lowered program that name the closures of lambdas of the input, with
the parameters and the body of the lambda, the function that applies their code, the number of
its parameters, and the variables of the input of primitive values that the lambda captures,
each with the constant of the lowered program whose call without arguments gives its value -/
  lams : Id → Option (List Param × Expr × Id × Nat × List (Id × Id)) := fun _ => none
  /-- the variables of primitive values that the lambda of each constant of `lams` captures and
whose values its call takes as arguments: each with the variable of the query that gives its value
(a witness of a quantifier), in the order of the arguments of the call -/
  lamArgs : Id → List (Id × Id) := fun _ => []
  /-- the dispatchers of codes whose codes the constants of the query of integers that name
closures of lambdas are: the lowering compares these lambdas with the function values of the
kind `.code` of the dispatcher -/
  lcode : Id → Option Id := fun _ => none
  /-- the constants of the query that name the codes of the closures of lambdas of the input,
with the parameters and the body of the lambda and the dispatcher of the codes: the arguments
of their calls are the variables of `lamArgs` -/
  lamsC : Id → Option (List Param × Expr × Id) := fun _ => none
  /-- the variables of `lamArgs` of each constant of `lamsC` that are function values passed as
their codes, with the dispatcher of their codes, which the function of the constant decodes; the
others are integers -/
  lamFn : Id → Id → Option Id := fun _ _ => none

/-- The kinds of values whose equality the lowering keeps: integers, primitive values, Booleans
and the values of the datatypes of `E`. -/
def eqKind (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ => true
  | .data s => E s
  | _ => false

/-- `S` where the types of the type parameters in scope are `Θ`. -/
def LSig.at (S : LSig) (Θ : List (Id × Ty)) : LSig := { S with tenv := Θ }

/-- `S` in the body of the function `f` of the type parameters `tparams`: where these have the
types of the instance of `f`, if the lowering lowers it at one, and no other. -/
def LSig.scope (S : LSig) (f : Id) (tparams : List Id) : LSig :=
  S.at (match S.finst f with
    | some θ => tparams.zip θ
    | none => [])

/-- `S` where the refinements of results of calls are lowered: with the functions of `rfuns`,
no refinements of results of calls assumed, and no type parameters in scope. -/
def LSig.base (S : LSig) : LSig :=
  { S with
    funs := S.rfuns, urefs := [], tenv := [], merges := fun _ _ => false, consts := fun _ => false,
    fps := fun _ => none, mergeOf := fun _ _ => none, constOf := fun _ _ => none,
    fpOf := fun _ => none }

/-- The types that are the same in all type environments: the integers and the Booleans. -/
def atomTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The type arguments `tps` are the types `θ`, the integers or the Booleans, where the type
parameters have the types `Θ`. -/
def TysAt (Θ : List (Id × Ty)) : List Ty → List Ty → Prop
  | [], [] => True
  | t :: ts, u :: us => (atomTy u = true ∧ (t = u ∨ ∃ a, t = .TypeParameter a ∧
    Θ.lookup a = some u)) ∧ TysAt Θ ts us
  | _, _ => False

/-- The type parameters have the types `Θ` in the type environment of `env`. -/
def TyOk (O : Oracle) (Θ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ a u, Θ.lookup a = some u → O.resolve (env_types env) (.TypeParameter a) = u

theorem tyOk_nil (O : Oracle) (env : Env) : TyOk O [] env := fun _ _ h => by simp at h

theorem tyOk_types {O : Oracle} {Θ : List (Id × Ty)} {env env' : Env} (h : TyOk O Θ env)
    (he : env_types env' = env_types env) : TyOk O Θ env' := fun a u hu => by
  rw [he]; exact h a u hu

theorem resolve_atom {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) {u : Ty}
    (h : atomTy u = true) : O.resolve tenv u = u := by
  cases u <;> simp [atomTy] at h <;> rw [hO.resolve]

/-- Type arguments of their types resolve to them. -/
theorem tysAt_resolve {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) : ∀ {tps θ : List Ty}, TysAt Θ tps θ →
      O.resolve_all (env_types env) tps = θ
  | [], [], _ => by rw [hO.resolve_all]
  | t :: ts, u :: us, ⟨⟨hu, h⟩, hs⟩ => by
    rw [hO.resolve_all]
    show O.resolve _ t :: O.resolve_all _ ts = u :: us
    rw [tysAt_resolve hO hT hs]
    rcases h with rfl | ⟨a, rfl, ha⟩
    · rw [resolve_atom hO _ hu]
    · rw [hT a u ha]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Type arguments of their types erase to them. -/
theorem tysAt_erase {Θ : List (Id × Ty)} : ∀ {tps θ : List Ty}, TysAt Θ tps θ → erase_all θ = θ
  | [], [], _ => by simp [erase_all]
  | _ :: _, u :: _, ⟨⟨hu, _⟩, hs⟩ => by
    cases u <;> simp [atomTy] at hu <;> simp [erase_all, erase, tysAt_erase hs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The type parameters of a function, where its type arguments resolve to `θ`, have the types
of `θ` in the type environment of its body. -/
theorem tyOk_bind {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {bs : List Binding} :
    ∀ {tparams : List Id} {tps θ : List Ty}, O.resolve_all tenv tps = θ →
      TyOk O (tparams.zip θ) (Env.Env (bind_types tparams tps tenv) bs)
  | [], _, _, _ => fun _ _ h => by simp at h
  | _ :: _, [], θ, h => by
    rw [hO.resolve_all] at h; subst h; intro _ _ h; simp at h
  | a :: as, t :: ts, θ, h => by
    rw [hO.resolve_all] at h; subst h
    intro b u hb
    have ih := tyOk_bind hO (bs := bs) (tparams := as) (tps := ts) (θ := O.resolve_all tenv ts) rfl
    simp only [List.zip_cons_cons, List.lookup_cons] at hb
    rw [hO.resolve]
    simp only [env_types, bind_types, lookup_type]
    by_cases hab : b = a
    · subst hab
      simp only [beq_self_eq_true, Option.some.injEq] at hb
      subst hb
      simp
    · have hb' : (b == a) = false := by simp [hab]
      rw [hb'] at hb
      have := ih b u hb
      rw [hO.resolve] at this
      simpa [env_types, hab] using this

/-- What the codes of function values stand for: the class of the function values of each
code. -/
abbrev Codes := Int → Option (Value → Prop)

mutual
/-- The value `v` of the input is the value `v'` of the lowered program up to the names of
the constructors, which are those of `K`. -/
inductive VR (K : Id → Option Id) (C : Codes) : Value → Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : VR K C v v
  | adt {c c' : Id} {tps tps' : List Ty} {vs vs' : List Value} (h : K c = some c')
      (hs : VRs K C vs vs') : VR K C (.ADTV c tps vs) (.ADTV c' tps' vs')
  | tuple {vs vs' : List Value} (hs : VRs K C vs vs') : VR K C (.TupleV vs) (.TupleV vs')
  | code {ps : List Param} {body : Expr} {env : Env} {j : Int} {B : Value → Prop}
      (h : C j = some B) (hb : B (.ClosureV ps body env)) :
      VR K C (.ClosureV ps body env) (.IntV j)
  /-- Propositions, which only their truth reads. -/
  | prop (p p' : Expr) (env env' : Env) : VR K C (.PropV p env) (.PropV p' env')
  /-- Sets of primitive values, which are lowered to themselves, of stored types of one erasure.
  -/
  | set {A A' : Ty} {xs : List Value} (he : erase A = erase A')
      (hp : ∀ x ∈ xs, IsPrim x = true) : VR K C (.SetV A xs) (.SetV A' xs)
  /-- Maps of primitive keys and values, which are lowered to themselves, of stored types of one
  erasure. -/
  | map {A B A' B' : Ty} {es : List MapEntry} {d : Value} (hA : erase A = erase A')
      (hB : erase B = erase B')
      (hp : ∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true)
      (hd : IsPrim d = true) : VR K C (.MapV A B es d) (.MapV A' B' es d)
inductive VRs (K : Id → Option Id) (C : Codes) : List Value → List Value → Prop where
  | nil : VRs K C [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : VR K C v v') (hs : VRs K C vs vs') :
      VRs K C (v :: vs) (v' :: vs')
end

/-- The lists `xs` and `xs'` are related by `R`, member by member: each of `xs` is related to one
of `xs'`, and each of `xs'` to one of `xs`. -/
def Pm (R : Value → Value → Prop) (xs xs' : List Value) : Prop :=
  (∀ x ∈ xs, ∃ x' ∈ xs', R x x') ∧ ∀ x' ∈ xs', ∃ x ∈ xs, R x x'

theorem pm_mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) {xs xs' : List Value}
    (h : Pm R xs xs') : Pm R' xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := h.1 x hx; ⟨x', hx', hR _ _ r⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := h.2 x' hx'; ⟨x, hx, hR _ _ r⟩⟩

theorem pm_cons {R : Value → Value → Prop} {v v' : Value} {xs xs' : List Value} (hv : R v v')
    (h : Pm R xs xs') : Pm R (v :: xs) (v' :: xs') := by
  refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨v', .head _, hv⟩
    · obtain ⟨y, hy, r⟩ := h.1 x hx; exact ⟨y, .tail _ hy, r⟩
  · rcases List.mem_cons.mp hx' with rfl | hx'
    · exact ⟨v, .head _, hv⟩
    · obtain ⟨y, hy, r⟩ := h.2 x' hx'; exact ⟨y, .tail _ hy, r⟩

/-- Lists that are related position by position are related member by member. -/
theorem pw_pm {R : Value → Value → Prop} :
    ∀ {xs xs' : List Value}, Pw R xs xs' → Pm R xs xs'
  | [], [], _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩ => pm_cons h1 (pw_pm h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

/-- The value `v` is of the kind `e` of elements. -/
abbrev HE (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) (e : EK)
    (v : Value) : Prop := Has T Cd e.lk v

/-- The value `v` of the input of the kind `e` is lowered to `v'`. -/
def VE (K : Id → Option Id) (C : Codes) : EK → Value → Value → Prop
  | .prim p, v, v' => p.ofV v ∧ v' = v
  | .wrap c, v, v' => ∃ i tps, v = .IntV i ∧ v' = .ADTV c tps [.IntV i]
  | .data _, v, v' => VR K C v v'
  | .set e, .SetV _ xs, .SetV _ xs' => Pm (VE K C e) xs xs'
  | .set _, _, _ => False

/-- The elements `xs` of a set of the input of the kind `e` are lowered to `xs'`, position by
position. -/
abbrev VEs (K : Id → Option Id) (C : Codes) (e : EK) : List Value → List Value → Prop :=
  Pw (VE K C e)

/-- The entries `xs` of a map of the input are lowered to `xs'`, position by position, their
keys of the kind `k` and their values of the kind `w`. -/
abbrev VEntries (K : Id → Option Id) (C : Codes) (k w : EK) :
    List MapEntry → List MapEntry → Prop :=
  PwE (VE K C k) (VE K C w)

/-- The elements `xs` of a set of the input of the kind `e` are lowered to `xs'`, member by
member: each of `xs` is lowered to one of `xs'`, and each of `xs'` is what one of `xs` is lowered
to. -/
def MS (K : Id → Option Id) (C : Codes) (e : EK) (xs xs' : List Value) : Prop :=
  Pm (VE K C e) xs xs'

/-- The value `v` of the input is of the kind `e` and is lowered to `v'`. -/
def VH (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
    (K : Id → Option Id) (C : Codes) (e : EK) (v v' : Value) : Prop :=
  Has T Cd e.lk v ∧ VE K C e v v'

theorem vr_prim {K : Id → Option Id} {v v' : Value} (h : VR K C v v') (hp : IsPrim v = true) :
    v' = v := by
  cases h with
  | prim _ => rfl
  | adt _ _ => simp [IsPrim] at hp
  | tuple _ => simp [IsPrim] at hp
  | prop _ _ _ _ => simp [IsPrim] at hp
  | code _ _ => simp [IsPrim] at hp
  | set _ _ => simp [IsPrim] at hp
  | map _ _ _ _ => simp [IsPrim] at hp

theorem vr_has {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {v v' : Value}
    (h : VR K C v v') : ∀ {k : LK}, Has T Cd k v → k = .int ∨ k = .prim → v' = v
  | _, .int _, _ => vr_prim h rfl
  | _, .prim hp, _ => vr_prim h hp
  | _, .any _, hk => by simp at hk
  | _, .tupleNil, hk => by simp at hk
  | _, .tupleCons _ _, hk => by simp at hk
  | _, .data _ _, hk => by simp at hk
  | _, .code _, hk => by simp at hk
  | _, .wrap _, hk => by simp at hk
  | _, .bool _, hk | _, .set .., hk | _, .map .., hk | _, .mset .., hk | _, .mmap .., hk | _, .bv _, hk
  | _, .char _, hk | _, .unit, hk | _, .sbv _, hk | _, .real _, hk | _, .fp _ _, hk | _, .rm _, hk =>
    by simp at hk

/-- The codes that the function values passed to each dispatcher may have (`ct`), checked also
inside data, through the kinds of the fields of each constructor (`fk`); `plain` checks nothing,
as by default. `wk` gives the types that the variables of the query that witness function values
are coded at. -/
structure DCodes where
  ct : Id → Int → Bool
  fk : Id → Option (List LK)
  plain : Bool
  wk : List (Id × Ty)

/-- No check of the codes. -/
def DCodes.all : DCodes := ⟨fun _ _ => true, fun _ => none, true, []⟩

/-- The codes `C` of the dispatcher `h` that `CT` accepts: the codes that the function values
passed where `h` applies them may have. -/
def codesAt (CT : DCodes) (h : Id) (C : Codes) : Codes :=
  fun j => if (CT.plain || CT.ct h j) = true then C j else none

mutual
/-- The codes of the function values of `v`, lowered to `v'`, at the positions of the kinds of a
dispatcher, are codes that `CT` accepts for it, through tuples and the fields of data. -/
inductive DF (CT : DCodes) : LK → Value → Value → Prop where
  | code {h : Id} {v v' : Value}
      (hj : ∀ ps b env j, v = .ClosureV ps b env → v' = .IntV j → CT.ct h j = true) :
      DF CT (.code h) v v'
  | tuple {ks : List LK} {v v' : Value}
      (h : ∀ vs vs', v = .TupleV vs → v' = .TupleV vs' → DFs CT ks vs vs') : DF CT (.tuple ks) v v'
  | data {s c c' : Id} {tps tps' : List Ty} {ks : List LK} {vs vs' : List Value}
      (hc : CT.fk c = some ks) (h : DFs CT ks vs vs') :
      DF CT (.data s) (.ADTV c tps vs) (.ADTV c' tps' vs')
  | dataNo {s : Id} {v v' : Value}
      (hv : ∀ c tps vs c' tps' vs', v = .ADTV c tps vs → v' = .ADTV c' tps' vs' → False) :
      DF CT (.data s) v v'
  | other {k : LK} {v v' : Value} (hc : ∀ h, k ≠ .code h) (ht : ∀ ks, k ≠ .tuple ks)
      (hd : ∀ s, k ≠ .data s) : DF CT k v v'
  /-- a value without closures, which has no codes -/
  | noClo {k : LK} {v v' : Value} (h : has_closure v = false) : DF CT k v v'
inductive DFs (CT : DCodes) : List LK → List Value → List Value → Prop where
  | nil : DFs CT [] [] []
  | cons {k : LK} {ks : List LK} {v v' : Value} {vs vs' : List Value} (h : DF CT k v v')
      (hs : DFs CT ks vs vs') : DFs CT (k :: ks) (v :: vs) (v' :: vs')
end

mutual
/-- The value `v` of the input is the value `v'` of the lowered program, of the kind `k`: as `VR`
relates them, except that an integer of an uninterpreted sort is lowered to the construction of
its wrapper, of any type arguments, and that the components of a tuple are of their kinds. The
codes of function values of the kinds of a dispatcher `h` are those of `C` that `CT` accepts for
`h`, also in data (by default all codes). -/
def VK (K : Id → Option Id) (C : Codes) (k : LK) (v v' : Value)
    (CT : DCodes := DCodes.all) : Prop :=
  match k, v, v' with
  | .int, v, v' => VR K C v v'
  | .prim, v, v' => VR K C v v'
  | .any, v, v' => VR K C v v'
  | .data s, v, v' => bif CT.plain then VR K C v v' else VR K C v v' ∧ DF CT (.data s) v v'
  | .code h, v, v' => bif CT.plain then VR K C v v' else VR K C v v' ∧ DF CT (.code h) v v'
  | .wrap c, v, v' => ∃ i tps, v = .IntV i ∧ v' = .ADTV c tps [.IntV i]
  | .bool, v, v' => VR K C v v'
  | .tuple ks, .TupleV vs, .TupleV vs' => VKs K C ks vs vs' CT
  | .tuple _, _, _ => False
  | .set e, .SetV _ xs, .SetV _ xs' => VEs K C e xs xs'
  | .set _, _, _ => False
  | .map k w, .MapV _ _ xs d, .MapV _ _ xs' d' => bif CT.plain
    then VEntries K C k w xs xs' ∧ VE K C w d d'
    else (VEntries K C k w xs xs' ∧ VE K C w d d') ∧
      PwE (fun _ _ => True) (DF CT w.lk) xs xs' ∧ DF CT w.lk d d'
  | .map _ _, _, _ => False
  | .mset e, .SetV _ xs, .SetV _ xs' => MS K C e xs xs'
  | .mset _, _, _ => False
  | .mmap k w, .MapV _ _ xs d, .MapV _ _ xs' d' =>
    VE K C w d d' ∧ ∃ ys, ys ⊆ xs ∧ KeyStableD d ys xs ∧ VEntries K C k w ys xs' ∧
      (CT.plain = true ∨ PwE (fun _ _ => True) (DF CT w.lk) ys xs' ∧ DF CT w.lk d d')
  | .mmap _ _, _, _ => False
  | .bv _ _, v, v' => VR K C v v'
  | .real, v, v' => VR K C v v'
  | .char, v, v' => ∃ c, v = .CharV c ∧ v' = .BVV false 16 c
  | .unit, v, v' => v = .UnitV ∧ v' = .TupleV []
  | .sbv w, v, v' => ∃ x, v = .BVV true w x ∧ v' = .BVV false w x
  | .fn h n, v, v' => ∃ j ps, VR K (codesAt CT h C) v (.IntV j) ∧ v' = mkClo h ps j ∧
    (param_ids ps).Nodup ∧ (param_ids ps).length = n
  | .fp e s, v, v' => ∃ x, v = .FPV e s x ∧ v' = .BVV false (e + s) x
  | .rm, v, v' => ∃ m, v = .RoundingModeV m ∧ v' = .BVV false 3 (rmCode m)
  | .str, v, v' => VR K C v v'
/-- `VK` of each value, of the kind at its position. -/
def VKs (K : Id → Option Id) (C : Codes) (ks : List LK) (vs vs' : List Value)
    (CT : DCodes := DCodes.all) : Prop :=
  match ks, vs, vs' with
  | [], [], [] => True
  | k :: ks, v :: vs, v' :: vs' => VK K C k v v' CT ∧ VKs K C ks vs vs' CT
  | _, _, _ => False
end

/-- The codes `C1` are among the codes `C2`. -/
def CodesLe (C1 C2 : Codes) : Prop := ∀ j B, C1 j = some B → C2 j = some B

theorem codesAt_le (CT : DCodes) (h : Id) (C : Codes) : CodesLe (codesAt CT h C) C := by
  intro j B hj
  unfold codesAt at hj
  split at hj
  · exact hj
  · cases hj

theorem codesAt_plain {CT : DCodes} (hp : CT.plain = true) (h : Id) (C : Codes) :
    codesAt CT h C = C := by
  funext j; simp [codesAt, hp]

theorem codesAt_ct {CT : DCodes} {h : Id} {j : Int} (hj : CT.ct h j = true) (C : Codes) :
    codesAt CT h C j = C j := by
  simp [codesAt, hj]

/-- A code that `codesAt` keeps for a dispatcher, with codes checked, is one that `CT` accepts. -/
theorem codesAt_ct_of {CT : DCodes} {h : Id} {C : Codes} {j : Int} {B : Value → Prop}
    (hp : CT.plain = false) (hj : codesAt CT h C j = some B) : CT.ct h j = true := by
  unfold codesAt at hj
  split at hj
  · next hc => simpa [hp] using hc
  · cases hj

/-- Kinds of values without function values, where the datatypes of `S` have fields of such
kinds. -/
inductive NoCloK (S : Id → Prop) : LK → Prop where
  | int : NoCloK S .int
  | bool : NoCloK S .bool
  | prim : NoCloK S .prim
  | real : NoCloK S .real
  | data {s : Id} (h : S s) : NoCloK S (.data s)
  | tuple {ks : List LK} (h : ∀ k ∈ ks, NoCloK S k) : NoCloK S (.tuple ks)

/-- A value of a kind of `NoCloK` has no function values in it. -/
theorem has_noClo {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {S : Id → Prop} (hT : ∀ c s tps ks, T c = some (s, tps, ks) → S s → ∀ k ∈ ks, NoCloK S k)
    {k : LK} {v : Value} (h : Has T Cd k v) (hg : NoCloK S k) : has_closure v = false := by
  induction h with
  | int => simp [has_closure]
  | @prim w hp => cases w <;> simp_all [IsPrim, has_closure]
  | tupleNil => simp [has_closure, any_has_closure]
  | tupleCons _ _ ih ihr =>
    cases hg with
    | tuple hks =>
      have h1 := ih (hks _ (by simp))
      have h2 := ihr (.tuple fun k hk => hks k (by simp [hk]))
      simp only [has_closure, any_has_closure] at h2 ⊢
      simp [h1, h2]
  | data hc _ ih =>
    cases hg with
    | data hs =>
      have := ih (.tuple (hT _ _ _ _ hc hs))
      simpa only [has_closure] using this
  | bool => simp [has_closure]
  | real => simp [has_closure]
  | _ => cases hg

mutual
theorem vr_mono {K : Id → Option Id} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {v v' : Value}, VR K C1 v v' → VR K C2 v v'
  | _, _, .prim h => .prim h
  | _, _, .adt h hs => .adt h (vrs_mono hle hs)
  | _, _, .tuple hs => .tuple (vrs_mono hle hs)
  | _, _, .code h hb => .code (hle _ _ h) hb
  | _, _, .prop p p' env env' => .prop p p' env env'
  | _, _, .set he hp => .set he hp
  | _, _, .map hA hB hp hd => .map hA hB hp hd
theorem vrs_mono {K : Id → Option Id} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {vs vs' : List Value}, VRs K C1 vs vs' → VRs K C2 vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (vr_mono hle h) (vrs_mono hle hs)
end

theorem vk_plain {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value} :
    VK K C k v v' ↔ VR K C v v' := by
  cases k <;> simp [LK.plain] at hk <;> exact Iff.rfl

theorem vk_of_vr {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value}
    (h : VR K C v v') : VK K C k v v' := (vk_plain hk).mpr h

/-- A value of a kind of `LK.primLike` is primitive. -/
theorem has_primLike {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {k : LK} (hk : k.primLike = true) {v : Value} (h : Has T Cd k v) : IsPrim v = true := by
  cases h <;> simp_all [LK.primLike, IsPrim]

/-- A primitive value of a kind of `LK.primLike` is lowered to itself. -/
theorem vk_primLike_eq {K : Id → Option Id} {k : LK} (hk : k.primLike = true) {v v' : Value}
    (hp : IsPrim v = true) (h : VK K C k v v' CT) : v' = v := by
  cases k <;> simp [LK.primLike] at hk <;> exact vr_prim h hp

/-- Values of kinds of `LK.primLike` are lowered to themselves. -/
theorem vks_primLike_eq {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value}, ks.all LK.primLike = true →
      Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT → vs' = vs
  | [], [], [], _, _, _ => rfl
  | [], [], _ :: _, _, _, h => by simp [VKs] at h
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, _, h => by simp [VKs] at h
  | k :: ks, v :: vs, v' :: vs', hk, h, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases h with
    | tupleCons h1 hr =>
      simp only [VKs] at hv
      rw [vk_primLike_eq hk.1 (has_primLike hk.1 h1) hv.1, vks_primLike_eq hk.2 hr hv.2]

/-- `vk_of_vr` at a plain kind of no dispatcher and no data, whatever the codes of the
dispatchers. -/
theorem vk_of_vr_nc {K : Id → Option Id} {k : LK} (hk : k.plain = true)
    (hnc : ∀ h, k ≠ .code h) (hnd : ∀ s, k ≠ .data s) {v v' : Value} (h : VR K C v v') :
    VK K C k v v' CT := by
  cases k <;> simp [LK.plain] at hk
  all_goals first
    | exact h
    | exact absurd rfl (hnc _)
    | exact absurd rfl (hnd _)

theorem vk_code {K : Id → Option Id} {g : Id} {v v' : Value} :
    VK K C (.code g) v v' CT ↔ VR K C v v' ∧ (CT.plain = true ∨ DF CT (.code g) v v') := by
  simp only [VK]
  cases CT.plain <;> simp

/-- A closure of the kind of a dispatcher has a code that `CT` accepts for it. -/
theorem vk_code_clo {K : Id → Option Id} {g : Id} {ps : List Param} {b : Expr} {env : Env}
    {v' : Value} (h : VK K C (.code g) (.ClosureV ps b env) v' CT) :
    ∃ j B, v' = .IntV j ∧ codesAt CT g C j = some B ∧ B (.ClosureV ps b env) := by
  obtain ⟨hr, hd⟩ := vk_code.mp h
  cases hr with
  | prim hp => simp [IsPrim] at hp
  | @code _ _ _ j B hj hb =>
    refine ⟨j, B, rfl, ?_, hb⟩
    rcases hd with hp | hd
    · simp [codesAt, hp, hj]
    · cases hd with
      | code hc => simp [codesAt, hc ps b env j rfl rfl, hj]
      | other hc => exact absurd rfl (hc _)
      | noClo hn => simp [has_closure] at hn

/-- A closure with a code that `CT` accepts for a dispatcher is of its kind. -/
theorem vk_code_of {K : Id → Option Id} {g : Id} {ps : List Param} {b : Expr} {env : Env}
    {j : Int} {B : Value → Prop} (hj : codesAt CT g C j = some B) (hb : B (.ClosureV ps b env)) :
    VK K C (.code g) (.ClosureV ps b env) (.IntV j) CT := by
  refine vk_code.mpr ⟨.code (codesAt_le _ _ _ _ _ hj) hb, ?_⟩
  cases hp : CT.plain
  · refine .inr (.code fun ps' b' env' j' hv hv' => ?_)
    cases hv; cases hv'
    unfold codesAt at hj
    split at hj
    · next hc => simpa [hp] using hc
    · cases hj
  · exact .inl rfl

theorem vk_map_iff {K : Id → Option Id} {k w : EK} {A B A' B' : Ty} {xs xs' : List MapEntry}
    {d d' : Value} :
    VK K C (.map k w) (.MapV A B xs d) (.MapV A' B' xs' d') CT ↔
      (VEntries K C k w xs xs' ∧ VE K C w d d') ∧
        (CT.plain = true ∨ PwE (fun _ _ => True) (DF CT w.lk) xs xs' ∧ DF CT w.lk d d') := by
  simp only [VK]
  cases CT.plain <;> simp

theorem vk_data {K : Id → Option Id} {s : Id} {v v' : Value} :
    VK K C (.data s) v v' CT ↔ VR K C v v' ∧ (CT.plain = true ∨ DF CT (.data s) v v') := by
  simp only [VK]
  cases CT.plain <;> simp

/-- A value of a plain kind relates to its lowered value where it does by `VR` and its codes of
the kinds of the dispatchers are codes that `CT` accepts for them. -/
theorem vk_of_vr_df {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value}
    (h : VR K C v v') (hd : CT.plain = true ∨ DF CT k v v') : VK K C k v v' CT := by
  cases k <;> simp [LK.plain] at hk
  case data s => exact vk_data.mpr ⟨h, hd⟩
  case code g => exact vk_code.mpr ⟨h, hd⟩
  all_goals exact h

/-- A primitive value relates to itself at every plain kind, whatever the codes. -/
theorem vk_prim {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v : Value}
    (hp : IsPrim v = true) : VK K C k v v CT := by
  refine vk_of_vr_df hk (.prim hp) ?_
  · cases hp' : CT.plain
    · right
      cases k
      case code g => exact .code fun _ _ _ _ h => by subst h; simp [IsPrim] at hp
      case data s => exact .dataNo fun _ _ _ _ _ _ h => by subst h; simp [IsPrim] at hp
      case tuple ks => simp [LK.plain] at hk
      all_goals exact .other (by simp) (by simp) (by simp)
    · exact .inl rfl

/-- A value of a plain kind relates to its lowered value as `VR` does, where the codes of each
dispatcher are among the codes. -/
theorem vr_of_vk {K : Id → Option Id} {k : LK} (hk : k.plain = true)
    {v v' : Value} (h : VK K C k v v' CT) : VR K C v v' := by
  cases k <;> simp [LK.plain] at hk
  case data s => exact (vk_data.mp h).1
  case code g => exact (vk_code.mp h).1
  all_goals exact h

/-- The codes of a value of a plain kind are codes that `CT` accepts. -/
theorem df_of_vk {K : Id → Option Id} {k : LK} (hk : k.plain = true) (hp : CT.plain = false)
    {v v' : Value} (h : VK K C k v v' CT) : DF CT k v v' := by
  cases k <;> simp [LK.plain] at hk
  case data s =>
    rcases (vk_data.mp h).2 with h | h
    · simp [hp] at h
    · exact h
  case code g =>
    rcases (vk_code.mp h).2 with h | h
    · simp [hp] at h
    · exact h
  all_goals exact .other (by simp) (by simp) (by simp)

theorem vks_vrs {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value},
    ks.all LK.plain = true → VKs K C ks vs vs' CT → VRs K C vs vs'
  | [], [], [], _, _ => .nil
  | k :: ks, v :: vs, v' :: vs', hp, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [VKs] at h
    exact .cons (vr_of_vk hp.1 h.1) (vks_vrs hp.2 h.2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

theorem vk_tuple_inv {K : Id → Option Id} {ks : List LK} {vs : List Value} {t : Value}
    (h : VK K C (.tuple ks) (.TupleV vs) t CT) : ∃ vs', t = .TupleV vs' ∧ VKs K C ks vs vs' CT := by
  cases t <;> simp only [VK] at h
  exact ⟨_, rfl, h⟩

theorem vks_length {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' CT → vs.length = vs'.length ∧ ks.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    have := vks_length h.2
    simp [this.1, this.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

/-- A value of a kind that is in another relates to its lowered value at both. -/
theorem dfs_of_vks {K : Id → Option Id} (hp : CT.plain = false) :
    ∀ {ks : List LK} {vs vs' : List Value}, ks.all LK.plain = true → VKs K C ks vs vs' CT →
      DFs CT ks vs vs'
  | [], [], [], _, _ => .nil
  | k :: ks, v :: vs, v' :: vs', hk, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [VKs] at h
    exact .cons (df_of_vk hk.1 hp h.1) (dfs_of_vks hp hk.2 h.2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

/-- Data constructed from fields of their kinds relates to its lowering at the kind of its
datatype, where `CT` reads the kinds of the fields of the constructor. -/
theorem vk_adt_df {K : Id → Option Id} {c c' s : Id} {tps tps' : List Ty} {ks : List LK}
    {vs vs' : List Value} (hc : K c = some c') (hp : ks.all LK.plain = true)
    (hfk : CT.plain = false → CT.fk c = some ks) (h : VKs K C ks vs vs' CT) :
    VK K C (.data s) (.ADTV c tps vs) (.ADTV c' tps' vs') CT := by
  refine vk_data.mpr ⟨.adt hc (vks_vrs hp h), ?_⟩
  cases hpl : CT.plain
  · exact .inr (.data (hfk hpl) (dfs_of_vks hpl hp h))
  · exact .inl rfl

mutual
/-- `VK` at some codes of the dispatchers is `VK` without checking the codes. -/
theorem vk_all {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {k : LK} {v v' : Value}, VK K C k v v' CT → VK K C k v v'
  | .tuple ks, v, v', h => by
    cases v <;> cases v' <;> first | exact vks_all h | exact (h : False).elim
  | .data _, _, _, h => vk_data.mpr ⟨(vk_data.mp h).1, .inl rfl⟩
  | .code _, _, _, h => vk_code.mpr ⟨(vk_code.mp h).1, .inl rfl⟩
  | .fn g _, _, _, ⟨j, ps, hv, rest⟩ =>
    ⟨j, ps, by rw [codesAt_plain rfl]; exact vr_mono (codesAt_le CT g C) hv, rest⟩
  | .map _ _, v, v', h => by
    cases v <;> cases v' <;> try exact (h : False).elim
    simp only [VK] at h ⊢
    cases hp : CT.plain <;> simp only [hp, Bool.cond_true, Bool.cond_false] at h <;>
      first | exact h.1 | exact h
  | .set _, v, v', h | .mset _, v, v', h => by
    cases v <;> cases v' <;> first | exact h
  | .mmap _ _, v, v', h => by
    cases v <;> cases v' <;> try exact (h : False).elim
    obtain ⟨hd, ys, hsub, hs, he, -⟩ := h
    exact ⟨hd, ys, hsub, hs, he, .inl rfl⟩
  | .int, _, _, h | .prim, _, _, h | .any, _, _, h | .wrap _, _, _, h | .bool, _, _, h
  | .bv _ _, _, _, h | .real, _, _, h | .char, _, _, h
  | .unit, _, _, h | .sbv _, _, _, h | .fp _ _, _, _, h | .rm, _, _, h | .str, _, _, h => h
/-- `vk_all` of each value. -/
theorem vks_all {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {vs vs' : List Value}, VKs K C ks vs vs' CT → VKs K C ks vs vs'
  | [], [], [], h => h
  | _ :: _, _ :: _, _ :: _, h => ⟨vk_all h.1, vks_all h.2⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h =>
    (h : False).elim
end

theorem vk_sub {K : Id → Option Id} {k k' : LK} (hs : Sub k k' = true)
    {v v' : Value} (h : VK K C k v v' CT) : VK K C k' v v' CT := by
  cases k <;> cases k' <;> simp [Sub] at hs
  all_goals first
    | exact h
    | exact (vk_code.mp h).1
    | exact (vk_data.mp h).1
    | (subst hs; exact h)
    | (obtain ⟨rfl, rfl⟩ := hs; exact h)
    | (subst hs
       cases v <;> cases v' <;> simp only [VK, MS] at h ⊢; exact pw_pm h)
    | (obtain ⟨rfl, rfl⟩ := hs
       cases v <;> cases v' <;> try exact (h : False).elim
       obtain ⟨⟨he, hd⟩, hdf⟩ := vk_map_iff.mp h
       exact ⟨hd, _, List.Subset.refl _, keyStableD_refl _ _, he, hdf⟩)
    | (obtain rfl := LK.eqBs_eq _ _ hs; exact h)
    | (cases v <;> cases v' <;> simp only [VK] at h ⊢;
        exact .tuple (vks_vrs (List.all_eq_true.mpr hs) h))

/-- `Γ` where the variable `x` is `o`. -/
def bindCtx (Γ : Id → Option (Expr × LK)) (x : Id) (o : Option (Expr × LK)) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then o else Γ z

/-- The argument of the field `sel` among the arguments `args` of a construction whose fields
are `fields`. -/
def pick : List Param → List Expr → Id → Option Expr
  | .Param f _ :: fs, a :: as, sel => if f = sel then some a else pick fs as sel
  | _, _, _ => none

/-- A comparison, whose value is a Boolean wherever it has one. -/
def cmpShaped : Expr → Bool
  | .GreaterEquals _ _ | .GreaterThan _ _ | .LessEquals _ _ | .LessThan _ _ => true
  | _ => false

/-- The body `e` of the invariant of a construction of the constructor `c`, of the parameter `p`,
where the selection of each field of `p` is the argument `args` of the construction of the fields
`fields`, whether `p` is of a constructor is whether it is `c`, and a conditional on a literal is
its branch, `n` deep, for the bodies that don't depend on the fuel or the types: no calls,
constructions or lets, and no other variables. -/
def instInv (c p : Id) (fields : List Param) (args : List Expr) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    let r := instInv c p fields args n
    match e with
    | .IntegerLiteral i => some (.IntegerLiteral i)
    | .BooleanLiteral b => some (.BooleanLiteral b)
    | .FractionLiteral a b => some (.FractionLiteral a b)
    | .Error => some .Error
    | .Not a =>
      match r a with
      | some (.BooleanLiteral b) => some (.BooleanLiteral !b)
      | ra => ra.map .Not
    | .UMinus a => (r a).map .UMinus
    | .IsConstructor a d =>
      match a with
      | .Variable q => if q = p then some (.BooleanLiteral (decide (d = c))) else none
      | _ => (r a).map (.IsConstructor · d)
    | .ADTSelector a f =>
      match a with
      | .Variable q => if q = p then pick fields args f else none
      | _ => (r a).map (.ADTSelector · f)
    | .Plus a b => (r a).bind fun a' => (r b).map (.Plus a' ·)
    | .Minus a b => (r a).bind fun a' => (r b).map (.Minus a' ·)
    | .Times a b => (r a).bind fun a' => (r b).map (.Times a' ·)
    | .Division a b => (r a).bind fun a' => (r b).map (.Division a' ·)
    | .Remainder a b => (r a).bind fun a' => (r b).map (.Remainder a' ·)
    | .Modulo a b => (r a).bind fun a' => (r b).map (.Modulo a' ·)
    | .LessThan a b => (r a).bind fun a' => (r b).map (.LessThan a' ·)
    | .GreaterThan a b => (r a).bind fun a' => (r b).map (.GreaterThan a' ·)
    | .LessEquals a b => (r a).bind fun a' => (r b).map (.LessEquals a' ·)
    | .GreaterEquals a b => (r a).bind fun a' => (r b).map (.GreaterEquals a' ·)
    | .Equals a b => (r a).bind fun a' => (r b).map (.Equals a' ·)
    | .Implies a b => (r a).bind fun a' => (r b).map (.Implies a' ·)
    | .Assume a b => (r a).bind fun a' => (r b).map (.Assume a' ·)
    | .IfExpr d a b =>
      match r d with
      | some (.BooleanLiteral true) => r a
      | some (.BooleanLiteral false) => r b
      | _ => (r d).bind fun d' => (r a).bind fun a' => (r b).map (.IfExpr d' a' ·)
    | .And es => (es.mapM r).map .And
    | .Or es =>
      match es.mapM r with
      | some [.BooleanLiteral false, x] => if cmpShaped x then some x else some (.Or [.BooleanLiteral false, x])
      | o => o.map .Or
    | _ => none

/-- `Γ` where the variable `x` is `true`. -/
def trueCtx (Γ : Id → Option (Expr × LK)) (x : Id) : Id → Option (Expr × LK) :=
  fun z => if z = x then some (.BooleanLiteral true, .bool) else Γ z

/-- `Γ` in the body of a universal quantifier of the parameter `x`, of the kind `k`: `x` itself,
and the variables that `Γ` lowers to variables other than `x`. -/
def forallCtx (Γ : Id → Option (Expr × LK)) (x x' : Id) (k : LK) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then some (.Variable x', k) else
    match Γ z with
    | some (.Variable y, k') => if y = x' then none else some (.Variable y, k')
    | some (.IntegerLiteral i, k') => some (.IntegerLiteral i, k')
    | _ => none

/-- `Γ` in the body of a universal quantifier of the parameters `xs`, of the kinds `ks`, lowered
to the parameters `xs'`: `forallCtx` of each, the first outermost. -/
def forallsCtx (Γ : Id → Option (Expr × LK)) : List Id → List Id → List LK →
    Id → Option (Expr × LK)
  | x :: xs, x' :: xs', k :: ks => forallCtx (forallsCtx Γ xs xs' ks) x x' k
  | _, _, _ => Γ

/-- The parameters `ps` of a quantifier of the input and those, `ps'`, of the quantifier of the
query, of the kinds `ks`: each of `ps'` is of the integers or the Booleans, and the one of `ps`
of the same type, or of a type parameter that is that type at the instance `Θ`. -/
def PrimPs (Θ : List (Id × Ty)) : List Param → List Param → List LK → Prop
  | [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks =>
    (T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T') ∧
    ((T' = .IntegerType ∧ k = .int) ∨ (T' = .BooleanType ∧ k = .prim)) ∧ PrimPs Θ ps ps' ks
  | _, _, _ => False

/-- A type at the instance `Θ` of the type parameters. -/
def tyAt (Θ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (Θ.lookup a).getD (.TypeParameter a)
  | T => T

@[simp] theorem tyAt_nil (T : Ty) : tyAt [] T = T := by
  cases T <;> rfl

/-- The parameters `ps` at the instance `Θ` of the type parameters. -/
def instParams (Θ : List (Id × Ty)) (ps : List Param) : List Param :=
  ps.map fun | .Param x T => .Param x (tyAt Θ T)

@[simp] theorem instParams_nil (ps : List Param) : instParams [] ps = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp only [instParams, List.map_cons, tyAt_nil] at ih ⊢; rw [ih]

theorem param_ids_instParams (Θ : List (Id × Ty)) (ps : List Param) :
    param_ids (instParams Θ ps) = param_ids ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp_all [instParams, param_ids]

/-- A quantifier at the instance `Θ` of the type parameters of its parameters. -/
def instQ (Θ : List (Id × Ty)) : Expr → Expr
  | .Forall ps b => .Forall (instParams Θ ps) b
  | e => e

@[simp] theorem instQ_nil (e : Expr) : instQ [] e = e := by
  cases e <;> simp [instQ]

/-- Whether the type `T` of a parameter of the input is `T'`, of the integers or the Booleans,
itself or as a type parameter at the instance `Θ`. -/
def isTyIn (Θ : List (Id × Ty)) : Ty → Ty → Bool
  | .IntegerType, .IntegerType => true
  | .BooleanType, .BooleanType => true
  | .TypeParameter a, T' => match Θ.lookup a, T' with
    | some .IntegerType, .IntegerType => true
    | some .BooleanType, .BooleanType => true
    | _, _ => false
  | _, _ => false

theorem isTyIn_spec {Θ : List (Id × Ty)} {T T' : Ty} (h : isTyIn Θ T T' = true) :
    T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T' := by
  unfold isTyIn at h
  split at h
  · exact .inl rfl
  · exact .inl rfl
  · next T0 a =>
    split at h
    · next hl => exact .inr ⟨a, rfl, hl⟩
    · next hl => exact .inr ⟨a, rfl, hl⟩
    · cases h
  · cases h

/-- The kinds of the parameters `ps'` of a quantifier of the query over the integers and the
Booleans, where those of `ps` are of the same types at the instance `Θ`. -/
def primKs (Θ : List (Id × Ty)) : List Param → List Param → Option (List LK)
  | [], [] => some []
  | .Param _ T :: ps, .Param _ .IntegerType :: ps' =>
    if isTyIn Θ T .IntegerType then (primKs Θ ps ps').map (.int :: ·) else none
  | .Param _ T :: ps, .Param _ .BooleanType :: ps' =>
    if isTyIn Θ T .BooleanType then (primKs Θ ps ps').map (.prim :: ·) else none
  | _, _ => none

theorem primKs_spec {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK},
    primKs Θ ps ps' = some ks → PrimPs Θ ps ps' ks
  | [], [], ks, h => by simp only [primKs, Option.some.injEq] at h; subst h; trivial
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [primKs] at h
  | .Param _ T :: ps, .Param _ T' :: ps', ks, h => by
    have ih := @primKs_spec Θ ps ps'
    cases T' <;> simp only [primKs, reduceCtorEq] at h
    · split at h
      · next hT =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ks0, h0, rfl⟩ := h
        exact ⟨isTyIn_spec hT, .inl ⟨rfl, rfl⟩, ih h0⟩
      · cases h
    · split at h
      · next hT =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ks0, h0, rfl⟩ := h
        exact ⟨isTyIn_spec hT, .inr ⟨rfl, rfl⟩, ih h0⟩
      · cases h

/-- The variables of the body of a function that is inlined at a call of the arguments `es`:
each of its parameters `ps` whose argument is a variable is what that variable is. -/
def inlineCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr) :
    Id → Option (Expr × LK) :=
  fun p => match (ps.zip es).lookup p with
    | some (.Variable x) => Γ x
    | some (.IntegerLiteral i) => some (.IntegerLiteral i, .int)
    | _ => none

/-- The variables of the body of a lambda that is applied to the arguments `es`: each of its
parameters `ps` is as in `inlineCtx`, and the other variables, which it captures, are those of
`Γ`. -/
def betaCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr) (l : Expr) :
    Id → Option (Expr × LK) :=
  fun z => if z ∈ ps then inlineCtx Γ ps es z else if occurs_free z l = true then Γ z else none

theorem lookup_append_of {z : Id} {w : Value} :
    ∀ {bs : List Binding} (vars : List Binding), lookup_var bs z = .Ok w →
      lookup_var (append_env bs vars) z = .Ok w
  | [], _, h => by simp [lookup_var] at h
  | .Binding y u :: bs, vars, h => by
    simp only [append_env, lookup_var] at h ⊢
    split
    · next hz => rw [dite_eq_left hz] at h; exact h
    · next hz => rw [dite_eq_right hz] at h; exact lookup_append_of vars h

theorem lookup_append_not {z : Id} :
    ∀ {ps : List Id} {vs : List Value} {bs : List Binding} (vars : List Binding),
      bind_all ps vs = .Ok bs → z ∉ ps → lookup_var (append_env bs vars) z = lookup_var vars z
  | [], vs, bs, vars, h, _ => by
    cases vs with
    | nil => simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
    | cons _ _ => simp [bind_all] at h
  | q :: ps, vs, bs, vars, h, hz => by
    cases vs with
    | nil => simp [bind_all] at h
    | cons v vs =>
      simp only [bind_all] at h
      split at h
      · next rest hrest =>
        cases h
        have hq : z ≠ q := fun e => hz (e ▸ List.mem_cons_self)
        simp only [append_env, lookup_var, dite_eq_right hq]
        exact lookup_append_not vars hrest (fun hm => hz (List.mem_cons_of_mem _ hm))
      · cases h
      · cases h

/-- The context of the refinement of the result of a call of an uninterpreted function: its
parameters `xs` are the lowered arguments `es'`, of the kinds `ks`, and its result `r` is the
lowered call `call`, of the kind `k`. -/
def refCtx (xs : List Id) (ks : List LK) (es' : List Expr) (r : Id) (k : LK) (call : Expr) :
    Id → Option (Expr × LK) :=
  fun z => if z = r then some (call, k) else (xs.zip (es'.zip ks)).lookup z

theorem list_eq_of_all {α : Type} {r : α → α → Bool} (hr : ∀ a b, r a b = true → a = b) :
    ∀ {es es' : List α}, es.length = es'.length → (∀ p ∈ es.zip es', r p.1 p.2 = true) →
      es = es'
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [hr a b h.1, list_eq_of_all hr (by simpa using hl) h.2]

/-- Whether two predicates of refinements are the same, `n` deep, where they are of
comparisons, arithmetic, connectives and assumptions of variables and literals. -/
def predEq : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Bool :=
      es.length == es'.length && (es.zip es').all fun p => predEq n p.1 p.2
    match e, e' with
    | .Variable x, .Variable y => x == y
    | .IntegerLiteral a, .IntegerLiteral b => a == b
    | .BooleanLiteral a, .BooleanLiteral b => a == b
    | .Plus a b, .Plus a' b' | .Minus a b, .Minus a' b' | .Times a b, .Times a' b'
    | .LessThan a b, .LessThan a' b' | .GreaterThan a b, .GreaterThan a' b'
    | .LessEquals a b, .LessEquals a' b' | .GreaterEquals a b, .GreaterEquals a' b'
    | .Equals a b, .Equals a' b' | .Implies a b, .Implies a' b' | .Assume a b, .Assume a' b' =>
      predEq n a a' && predEq n b b'
    | .Not a, .Not a' | .UMinus a, .UMinus a' => predEq n a a'
    | .And es, .And es' | .Or es, .Or es' => all es es'
    | .FunctionInvocation f [] es, .FunctionInvocation g [] es' => f == g && all es es'
    | _, _ => false

theorem predEq_eq : ∀ n e e', predEq n e e' = true → e = e'
  | 0, _, _, h => by simp [predEq] at h
  | n + 1, e, e', h => by
    have ih := predEq_eq n
    unfold predEq at h
    split at h <;>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h <;>
      first
      | (subst h; rfl)
      | (obtain ⟨h1, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (rw [ih _ _ h])
      | (obtain ⟨h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨h0, h1, h2⟩ := h; subst h0; rw [list_eq_of_all ih (by simpa using h1) h2])
      | cases h

/-- Whether two parameters are the same, where `eq` says whether their types are. -/
def paramEq1 (eq : Ty → Ty → Bool) : Param → Param → Bool
  | .Param x T, .Param y U => x == y && eq T U

theorem params_eq_of_all {eq : Ty → Ty → Bool} (ih : ∀ T T', eq T T' = true → T = T') :
    ∀ (ps ps' : List Param), ps.length = ps'.length →
      (∀ p ∈ ps.zip ps', paramEq1 eq p.1 p.2 = true) → ps = ps'
  | [], [], _, _ => rfl
  | .Param x A :: ps, .Param y A' :: ps', hl, h => by
    have h0 := h _ List.mem_cons_self
    simp only [paramEq1, Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨rfl, h1⟩ := h0
    rw [ih _ _ h1, params_eq_of_all ih ps ps' (by simpa using hl)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Whether two types are the same, `n` deep, where they are of the fragment. -/
def tyEq : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, T, T' =>
    let all (Ts Ts' : List Ty) : Bool :=
      Ts.length == Ts'.length && (Ts.zip Ts').all fun p => tyEq n p.1 p.2
    match T, T' with
    | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType
    | .UnitType, .UnitType => true
    | .BVType s w, .BVType s' w' => s == s' && w == w'
    | .TypeParameter a, .TypeParameter b => a == b
    | .FunctionType Ts U, .FunctionType Ts' U' => all Ts Ts' && tyEq n U U'
    | .ADTType s Ts, .ADTType s' Ts' => s == s' && all Ts Ts'
    | .RefinementType x T p, .RefinementType x' T' p' =>
      x == x' && tyEq n T T' && predEq 100 p p'
    | .SetType A, .SetType A' => tyEq n A A'
    | .MapType A B, .MapType A' B' => tyEq n A A' && tyEq n B B'
    | .TupleType Ts, .TupleType Ts' => all Ts Ts'
    | .SigmaType [.Param x A] U, .SigmaType [.Param y A'] U' =>
      x == y && tyEq n A A' && tyEq n U U'
    | .PiType ps U, .PiType ps' U' =>
      ps.length == ps'.length && (ps.zip ps').all (fun p => paramEq1 (tyEq n) p.1 p.2) &&
        tyEq n U U'
    | _, _ => false

/-- Whether two parameters are the same, with types of the fragment. -/
def paramEq (n : Nat) : Param → Param → Bool
  | .Param x T, .Param y U => x == y && tyEq n T U

/-- Whether two lists of parameters are the same, with types of the fragment. -/
def paramsEq (n : Nat) (ps ps' : List Param) : Bool :=
  ps.length == ps'.length && (ps.zip ps').all fun p => paramEq n p.1 p.2

/-- Whether two expressions are the same, `n` deep, where they are of the fragment. -/
def exprEq : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Bool :=
      es.length == es'.length && (es.zip es').all fun p => exprEq n p.1 p.2
    match e, e' with
    | .Variable x, .Variable y => x == y
    | .IntegerLiteral a, .IntegerLiteral b => a == b
    | .BooleanLiteral a, .BooleanLiteral b => a == b
    | .FractionLiteral a b, .FractionLiteral c d => a == c && b == d
    | .StringLiteral a, .StringLiteral b => a == b
    | .BVLiteral s w x, .BVLiteral s' w' x' => s == s' && w == w' && x == x'
    | .Error, .Error => true
    | .StringConcat a b, .StringConcat a' b' => exprEq n a a' && exprEq n b b'
    | .Plus a b, .Plus a' b' => exprEq n a a' && exprEq n b b'
    | .Minus a b, .Minus a' b' => exprEq n a a' && exprEq n b b'
    | .Times a b, .Times a' b' => exprEq n a a' && exprEq n b b'
    | .Division a b, .Division a' b' => exprEq n a a' && exprEq n b b'
    | .Remainder a b, .Remainder a' b' => exprEq n a a' && exprEq n b b'
    | .Modulo a b, .Modulo a' b' => exprEq n a a' && exprEq n b b'
    | .LessThan a b, .LessThan a' b' => exprEq n a a' && exprEq n b b'
    | .GreaterThan a b, .GreaterThan a' b' => exprEq n a a' && exprEq n b b'
    | .LessEquals a b, .LessEquals a' b' => exprEq n a a' && exprEq n b b'
    | .GreaterEquals a b, .GreaterEquals a' b' => exprEq n a a' && exprEq n b b'
    | .Equals a b, .Equals a' b' => exprEq n a a' && exprEq n b b'
    | .Implies a b, .Implies a' b' => exprEq n a a' && exprEq n b b'
    | .Assume a b, .Assume a' b' => exprEq n a a' && exprEq n b b'
    | .UMinus a, .UMinus a' => exprEq n a a'
    | .Not a, .Not a' => exprEq n a a'
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => exprEq n a a'
    | .BVSignedToUnsigned a, .BVSignedToUnsigned a' => exprEq n a a'
    | .IfExpr c a b, .IfExpr c' a' b' => exprEq n c c' && exprEq n a a' && exprEq n b b'
    | .IsConstructor a c, .IsConstructor a' c' => c == c' && exprEq n a a'
    | .ADTSelector a f, .ADTSelector a' f' => f == f' && exprEq n a a'
    | .TupleSelect a i, .TupleSelect a' i' => i == i' && exprEq n a a'
    | .And es, .And es' => all es es'
    | .Or es, .Or es' => all es es'
    | .PropAnd es, .PropAnd es' => all es es'
    | .PropOr es, .PropOr es' => all es es'
    | .PropNot a, .PropNot a' => exprEq n a a'
    | .PropImplies a b, .PropImplies a' b' => exprEq n a a' && exprEq n b b'
    | .ExtEquals a b, .ExtEquals a' b' => exprEq n a a' && exprEq n b b'
    | .PropAssume a b, .PropAssume a' b' => exprEq n a a' && exprEq n b b'
    | .Tuple es, .Tuple es' => all es es'
    | .FunctionInvocation f tps es, .FunctionInvocation g tps' es' =>
      f == g && (tps.length == tps'.length && (tps.zip tps').all fun p => tyEq 100 p.1 p.2) &&
        all es es'
    | .ADT c tps es, .ADT c' tps' es' =>
      c == c' && (tps.length == tps'.length && (tps.zip tps').all fun p => tyEq 100 p.1 p.2) &&
        all es es'
    | .Let x a b, .Let y a' b' => x == y && exprEq n a a' && exprEq n b b'
    | .Forall ps b, .Forall ps' b' => paramsEq 1000 ps ps' && exprEq n b b'
    | .Lambda ps b, .Lambda ps' b' => paramsEq 1000 ps ps' && exprEq n b b'
    | .Application f es, .Application f' es' => exprEq n f f' && all es es'
    | .ElementOfSet a b, .ElementOfSet a' b' => exprEq n a a' && exprEq n b b'
    | .SetAdd a b, .SetAdd a' b' => exprEq n a a' && exprEq n b b'
    | .FiniteSet es t, .FiniteSet es' t' => all es es' && tyEq 100 t t'
    | .MapApply a b, .MapApply a' b' => exprEq n a a' && exprEq n b b'
    | .BagAdd a b, .BagAdd a' b' => exprEq n a a' && exprEq n b b'
    | .MultiplicityInBag a b, .MultiplicityInBag a' b' => exprEq n a a' && exprEq n b b'
    | .BagIntersection a b, .BagIntersection a' b' => exprEq n a a' && exprEq n b b'
    | .BagUnion a b, .BagUnion a' b' => exprEq n a a' && exprEq n b b'
    | .BagDifference a b, .BagDifference a' b' => exprEq n a a' && exprEq n b b'
    | .FiniteBag [] t, .FiniteBag [] t' => tyEq 100 t t'
    | .FiniteBag [.ExprPair a b] t, .FiniteBag [.ExprPair a' b'] t' =>
      exprEq n a a' && exprEq n b b' && tyEq 100 t t'
    | .MapMerge m a b, .MapMerge m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPLiteral e s x, .FPLiteral e' s' x' => e == e' && s == s' && x == x'
    | .RoundNearestTiesToEven, .RoundNearestTiesToEven => true
    | .RoundNearestTiesToAway, .RoundNearestTiesToAway => true
    | .RoundTowardPositive, .RoundTowardPositive => true
    | .RoundTowardNegative, .RoundTowardNegative => true
    | .RoundTowardZero, .RoundTowardZero => true
    | .FPEquals a b, .FPEquals a' b' => exprEq n a a' && exprEq n b b'
    | .FPLessThan a b, .FPLessThan a' b' => exprEq n a a' && exprEq n b b'
    | .FPGreaterThan a b, .FPGreaterThan a' b' => exprEq n a a' && exprEq n b b'
    | .FPLessEquals a b, .FPLessEquals a' b' => exprEq n a a' && exprEq n b b'
    | .FPGreaterEquals a b, .FPGreaterEquals a' b' => exprEq n a a' && exprEq n b b'
    | .FPMax a b, .FPMax a' b' => exprEq n a a' && exprEq n b b'
    | .FPMin a b, .FPMin a' b' => exprEq n a a' && exprEq n b b'
    | .FPRound a b, .FPRound a' b' => exprEq n a a' && exprEq n b b'
    | .Sqrt a b, .Sqrt a' b' => exprEq n a a' && exprEq n b b'
    | .FPUMinus a, .FPUMinus a' => exprEq n a a'
    | .FPAbs a, .FPAbs a' => exprEq n a a'
    | .FPToReal a, .FPToReal a' => exprEq n a a'
    | .FPIsZero a, .FPIsZero a' => exprEq n a a'
    | .FPIsInfinite a, .FPIsInfinite a' => exprEq n a a'
    | .FPIsNaN a, .FPIsNaN a' => exprEq n a a'
    | .FPIsNegative a, .FPIsNegative a' => exprEq n a a'
    | .FPIsPositive a, .FPIsPositive a' => exprEq n a a'
    | .FPIsNormal a, .FPIsNormal a' => exprEq n a a'
    | .FPIsSubnormal a, .FPIsSubnormal a' => exprEq n a a'
    | .FPAdd m a b, .FPAdd m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPSub m a b, .FPSub m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPMul m a b, .FPMul m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPDiv m a b, .FPDiv m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPFMA m a b c, .FPFMA m' a' b' c' =>
      exprEq n m m' && exprEq n a a' && exprEq n b b' && exprEq n c c'
    | .FPCast e s m a, .FPCast e' s' m' a' => e == e' && s == s' && exprEq n m m' && exprEq n a a'
    | .FPFromBinary e s a, .FPFromBinary e' s' a' => e == e' && s == s' && exprEq n a a'
    | .FPToBV w g m a, .FPToBV w' g' m' a' =>
      w == w' && g == g' && exprEq n m m' && exprEq n a a'
    | _, _ => false

theorem tyEq_eq : ∀ n T T', tyEq n T T' = true → T = T'
  | 0, _, _, h => by simp [tyEq] at h
  | n + 1, T, T', h => by
    have ih := tyEq_eq n
    unfold tyEq at h
    split at h <;>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h <;>
      first
      | rfl
      | (obtain ⟨rfl, rfl⟩ := h; rfl)
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2, ih _ _ h3])
      | (obtain ⟨rfl, h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨⟨rfl, h1⟩, h2⟩ := h; rw [ih _ _ h1, predEq_eq _ _ _ h2])
      | (rw [ih _ _ h])
      | (obtain ⟨h1, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (obtain ⟨h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨⟨rfl, h1⟩, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h; rw [params_eq_of_all ih _ _ (by simpa using h1) h2, ih _ _ h3])
      | cases h

/-- `TysAt`, as a check. -/
def tysAtB (Θ : List (Id × Ty)) : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => atomTy u && (tyEq 100 t u || (match t with
      | .TypeParameter a => (match Θ.lookup a with
        | some u' => tyEq 100 u' u
        | none => false)
      | _ => false)) && tysAtB Θ ts us
  | _, _ => false

theorem tysAt_of {Θ : List (Id × Ty)} : ∀ {tps θ : List Ty}, tysAtB Θ tps θ = true →
    TysAt Θ tps θ
  | [], [], _ => trivial
  | t :: ts, u :: us, h => by
    simp only [tysAtB, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hu, h | h⟩, hs⟩ := h
    · exact ⟨⟨hu, .inl (tyEq_eq _ _ _ h)⟩, tysAt_of hs⟩
    · split at h
      · next a =>
        split at h
        · next u' hl => exact ⟨⟨hu, .inr ⟨a, rfl, by rw [hl, tyEq_eq _ _ _ h]⟩⟩, tysAt_of hs⟩
        · cases h
      · cases h
  | [], _ :: _, h | _ :: _, [], h => by simp [tysAtB] at h

/-- The type arguments `tps` of a call of `f` are of the types of its instance, if it has one. -/
def finstOk (S : LSig) (f : Id) (tps : List Ty) : Bool :=
  match S.finst f with
  | some θ => tysAtB S.tenv tps θ
  | none => true

theorem finstOk_spec {S : LSig} {f : Id} {tps : List Ty} (h : finstOk S f tps = true) :
    ∀ θ, S.finst f = some θ → TysAt S.tenv tps θ := by
  intro θ hθ
  simp only [finstOk, hθ] at h
  exact tysAt_of h

theorem paramsEq_eq {n : Nat} {ps ps' : List Param} (h : paramsEq n ps ps' = true) : ps = ps' := by
  unfold paramsEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine list_eq_of_all (r := paramEq n) ?_ h.1 h.2
  intro p q hpq
  cases p; cases q
  simp only [paramEq, Bool.and_eq_true, beq_iff_eq] at hpq
  rw [hpq.1, tyEq_eq _ _ _ hpq.2]

theorem exprEq_eq : ∀ n e e', exprEq n e e' = true → e = e'
  | 0, _, _, h => by simp [exprEq] at h
  | n + 1, e, e', h => by
    have ih := exprEq_eq n
    unfold exprEq at h
    split at h <;>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h <;>
      first
      | rfl
      | (subst h; rfl)
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h; rw [ih _ _ h1, ih _ _ h2, ih _ _ h3])
      | (obtain ⟨⟨rfl, h1⟩, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (obtain ⟨h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨rfl, h1⟩ := h; rw [ih _ _ h1])
      | (obtain ⟨rfl, rfl⟩ := h; rfl)
      | (obtain ⟨h1, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (rw [ih _ _ h])
      | (rw [tyEq_eq _ _ _ h])
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h; rw [ih _ _ h1, ih _ _ h2, tyEq_eq _ _ _ h3])
      | (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
      | (obtain ⟨h1, h2⟩ := h; rw [paramsEq_eq h1, ih _ _ h2])
      | (obtain ⟨h1, h2, h3⟩ := h; rw [ih _ _ h1, list_eq_of_all ih (by simpa using h2) h3])
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h
         rw [list_eq_of_all ih (by simpa using h1) h2, tyEq_eq _ _ _ h3])
      | (obtain ⟨⟨rfl, h1, h2⟩, h3, h4⟩ := h
         rw [list_eq_of_all (tyEq_eq 100) (by simpa using h1) h2,
           list_eq_of_all ih (by simpa using h3) h4])
      | (obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h; rw [ih _ _ h1, ih _ _ h2, ih _ _ h3, ih _ _ h4])
      | (obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (obtain ⟨⟨rfl, rfl⟩, h1⟩ := h; rw [ih _ _ h1])
      | cases h


/-- The types `Ts` and `Ts'` are the same, position by position (`tyEq`). -/
def tysEqB : List Ty → List Ty → Bool
  | [], [] => true
  | T :: Ts, T' :: Ts' => tyEq 100 T T' && tysEqB Ts Ts'
  | _, _ => false

theorem tysEqB_eq : ∀ {Ts Ts' : List Ty}, tysEqB Ts Ts' = true → Ts = Ts'
  | [], [], _ => rfl
  | T :: Ts, T' :: Ts', h => by
    simp only [tysEqB, Bool.and_eq_true] at h
    rw [tyEq_eq _ _ _ h.1, tysEqB_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tysEqB] at h

/-- The operations whose operands are matched position by position, by a tag. -/
def kids : Expr → Option (Nat × List Expr)
  | .Plus a b => some (0, [a, b])
  | .Minus a b => some (1, [a, b])
  | .Times a b => some (2, [a, b])
  | .UMinus a => some (3, [a])
  | .Division a b => some (4, [a, b])
  | .Remainder a b => some (5, [a, b])
  | .Modulo a b => some (6, [a, b])
  | .LessThan a b => some (7, [a, b])
  | .GreaterThan a b => some (8, [a, b])
  | .LessEquals a b => some (9, [a, b])
  | .GreaterEquals a b => some (10, [a, b])
  | .Equals a b => some (11, [a, b])
  | .Not a => some (12, [a])
  | .Implies a b => some (13, [a, b])
  | .And es => some (14, es)
  | .Or es => some (15, es)
  | .IfExpr c a b => some (16, [c, a, b])
  | .Assume p a => some (17, [p, a])
  | .Tuple es => some (18, es)
  | .BVNot a => some (19, [a])
  | .BVAnd a b => some (20, [a, b])
  | .BVOr a b => some (21, [a, b])
  | .BVXor a b => some (22, [a, b])
  | .BVShiftLeft a b => some (23, [a, b])
  | .BVAShiftRight a b => some (24, [a, b])
  | .BVLShiftRight a b => some (25, [a, b])
  | .BVWideningCast a _ => some (26, [a])
  | .BVNarrowingCast a _ => some (27, [a])
  | .StringConcat a b => some (28, [a, b])
  | .StringLength a => some (29, [a])
  | .SubString a b c => some (30, [a, b, c])
  | .BVToInt a => some (31, [a])
  | .IntToBV _ _ a => some (32, [a])
  | _ => none

/-- What the lowering inlines for the variable `x` of `e`: the expression at its first position
in `e'`, which `e` is lowered to, if `x` is found, `n` deep. It is only a candidate, which the
check checks. -/
def findVar (x : Id) : Nat → Expr → Expr → Option Expr
  | 0, _, _ => none
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Option Expr :=
      (es.zip es').foldl (fun acc (a, a') => acc <|> findVar x n a a') none
    match e, e' with
    | .Variable y, e' => if y = x then some e' else none
    | .Let y a b, e' =>
      if y = x then none
      else findVar x n b e' <|> (findVar y n b e').bind fun a' => findVar x n a a'
    | .FunctionInvocation _ _ es, .FunctionInvocation _ _ es' => all es es'
    | .ADT _ _ es, .ADT _ _ es' => all es es'
    | .IsConstructor a _, .IsConstructor a' _ => findVar x n a a'
    | .ADTSelector a _, .ADTSelector a' _ => findVar x n a a'
    | .Plus a b, .Plus a' (.Plus b' (.IntegerLiteral 0)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.IntegerLiteral 1)) => all [a, b] [a', b']
    | .Plus a b, .Plus a' (.Plus b' (.FractionLiteral 0 _)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.FractionLiteral _ _)) => all [a, b] [a', b']
    | e, e' =>
      match kids e, kids e' with
      | some (i, es), some (j, es') => if i == j then all es es' else none
      | _, _ => none

/-- Whether `e` is `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h
  split at h
  · rfl
  · cases h

/-- The elements that a set is built of, where it is a finite set with more elements added:
the elements of the finite set and the elements added. -/
def flat : Expr → Option (List Expr)
  | .FiniteSet es _ => some es
  | .SetAdd t a => (flat t).map (a :: ·)
  | _ => none

/-- The stored type of the finite set that a set built of elements (`flat`) starts from. -/
def flatTy : Expr → Option Ty
  | .FiniteSet _ T => some T
  | .SetAdd t _ => flatTy t
  | _ => none

theorem flatTy_of_flat : ∀ {t : Expr} {es : List Expr}, flat t = some es → ∃ T, flatTy t = some T
  | .FiniteSet _ T, _, _ => ⟨T, rfl⟩
  | .SetAdd t _, _, h => by
    simp only [flat, Option.map_eq_some_iff] at h
    obtain ⟨_, h, -⟩ := h
    simp only [flatTy]
    exact flatTy_of_flat h

/-- For each expression of `es`, the first of `es'` that `chk` relates it to. -/
def foldPick (chk : Expr → Expr → Bool) (es es' : List Expr) : Option (List Expr) :=
  es.mapM fun x => es'.find? (chk x)

/-- Whether `chk` relates each expression of `es` to one of `es'`, and these are all of
`es'`. -/
def foldOk (chk : Expr → Expr → Bool) (es es' : List Expr) : Bool :=
  match foldPick chk es es' with
  | some es1 => es'.all fun x' => es1.any (exprEq 1000 x' ·)
  | none => false

/-- `chk` relates the expressions of two lists, position by position. -/
def AllRel (chk : Expr → Expr → Bool) : List Expr → List Expr → Prop
  | [], [] => True
  | x :: xs, y :: ys => chk x y = true ∧ AllRel chk xs ys
  | _, _ => False

theorem foldPick_spec {chk : Expr → Expr → Bool} {es' : List Expr} :
    ∀ {es es1 : List Expr}, foldPick chk es es' = some es1 →
      AllRel chk es es1 ∧ ∀ x ∈ es1, x ∈ es'
  | [], es1, h => by
    simp only [foldPick, List.mapM_nil] at h
    cases h
    exact ⟨trivial, fun _ h => by cases h⟩
  | x :: es, es1, h => by
    simp only [foldPick, List.mapM_cons] at h
    cases hx : es'.find? (chk x) with
    | none => simp [hx] at h
    | some x' =>
      cases hr : es.mapM (fun x => es'.find? (chk x)) with
      | none => simp [hx, hr] at h
      | some r =>
        simp only [hx, hr] at h
        cases h
        obtain ⟨h1, h2⟩ := foldPick_spec (es := es) (es1 := r) hr
        refine ⟨⟨List.find?_some hx, h1⟩, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_of_find?_eq_some hx
        · exact h2 y hy

theorem foldOk_spec {chk : Expr → Expr → Bool} {es es' : List Expr}
    (h : foldOk chk es es' = true) :
    ∃ es1, AllRel chk es es1 ∧ (∀ x ∈ es', x ∈ es1) ∧
      ∀ x ∈ es1, x ∈ es' := by
  unfold foldOk at h
  split at h
  · next es1 he =>
    obtain ⟨h1, h2⟩ := foldPick_spec he
    refine ⟨es1, h1, fun x hx => ?_, h2⟩
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x hx)
    rw [exprEq_eq _ _ _ hxy]
    exact hy
  · cases h

/-- The kind of the keys or of the values of a constant map of the type `T`, where they are
primitive values. -/
def primEK : Ty → Option EK
  | .IntegerType => some (.prim .int)
  | .BooleanType => some (.prim .bool)
  | .RealType => some (.prim .real)
  | .BVType s w => some (.prim (.bv s w))
  | _ => none

/-- The kinds of the keys and of the values of the map `e`, where it is a variable of a map, a
merge of maps of whose second map they are, or a constant map of primitive keys and values. -/
def mapKindOf (Γ : Id → Option (Expr × LK)) : Nat → Expr → Option (EK × EK)
  | 0, _ => none
  | _ + 1, .Variable x => match Γ x with
    | some (_, .map kk w) => some (kk, w)
    | _ => none
  | n + 1, .MapMerge _ a _ => mapKindOf Γ n a
  | n + 1, .MapUpdated m _ _ => mapKindOf Γ n m
  | _ + 1, .FiniteMap [] _ K V => match primEK K, primEK V with
    | some kk, some w => some (kk, w)
    | _, _ => none
  | _ + 1, _ => none

/-- The kinds of the keys and of the values of the map `e` that is lowered member by member
(`.mmap`): a variable of such a map, an application of a function value whose result is such a
map, or such a map with the value of a key updated. -/
def mmapKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Option (EK × EK)
  | 0, _ => none
  | _ + 1, .Variable x => match Γ x with
    | some (_, .mmap kk w) => some (kk, w)
    | _ => none
  | _ + 1, .Application (.Variable f) _ => match Γ f with
    | some (_, .code g) | some (_, .fn g _) => match S.apps g with
      | some (_, .mmap kk w) => some (kk, w)
      | _ => none
    | _ => none
  | n + 1, .MapUpdated m _ _ => mmapKindOf S Γ n m
  | n + 1, .MapMerge _ a _ => mmapKindOf S Γ n a
  | _ + 1, _ => none

mutual
/-- The kinds whose equality the lowering keeps: primitive values, characters, unit, strings,
values of uninterpreted sorts, of datatypes whose equality is kept, sets and maps of element
kinds whose equality is kept, and tuples of such kinds. -/
def eqLK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .prim | .str | .char | .unit | .wrap _ => true
  | .data s => E s
  | .set e | .mset e => e.ok E
  | .map k w | .mmap k w => k.ok E && w.ok E
  | .tuple ks => eqLKs E ks
  | _ => false
/-- `eqLK` of each kind. -/
def eqLKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => eqLK E k && eqLKs E ks
end

/-- The element kind corresponding to a lowered kind, where one exists. -/
def ekOfLK (S : LSig) : LK → Option EK
  | .int => some (.prim .int)
  | .bool => some (.prim .bool)
  | .real => some (.prim .real)
  | .bv s w => some (.prim (.bv s w))
  | .wrap c => some (.wrap c)
  | .data s => if S.eqSorts s then some (.data s) else none
  | .set e | .mset e => if e.ok S.eqSorts then some (.set e) else none
  | _ => none

/-- The kinds of the components of the tuple `e`: those of a variable that `Γ` gives the kind of
a tuple or of the result of a function of `S` of such a kind, or of a component of such a tuple
that is a tuple. -/
def tupKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option (List LK)
  | .Variable x => match Γ x with
    | some (_, .tuple ks) => some ks
    | _ => none
  | .FunctionInvocation f _ _ => match S.funs f with
    | some (_, _, .tuple ks) => some ks
    | _ => none
  | .TupleSelect a i => match tupKindOf S Γ a with
    | some ks => match nthK ks i with
      | some (.tuple ks') => some ks'
      | _ => none
    | none => none
  | _ => none

/-- The datatype of the values of `e`, where it is a variable or the result of a function of a
kind of a datatype, a construction or a field of one, the value of a key in a map of values of a
datatype, a component of a tuple of such a kind, or a conditional of such a branch. -/
def dataKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option Id
  | .Variable x => match Γ x with
    | some (_, .data s) => some s
    | _ => none
  | .FunctionInvocation f _ _ => match S.funs f with
    | some (_, _, .data s) => some s
    | _ => none
  | .ADT c _ _ => (S.kinds c).map (·.1)
  | .ADTSelector _ f => match S.fieldKinds f with
    | some (_, .data s) => some s
    | _ => none
  | .MapApply m _ => match mapKindOf Γ 100 m with
    | some (_, .data s) => some s
    | _ => none
  | .IfExpr _ a b => (dataKindOf S Γ a).orElse fun _ => dataKindOf S Γ b
  | .TupleSelect a i => match tupKindOf S Γ a with
    | some ks => match nthK ks i with
      | some (.data s) => some s
      | _ => none
    | none => none
  | .Let _ _ b => dataKindOf S Γ b
  | .Assume _ b => dataKindOf S Γ b
  | _ => none

/-- The kind of the elements of a datatype whose equality is kept that `a` is a value of. -/
def dataElemOf (S : LSig) (Γ : Id → Option (Expr × LK)) (a : Expr) : Option EK :=
  (dataKindOf S Γ a).bind fun s => if S.eqSorts s then some (.data s) else none

/-- The element kind of a type for `elemKindOf`. -/
def tyElemOf (S : LSig) : Ty → Option EK
  | .IntegerType => some (.prim .int)
  | .BooleanType => some (.prim .bool)
  | .RealType => some (.prim .real)
  | .BVType s w => some (.prim (.bv s w))
  | .TypeParameter a => (S.wraps a).map fun (c, _) => .wrap c
  | .ADTType s _ => if S.eqSorts s then some (.data s) else none
  | .SetType A => (tyElemOf S A).map .set
  | .RefinementType _ U _ => tyElemOf S U
  | _ => none

/-- The kind of the elements of the set `e`, where it is a variable of a set, or of the type of
its elements, or of an element of a datatype whose equality is kept. -/
def elemKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Option EK
  | 0, _ => none
  | _ + 1, .Variable x => match Γ x with
    | some (_, .set e) | some (_, .mset e) => some e
    | _ => none
  | n + 1, .SetAdd t a => (elemKindOf S Γ n t).orElse fun _ => dataElemOf S Γ a
  | n + 1, .SetUnion t u | n + 1, .SetIntersection t u
  | n + 1, .SetDifference t u => (elemKindOf S Γ n t).orElse fun _ => elemKindOf S Γ n u
  | _ + 1, .FunctionInvocation f _ _ => match S.funs f with
    | some (_, _, .set e) | some (_, _, .mset e) => some e
    | _ => none
  | _ + 1, .FiniteSet es T => match T with
    | .IntegerType => some (.prim .int)
    | .BooleanType => some (.prim .bool)
    | .ADTType s _ => if S.eqSorts s then some (.data s) else none
    | .SetType A => (tyElemOf S A).map .set
    | .RefinementType _ U _ => tyElemOf S U
    | _ => es.findSome? (dataElemOf S Γ)
  | _ + 1, _ => none

/-- The set `e` is built of elements that `chk` relates to those that `e'` is built of, and
each of those of `e'` is one of these: for elements of a kind whose equality is kept, at a kind
of sets that are related member by member. -/
def foldArm (S : LSig) (Γ : Id → Option (Expr × LK)) (chk : EK → Expr → Expr → Bool) (k : LK)
    (e e' : Expr) : Bool :=
  match elemKindOf S Γ 100 e, flat e, flat e' with
  | some el, some es, some es' => el.ok S.eqSorts && Sub (.mset el) k && foldOk (chk el) es es' &&
    (flatTy e).all el.storedOkB
  | _, _, _ => false

/-- The wrapper of the values of an uninterpreted sort that `e` has, where it is a variable of
that sort, an application of a function value of a result of that sort, or the value of a key
in a map of values of that sort. -/
def wrapOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option Id
  | .Variable x => match Γ x with
    | some (_, .wrap c) => some c
    | _ => none
  | .MapApply m _ => match mapKindOf Γ 100 m with
    | some (_, .wrap c) => some c
    | _ => none
  | .Application (.Variable x) _ => match Γ x with
    | some (_, .code g) => match S.apps g with
      | some (_, .wrap c) => some c
      | _ => none
    | _ => none
  | _ => none

/-- The function of a call of a function of no parameters. -/
def nullaryOf : Expr → Option Id
  | .FunctionInvocation c _ [] => some c
  | _ => none

theorem nullaryOf_spec {e : Expr} {c : Id} (h : nullaryOf e = some c) :
    ∃ tpc, e = .FunctionInvocation c tpc [] := by
  unfold nullaryOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- Equality check for `EK`. -/
def ekEqB : EK → EK → Bool
  | .prim .int, .prim .int => true
  | .prim .bool, .prim .bool => true
  | .prim .real, .prim .real => true
  | .prim (.bv s w), .prim (.bv s' w') => s == s' && w == w'
  | .wrap c, .wrap c' => c == c'
  | .data s, .data s' => s == s'
  | .set e, .set e' => ekEqB e e'
  | _, _ => false

theorem ekEqB_eq : ∀ {a b : EK}, ekEqB a b = true → a = b := by
  intro a b h
  cases a with
  | prim p1 =>
    cases b with
    | prim p2 =>
      cases p1 <;> cases p2 <;> simp only [ekEqB, Bool.and_eq_true, beq_iff_eq] at h <;>
        first | rfl | (rcases h with ⟨rfl, rfl⟩; rfl) | cases h
    | wrap _ | data _ | set _ => simp [ekEqB] at h
  | wrap c =>
    cases b with
    | wrap c' => simp only [ekEqB, beq_iff_eq] at h; rw [h]
    | prim _ | data _ | set _ => simp [ekEqB] at h
  | data s =>
    cases b with
    | data s' => simp only [ekEqB, beq_iff_eq] at h; rw [h]
    | prim _ | wrap _ | set _ => simp [ekEqB] at h
  | set e =>
    cases b with
    | set e' => simp only [ekEqB] at h; rw [ekEqB_eq h]
    | prim _ | wrap _ | data _ => simp [ekEqB] at h

/-- Equality check for `LK`. -/
def lkEqB : LK → LK → Bool
  | .int, .int => true
  | .prim, .prim => true
  | .any, .any => true
  | .bool, .bool => true
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .real, .real => true
  | .char, .char => true
  | .unit, .unit => true
  | .sbv w, .sbv w' => w == w'
  | .fp e s, .fp e' s' => e == e' && s == s'
  | .rm, .rm => true
  | .str, .str => true
  | .wrap c, .wrap c' => c == c'
  | .code g, .code g' => g == g'
  | .fn g n, .fn g' n' => g == g' && n == n'
  | .data s, .data s' => s == s'
  | .tuple ks, .tuple ks' => lksEqB ks ks'
  | .set e, .set e' => ekEqB e e'
  | .mset e, .mset e' => ekEqB e e'
  | .map a b, .map a' b' => ekEqB a a' && ekEqB b b'
  | _, _ => false
where
  lksEqB : List LK → List LK → Bool
    | [], [] => true
    | k :: ks, k' :: ks' => lkEqB k k' && lksEqB ks ks'
    | _, _ => false

mutual
theorem lkEqB_eq : ∀ {a b : LK}, lkEqB a b = true → a = b
  | .int, .int, _ => rfl
  | .prim, .prim, _ => rfl
  | .any, .any, _ => rfl
  | .bool, .bool, _ => rfl
  | .bv s w, .bv s' w', h => by
    simp only [lkEqB, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .real, .real, _ => rfl
  | .char, .char, _ => rfl
  | .unit, .unit, _ => rfl
  | .sbv w, .sbv w', h => by
    simp only [lkEqB, beq_iff_eq] at h; rw [h]
  | .fp e s, .fp e' s', h => by
    simp only [lkEqB, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .rm, .rm, _ => rfl
  | .str, .str, _ => rfl
  | .wrap c, .wrap c', h => by
    simp only [lkEqB, beq_iff_eq] at h; rw [h]
  | .code g, .code g', h => by
    simp only [lkEqB, beq_iff_eq] at h; rw [h]
  | .fn g n, .fn g' n', h => by
    simp only [lkEqB, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .data s, .data s', h => by
    simp only [lkEqB, beq_iff_eq] at h; rw [h]
  | .tuple ks, .tuple ks', h => by
    simp only [lkEqB] at h; rw [lksEqB_eq h]
  | .set e, .set e', h => by
    simp only [lkEqB] at h; rw [ekEqB_eq h]
  | .mset e, .mset e', h => by
    simp only [lkEqB] at h; rw [ekEqB_eq h]
  | .map a b, .map a' b', h => by
    simp only [lkEqB, Bool.and_eq_true] at h; rw [ekEqB_eq h.1, ekEqB_eq h.2]
  | .int, .prim, h | .int, .any, h | .int, .bool, h | .int, .bv _ _, h | .int, .real, h
  | .int, .char, h | .int, .unit, h | .int, .sbv _, h | .int, .fp _ _, h | .int, .rm, h
  | .int, .wrap _, h | .int, .code _, h | .int, .fn _ _, h | .int, .data _, h | .int, .tuple _, h
  | .int, .set _, h | .int, .mset _, h | .int, .map _ _, h => by simp [lkEqB] at h
  | .prim, .int, h | .prim, .any, h | .prim, .bool, h | .prim, .bv _ _, h | .prim, .real, h
  | .prim, .char, h | .prim, .unit, h | .prim, .sbv _, h | .prim, .fp _ _, h | .prim, .rm, h
  | .prim, .wrap _, h | .prim, .code _, h | .prim, .fn _ _, h | .prim, .data _, h | .prim, .tuple _, h
  | .prim, .set _, h | .prim, .mset _, h | .prim, .map _ _, h => by simp [lkEqB] at h
  | .any, .int, h | .any, .prim, h | .any, .bool, h | .any, .bv _ _, h | .any, .real, h
  | .any, .char, h | .any, .unit, h | .any, .sbv _, h | .any, .fp _ _, h | .any, .rm, h
  | .any, .wrap _, h | .any, .code _, h | .any, .fn _ _, h | .any, .data _, h | .any, .tuple _, h
  | .any, .set _, h | .any, .mset _, h | .any, .map _ _, h => by simp [lkEqB] at h
  | .bool, .int, h | .bool, .prim, h | .bool, .any, h | .bool, .bv _ _, h | .bool, .real, h
  | .bool, .char, h | .bool, .unit, h | .bool, .sbv _, h | .bool, .fp _ _, h | .bool, .rm, h
  | .bool, .wrap _, h | .bool, .code _, h | .bool, .fn _ _, h | .bool, .data _, h | .bool, .tuple _, h
  | .bool, .set _, h | .bool, .mset _, h | .bool, .map _ _, h => by simp [lkEqB] at h
  | .bv _ _, .int, h | .bv _ _, .prim, h | .bv _ _, .any, h | .bv _ _, .bool, h | .bv _ _, .real, h
  | .bv _ _, .char, h | .bv _ _, .unit, h | .bv _ _, .sbv _, h | .bv _ _, .fp _ _, h | .bv _ _, .rm, h
  | .bv _ _, .wrap _, h | .bv _ _, .code _, h | .bv _ _, .fn _ _, h | .bv _ _, .data _, h | .bv _ _, .tuple _, h
  | .bv _ _, .set _, h | .bv _ _, .mset _, h | .bv _ _, .map _ _, h => by simp [lkEqB] at h
  | .real, .int, h | .real, .prim, h | .real, .any, h | .real, .bool, h | .real, .bv _ _, h
  | .real, .char, h | .real, .unit, h | .real, .sbv _, h | .real, .fp _ _, h | .real, .rm, h
  | .real, .wrap _, h | .real, .code _, h | .real, .fn _ _, h | .real, .data _, h | .real, .tuple _, h
  | .real, .set _, h | .real, .mset _, h | .real, .map _ _, h => by simp [lkEqB] at h
  | .char, .int, h | .char, .prim, h | .char, .any, h | .char, .bool, h | .char, .bv _ _, h
  | .char, .real, h | .char, .unit, h | .char, .sbv _, h | .char, .fp _ _, h | .char, .rm, h
  | .char, .wrap _, h | .char, .code _, h | .char, .fn _ _, h | .char, .data _, h | .char, .tuple _, h
  | .char, .set _, h | .char, .mset _, h | .char, .map _ _, h => by simp [lkEqB] at h
  | .unit, .int, h | .unit, .prim, h | .unit, .any, h | .unit, .bool, h | .unit, .bv _ _, h
  | .unit, .real, h | .unit, .char, h | .unit, .sbv _, h | .unit, .fp _ _, h | .unit, .rm, h
  | .unit, .wrap _, h | .unit, .code _, h | .unit, .fn _ _, h | .unit, .data _, h | .unit, .tuple _, h
  | .unit, .set _, h | .unit, .mset _, h | .unit, .map _ _, h => by simp [lkEqB] at h
  | .sbv _, .int, h | .sbv _, .prim, h | .sbv _, .any, h | .sbv _, .bool, h | .sbv _, .bv _ _, h
  | .sbv _, .real, h | .sbv _, .char, h | .sbv _, .unit, h | .sbv _, .fp _ _, h | .sbv _, .rm, h
  | .sbv _, .wrap _, h | .sbv _, .code _, h | .sbv _, .fn _ _, h | .sbv _, .data _, h | .sbv _, .tuple _, h
  | .sbv _, .set _, h | .sbv _, .mset _, h | .sbv _, .map _ _, h => by simp [lkEqB] at h
  | .fp _ _, .int, h | .fp _ _, .prim, h | .fp _ _, .any, h | .fp _ _, .bool, h | .fp _ _, .bv _ _, h
  | .fp _ _, .real, h | .fp _ _, .char, h | .fp _ _, .unit, h | .fp _ _, .sbv _, h | .fp _ _, .rm, h
  | .fp _ _, .wrap _, h | .fp _ _, .code _, h | .fp _ _, .fn _ _, h | .fp _ _, .data _, h | .fp _ _, .tuple _, h
  | .fp _ _, .set _, h | .fp _ _, .mset _, h | .fp _ _, .map _ _, h => by simp [lkEqB] at h
  | .rm, .int, h | .rm, .prim, h | .rm, .any, h | .rm, .bool, h | .rm, .bv _ _, h
  | .rm, .real, h | .rm, .char, h | .rm, .unit, h | .rm, .sbv _, h | .rm, .fp _ _, h
  | .rm, .wrap _, h | .rm, .code _, h | .rm, .fn _ _, h | .rm, .data _, h | .rm, .tuple _, h
  | .rm, .set _, h | .rm, .mset _, h | .rm, .map _ _, h => by simp [lkEqB] at h
  | .wrap _, .int, h | .wrap _, .prim, h | .wrap _, .any, h | .wrap _, .bool, h | .wrap _, .bv _ _, h
  | .wrap _, .real, h | .wrap _, .char, h | .wrap _, .unit, h | .wrap _, .sbv _, h | .wrap _, .fp _ _, h
  | .wrap _, .rm, h | .wrap _, .code _, h | .wrap _, .fn _ _, h | .wrap _, .data _, h | .wrap _, .tuple _, h
  | .wrap _, .set _, h | .wrap _, .mset _, h | .wrap _, .map _ _, h => by simp [lkEqB] at h
  | .code _, .int, h | .code _, .prim, h | .code _, .any, h | .code _, .bool, h | .code _, .bv _ _, h
  | .code _, .real, h | .code _, .char, h | .code _, .unit, h | .code _, .sbv _, h | .code _, .fp _ _, h
  | .code _, .rm, h | .code _, .wrap _, h | .code _, .fn _ _, h | .code _, .data _, h | .code _, .tuple _, h
  | .code _, .set _, h | .code _, .mset _, h | .code _, .map _ _, h => by simp [lkEqB] at h
  | .fn _ _, .int, h | .fn _ _, .prim, h | .fn _ _, .any, h | .fn _ _, .bool, h | .fn _ _, .bv _ _, h
  | .fn _ _, .real, h | .fn _ _, .char, h | .fn _ _, .unit, h | .fn _ _, .sbv _, h | .fn _ _, .fp _ _, h
  | .fn _ _, .rm, h | .fn _ _, .wrap _, h | .fn _ _, .code _, h | .fn _ _, .data _, h | .fn _ _, .tuple _, h
  | .fn _ _, .set _, h | .fn _ _, .mset _, h | .fn _ _, .map _ _, h => by simp [lkEqB] at h
  | .data _, .int, h | .data _, .prim, h | .data _, .any, h | .data _, .bool, h | .data _, .bv _ _, h
  | .data _, .real, h | .data _, .char, h | .data _, .unit, h | .data _, .sbv _, h | .data _, .fp _ _, h
  | .data _, .rm, h | .data _, .wrap _, h | .data _, .code _, h | .data _, .fn _ _, h | .data _, .tuple _, h
  | .data _, .set _, h | .data _, .mset _, h | .data _, .map _ _, h => by simp [lkEqB] at h
  | .tuple _, .int, h | .tuple _, .prim, h | .tuple _, .any, h | .tuple _, .bool, h | .tuple _, .bv _ _, h
  | .tuple _, .real, h | .tuple _, .char, h | .tuple _, .unit, h | .tuple _, .sbv _, h | .tuple _, .fp _ _, h
  | .tuple _, .rm, h | .tuple _, .wrap _, h | .tuple _, .code _, h | .tuple _, .fn _ _, h | .tuple _, .data _, h
  | .tuple _, .set _, h | .tuple _, .mset _, h | .tuple _, .map _ _, h => by simp [lkEqB] at h
  | .set _, .int, h | .set _, .prim, h | .set _, .any, h | .set _, .bool, h | .set _, .bv _ _, h
  | .set _, .real, h | .set _, .char, h | .set _, .unit, h | .set _, .sbv _, h | .set _, .fp _ _, h
  | .set _, .rm, h | .set _, .wrap _, h | .set _, .code _, h | .set _, .fn _ _, h | .set _, .data _, h
  | .set _, .tuple _, h | .set _, .mset _, h | .set _, .map _ _, h => by simp [lkEqB] at h
  | .mset _, .int, h | .mset _, .prim, h | .mset _, .any, h | .mset _, .bool, h | .mset _, .bv _ _, h
  | .mset _, .real, h | .mset _, .char, h | .mset _, .unit, h | .mset _, .sbv _, h | .mset _, .fp _ _, h
  | .mset _, .rm, h | .mset _, .wrap _, h | .mset _, .code _, h | .mset _, .fn _ _, h | .mset _, .data _, h
  | .mset _, .tuple _, h | .mset _, .set _, h | .mset _, .map _ _, h => by simp [lkEqB] at h
  | .map _ _, .int, h | .map _ _, .prim, h | .map _ _, .any, h | .map _ _, .bool, h | .map _ _, .bv _ _, h
  | .map _ _, .real, h | .map _ _, .char, h | .map _ _, .unit, h | .map _ _, .sbv _, h | .map _ _, .fp _ _, h
  | .map _ _, .rm, h | .map _ _, .wrap _, h | .map _ _, .code _, h | .map _ _, .fn _ _, h | .map _ _, .data _, h
  | .map _ _, .tuple _, h | .map _ _, .set _, h | .map _ _, .mset _, h => by simp [lkEqB] at h
  | .str, .int, h | .str, .prim, h | .str, .any, h | .str, .bool, h | .str, .bv _ _, h
  | .str, .real, h | .str, .char, h | .str, .unit, h | .str, .sbv _, h | .str, .fp _ _, h
  | .str, .rm, h | .str, .wrap _, h | .str, .code _, h | .str, .fn _ _, h | .str, .data _, h
  | .str, .tuple _, h | .str, .set _, h | .str, .mset _, h | .str, .map _ _, h | .int, .str, h
  | .prim, .str, h | .any, .str, h | .bool, .str, h | .bv _ _, .str, h | .real, .str, h
  | .char, .str, h | .unit, .str, h | .sbv _, .str, h | .fp _ _, .str, h | .rm, .str, h
  | .wrap _, .str, h | .code _, .str, h | .fn _ _, .str, h | .data _, .str, h | .tuple _, .str, h
  | .set _, .str, h | .mset _, .str, h | .map _ _, .str, h => by simp [lkEqB] at h

theorem lksEqB_eq : ∀ {ks ks' : List LK}, lkEqB.lksEqB ks ks' = true → ks = ks'
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [lkEqB.lksEqB, Bool.and_eq_true] at h
    rw [lkEqB_eq h.1, lksEqB_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [lkEqB.lksEqB] at h
end

end Inox.Lowered
