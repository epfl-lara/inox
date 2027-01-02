/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.Lowered.Mk
public import Inox.Countless
public import Inox.ExprEq
public import Inox.NormalForm
public import Inox.NormalFormK
public import Inox.InstSubst
public import Inox.InProgram
public import Inox.FSound
public import Inox.FLocal
public import Inox.CallPred
public import Inox.PrimOp
public import Inox.SetOps
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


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

/-- Expressions whose values are Booleans, by their heads: conjunctions, disjunctions, negations,
implications, Boolean literals, equalities and comparisons. -/
def boolHead : Expr → Bool
  | .And _ | .Or _ | .Not _ | .Implies _ _ | .BooleanLiteral _ | .Equals _ _ | .LessThan _ _
  | .LessEquals _ _ | .GreaterThan _ _ | .GreaterEquals _ _ => true
  | _ => false

theorem boolHead_bool {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hh : boolHead e = true) (h : fevalA Am G O Q fuel env e = .Ok v) : ∃ b, v = .BoolV b := by
  cases e with
  | And es => simp only [fevalA] at h; exact feval_and_bool _ h
  | Or es => simp only [fevalA] at h; exact feval_or_bool _ h
  | Not a => obtain ⟨b, -, rfl⟩ := not_ok' h; exact ⟨_, rfl⟩
  | BooleanLiteral b => simp only [fevalA] at h; cases h; exact ⟨_, rfl⟩
  | Implies a b | Equals a b | LessThan a b | LessEquals a b | GreaterThan a b | GreaterEquals a b =>
    simp only [fevalA] at h
    repeat' (split at h <;> try cases h)
    all_goals exact ⟨_, rfl⟩
  | _ => simp [boolHead] at hh
where
  not_ok' {e : Expr} {v : Value} (h : fevalA Am G O Q fuel env (.Not e) = .Ok v) :
      ∃ b, fevalA Am G O Q fuel env e = .Ok (.BoolV b) ∧ v = .BoolV (!b) := by
    simp only [fevalA] at h
    split at h
    · next b hb => cases h; exact ⟨b, eval_bool_ok hb, rfl⟩
    · cases h
    · cases h

theorem fapply_closure [G.Unfolds] {Am : Asm} {Q : Program} {fuel : Int} {w : Value} {vs : List Value} {v : Value}
    (h : fapplyA Am G O Q fuel w vs = .Ok v) :
    0 < fuel ∧ ∃ ps b e, w = .ClosureV ps b e := by
  cases w with
  | ClosureV ps b e =>
    cases e with
    | Env tys vars =>
    refine ⟨?_, ps, b, _, rfl⟩
    rw [fapplyA_closure] at h
    split at h
    · cases h
    · omega
  | _ => simp [fapplyA, Graph.Unfolds.app] at h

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
  | .PiType ps u | .SigmaType ps u => closedPs ps && closedTy u
  | _ => true
/-- `closedTy` of each type. -/
def closedTys : List Ty → Bool
  | [] => true
  | t :: ts => closedTy t && closedTys ts
/-- `closedTy` of the type of each parameter. -/
def closedPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => closedTy t && closedPs ps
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
  | .PiType ps u, h | .SigmaType ps u, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy, Bool.and_eq_true] at h
    rw [resolve_params_closed hO tenv h.1, resolve_closed hO tenv h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]
theorem resolve_all_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {ts : List Ty}, closedTys ts = true → O.resolve_all tenv ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]; dsimp only; rw [resolve_closed hO tenv h.1, resolve_all_closed hO tenv h.2]
theorem resolve_params_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {ps : List Param}, closedPs ps = true → O.resolve_params tenv ps = ps
  | [], _ => by rw [hO.resolve_params]
  | .Param _ t :: ps, h => by
    simp only [closedPs, Bool.and_eq_true] at h
    rw [hO.resolve_params]; dsimp only
    rw [resolve_closed hO tenv h.1, resolve_params_closed hO tenv h.2]
end

mutual
/-- The type `T` where the type parameters have the types `Θ`. -/
def instTy (Θ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (Θ.lookup a).getD (.TypeParameter a)
  | .TupleType ts => .TupleType (instTys Θ ts)
  | .SetType u => .SetType (instTy Θ u)
  | .BagType u => .BagType (instTy Θ u)
  | .MapType u w => .MapType (instTy Θ u) (instTy Θ w)
  | .FunctionType ts u => .FunctionType (instTys Θ ts) (instTy Θ u)
  | .ADTType c ts => .ADTType c (instTys Θ ts)
  | .RefinementType x u p => .RefinementType x (instTy Θ u) p
  | .PiType ps u => .PiType (instPs Θ ps) (instTy Θ u)
  | .SigmaType ps u => .SigmaType (instPs Θ ps) (instTy Θ u)
  | T => T
/-- `instTy` of each type. -/
def instTys (Θ : List (Id × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => instTy Θ t :: instTys Θ ts
/-- `instTy` of the type of each parameter. -/
def instPs (Θ : List (Id × Ty)) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (instTy Θ t) :: instPs Θ ps
end

mutual
/-- A type that is closed where the type parameters have the types `Θ` resolves to it there. -/
theorem resolve_instTy {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {tenv : List TypeBinding}
    (hT : ∀ a u, Θ.lookup a = some u → O.resolve tenv (.TypeParameter a) = u) :
    ∀ {t : Ty}, closedTy (instTy Θ t) = true → O.resolve tenv t = instTy Θ t
  | .TypeParameter a, h => by
    simp only [instTy] at h ⊢
    cases hl : Θ.lookup a with
    | none => simp [hl, closedTy] at h
    | some u => exact hT a u hl
  | .TupleType ts, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_all_instTys hO hT h]
  | .SetType u, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h]
  | .BagType u, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h]
  | .MapType u w, h => by
    simp only [instTy, closedTy, Bool.and_eq_true] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h.1, resolve_instTy hO hT h.2]
  | .FunctionType ts u, h => by
    simp only [instTy, closedTy, Bool.and_eq_true] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_all_instTys hO hT h.1, resolve_instTy hO hT h.2]
  | .ADTType _ ts, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_all_instTys hO hT h]
  | .RefinementType _ u _, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h]
  | .PiType ps u, h | .SigmaType ps u, h => by
    simp only [instTy, closedTy, Bool.and_eq_true] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_params_instPs hO hT h.1, resolve_instTy hO hT h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; simp only [instTy]
theorem resolve_all_instTys {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)}
    {tenv : List TypeBinding}
    (hT : ∀ a u, Θ.lookup a = some u → O.resolve tenv (.TypeParameter a) = u) :
    ∀ {ts : List Ty}, closedTys (instTys Θ ts) = true → O.resolve_all tenv ts = instTys Θ ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    simp only [instTys, closedTys, Bool.and_eq_true] at h ⊢
    rw [hO.resolve_all]; dsimp only
    rw [resolve_instTy hO hT h.1, resolve_all_instTys hO hT h.2]
theorem resolve_params_instPs {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)}
    {tenv : List TypeBinding}
    (hT : ∀ a u, Θ.lookup a = some u → O.resolve tenv (.TypeParameter a) = u) :
    ∀ {ps : List Param}, closedPs (instPs Θ ps) = true → O.resolve_params tenv ps = instPs Θ ps
  | [], _ => by rw [hO.resolve_params]; rfl
  | .Param _ t :: ps, h => by
    simp only [instPs, closedPs, Bool.and_eq_true] at h ⊢
    rw [hO.resolve_params]; dsimp only
    rw [resolve_instTy hO hT h.1, resolve_params_instPs hO hT h.2]
end

/-- The erasure of the type `T` where it is closed, at which collections are stored. -/
def closedErase (T : Ty) : Option Ty := if closedTy T = true then some (erase T) else none

/-- The kinds of primitive elements of sets and of keys and values of maps: the integers, the
Booleans, the reals, and the bit-vectors of the signedness `s` and of the width `w`. The equality
of the semantics compares values of the same kind only. -/
inductive PK where
  | int
  | bool
  | real
  | bv (s : Bool) (w : Int)
  | str
deriving DecidableEq

/-- The fraction of `n` by `d` is one that the semantics gives: reduced, of a positive denominator. -/
def RealOk (n d : Int) : Prop := 0 < d ∧ Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1

/-- The characters `xs` are those of a string that Inox types: of codes below `196608`. -/
def StrOk (xs : List Int) : Prop := ∀ c ∈ xs, 0 ≤ c ∧ c < 196608

/-- The number `x` is that of a bit-vector of the width `w` that Inox types. -/
def BvOk (w x : Int) : Prop := 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat

/-- The bits `x` are those of a floating-point number of `e` and `s` bits that Inox types: of its
width, with the one encoding of NaN. -/
def FpBits (e s x : Int) : Prop := (0 ≤ x ∧ x < 2 ^ (e + s).toNat) ∧ fp_canonical e s x = x

/-- The value `v` is a primitive value of the kind `p`, one that Inox types. -/
def PK.ofV : PK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .real, v => ∃ n d, v = .RealV n d ∧ RealOk n d
  | .bv s w, v => ∃ x, v = .BVV s w x ∧ BvOk w x
  | .str, v => ∃ xs, v = .StringV xs ∧ StrOk xs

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

/-- Whether the expression is a literal rounding mode. -/
def rmLit : Expr → Bool
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => true
  | _ => false

theorem rmLit_spec : ∀ {r : Expr}, rmLit r = true → ∃ m, r = rmExpr m
  | .RoundNearestTiesToEven, _ => ⟨.RNE, rfl⟩
  | .RoundNearestTiesToAway, _ => ⟨.RNA, rfl⟩
  | .RoundTowardPositive, _ => ⟨.RTP, rfl⟩
  | .RoundTowardNegative, _ => ⟨.RTN, rfl⟩
  | .RoundTowardZero, _ => ⟨.RTZ, rfl⟩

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
uninterpreted sort of the input, which are those of the type parameter `w.1`, lowered to the
construction of the constructor `w.2` of a datatype that wraps their integers, and sets and maps of elements of any kinds. -/
inductive LK where
  | int
  | prim
  | any
  | tuple (ks : List LK)
  | data (s : Id)
  | code (g : Id)
  | wrap (w : Id × Id)
  /-- the Booleans -/
  | bool
  /-- sets of elements of the kind `e`, of the stored type of the erasure `A` where it is known,
  related to what they are lowered to by their members -/
  | mset (A : Option Ty) (e : LK)
  /-- maps of keys of the kind `k` to values of the kind `w`, of stored types of the erasures `A`
  and `B` where they are known, related to what they are lowered to by their lookups -/
  | mmap (A B : Option Ty) (k w : LK)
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
  /-- tuples of components of the kinds `ks`, lowered to the constructions of the constructor
  `c` of a datatype of the lowered program, the fields of which are the components -/
  | tupd (c : Id) (ks : List LK)
  /-- the results of lemmas: propositions, lowered to `true` (the query's lemma assumes what the
  proposition states and gives `true`) -/
  | truth

/-- The equality of stored types that may be unknown. -/
def optTyEq : Option Ty → Option Ty → Bool
  | none, none => true
  | some A, some B => tyBeq A B
  | _, _ => false

theorem optTyEq_eq : ∀ {A B : Option Ty}, optTyEq A B = true → A = B
  | none, none, _ => rfl
  | some A, some B, h => by rw [tyBeq_eq A B h]
  | none, some _, h | some _, none, h => by simp [optTyEq] at h

theorem optTyEq_refl : ∀ A : Option Ty, optTyEq A A = true
  | none => rfl
  | some A => tyBeq_refl A

mutual
/-- The equality of kinds. -/
def LK.eqB : LK → LK → Bool
  | .int, .int | .prim, .prim | .any, .any | .bool, .bool | .char, .char | .unit, .unit
  | .real, .real | .str, .str | .truth, .truth => true
  | .tuple ks, .tuple ks' => LK.eqBs ks ks'
  | .tupd c ks, .tupd c' ks' => c == c' && LK.eqBs ks ks'
  | .data s, .data s' | .code s, .code s' | .wrap s, .wrap s' => s == s'
  | .mset A e, .mset A' e' => optTyEq A A' && LK.eqB e e'
  | .mmap A B k w, .mmap A' B' k' w' =>
    optTyEq A A' && optTyEq B B' && LK.eqB k k' && LK.eqB w w'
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
  | .wrap _, b, h | .bv _ _, b, h
  | .char, b, h | .unit, b, h | .sbv _, b, h | .fn _ _, b, h | .real, b, h | .fp _ _, b, h
  | .rm, b, h | .str, b, h | .truth, b, h => by
    cases b <;> simp_all [LK.eqB]
  | .tuple ks, b, h => by
    cases b with
    | tuple ks' => rw [LK.eqBs_eq ks ks' (by simpa [LK.eqB] using h)]
    | _ => simp [LK.eqB] at h
  | .tupd c ks, b, h => by
    cases b with
    | tupd c' ks' =>
      simp only [LK.eqB, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, LK.eqBs_eq ks ks' h.2]
    | _ => simp [LK.eqB] at h
  | .mset A e, b, h => by
    cases b with
    | mset A' e' =>
      simp only [LK.eqB, Bool.and_eq_true] at h
      rw [optTyEq_eq h.1, LK.eqB_eq e e' h.2]
    | _ => simp [LK.eqB] at h
  | .mmap A B k w, b, h => by
    cases b with
    | mmap A' B' k' w' =>
      simp only [LK.eqB, Bool.and_eq_true] at h
      rw [optTyEq_eq h.1.1.1, optTyEq_eq h.1.1.2, LK.eqB_eq k k' h.1.2, LK.eqB_eq w w' h.2]
    | _ => simp [LK.eqB] at h
theorem LK.eqBs_eq : ∀ (ks ks' : List LK), LK.eqBs ks ks' = true → ks = ks'
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [LK.eqBs, Bool.and_eq_true] at h
    rw [LK.eqB_eq k k' h.1, LK.eqBs_eq ks ks' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [LK.eqBs] at h
end

mutual
theorem LK.eqB_refl : ∀ k : LK, k.eqB k = true
  | .tuple ks => LK.eqBs_refl ks
  | .tupd _ ks => by simp [LK.eqB, LK.eqBs_refl ks]
  | .mset A e => by simp [LK.eqB, optTyEq_refl, LK.eqB_refl e]
  | .mmap A B k w => by simp [LK.eqB, optTyEq_refl, LK.eqB_refl k, LK.eqB_refl w]
  | .int | .prim | .any | .bool | .char | .unit | .real | .str | .rm | .data _ | .code _ | .wrap _
  | .bv _ _ | .sbv _ | .fn _ _ | .fp _ _ | .truth => by simp [LK.eqB]
theorem LK.eqBs_refl : ∀ ks : List LK, LK.eqBs ks ks = true
  | [] => rfl
  | k :: ks => by simp [LK.eqBs, LK.eqB_refl k, LK.eqBs_refl ks]
end

/-- The kinds of keys that merges of maps are lowered for: primitive values and wrapped
integers. -/
def LK.key : LK → Bool
  | .int | .bool | .real | .bv _ _ | .str | .wrap _ => true
  | _ => false

/-- The kinds of keys that the parameter of the quantifier of a function that merges maps ranges
over: wrapped integers. -/
def LK.isWrap : LK → Bool
  | .wrap _ => true
  | _ => false

theorem LK.key_of_isWrap {e : LK} (h : e.isWrap = true) : e.key = true := by
  cases e <;> simp_all [LK.isWrap, LK.key]

/-- Whether a lowered key type `T` of a map-merge function matches the kind `kk` of keys: a
primitive type its primitive kind, and a datatype without type arguments wrapped integers. -/
def mergeKeyMatch : Ty → LK → Bool
  | .IntegerType, .int | .BooleanType, .bool | .RealType, .real => true
  | .BVType s w, .bv s' w' => s == s' && w == w'
  | .ADTType _ [], .wrap _ => true
  | _, _ => false

/-- The erased type of the values of the primitive kind `p`. -/
def PK.ty : PK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .bv s w => .BVType s w
  | .str => .StringType

/-- The kind of the values of the primitive kind `p`. -/
def PK.lk : PK → LK
  | .int => .int
  | .bool => .bool
  | .real => .real
  | .bv s w => .bv s w
  | .str => .str

/-- The stored type `A'` of a set, or of the keys or the values of a map, erases to `A` where that
is known, as Inox's typing asks. -/
def StoredAt (A : Option Ty) (A' : Ty) : Prop := ∀ T, A = some T → erase A' = T

/-- The keys of the entries of a map, as the semantics lists them. -/
abbrev entryKeys (xs : List MapEntry) : List Value := map_keys xs

section Lookups
open Classical

variable {nf : Value → Value}

/-- The entries of `l` whose key is of the class `v` (of the normal form `v`, by default the normal
form of the values of a program without quotients). -/
noncomputable def keyCls (v : Value) (l : List MapEntry) (nf : Value → Value := canonD) :
    List MapEntry :=
  l.filter fun e => decide (nf (entryKey e) = v)

/-- The value of the first of the entries `C`, or `d` without entries: what a lookup of a key finds,
where `C` are the entries of its class. -/
noncomputable def clsVal (d : Value) (C : List MapEntry) : Value := C.head?.elim d entryVal

/-- What a lookup of the key `a` finds in the entries `es`, or `d`. -/
noncomputable def mget (es : List MapEntry) (d a : Value) : Value := clsVal d (keyCls (canonD a) es)

/-- What a lookup of the key `a` finds in the entries `es`, or `d`, where keys are compared by the
normal form `canonK`, which compares maps over Booleans and bit-vectors by their tables. -/
noncomputable def mgetK (es : List MapEntry) (d a : Value) : Value :=
  clsVal d (keyCls (canonK a) es canonK)

theorem mem_keyCls {v : Value} {l : List MapEntry} {e : MapEntry} :
    e ∈ keyCls v l nf ↔ e ∈ l ∧ nf (entryKey e) = v := by
  simp [keyCls]

theorem prim_of_canonD {x y : Value} (hp : IsPrim x = true) (h : canonD y = x) : y = x := by
  cases y <;> simp only [canonD] at h <;> subst h <;> first | rfl | simp [IsPrim] at hp

theorem prim_of_canonK {x y : Value} (hp : IsPrim x = true) (h : canonK y = x) : y = x := by
  cases y <;> simp only [canonK] at h <;> (try split at h) <;> subst h <;>
    first | rfl | simp [IsPrim] at hp

/-- At keys that are primitive values, such as Booleans and bit-vectors, both lookups find the same
value. -/
theorem mgetK_prim {es : List MapEntry} {d a : Value} (ha : IsPrim a = true) :
    mgetK es d a = mget es d a := by
  have h1 : canonK a = a := by cases a <;> simp_all [IsPrim, canonK]
  have h2 : canonD a = a := by cases a <;> simp_all [IsPrim, canonD]
  have : keyCls (canonK a) es canonK = keyCls (canonD a) es := by
    rw [h1, h2]; unfold keyCls
    congr 1; funext e
    apply decide_eq_decide.mpr
    constructor
    · intro h; rw [prim_of_canonK ha h, h2]
    · intro h; rw [prim_of_canonD ha h, h1]
  simp only [mgetK, mget, this]

end Lookups

theorem entryKeys_eq_map : ∀ xs : List MapEntry,
    entryKeys xs = xs.map fun | .MapEntry k _ => k
  | [] => by simp [map_keys]
  | .MapEntry k _ :: xs => by simp [map_keys, entryKeys_eq_map xs]

/-- The kind at the position `i` of `ks`, from 1, as `nth` finds a value. -/
def nthK : List LK → Int → Option LK
  | [], _ => none
  | k :: ks, i => if i = 1 then some k else nthK ks (i - 1)

/-- The `i`th name (from 1). -/
def nthI : List Id → Int → Option Id
  | [], _ => none
  | f :: fs, i => if i = 1 then some f else nthI fs (i - 1)

/-- Which values are of the kinds that kinds don't tell apart: the function values of each
dispatcher (`code`), the values of datatypes (`data`), by default all, and the lists of the
elements of sets and of the keys of maps (`coll`), by default all. The laws of a quotient hold of the
representations that satisfy its invariant, so `data` can ask for that, and the semantics admits the
sets and maps whose elements it finds distinct, so `coll` can ask for that. -/
structure Vals where
  code : Id → Value → Prop
  data : Value → Prop := fun _ => True
  coll : List Value → Prop := fun _ => True

instance : CoeFun Vals fun _ => Id → Value → Prop := ⟨Vals.code⟩

/-- The value `v` is of the kind `k`, where the constructors of `T` construct values of their
datatypes from fields of their kinds, of the values that `Cd` has. -/
inductive Has (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) :
    LK → Value → Prop where
  | int (n : Int) : Has T Cd .int (.IntV n)
  | prim {v : Value} (h : IsPrim v = true) : Has T Cd .prim v
  | any (v : Value) : Has T Cd .any v
  | tupleNil : Has T Cd (.tuple []) (.TupleV [])
  | tupleCons {k : LK} {ks : List LK} {v : Value} {vs : List Value} (h : Has T Cd k v)
      (hr : Has T Cd (.tuple ks) (.TupleV vs)) : Has T Cd (.tuple (k :: ks)) (.TupleV (v :: vs))
  | data {s c : Id} {tps : List Ty} {ks : List LK} {vs : List Value} (hc : T c tps = some (s, ks))
      (h : Has T Cd (.tuple ks) (.TupleV vs)) (hd : Cd.data (.ADTV c tps vs)) :
      Has T Cd (.data s) (.ADTV c tps vs)
  | code {g : Id} {v : Value} (h : Cd g v) : Has T Cd (.code g) v
  | wrap {w : Id × Id} (i : Int) : Has T Cd (.wrap w) (.GenericV w.1 i)
  | bool (b : Bool) : Has T Cd .bool (.BoolV b)
  /-- a set of elements of the kind `e`, of a stored type of the erasure of the kind (`StoredAt`),
  whose elements are distinct where they are primitive (`prims_distinct`), and of `Cd.coll` -/
  | mset {e : LK} {A : Option Ty} {A' : Ty} {xs : List Value} (h : ∀ x ∈ xs, Has T Cd e x)
      (hA : StoredAt A A') (hn : prims_distinct xs = true) (hc : Cd.coll xs) :
      Has T Cd (.mset A e) (.SetV A' xs)
  /-- a map of keys of the kind `k` and values of the kind `w`, of stored types of the erasures of
  the kind, whose keys are distinct where they are primitive, and of `Cd.coll` -/
  | mmap {k w : LK} {A B : Option Ty} {A' B' : Ty} {xs : List MapEntry} {d : Value}
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd w b)
      (hd : Has T Cd w d) (hA : StoredAt A A') (hB : StoredAt B B')
      (hn : prims_distinct (entryKeys xs) = true) (hc : Cd.coll (entryKeys xs)) :
      Has T Cd (.mmap A B k w) (.MapV A' B' xs d)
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
  | tupd {c : Id} {ks : List LK} {vs : List Value} (h : Has T Cd (.tuple ks) (.TupleV vs)) :
      Has T Cd (.tupd c ks) (.TupleV vs)
  | truth (p : Expr) (env : Env) : Has T Cd .truth (.PropV p env)

/-- The kinds that `VK` takes as `VR`: other than tuples and uninterpreted sorts. -/
def LK.plain : LK → Bool
  | .tuple _ | .wrap _ | .mset _ _ | .mmap _ _ _ _ | .char | .unit | .sbv _
  | .fn _ _ | .fp _ _ | .rm | .tupd _ _ | .truth => false
  | _ => true

/-- `Cd` where every value counts as one of its datatype but those of the constructors of `Q`,
which count where they are of their kinds in `Cd`. -/
def Vals.upTo (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (Q : Id → Bool) : Vals where
  code := Cd.code
  data v := ∀ c tps vs s ks, v = .ADTV c tps vs → Q c = true → T c tps = some (s, ks) →
    Has T Cd (.data s) v
  coll := Cd.coll

/-- The values of a kind in `Cd` are of it in `Cd.upTo`. -/
theorem has_upTo {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {Q : Id → Bool} {k : LK}
    {v : Value} (h : Has T Cd k v) : Has T (Cd.upTo T Q) k v := by
  induction h with
  | int n => exact .int n
  | prim h => exact .prim h
  | any v => exact .any v
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | data hc h hd ih =>
    refine .data hc ih fun c' tps' vs' s' ks' he _ hk => ?_
    cases he; rw [hc] at hk; cases hk; exact .data hc h hd
  | code h => exact .code h
  | wrap i => exact .wrap i
  | bool b => exact .bool b
  | mset _ hA hn hl ih => exact .mset ih hA hn hl
  | mmap _ _ _ hA hB hn hl ihk ihw ihd => exact .mmap ihk ihw ihd hA hB hn hl
  | bv h => exact .bv h
  | char h => exact .char h
  | unit => exact .unit
  | real h => exact .real h
  | sbv h => exact .sbv h
  | fn hc => exact .fn hc
  | fp h hc => exact .fp h hc
  | rm m => exact .rm m
  | str h => exact .str h
  | tupd _ ih => exact .tupd ih
  | truth p env => exact .truth p env

/-- The kinds of primitive values, that `VK` takes as `VR`, whose values are lowered to
themselves: the integers, the Booleans, the reals, the bit-vectors and the strings. -/
def LK.primLike : LK → Bool
  | .int | .prim | .bool | .real | .bv _ _ | .str => true
  | _ => false

/-- The kinds of keys of tables: the Booleans, the bit-vectors of a positive width, signed or not,
and the characters. The values of the first two are lowered to themselves, signed bit-vectors to the
unsigned ones of the same bits, and characters to the unsigned bit-vectors of 16 bits of their
codes. -/
def LK.isTab : LK → Bool
  | .bool => true
  | .bv _ w => decide (0 < w)
  | .sbv w => decide (0 < w)
  | .char | .rm => true
  | .fp e s => decide (1 ≤ e) && decide (2 ≤ s)
  | _ => false

/-- The bit patterns of `e + s` bits that are the canonical patterns of floating-point numbers of the
format `e`, `s` (`c = true`), or that are not (`c = false`): the NaN patterns other than the canonical
one. -/
def fpTabBits (e s : Int) (c : Bool) : List Int :=
  ((List.range (2 ^ (e + s).toNat)).map Int.ofNat).filter fun x => (fp_canonical e s x == x) == c

/-- The values that the keys of a kind of keys of tables are lowered to. -/
def LK.tabKeys : LK → List Value
  | .bool => tagKeys .BooleanType
  | .bv s w => tagKeys (.BVType s w)
  | .sbv w => tagKeys (.BVType false w)
  | .char => tagKeys (.BVType false 16)
  | .rm => [0, 1, 2, 3, 4].map (Value.BVV false 3)
  | .fp e s => (fpTabBits e s true).map (Value.BVV false (e + s))
  | _ => []

/-- The values of the lowered type of the keys of a kind of keys of tables that no key of the kind is
lowered to: the codes of 3 bits of no rounding mode, and the NaN patterns of floating-point numbers
other than the canonical one. A table may store them, but no lookup of the map that it is the table of
reads them. -/
def LK.tabExtra : LK → List Value
  | .rm => [5, 6, 7].map (Value.BVV false 3)
  | .fp e s => (fpTabBits e s false).map (Value.BVV false (e + s))
  | _ => []

/-- The kinds of keys of tables whose values are lowered to themselves: all but signed bit-vectors. -/
def LK.selfTab : LK → Bool
  | .sbv _ | .char | .rm | .fp _ _ => false
  | _ => true

/-- Maps whose stored keys are of the type `A` and of the kind `k` are tables: the type is one of
Booleans or bit-vectors (`finTag`) and so is the kind. -/
def tabAtB (A : Option Ty) (k : LK) : Bool := A.any (fun T => finTag (erase T)) && k.isTab

/-- The keys of the tables of maps whose stored keys are of the type `A` and of the kind `k`: all the
values of the kind where these maps are tables (`tabAtB`), and none otherwise. -/
def tabAt (A : Option Ty) (k : LK) : Option (List Value) :=
  if tabAtB A k then some k.tabKeys else none

mutual
/-- No map of the kind is a table (`tabAtB`), at any depth of its sets, maps and tuples. -/
def LK.tabFree : LK → Bool
  | .mmap A _ k w => !tabAtB A k && k.tabFree && w.tabFree
  | .mset _ e => e.tabFree
  | .tuple ks | .tupd _ ks => LK.tabFrees ks
  | _ => true
/-- `LK.tabFree` of each kind. -/
def LK.tabFrees : List LK → Bool
  | [] => true
  | k :: ks => k.tabFree && LK.tabFrees ks
end

theorem LK.tabFrees_iff : ∀ {ks : List LK}, LK.tabFrees ks = true ↔ ∀ k ∈ ks, k.tabFree = true
  | [] => by simp [LK.tabFrees]
  | k :: ks => by simp [LK.tabFrees, LK.tabFrees_iff (ks := ks)]

theorem LK.tabFree_mmap {A B : Option Ty} {k w : LK} (h : (LK.mmap A B k w).tabFree = true) :
    tabAt A k = none ∧ k.tabFree = true ∧ w.tabFree = true := by
  simp only [LK.tabFree, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨by simp [tabAt, h.1.1], h.1.2, h.2⟩

mutual
/-- The kind `k` is in the kind `k'`: the kinds whose primitive values are lowered to themselves are
in that of any value, and tuples, sets and maps of kinds in others are in those of the others. A map
is a table in both kinds or in neither (`tabAtB`). -/
def Sub : LK → LK → Bool
  | .int, .int | .int, .prim | .int, .any | .prim, .prim | .prim, .any | .any, .any => true
  | .data s, .data s' => s == s'
  | .data _, .any => true
  | .code g, .code g' => g == g'
  | .code _, .any => true
  | .wrap c, .wrap c' => c == c'
  | .bool, .bool | .bool, .prim | .bool, .any => true
  | .mset A e, .mset A' e' => (optTyEq A A' || A'.isNone) && Sub e e'
  | .mmap A B k w, .mmap A' B' k' w' =>
    (optTyEq A A' || A'.isNone) && (optTyEq B B' || B'.isNone) && Sub k k' && Sub w w' &&
      tabAtB A k == tabAtB A' k'
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .bv _ _, .prim | .bv _ _, .any => true
  | .real, .real | .real, .prim | .real, .any => true
  | .str, .str | .str, .prim | .str, .any => true
  | .char, .char | .unit, .unit => true
  | .sbv w, .sbv w' => w == w'
  | .fn h n, .fn h' n' => h == h' && n == n'
  | .fp e s, .fp e' s' => e == e' && s == s'
  | .rm, .rm | .truth, .truth => true
  | .tuple ks, .any => SubAny ks
  | .mset A e, .any => (LK.mset A e).tabFree
  | .mmap A B k w, .any => (LK.mmap A B k w).tabFree
  | .tuple ks, .tuple ks' => Subs ks ks'
  | .tupd c ks, .tupd c' ks' => c == c' && Subs ks ks'
  | _, _ => false
/-- `Sub` at each position. -/
def Subs : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => Sub k k' && Subs ks ks'
  | _, _ => false
/-- Each kind is in the kind of any values. -/
def SubAny : List LK → Bool
  | [] => true
  | k :: ks => Sub k .any && SubAny ks
end

/-- A stored type of the erasure `A` is of the erasure `A'`, which is the same or unknown. -/
theorem storedAt_sub {A A' : Option Ty} (h : optTyEq A A' = true ∨ A'.isNone = true) {B : Ty}
    (hB : StoredAt A B) : StoredAt A' B := by
  rcases h with h | h
  · rwa [← optTyEq_eq h]
  · intro T hT; simp [hT] at h

mutual
theorem has_sub {T : Id → List Ty → Option (Id × List LK)} : ∀ {k k' : LK}, Sub k k' = true →
    ∀ {v : Value}, Has T Cd k v → Has T Cd k' v
  | .tuple ks, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    · exact .any v
    · cases v with
      | TupleV vs => exact has_subs hs h
      | _ => cases h
  | .tupd c ks, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    obtain ⟨rfl, hs⟩ := hs
    cases h with | tupd h => exact .tupd (has_subs hs h)
  | .mset A e, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    · exact .any v
    cases h with
    | mset h hA hn hc => exact .mset (fun x hx => has_sub hs.2 (h x hx)) (storedAt_sub (by simpa using hs.1) hA) hn hc
  | .mmap A B k w, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    · exact .any v
    cases h with
    | mmap hk hw hd hA hB hn hc =>
      exact .mmap (fun a b hx => has_sub hs.1.1.2 (hk a b hx)) (fun a b hx => has_sub hs.1.2 (hw a b hx))
        (has_sub hs.1.2 hd) (storedAt_sub (by simpa using hs.1.1.1.1) hA)
        (storedAt_sub (by simpa using hs.1.1.1.2) hB) hn hc
  | .int, k', hs, v, h | .prim, k', hs, v, h | .any, k', hs, v, h | .wrap _, k', hs, v, h
  | .bool, k', hs, v, h | .bv _ _, k', hs, v, h | .real, k', hs, v, h | .char, k', hs, v, h
  | .unit, k', hs, v, h | .sbv _, k', hs, v, h | .fp _ _, k', hs, v, h | .rm, k', hs, v, h
  | .str, k', hs, v, h | .data _, k', hs, v, h | .code _, k', hs, v, h | .fn _ _, k', hs, v, h
  | .truth, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    all_goals first
      | exact h
      | exact .any v
      | (cases h; exact .prim rfl)
      | (subst hs; exact h)
      | (obtain ⟨rfl, rfl⟩ := hs; exact h)
theorem has_subs {T : Id → List Ty → Option (Id × List LK)} : ∀ {ks ks' : List LK},
    Subs ks ks' = true → ∀ {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) →
      Has T Cd (.tuple ks') (.TupleV vs)
  | [], [], _, _, h => h
  | _ :: _, _ :: _, hs, _, h => by
    simp only [Subs, Bool.and_eq_true] at hs
    cases h with | tupleCons h hr => exact .tupleCons (has_sub hs.1 h) (has_subs hs.2 hr)
  | [], _ :: _, hs, _, _ | _ :: _, [], hs, _, _ => by simp [Subs] at hs
end

/-- The lets of the variables of `ds` around `e`, the first one the outermost. -/
def letsE (ds : List (Id × Expr)) (e : Expr) : Expr :=
  ds.foldr (fun d e => .Let d.1 d.2 e) e

/-- Whether the expression is a lambda, or lets around one. -/
def isLetsLam : Expr → Bool
  | .Lambda _ _ => true
  | .Let _ _ b => isLetsLam b
  | _ => false

/-- What the lowering does with the names of the input. A datatype with type parameters is
lowered to one datatype for each of its instances, the type arguments, without refinements, that
its values have. An instance has a name of its own, which the kind `.data` of its values gives: the
name of the datatype where it has one instance only. A function with type parameters is lowered to
one function for each of its instances too. -/
structure LSig where
  /-- each function at the type arguments of an instance, with the function that it is lowered to,
  the kinds of its parameters and the kind of its result; without type arguments (`none`), the
  function that its calls are lowered to calls of whatever their type arguments -/
  funs : Id → Option (List Ty) → Option (Id × List LK × LK)
  /-- each constructor, at the type arguments of the values that it constructs, with the
  constructor that it is lowered to -/
  ctors : Id → List Ty → Option Id
  /-- the constructors that are lowered to the same constructor at all type arguments, to which no
  other is lowered -/
  ctors1 : Id → Option Id
  /-- each field of the values of an instance of a datatype, with the field that it is lowered
  to -/
  fields : Id → Id → Option Id
  /-- the fields that are lowered to the same field in all the instances that have them, to which
  no other is lowered -/
  fields1 : Id → Option Id
  /-- the instance that the values of each constructor at the given type arguments are of, and the
  kinds of its fields at these type arguments -/
  kinds : Id → List Ty → Option (Id × List LK) := fun _ _ => none
  /-- the constructors of the lowered program whose fields, in the instances of datatypes that are
  lowered to them, are of kinds in that of any value -/
  anyCtors : Id → Bool := fun _ => true
  /-- the kind of each field of the values of an instance of a datatype -/
  fieldKinds : Id → Id → Option LK := fun _ _ => none
  /-- the parameter of the invariant of each constructor of a sort with an invariant, its fields
  and the body of the invariant -/
  invs : Id → Option (Id × List Param × Expr) := fun _ => none
  /-- the function of the invariant of each constructor of a sort with an invariant -/
  invFn : Id → Option Id := fun _ => none
  /-- whether the lowering checks the calls of the invariants of `invFn` at `LSig.invB`, where
  every value counts, rather than at the signature itself (`adtInvCallB`) -/
  invSep : Bool := false
  /-- the predicate of the query that the invariant of each constructor of a sort, which gives a
  proposition, is lowered to, with the kind of its parameter: a construction, of a kind below it, is
  lowered to the assumption of the call of this predicate on the lowered construction (`adtInvProp`) -/
  invPred : Id → Option (Id × LK) := fun _ => none
  /-- the functions that `LSig.invB` lowers calls of -/
  invFuns : Id → Option (List Ty) → Option (Id × List LK × LK) := fun _ _ => none
  /-- the sorts, at type arguments without refinements, whose values the link relates to values of
  their datatypes as such, where they witness parameters of quantifiers -/
  dsorts : Id → List Ty → Bool := fun _ _ => false
  /-- the type arguments, without their refinements, of the values of each instance -/
  dtargs : Id → List Ty := fun _ => []
  /-- the instance that the values of a sort at the given type arguments are of -/
  instOf : Id → List Ty → Id := fun s _ => s
  /-- the instances of the values that have a constructor or a field of a name: candidates only,
  which the checks of the lowering check -/
  insts : Id → List Id := fun _ => []
  /-- the constructors of quotients, whose values are lowered as the representatives of their
  classes (`Codes.rep`) -/
  quots : Id → Bool := fun _ => false
  /-- the fields of quotients, which the input reads by functions (`reads`) -/
  quotf : Id → Bool := fun _ => false
  /-- the function of the lowered program that the constructions of a quotient at type arguments
  are lowered to calls of, which gives the class of its argument, with the instance that they are
  of and the kind of the representation -/
  absf : Id → List Ty → Option (Id × Id × LK) := fun _ _ => none
  /-- the constructors of quotients with an invariant whose class functions get stuck where the invariant fails,
  as the constructions of the input do, rather than having no answer -/
  partInv : Id → Bool := fun _ => false
  /-- the functions of the input that read the representative of the class of a value of an instance
  of a quotient, with the field that reads it in the lowered program and its kind -/
  reads : Id → Id → Option (Id × LK) := fun _ _ => none
  /-- the fields of quotients whose selections of a value of an instance of a quotient read its
  representative, with the field that reads it in the lowered program and its kind -/
  selReads : Id → Id → Option (Id × LK) := fun _ _ => none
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
  /-- the lambdas of the input whose applications the lowering may replace by their bodies: none that
  the graph of the input answers (`LSig.Applies`) -/
  betas : Expr → Bool := fun _ => true
  /-- the lambdas of the input that a constant may name by what they are where the type parameters in
  scope have their types (`LSig.NamesLam`) -/
  lamInst : Expr → Bool := fun _ => true
  /-- the constructor and the datatype that wrap the integers of each type parameter -/
  wraps : Id → Option (Id × Id) := fun _ => none
  /-- the datatypes of the lowered program that wrap the integers of type parameters, which the
  lowered program counts as infinite (`LSig.keysInfIn_cmap`), as the keys of maps -/
  wrapSort : Id → Bool := fun _ => false
  /-- the types of the type parameters in scope: those of the instance of the function whose
  body is lowered -/
  tenv : List (Id × Ty) := []
  /-- the uninterpreted functions of the input that calls with type arguments call, at
  these type arguments, with the function of no parameters of Logos that gives the code of its
  interpretation at them, and the function that applications of function values of that code
  call -/
  unintsT : Id → List Ty → Option (Id × Id) := fun _ _ => none
  /-- the uninterpreted functions of the input without parameters, at type arguments, with the
  function of no parameters of Logos that their calls are lowered to calls of, and the function
  whose applications of the code of their interpretation have its results, which gives the kind of
  these (`Source.uconst`) -/
  uconst : Id → List Ty → Option (Id × Id) := fun _ _ => none
  /-- the uninterpreted functions of the input, at type arguments, whose calls the lowering
  guards by the typing of the code of their interpretation: the typing symbol of the query of that
  code, which holds of it (`hUn`) -/
  utyp : Id → List Ty → Option Id := fun _ _ => none
  /-- the uninterpreted functions of the input, at type arguments, whose refined results the
  lowering also guards by their typing: the typing symbol of the query of the type that they
  refine, which holds of what their results are lowered to (`hRef`) -/
  rtyp : Id → List Ty → Option Id := fun _ _ => none
  /-- the typing symbols of the query that hold of the results of each uninterpreted function of the
  input, at type arguments, by which the lowering guards its calls (`hUn`) -/
  restyp : Id → List Ty → Id → Bool := fun _ _ _ => false
  /-- the kinds whose values each typing symbol of the query holds of, whatever expression gives
  them: those of its type, where Inox types every value of the kind (`ValTypOk`) -/
  valKinds : Id → List LK := fun _ => []
  /-- the typing symbols of the query that hold of the results of the applications of the function
  values that a function of `apps` applies: those of the type of these results (`AppTypOk`) -/
  apptyp : Id → Id → Bool := fun _ _ => false
  /-- the typing symbols of the query, whose calls are `true` or `false` of every value
  (`TypBoolOk`) -/
  typs : Id → Bool := fun _ => false
  /-- the functions of the input whose calls are lowered to calls of a free function of the
  program of Logos that the graph answers as the function of the input (`hGF`), with the kinds of
  its parameters and of its result, integers and Booleans -/
  gfuns : Id → Option (Id × List LK × LK) := fun _ => none
  /-- whether an assumption of a proposition is lowered: where it isn't, the lowering has a converse
  under partial functions (`lowers_back`), as no quantifier is assumed that may diverge at an
  instance that the query skips -/
  propAsm : Bool := true
  /-- the lemmas of the input, functions whose bodies are propositions under assumptions, with the
  functions of the query that they are lowered to, whose bodies assume what the lemmas state and
  give `true`, and the kinds of their parameters: an assumption of a call of a lemma is lowered
  to the assumption of the call of the query (`Source.lem`) -/
  lemmas : Id → Option (Id × List LK) := fun _ => none
  /-- propositions of the input that hold in every environment: an assumption of one is lowered
  to its body, even under partial functions where assumptions of propositions are lowered
  (`Source.holds`) -/
  holdsP : Expr → Bool := fun _ => false
  /-- the typing symbols of the program of Logos of integers, with the types of the input whose
  typing at integers the graph answers them by (`hTI`) -/
  tysI : Id → Option Ty := fun _ => none
  /-- the uninterpreted functions of the input, at type arguments, whose results are refined,
  with the parameters and the result of the refinement and the refinement at these type
  arguments, which the lowering assumes of their calls -/
  urefs : List ((Id × List Ty) × List Id × Id × Expr) := []
  /-- the uninterpreted functions of `urefs` that have parameters with refinements, whose results
  are only refined where the arguments are of the types of the parameters (`RefsOk`): for each
  parameter, the typing symbol of the query that says so of its lowered argument, if its type has
  a refinement -/
  uguard : Id → List Ty → Option (List (Option Id)) := fun _ _ => none
  /-- the function of the lowered program that has no value at the arguments that a function of it
  holds of, such as the function that says where the applications of codes fail -/
  nf : Id → Option Id := fun _ => none
  /-- whether the functions of the input are total, so that no instance of a quantifier gets
  stuck -/
  total : Bool := false
  /-- the functions of `funs` whose bodies are lowered without assuming refinements of results
  of calls, which the lowering of these refinements calls -/
  rfuns : Id → Option (List Ty) → Option (Id × List LK × LK) := fun _ _ => none
  /-- the functions of the lowered program that merges of maps are lowered to calls of, which
  evaluate to the merge of their arguments (`MergeOk`), at the key kinds that their quantifiers
  range over -/
  merges : Id → LK → Bool := fun _ _ => false
  /-- the functions of the lowered program that constant maps are lowered to calls of, which
  evaluate to the constant map of their argument (`ConstOk`) -/
  consts : Id → Bool := fun _ => false
  /-- the type of the keys of the constant maps that the functions of `consts` evaluate to, where
  it is known -/
  constKey : Id → Option Ty := fun _ => none
  /-- the functions of the lowered program that operations on floating-point numbers are lowered
  to calls of, which evaluate to the operation on the floating-point numbers of the bits of
  their arguments (`FpOk`) -/
  fps : Id → Option FpFn := fun _ => none
  /-- the function of the lowered program that merges of maps of the given key and value kinds
  are lowered to calls of -/
  mergeOf : LK → LK → Option Id := fun _ _ => none
  /-- the function of the lowered program that constant maps of the given key and value types
  are lowered to calls of -/
  constOf : Ty → Ty → Option Id := fun _ _ => none
  /-- the function of the lowered program that an operation on floating-point numbers is lowered
  to calls of -/
  fpOf : FpFn → Option Id := fun _ => none
  /-- the datatypes of the input whose values the lowering keeps the equality of: those without
  an equality of their own, of fields of the kinds of `eqKind` -/
  eqSorts : Id → Bool := fun _ => false
  /-- the datatypes whose values are equal where they are lowered to the same value, of fields of
  the kinds of `eqKind` -/
  injSorts : Id → Bool := fun _ => false
  /-- the datatypes of the elements of sets, whose values may hold function values: those without an
  equality of their own, of fields of the kinds of `clK`, among them those of `eqSorts` -/
  clSorts : Id → Bool := fun _ => false
  /-- the functions of the input whose bodies are held (`Inox.Joined.heldSet`): the predicates
  of the refinements that the checks read are held with them, so that they have the same values
  in the semantics and in the evaluator of the proofs (`Inox.Joined.RefsHeld`) -/
  held : List Id := []
  /-- the fields that held expressions may select: none of the representations of quotients
  (`Inox.Joined.heldIds`) -/
  heldSel : Id → Bool := fun _ => true
  /-- whether the input has quotients, whose representations a graph reads, so that a predicate has
  the same value on the graph as in the semantics only where it is held -/
  hasQuots : Bool := false
  /-- the typing functions of the instances of datatypes of the input with refined type
  arguments that the lowering guards the quantifiers over them with: each type of the input, with
  its typing function and the datatype of Logos of its values (`Inox.Joined.typFnOk`) -/
  typFns : List (Ty × Id × Id) := []
  /-- the typing symbols over sorts that aren't datatypes, such as those of sets of quotients, that the
  lowering guards quantifiers with: each type of the input, with the kind of its values, the symbol that says
  which values of the query are ones that they are lowered to, and the sort of these -/
  typSyms : List (Ty × LK × Id × Ty) := []
  /-- the sorts of the input with an invariant, at type arguments, that the lowering guards the
  quantifiers over with the invariant, each with its invariant and the datatype of Logos of its
  values (`Inox.Joined.invSortOk`) -/
  invSorts : List (Ty × Id × Id) := []
  /-- the constructors of the values of each instance of a datatype, with the names of their fields -/
  shapes : Id → Option (List (Id × List Id)) := fun _ => none
  /-- the constants of the query that name the function values of the closures of lambdas of the
  input, with the parameters and the body of the lambda and the kind of these function values: the
  closures that call the function that applies their codes (`.fn`), or their codes (`.code`). The
  arguments of the calls of a constant are the variables of `lamArgs` -/
  lams : Id → Option (List Param × Expr × LK) := fun _ => none
  /-- the lets around the lambda of each constant of `lams` (`letsE`), the outermost first: the
  variables that it captures and that no argument of the call gives, whose values are those of
  expressions of the other variables -/
  lamDefs : Id → List (Id × Expr) := fun _ => []
  /-- further lambdas whose closures each constant of `lams` names, with that of `lams`: they have
  the same function values over the same values of the variables that they capture -/
  lamRens : Id → List (List Param × Expr) := fun _ => []
  /-- the variables that the lambda of each constant of `lams` captures and whose values its call
  takes as arguments, each with the variable of the query that gives its value, in the order of the
  arguments of the call -/
  lamArgs : Id → List (Id × Id) := fun _ => []
  /-- the kinds of the variables of `lamArgs` of each constant of `lams`, whose values its call
  takes: values without function values, passed as their lowerings, and function
  values, passed as their codes or as the closures that apply them, which the function of the
  constant decodes -/
  lamKind : Id → Id → LK := fun _ _ => .int
  /-- the names of the fields of each constructor of the lowered program that tuples may be
  lowered to (kind `tupd`) -/
  tctors : Id → Option (List Id) := fun _ => none
  /-- the types of the input whose quantifiers inside of expressions are lowered to those over a type of
  the query, with this type and the kind of the values: each value of the one is lowered to a value of
  the other, and each value of the other is what a value of the one is lowered to, where the function
  that comes with them, if any, holds of it, which then guards the body (`Inox.Lowered.QTysOk`) -/
  qtys : Ty → Option (Ty × LK × Option Id) := fun _ => none
  /-- the function that applies the codes of the function values of a type of the input over which
  the lowering quantifies by the integers: every integer stands for a function value of the type
  (`Inox.Joined.CodeOf`) -/
  qfn : Ty → Option Id := fun _ => none
  /-- whether the functions of the input are partial (`PartialFunctions`), where the instances
of its quantifiers that get stuck don't count: the lowering then keeps, of each operand that it
drops or inlines, only those that can't get stuck (`Total`), and lowers the operands of the
operations on numbers as primitive values (`opK`), so that the lowered expression gets stuck
where the input does (`lowers_stuck`) -/
  isPartial : Bool := false
  /-- The function that applies the codes of the function values of a type, for the parameters that a
  typing symbol guards. -/
  gfn : Ty → Option Id := fun _ => none
  /-- the function that applies the codes of the function values of a type without refinements, which
  the elements of sets and the keys and values of maps of the type are lowered to (`kindOfTy`) -/
  cfn : Ty → Option Id := fun _ => none
  /-- type parameters of the input itself, the types of its variables: no environment binds them,
  but in the bodies of the functions that have type parameters of the same name -/
  abs : List Id := []
  /-- whether the lowering may drop or inline operands that fail or don't terminate under partial
  functions, such as the value of a let that only a lambda reads: what it lowers an expression to
  then has the value of the expression where this has one, but may have one where it has none, so that
  no quantifiers are lowered, whose instances that fail don't count -/
  loose : Bool := false
  /-- the constructors that the lowered input may construct: those whose constructions the values of
  the kinds needn't hold (`Source.good`), as those of constructors with refined fields, aren't -/
  builds : Id → Bool := fun _ => true
  /-- the constructors whose values all satisfy the invariant of their sort -/
  invHead : Id → Bool := fun _ => false

/-- Whether the operands that the lowering drops or inlines must have values: under partial functions,
unless the signature lets them fail (`LSig.loose`). -/
def LSig.strict (S : LSig) : Bool := S.isPartial && !S.loose

theorem LSig.strict_partial {S : LSig} (h : S.strict = true) : S.isPartial = true := by
  simp only [LSig.strict, Bool.and_eq_true] at h
  exact h.1

theorem LSig.strict_of {S : LSig} (hp : S.isPartial = true) (hl : S.loose = false) :
    S.strict = true := by
  simp [LSig.strict, hp, hl]

/-- The kinds of values whose equality the lowering keeps: integers, primitive values, Booleans
and the values of the datatypes of `E`. -/
def eqKind (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .str | .bv _ _ => true
  | .data s => E s
  | _ => false

/-- The kind of the operands of the operations on numbers: any value, or under partial functions
(`LSig.isPartial`) primitive values, which are their own lowerings, so that an operation of the
input gets stuck on its operands where the lowered one does on theirs. -/
def opK (S : LSig) : LK := if S.isPartial then .prim else .any

theorem sub_opK (S : LSig) : Sub (opK S) .any = true := by
  unfold opK; split <;> rfl

/-- The kind of the operand of a sum with zero that is lowered as the operand: any value, or under
partial functions an integer, whose sum with zero has a value. -/
theorem prim_sub_opK (S : LSig) : Sub .prim (opK S) = true := by unfold opK; split <;> rfl

theorem sub_opK_of_prim (S : LSig) {k : LK} (h : Sub k .prim = true) : Sub k (opK S) = true := by
  unfold opK; split
  · exact h
  · cases k <;> simp_all [Sub]

/-- Whether `x` are the bits of a bit-vector of the width `w`. -/
def bitsOk (w x : Int) : Bool := 0 < w && 0 ≤ x && x < 2 ^ w.toNat

theorem bitsOk_spec {w x : Int} (h : bitsOk w x = true) : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  simpa [bitsOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- The signedness and the width of the bit-vectors that an expression evaluates to where it has a
value, where the kinds of its variables and its form tell them. -/
def bvTy (Γ : Id → Option (Expr × LK)) : Expr → Option (Bool × Int)
  | .Variable x => match Γ x with
    | some (_, .bv s w) => some (s, w)
    | some (_, .sbv w) => some (true, w)
    | _ => none
  | .BVLiteral s w x => if bitsOk w x then some (s, w) else none
  | .IntToBV w s _ => if 0 < w then some (s, w) else none
  | .BVNarrowingCast a v | .BVWideningCast a v =>
    if 0 < v then (bvTy Γ a).map fun (s, _) => (s, v) else none
  | .BVSignedToUnsigned a => match bvTy Γ a with
    | some (true, w) => some (false, w)
    | _ => none
  | .BVUnsignedToSigned a => match bvTy Γ a with
    | some (false, w) => some (true, w)
    | _ => none
  | .BVNot a | .UMinus a | .Division a _ | .Remainder a _ | .Modulo a _ => bvTy Γ a
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .Plus a b | .Minus a b | .Times a b | .IfExpr _ a b =>
    if bvTy Γ a = bvTy Γ b then bvTy Γ a else none
  | .Assume _ a => bvTy Γ a
  | _ => none

/-- The kind of the operand of a signed view of a bit-vector of the width `w`: any value, or,
under partial functions, an unsigned bit-vector, whose view can't get stuck, as rules that strip
the view (`toUnsigned`, `eqSigned`) drop its check. -/
def sK (S : LSig) (w : Int) : LK := if S.isPartial then .bv false w else .any

theorem sub_sK (S : LSig) (w : Int) : Sub (sK S w) .any = true := by unfold sK; split <;> rfl

def zeroK (S : LSig) : LK := if S.isPartial then .int else .any

/-- `eqKind` of the kind, or of each component of the tuple of components that it is. -/
def eqKindT (E : Id → Bool) : LK → Bool
  | .tuple ks => ks.all (eqKind E)
  | k => eqKind E k

theorem eqKindT_of {E : Id → Bool} {k : LK} (h : eqKind E k = true) : eqKindT E k = true := by
  cases k <;> simp_all [eqKindT, eqKind]

/-- The type parameters `as` as types of their own. -/
def absTys (as : List Id) : List (Id × Ty) := as.map fun a => (a, .TypeParameter a)

/-- `S` where the types of the type parameters in scope are `Θ`. -/
def LSig.at (S : LSig) (Θ : List (Id × Ty)) : LSig := { S with tenv := Θ }

/-- The application of a closure evaluates its body, where the graph doesn't answer it. -/
theorem fapplyA_unfold {A : Asm} {G : Graph} {O : Oracle}
    {P : Program} {n : Int} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars : List Binding} {vs : List Value} (h : G.app (.ClosureV ps b (.Env tys vars)) = none) :
    fapplyA A G O P n (.ClosureV ps b (.Env tys vars)) vs =
      if _h : n ≤ 0 then .OutOfFuel else
        match bind_all (param_ids ps) vs with
        | .Ok bs => fevalA A G O P (n - 1) (.Env tys (append_env bs vars)) b
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel := by
  unfold fapplyA
  split
  · next h' => rw [h] at h'; cases h'
  · rfl

/-- The graph `Gs` of the input answers the applications of closures only, and of none of the lambdas
whose applications the lowering may replace by their bodies. -/
class LSig.Applies (S : LSig) (Gs : Graph) : Prop where
  clo : ∀ v, Gs.app v ≠ none → ∃ ps b e, v = .ClosureV ps b e
  beta : ∀ ps b e, S.betas (.Lambda ps b) = true →
    Gs.app (.ClosureV ps b e) = none ∧ Gs.clo (.ClosureV ps b e) = .ClosureV ps b e

instance {S : LSig} {Gs : Graph} [h : Gs.Unfolds] : S.Applies Gs :=
  ⟨fun v hv => absurd (h.app v) hv, fun _ _ _ _ => ⟨h.app _, h.clo _⟩⟩

/-- An application that has a value has fuel, and is of a closure. -/
theorem fapply_applies (S : LSig) {Gs : Graph} [hS : S.Applies Gs] {O : Oracle} {Am : Asm}
    {Q : Program} {fuel : Int} {w : Value} {vs : List Value} {v : Value}
    (h : fapplyA Am Gs O Q fuel w vs = .Ok v) :
    0 < fuel ∧ ∃ ps b e, w = .ClosureV ps b e := by
  cases ha : Gs.app w with
  | some g =>
    refine ⟨?_, hS.clo w (by simp [ha])⟩
    unfold fapplyA at h
    simp only [ha] at h
    split at h
    · cases h
    · omega
  | none =>
    unfold fapplyA at h
    simp only [ha] at h
    split at h
    · split at h
      · cases h
      · exact ⟨by omega, _, _, _, rfl⟩
    · cases h

theorem LSig.at_at (S : LSig) (Θ Θ' : List (Id × Ty)) : (S.at Θ).at Θ' = S.at Θ' := rfl

/-- `S` in the body of a function of the type parameters `tparams`: where these have the types of
the instance `o` of the function that the lowering lowers, if it is one, and those of the input
(`LSig.abs`) are types of their own. -/
def LSig.scope (S : LSig) (o : Option (List Ty)) (tparams : List Id) : LSig :=
  S.at (match o with
    | some θ => tparams.zip θ ++ absTys S.abs
    | none => absTys (S.abs.filter fun a => !tparams.contains a))

/-- The type parameters in scope of `S` are only those of the input: a function has none of its
own. -/
def LSig.baseTy (S : LSig) : Bool :=
  S.tenv.length == S.abs.length &&
    S.tenv.all fun p => match p.2 with | .TypeParameter a => a == p.1 | _ => false

/-- `S` where the refinements of results of calls are lowered: with the functions of `rfuns`,
no refinements of results of calls assumed, no type parameters in scope, and no invariants lowered
to predicates of the query. -/
def LSig.base (S : LSig) : LSig :=
  { S with
    funs := S.rfuns, urefs := [], tenv := [], abs := [], merges := fun _ _ => false, consts := fun _ => false,
    fps := fun _ => none, mergeOf := fun _ _ => none, constOf := fun _ _ => none,
    fpOf := fun _ => none, invPred := fun _ => none }

instance {S : LSig} {Gs : Graph} [h : S.Applies Gs] : S.base.Applies Gs := ⟨h.clo, h.beta⟩

/-- `S` where the calls of the invariants of `invFn` are checked (`adtInvCallB`): with the functions
of `invFuns`, no comparisons of datatypes kept, and no
quotients, applications of function values, uninterpreted functions, functions of the graph,
refinements of results, lambdas named by constants nor typings of values. -/
def LSig.invB (S : LSig) : LSig :=
  { S with
    funs := S.invFuns,
    eqSorts := fun _ => false, clSorts := fun _ => false,
    absf := fun _ _ => none, reads := fun _ _ => none, selReads := fun _ _ => none,
    apps := fun _ => none, unints := fun _ => none, unintsT := fun _ _ => none,
    uconst := fun _ _ => none, gfuns := fun _ => none, urefs := [], invFn := fun _ => none, invSep := false, invPred := fun _ => none, loose := false,
    lams := fun _ => none, valKinds := fun _ => [],
    apptyp := fun _ _ => false, typs := fun _ => false,
    merges := fun _ _ => false, consts := fun _ => false, fps := fun _ => none,
    inl := fun _ => none, inlT := fun _ => none, abs := [], mergeOf := fun _ _ => none,
    constOf := fun _ _ => none, fpOf := fun _ => none, lemmas := fun _ => none,
    holdsP := fun _ => false, qtys := fun _ => none }

instance {S : LSig} {Gs : Graph} [h : S.Applies Gs] : S.invB.Applies Gs := ⟨h.clo, h.beta⟩

/-- The graph `Gs` of the input answers the selections of the fields of quotients only, which the
lowering lowers as reads. -/
class LSig.Selects (S : LSig) (Gs : Graph) : Prop where
  none : ∀ f, S.quotf f = false → Gs.sel f = none
  /-- the selections that the graph answers don't run out of fuel -/
  fuel : ∀ f g v, Gs.sel f = some g → g v ≠ .OutOfFuel

instance {S : LSig} {Gs : Graph} [h : Gs.Reads] : S.Selects Gs :=
  ⟨fun f _ => h.sel f, fun f _ _ hg => by rw [h.sel] at hg; cases hg⟩

instance {S : LSig} {Gs : Graph} [h : S.Selects Gs] : S.base.Selects Gs := ⟨h.none, h.fuel⟩

instance {S : LSig} {Gs : Graph} [h : S.Selects Gs] : S.invB.Selects Gs := ⟨h.none, h.fuel⟩

instance {S : LSig} {Θ : List (Id × Ty)} {Gs : Graph} [h : S.Selects Gs] : (S.at Θ).Selects Gs :=
  ⟨h.none, h.fuel⟩

/-- The calls of the typing symbols `ts` of the parameters at the lowered arguments `es`. -/
def guardCalls (ts : List (Option Id)) (es : List Expr) : List Expr :=
  match ts, es with
  | some t :: ts, e :: es => .FunctionInvocation t [] [e] :: guardCalls ts es
  | none :: ts, _ :: es => guardCalls ts es
  | _, _ => []

/-- The conjunction of `es`, which is the one expression of `es` if there is one. -/
def andE : List Expr → Expr
  | [e] => e
  | es => .And es

/-- The assumption `p` on the call of an uninterpreted function: `p` itself where the parameters have
no refinements (`g` is `none`), and otherwise that `p` holds where the typing symbols of the
parameters hold of the lowered arguments `es`. -/
def guardedRef (g : Option (List (Option Id))) (es : List Expr) (p : Expr) : Expr :=
  match g with
  | none => p
  | some ts => .Implies (andE (guardCalls ts es)) p

/-- `guardedRef` of an assumption `p` that is a proposition. -/
def guardedProp (g : Option (List (Option Id))) (es : List Expr) (p : Expr) : Expr :=
  match g with
  | none => p
  | some ts => .PropImplies (andE (guardCalls ts es)) p

/-- The arguments `es` that the calls of the typing symbols `ts` pass over before the last of
them, with their lowerings `es'`. -/
def guardFree : List (Option Id) → List Expr → List Expr → List (Expr × Expr)
  | some _ :: ts, _ :: es, _ :: es' => guardFree ts es es'
  | none :: ts, e :: es, e' :: es' =>
    if ts.any (·.isSome) then (e, e') :: guardFree ts es es' else []
  | _, _, _ => []

/-- The types that are the same in all type environments: the integers and the Booleans. -/
def atomTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

mutual
/-- A type at the instance `Θ` of the type parameters. The predicates of refinements and the
components of dependent types are left as they are. -/
def tyAt (Θ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (Θ.lookup a).getD (.TypeParameter a)
  | .TupleType ts => .TupleType (tysAt Θ ts)
  | .SetType u => .SetType (tyAt Θ u)
  | .BagType u => .BagType (tyAt Θ u)
  | .MapType u w => .MapType (tyAt Θ u) (tyAt Θ w)
  | .FunctionType ts u => .FunctionType (tysAt Θ ts) (tyAt Θ u)
  | .ADTType s ts => .ADTType s (tysAt Θ ts)
  | T => T
/-- `tyAt` of each type. -/
def tysAt (Θ : List (Id × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => tyAt Θ t :: tysAt Θ ts
end

theorem tysAt_eq_map (Θ : List (Id × Ty)) : ∀ ts : List Ty, tysAt Θ ts = ts.map (tyAt Θ)
  | [] => rfl
  | t :: ts => by simp only [tysAt, List.map_cons, tysAt_eq_map Θ ts]

mutual
/-- The type parameters of `T` where `tyAt Θ` replaces them have types in `Θ`, and the types that
`tyAt` leaves as they are are closed: `T` resolves to `tyAt Θ T` where the type parameters have the
types `Θ` (`resolve_tyAt`), also where these types have type parameters, such as the type
parameters of the input that no type environment binds. -/
def boundTy (Θ : List (Id × Ty)) : Ty → Bool
  | .TypeParameter a => (Θ.lookup a).isSome
  | .TupleType ts => boundTys Θ ts
  | .SetType u | .BagType u => boundTy Θ u
  | .MapType u w => boundTy Θ u && boundTy Θ w
  | .FunctionType ts u => boundTys Θ ts && boundTy Θ u
  | .ADTType _ ts => boundTys Θ ts
  | T => closedTy T
/-- `boundTy` of each type. -/
def boundTys (Θ : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => boundTy Θ t && boundTys Θ ts
end

mutual
/-- A type that is closed at the instance `Θ` has its type parameters in `Θ`. -/
theorem boundTy_of_closed (Θ : List (Id × Ty)) : ∀ {t : Ty}, closedTy (tyAt Θ t) = true →
    boundTy Θ t = true
  | .TypeParameter a, h => by
    simp only [tyAt] at h
    cases hl : Θ.lookup a with
    | none => simp [hl, closedTy] at h
    | some _ => simp [boundTy, hl]
  | .TupleType ts, h => by
    simp only [tyAt, closedTy] at h; simp only [boundTy]; exact boundTys_of_closed Θ h
  | .SetType u, h | .BagType u, h => by
    simp only [tyAt, closedTy] at h; simp only [boundTy]; exact boundTy_of_closed Θ h
  | .MapType u w, h => by
    simp only [tyAt, closedTy, Bool.and_eq_true] at h
    simp only [boundTy, boundTy_of_closed Θ h.1, boundTy_of_closed Θ h.2, Bool.and_self]
  | .FunctionType ts u, h => by
    simp only [tyAt, closedTy, Bool.and_eq_true] at h
    simp only [boundTy, boundTys_of_closed Θ h.1, boundTy_of_closed Θ h.2, Bool.and_self]
  | .ADTType _ ts, h => by
    simp only [tyAt, closedTy] at h; simp only [boundTy]; exact boundTys_of_closed Θ h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp only [tyAt] at h; simpa only [boundTy] using h
theorem boundTys_of_closed (Θ : List (Id × Ty)) : ∀ {ts : List Ty},
    closedTys (tysAt Θ ts) = true → boundTys Θ ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysAt, closedTys, Bool.and_eq_true] at h
    simp only [boundTys, boundTy_of_closed Θ h.1, boundTys_of_closed Θ h.2, Bool.and_self]
end

/-- Type arguments that are closed at the instance `Θ` have their type parameters in `Θ`. -/
theorem boundTys_of_closed_map {Θ : List (Id × Ty)} {tps : List Ty}
    (h : closedTys (tps.map (tyAt Θ)) = true) : boundTys Θ tps = true := by
  rw [← tysAt_eq_map] at h
  exact boundTys_of_closed Θ h

mutual
@[simp] theorem tyAt_nil : ∀ T : Ty, tyAt [] T = T
  | .TypeParameter _ => rfl
  | .TupleType ts => by simp only [tyAt, tysAt_nil ts]
  | .SetType u => by simp only [tyAt, tyAt_nil u]
  | .BagType u => by simp only [tyAt, tyAt_nil u]
  | .MapType u w => by simp only [tyAt, tyAt_nil u, tyAt_nil w]
  | .FunctionType ts u => by simp only [tyAt, tysAt_nil ts, tyAt_nil u]
  | .ADTType _ ts => by simp only [tyAt, tysAt_nil ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .RefinementType _ _ _
  | .PiType _ _ | .SigmaType _ _ => rfl
theorem tysAt_nil : ∀ ts : List Ty, tysAt [] ts = ts
  | [] => rfl
  | t :: ts => by simp only [tysAt, tyAt_nil t, tysAt_nil ts]
end

/-- The type arguments `tps` are the types `θ` where the type parameters, all of those that they
mention, have the types `Θ`. -/
def TysAt (Θ : List (Id × Ty)) (tps θ : List Ty) : Prop :=
  tps.map (tyAt Θ) = θ ∧ boundTys Θ tps = true

/-- The type parameters have the types `Θ` in the type environment of `env`. -/
def TyOk (O : Oracle) (Θ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ a u, Θ.lookup a = some u → O.resolve (env_types env) (.TypeParameter a) = u

theorem tyOk_nil (O : Oracle) (env : Env) : TyOk O [] env := fun _ _ h => by simp at h

/-- The types `Θ` of type parameters are these type parameters: those of the input, which no type
environment of its constraints binds. -/
def FreeTs (Θ : List (Id × Ty)) : Prop := ∀ a u, Θ.lookup a = some u → u = .TypeParameter a

theorem freeTs_nil : FreeTs [] := fun _ _ h => by simp at h

/-- Type parameters mapped to themselves. -/
theorem freeTs_ids : ∀ (l : List Id), FreeTs (l.map fun a => (a, Ty.TypeParameter a))
  | [], _, _, h => by simp at h
  | x :: l, a, u, h => by
    by_cases hx : a = x
    · subst hx; simp at h; exact h.symm
    · have hb : (a == x) = false := by simpa using hx
      simp only [List.map_cons, List.lookup, hb] at h
      exact freeTs_ids l a u h

mutual
/-- At types of type parameters that are these type parameters, a type is itself. -/
theorem tyAt_free {Θ : List (Id × Ty)} (hΘ : FreeTs Θ) : ∀ T : Ty, tyAt Θ T = T
  | .TypeParameter a => by
    simp only [tyAt]
    cases hl : Θ.lookup a with
    | none => rfl
    | some u => simp only [Option.getD_some]; exact hΘ a u hl
  | .TupleType ts => by simp only [tyAt, tysAt_free hΘ ts]
  | .SetType u => by simp only [tyAt, tyAt_free hΘ u]
  | .BagType u => by simp only [tyAt, tyAt_free hΘ u]
  | .MapType u w => by simp only [tyAt, tyAt_free hΘ u, tyAt_free hΘ w]
  | .FunctionType ts u => by simp only [tyAt, tysAt_free hΘ ts, tyAt_free hΘ u]
  | .ADTType _ ts => by simp only [tyAt, tysAt_free hΘ ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .RefinementType _ _ _
  | .PiType _ _ | .SigmaType _ _ => rfl
theorem tysAt_free {Θ : List (Id × Ty)} (hΘ : FreeTs Θ) : ∀ ts : List Ty, tysAt Θ ts = ts
  | [] => rfl
  | t :: ts => by simp only [tysAt, tyAt_free hΘ t, tysAt_free hΘ ts]
end

/-- Type parameters that are their own types, in an environment without types. -/
theorem tyOk_free {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} (hΘ : FreeTs Θ) {env : Env}
    (he : env_types env = []) : TyOk O Θ env := fun a u hu => by
  rw [hΘ a u hu, he, hO.resolve]; simp [lookup_type]

theorem tyOk_types {O : Oracle} {Θ : List (Id × Ty)} {env env' : Env} (h : TyOk O Θ env)
    (he : env_types env' = env_types env) : TyOk O Θ env' := fun a u hu => by
  rw [he]; exact h a u hu

mutual
/-- A type at the instance `Θ` of the type parameters, to which it resolves where it is closed
there. -/
theorem resolve_tyAt {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) : ∀ {t : Ty}, boundTy Θ t = true →
      O.resolve (env_types env) t = tyAt Θ t
  | .TypeParameter a, h => by
    simp only [tyAt, boundTy] at h ⊢
    cases hl : Θ.lookup a with
    | none => simp [hl] at h
    | some u => simp only [Option.getD_some]; exact hT a u hl
  | .TupleType ts, h => by
    simp only [tyAt, boundTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_tysAt hO hT h]
  | .SetType u, h => by
    simp only [tyAt, boundTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_tyAt hO hT h]
  | .BagType u, h => by
    simp only [tyAt, boundTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_tyAt hO hT h]
  | .MapType u w, h => by
    simp only [tyAt, boundTy, Bool.and_eq_true] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_tyAt hO hT h.1, resolve_tyAt hO hT h.2]
  | .FunctionType ts u, h => by
    simp only [tyAt, boundTy, Bool.and_eq_true] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_tysAt hO hT h.1, resolve_tyAt hO hT h.2]
  | .ADTType s ts, h => by
    simp only [tyAt, boundTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_tysAt hO hT h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp only [tyAt, boundTy] at h ⊢; exact resolve_closed hO _ h
theorem resolve_tysAt {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) : ∀ {ts : List Ty}, boundTys Θ ts = true →
      O.resolve_all (env_types env) ts = tysAt Θ ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    simp only [tysAt, boundTys, Bool.and_eq_true] at h ⊢
    rw [hO.resolve_all]
    show O.resolve _ t :: O.resolve_all _ ts = _
    rw [resolve_tyAt hO hT h.1, resolve_tysAt hO hT h.2]
end

/-- `StoredAt` of the type `T` where the type parameters have the types `Θ`, as a check: also where
these are type parameters of the input, which no type environment binds. -/
def storedAtB (Θ : List (Id × Ty)) (A : Option Ty) (T : Ty) : Bool :=
  A.isNone || optTyEq (closedErase (instTy Θ T)) A ||
    boundTy Θ T && optTyEq (some (erase (tyAt Θ T))) A

theorem storedAt_resolve {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)}
    {tenv : List TypeBinding}
    (hT : ∀ a u, Θ.lookup a = some u → O.resolve tenv (.TypeParameter a) = u) {A : Option Ty}
    {T : Ty} (h : storedAtB Θ A T = true) : StoredAt A (O.resolve tenv T) := by
  intro U hU
  subst hU
  simp only [storedAtB, Option.isNone_some, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hb, h⟩
  · have h := optTyEq_eq h
    unfold closedErase at h
    split at h
    · next hc => rw [resolve_instTy hO hT hc]; exact Option.some.inj h
    · cases h
  · rw [show O.resolve tenv T = tyAt Θ T from resolve_tyAt hO (env := .Env tenv []) hT hb]
    exact Option.some.inj (optTyEq_eq h)

theorem lookup_tenv_mem {α : Type} {l : List (Id × α)} {a : Id} {u : α} (h : l.lookup a = some u) :
    (a, u) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨y, w⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · next hy => cases h; rw [beq_iff_eq.mp hy]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_absTys {as : List Id} {a : Id} {u : Ty} (h : (absTys as).lookup a = some u) :
    u = .TypeParameter a ∧ a ∈ as := by
  have hm := lookup_tenv_mem h
  simp only [absTys, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨_, hm, rfl, rfl⟩ := hm
  exact ⟨rfl, hm⟩

/-- The type parameters in scope of `S`, those of the input at most, have their types in the
environments that bind no types. -/
def TyOk0 (O : Oracle) (S : LSig) : Prop := ∀ env, env_types env = [] → TyOk O S.tenv env

theorem baseTy_lookup {S : LSig} (h : S.baseTy = true) {a : Id} {u : Ty}
    (hu : S.tenv.lookup a = some u) : u = .TypeParameter a := by
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (lookup_tenv_mem hu)
  split at this
  · next b hb =>
    obtain rfl : b = a := beq_iff_eq.mp this
    exact hb
  · cases this

/-- Only those are in scope in the body of a function that has no type parameters of its own. -/
theorem baseTy_scope {S : LSig} {tparams : List Id} {θ : List Ty}
    (h : (S.scope (some θ) tparams).baseTy = true) : tparams.zip θ = [] := by
  have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  simp only [LSig.scope, LSig.at, absTys, List.length_append, List.length_map] at h1
  exact List.length_eq_zero_iff.mp (by omega)

theorem tyOk0_nil {O : Oracle} {S : LSig} (h : S.tenv = []) : TyOk0 O S := fun env _ => by
  rw [h]; exact tyOk_nil O env

theorem lookup_bind_types {tparams : List Id} {a : Id} (ha : a ∉ tparams) (tenv : List TypeBinding) :
    ∀ tps : List Ty, lookup_type (bind_types tparams tps tenv) a = none := by
  induction tparams with
  | nil => intro tps; simp [bind_types, lookup_type]
  | cons b as ih =>
    intro tps
    simp only [List.mem_cons, not_or] at ha
    cases tps with
    | nil => simp [bind_types, lookup_type]
    | cons t ts => simp only [bind_types, lookup_type, dite_eq_right ha.1, ih ha.2]

theorem lookup_bind_zip (a : Id) (tenv : List TypeBinding) : ∀ {tparams : List Id} {tps θ : List Ty},
    tps.length = θ.length → (tparams.zip θ).lookup a = none →
      lookup_type (bind_types tparams tps tenv) a = none
  | [], _, _, _, _ => by simp [bind_types, lookup_type]
  | _ :: _, [], _, _, _ => by simp [bind_types, lookup_type]
  | _ :: _, _ :: _, [], hl, _ => by simp at hl
  | b :: _, _ :: tps, _ :: θ, hl, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h
    · next hb =>
      have hb : a ≠ b := by simpa using hb
      simp only [bind_types, lookup_type, dite_eq_right hb]
      exact lookup_bind_zip a tenv (by simpa using hl) h

/-- A type parameter that an environment doesn't bind is a type of its own there. -/
theorem resolve_unbound {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {a : Id}
    (h : lookup_type tenv a = none) : O.resolve tenv (.TypeParameter a) = .TypeParameter a := by
  rw [hO.resolve]; simp [h]

/-- The type parameters of the input are types of their own where no type is bound. -/
theorem tyOk0_base {O : Oracle} (hO : O.Sound) {S : LSig} (h : S.baseTy = true) : TyOk0 O S :=
  fun env he a u hu => by
    obtain rfl := baseTy_lookup h hu
    exact resolve_unbound hO (by rw [he]; simp [lookup_type])

/-- The type parameters of the input are types of their own where no type is bound. -/
theorem tyOk_abs {O : Oracle} (hO : O.Sound) (as : List Id) {env : Env} (he : env_types env = []) :
    TyOk O (absTys as) env := fun a u h => by
  obtain ⟨rfl, -⟩ := lookup_absTys h
  exact resolve_unbound hO (by rw [he]; simp [lookup_type])

/-- Type arguments at the instance `Θ` of the type parameters, which resolve to it where their
type parameters have types in `Θ`. -/
theorem resolve_all_tyAt {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) {tps : List Ty} (h : boundTys Θ tps = true) :
    O.resolve_all (env_types env) tps = tps.map (tyAt Θ) := by
  rw [← tysAt_eq_map]
  exact resolve_tysAt hO hT h

/-- Type arguments of their types resolve to them. -/
theorem tysAt_resolve {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) {tps θ : List Ty} (h : TysAt Θ tps θ) :
    O.resolve_all (env_types env) tps = θ := by
  obtain ⟨rfl, hc⟩ := h
  exact resolve_all_tyAt hO hT hc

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

theorem canonD_prim_inj {v w : Value} (hw : IsPrim w = true) (h : canonD v = canonD w) : v = w := by
  cases w <;> simp [IsPrim] at hw <;> cases v <;> simp_all [canonD]

/-- What the codes of function values stand for: the class of the function values of each
code; and how the lowering reads quotients, by default none. -/
structure Codes where
  code : Int → Option (Value → Prop)
  /-- the fields that the lowering reads of a value of a constructor at type arguments: of a value
  of a quotient, the chosen representative of its class, and otherwise its own -/
  rep : Id → List Ty → List Value → List Value := fun _ _ vs => vs

/-- The lowering reads values as they are: that of a program without quotients. -/
def Codes.Plain (C : Codes) : Prop := C.rep = fun _ _ vs => vs

instance : CoeFun Codes fun _ => Int → Option (Value → Prop) := ⟨Codes.code⟩

theorem finTag_of_countless {T : Ty} (h : countless T = true) : finTag T = false := by
  cases T <;> first | rfl | simp [countless] at h

/-- What the lowering makes of the constructors of the input: the constructor that each is lowered
to at its type arguments, and the instance of its datatype there with the kinds of its fields. -/
structure CMap where
  name : Id → List Ty → Option Id
  kinds : Id → List Ty → Option (Id × List LK)
  /-- the constructors of the lowered program whose fields are of kinds in that of any value -/
  anyF : Id → Bool := fun _ => true
  /-- what the lowering makes of the types of keys: the type `A'` of the keys of a lowered map
  whose keys are stored at the type `T` of the input. By default, a type that the lowered program
  counts as infinite (`countless`) where the input does, which is all that the comparisons of the
  maps need while maps over finite types of keys are refused there. A type of keys that the two
  programs count alike would serve these comparisons too, also over finite keys. -/
  keyTy : Ty → Ty → Prop := fun T A' => countless T = true → countless (erase A') = true
  /-- the stored types of keys that are not `countless` don't constrain the lowered ones -/
  fin_keyTy : ∀ T A', countless T = false → keyTy T A' := by
    intro _ _ h h'; rw [h] at h'; cases h'
  /-- a lowered type of keys that is itself `countless` is one of every stored type of keys -/
  countless_keyTy : ∀ T A', countless (erase A') = true → keyTy T A' := by
    intro _ _ h _; exact h

instance : CoeFun CMap fun _ => Id → List Ty → Option Id := ⟨CMap.name⟩

/-- The lowered map of keys of the type `A'` has keys of the type that `K` lowers the stored type
`A` of the keys of its kind to, where that is known. -/
def CMap.KeyTag (K : CMap) (A : Option Ty) (A' : Ty) : Prop := ∀ T, A = some T → K.keyTy T A'

theorem CMap.keyTag_none (K : CMap) (A' : Ty) : K.KeyTag none A' := fun _ h => by cases h

theorem CMap.keyTag_countless (K : CMap) (A : Option Ty) {A' : Ty} (h : countless (erase A') = true) :
    K.KeyTag A A' := fun T _ => K.countless_keyTy T A' h

/-- A lowered map whose keys are of the type of the keys of the input map is of its kind of keys
wherever the input map is: its keys are `countless` where the stored ones are. -/
theorem CMap.keyTag_stored (K : CMap) {A : Option Ty} {A' : Ty} (h : StoredAt A A') :
    K.KeyTag A A' := fun T hT => by
  have := h T hT; subst this
  cases hc : countless (erase A')
  · exact K.fin_keyTy _ _ hc
  · exact K.countless_keyTy _ _ hc

/-- The kind of keys of a known stored type is in that of the same or of an unknown one. -/
theorem CMap.keyTag_sub {K : CMap} {A A' : Option Ty} {X : Ty}
    (hs : optTyEq A A' = true ∨ A' = none) (h : K.KeyTag A X) : K.KeyTag A' X := by
  rcases hs with hs | rfl
  · rw [← optTyEq_eq hs]; exact h
  · exact K.keyTag_none X

/-- The lowered program `P` counts as infinite the lowered keys of each `countless` stored type of keys
(`keysInf`), as the comparisons of maps need. -/
def CMap.KeysInfIn (K : CMap) (P : Program) : Prop :=
  ∀ T A', K.keyTy T A' → countless T = true → keysInf P A' = true

/-- Where the lowered keys of `countless` stored keys are `countless`, every program counts them as
infinite. -/
theorem CMap.keysInfIn_of {K : CMap}
    (h : ∀ T A', K.keyTy T A' → countless T = true → countless (erase A') = true) (P : Program) :
    K.KeysInfIn P :=
  fun T A' hk hc => keysInf_of_erase rfl (h T A' hk hc)

/-- The lowered program counts the keys of a lowered map as infinite where the input counts those of
its kind as `countless`. -/
theorem CMap.keyTag_keysInf {K : CMap} {P : Program} {A : Option Ty} {A' : Ty} (h : K.KeyTag A A')
    (hA : A.any countless = true) (hP : K.KeysInfIn P) : keysInf P A' = true := by
  obtain ⟨T, hT, hc⟩ := (Option.any_eq_true _ _).mp hA
  exact hP T A' (h T hT) hc

/-- The lowered keys of maps of the lowering `S`: where the stored keys are of a `countless` type, of a
type that counts as infinite where the datatypes that wrap the integers of type parameters
(`LSig.wrapSort`) do. -/
def LSig.KeyTy (S : LSig) (T A' : Ty) : Prop :=
  countless T = true → countlessW S.wrapSort (erase A') = true

/-- The constructors of `S`. -/
abbrev LSig.cmap (S : LSig) : CMap :=
  { name := S.ctors, kinds := S.kinds, anyF := S.anyCtors, keyTy := S.KeyTy,
    fin_keyTy := fun _ _ h h' => by rw [h] at h'; cases h'
    countless_keyTy := fun _ _ h _ => countlessW_of _ _ h }

/-- The lowered program counts the lowered keys of the lowering `S` as infinite where the
datatypes that wrap the integers of type parameters have no count. -/
theorem LSig.keysInfIn_cmap {S : LSig} {P : Program}
    (h : ∀ s', S.wrapSort s' = true → NoCount P (.ADTType s' [])) :
    S.cmap.KeysInfIn P := fun _ _ hk hc => (noCount_countlessW h (hk hc)).keysInf

/-- The check of `LSig.KeyTy` at a stored type `A` of keys, where it is known: the stored keys are
of no `countless` type, or the lowered ones are of a type that is `countless` with the datatypes of
`wrapSort`. -/
def LSig.keyTyB (S : LSig) (A : Option Ty) (A' : Ty) : Bool :=
  A.all (fun T => !countless T) || countlessW S.wrapSort (erase A')

theorem LSig.keyTag_of_keyTyB {S : LSig} {A : Option Ty} {A' : Ty} (h : S.keyTyB A A' = true) :
    S.cmap.KeyTag A A' := fun T hT hc => by
  subst hT
  simp only [LSig.keyTyB, Option.all_some, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  rcases h with h | h
  · rw [hc] at h; cases h
  · exact h

mutual
/-- The value `v` of the input is the value `v'` of the lowered program up to the names of
the constructors, which are those that `K` gives them at their type arguments, whatever their
kinds, and for the values of quotients, which are lowered as the representatives of their classes
that `C` chooses. -/
inductive VR (K : CMap) (C : Codes) : Value → Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : VR K C v v
  | adt {c c' : Id} {tps tps' : List Ty} {vs vs' : List Value} (h : K c tps = some c')
      (hs : VRs K C (C.rep c tps vs) vs') : VR K C (.ADTV c tps vs) (.ADTV c' tps' vs')
  | tuple {vs vs' : List Value} (hs : VRs K C vs vs') : VR K C (.TupleV vs) (.TupleV vs')
  | code {ps : List Param} {body : Expr} {env : Env} {j : Int} {B : Value → Prop}
      (h : C j = some B) (hb : B (.ClosureV ps body env)) :
      VR K C (.ClosureV ps body env) (.IntV j)
  /-- Propositions, which only their truth reads. -/
  | prop (p p' : Expr) (env env' : Env) : VR K C (.PropV p env) (.PropV p' env')
inductive VRs (K : CMap) (C : Codes) : List Value → List Value → Prop where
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

theorem vr_prim {K : CMap} {C : Codes} {v v' : Value} (h : VR K C v v') (hp : IsPrim v = true) :
    v' = v := by
  cases h <;> first | rfl | simp [IsPrim] at hp

/-- The codes that the function values passed to each dispatcher may have, each code for the function
value that it stands for there (`ct`). `wk` gives the
types that the variables of the query that witness function values are coded at. An integer that is
the code of no function value stands for the default one at the types of `df`. -/
structure DCodes where
  ct : Id → Int → Value → Bool
  wk : List (Id × Ty)
  df : Ty → Prop := fun _ => True

/-- No check of the codes. -/
def DCodes.all : DCodes := { ct := fun _ _ _ => true, wk := [] }

/-- The codes `C` of the dispatcher `h`, for the function values that `CT` accepts them for: those
that the function values passed where `h` applies them may have. -/
def codesAt (CT : DCodes) (h : Id) (C : Codes) : Codes :=
  { C with code := fun j => (C j).map fun B v => B v ∧ CT.ct h j v = true }

/-- The codes `C1` are among the codes `C2`: a code of `C1` stands for the function values that it
does in `C2`, or for fewer; and both read quotients alike. -/
structure CodesLe (C1 C2 : Codes) : Prop where
  le : ∀ j B v, C1 j = some B → B v → ∃ B', C2 j = some B' ∧ B' v
  rep : C2.rep = C1.rep

theorem codesLe_refl (C : Codes) : CodesLe C C := ⟨fun _ B _ h hb => ⟨B, h, hb⟩, rfl⟩

/-- A first-order value: no closure, and no bag nor proposition, whose comparison the lowering
doesn't keep. -/
inductive FoV : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : FoV v
  | tuple {vs : List Value} (h : ∀ x ∈ vs, FoV x) : FoV (.TupleV vs)
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, FoV x) : FoV (.ADTV c tps vs)
  | set {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, FoV x) : FoV (.SetV A xs)
  | map {A B : Ty} {es : List MapEntry} {d : Value} (hd : FoV d)
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV b) : FoV (.MapV A B es d)

/-- The entries `xs` with the default `d` have the lookups of `xs'` with the default `d'`, where
keys are related by `Rk` and values by `Rw`: each key of `xs` that finds another value than the
default, and each key of `xs'`, is related to one that finds a related value in the other, and the
values of `xs'`, also those that no lookup finds, are what others are related to. -/
def LookRel (Rk Rw : Value → Value → Prop) (xs : List MapEntry) (d : Value) (xs' : List MapEntry)
    (d' : Value) : Prop :=
  Rw d d' ∧ (∀ a ∈ entryKeys xs, canonD (mget xs d a) ≠ canonD d →
    ∃ a', Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')) ∧
  (∀ a' ∈ entryKeys xs', ∃ a, FoV a ∧ Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')) ∧
  ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → ∃ b, Rw b b'

/-- The entries `xs` with the default `d` have the lookups of the table `xs'` with the default `d'`,
over the keys `L` of a finite type, where keys are related by `Rk` and values by `Rw`: each key of
`L` is related to a key that finds a related value in `xs`, each key of `xs` that finds another
value than the default is related to one of `L` that finds a related value in `xs'`, the keys of `xs'` are
among `L` or the keys `X` that no key is lowered to, whose lookups no lookup of the map reads, and the
defaults are related, as are the values of the entries of `xs'` to some values, as those of
`LookRel`. -/
def TabRel (Rk Rw : Value → Value → Prop) (L X : List Value) (xs : List MapEntry) (d : Value)
    (xs' : List MapEntry) (d' : Value) : Prop :=
  (∀ a' ∈ L, ∃ a, FoV a ∧ Rk a a' ∧ Rw (mget xs d a) (mgetK xs' d' a')) ∧
  (∀ a ∈ entryKeys xs, canonD (mget xs d a) ≠ canonD d →
    ∃ a' ∈ L, Rk a a' ∧ Rw (mget xs d a) (mgetK xs' d' a')) ∧
  (∀ a' ∈ entryKeys xs', a' ∈ L ∨ a' ∈ X) ∧ (∃ u, Rw u d') ∧ ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → ∃ b, Rw b b'

/-- The patterns of `fpTabBits e s c` are those of `e + s` bits that are canonical or not as `c`
says. -/
theorem mem_fpTabBits {e s x : Int} {c : Bool} :
    x ∈ fpTabBits e s c ↔ (0 ≤ x ∧ x < 2 ^ (e + s).toNat) ∧ (fp_canonical e s x = x ↔ c = true) := by
  unfold fpTabBits
  simp only [List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    refine ⟨⟨by simp only [Int.ofNat_eq_natCast]; omega, by simp only [Int.ofNat_eq_natCast]; exact_mod_cast hi⟩, ?_⟩
    cases c <;> simpa using h
  · rintro ⟨⟨h0, h1⟩, h⟩
    have : (x.toNat : Int) < ((2 ^ (e + s).toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg h0]; exact_mod_cast h1
    refine ⟨⟨x.toNat, by exact_mod_cast this, by simp [Int.toNat_of_nonneg h0]⟩, ?_⟩
    cases c <;> simpa using h

/-- The bit-vectors of the bits of floating-point numbers are the keys of their tables and the
patterns that no number is lowered to. -/
theorem mem_tagKeys_fp {e s : Int} {a : Value} :
    a ∈ tagKeys (.BVType false (e + s)) ↔ a ∈ (LK.fp e s).tabKeys ∨ a ∈ (LK.fp e s).tabExtra := by
  simp only [tagKeys, LK.tabKeys, LK.tabExtra, List.mem_map, List.mem_range, mem_fpTabBits]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hb : 0 ≤ Int.ofNat i ∧ Int.ofNat i < 2 ^ (e + s).toNat :=
      ⟨by simp only [Int.ofNat_eq_natCast]; omega, by simp only [Int.ofNat_eq_natCast]; exact_mod_cast hi⟩
    by_cases hc : fp_canonical e s (Int.ofNat i) = Int.ofNat i
    · exact .inl ⟨_, ⟨hb, by simp only [Int.ofNat_eq_natCast] at hc ⊢; simp [hc]⟩, rfl⟩
    · exact .inr ⟨_, ⟨hb, by simp only [Int.ofNat_eq_natCast] at hc ⊢; simp [hc]⟩, rfl⟩
  · rintro (⟨x, ⟨⟨h0, h1⟩, -⟩, rfl⟩ | ⟨x, ⟨⟨h0, h1⟩, -⟩, rfl⟩) <;>
    · have : (x.toNat : Int) < ((2 ^ (e + s).toNat : Nat) : Int) := by
        rw [Int.toNat_of_nonneg h0]; exact_mod_cast h1
      exact ⟨x.toNat, by exact_mod_cast this, by simp [Int.toNat_of_nonneg h0]⟩

theorem tagKeys_prim {T : Ty} {a : Value} (h : a ∈ tagKeys T) : IsPrim a = true := by
  cases T <;> simp [tagKeys, KeyCount.fpKeys] at h
  all_goals first | (rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl) | (obtain ⟨_, -, rfl⟩ := h; rfl)

/-- At keys that are primitive values, such as those of the types of tables, the lookups of
`TabRel` are those of `mget`. -/
theorem tabRel_iff {Rk Rw : Value → Value → Prop} {L X : List Value} (hL : ∀ a ∈ L, IsPrim a = true)
    {xs xs' : List MapEntry} {d d' : Value} :
    TabRel Rk Rw L X xs d xs' d' ↔
      (∀ a' ∈ L, ∃ a, FoV a ∧ Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')) ∧
      (∀ a ∈ entryKeys xs, canonD (mget xs d a) ≠ canonD d →
        ∃ a' ∈ L, Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')) ∧
      (∀ a' ∈ entryKeys xs', a' ∈ L ∨ a' ∈ X) ∧ (∃ u, Rw u d') ∧
        ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → ∃ b, Rw b b' := by
  unfold TabRel
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun a' ha => by rw [← mgetK_prim (hL a' ha)]; exact h1 a' ha,
      fun a ha hn => let ⟨a', hm, r1, r2⟩ := h2 a ha hn
        ⟨a', hm, r1, by rw [← mgetK_prim (hL a' hm)]; exact r2⟩, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun a' ha => by rw [mgetK_prim (hL a' ha)]; exact h1 a' ha,
      fun a ha hn => let ⟨a', hm, r1, r2⟩ := h2 a ha hn
        ⟨a', hm, r1, by rw [mgetK_prim (hL a' hm)]; exact r2⟩, h3⟩

theorem tabAt_prim {A : Option Ty} {k : LK} {L : List Value} (h : tabAt A k = some L) {a : Value}
    (ha : a ∈ L) : IsPrim a = true := by
  simp only [tabAt] at h
  split at h
  · cases h; cases k <;> simp only [LK.tabKeys] at ha <;> first | exact tagKeys_prim ha |
      (simp only [List.mem_map] at ha; obtain ⟨_, -, rfl⟩ := ha; rfl) | cases ha
  · cases h

theorem finTag_erase_of_countless : ∀ {T : Ty}, countless T = true → finTag (erase T) = false
  | .RefinementType _ b _, h => by
    simp only [countless] at h; simp only [erase]; exact finTag_erase_of_countless h
  | .BooleanType, h | .BVType _ _, h | .CharType, h | .RoundingModeType, h | .FPType _ _, h => by
    simp [countless] at h
  | .IntegerType, _ | .UnitType, _ | .RealType, _ | .StringType, _
  | .TypeParameter _, _ | .SetType _, _ | .BagType _, _
  | .MapType _ _, _ | .FunctionType _ _, _ | .TupleType _, _ | .ADTType _ _, _ | .SigmaType _ _, _
  | .PiType _ _, _ => by simp [erase, finTag]

/-- Maps whose stored keys are of a `countless` type are not tables. -/
theorem tabAt_countless {A : Option Ty} (h : A.any countless = true) (k : LK) : tabAt A k = none := by
  obtain ⟨T, rfl, hc⟩ := (Option.any_eq_true _ _).mp h
  simp [tabAt, tabAtB, finTag_erase_of_countless hc]

/-- Kinds of maps in one another are tables over the same keys or neither are. -/
theorem tabAt_sub {A A' : Option Ty} {k k' : LK} (hs : Sub k k' = true)
    (ht : tabAtB A k = tabAtB A' k') : tabAt A k = tabAt A' k' := by
  unfold tabAt
  rw [← ht]
  split
  · rename_i h
    have h' : tabAtB A' k' = true := ht ▸ h
    simp only [tabAtB, Bool.and_eq_true] at h h'
    obtain ⟨-, h⟩ := h
    obtain ⟨-, h'⟩ := h'
    cases k <;> simp only [LK.isTab, reduceCtorEq] at h <;> cases k' <;>
      simp only [LK.isTab, reduceCtorEq] at h' <;> simp [Sub] at hs <;> simp_all [LK.tabKeys]
  · rfl

/-- The keys of tables that no key is lowered to are primitive values. -/
theorem LK.tabExtra_prim {k : LK} {a : Value} (h : a ∈ k.tabExtra) : IsPrim a = true := by
  cases k <;> simp only [LK.tabExtra, List.mem_map, List.not_mem_nil] at h <;>
    obtain ⟨_, -, rfl⟩ := h <;> rfl

/-- Kinds of maps in one another that are tables have the same keys that no key is lowered to. -/
theorem tabExtra_sub {A A' : Option Ty} {k k' : LK} {L : List Value} (hs : Sub k k' = true)
    (ht : tabAtB A k = tabAtB A' k') (hL : tabAt A k = some L) : k.tabExtra = k'.tabExtra := by
  simp only [tabAt] at hL
  split at hL
  · rename_i h
    have h' : tabAtB A' k' = true := ht ▸ h
    simp only [tabAtB, Bool.and_eq_true] at h h'
    obtain ⟨-, h⟩ := h
    obtain ⟨-, h'⟩ := h'
    cases k <;> simp only [LK.isTab, reduceCtorEq] at h <;> cases k' <;>
      simp only [LK.isTab, reduceCtorEq] at h' <;> simp [Sub] at hs <;> simp_all [LK.tabExtra]
  · cases hL

/-- The relation of the lookups of maps whose stored keys are of the type `A` and of the kind `k`: key
by key over all the keys where these are Booleans or bit-vectors (`tabAt`, `TabRel`), and otherwise
by the keys that the maps list and their defaults (`LookRel`). The kind of the map decides, not the
lowered type of its keys, so that maps of one kind are always related in the same way. -/
def MapLooks (Rk Rw : Value → Value → Prop) (A : Option Ty) (k : LK) (xs : List MapEntry)
    (d : Value) (xs' : List MapEntry) (d' : Value) : Prop :=
  match tabAt A k with
  | some L => TabRel Rk Rw L k.tabExtra xs d xs' d'
  | none => LookRel Rk Rw xs d xs' d'

theorem mapLooks_none {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK} (h : tabAt A k = none)
    {xs xs' : List MapEntry} {d d' : Value} :
    MapLooks Rk Rw A k xs d xs' d' ↔ LookRel Rk Rw xs d xs' d' := by
  simp only [MapLooks, h]

theorem mapLooks_some {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK} {L : List Value}
    (h : tabAt A k = some L) {xs xs' : List MapEntry} {d d' : Value} :
    MapLooks Rk Rw A k xs d xs' d' ↔ TabRel Rk Rw L k.tabExtra xs d xs' d' := by
  simp only [MapLooks, h]

theorem tabRel_mono {Rk Rk' Rw Rw' : Value → Value → Prop} (hk : ∀ a b, Rk a b → Rk' a b)
    (hw : ∀ a b, Rw a b → Rw' a b) {L X : List Value} {xs xs' : List MapEntry} {d d' : Value}
    (h : TabRel Rk Rw L X xs d xs' d') : TabRel Rk' Rw' L X xs d xs' d' :=
  ⟨fun a' ha => let ⟨a, hf, h1, h2⟩ := h.1 a' ha; ⟨a, hf, hk _ _ h1, hw _ _ h2⟩,
    fun a ha hn => let ⟨a', hm, h1, h2⟩ := h.2.1 a ha hn; ⟨a', hm, hk _ _ h1, hw _ _ h2⟩, h.2.2.1,
    (let ⟨u, r⟩ := h.2.2.2.1; ⟨u, hw _ _ r⟩),
    fun a' b' hm => let ⟨b, r⟩ := h.2.2.2.2 a' b' hm; ⟨b, hw _ _ r⟩⟩

theorem lookRel_mono {Rk Rk' Rw Rw' : Value → Value → Prop} (hk : ∀ a b, Rk a b → Rk' a b)
    (hw : ∀ a b, Rw a b → Rw' a b) {xs xs' : List MapEntry} {d d' : Value}
    (h : LookRel Rk Rw xs d xs' d') : LookRel Rk' Rw' xs d xs' d' :=
  ⟨hw _ _ h.1, fun a ha hn => let ⟨a', h1, h2⟩ := h.2.1 a ha hn; ⟨a', hk _ _ h1, hw _ _ h2⟩,
    fun a' ha => let ⟨a, hf, h1, h2⟩ := h.2.2.1 a' ha; ⟨a, hf, hk _ _ h1, hw _ _ h2⟩,
    fun a' b' he => let ⟨b, h2⟩ := h.2.2.2 a' b' he; ⟨b, hw _ _ h2⟩⟩

/-- Maps whose stored keys are of a `countless` type are related by `LookRel`. -/
theorem CMap.looks_inf (K : CMap) {Rk Rw : Value → Value → Prop} {A : Option Ty} {A' : Ty}
    {k : LK} {xs xs' : List MapEntry} {d d' : Value}
    (h : K.KeyTag A A' ∧ MapLooks Rk Rw A k xs d xs' d') (hA : A.any countless = true) :
    LookRel Rk Rw xs d xs' d' :=
  (mapLooks_none (tabAt_countless hA k)).mp h.2

/-- Each key of the lowered map is related to one of the map, or is one that no key is lowered to. -/
theorem mapLooks_keys {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK} {xs xs' : List MapEntry}
    {d d' : Value} (h : MapLooks Rk Rw A k xs d xs' d') :
    ∀ a' ∈ entryKeys xs', (∃ a, Rk a a') ∨ a' ∈ k.tabExtra := by
  intro a' ha
  cases hL : tabAt A k
  · obtain ⟨a, -, r, -⟩ := ((mapLooks_none hL).mp h).2.2.1 a' ha; exact .inl ⟨a, r⟩
  · have h := (mapLooks_some hL).mp h
    rcases h.2.2.1 a' ha with hm | hx
    · obtain ⟨a, -, r, -⟩ := h.1 a' hm; exact .inl ⟨a, r⟩
    · exact .inr hx

/-- Each key of the lowered map finds a value that is related to what a key of the map finds. -/
theorem mapLooks_look {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK} {xs xs' : List MapEntry}
    {d d' : Value} (h : MapLooks Rk Rw A k xs d xs' d') :
    ∀ a' ∈ entryKeys xs', (tabAt A k = none ∨ a' ∉ k.tabExtra) →
      ∃ a, FoV a ∧ Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a') := by
  intro a' ha hx
  cases hL : tabAt A k
  · exact ((mapLooks_none hL).mp h).2.2.1 a' ha
  · exact ((tabRel_iff (fun _ => tabAt_prim hL)).mp ((mapLooks_some hL).mp h)).1 a'
      ((((mapLooks_some hL).mp h).2.2.1 a' ha).resolve_right (hx.resolve_left (by simp [hL])))

/-- The defaults of related maps are related, but for tables, whose defaults no lookup reads. -/
theorem mapLooks_default {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK}
    {xs xs' : List MapEntry} {d d' : Value} (ht : tabAt A k = none) (h : MapLooks Rk Rw A k xs d xs' d') :
    Rw d d' :=
  ((mapLooks_none ht).mp h).1

/-- The default of the lowered map is related to some value. -/
theorem mapLooks_default_ex {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK}
    {xs xs' : List MapEntry} {d d' : Value} (h : MapLooks Rk Rw A k xs d xs' d') : ∃ u, Rw u d' := by
  cases hL : tabAt A k
  · exact ⟨d, ((mapLooks_none hL).mp h).1⟩
  · exact ((mapLooks_some hL).mp h).2.2.2.1

/-- The values of the entries of the lowered map are related to some values. -/
theorem mapLooks_vals {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK}
    {xs xs' : List MapEntry} {d d' : Value} (h : MapLooks Rk Rw A k xs d xs' d') :
    ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → ∃ b, Rw b b' := by
  cases hL : tabAt A k
  · exact ((mapLooks_none hL).mp h).2.2.2
  · exact ((mapLooks_some hL).mp h).2.2.2.2

/-- The relation of maps of a kind holds at those of kinds that it is in. -/
theorem mapLooks_sub {Rk Rw : Value → Value → Prop} {A A' : Option Ty} {k k' : LK}
    (hs : Sub k k' = true) (ht : tabAtB A k = tabAtB A' k') {xs xs' : List MapEntry} {d d' : Value}
    (h : MapLooks Rk Rw A k xs d xs' d') : MapLooks Rk Rw A' k' xs d xs' d' := by
  unfold MapLooks at h ⊢
  rw [← tabAt_sub hs ht]
  cases hL : tabAt A k with
  | none => rw [hL] at h; exact h
  | some L => rw [hL] at h; rwa [← tabExtra_sub hs ht hL]

theorem mapLooks_mono {Rk Rk' Rw Rw' : Value → Value → Prop} (hk : ∀ a b, Rk a b → Rk' a b)
    (hw : ∀ a b, Rw a b → Rw' a b) {A : Option Ty} {k : LK} {xs xs' : List MapEntry} {d d' : Value}
    (h : MapLooks Rk Rw A k xs d xs' d') : MapLooks Rk' Rw' A k xs d xs' d' := by
  cases hL : tabAt A k
  · rw [mapLooks_none hL] at h ⊢; exact lookRel_mono hk hw h
  · rw [mapLooks_some hL] at h ⊢; exact tabRel_mono hk hw h

/-- The kinds of datatypes, sets and maps, whose values `.any` relates as at their kinds. -/
def LK.coll : LK → Bool
  | .data _ | .mset _ _ | .mmap _ _ _ _ => true
  | _ => false

/-! ## Values with the representatives of the values of quotients -/

/-- A value without components. -/
def isLeaf : Value → Bool
  | .ADTV _ _ _ | .TupleV _ | .SetV _ _ | .MapV _ _ _ _ => false
  | _ => true

mutual
/-- `w` is `v` where the fields of each construction are those that `rep` reads, all the way down. -/
inductive RepV (rep : Id → List Ty → List Value → List Value) : Value → Value → Prop where
  | leaf {v : Value} (h : isLeaf v = true) : RepV rep v v
  | adt {c : Id} {tps : List Ty} {vs ws : List Value} (h : RepVs rep (rep c tps vs) ws) :
      RepV rep (.ADTV c tps vs) (.ADTV c tps ws)
  | tuple {vs ws : List Value} (h : RepVs rep vs ws) : RepV rep (.TupleV vs) (.TupleV ws)
  | set {A : Ty} {vs ws : List Value} (h : RepVs rep vs ws) : RepV rep (.SetV A vs) (.SetV A ws)
  | map {A B : Ty} {xs ys : List MapEntry} {d e : Value} (h : RepVE rep xs ys) (hd : RepV rep d e) :
      RepV rep (.MapV A B xs d) (.MapV A B ys e)
inductive RepVs (rep : Id → List Ty → List Value → List Value) :
    List Value → List Value → Prop where
  | nil : RepVs rep [] []
  | cons {v w : Value} {vs ws : List Value} (h : RepV rep v w) (hs : RepVs rep vs ws) :
      RepVs rep (v :: vs) (w :: ws)
inductive RepVE (rep : Id → List Ty → List Value → List Value) :
    List MapEntry → List MapEntry → Prop where
  | nil : RepVE rep [] []
  | cons {a a' b b' : Value} {xs ys : List MapEntry} (ha : RepV rep a a') (hb : RepV rep b b')
      (hs : RepVE rep xs ys) : RepVE rep (.MapEntry a b :: xs) (.MapEntry a' b' :: ys)
end

section Rep
variable {rep : Id → List Ty → List Value → List Value}

theorem isLeaf_prim {v : Value} (h : IsPrim v = true) : isLeaf v = true := by
  cases v <;> simp_all [IsPrim, isLeaf]

theorem repV_leaf {v w : Value} (h : RepV rep v w) (hl : isLeaf v = true) : w = v := by
  cases h <;> first | rfl | simp [isLeaf] at hl

theorem repV_prim {v w : Value} (h : RepV rep v w) (hp : IsPrim v = true) : w = v :=
  repV_leaf h (isLeaf_prim hp)

mutual
/-- Where each construction represents itself, each value does. -/
theorem repV_own : ∀ v : Value, RepV (fun _ _ vs => vs) v v
  | .ADTV _ _ vs => .adt (repVs_own vs)
  | .TupleV vs => .tuple (repVs_own vs)
  | .SetV _ vs => .set (repVs_own vs)
  | .MapV _ _ xs d => .map (repVE_own xs) (repV_own d)
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ | .BagV _ _ | .PropV _ _ | .ClosureV _ _ _ => .leaf rfl
theorem repVs_own : ∀ vs : List Value, RepVs (fun _ _ vs => vs) vs vs
  | [] => .nil
  | v :: vs => .cons (repV_own v) (repVs_own vs)
theorem repVE_own : ∀ xs : List MapEntry, RepVE (fun _ _ vs => vs) xs xs
  | [] => .nil
  | .MapEntry a b :: xs => .cons (repV_own a) (repV_own b) (repVE_own xs)
end

mutual
theorem repV_det : ∀ {v w w' : Value}, RepV rep v w → RepV rep v w' → w = w'
  | _, _, _, .leaf h, h2 => (repV_leaf h2 h).symm
  | _, _, _, .adt h, h2 => by
    cases h2 with
    | leaf h2 => simp [isLeaf] at h2
    | adt h2 => rw [repVs_det h h2]
  | _, _, _, .tuple h, h2 => by
    cases h2 with
    | leaf h2 => simp [isLeaf] at h2
    | tuple h2 => rw [repVs_det h h2]
  | _, _, _, .set h, h2 => by
    cases h2 with
    | leaf h2 => simp [isLeaf] at h2
    | set h2 => rw [repVs_det h h2]
  | _, _, _, .map h hd, h2 => by
    cases h2 with
    | leaf h2 => simp [isLeaf] at h2
    | map h2 hd2 => rw [repVE_det h h2, repV_det hd hd2]
theorem repVs_det : ∀ {vs ws ws' : List Value}, RepVs rep vs ws → RepVs rep vs ws' → ws = ws'
  | _, _, _, .nil, h2 => by cases h2; rfl
  | _, _, _, .cons h hs, h2 => by
    cases h2 with
    | cons h' hs' => rw [repV_det h h', repVs_det hs hs']
theorem repVE_det : ∀ {vs ws ws' : List MapEntry}, RepVE rep vs ws → RepVE rep vs ws' → ws = ws'
  | _, _, _, .nil, h2 => by cases h2; rfl
  | _, _, _, .cons ha hb hs, h2 => by
    cases h2 with
    | cons ha' hb' hs' => rw [repV_det ha ha', repV_det hb hb', repVE_det hs hs']
end

theorem repV_own_eq {v w : Value} (h : RepV (fun _ _ vs => vs) v w) : w = v :=
  repV_det h (repV_own v)

theorem repVs_own_eq {vs ws : List Value} (h : RepVs (fun _ _ vs => vs) vs ws) : ws = vs :=
  repVs_det h (repVs_own vs)

theorem repVs_length : ∀ {vs ws : List Value}, RepVs rep vs ws → vs.length = ws.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [repVs_length hs]

theorem repVs_mem : ∀ {vs ws : List Value}, RepVs rep vs ws →
    (∀ v ∈ vs, ∃ w ∈ ws, RepV rep v w) ∧ ∀ w ∈ ws, ∃ v ∈ vs, RepV rep v w
  | _, _, .nil => ⟨by simp, by simp⟩
  | _, _, .cons h hs => by
    obtain ⟨h1, h2⟩ := repVs_mem hs
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .head _, h⟩
    · obtain ⟨w, hw, r⟩ := h1 x hx; exact ⟨w, .tail _ hw, r⟩
    · exact ⟨_, .head _, h⟩
    · obtain ⟨w, hw, r⟩ := h2 x hx; exact ⟨w, .tail _ hw, r⟩

theorem repVs_of {vs : List Value} (h : ∀ v ∈ vs, ∃ w, RepV rep v w) : ∃ ws, RepVs rep vs ws := by
  induction vs with
  | nil => exact ⟨_, .nil⟩
  | cons v vs ih =>
    obtain ⟨w, hw⟩ := h v (.head _)
    obtain ⟨ws, hws⟩ := ih fun x hx => h x (.tail _ hx)
    exact ⟨_, .cons hw hws⟩

end Rep

namespace Own

/-! ## What values of each kind are lowered to

The relation is the least one that relates the values of a datatype by the kinds of the fields of
their constructor, and those of tuples, sets and maps by the kinds of their components. `VKF` is one
step of it, over the relation `R` of the components, `VKn n` relates values by `n` steps, and `VK`
unfolds the least fixed point at every kind but datatypes and `.any`. -/

mutual
/-- What a value of any kind is lowered to: a primitive value to itself, and a construction, a tuple,
a set or a map to one of components that are related. -/
inductive AnyR (K : CMap) (C : Codes) (R : LK → Value → Value → Prop) : Value → Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : AnyR K C R v v
  | adt {c c' : Id} {tps tps' tps0 : List Ty} {vs vs' : List Value} (h : K c tps0 = some c')
      (hs : AnyRs K C R vs vs') : AnyR K C R (.ADTV c tps vs) (.ADTV c' tps' vs')
  | tuple {vs vs' : List Value} (hs : AnyRs K C R vs vs') : AnyR K C R (.TupleV vs) (.TupleV vs')
  | code {ps : List Param} {body : Expr} {env : Env} {j : Int} {B : Value → Prop}
      (h : C j = some B) (hb : B (.ClosureV ps body env)) :
      AnyR K C R (.ClosureV ps body env) (.IntV j)
  | prop (p p' : Expr) (env env' : Env) : AnyR K C R (.PropV p env) (.PropV p' env')
  | kind {k : LK} {v v' : Value} (hk : k.coll = true) (ht : k.tabFree = true) (h : R k v v') :
      AnyR K C R v v'
inductive AnyRs (K : CMap) (C : Codes) (R : LK → Value → Value → Prop) :
    List Value → List Value → Prop where
  | nil : AnyRs K C R [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : AnyR K C R v v') (hs : AnyRs K C R vs vs') :
      AnyRs K C R (v :: vs) (v' :: vs')
end

/-- The values of two lists are related by `R` at the kinds at their positions. -/
def Rels (R : LK → Value → Value → Prop) : List LK → List Value → List Value → Prop
  | [], [], [] => True
  | k :: ks, v :: vs, v' :: vs' => R k v v' ∧ Rels R ks vs vs'
  | _, _, _ => False

/-- A construction of the datatype `s` is lowered to one of the constructor of `K`, of fields that
`R` relates at the kinds of the fields of the constructor. -/
inductive DataR (K : CMap) (R : LK → Value → Value → Prop) (s : Id) : Value → Value → Prop where
  | mk {c c' : Id} {tps tps' tps0 : List Ty} {ks : List LK} {vs vs' : List Value}
      (hc : K c tps0 = some c') (hk : K.kinds c tps0 = some (s, ks)) (hs : Rels R ks vs vs') :
      DataR K R s (.ADTV c tps vs) (.ADTV c' tps' vs')

/-- The closure `v` is lowered to its code `v'`, one of the codes of `C`. -/
inductive CodeR (C : Codes) : Value → Value → Prop where
  | mk {ps : List Param} {b : Expr} {env : Env} {j : Int} {B : Value → Prop} (hj : C j = some B)
      (hb : B (.ClosureV ps b env)) : CodeR C (.ClosureV ps b env) (.IntV j)

/-- What a value of a kind without components is lowered to. The codes of function values of the
kinds of a dispatcher `h` are those of `C` that `CT` accepts for `h` (by default all codes). -/
def AtomR (C : Codes) (CT : DCodes) : LK → Value → Value → Prop
  | .int, v, v' => (∃ i, v = .IntV i) ∧ v' = v
  | .prim, v, v' => IsPrim v = true ∧ v' = v
  | .bool, v, v' => (∃ b, v = .BoolV b) ∧ v' = v
  | .bv s w, v, v' => (∃ x, v = .BVV s w x ∧ BvOk w x) ∧ v' = v
  | .real, v, v' => (∃ n d, v = .RealV n d ∧ RealOk n d) ∧ v' = v
  | .str, v, v' => (∃ xs, v = .StringV xs ∧ StrOk xs) ∧ v' = v
  | .wrap w, v, v' => ∃ i tps, v = .GenericV w.1 i ∧ v' = .ADTV w.2 tps [.IntV i]
  | .char, v, v' => ∃ c, v = .CharV c ∧ v' = .BVV false 16 c ∧ BvOk 16 c
  | .unit, v, v' => v = .UnitV ∧ v' = .TupleV []
  | .sbv w, v, v' => ∃ x, v = .BVV true w x ∧ v' = .BVV false w x ∧ BvOk w x
  | .fp e s, v, v' => ∃ x, v = .FPV e s x ∧ v' = .BVV false (e + s) x ∧ FpBits e s x
  | .rm, v, v' => ∃ m, v = .RoundingModeV m ∧ v' = .BVV false 3 (rmCode m)
  | .truth, v, v' => (∃ p env, v = .PropV p env) ∧ v' = .BoolV true
  | .code h, v, v' => CodeR (codesAt CT h C) v v'
  | .fn h n, v, v' => ∃ j ps, CodeR (codesAt CT h C) v (.IntV j) ∧ v' = mkClo h ps j ∧
    (param_ids ps).Nodup ∧ (param_ids ps).length = n
  | _, _, _ => False

/-- One step of `VK`, over the relation `R` of the components. -/
def VKF (K : CMap) (C : Codes) (CT : DCodes) (R : LK → Value → Value → Prop) :
    LK → Value → Value → Prop
  | .any, v, v' => AnyR K C R v v'
  | .data s, v, v' => DataR K R s v v'
  | .tuple ks, .TupleV vs, .TupleV vs' => Rels R ks vs vs'
  | .tuple _, _, _ => False
  | .tupd c ks, .TupleV vs, .ADTV c' _ vs' => c' = c ∧ Rels R ks vs vs'
  | .tupd _ _, _, _ => False
  | .mset _ e, .SetV _ xs, .SetV _ xs' => Pm (R e) xs xs'
  | .mset _ _, _, _ => False
  | .mmap A _ k w, .MapV _ _ xs d, .MapV A' _ xs' d' => K.KeyTag A A' ∧ MapLooks (R k) (R w) A k xs d xs' d'
  | .mmap _ _ _ _, _, _ => False
  | k, v, v' => AtomR C CT k v v'

/-- What values are lowered to in `n` steps. -/
def VKn (K : CMap) (C : Codes) (CT : DCodes) : Nat → LK → Value → Value → Prop
  | 0 => fun _ _ _ => False
  | n + 1 => VKF K C CT (VKn K C CT n)

/-- What values are lowered to in some number of steps. -/
def VKw (K : CMap) (C : Codes) (CT : DCodes) (k : LK) (v v' : Value) : Prop :=
  ∃ n, VKn K C CT n k v v'

mutual
/-- The value `v` of the input is the value `v'` of the lowered program, of the kind `k`: an integer
of an uninterpreted sort is lowered to the construction of its wrapper, of any type arguments, and
the components of tuples, constructions, sets and maps are lowered at their kinds. The codes of
function values of the kinds of a dispatcher `h` are those of `C` that `CT` accepts for `h`, also in
data (by default all codes). -/
def VK (K : CMap) (C : Codes) (k : LK) (v v' : Value) (CT : DCodes := DCodes.all) : Prop :=
  match k, v, v' with
  | .int, v, v' => (∃ i, v = .IntV i) ∧ v' = v
  | .prim, v, v' => IsPrim v = true ∧ v' = v
  | .bool, v, v' => (∃ b, v = .BoolV b) ∧ v' = v
  | .bv s w, v, v' => (∃ x, v = .BVV s w x ∧ BvOk w x) ∧ v' = v
  | .real, v, v' => (∃ n d, v = .RealV n d ∧ RealOk n d) ∧ v' = v
  | .str, v, v' => (∃ xs, v = .StringV xs ∧ StrOk xs) ∧ v' = v
  | .any, v, v' => AnyR K C (VKw K C CT) v v'
  | .data s, v, v' => DataR K (VKw K C CT) s v v'
  | .code h, v, v' => CodeR (codesAt CT h C) v v'
  | .wrap w, v, v' => ∃ i tps, v = .GenericV w.1 i ∧ v' = .ADTV w.2 tps [.IntV i]
  | .tuple ks, .TupleV vs, .TupleV vs' => VKs K C ks vs vs' CT
  | .tuple _, _, _ => False
  | .tupd c ks, .TupleV vs, .ADTV c' _ vs' => c' = c ∧ VKs K C ks vs vs' CT
  | .tupd _ _, _, _ => False
  | .mset _ e, .SetV _ xs, .SetV _ xs' => Pm (fun x x' => VK K C e x x' CT) xs xs'
  | .mset _ _, _, _ => False
  | .mmap A _ k w, .MapV _ _ xs d, .MapV A' _ xs' d' =>
    K.KeyTag A A' ∧ MapLooks (fun x x' => VK K C k x x' CT) (fun x x' => VK K C w x x' CT) A k xs d xs' d'
  | .mmap _ _ _ _, _, _ => False
  | .char, v, v' => ∃ c, v = .CharV c ∧ v' = .BVV false 16 c ∧ BvOk 16 c
  | .unit, v, v' => v = .UnitV ∧ v' = .TupleV []
  | .sbv w, v, v' => ∃ x, v = .BVV true w x ∧ v' = .BVV false w x ∧ BvOk w x
  | .fn h n, v, v' => ∃ j ps, CodeR (codesAt CT h C) v (.IntV j) ∧ v' = mkClo h ps j ∧
    (param_ids ps).Nodup ∧ (param_ids ps).length = n
  | .fp e s, v, v' => ∃ x, v = .FPV e s x ∧ v' = .BVV false (e + s) x ∧ FpBits e s x
  | .rm, v, v' => ∃ m, v = .RoundingModeV m ∧ v' = .BVV false 3 (rmCode m)
  | .truth, v, v' => (∃ p env, v = .PropV p env) ∧ v' = .BoolV true
/-- `VK` of each value, of the kind at its position. -/
def VKs (K : CMap) (C : Codes) (ks : List LK) (vs vs' : List Value)
    (CT : DCodes := DCodes.all) : Prop :=
  match ks, vs, vs' with
  | [], [], [] => True
  | k :: ks, v :: vs, v' :: vs' => VK K C k v v' CT ∧ VKs K C ks vs vs' CT
  | _, _, _ => False
end

/-- The value `v` of the input is of the kind `k` and is lowered to `v'`. -/
def VH (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (K : CMap) (C : Codes) (k : LK) (v v' : Value) (CT : DCodes := DCodes.all) : Prop :=
  Has T Cd k v ∧ VK K C k v v' CT

section Fix
variable {K : CMap} {C C' : Codes} {CT CT' : DCodes} {R R' : LK → Value → Value → Prop}

mutual
theorem anyR_mono (hC : CodesLe C C') (h : ∀ k v v', R k v v' → R' k v v') :
    ∀ {v v' : Value}, AnyR K C R v v' → AnyR K C' R' v v'
  | _, _, .prim h' => .prim h'
  | _, _, .adt h' hs => .adt h' (anyRs_mono hC h hs)
  | _, _, .tuple hs => .tuple (anyRs_mono hC h hs)
  | _, _, .code h' hb => let ⟨_, h', hb⟩ := hC.le _ _ _ h' hb; .code h' hb
  | _, _, .prop p p' e e' => .prop p p' e e'
  | _, _, .kind hk ht h' => .kind hk ht (h _ _ _ h')
theorem anyRs_mono (hC : CodesLe C C')
    (h : ∀ k v v', R k v v' → R' k v v') :
    ∀ {vs vs' : List Value}, AnyRs K C R vs vs' → AnyRs K C' R' vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h' hs => .cons (anyR_mono hC h h') (anyRs_mono hC h hs)
end

theorem rels_mono (h : ∀ k v v', R k v v' → R' k v v') : ∀ {ks : List LK} {vs vs' : List Value},
    Rels R ks vs vs' → Rels R' ks vs vs'
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, hs => ⟨h _ _ _ hs.1, rels_mono h hs.2⟩
  | [], [], _ :: _, hs | [], _ :: _, _, hs | _ :: _, [], _, hs | _ :: _, _ :: _, [], hs => hs.elim

theorem dataR_mono (h : ∀ k v v', R k v v' → R' k v v') {s : Id} {v v' : Value} :
    DataR K R s v v' → DataR K R' s v v'
  | .mk hc hk hs => .mk hc hk (rels_mono h hs)

theorem codeR_mono (h : CodesLe C C') {v v' : Value} :
    CodeR C v v' → CodeR C' v v'
  | .mk hj hb => let ⟨_, hj, hb⟩ := h.le _ _ _ hj hb; .mk hj hb

/-- The step keeps inclusions, also of the codes. -/
theorem vkF_mono (hC : CodesLe C C')
    (hA : ∀ h, CodesLe (codesAt CT h C) (codesAt CT' h C'))
    (h : ∀ k v v', R k v v' → R' k v v') {k : LK} {v v' : Value}
    (hv : VKF K C CT R k v v') : VKF K C' CT' R' k v v' := by
  cases k
  case any => exact anyR_mono hC h hv
  case data => exact dataR_mono h hv
  case tuple => cases v <;> cases v' <;> first | exact hv.elim | exact rels_mono h hv
  case tupd => cases v <;> cases v' <;> first | exact hv.elim | exact ⟨hv.1, rels_mono h hv.2⟩
  case mset => cases v <;> cases v' <;> first | exact hv.elim | exact pm_mono (h _) hv
  case mmap => cases v <;> cases v' <;> first | exact hv.elim | exact ⟨hv.1, mapLooks_mono (h _) (h _) hv.2⟩
  case code g => exact codeR_mono (hA g) hv
  case fn g n =>
    obtain ⟨j, ps, h1, h2⟩ := hv
    exact ⟨j, ps, codeR_mono (hA g) h1, h2⟩
  all_goals exact hv

theorem vkn_mono (hC : CodesLe C C')
    (hA : ∀ h, CodesLe (codesAt CT h C) (codesAt CT' h C')) :
    ∀ (n : Nat) {k : LK} {v v' : Value}, VKn K C CT n k v v' → VKn K C' CT' n k v v'
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => vkF_mono hC hA (fun _ _ _ => vkn_mono hC hA n) h

theorem vkn_succ : ∀ {n : Nat} {k : LK} {v v' : Value}, VKn K C CT n k v v' →
    VKn K C CT (n + 1) k v v'
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, _, h => vkF_mono (codesLe_refl _) (fun _ => codesLe_refl _) (fun _ _ _ => vkn_succ) h

theorem vkn_le {n m : Nat} (h : n ≤ m) {k : LK} {v v' : Value} (hv : VKn K C CT n k v v') :
    VKn K C CT m k v v' := by
  induction h with
  | refl => exact hv
  | step _ ih => exact vkn_succ ih

/-- What holds of each member of a list from some number on holds of all from some number on. -/
theorem all_bound {α : Type} {P : Nat → α → Prop} (hP : ∀ n m a, n ≤ m → P n a → P m a) :
    ∀ {l : List α}, (∀ a ∈ l, ∃ n, P n a) → ∃ n, ∀ a ∈ l, P n a
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨n, hn⟩ := h a (.head _)
    obtain ⟨m, hm⟩ := all_bound hP fun b hb => h b (.tail _ hb)
    refine ⟨max n m, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hP _ _ _ (Nat.le_max_left _ _) hn
    · exact hP _ _ _ (Nat.le_max_right _ _) (hm b hb)

mutual
theorem anyR_cont : ∀ {v v' : Value}, AnyR K C (VKw K C CT) v v' →
    ∃ n, AnyR K C (VKn K C CT n) v v'
  | _, _, .prim h => ⟨0, .prim h⟩
  | _, _, .adt h hs => let ⟨n, hn⟩ := anyRs_cont hs; ⟨n, .adt h hn⟩
  | _, _, .tuple hs => let ⟨n, hn⟩ := anyRs_cont hs; ⟨n, .tuple hn⟩
  | _, _, .code h hb => ⟨0, .code h hb⟩
  | _, _, .prop p p' e e' => ⟨0, .prop p p' e e'⟩
  | _, _, .kind hk ht ⟨n, h⟩ => ⟨n, .kind hk ht h⟩
theorem anyRs_cont : ∀ {vs vs' : List Value}, AnyRs K C (VKw K C CT) vs vs' →
    ∃ n, AnyRs K C (VKn K C CT n) vs vs'
  | _, _, .nil => ⟨0, .nil⟩
  | _, _, .cons h hs =>
    let ⟨n, hn⟩ := anyR_cont h
    let ⟨m, hm⟩ := anyRs_cont hs
    ⟨max n m, .cons
      (anyR_mono (codesLe_refl _) (fun _ _ _ => vkn_le (Nat.le_max_left n m)) hn)
      (anyRs_mono (codesLe_refl _) (fun _ _ _ => vkn_le (Nat.le_max_right n m)) hm)⟩
end

theorem rels_cont : ∀ {ks : List LK} {vs vs' : List Value}, Rels (VKw K C CT) ks vs vs' →
    ∃ n, Rels (VKn K C CT n) ks vs vs'
  | [], [], [], _ => ⟨0, trivial⟩
  | _ :: _, _ :: _, _ :: _, ⟨⟨n, hn⟩, hs⟩ =>
    let ⟨m, hm⟩ := rels_cont hs
    ⟨max n m, vkn_le (Nat.le_max_left _ _) hn,
      rels_mono (fun _ _ _ => vkn_le (Nat.le_max_right n m)) hm⟩
  | [], [], _ :: _, hs | [], _ :: _, _, hs | _ :: _, [], _, hs | _ :: _, _ :: _, [], hs => hs.elim

theorem pm_cont {e : LK} {xs xs' : List Value} (h : Pm (VKw K C CT e) xs xs') :
    ∃ n, Pm (VKn K C CT n e) xs xs' := by
  obtain ⟨n, hn⟩ := all_bound (l := xs) (P := fun n x => ∃ x' ∈ xs', VKn K C CT n e x x')
    (fun _ _ _ hle ⟨x', hx', r⟩ => ⟨x', hx', vkn_le hle r⟩)
    fun x hx => let ⟨x', hx', n, r⟩ := h.1 x hx; ⟨n, x', hx', r⟩
  obtain ⟨m, hm⟩ := all_bound (l := xs') (P := fun n x' => ∃ x ∈ xs, VKn K C CT n e x x')
    (fun _ _ _ hle ⟨x', hx', r⟩ => ⟨x', hx', vkn_le hle r⟩)
    fun x hx => let ⟨x', hx', n, r⟩ := h.2 x hx; ⟨n, x', hx', r⟩
  exact ⟨max n m,
    fun x hx => let ⟨x', hx', r⟩ := hn x hx; ⟨x', hx', vkn_le (Nat.le_max_left _ _) r⟩,
    fun x hx => let ⟨x', hx', r⟩ := hm x hx; ⟨x', hx', vkn_le (Nat.le_max_right _ _) r⟩⟩

open Classical in
theorem lookRel_cont {k w : LK} {xs xs' : List MapEntry} {d d' : Value}
    (h : LookRel (VKw K C CT k) (VKw K C CT w) xs d xs' d') :
    ∃ n, LookRel (VKn K C CT n k) (VKn K C CT n w) xs d xs' d' := by
  obtain ⟨⟨n0, h0⟩, h1, h2, h3⟩ := h
  obtain ⟨n1, h1⟩ := all_bound (l := entryKeys xs)
    (P := fun n a => canonD (mget xs d a) ≠ canonD d →
      ∃ a', VKn K C CT n k a a' ∧ VKn K C CT n w (mget xs d a) (mget xs' d' a'))
    (fun _ _ _ hle hp hn => let ⟨a', r1, r2⟩ := hp hn; ⟨a', vkn_le hle r1, vkn_le hle r2⟩)
    fun a ha => by
      by_cases hn : canonD (mget xs d a) = canonD d
      · exact ⟨0, fun h => absurd hn h⟩
      · obtain ⟨a', ⟨n, r1⟩, m, r2⟩ := h1 a ha hn
        exact ⟨max n m, fun _ => ⟨a', vkn_le (Nat.le_max_left _ _) r1,
          vkn_le (Nat.le_max_right _ _) r2⟩⟩
  obtain ⟨n2, h2⟩ := all_bound (l := entryKeys xs')
    (P := fun n a' => ∃ a, FoV a ∧ VKn K C CT n k a a' ∧
      VKn K C CT n w (mget xs d a) (mget xs' d' a'))
    (fun _ _ _ hle ⟨a', f, r1, r2⟩ => ⟨a', f, vkn_le hle r1, vkn_le hle r2⟩)
    fun a ha => let ⟨a', f, ⟨n, r1⟩, m, r2⟩ := h2 a ha
      ⟨max n m, a', f, vkn_le (Nat.le_max_left _ _) r1, vkn_le (Nat.le_max_right _ _) r2⟩
  obtain ⟨n3, h3⟩ := all_bound (l := xs')
    (P := fun n e => ∀ a' b', e = MapEntry.MapEntry a' b' → ∃ b, VKn K C CT n w b b')
    (fun _ _ _ hle hp a' b' he => let ⟨b, r2⟩ := hp a' b' he; ⟨b, vkn_le hle r2⟩)
    fun e he => by
      obtain ⟨a', b'⟩ := e
      obtain ⟨b, m, r2⟩ := h3 a' b' he
      refine ⟨m, fun a'' b'' h => ?_⟩
      cases h
      exact ⟨b, r2⟩
  refine ⟨max (max n0 n1) (max n2 n3), vkn_le (by omega) h0, fun a ha hn => ?_,
    fun a ha => ?_, fun a' b' he => ?_⟩
  · obtain ⟨a', r1, r2⟩ := h1 a ha hn; exact ⟨a', vkn_le (by omega) r1, vkn_le (by omega) r2⟩
  · obtain ⟨a', f, r1, r2⟩ := h2 a ha
    exact ⟨a', f, vkn_le (by omega) r1, vkn_le (by omega) r2⟩
  · obtain ⟨b, r2⟩ := h3 _ he a' b' rfl
    exact ⟨b, vkn_le (by omega) r2⟩

open Classical in
theorem tabRel_cont {k w : LK} {L X : List Value} {xs xs' : List MapEntry} {d d' : Value}
    (h : TabRel (VKw K C CT k) (VKw K C CT w) L X xs d xs' d') :
    ∃ n, TabRel (VKn K C CT n k) (VKn K C CT n w) L X xs d xs' d' := by
  obtain ⟨h1, h2, h3, ⟨u3, n3, h4⟩, h5⟩ := h
  obtain ⟨n5, h5⟩ := all_bound (l := xs')
    (P := fun n e => ∀ a' b', e = MapEntry.MapEntry a' b' → ∃ b, VKn K C CT n w b b')
    (fun _ _ _ hle hp a' b' he => let ⟨b, r2⟩ := hp a' b' he; ⟨b, vkn_le hle r2⟩)
    fun e he => by
      obtain ⟨a', b'⟩ := e
      obtain ⟨b, m, r2⟩ := h5 a' b' he
      refine ⟨m, fun a'' b'' h => ?_⟩
      cases h
      exact ⟨b, r2⟩
  obtain ⟨n1, h1⟩ := all_bound (l := L)
    (P := fun n a' => ∃ a, FoV a ∧ VKn K C CT n k a a' ∧
      VKn K C CT n w (mget xs d a) (mgetK xs' d' a'))
    (fun _ _ _ hle ⟨a, f, r1, r2⟩ => ⟨a, f, vkn_le hle r1, vkn_le hle r2⟩)
    fun a' ha => let ⟨a, f, ⟨n, r1⟩, m, r2⟩ := h1 a' ha
      ⟨max n m, a, f, vkn_le (Nat.le_max_left _ _) r1, vkn_le (Nat.le_max_right _ _) r2⟩
  obtain ⟨n2, h2⟩ := all_bound (l := entryKeys xs)
    (P := fun n a => canonD (mget xs d a) ≠ canonD d → ∃ a' ∈ L, VKn K C CT n k a a' ∧
      VKn K C CT n w (mget xs d a) (mgetK xs' d' a'))
    (fun _ _ _ hle h hn => let ⟨a', hm, r1, r2⟩ := h hn; ⟨a', hm, vkn_le hle r1, vkn_le hle r2⟩)
    fun a ha => by
      by_cases hn : canonD (mget xs d a) ≠ canonD d
      · obtain ⟨a', hm, ⟨n, r1⟩, m, r2⟩ := h2 a ha hn
        exact ⟨max n m, fun _ => ⟨a', hm, vkn_le (Nat.le_max_left _ _) r1,
          vkn_le (Nat.le_max_right _ _) r2⟩⟩
      · exact ⟨0, fun h => (hn h).elim⟩
  refine ⟨max (max n1 n2) (max n3 n5), fun a' ha => ?_, fun a ha hn => ?_, h3,
    ⟨u3, vkn_le (by omega) h4⟩, fun a' b' he => ?_⟩
  · obtain ⟨a, f, r1, r2⟩ := h1 a' ha
    have hle : n1 ≤ max (max n1 n2) (max n3 n5) := by omega
    exact ⟨a, f, vkn_le hle r1, vkn_le hle r2⟩
  · obtain ⟨a', hm, r1, r2⟩ := h2 a ha hn
    have hle : n2 ≤ max (max n1 n2) (max n3 n5) := by omega
    exact ⟨a', hm, vkn_le hle r1, vkn_le hle r2⟩
  · obtain ⟨b, r⟩ := h5 _ he a' b' rfl
    exact ⟨b, vkn_le (by omega) r⟩

theorem mapLooks_cont {k w : LK} {A : Option Ty} {xs xs' : List MapEntry} {d d' : Value}
    (h : MapLooks (VKw K C CT k) (VKw K C CT w) A k xs d xs' d') :
    ∃ n, MapLooks (VKn K C CT n k) (VKn K C CT n w) A k xs d xs' d' := by
  cases hL : tabAt A k
  · rw [mapLooks_none hL] at h; obtain ⟨n, hn⟩ := lookRel_cont h; exact ⟨n, (mapLooks_none hL).mpr hn⟩
  · rw [mapLooks_some hL] at h; obtain ⟨n, hn⟩ := tabRel_cont h; exact ⟨n, (mapLooks_some hL).mpr hn⟩

/-- The relation in some number of steps is a fixed point of the step. -/
theorem vkw_iff {k : LK} {v v' : Value} : VKw K C CT k v v' ↔ VKF K C CT (VKw K C CT) k v v' := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => exact h.elim
    | succ n => exact vkF_mono (codesLe_refl _) (fun _ => codesLe_refl _) (fun _ _ _ h => ⟨n, h⟩) h
  · intro h
    suffices ∃ n, VKF K C CT (VKn K C CT n) k v v' by
      obtain ⟨n, hn⟩ := this; exact ⟨n + 1, hn⟩
    cases k
    case any => exact anyR_cont h
    case data =>
      cases h with
      | mk hc hk hs => obtain ⟨n, hn⟩ := rels_cont hs; exact ⟨n, .mk hc hk hn⟩
    case tuple => cases v <;> cases v' <;> first | exact h.elim | exact rels_cont h
    case tupd =>
      cases v <;> cases v' <;> first
        | exact h.elim
        | (obtain ⟨n, hn⟩ := rels_cont h.2; exact ⟨n, h.1, hn⟩)
    case mset => cases v <;> cases v' <;> first | exact h.elim | exact pm_cont h
    case mmap =>
      cases v <;> cases v' <;> first
        | exact h.elim
        | (obtain ⟨n, hn⟩ := mapLooks_cont h.2; exact ⟨n, h.1, hn⟩)
    all_goals exact ⟨0, h⟩

mutual
theorem vk_iff_vkw : ∀ {k : LK} {v v' : Value}, VK K C k v v' CT ↔ VKw K C CT k v v'
  | .tuple ks, v, v' => by
    rw [vkw_iff]
    cases v <;> cases v' <;> first | exact Iff.rfl | exact vks_iff_rels
  | .tupd c ks, v, v' => by
    rw [vkw_iff]
    cases v <;> cases v' <;> first | exact Iff.rfl | exact and_congr Iff.rfl vks_iff_rels
  | .mset _ e, v, v' => by
    rw [vkw_iff]
    cases v <;> cases v' <;> try exact Iff.rfl
    simp only [VK, VKF]
    exact ⟨pm_mono fun _ _ => vk_iff_vkw.mp, pm_mono fun _ _ => vk_iff_vkw.mpr⟩
  | .mmap _ _ k w, v, v' => by
    rw [vkw_iff]
    cases v <;> cases v' <;> try exact Iff.rfl
    simp only [VK, VKF]
    exact and_congr Iff.rfl ⟨mapLooks_mono (fun _ _ => vk_iff_vkw.mp) fun _ _ => vk_iff_vkw.mp,
      mapLooks_mono (fun _ _ => vk_iff_vkw.mpr) fun _ _ => vk_iff_vkw.mpr⟩
  | .int, _, _ | .prim, _, _ | .any, _, _ | .wrap _, _, _ | .bool, _, _ | .bv _ _, _, _
  | .real, _, _ | .char, _, _ | .unit, _, _ | .sbv _, _, _ | .fp _ _, _, _ | .rm, _, _
  | .str, _, _ | .data _, _, _ | .code _, _, _ | .fn _ _, _, _ | .truth, _, _ => by rw [vkw_iff]; exact Iff.rfl
theorem vks_iff_rels : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' CT ↔ Rels (VKw K C CT) ks vs vs'
  | [], [], [] | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => Iff.rfl
  | _ :: _, _ :: _, _ :: _ => and_congr vk_iff_vkw vks_iff_rels
end

theorem vk_iff {k : LK} {v v' : Value} :
    VK K C k v v' CT ↔ VKF K C CT (fun k v v' => VK K C k v v' CT) k v v' := by
  rw [vk_iff_vkw, vkw_iff]
  exact ⟨vkF_mono (codesLe_refl _) (fun _ => codesLe_refl _) fun _ _ _ => vk_iff_vkw.mpr,
    vkF_mono (codesLe_refl _) (fun _ => codesLe_refl _) fun _ _ _ => vk_iff_vkw.mp⟩

/-- A construction is lowered to one of fields that are lowered at their kinds. -/
theorem vk_data {s : Id} {v v' : Value} :
    VK K C (.data s) v v' CT ↔ DataR K (fun k v v' => VK K C k v v' CT) s v v' := vk_iff

/-- A value of any kind is lowered to one of components that are lowered at their kinds. -/
theorem vk_any {v v' : Value} :
    VK K C .any v v' CT ↔ AnyR K C (fun k v v' => VK K C k v v' CT) v v' := vk_iff

theorem vks_rels {ks : List LK} {vs vs' : List Value} :
    VKs K C ks vs vs' CT ↔ Rels (fun k v v' => VK K C k v v' CT) ks vs vs' := by
  rw [vks_iff_rels]
  exact ⟨rels_mono fun _ _ _ => vk_iff_vkw.mpr, rels_mono fun _ _ _ => vk_iff_vkw.mp⟩

theorem vk_adt_iff {s c : Id} {tps : List Ty} {vs : List Value} {v' : Value} :
    VK K C (.data s) (.ADTV c tps vs) v' CT ↔ ∃ c' tps' tps0 ks vs', v' = .ADTV c' tps' vs' ∧
      K c tps0 = some c' ∧ K.kinds c tps0 = some (s, ks) ∧ VKs K C ks vs vs' CT := by
  rw [vk_data]
  constructor
  · rintro ⟨hc, hk, hs⟩
    exact ⟨_, _, _, _, _, rfl, hc, hk, vks_rels.mpr hs⟩
  · rintro ⟨_, _, _, _, _, rfl, hc, hk, hs⟩
    exact .mk hc hk (vks_rels.mp hs)

/-- `VK` is the least relation that is closed by its step. -/
theorem vk_ind {M : LK → Value → Value → Prop}
    (step : ∀ k v v', VKF K C CT (fun k v v' => VK K C k v v' CT ∧ M k v v') k v v' → M k v v')
    {k : LK} {v v' : Value} (h : VK K C k v v' CT) : M k v v' := by
  obtain ⟨n, h'⟩ := vk_iff_vkw.mp h
  clear h
  induction n generalizing k v v' with
  | zero => exact h'.elim
  | succ n ih =>
    exact step _ _ _ (vkF_mono (codesLe_refl _) (fun _ => codesLe_refl _)
      (fun _ _ _ h => ⟨vk_iff_vkw.mpr ⟨n, h⟩, ih h⟩) h')

theorem vk_mono (hC : CodesLe C C')
    (hA : ∀ h, CodesLe (codesAt CT h C) (codesAt CT' h C')) {k : LK} {v v' : Value}
    (h : VK K C k v v' CT) : VK K C' k v v' CT' := by
  obtain ⟨n, h⟩ := vk_iff_vkw.mp h
  exact vk_iff_vkw.mpr ⟨n, vkn_mono hC hA n h⟩

theorem vks_mono (hC : CodesLe C C')
    (hA : ∀ h, CodesLe (codesAt CT h C) (codesAt CT' h C')) {ks : List LK}
    {vs vs' : List Value} (h : VKs K C ks vs vs' CT) : VKs K C' ks vs vs' CT' :=
  vks_rels.mpr (rels_mono (fun _ _ _ => vk_mono hC hA) (vks_rels.mp h))

theorem bvv_tagKeys {s : Bool} {w x : Int} (h : BvOk w x) : Value.BVV s w x ∈ tagKeys (.BVType s w) := by
  simp only [tagKeys, List.mem_map, List.mem_range, Value.BVV.injEq, true_and]
  obtain ⟨-, h0, h1⟩ := h
  refine ⟨x.toNat, ?_, Int.toNat_of_nonneg h0⟩
  have : (x.toNat : Int) < ((2 ^ w.toNat : Nat) : Int) := by
    rw [Int.toNat_of_nonneg h0]; exact_mod_cast h1
  exact_mod_cast this

/-- What a key of a kind of tables is lowered to is one of the keys of the table. -/
theorem vk_tab_mem {A : Option Ty} {k : LK} {L : List Value} (hL : tabAt A k = some L) {a a' : Value}
    (h : VK K C k a a' CT) : a' ∈ L := by
  simp only [tabAt] at hL
  split at hL
  · rename_i ht
    cases hL
    simp only [tabAtB, Bool.and_eq_true] at ht
    obtain ⟨-, ht⟩ := ht
    cases k <;> simp [LK.isTab] at ht
    · obtain ⟨⟨b, rfl⟩, rfl⟩ : (∃ b, a = .BoolV b) ∧ a' = a := h
      cases b <;> simp [LK.tabKeys, tagKeys]
    · obtain ⟨⟨x, rfl, hx⟩, rfl⟩ : (∃ x, a = .BVV _ _ x ∧ BvOk _ x) ∧ a' = a := h
      exact bvv_tagKeys hx
    · obtain ⟨x, rfl, rfl, hx⟩ : ∃ x, a = .CharV x ∧ a' = .BVV false 16 x ∧ BvOk 16 x := h
      exact bvv_tagKeys hx
    · obtain ⟨x, rfl, rfl, hx⟩ : ∃ x, a = .BVV true _ x ∧ a' = .BVV false _ x ∧ BvOk _ x := h
      exact bvv_tagKeys hx
    · obtain ⟨x, rfl, rfl, hx⟩ : ∃ x, a = .FPV _ _ x ∧ a' = .BVV false _ x ∧ FpBits _ _ x := h
      exact List.mem_map.mpr ⟨x, mem_fpTabBits.mpr ⟨hx.1, by simp [hx.2]⟩, rfl⟩
    · obtain ⟨m, rfl, rfl⟩ : ∃ m, a = .RoundingModeV m ∧ a' = .BVV false 3 (rmCode m) := h
      cases m <;> simp [LK.tabKeys, rmCode]
  · cases hL

/-- Each key of the table of a kind of tables is what a primitive value is lowered to. -/
theorem vk_tab_pre {A : Option Ty} {k : LK} {L : List Value} (hL : tabAt A k = some L) {a' : Value}
    (ha : a' ∈ L) : ∃ a, IsPrim a = true ∧ VK K C k a a' CT := by
  simp only [tabAt] at hL
  split at hL
  · rename_i ht
    cases hL
    simp only [tabAtB, Bool.and_eq_true] at ht
    obtain ⟨-, ht⟩ := ht
    cases k <;> simp [LK.isTab] at ht
    · simp only [LK.tabKeys, tagKeys, List.mem_cons, List.not_mem_nil, or_false] at ha
      refine ⟨a', by rcases ha with rfl | rfl <;> rfl, ?_⟩
      show (∃ b, a' = .BoolV b) ∧ a' = a'
      rcases ha with rfl | rfl <;> exact ⟨⟨_, rfl⟩, rfl⟩
    · simp only [LK.tabKeys, tagKeys, List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      refine ⟨_, ?_, show (∃ x, Value.BVV _ _ (Int.ofNat i) = Value.BVV _ _ x ∧ BvOk _ x) ∧ _ = _ from
        ⟨⟨_, rfl, ht, Int.natCast_nonneg i, by rw [Int.ofNat_eq_natCast]; exact_mod_cast hi⟩, rfl⟩⟩
      rfl
    · simp only [LK.tabKeys, tagKeys, List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      refine ⟨.CharV (Int.ofNat i), rfl, ?_⟩
      show ∃ x, Value.CharV (Int.ofNat i) = Value.CharV x ∧ Value.BVV false 16 (Int.ofNat i) =
        Value.BVV false 16 x ∧ BvOk 16 x
      exact ⟨_, rfl, rfl, by decide, Int.natCast_nonneg i, by rw [Int.ofNat_eq_natCast]; exact_mod_cast hi⟩
    · rename_i w
      simp only [LK.tabKeys, tagKeys, List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      refine ⟨.BVV true w (Int.ofNat i), rfl, ?_⟩
      show ∃ x, Value.BVV true w (Int.ofNat i) = Value.BVV true w x ∧ Value.BVV false w (Int.ofNat i) =
        Value.BVV false w x ∧ BvOk w x
      exact ⟨_, rfl, rfl, ht, Int.natCast_nonneg i, by rw [Int.ofNat_eq_natCast]; exact_mod_cast hi⟩
    · rename_i e s
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hb, hc⟩ := mem_fpTabBits.mp hx
      exact ⟨.FPV e s x, rfl, x, rfl, rfl, hb, hc.mpr rfl⟩
    · simp [LK.tabKeys] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.RoundingModeV .RNE, rfl, .RNE, rfl, rfl⟩
      · exact ⟨.RoundingModeV .RNA, rfl, .RNA, rfl, rfl⟩
      · exact ⟨.RoundingModeV .RTP, rfl, .RTP, rfl, rfl⟩
      · exact ⟨.RoundingModeV .RTN, rfl, .RTN, rfl, rfl⟩
      · exact ⟨.RoundingModeV .RTZ, rfl, .RTZ, rfl, rfl⟩
  · cases hL

/-- Each key of the table of a kind of tables other than signed bit-vectors is lowered to itself. -/
theorem vk_tab_refl {A : Option Ty} {k : LK} {L : List Value} (hL : tabAt A k = some L)
    (hk : k.selfTab = true) {a : Value} (ha : a ∈ L) : VK K C k a a CT := by
  simp only [tabAt] at hL
  split at hL
  · rename_i ht
    cases hL
    simp only [tabAtB, Bool.and_eq_true] at ht
    obtain ⟨-, ht⟩ := ht
    cases k <;> simp [LK.isTab, LK.selfTab] at ht hk
    · simp only [LK.tabKeys, tagKeys, List.mem_cons, List.not_mem_nil, or_false] at ha
      show (∃ b, a = .BoolV b) ∧ a = a
      rcases ha with rfl | rfl <;> exact ⟨⟨_, rfl⟩, rfl⟩
    · simp only [LK.tabKeys, tagKeys, List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      show (∃ x, Value.BVV _ _ (Int.ofNat i) = Value.BVV _ _ x ∧ BvOk _ x) ∧ _ = _
      exact ⟨⟨_, rfl, ht, Int.natCast_nonneg i, by rw [Int.ofNat_eq_natCast]; exact_mod_cast hi⟩, rfl⟩
  · cases hL

/-- Empty maps of related defaults are related. -/
theorem mapLooks_nil {A : Option Ty} {k w : LK} {d d' : Value} (h : VK K C w d d' CT) :
    MapLooks (fun x x' => VK K C k x x' CT) (fun x x' => VK K C w x x' CT) A k [] d [] d' := by
  cases hL : tabAt A k
  · exact (mapLooks_none hL).mpr ⟨h, by simp [map_keys], by simp [map_keys], by simp⟩
  · exact (mapLooks_some hL).mpr ⟨fun a' ha => let ⟨a, hp, r⟩ := vk_tab_pre hL ha; ⟨a, .prim hp, r,
      by simpa only [mget, mgetK, keyCls, List.filter_nil, clsVal, List.head?_nil, Option.elim] using h⟩,
      by simp [map_keys], by simp [map_keys], ⟨d, h⟩, by simp⟩

end Fix

end Own

/-- A code that `codesAt` keeps for a function value and a dispatcher is one of `C`, that `CT`
accepts for them. -/
theorem codesAt_inv {CT : DCodes} {h : Id} {C : Codes} {j : Int} {B : Value → Prop} {v : Value}
    (hj : codesAt CT h C j = some B) (hb : B v) :
    (∃ B', C j = some B' ∧ B' v) ∧ CT.ct h j v = true := by
  obtain ⟨B', hB, rfl⟩ := Option.map_eq_some_iff.mp hj
  exact ⟨⟨B', hB, hb.1⟩, hb.2⟩

/-- `codesAt` keeps the codes that `CT` accepts. -/
theorem codesAt_mk {CT : DCodes} {h : Id} {C : Codes} {j : Int} {B : Value → Prop} {v : Value}
    (hj : C j = some B) (hb : B v) (hc : CT.ct h j v = true) :
    ∃ B', codesAt CT h C j = some B' ∧ B' v :=
  ⟨fun v => B v ∧ CT.ct h j v = true, by simp only [codesAt, hj, Option.map_some], hb, hc⟩

theorem codesAt_le (CT : DCodes) (h : Id) (C : Codes) : CodesLe (codesAt CT h C) C :=
  ⟨fun _ _ _ hj hb => (codesAt_inv hj hb).1, rfl⟩

theorem codesAt_all (h : Id) (C : Codes) : codesAt DCodes.all h C = C := by
  cases C; simp [codesAt, DCodes.all]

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
theorem has_noClo {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {S : Id → Prop} (hT : ∀ c s tps ks, T c tps = some (s, ks) → S s → ∀ k ∈ ks, NoCloK S k)
    {k : LK} {v : Value} (h : Has T Cd k v) (hg : NoCloK S k) : contains_function v = false := by
  induction h with
  | int => simp [contains_function]
  | @prim w hp => cases w <;> simp_all [IsPrim, contains_function]
  | tupleNil => simp [contains_function, any_contains_function]
  | tupleCons _ _ ih ihr =>
    cases hg with
    | tuple hks =>
      have h1 := ih (hks _ (by simp))
      have h2 := ihr (.tuple fun k hk => hks k (by simp [hk]))
      simp only [contains_function, any_contains_function] at h2 ⊢
      simp [h1, h2]
  | data hc _ _ ih =>
    cases hg with
    | data hs =>
      have := ih (.tuple (hT _ _ _ _ hc hs))
      simpa only [contains_function] using this
  | bool => simp [contains_function]
  | real => simp [contains_function]
  | _ => cases hg

mutual
theorem vr_mono {K : CMap} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {v v' : Value}, VR K C1 v v' → VR K C2 v v'
  | _, _, .prim h => .prim h
  | _, _, .adt h hs => .adt h (by rw [hle.rep]; exact vrs_mono hle hs)
  | _, _, .tuple hs => .tuple (vrs_mono hle hs)
  | _, _, .code h hb =>
    let ⟨_, h', hb'⟩ := hle.le _ _ _ h hb
    .code h' hb'
  | _, _, .prop p p' env env' => .prop p p' env env'
theorem vrs_mono {K : CMap} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {vs vs' : List Value}, VRs K C1 vs vs' → VRs K C2 vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (vr_mono hle h) (vrs_mono hle hs)
end

theorem subAny_map {α : Type} : ∀ es : List α, SubAny (es.map fun _ => .any) = true
  | [] => rfl
  | _ :: es => by
    simp only [List.map_cons, SubAny, Bool.and_eq_true]
    exact ⟨rfl, subAny_map es⟩

/-- A value of a kind of `LK.primLike` is primitive. -/
theorem has_primLike {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {k : LK} (hk : k.primLike = true) {v : Value} (h : Has T Cd k v) : IsPrim v = true := by
  cases h <;> simp_all [LK.primLike, IsPrim]

namespace Own

section Rel
variable {K : CMap} {C : Codes} {CT : DCodes}

/-- Primitive values are lowered to themselves at the kinds of any values. -/
theorem any_prim {v v' : Value} (h : VK K C .any v v' CT) (hp : IsPrim v = true) : v' = v := by
  cases vk_any.mp h with
  | prim _ => rfl
  | adt _ _ | tuple _ | code _ _ | prop _ _ _ _ => simp [IsPrim] at hp
  | @kind k _ _ hk _ h =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    · cases vk_data.mp h; simp [IsPrim] at hp
    all_goals (cases v <;> first | (simp [IsPrim] at hp; done) | (cases v' <;> exact h.elim))

/-- A value of a kind of `LK.primLike` is lowered to itself. -/
theorem vk_primLike_eq {k : LK} (hk : k.primLike = true) {v v' : Value} (h : VK K C k v v' CT) :
    v' = v := by
  cases k <;> simp [LK.primLike] at hk <;> exact h.2

/-- Values of kinds of `LK.primLike` are lowered to themselves. -/
theorem vks_primLike_eq : ∀ {ks : List LK} {vs vs' : List Value}, ks.all LK.primLike = true →
      VKs K C ks vs vs' CT → vs' = vs
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h
  | k :: ks, v :: vs, v' :: vs', hk, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [VKs] at hv
    rw [vk_primLike_eq hk.1 hv.1, vks_primLike_eq hk.2 hv.2]

/-- A closure of the kind of a dispatcher has a code that `CT` accepts for it. -/
theorem vk_code_clo {g : Id} {v v' : Value} (h : VK K C (.code g) v v' CT) :
    ∃ ps b env j B, v = .ClosureV ps b env ∧ v' = .IntV j ∧ codesAt CT g C j = some B ∧
      B (.ClosureV ps b env) := by
  cases (h : CodeR _ _ _) with
  | mk hj hb => exact ⟨_, _, _, _, _, rfl, rfl, hj, hb⟩

/-- A closure with a code that `CT` accepts for a dispatcher is of its kind. -/
theorem vk_code_of {g : Id} {ps : List Param} {b : Expr} {env : Env}
    {j : Int} {B : Value → Prop} (hj : codesAt CT g C j = some B) (hb : B (.ClosureV ps b env)) :
    VK K C (.code g) (.ClosureV ps b env) (.IntV j) CT := .mk hj hb

theorem vk_tuple_inv {ks : List LK} {vs : List Value} {t : Value}
    (h : VK K C (.tuple ks) (.TupleV vs) t CT) : ∃ vs', t = .TupleV vs' ∧ VKs K C ks vs vs' CT := by
  cases t <;> simp only [VK] at h
  exact ⟨_, rfl, h⟩

theorem vks_length : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' CT → vs.length = vs'.length ∧ ks.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    have := vks_length h.2
    simp [this.1, this.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

/-- `VK` at some codes of the dispatchers is `VK` without checking the codes. -/
theorem vk_all {k : LK} {v v' : Value} (h : VK K C k v v' CT) : VK K C k v v' :=
  vk_mono (codesLe_refl _) (fun g => by rw [codesAt_all]; exact codesAt_le _ _ _) h

/-- `vk_all` of each value. -/
theorem vks_all {ks : List LK} {vs vs' : List Value} (h : VKs K C ks vs vs' CT) :
    VKs K C ks vs vs' :=
  vks_mono (codesLe_refl _) (fun g => by rw [codesAt_all]; exact codesAt_le _ _ _) h

theorem vks_anyRs : ∀ {ks : List LK} {vs vs' : List Value},
    (∀ k ∈ ks, ∀ {v v' : Value}, VK K C k v v' CT → VK K C .any v v' CT) → VKs K C ks vs vs' CT →
      AnyRs K C (VKw K C CT) vs vs'
  | [], [], [], _, _ => .nil
  | k :: ks, v :: vs, v' :: vs', hk, h =>
    .cons (hk k (.head _) h.1) (vks_anyRs (fun k hk' => hk k (.tail _ hk')) h.2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

mutual
/-- A value of a kind that is in another relates to its lowered value at both. -/
theorem vk_sub : ∀ {k k' : LK}, Sub k k' = true →
    ∀ {v v' : Value}, VK K C k v v' CT → VK K C k' v v' CT
  | .tuple ks, k', hs, v, v', h => by
    cases k' <;> simp only [Sub, Bool.false_eq_true] at hs
    · cases v <;> cases v' <;> first
        | exact (h : False).elim
        | exact .tuple (vks_any hs h)
    · cases v <;> cases v' <;> first | exact (h : False).elim | exact vks_sub hs h
  | .tupd c ks, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    obtain ⟨rfl, hs⟩ := hs
    cases v <;> cases v' <;> first | exact (h : False).elim | exact ⟨h.1, vks_sub hs h.2⟩
  | .mset A e, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    · exact .kind (k := .mset A e) rfl (by simpa using hs) (vk_iff_vkw.mp h)
    · cases v <;> cases v' <;> try exact (h : False).elim
      simp only [VK] at h ⊢
      exact pm_mono (fun _ _ => vk_sub hs.2) h
  | .mmap A B k w, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    · exact .kind (k := .mmap A B k w) rfl (by simpa using hs) (vk_iff_vkw.mp h)
    · cases v <;> cases v' <;> try exact (h : False).elim
      simp only [VK] at h ⊢
      exact ⟨CMap.keyTag_sub hs.1.1.1.1 h.1,
        mapLooks_sub hs.1.1.2 hs.2 (mapLooks_mono (fun _ _ => vk_sub hs.1.1.2) (fun _ _ => vk_sub hs.1.2) h.2)⟩
  | .data s, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    · exact .kind (k := .data s) rfl rfl (vk_iff_vkw.mp h)
    · subst hs; exact h
  | .code g, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    · cases (h : CodeR _ _ _) with
      | mk hj hb =>
        obtain ⟨_, hj, hb⟩ := (codesAt_le _ _ _).le _ _ _ hj hb
        exact .code hj hb
    · subst hs; exact h
  | .int, k', hs, v, v', h | .prim, k', hs, v, v', h | .bool, k', hs, v, v', h
  | .bv _ _, k', hs, v, v', h | .real, k', hs, v, v', h | .str, k', hs, v, v', h => by
    have hp : IsPrim v = true ∧ v' = v := by
      refine ⟨?_, h.2⟩
      first
        | exact h.1
        | (obtain ⟨⟨_, rfl⟩, -⟩ := h; rfl)
        | (obtain ⟨⟨_, rfl, -⟩, -⟩ := h; rfl)
        | (obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h; rfl)
    cases k' <;> simp [Sub] at hs
    all_goals first
      | exact h
      | exact hp
      | (obtain ⟨rfl, rfl⟩ := hs; exact h)
      | (obtain ⟨hp, rfl⟩ := hp; exact AnyR.prim hp)
  | .any, k', hs, v, v', h | .wrap _, k', hs, v, v', h | .char, k', hs, v, v', h
  | .unit, k', hs, v, v', h | .sbv _, k', hs, v, v', h | .fp _ _, k', hs, v, v', h
  | .rm, k', hs, v, v', h | .fn _ _, k', hs, v, v', h | .truth, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    first
      | exact h
      | (subst hs; exact h)
      | (obtain ⟨rfl, rfl⟩ := hs; exact h)
theorem vks_sub : ∀ {ks ks' : List LK},
    Subs ks ks' = true → ∀ {vs vs' : List Value}, VKs K C ks vs vs' CT → VKs K C ks' vs vs' CT
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, hs, [], _, h | _ :: _, _ :: _, hs, _ :: _, [], h => (h : False).elim
  | _ :: _, _ :: _, hs, _ :: _, _ :: _, h => by
    simp only [Subs, Bool.and_eq_true] at hs
    exact ⟨vk_sub hs.1 h.1, vks_sub hs.2 h.2⟩
  | [], _ :: _, hs, _, _, _ | _ :: _, [], hs, _, _, _ => by simp [Subs] at hs
theorem vks_any : ∀ {ks : List LK}, SubAny ks = true → ∀ {vs vs' : List Value},
    VKs K C ks vs vs' CT → AnyRs K C (VKw K C CT) vs vs'
  | [], _, [], [], _ => .nil
  | _ :: _, hs, _ :: _, _ :: _, h => by
    simp only [SubAny, Bool.and_eq_true] at hs
    exact .cons (vk_sub hs.1 h.1) (vks_any hs.2 h.2)
  | [], _, [], _ :: _, h | [], _, _ :: _, _, h | _ :: _, _, [], _, h
  | _ :: _, _, _ :: _, [], h => by simp [VKs] at h
end

/-- The operands of the operations on numbers relate as any values do (`opK`). -/
theorem vk_opK (S : LSig) {v v' : Value} (h : VK K C (opK S) v v' CT) : VK K C .any v v' CT :=
  vk_sub (sub_opK S) h

theorem vk_sK (S : LSig) (w : Int) {v v' : Value} (h : VK K C (sK S w) v v' CT) :
    VK K C .any v v' CT := vk_sub (sub_sK S w) h

theorem vk_zeroK (S : LSig) {v v' : Value} (h : VK K C (zeroK S) v v' CT) :
    VK K C .any v v' CT := vk_sub (by unfold zeroK; split <;> rfl) h

end Rel

end Own

/-! ## What values are lowered to, with the representatives of the values of quotients

A value is lowered to what `Own.VK` lowers it to once the values of quotients in it are the
representatives of their classes that `Codes.rep` gives (`vk_rep`): as it is where there are no
quotients (`vk_own`). -/

mutual
/-- The value `v` of the input is the value `v'` of the lowered program, of the kind `k`: an integer
of an uninterpreted sort is lowered to the construction of its wrapper, of any type arguments, and
the components of tuples, constructions, sets and maps are lowered at their kinds. The codes of
function values of the kinds of a dispatcher `h` are those of `C` that `CT` accepts for `h`, also in
data (by default all codes). -/
def VK (K : CMap) (C : Codes) (k : LK) (v v' : Value) (CT : DCodes := DCodes.all) : Prop :=
  match k, v, v' with
  | .int, v, v' => (∃ i, v = .IntV i) ∧ v' = v
  | .prim, v, v' => IsPrim v = true ∧ v' = v
  | .bool, v, v' => (∃ b, v = .BoolV b) ∧ v' = v
  | .bv s w, v, v' => (∃ x, v = .BVV s w x ∧ BvOk w x) ∧ v' = v
  | .real, v, v' => (∃ n d, v = .RealV n d ∧ RealOk n d) ∧ v' = v
  | .str, v, v' => (∃ xs, v = .StringV xs ∧ StrOk xs) ∧ v' = v
  | .any, v, v' => ∃ w, RepV C.rep v w ∧ Own.VK K C .any w v' CT
  | .data s, v, v' => ∃ w, RepV C.rep v w ∧ Own.VK K C (.data s) w v' CT
  | .code h, v, v' => Own.CodeR (codesAt CT h C) v v'
  | .wrap w, v, v' => ∃ i tps, v = .GenericV w.1 i ∧ v' = .ADTV w.2 tps [.IntV i]
  | .tuple ks, .TupleV vs, .TupleV vs' => VKs K C ks vs vs' CT
  | .tuple _, _, _ => False
  | .tupd c ks, .TupleV vs, .ADTV c' _ vs' => c' = c ∧ VKs K C ks vs vs' CT
  | .tupd _ _, _, _ => False
  | .mset _ e, .SetV _ xs, .SetV _ xs' => Pm (fun x x' => VK K C e x x' CT) xs xs'
  | .mset _ _, _, _ => False
  | .mmap A B k w, .MapV Ak Av xs d, .MapV Ak' Av' xs' d' => ∃ u,
    RepV C.rep (.MapV Ak Av xs d) u ∧ Own.VK K C (.mmap A B k w) u (.MapV Ak' Av' xs' d') CT
  | .mmap _ _ _ _, _, _ => False
  | .char, v, v' => ∃ c, v = .CharV c ∧ v' = .BVV false 16 c ∧ BvOk 16 c
  | .unit, v, v' => v = .UnitV ∧ v' = .TupleV []
  | .sbv w, v, v' => ∃ x, v = .BVV true w x ∧ v' = .BVV false w x ∧ BvOk w x
  | .fn h n, v, v' => ∃ j ps, Own.CodeR (codesAt CT h C) v (.IntV j) ∧ v' = mkClo h ps j ∧
    (param_ids ps).Nodup ∧ (param_ids ps).length = n
  | .fp e s, v, v' => ∃ x, v = .FPV e s x ∧ v' = .BVV false (e + s) x ∧ FpBits e s x
  | .rm, v, v' => ∃ m, v = .RoundingModeV m ∧ v' = .BVV false 3 (rmCode m)
  | .truth, v, v' => (∃ p env, v = .PropV p env) ∧ v' = .BoolV true
/-- `VK` of each value, of the kind at its position. -/
def VKs (K : CMap) (C : Codes) (ks : List LK) (vs vs' : List Value)
    (CT : DCodes := DCodes.all) : Prop :=
  match ks, vs, vs' with
  | [], [], [] => True
  | k :: ks, v :: vs, v' :: vs' => VK K C k v v' CT ∧ VKs K C ks vs vs' CT
  | _, _, _ => False
end

/-- The value `v` of the input is of the kind `k` and is lowered to `v'`. -/
def VH (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (K : CMap) (C : Codes) (k : LK) (v v' : Value) (CT : DCodes := DCodes.all) : Prop :=
  Has T Cd k v ∧ VK K C k v v' CT

section Rel
variable {K : CMap} {C C' : Codes} {CT CT' : DCodes}

mutual
/-- A value is lowered as its representatives are. -/
theorem vk_rep : ∀ {k : LK} {v v' : Value},
    VK K C k v v' CT ↔ ∃ w, RepV C.rep v w ∧ Own.VK K C k w v' CT
  | .any, _, _ | .data _, _, _ => Iff.rfl
  | .mmap A B k w, v, v' => by
    constructor
    · intro h
      cases v <;> cases v' <;> first | exact h | exact (h : False).elim
    · rintro ⟨w, h1, h2⟩
      cases h1 with
      | map h1 hd => cases v' <;> first | exact (h2 : False).elim | exact ⟨_, .map h1 hd, h2⟩
      | adt | set | tuple => cases v' <;> exact (h2 : False).elim
      | leaf hl => cases v <;> first | (simp [isLeaf] at hl; done) | (cases v' <;> exact (h2 : False).elim)
  | .tuple ks, v, v' => by
    constructor
    · intro h
      cases v <;> cases v' <;> try exact (h : False).elim
      obtain ⟨ws, h1, h2⟩ := vks_rep.mp h
      exact ⟨_, .tuple h1, h2⟩
    · rintro ⟨w, h1, h2⟩
      cases h1 with
      | tuple h1 => cases v' <;> first | exact (h2 : False).elim | exact vks_rep.mpr ⟨_, h1, h2⟩
      | adt | set | map => cases v' <;> exact (h2 : False).elim
      | leaf hl => cases v <;> first | (simp [isLeaf] at hl; done) | (cases v' <;> exact (h2 : False).elim)
  | .tupd c ks, v, v' => by
    constructor
    · intro h
      cases v <;> cases v' <;> try exact (h : False).elim
      obtain ⟨ws, h1, h2⟩ := vks_rep.mp h.2
      exact ⟨_, .tuple h1, h.1, h2⟩
    · rintro ⟨w, h1, h2⟩
      cases h1 with
      | tuple h1 =>
        cases v' <;> first | exact (h2 : False).elim | exact ⟨h2.1, vks_rep.mpr ⟨_, h1, h2.2⟩⟩
      | adt | set | map => cases v' <;> exact (h2 : False).elim
      | leaf hl => cases v <;> first | (simp [isLeaf] at hl; done) | (cases v' <;> exact (h2 : False).elim)
  | .mset A e, v, v' => by
    constructor
    · intro h
      cases v <;> cases v' <;> try exact (h : False).elim
      simp only [VK] at h
      obtain ⟨ws, hw⟩ := repVs_of fun x hx =>
        let ⟨_, _, r⟩ := h.1 x hx; let ⟨w, r, _⟩ := vk_rep.mp r; ⟨w, r⟩
      obtain ⟨h1, h2⟩ := repVs_mem hw
      refine ⟨_, .set hw, fun w hm => ?_, fun x' hm => ?_⟩
      · obtain ⟨x, hx, r⟩ := h2 w hm
        obtain ⟨x', hx', r'⟩ := h.1 x hx
        obtain ⟨w', r1, r2⟩ := vk_rep.mp r'
        exact ⟨x', hx', repV_det r1 r ▸ r2⟩
      · obtain ⟨x, hx, r⟩ := h.2 x' hm
        obtain ⟨w, r1, r2⟩ := vk_rep.mp r
        obtain ⟨w', hw', r3⟩ := h1 x hx
        exact ⟨w', hw', repV_det r1 r3 ▸ r2⟩
    · rintro ⟨w, h1, h2⟩
      cases h1 with
      | set h1 =>
        cases v' <;> try exact (h2 : False).elim
        simp only [Own.VK] at h2
        simp only [VK]
        obtain ⟨g1, g2⟩ := repVs_mem h1
        refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
        · obtain ⟨w, hw, r⟩ := g1 x hx
          obtain ⟨x', hx', r'⟩ := h2.1 w hw
          exact ⟨x', hx', vk_rep.mpr ⟨w, r, r'⟩⟩
        · obtain ⟨w, hw, r⟩ := h2.2 x' hx'
          obtain ⟨x, hx, r'⟩ := g2 w hw
          exact ⟨x, hx, vk_rep.mpr ⟨w, r', r⟩⟩
      | adt | tuple | map => cases v' <;> exact (h2 : False).elim
      | leaf hl => cases v <;> first | (simp [isLeaf] at hl; done) | (cases v' <;> exact (h2 : False).elim)
  | .int, v, v' | .prim, v, v' | .bool, v, v' | .bv _ _, v, v' | .real, v, v' | .str, v, v'
  | .char, v, v' | .unit, v, v' | .sbv _, v, v' | .fp _ _, v, v' | .rm, v, v' | .wrap _, v, v'
  | .code _, v, v' | .fn _ _, v, v' | .truth, v, v' => by
    constructor
    · intro h
      have hl : isLeaf v = true := by
        first
          | exact isLeaf_prim h.1
          | (obtain ⟨⟨_, rfl⟩, -⟩ := h; rfl)
          | (obtain ⟨⟨_, rfl, -⟩, -⟩ := h; rfl)
          | (obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h; rfl)
          | (obtain ⟨_, rfl, -⟩ := h; rfl)
          | (obtain ⟨_, _, rfl, -⟩ := h; rfl)
          | (cases (h : Own.CodeR _ _ _); rfl)
          | (obtain ⟨_, _, h, -⟩ := h; cases h; rfl)
      exact ⟨v, .leaf hl, h⟩
    · rintro ⟨w, h1, h⟩
      have hl : isLeaf w = true := by
        first
          | exact isLeaf_prim h.1
          | (obtain ⟨⟨_, rfl⟩, -⟩ := h; rfl)
          | (obtain ⟨⟨_, rfl, -⟩, -⟩ := h; rfl)
          | (obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h; rfl)
          | (obtain ⟨_, rfl, -⟩ := h; rfl)
          | (obtain ⟨_, _, rfl, -⟩ := h; rfl)
          | (cases (h : Own.CodeR _ _ _); rfl)
          | (obtain ⟨_, _, h, -⟩ := h; cases h; rfl)
      cases h1 <;> first | exact h | simp [isLeaf] at hl
theorem vks_rep : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' CT ↔ ∃ ws, RepVs C.rep vs ws ∧ Own.VKs K C ks ws vs' CT
  | [], [], [] => ⟨fun h => ⟨_, .nil, h⟩, fun _ => trivial⟩
  | k :: ks, v :: vs, v' :: vs' => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, r1, r2⟩ := vk_rep.mp h1
      obtain ⟨ws, r3, r4⟩ := vks_rep.mp h2
      exact ⟨_, .cons r1 r3, r2, r4⟩
    · rintro ⟨_, h, h'⟩
      cases h with
      | cons r1 r3 => exact ⟨vk_rep.mpr ⟨_, r1, h'.1⟩, vks_rep.mpr ⟨_, r3, h'.2⟩⟩
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
    refine ⟨fun h => (h : False).elim, ?_⟩
    rintro ⟨_, h, h'⟩
    cases h; exact (h' : False).elim
end

/-- Where values are lowered as they are, there are no representatives. -/
theorem vk_own (h : C.Plain) {k : LK} {v v' : Value} :
    VK K C k v v' CT ↔ Own.VK K C k v v' CT := by
  rw [vk_rep, h]
  exact ⟨fun ⟨_, r, h⟩ => repV_own_eq r ▸ h, fun h => ⟨_, repV_own v, h⟩⟩

theorem vks_own (h : C.Plain) {ks : List LK} {vs vs' : List Value} :
    VKs K C ks vs vs' CT ↔ Own.VKs K C ks vs vs' CT := by
  rw [vks_rep, h]
  exact ⟨fun ⟨_, r, h⟩ => repVs_own_eq r ▸ h, fun h => ⟨_, repVs_own vs, h⟩⟩

/-- A construction is lowered to one of fields that are what the fields of its representative are
lowered to at their kinds. -/
theorem vk_adt_iff {s c : Id} {tps : List Ty} {vs : List Value} {v' : Value} :
    VK K C (.data s) (.ADTV c tps vs) v' CT ↔ ∃ c' tps' tps0 ks vs', v' = .ADTV c' tps' vs' ∧
      K c tps0 = some c' ∧ K.kinds c tps0 = some (s, ks) ∧ VKs K C ks (C.rep c tps vs) vs' CT := by
  constructor
  · rintro ⟨w, h1, h2⟩
    cases h1 with
    | leaf h => simp [isLeaf] at h
    | adt h1 =>
      obtain ⟨c', tps', tps0, ks, vs', e, hc, hk, hs⟩ := Own.vk_adt_iff.mp h2
      exact ⟨c', tps', tps0, ks, vs', e, hc, hk, vks_rep.mpr ⟨_, h1, hs⟩⟩
  · rintro ⟨c', tps', tps0, ks, vs', e, hc, hk, hs⟩
    obtain ⟨ws, r, hs⟩ := vks_rep.mp hs
    exact ⟨_, .adt r, Own.vk_adt_iff.mpr ⟨c', tps', tps0, ks, vs', e, hc, hk, hs⟩⟩

/-- What a value of a datatype is lowered to: a construction as `vk_adt_iff` says. -/
theorem vk_data_inv {s : Id} {v v' : Value} (h : VK K C (.data s) v v' CT) :
    ∃ c tps vs c' tps' tps0 ks vs', v = .ADTV c tps vs ∧ v' = .ADTV c' tps' vs' ∧
      K c tps0 = some c' ∧ K.kinds c tps0 = some (s, ks) ∧ VKs K C ks (C.rep c tps vs) vs' CT := by
  have h0 := h
  obtain ⟨w, h1, h2⟩ := h
  cases Own.vk_data.mp h2 with
  | mk _ _ _ =>
    cases h1 with
    | leaf hl => simp [isLeaf] at hl
    | adt _ => exact ⟨_, _, _, by
        obtain ⟨c', tps', tps0, ks, vs', e, h⟩ := vk_adt_iff.mp h0
        exact ⟨c', tps', tps0, ks, vs', rfl, e, h⟩⟩

theorem vk_mono (hC : CodesLe C C')
    (hA : ∀ h, CodesLe (codesAt CT h C) (codesAt CT' h C')) {k : LK} {v v' : Value}
    (h : VK K C k v v' CT) : VK K C' k v v' CT' :=
  let ⟨w, r, h⟩ := vk_rep.mp h
  vk_rep.mpr ⟨w, hC.rep ▸ r, Own.vk_mono hC hA h⟩

theorem vks_mono (hC : CodesLe C C')
    (hA : ∀ h, CodesLe (codesAt CT h C) (codesAt CT' h C')) {ks : List LK}
    {vs vs' : List Value} (h : VKs K C ks vs vs' CT) : VKs K C' ks vs vs' CT' :=
  let ⟨w, r, h⟩ := vks_rep.mp h
  vks_rep.mpr ⟨w, hC.rep ▸ r, Own.vks_mono hC hA h⟩

mutual
theorem anyR_of_vr {R : LK → Value → Value → Prop} : ∀ {v v' : Value}, VR K C v v' →
    ∃ w, RepV C.rep v w ∧ Own.AnyR K C R w v'
  | _, _, .prim h => ⟨_, .leaf (isLeaf_prim h), .prim h⟩
  | _, _, .adt h hs => let ⟨_, r, h'⟩ := anyRs_of_vrs hs; ⟨_, .adt r, .adt h h'⟩
  | _, _, .tuple hs => let ⟨_, r, h'⟩ := anyRs_of_vrs hs; ⟨_, .tuple r, .tuple h'⟩
  | _, _, .code h hb => ⟨_, .leaf rfl, .code h hb⟩
  | _, _, .prop p p' env env' => ⟨_, .leaf rfl, .prop p p' env env'⟩
theorem anyRs_of_vrs {R : LK → Value → Value → Prop} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    ∃ ws, RepVs C.rep vs ws ∧ Own.AnyRs K C R ws vs'
  | _, _, .nil => ⟨_, .nil, .nil⟩
  | _, _, .cons h hs =>
    let ⟨_, r1, h1⟩ := anyR_of_vr h
    let ⟨_, r2, h2⟩ := anyRs_of_vrs hs
    ⟨_, .cons r1 r2, .cons h1 h2⟩
end

/-- A value that is another up to the names of the constructors is so at any kind. -/
theorem vk_any_of_vr {v v' : Value} (h : VR K C v v') : VK K C .any v v' CT := anyR_of_vr h

/-- Primitive values are lowered to themselves at the kinds of any values. -/
theorem any_prim {v v' : Value} (h : VK K C .any v v' CT) (hp : IsPrim v = true) : v' = v := by
  obtain ⟨w, r, h⟩ := h
  cases repV_prim r hp
  exact Own.any_prim h hp

/-- A value of a kind of `LK.primLike` is lowered to itself. -/
theorem vk_primLike_eq {k : LK} (hk : k.primLike = true) {v v' : Value} (h : VK K C k v v' CT) :
    v' = v := by
  cases k <;> simp [LK.primLike] at hk <;> exact h.2

/-- Values of kinds of `LK.primLike` are lowered to themselves. -/
theorem vks_primLike_eq : ∀ {ks : List LK} {vs vs' : List Value}, ks.all LK.primLike = true →
      VKs K C ks vs vs' CT → vs' = vs
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h
  | k :: ks, v :: vs, v' :: vs', hk, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [VKs] at hv
    rw [vk_primLike_eq hk.1 hv.1, vks_primLike_eq hk.2 hv.2]

/-- A closure of the kind of a dispatcher has a code that `CT` accepts for it. -/
theorem vk_code_clo {g : Id} {v v' : Value} (h : VK K C (.code g) v v' CT) :
    ∃ ps b env j B, v = .ClosureV ps b env ∧ v' = .IntV j ∧ codesAt CT g C j = some B ∧
      B (.ClosureV ps b env) := by
  cases (h : Own.CodeR _ _ _) with
  | mk hj hb => exact ⟨_, _, _, _, _, rfl, rfl, hj, hb⟩

/-- A closure with a code that `CT` accepts for a dispatcher is of its kind. -/
theorem vk_code_of {g : Id} {ps : List Param} {b : Expr} {env : Env}
    {j : Int} {B : Value → Prop} (hj : codesAt CT g C j = some B) (hb : B (.ClosureV ps b env)) :
    VK K C (.code g) (.ClosureV ps b env) (.IntV j) CT := .mk hj hb

theorem vk_tuple_inv {ks : List LK} {vs : List Value} {t : Value}
    (h : VK K C (.tuple ks) (.TupleV vs) t CT) : ∃ vs', t = .TupleV vs' ∧ VKs K C ks vs vs' CT := by
  cases t <;> simp only [VK] at h
  exact ⟨_, rfl, h⟩

theorem vks_length : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' CT → vs.length = vs'.length ∧ ks.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    have := vks_length h.2
    simp [this.1, this.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

/-- `VK` at some codes of the dispatchers is `VK` without checking the codes. -/
theorem vk_all {k : LK} {v v' : Value} (h : VK K C k v v' CT) : VK K C k v v' :=
  vk_mono (codesLe_refl _) (fun g => by rw [codesAt_all]; exact codesAt_le _ _ _) h

/-- `vk_all` of each value. -/
theorem vks_all {ks : List LK} {vs vs' : List Value} (h : VKs K C ks vs vs' CT) :
    VKs K C ks vs vs' :=
  vks_mono (codesLe_refl _) (fun g => by rw [codesAt_all]; exact codesAt_le _ _ _) h

/-- A value of a kind that is in another relates to its lowered value at both. -/
theorem vk_sub {k k' : LK} (hs : Sub k k' = true) {v v' : Value} (h : VK K C k v v' CT) :
    VK K C k' v v' CT :=
  let ⟨w, r, h⟩ := vk_rep.mp h
  vk_rep.mpr ⟨w, r, Own.vk_sub hs h⟩

theorem vks_sub {ks ks' : List LK} (hs : Subs ks ks' = true) {vs vs' : List Value}
    (h : VKs K C ks vs vs' CT) : VKs K C ks' vs vs' CT :=
  let ⟨w, r, h⟩ := vks_rep.mp h
  vks_rep.mpr ⟨w, r, Own.vks_sub hs h⟩

/-- A tuple of components of any kinds is of any kind. -/
theorem vks_any {ks : List LK} (hs : SubAny ks = true) {vs vs' : List Value}
    (h : VKs K C ks vs vs' CT) : VK K C .any (.TupleV vs) (.TupleV vs') CT :=
  let ⟨_, r, h⟩ := vks_rep.mp h
  ⟨_, .tuple r, .tuple (Own.vks_any hs h)⟩

/-- The operands of the operations on numbers relate as any values do (`opK`). -/
theorem vk_opK (S : LSig) {v v' : Value} (h : VK K C (opK S) v v' CT) : VK K C .any v v' CT :=
  vk_sub (sub_opK S) h

theorem vk_sK (S : LSig) (w : Int) {v v' : Value} (h : VK K C (sK S w) v v' CT) :
    VK K C .any v v' CT := vk_sub (sub_sK S w) h

theorem vk_zeroK (S : LSig) {v v' : Value} (h : VK K C (zeroK S) v v' CT) :
    VK K C .any v v' CT := vk_sub (by unfold zeroK; split <;> rfl) h

end Rel

mutual
/-- What a value of any kind is lowered to, over the relation `R` of the values of collections: a
primitive value to itself, and a construction or a tuple to one of components that are related,
those of its representative for a construction. -/
inductive AnyR (K : CMap) (C : Codes) (R : LK → Value → Value → Prop) : Value → Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : AnyR K C R v v
  | adt {c c' : Id} {tps tps' tps0 : List Ty} {vs vs' : List Value} (h : K c tps0 = some c')
      (hs : AnyRs K C R (C.rep c tps vs) vs') : AnyR K C R (.ADTV c tps vs) (.ADTV c' tps' vs')
  | tuple {vs vs' : List Value} (hs : AnyRs K C R vs vs') : AnyR K C R (.TupleV vs) (.TupleV vs')
  | code {ps : List Param} {body : Expr} {env : Env} {j : Int} {B : Value → Prop}
      (h : C j = some B) (hb : B (.ClosureV ps body env)) :
      AnyR K C R (.ClosureV ps body env) (.IntV j)
  | prop (p p' : Expr) (env env' : Env) : AnyR K C R (.PropV p env) (.PropV p' env')
  | kind {k : LK} {v v' : Value} (hk : k.coll = true) (ht : k.tabFree = true) (h : R k v v') :
      AnyR K C R v v'
inductive AnyRs (K : CMap) (C : Codes) (R : LK → Value → Value → Prop) :
    List Value → List Value → Prop where
  | nil : AnyRs K C R [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : AnyR K C R v v') (hs : AnyRs K C R vs vs') :
      AnyRs K C R (v :: vs) (v' :: vs')
end

/-- A construction of the datatype `s` is lowered to one of the constructor of `K`, of what the
fields of its representative are lowered to at the kinds of the fields of the constructor. -/
inductive DataR (K : CMap) (C : Codes) (R : LK → Value → Value → Prop) (s : Id) :
    Value → Value → Prop where
  | mk {c c' : Id} {tps tps' tps0 : List Ty} {ks : List LK} {vs vs' : List Value}
      (hc : K c tps0 = some c') (hk : K.kinds c tps0 = some (s, ks))
      (hs : Own.Rels R ks (C.rep c tps vs) vs') :
      DataR K C R s (.ADTV c tps vs) (.ADTV c' tps' vs')

section Rel
variable {K : CMap} {C : Codes} {CT : DCodes}

mutual
theorem anyR_of_own : ∀ {w v' : Value}, Own.AnyR K C (fun k v v' => Own.VK K C k v v' CT) w v' →
    ∀ {v : Value}, RepV C.rep v w → AnyR K C (fun k v v' => VK K C k v v' CT) v v'
  | _, _, .prim h, _, r => by
    cases r with
    | leaf => exact .prim h
    | adt | tuple | set | map => simp [IsPrim] at h
  | _, _, .adt h hs, _, r => by
    cases r with
    | leaf hl => simp [isLeaf] at hl
    | adt r => exact .adt h (anyRs_of_own hs r)
  | _, _, .tuple hs, _, r => by
    cases r with
    | leaf hl => simp [isLeaf] at hl
    | tuple r => exact .tuple (anyRs_of_own hs r)
  | _, _, .code h hb, _, r => by cases r; exact .code h hb
  | _, _, .prop p p' env env', _, r => by cases r; exact .prop p p' env env'
  | _, _, .kind hk ht h, _, r => .kind hk ht (vk_rep.mpr ⟨_, r, h⟩)
theorem anyRs_of_own : ∀ {ws vs' : List Value},
    Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) ws vs' →
    ∀ {vs : List Value}, RepVs C.rep vs ws → AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs'
  | _, _, .nil, _, r => by cases r; exact .nil
  | _, _, .cons h hs, _, r => by
    cases r with
    | cons r rs => exact .cons (anyR_of_own h r) (anyRs_of_own hs rs)
end

mutual
theorem own_of_anyR : ∀ {v v' : Value}, AnyR K C (fun k v v' => VK K C k v v' CT) v v' →
    ∃ w, RepV C.rep v w ∧ Own.AnyR K C (fun k v v' => Own.VK K C k v v' CT) w v'
  | _, _, .prim h => ⟨_, .leaf (isLeaf_prim h), .prim h⟩
  | _, _, .adt h hs => let ⟨_, r, h'⟩ := own_of_anyRs hs; ⟨_, .adt r, .adt h h'⟩
  | _, _, .tuple hs => let ⟨_, r, h'⟩ := own_of_anyRs hs; ⟨_, .tuple r, .tuple h'⟩
  | _, _, .code h hb => ⟨_, .leaf rfl, .code h hb⟩
  | _, _, .prop p p' env env' => ⟨_, .leaf rfl, .prop p p' env env'⟩
  | _, _, .kind hk ht h => let ⟨_, r, h'⟩ := vk_rep.mp h; ⟨_, r, .kind hk ht h'⟩
theorem own_of_anyRs : ∀ {vs vs' : List Value}, AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs' →
    ∃ ws, RepVs C.rep vs ws ∧ Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) ws vs'
  | _, _, .nil => ⟨_, .nil, .nil⟩
  | _, _, .cons h hs =>
    let ⟨_, r1, h1⟩ := own_of_anyR h
    let ⟨_, r2, h2⟩ := own_of_anyRs hs
    ⟨_, .cons r1 r2, .cons h1 h2⟩
end

theorem vk_any {v v' : Value} :
    VK K C .any v v' CT ↔ AnyR K C (fun k v v' => VK K C k v v' CT) v v' :=
  ⟨fun ⟨_, r, h⟩ => anyR_of_own (Own.vk_any.mp h) r,
    fun h => let ⟨w, r, h⟩ := own_of_anyR h; ⟨w, r, Own.vk_any.mpr h⟩⟩

theorem vks_rels : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' CT ↔ Own.Rels (fun k v v' => VK K C k v v' CT) ks vs vs'
  | [], [], [] => Iff.rfl
  | _ :: _, _ :: _, _ :: _ => and_congr Iff.rfl vks_rels
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => Iff.rfl

theorem vk_data {s : Id} {v v' : Value} :
    VK K C (.data s) v v' CT ↔ DataR K C (fun k v v' => VK K C k v v' CT) s v v' := by
  constructor
  · intro h
    obtain ⟨c, tps, vs, c', tps', tps0, ks, vs', rfl, rfl, hc, hk, hs⟩ := vk_data_inv h
    exact .mk hc hk (vks_rels.mp hs)
  · rintro ⟨hc, hk, hs⟩
    exact vk_adt_iff.mpr ⟨_, _, _, _, _, rfl, hc, hk, vks_rels.mpr hs⟩

/-- Values of any kinds are lowered as any values are. -/
theorem vks_anyRs {ks : List LK} (hs : SubAny ks = true) {vs vs' : List Value}
    (h : VKs K C ks vs vs' CT) : AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs' :=
  let ⟨_, r, h⟩ := vks_rep.mp h
  anyRs_of_own (Own.anyRs_mono (codesLe_refl C) (fun _ _ _ => Own.vk_iff_vkw.mpr)
    (Own.vks_any hs h)) r

end Rel

/-- `Γ` where the variable `x` is `o`. -/
def bindCtx (Γ : Id → Option (Expr × LK)) (x : Id) (o : Option (Expr × LK)) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then o else Γ z

/-- The argument of the field `sel` among the arguments `args` of a construction whose fields
are `fields`. -/
def pick : List Param → List Expr → Id → Option Expr
  | .Param f _ :: fs, a :: as, sel => if f = sel then some a else pick fs as sel
  | _, _, _ => none

/-- The fields `fields` select no field of a quotient, which the input's graph may answer. -/
def LSig.plainFields (S : LSig) (fields : List Param) : Bool :=
  fields.all fun | .Param f _ => !S.quotf f

theorem LSig.plainFields_pick {S : LSig} : ∀ {fields : List Param} {args : List Expr} {f : Id}
    {a : Expr}, S.plainFields fields = true → pick fields args f = some a → S.quotf f = false
  | .Param g _ :: fs, b :: bs, f, a, h, hp => by
    simp only [LSig.plainFields, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [pick] at hp
    split at hp
    · next he => subst he; exact h.1
    · exact LSig.plainFields_pick (fields := fs) (args := bs) (by simpa [LSig.plainFields] using h.2) hp
  | [], _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, hp => by simp [pick] at hp

/-- A test, whose value is a Boolean wherever it has one: a comparison, an equality, a negation, or
a test of membership or inclusion in a set. -/
def testShaped : Expr → Bool
  | .GreaterEquals _ _ | .GreaterThan _ _ | .LessEquals _ _ | .LessThan _ _ | .Equals _ _
  | .Not _ | .ElementOfSet _ _ | .SubsetOf _ _ => true
  | _ => false

/-- Whether `e` is `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h
  split at h
  · rfl
  · cases h

/-- The conjunction of `es` without its conjuncts `true`, as Inox simplifies it: a test alone is the
conjunction. -/
def conjOf (es : List Expr) : Expr :=
  match es.filter (fun e => !isTrueLit e) with
  | [x] => if testShaped x then x else .And [x]
  | es' => .And es'

/-- The body `e` of the invariant of a construction of the constructor `c`, of the parameter `p`,
where the selection of each field of `p` is the argument `args` of the construction of the fields
`fields`, whether `p` is of a constructor is whether it is `c`, and a conditional on a literal is
its branch, the conjuncts `true` are left out (`conjOf`), `n` deep, for the bodies that don't depend on
the types: no constructions, lets or calls with type arguments, and no other variables. The operations
on the sets, maps, tuples and function values that the fields hold are read as the lowering reads them. -/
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
    | .And es => (es.mapM r).map conjOf
    | .Or es =>
      match es.mapM r with
      | some [.BooleanLiteral false, x] => if testShaped x then some x else some (.Or [.BooleanLiteral false, x])
      | o => o.map .Or
    | .FunctionInvocation f [] es => (es.mapM r).map (.FunctionInvocation f [])
    -- the operations on the sets, maps, tuples and function values that fields hold
    | .ElementOfSet a b => (r a).bind fun a' => (r b).map (.ElementOfSet a' ·)
    | .SubsetOf a b => (r a).bind fun a' => (r b).map (.SubsetOf a' ·)
    | .SetAdd a b => (r a).bind fun a' => (r b).map (.SetAdd a' ·)
    | .SetUnion a b => (r a).bind fun a' => (r b).map (.SetUnion a' ·)
    | .SetIntersection a b => (r a).bind fun a' => (r b).map (.SetIntersection a' ·)
    | .SetDifference a b => (r a).bind fun a' => (r b).map (.SetDifference a' ·)
    | .MapApply a b => (r a).bind fun a' => (r b).map (.MapApply a' ·)
    | .MapUpdated a b d => (r a).bind fun a' => (r b).bind fun b' => (r d).map (.MapUpdated a' b' ·)
    | .TupleSelect a i => match r a with
      | some (.Tuple _) => none
      | ra => ra.map (.TupleSelect · i)
    | .Application f es => (r f).bind fun f' => (es.mapM r).map (.Application f')
    | _ => none

/-- The integer that `e` is in the body of the invariant of a construction, as `instInv` reads it: a literal,
or the selection of a field of `p` whose argument is a literal. -/
def intVal (p : Id) (fields : List Param) (args : List Expr) : Expr → Option Int
  | .IntegerLiteral i => some i
  | .ADTSelector (.Variable q) f => if q = p then match pick fields args f with
      | some (.IntegerLiteral i) => some i
      | _ => none
    else none
  | _ => none

/-- The conjunction of the values that `r` gives the expressions, up to the first that is false. -/
def andVal (r : Expr → Option Bool) : List Expr → Option Bool
  | [] => some true
  | e :: es => match r e with
    | some true => andVal r es
    | some false => some false
    | none => none

/-- The disjunction of the values that `r` gives the expressions, up to the first that is true. -/
def orVal (r : Expr → Option Bool) : List Expr → Option Bool
  | [] => some false
  | e :: es => match r e with
    | some true => some true
    | some false => orVal r es
    | none => none

/-- The value of the body `e` of the invariant of a construction of the constructor `c`, of the parameter
`p`, where the arguments `args` of the fields `fields` decide it, `n` deep: whether `p` is of a constructor
is whether it is `c`, and the parts that a condition leaves out may select fields that `c` doesn't have.
Inox drops the check of an invariant that it simplifies to `true` so. -/
def invVal (c p : Id) (fields : List Param) (args : List Expr) : Nat → Expr → Option Bool
  | 0, _ => none
  | n + 1, e =>
    let r := invVal c p fields args n
    let i := intVal p fields args
    match e with
    | .BooleanLiteral b => some b
    | .Not a => (r a).map (!·)
    | .IsConstructor (.Variable q) d => if q = p then some (decide (d = c)) else none
    | .LessEquals a b => (i a).bind fun x => (i b).map fun y => decide (x ≤ y)
    | .LessThan a b => (i a).bind fun x => (i b).map fun y => decide (x < y)
    | .GreaterEquals a b => (i a).bind fun x => (i b).map fun y => decide (y ≤ x)
    | .GreaterThan a b => (i a).bind fun x => (i b).map fun y => decide (y < x)
    | .And es => andVal r es
    | .Or es => orVal r es
    | .Implies a b => match r a with
      | some true => r b
      | some false => some true
      | none => none
    | .IfExpr d a b => match r d with
      | some true => r a
      | some false => r b
      | none => none
    | _ => none

/-- The sort of the constructor `c` has no invariant, or one that all the values of `c` satisfy (`LSig.invHead`),
or one that holds of the construction of `es` whatever the values of its variables (`invVal`). -/
def LSig.invTrue (S : LSig) (c : Id) (es : List Expr) : Bool :=
  S.invHead c || (S.invs c).all fun (p, fields, B) => S.plainFields fields && invVal c p fields es 1000 B == some true

/-- `Γ` where the variable `x` is `true`. -/
def trueCtx (Γ : Id → Option (Expr × LK)) (x : Id) : Id → Option (Expr × LK) :=
  fun z => if z = x then some (.BooleanLiteral true, .bool) else Γ z

/-- `Γ` in the body of a universal quantifier of the parameter `x`, of the kind `k`, lowered to the
parameter `x'`: `x` itself, and the variables that `Γ` lowers to expressions in which `x'` isn't
free. -/
def forallCtx (Γ : Id → Option (Expr × LK)) (x x' : Id) (k : LK) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then some (.Variable x', k) else
    match Γ z with
    | some (a, k') => if occurs_free x' a then none else some (a, k')
    | none => none

/-- `Γ` in the body of a universal quantifier of the parameters `xs`, of the kinds `ks`, lowered
to the parameters `xs'`: `forallCtx` of each, the first outermost. -/
def forallsCtx (Γ : Id → Option (Expr × LK)) : List Id → List Id → List LK →
    Id → Option (Expr × LK)
  | x :: xs, x' :: xs', k :: ks => forallCtx (forallsCtx Γ xs xs' ks) x x' k
  | _, _, _ => Γ

/-- The primitive types whose values are lowered to themselves: the integers, the Booleans, the
reals, the strings and the unsigned bit-vectors of a positive width. -/
def keptTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType => true
  | .BVType false w => decide (0 < w)
  | _ => false

/-- The kind of the values of a type of `keptTy`. -/
def primK : Ty → LK
  | .BooleanType => .bool
  | .RealType => .real
  | .StringType => .str
  | .BVType s w => .bv s w
  | _ => .int

theorem primK_primLike (T : Ty) : (primK T).primLike = true := by cases T <;> rfl

theorem primK_sub (T : Ty) : Sub (primK T) .prim = true := by cases T <;> rfl

theorem primK_plain (T : Ty) : (primK T).plain = true := by cases T <;> rfl

/-- The parameters `ps` of a quantifier of the input and those, `ps'`, of the quantifier of the
query, of the kinds `ks`: each of `ps'` is of a type of `keptTy`, and the one of `ps` of the same
type, or of a type parameter that is that type at the instance `Θ`. -/
def PrimPs (Θ : List (Id × Ty)) : List Param → List Param → List LK → Prop
  | [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks =>
    (T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T') ∧
    (keptTy T' = true ∧ k = primK T') ∧ PrimPs Θ ps ps' ks
  | _, _, _ => False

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

/-- Whether the types `T` and `T'` of `keptTy` are the same. -/
def keptEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType
  | .StringType, .StringType => true
  | .BVType s w, .BVType s' w' => s == s' && w == w'
  | _, _ => false

theorem keptEq_eq {T T' : Ty} (h : keptEq T T' = true) : T' = T := by
  unfold keptEq at h
  split at h <;> simp_all

/-- Whether the type `T` of a parameter of the input is `T'`, of `keptTy`, itself or as a type
parameter at the instance `Θ`. -/
def isTyIn (Θ : List (Id × Ty)) (T T' : Ty) : Bool :=
  keptEq T T' || match T with
  | .TypeParameter a => match Θ.lookup a with
    | some U => keptEq U T'
    | none => false
  | _ => false

theorem isTyIn_spec {Θ : List (Id × Ty)} {T T' : Ty} (h : isTyIn Θ T T' = true) :
    T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T' := by
  simp only [isTyIn, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (keptEq_eq h)
  · split at h
    · next a =>
      split at h
      · next hl => exact .inr ⟨a, rfl, by rw [hl, keptEq_eq h]⟩
      · cases h
    · cases h

/-- The kinds of the parameters `ps'` of a quantifier of the query over types of `keptTy`, where
those of `ps` are of the same types at the instance `Θ`. -/
def primKs (Θ : List (Id × Ty)) : List Param → List Param → Option (List LK)
  | [], [] => some []
  | .Param _ T :: ps, .Param _ T' :: ps' =>
    if keptTy T' && isTyIn Θ T T' then (primKs Θ ps ps').map (primK T' :: ·) else none
  | _, _ => none

theorem primKs_spec {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK},
    primKs Θ ps ps' = some ks → PrimPs Θ ps ps' ks
  | [], [], ks, h => by simp only [primKs, Option.some.injEq] at h; subst h; trivial
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [primKs] at h
  | .Param _ T :: ps, .Param _ T' :: ps', ks, h => by
    simp only [primKs] at h
    split at h
    · next hT =>
      simp only [Bool.and_eq_true] at hT
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks0, h0, rfl⟩ := h
      exact ⟨isTyIn_spec hT.2, ⟨hT.1, rfl⟩, primKs_spec h0⟩
    · cases h

/-- The conjunction of the guards `gs`: the guard itself where there is one. -/
def andOfE : List Expr → Expr
  | [g] => g
  | gs => .And gs

/-- The calls of the typing symbols `gs` at the parameters `xs` that they guard. -/
def guardsE : List Id → List (Option Id) → List Expr
  | x :: xs, some g :: gs => .FunctionInvocation g [] [.Variable x] :: guardsE xs gs
  | _ :: xs, none :: gs => guardsE xs gs
  | _, _ => []

/-- The body `b` of a quantifier under the guards `gs`, or alone, where there are none. -/
def underGuards (gs : List Expr) (b : Expr) : Expr :=
  if gs.isEmpty then b else .Implies (andOfE gs) b

/-- The body `b` of a quantifier under the guards `gs`, as the premise of a proposition, where the body is
one (`p`), or of a Boolean. -/
def quantBody (p : Bool) (gs : List Expr) (b : Expr) : Expr :=
  if gs.isEmpty then b else if p then .PropImplies (andOfE gs) b else .Implies (andOfE gs) b

/-- What `e` has under the guards `gs` (`quantBody`). -/
def bodyUnder (p : Bool) (gs : List Expr) (e : Expr) : Option Expr :=
  if gs.isEmpty then some e else match e with
    | .PropImplies g b => if p && exprBeq g (andOfE gs) then some b else none
    | .Implies g b => if !p && exprBeq g (andOfE gs) then some b else none
    | _ => none

theorem bodyUnder_spec {p : Bool} {gs : List Expr} {e b : Expr} (h : bodyUnder p gs e = some b) :
    e = quantBody p gs b := by
  unfold bodyUnder at h
  unfold quantBody
  split at h
  · next hg => cases h; rw [ite_eq_left hg]
  next hg =>
  split at h
  · obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
    cases h
    simp only [Bool.and_eq_true] at hc
    simp only [hg, Bool.false_eq_true, ite_false, hc.1, ite_true, exprBeq_eq _ _ hc.2]
  · obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [hg, Bool.false_eq_true, ite_false, hc.1, exprBeq_eq _ _ hc.2]
  · cases h

/-- The parameters `ps` of a quantifier of the input and those, `ps'`, of the quantifier of the
query, of the kinds `ks`: as for `PrimPs`, or of a type that `qt` pairs with that of the query, the
kind and the function that guards the parameter, if any (`LSig.qtys`), at the instance `Θ` of the type
parameters. -/
def QuantPs (qt : Ty → Option (Ty × LK × Option Id)) (Θ : List (Id × Ty)) :
    List Param → List Param → List LK → List (Option Id) → Prop
  | [], [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks, g :: gs =>
    ((T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T') ∧ keptTy T' = true ∧
        k = primK T' ∧ g = none ∨
      boundTy Θ T = true ∧ qt (tyAt Θ T) = some (T', k, g)) ∧ QuantPs qt Θ ps ps' ks gs
  | _, _, _, _ => False

/-- The kinds of the parameters `ps'` of a quantifier of the query and the functions that guard them,
for the parameters `ps` of the one of the input (`QuantPs`). -/
def quantKsAt (qt : Ty → Option (Ty × LK × Option Id)) (Θ : List (Id × Ty)) :
    List Param → List Param → Option (List LK × List (Option Id))
  | [], [] => some ([], [])
  | .Param _ T :: ps, .Param _ T' :: ps' =>
    if keptTy T' && isTyIn Θ T T' then
      (quantKsAt qt Θ ps ps').map fun q => (primK T' :: q.1, none :: q.2)
    else if boundTy Θ T then match qt (tyAt Θ T) with
      | some (U, k, g) =>
        if tyBeq U T' then (quantKsAt qt Θ ps ps').map fun q => (k :: q.1, g :: q.2) else none
      | none => none
    else none
  | _, _ => none

theorem quantKsAt_spec {qt : Ty → Option (Ty × LK × Option Id)} {Θ : List (Id × Ty)} :
    ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      quantKsAt qt Θ ps ps' = some (ks, gs) → QuantPs qt Θ ps ps' ks gs
  | [], [], _, _, h => by simp only [quantKsAt, Option.some.injEq] at h; cases h; trivial
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [quantKsAt] at h
  | .Param _ T :: ps, .Param _ T' :: ps', ks, gs, h => by
    simp only [quantKsAt] at h
    split at h
    · next hT =>
      simp only [Bool.and_eq_true] at hT
      obtain ⟨⟨ks0, gs0⟩, h0, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨.inl ⟨isTyIn_spec hT.2, hT.1, rfl, rfl⟩, quantKsAt_spec h0⟩
    · split at h
      · next hb =>
        split at h
        · next U k g hq =>
          split at h
          · next he =>
            obtain ⟨⟨ks0, gs0⟩, h0, he'⟩ := Option.map_eq_some_iff.mp h
            cases he'
            cases tyBeq_eq _ _ he
            exact ⟨.inr ⟨hb, hq⟩, quantKsAt_spec h0⟩
          · cases h
        · cases h
      · cases h

/-- The variables of the body of a function that is inlined at a call of the arguments `es`:
each of its parameters `ps` whose argument is a variable is what that variable is. -/
def inlineCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr) :
    Id → Option (Expr × LK) :=
  fun p => match (ps.zip es).lookup p with
    | some (.Variable x) => Γ x
    | some (.IntegerLiteral i) => some (.IntegerLiteral i, .int)
    | _ => none

/-- `inlineCtx`, where `ω` says what the parameters whose arguments aren't variables or integers are
lowered to. -/
def argsCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr)
    (ω : Id → Option (Expr × LK)) : Id → Option (Expr × LK) :=
  fun p => (inlineCtx Γ ps es p).or (ω p)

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

/-- The structural equality of predicates (`exprBeq`). The depth is no longer used. -/
def predEq (_ : Nat) (e e' : Expr) : Bool := exprBeq e e'

theorem predEq_eq (n : Nat) (e e' : Expr) (h : predEq n e e' = true) : e = e' :=
  exprBeq_eq e e' h

/-- The structural equality of types (`tyBeq`). The depth is no longer used. -/
def tyEq (_ : Nat) (T T' : Ty) : Bool := tyBeq T T'

theorem tyEq_eq (n : Nat) (T T' : Ty) (h : tyEq n T T' = true) : T = T' := tyBeq_eq T T' h

/-- Whether two lists of parameters are the same. -/
def paramsEq (_ : Nat) (ps ps' : List Param) : Bool :=
  ps.length == ps'.length && (ps.zip ps').all fun p => paramEq1 tyBeq p.1 p.2

/-- The structural equality of expressions (`exprBeq`). The depth is no longer used. -/
def exprEq (_ : Nat) (e e' : Expr) : Bool := exprBeq e e'

theorem exprEq_eq (n : Nat) (e e' : Expr) (h : exprEq n e e' = true) : e = e' :=
  exprBeq_eq e e' h

theorem paramsEq_eq {n : Nat} {ps ps' : List Param} (h : paramsEq n ps ps' = true) :
    ps = ps' := by
  simp only [paramsEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact params_eq_of_all tyBeq_eq ps ps' h.1 h.2

/-- The constant `c` names the closures, of the kind `k`, of the expression `e`, a lambda or lets
around one: the lambda of `LSig.lams`, or one of `LSig.lamRens`, with the lets of `LSig.lamDefs`
around it, which names no type parameter, or an expression of `LSig.lamInst` that is this one where the
type parameters in scope are replaced by their types, as in the body of a function of these type
parameters. -/
def LSig.NamesLam (S : LSig) (c : Id) (e : Expr) (k : LK) : Prop :=
  ∃ ps0 b0, S.lams c = some (ps0, b0, k) ∧ ∃ q, (q = (ps0, b0) ∨ q ∈ S.lamRens c) ∧
    (Inox.TypeSubst.esubst Inox.TypeSubst.unitS e = e ∧ e = letsE (S.lamDefs c) (.Lambda q.1 q.2) ∨
      S.lamInst e = true ∧ (∀ a u, S.tenv.lookup a = some u → erase u = u) ∧
      Inox.TypeSubst.esubst (Inox.TypeSubst.outS (Inox.TypeSubst.domS S.tenv)) e = e ∧
      Inox.TypeSubst.esubst (Inox.TypeSubst.instS S.tenv) e = letsE (S.lamDefs c) (.Lambda q.1 q.2))

/-- The kind of the closures of an expression that the constant `c` names (`LSig.NamesLam`). -/
def LSig.lamOf (S : LSig) (c : Id) (e : Expr) : Option LK :=
  (S.lams c).bind fun (ps0, b0, k) =>
    let named (e : Expr) : Bool :=
      ((ps0, b0) :: S.lamRens c).any fun q => exprEq 1000 e (letsE (S.lamDefs c) (.Lambda q.1 q.2))
    if named e && exprEq 1000 (Inox.TypeSubst.esubst Inox.TypeSubst.unitS e) e || (!S.tenv.isEmpty && S.lamInst e && (S.tenv.all fun p => tyEq 1000 (erase p.2) p.2) &&
        named (Inox.TypeSubst.esubst (Inox.TypeSubst.instS S.tenv) e) &&
        exprEq 1000 (Inox.TypeSubst.esubst (Inox.TypeSubst.outS (Inox.TypeSubst.domS S.tenv)) e) e)
    then some k else none

theorem LSig.lamOf_spec {S : LSig} {c : Id} {e : Expr} {k : LK}
    (h : S.lamOf c e = some k) : S.NamesLam c e k := by
  obtain ⟨⟨ps0, b0, k0⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  have named : ∀ {e : Expr}, (((ps0, b0) :: S.lamRens c).any fun q =>
      exprEq 1000 e (letsE (S.lamDefs c) (.Lambda q.1 q.2))) = true →
      ∃ q, (q = (ps0, b0) ∨ q ∈ S.lamRens c) ∧ e = letsE (S.lamDefs c) (.Lambda q.1 q.2) := by
    intro e ha
    obtain ⟨q, hm, he⟩ := List.any_eq_true.mp ha
    exact ⟨q, by simpa using hm, exprEq_eq _ _ _ he⟩
  split at h
  · next ha =>
    cases h
    rw [Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · rw [Bool.and_eq_true] at ha
      obtain ⟨q, hq, he⟩ := named ha.1
      exact ⟨ps0, b0, hl, q, hq, .inl ⟨exprEq_eq _ _ _ ha.2, he⟩⟩
    · simp only [Bool.and_eq_true, List.all_eq_true] at ha
      obtain ⟨⟨⟨⟨-, hi⟩, ht⟩, hn⟩, hx⟩ := ha
      obtain ⟨q, hq, he⟩ := named hn
      exact ⟨ps0, b0, hl, q, hq, .inr ⟨hi, fun a u hu => tyEq_eq _ _ _ (ht _ (lookup_tenv_mem hu)),
        exprEq_eq _ _ _ hx, he⟩⟩
  · cases h

/-- The lets around a lambda, and the lambda. -/
def peelLets : Expr → List (Id × Expr) × Expr
  | .Let x a b => ((x, a) :: (peelLets b).1, (peelLets b).2)
  | e => ([], e)

theorem peelLets_eq (e : Expr) : letsE (peelLets e).1 (peelLets e).2 = e := by
  fun_induction peelLets e with
  | case1 x a b ih =>
    simp only [letsE] at ih
    simp only [letsE, List.foldr_cons, ih]
  | case2 => rfl

theorem isLetsLam_letsE (ps : List Param) (b : Expr) : ∀ ds : List (Id × Expr),
    isLetsLam (letsE ds (.Lambda ps b)) = true
  | [] => rfl
  | _ :: ds => isLetsLam_letsE ps b ds

theorem peelLets_lam (e : Expr) (h : isLetsLam e = true) :
    ∃ ps b, (peelLets e).2 = .Lambda ps b := by
  fun_induction peelLets e with
  | case1 x a b ih => exact ih h
  | case2 e hn =>
    cases e <;> first | exact ⟨_, _, rfl⟩ | cases h | exact absurd rfl (hn _ _ _)

theorem isLetsLam_esubst (σ : Id → Option Ty) (e : Expr) :
    isLetsLam (Inox.TypeSubst.esubst σ e) = isLetsLam e := by
  fun_induction peelLets e with
  | case1 x a b ih => simpa only [Inox.TypeSubst.esubst, isLetsLam] using ih
  | case2 e hn =>
    cases e <;> first | exact absurd rfl (hn _ _ _) | simp only [Inox.TypeSubst.esubst, isLetsLam]

/-- What a constant names is lets around a lambda. -/
theorem LSig.NamesLam.lets {S : LSig} {c : Id} {e : Expr} {k : LK} (h : S.NamesLam c e k) :
    ∃ ps b, e = letsE (peelLets e).1 (.Lambda ps b) := by
  have he : isLetsLam e = true := by
    obtain ⟨_, _, _, q, _, ⟨_, h⟩ | ⟨_, _, _, h⟩⟩ := h
    · rw [h]; exact isLetsLam_letsE _ _ _
    · rw [← isLetsLam_esubst (Inox.TypeSubst.instS S.tenv), h]; exact isLetsLam_letsE _ _ _
  obtain ⟨ps, b, hb⟩ := peelLets_lam e he
  exact ⟨ps, b, by rw [← hb]; exact (peelLets_eq e).symm⟩

/-- The types `Ts` and `Ts'` are the same, position by position. -/
def tysEqB (Ts Ts' : List Ty) : Bool := tysBeq Ts Ts'

theorem tysEqB_eq {Ts Ts' : List Ty} (h : tysEqB Ts Ts' = true) : Ts = Ts' :=
  tysBeq_eq Ts Ts' h

/-- `TysAt`, as a check. -/
def tysAtB (Θ : List (Id × Ty)) (tps θ : List Ty) : Bool :=
  tysEqB (tps.map (tyAt Θ)) θ && boundTys Θ tps

theorem tysAt_of {Θ : List (Id × Ty)} {tps θ : List Ty} (h : tysAtB Θ tps θ = true) :
    TysAt Θ tps θ := by
  simp only [tysAtB, Bool.and_eq_true] at h
  exact ⟨tysEqB_eq h.1, h.2⟩

/-- The constructions of `c` with the type arguments `tps` are lowered to those of `c'`: at all type
arguments, or at those that `tps` are where the type parameters have the types of `S.tenv`. The
constructions of quotients are lowered to calls of functions (`LSig.absf`) instead, and the lowered input
only constructs the constructors of `LSig.builds`. -/
def LSig.CtorAt (S : LSig) (c : Id) (tps : List Ty) (c' : Id) : Prop :=
  S.quots c = false ∧ (S.ctors1 c = some c' ∨ (boundTys S.tenv tps = true ∧
    S.ctors c (erase_all (tps.map (tyAt S.tenv))) = some c')) ∧ S.builds c = true

/-- The constructor of `LSig.CtorAt`. -/
def LSig.ctorAt (S : LSig) (c : Id) (tps : List Ty) : Option Id :=
  if S.quots c || !S.builds c then none else match S.ctors1 c with
  | some c' => some c'
  | none => if boundTys S.tenv tps then S.ctors c (erase_all (tps.map (tyAt S.tenv)))
    else none

theorem ctorAt_spec {S : LSig} {c : Id} {tps : List Ty} {c' : Id} (h : S.ctorAt c tps = some c') :
    S.CtorAt c tps c' := by
  unfold LSig.ctorAt at h
  split at h
  · cases h
  next hq =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hq
  refine ⟨by simpa using hq.1, ?_, hq.2⟩
  split at h
  · next hc => cases h; exact .inl hc
  · split at h
    · next hc => exact .inr ⟨hc, h⟩
    · cases h

/-- `LSig.CtorAt`, as a check. -/
def LSig.ctorAtB (S : LSig) (c : Id) (tps : List Ty) (c' : Id) : Bool :=
  !S.quots c && (S.ctors1 c == some c' || (boundTys S.tenv tps &&
    S.ctors c (erase_all (tps.map (tyAt S.tenv))) == some c')) && S.builds c

theorem ctorAtB_spec {S : LSig} {c c' : Id} {tps : List Ty} (h : S.ctorAtB c tps c' = true) :
    S.CtorAt c tps c' := by
  simp only [LSig.ctorAtB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The function of `LSig.absf` that the constructions of a quotient with the type arguments `tps` are
lowered to calls of, where `S.tenv` gives their type parameters types (`boundTys`). -/
def LSig.absAt (S : LSig) (c : Id) (tps : List Ty) : Option (Id × Id × LK) :=
  if boundTys S.tenv tps then S.absf c (erase_all (tps.map (tyAt S.tenv))) else none

theorem absAt_spec {S : LSig} {c : Id} {tps : List Ty} {r : Id × Id × LK}
    (h : S.absAt c tps = some r) : boundTys S.tenv tps = true ∧
      S.absf c (erase_all (tps.map (tyAt S.tenv))) = some r := by
  unfold LSig.absAt at h
  split at h
  · next hc => exact ⟨hc, h⟩
  · cases h

/-- The instance of the constructions of `c` with the type arguments `tps`, where `S.tenv` gives
their type parameters types (`boundTys`), and the kinds of its fields. -/
def LSig.kindsAt (S : LSig) (c : Id) (tps : List Ty) : Option (Id × List LK) :=
  if boundTys S.tenv tps then S.kinds c (erase_all (tps.map (tyAt S.tenv))) else none

theorem kindsAt_spec {S : LSig} {c : Id} {tps : List Ty} {r : Id × List LK}
    (h : S.kindsAt c tps = some r) : boundTys S.tenv tps = true ∧
      S.kinds c (erase_all (tps.map (tyAt S.tenv))) = some r := by
  unfold LSig.kindsAt at h
  split at h
  · next hc => exact ⟨hc, h⟩
  · cases h

/-- The types of the type parameters in the body of the function `f` that the lowering inlines,
where it is called with the type arguments `tps` and the type parameters in scope have the types
`Θ`: of its own, unless `Θ` doesn't tell the type arguments, and those of the input
(`LSig.scope`). -/
def LSig.inlEnv (S : LSig) (Θ : List (Id × Ty)) (f : Id) (tps : List Ty) : List (Id × Ty) :=
  match S.inlT f with
  | some tparams =>
    (S.scope (if tysAtB Θ tps (tps.map (tyAt Θ)) then some (tps.map (tyAt Θ)) else none) tparams).tenv
  | none => []

/-- The function that the calls of `f` with the type arguments `tps` are lowered to calls of, with
the kinds of its parameters and of its result: whatever the type arguments, or at the instance
that they are of. -/
def LSig.funAt (S : LSig) (f : Id) (tps : List Ty) : Option (Id × List LK × LK) :=
  match S.funs f none with
  | some r => some r
  | none =>
    if tysAtB S.tenv tps (tps.map (tyAt S.tenv)) then S.funs f (some (tps.map (tyAt S.tenv)))
    else none

theorem funAt_spec {S : LSig} {f : Id} {tps : List Ty} {r : Id × List LK × LK}
    (h : S.funAt f tps = some r) :
    ∃ o, S.funs f o = some r ∧ ∀ θ, o = some θ → TysAt S.tenv tps θ := by
  unfold LSig.funAt at h
  split at h
  · next hr => cases h; exact ⟨none, hr, by simp⟩
  · split at h
    · next hc => exact ⟨_, h, fun θ hθ => by cases hθ; exact tysAt_of hc⟩
    · cases h

/-- The functions of `S.unintsT` that the calls of the uninterpreted function `f` with the type
arguments `tps`, which have no refinements at the instance, are lowered to calls of. -/
def LSig.unintAt (S : LSig) (f : Id) (tps : List Ty) : Option (Id × Id) :=
  if tysAtB S.tenv tps (tps.map (tyAt S.tenv)) &&
      tysEqB (erase_all (tps.map (tyAt S.tenv))) (tps.map (tyAt S.tenv)) then
    S.unintsT f (tps.map (tyAt S.tenv))
  else none

theorem unintAt_spec {S : LSig} {f : Id} {tps : List Ty} {r : Id × Id}
    (h : S.unintAt f tps = some r) : ∃ θ, S.unintsT f θ = some r ∧ TysAt S.tenv tps θ ∧
      erase_all θ = θ := by
  unfold LSig.unintAt at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact ⟨_, h, tysAt_of hc.1, tysEqB_eq hc.2⟩
  · cases h

/-- What the calls of the uninterpreted function `f` without parameters are lowered to at the type
arguments `tps`, which have no refinements at the instance (`LSig.uconst`). -/
def LSig.uconstAt (S : LSig) (f : Id) (tps : List Ty) : Option (Id × Id) :=
  if tysAtB S.tenv tps (tps.map (tyAt S.tenv)) &&
      tysEqB (erase_all (tps.map (tyAt S.tenv))) (tps.map (tyAt S.tenv)) then
    S.uconst f (tps.map (tyAt S.tenv))
  else none

theorem uconstAt_spec {S : LSig} {f : Id} {tps : List Ty} {r : Id × Id}
    (h : S.uconstAt f tps = some r) : ∃ θ, S.uconst f θ = some r ∧ TysAt S.tenv tps θ ∧
      erase_all θ = θ := by
  unfold LSig.uconstAt at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact ⟨_, h, tysAt_of hc.1, tysEqB_eq hc.2⟩
  · cases h

/-- `uconstAt` with the types of the type arguments at the instance. -/
theorem uconstAt_at {S : LSig} {f : Id} {tps : List Ty} {r : Id × Id}
    (h : S.uconstAt f tps = some r) : S.uconst f (tps.map (tyAt S.tenv)) = some r ∧
      TysAt S.tenv tps (tps.map (tyAt S.tenv)) ∧
      erase_all (tps.map (tyAt S.tenv)) = tps.map (tyAt S.tenv) := by
  unfold LSig.uconstAt at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact ⟨h, tysAt_of hc.1, tysEqB_eq hc.2⟩
  · cases h

/-- The calls of the uninterpreted function `f` at the type arguments `θ` are lowered to applications
of the function value `c`, by calls of `g`. -/
def LSig.UnintAt (S : LSig) (f : Id) (θ : List Ty) (c g : Id) : Prop :=
  (θ = [] ∧ S.unints f = some (c, g)) ∨ S.unintsT f θ = some (c, g)

/-- What the calls of the uninterpreted function `f` with the type arguments `tps` are lowered to
applications of (`UnintAt`), with the types of the type arguments at the instance. -/
def LSig.unintOf (S : LSig) (f : Id) (tps : List Ty) : Option (List Ty × Id × Id) :=
  match (if tps.isEmpty then S.unints f else none) with
  | some r => some ([], r)
  | none => (S.unintAt f tps).map fun r => (tps.map (tyAt S.tenv), r)

theorem unintOf_spec {S : LSig} {f : Id} {tps θ : List Ty} {c g : Id}
    (h : S.unintOf f tps = some (θ, c, g)) :
    S.UnintAt f θ c g ∧ TysAt S.tenv tps θ ∧ erase_all θ = θ := by
  unfold LSig.unintOf at h
  split at h
  · next r hr =>
    cases h
    split at hr
    · next he =>
      rw [List.isEmpty_iff] at he
      subst he
      exact ⟨.inl ⟨rfl, hr⟩, ⟨rfl, rfl⟩, rfl⟩
    · cases hr
  · obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨θ', hu, ht, hte⟩ := unintAt_spec hr
    obtain rfl := ht.1
    exact ⟨.inr hu, ht, hte⟩

/-- The refinement of the results of the uninterpreted function `f` at the type arguments `θ`:
its parameters and its result, and the refinement. -/
def LSig.uref (S : LSig) (f : Id) (θ : List Ty) : Option (List Id × Id × Expr) :=
  (S.urefs.find? fun q => q.1.1 == f && tysEqB q.1.2 θ).map (·.2)

theorem uref_mem {S : LSig} {f : Id} {θ : List Ty} {x : List Id × Id × Expr}
    (h : S.uref f θ = some x) : ((f, θ), x) ∈ S.urefs := by
  obtain ⟨⟨⟨f', θ'⟩, y⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, hθ⟩ := hp
  obtain rfl := tysEqB_eq hθ
  exact List.mem_of_find?_eq_some hq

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

/-- `kids`, and those of the operations on sets, bags and maps. -/
def collKids : Expr → Option (Nat × List Expr)
  | .FiniteSet es _ => some (33, es)
  | .SetAdd s a => some (34, [s, a])
  | .ElementOfSet a s => some (35, [a, s])
  | .SubsetOf a b => some (36, [a, b])
  | .SetIntersection a b => some (37, [a, b])
  | .SetUnion a b => some (38, [a, b])
  | .SetDifference a b => some (39, [a, b])
  | .FiniteBag ps _ => some (40, ps.flatMap fun | .ExprPair a b => [a, b])
  | .BagAdd s a => some (41, [s, a])
  | .MultiplicityInBag a s => some (42, [a, s])
  | .BagIntersection a b => some (43, [a, b])
  | .BagUnion a b => some (44, [a, b])
  | .BagDifference a b => some (45, [a, b])
  | .FiniteMap ps d _ _ => some (46, d :: ps.flatMap fun | .ExprPair a b => [a, b])
  | .MapApply m k => some (47, [m, k])
  | .MapUpdated m k v => some (48, [m, k, v])
  | .MapMerge a b c => some (49, [a, b, c])
  | e => kids e

/-- Whether the expression has a lambda, `n` deep. -/
def hasLam : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e with
    | .Lambda _ _ => true
    | .Let _ a b => hasLam n a || hasLam n b
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => hasLam n a
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => es.any (hasLam n)
    | .Application f es => hasLam n f || es.any (hasLam n)
    | e => match collKids e with
      | some (_, es) => es.any (hasLam n)
      | none => false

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
    | .Application f es, .FunctionInvocation _ _ es' | .Application f es, .UninterpretedCall _ _ es' =>
      all (f :: es) es'
    | .UninterpretedCall _ _ es, .FunctionInvocation _ _ es' =>
      if es'.length = es.length + 1 then all es es'.tail else all es es'
    | .UninterpretedCall _ _ es, .UninterpretedCall _ _ es' => all es es'
    | .Application f es, .Application f' es' => all (f :: es) (f' :: es')
    | .ADT _ _ es, .ADT _ _ es' => all es es'
    | .IsConstructor a _, .IsConstructor a' _ => findVar x n a a'
    | .ADTSelector a _, .ADTSelector a' _ | .TupleSelect a _, .ADTSelector a' _
    | .TupleSelect a _, .TupleSelect a' _ => findVar x n a a'
    | .Plus a b, .Plus a' (.Plus b' (.IntegerLiteral 0)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.IntegerLiteral 1)) => all [a, b] [a', b']
    | .Plus a b, .Plus a' (.Plus b' (.FractionLiteral 0 _)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.FractionLiteral _ _)) => all [a, b] [a', b']
    | e, e' =>
      match collKids e, collKids e' with
      | some (i, es), some (j, es') => if i == j then all es es' else none
      | _, _ => none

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

mutual
/-- The kind that values of the closed type `T` are lowered at. -/
def kindOfTy (S : LSig) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .BVType s w => some (if s then .sbv w else .bv false w)
  | .StringType => some .str
  | .CharType => some .char
  | .UnitType => some .unit
  | .FPType e s => some (.fp e s)
  | .RoundingModeType => some .rm
  | .TypeParameter a => (S.wraps a).map fun (c, _) => .wrap (a, c)
  | .ADTType s tps => some (.data (S.instOf s (erase_all tps)))
  | .TupleType ts => (kindsOfTys S ts).map .tuple
  | .SetType A => (kindOfTy S A).map (.mset (closedErase A))
  | .MapType A B => (kindOfTy S A).bind fun k => (kindOfTy S B).map
      (.mmap (closedErase A) (closedErase B) k)
  | .RefinementType _ U _ => kindOfTy S U
  | .FunctionType Ts U => (S.cfn (erase (.FunctionType Ts U))).map .code
  | .PiType ps U => (S.cfn (erase (.PiType ps U))).map .code
  | .SigmaType ps U => (kindOfTy S U).bind fun k => (kindsOfPs S ps).map fun ks => .tuple (ks ++ [k])
  | _ => none
/-- `kindOfTy` of each type. -/
def kindsOfTys (S : LSig) : List Ty → Option (List LK)
  | [] => some []
  | t :: ts => (kindOfTy S t).bind fun k => (kindsOfTys S ts).map (k :: ·)
/-- `kindOfTy` of the type of each parameter. -/
def kindsOfPs (S : LSig) : List Param → Option (List LK)
  | [] => some []
  | .Param _ T :: ps => (kindOfTy S T).bind fun k => (kindsOfPs S ps).map (k :: ·)
end

/-- The kind that values of the type `T` are lowered at, where the type parameters have their
types in `S`. -/
def LSig.kindAt (S : LSig) (T : Ty) : Option LK := kindOfTy S (instTy S.tenv T)

mutual
/-- The kind of the values of the expression `e` of the input, where it is apparent: the checks
read it for operands that the kind of the result doesn't determine, and check the operands at
it. -/
def kindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option LK
  | .Variable x => (Γ x).map (·.2)
  | .IntegerLiteral _ => some .int
  | .BooleanLiteral _ => some .bool
  | .FractionLiteral _ _ => some .real
  | .StringLiteral _ => some .str
  | .CharLiteral _ => some .char
  | .UnitLiteral => some .unit
  | .FPLiteral e s _ => some (.fp e s)
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some .rm
  | .FunctionInvocation f tps es => match S.funAt f tps, es with
    | some (_, _, k), _ => some k
    -- a call of a function that reads the representation of a quotient
    | none, [a] => match kindOf S Γ a with
      | some (.data i) => (S.reads f i).map (·.2)
      | _ => none
    | none, _ => none
  | .Application f _ => match kindOf S Γ f with
    | some (.code g) | some (.fn g _) => (S.apps g).map (·.2)
    | _ => none
  | .UninterpretedCall f tps _ => match S.uconstAt f tps with
    | some (_, g) => (S.apps g).map (·.2)
    | none => (S.unintOf f tps).bind fun r => (S.apps r.2.2).map (·.2)
  | .ADT c tps _ => (S.kindsAt c tps).map fun p => .data p.1
  | .ADTSelector a f => match kindOf S Γ a with
    | some (.data i) => ((S.selReads f i).map (·.2)).orElse fun _ => S.fieldKinds i f
    | _ => (S.insts f).head?.bind (S.fieldKinds · f)
  | .Tuple es => (kindsOf S Γ es).map .tuple
  | .TupleSelect a i => match kindOf S Γ a with
    | some (.tuple ks) | some (.tupd _ ks) => nthK ks i
    | _ => none
  | .IfExpr _ a b => (kindOf S Γ a).orElse fun _ => kindOf S Γ b
  | .Let x a b => kindOf S (bindCtx Γ x ((kindOf S Γ a).map (.Variable x, ·))) b
  | .Assume _ b => kindOf S Γ b
  | .FiniteSet es T => (match S.kindAt T with
    | some e => some e
    | none => match es with
      | a :: _ => kindOf S Γ a
      | [] => none).map (.mset (closedErase (instTy S.tenv T)))
  | .SetAdd t a => (kindOf S Γ t).orElse fun _ => (kindOf S Γ a).map (.mset none)
  | .SetUnion t u | .SetIntersection t u | .SetDifference t u =>
    (kindOf S Γ t).orElse fun _ => kindOf S Γ u
  | .FiniteMap _ _ K V => S.kindAt (.MapType K V)
  | .MapApply m _ => match kindOf S Γ m with
    | some (.mmap _ _ _ w) => some w
    | _ => none
  | .MapUpdated m _ _ => kindOf S Γ m
  | .MapMerge _ a b => (kindOf S Γ a).orElse fun _ => kindOf S Γ b
  | _ => none
/-- `kindOf` of each expression, where all are apparent. -/
def kindsOf (S : LSig) (Γ : Id → Option (Expr × LK)) : List Expr → Option (List LK)
  | [] => some []
  | e :: es => (kindOf S Γ e).bind fun k => (kindsOf S Γ es).map (k :: ·)
end

/-- The instances that the value `a`, of which the constructor or the field `f` is read, may be
of: its instance, where `kindOf` finds it, or any that has `f`. -/
def LSig.instsOf (S : LSig) (Γ : Id → Option (Expr × LK)) (a : Expr) (f : Id) : List Id :=
  match kindOf S Γ a with
  | some (.data s) => [s]
  | _ => S.insts f

mutual
/-- The kind `k` without the stored types of its sets and of the values of its maps, which it is in.
The types of the keys of maps stay, since maps are only compared where these are known
(`eqLK`). -/
def LK.weak : LK → LK
  | .mset _ e => .mset none e.weak
  | .mmap A _ k w => .mmap A none k.weak w.weak
  | .tuple ks => .tuple (LK.weaks ks)
  | .tupd c ks => .tupd c (LK.weaks ks)
  | k => k
/-- `LK.weak` of each kind. -/
def LK.weaks : List LK → List LK
  | [] => []
  | k :: ks => k.weak :: LK.weaks ks
end

mutual
/-- The kinds of first-order values, whose normal forms the lowering keeps: those without function
values, of datatypes of `E`, with maps of a known type of keys that the program counts as infinite
whatever its sorts (`countless`), so that the semantics compares their defaults. -/
def foK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .prim | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _
  | .rm => true
  | .data s => E s
  | .mset _ e => foK E e
  | .mmap A _ k w => foK E k && A.any countless && foK E w
  | .tuple ks | .tupd _ ks => foKs E ks
  | _ => false
/-- `foK` of each kind. -/
def foKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => foK E k && foKs E ks
end


mutual
/-- The kinds of first-order values, maps of any known type of keys included: `foK` without its
condition on the keys of maps, which `cntK` keeps. -/
def fovK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .prim | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _
  | .rm => true
  | .data s => E s
  | .mset _ e => fovK E e
  | .mmap _ _ k w => fovK E k && fovK E w
  | .tuple ks | .tupd _ ks => fovKs E ks
  | _ => false
/-- `fovK` of each kind. -/
def fovKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => fovK E k && fovKs E ks
end

mutual
/-- The kinds whose maps, at any depth, have a known type of keys that the program counts as
infinite (`countless`): the condition of `foK` on maps. -/
def cntK : LK → Bool
  | .mset _ e => cntK e
  | .mmap A _ k w => A.any countless && cntK k && cntK w
  | .tuple ks | .tupd _ ks => cntKs ks
  | _ => true
/-- `cntK` of each kind. -/
def cntKs : List LK → Bool
  | [] => true
  | k :: ks => cntK k && cntKs ks
end

mutual
/-- `foK` is `fovK` with `cntK`. -/
theorem foK_eq {E : Id → Bool} : ∀ k : LK, foK E k = (fovK E k && cntK k)
  | .mset _ e => by simp only [foK, fovK, cntK]; exact foK_eq e
  | .mmap A _ k w => by
    simp only [foK, fovK, cntK, foK_eq k, foK_eq w]
    cases fovK E k <;> cases fovK E w <;> cases cntK k <;> cases cntK w <;> cases A.any countless <;> rfl
  | .tuple ks | .tupd _ ks => by simp only [foK, fovK, cntK]; exact foKs_eq ks
  | .data s => by simp [foK, fovK, cntK]
  | .int | .bool | .real | .bv _ _ | .prim | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _
  | .rm | .any | .code _ | .fn _ _ | .truth => by simp [foK, fovK, cntK]
theorem foKs_eq {E : Id → Bool} : ∀ ks : List LK, foKs E ks = (fovKs E ks && cntKs ks)
  | [] => rfl
  | k :: ks => by
    simp only [foKs, fovKs, cntKs, foK_eq k, foKs_eq ks]
    cases fovK E k <;> cases fovKs E ks <;> cases cntK k <;> cases cntKs ks <;> rfl
end

theorem fovK_of_foK {E : Id → Bool} {k : LK} (h : foK E k = true) : fovK E k = true := by
  rw [foK_eq] at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem fovKs_of_foKs {E : Id → Bool} {ks : List LK} (h : foKs E ks = true) : fovKs E ks = true := by
  rw [foKs_eq] at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem foK_of_fovK {E : Id → Bool} {k : LK} (h : fovK E k = true) (hc : cntK k = true) :
    foK E k = true := by
  rw [foK_eq, h, hc]; rfl

mutual
/-- The kinds of the elements of sets and of the keys of maps: those whose equality the lowering
keeps and whose values the equality of the semantics always compares, with maps of a known
`countless` type of keys. -/
def elK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _ | .rm => true
  | .data s => E s
  | .mset _ e => elK E e
  | .mmap A _ k w => elK E k && A.any countless && elK E w
  | .tuple ks => elKs E ks
  | _ => false
/-- `elK` of each kind. -/
def elKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => elK E k && elKs E ks
end

mutual
/-- The kinds of the elements of sets: those of `elK`, function values, and the sets, maps, tuples
and datatypes of `F` that hold them, where the keys of maps are of `elK`. -/
def clK (E F : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _ | .rm => true
  | .code _ => true
  | .data s => F s
  | .mset _ e => clK E F e
  | .mmap A _ k w => elK E k && A.any countless && clK E F w
  | .tuple ks => clKs E F ks
  | _ => false
/-- `clK` of each kind. -/
def clKs (E F : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => clK E F k && clKs E F ks
end

/-- The values of one constructor and one instance have the same type arguments. -/
def KindsFn (T : Id → List Ty → Option (Id × List LK)) : Prop :=
  ∀ {c s : Id} {tps tps' : List Ty} {ks ks' : List LK}, T c tps = some (s, ks) →
    T c tps' = some (s, ks') → tps = tps'

/-- The constructors of the datatypes of `E` have fields of kinds of elements. -/
def ElCtors (E : Id → Bool) (T : Id → List Ty → Option (Id × List LK)) : Prop :=
  KindsFn T ∧ ∀ c s tps ks, T c tps = some (s, ks) → E s = true → elKs E ks = true

/-- The datatypes of `E` are of `F`, and the constructors of those of `F` have fields of kinds of
`clK`. -/
def ClCtors (E F : Id → Bool) (T : Id → List Ty → Option (Id × List LK)) : Prop :=
  KindsFn T ∧ (∀ s, E s = true → F s = true) ∧
    ∀ c s tps ks, T c tps = some (s, ks) → F s = true → clKs E F ks = true

mutual
/-- The kinds of the values whose equality is lowered to the equality of what they are lowered to:
primitive values and function values, those of the kinds of `clK`, and tuples of such kinds. Where
the semantics compares two of them, the lowered program gives the same answer. -/
def eqLK (E F : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .prim | .str | .char | .unit | .wrap _
  | .sbv _ | .fp _ _ | .rm | .code _ => true
  | .data s => F s
  | .mset _ e => clK E F e
  | .mmap A _ k w => elK E k && A.any countless && clK E F w
  | .tuple ks | .tupd _ ks => eqLKs E F ks
  | _ => false
/-- `eqLK` of each kind. -/
def eqLKs (E F : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => eqLK E F k && eqLKs E F ks
end

mutual
theorem clK_eqLK {E F : Id → Bool} : ∀ {k : LK}, clK E F k = true → eqLK E F k = true
  | .tuple ks, h => clKs_eqLKs (ks := ks) h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ | .code _, _ => rfl
  | .data _, h | .mset _ _, h | .mmap _ _ _ _, h => h
  | .prim, h | .any, h | .fn _ _, h | .tupd _ _, h => by simp [clK] at h
theorem clKs_eqLKs {E F : Id → Bool} : ∀ {ks : List LK}, clKs E F ks = true → eqLKs E F ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [clKs, eqLKs, Bool.and_eq_true] at h ⊢; exact ⟨clK_eqLK h.1, clKs_eqLKs h.2⟩
end

mutual
/-- The kinds of `eqLK` whose values the semantics always compares: those without function values. -/
def eqLKt (E : Id → Bool) : LK → Bool
  | .prim => true
  | .tuple ks | .tupd _ ks => eqLKts E ks
  | .int | .bool | .real | .bv _ _ | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _ | .rm => true
  | .data s => E s
  | .mset _ e => elK E e
  | .mmap A _ k w => elK E k && A.any countless && elK E w
  | _ => false
/-- `eqLKt` of each kind. -/
def eqLKts (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => eqLKt E k && eqLKts E ks
end

/-- The kinds of the elements of sets that `S` builds: those of `clK`. An insertion compares the
elements without function values inside only, which doesn't get the input stuck. -/
def LSig.insOk (S : LSig) (k : LK) : Bool := clK S.eqSorts S.clSorts k

/-- The kinds of the elements of sets that `S` compares as their lowerings: those of `clK`. Under
partial functions, those that the semantics always compares, since comparing function values gets the
input stuck and not the lowered program, which compares their codes. Building a set of function
values and joining two compares none of them, so these need `clK` only. -/
def LSig.clOk (S : LSig) (k : LK) : Bool :=
  clK S.eqSorts S.clSorts k && (!S.isPartial || elK S.eqSorts k)

/-- The kinds of `eqLK`, and under partial functions those of `eqLKt` among them. -/
def LSig.eqOk (S : LSig) (k : LK) : Bool :=
  eqLK S.eqSorts S.clSorts k && (!S.isPartial || eqLKt S.eqSorts k)

theorem LSig.clOk_cl {S : LSig} {k : LK} (h : S.clOk k = true) :
    clK S.eqSorts S.clSorts k = true := (Bool.and_eq_true_iff.mp h).1

theorem LSig.clOk_el {S : LSig} {k : LK} (h : S.clOk k = true) (hp : S.isPartial = true) :
    elK S.eqSorts k = true := by
  simpa [hp] using (Bool.and_eq_true_iff.mp h).2

theorem LSig.eqOk_eq {S : LSig} {k : LK} (h : S.eqOk k = true) :
    eqLK S.eqSorts S.clSorts k = true := (Bool.and_eq_true_iff.mp h).1

theorem LSig.eqOk_t {S : LSig} {k : LK} (h : S.eqOk k = true) (hp : S.isPartial = true) :
    eqLKt S.eqSorts k = true := by
  simpa [hp] using (Bool.and_eq_true_iff.mp h).2

/-- Whether `a` is a variable of the kind `k` in `Γ`. -/
def varAt (Γ : Id → Option (Expr × LK)) (k : LK) : Expr → Bool
  | .Variable x => match Γ x with
    | some (_, k') => LK.eqB k' k
    | none => false
  | _ => false

theorem varAt_spec {Γ : Id → Option (Expr × LK)} {k : LK} {a : Expr} (h : varAt Γ k a = true) :
    ∃ x y, a = .Variable x ∧ Γ x = some (y, k) := by
  unfold varAt at h
  split at h
  · next x =>
    split at h
    · next y k' hx =>
      cases LK.eqB_eq _ _ h
      exact ⟨x, y, rfl, hx⟩
    · cases h
  · cases h

/-- `t` is a literal of the elements `es`, in the order in which it evaluates them: a finite set, or
an element added to the empty one. -/
def LitOf : Expr → List Expr → Prop
  | .FiniteSet es0 _, es => es0 = es
  | .SetAdd (.FiniteSet [] _) a, es => es = [a]
  | _, _ => False

/-- `AllRel`, as a check. -/
def allRelB (chk : Expr → Expr → Bool) : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => chk x y && allRelB chk xs ys
  | _, _ => false

theorem allRelB_spec {chk : Expr → Expr → Bool} : ∀ {es es' : List Expr},
    allRelB chk es es' = true → AllRel chk es es'
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [allRelB, Bool.and_eq_true] at h
    exact ⟨h.1, allRelB_spec h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [allRelB] at h

/-- `chk` relates the elements of the literal `t` to those of the finite set `t'`, position by
position. -/
def litArm (chk : Expr → Expr → Bool) : Expr → Expr → Bool
  | .FiniteSet es _, .FiniteSet es' _ => allRelB chk es es'
  | .SetAdd (.FiniteSet [] _) a, .FiniteSet [a'] _ => chk a a'
  | _, _ => false

theorem litArm_spec {chk : Expr → Expr → Bool} {t t' : Expr} (h : litArm chk t t' = true) :
    ∃ es es' T', LitOf t es ∧ flat t = some es ∧ t' = .FiniteSet es' T' ∧ AllRel chk es es' := by
  unfold litArm at h
  split at h
  · exact ⟨_, _, _, rfl, rfl, rfl, allRelB_spec h⟩
  · exact ⟨_, _, _, rfl, rfl, rfl, h, trivial⟩
  · cases h

/-- The set `e` is built of elements that `chk` relates to those that `e'` is built of, and
each of those of `e'` is one of these: for elements of a kind whose equality is kept, at the kind
`k` of sets, whose stored type is that of `e`. Under partial functions, the elements are variables,
which have values, or both sets evaluate them in the same order (`litArm`). -/
def foldArm (S : LSig) (Γ : Id → Option (Expr × LK)) (chk : LK → Expr → Expr → Bool)
    (k : LK) (e e' : Expr) : Bool :=
  match k, flat e, flat e' with
  | .mset A el, some es, some es' =>
    S.insOk el && (flatTy e).all (storedAtB S.tenv A) &&
      ((!S.isPartial || es.all (varAt Γ el)) && foldOk (chk el) es es' || litArm (chk el) e e')
  | _, _, _ => false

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

/-- `TotalK Γ a k`: the expression `a` of the input has a value of the kind `k`, with any fuel,
wherever the variables of `Γ` have values of their kinds (`total_ok`): it can't get stuck. Under
partial functions (`LSig.isPartial`), the lowering only drops or inlines operands of this kind, since
the input evaluates them where the lowered expression may not. -/
inductive TotalK : (Id → Option (Expr × LK)) → Expr → LK → Prop where
  | var {Γ : Id → Option (Expr × LK)} {x : Id} {y : Expr} {k : LK} (h : Γ x = some (y, k)) :
      TotalK Γ (.Variable x) k
  | int {Γ : Id → Option (Expr × LK)} (n : Int) : TotalK Γ (.IntegerLiteral n) .int
  | bool {Γ : Id → Option (Expr × LK)} (b : Bool) : TotalK Γ (.BooleanLiteral b) .bool
  | weaken {Γ : Id → Option (Expr × LK)} {a : Expr} {k k' : LK} (h : TotalK Γ a k)
      (hs : Sub k k' = true) : TotalK Γ a k'
  | plus {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.Plus a b) .int
  | minus {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.Minus a b) .int
  | times {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.Times a b) .int
  | uminus {Γ : Id → Option (Expr × LK)} {a : Expr} (ha : TotalK Γ a .int) :
      TotalK Γ (.UMinus a) .int
  | lt {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.LessThan a b) .bool
  | gt {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.GreaterThan a b) .bool
  | le {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.LessEquals a b) .bool
  | ge {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.GreaterEquals a b) .bool
  | not {Γ : Id → Option (Expr × LK)} {a : Expr} (ha : TotalK Γ a .bool) : TotalK Γ (.Not a) .bool
  | ite {Γ : Id → Option (Expr × LK)} {c a b : Expr} {k : LK} (hc : TotalK Γ c .bool)
      (ha : TotalK Γ a k) (hb : TotalK Γ b k) : TotalK Γ (.IfExpr c a b) k
  | and {Γ : Id → Option (Expr × LK)} {es : List Expr} (h : ∀ a ∈ es, TotalK Γ a .bool) :
      TotalK Γ (.And es) .bool
  | or {Γ : Id → Option (Expr × LK)} {es : List Expr} (h : ∀ a ∈ es, TotalK Γ a .bool) :
      TotalK Γ (.Or es) .bool
  | implies {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .bool)
      (hb : TotalK Γ b .bool) : TotalK Γ (.Implies a b) .bool
  | equals {Γ : Id → Option (Expr × LK)} {a b : Expr} {k : LK} (hk : k = .int ∨ k = .bool)
      (ha : TotalK Γ a k) (hb : TotalK Γ b k) : TotalK Γ (.Equals a b) .bool
  | letIn {Γ : Id → Option (Expr × LK)} {x : Id} {a b : Expr} {k k' : LK} (ha : TotalK Γ a k')
      (hb : TotalK (bindCtx Γ x (some (.Variable x, k'))) b k) : TotalK Γ (.Let x a b) k
  | lambda {Γ : Id → Option (Expr × LK)} (ps : List Param) (b : Expr) :
      TotalK Γ (.Lambda ps b) .any
  | forallQ {Γ : Id → Option (Expr × LK)} (ps : List Param) (b : Expr) :
      TotalK Γ (.Forall ps b) .any

/-- Whether `a` has a value of the kind `k` with any fuel wherever the variables of `Γ` have
values of their kinds (`TotalK`), in at most `n` steps of the check. -/
def totalB : Nat → (Id → Option (Expr × LK)) → Expr → LK → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, k =>
    match e with
    | .Variable x => match Γ x with
      | some (_, k0) => Sub k0 k
      | none => false
    | .IntegerLiteral _ => Sub .int k
    | .BooleanLiteral _ => Sub .bool k
    | .Plus a b | .Minus a b | .Times a b =>
      Sub .int k && totalB n Γ a .int && totalB n Γ b .int
    | .UMinus a => Sub .int k && totalB n Γ a .int
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
      Sub .bool k && totalB n Γ a .int && totalB n Γ b .int
    | .Not a => Sub .bool k && totalB n Γ a .bool
    | .And es | .Or es => Sub .bool k && es.all (totalB n Γ · .bool)
    | .Implies a b => Sub .bool k && totalB n Γ a .bool && totalB n Γ b .bool
    | .Equals a b => Sub .bool k && (totalB n Γ a .int && totalB n Γ b .int ||
        totalB n Γ a .bool && totalB n Γ b .bool)
    | .Let x a b =>
      -- the most precise kind of the value of the variable
      match [LK.int, .bool, .prim, .any].find? (totalB n Γ a) with
      | some k' => totalB n (bindCtx Γ x (some (.Variable x, k'))) b k
      | none => false
    | .IfExpr c a b => totalB n Γ c .bool && totalB n Γ a k && totalB n Γ b k
    | .Lambda _ _ | .Forall _ _ => Sub .any k
    | _ => false

theorem totalB_sound : ∀ {n : Nat} {Γ : Id → Option (Expr × LK)} {e : Expr} {k : LK},
    totalB n Γ e k = true → TotalK Γ e k
  | 0, _, _, _, h => by simp [totalB] at h
  | n + 1, Γ, e, k, h => by
    cases e <;> simp only [totalB, Bool.and_eq_true] at h <;> try exact absurd h Bool.false_ne_true
    case Variable x =>
      split at h
      · exact .weaken (.var ‹_›) h
      · cases h
    case IntegerLiteral => exact .weaken (.int _) h
    case BooleanLiteral => exact .weaken (.bool _) h
    case Plus => exact .weaken (.plus (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case Minus => exact .weaken (.minus (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case Times => exact .weaken (.times (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case UMinus => exact .weaken (.uminus (totalB_sound h.2)) h.1
    case LessThan => exact .weaken (.lt (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case GreaterThan => exact .weaken (.gt (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case LessEquals => exact .weaken (.le (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case GreaterEquals => exact .weaken (.ge (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case Not => exact .weaken (.not (totalB_sound h.2)) h.1
    case And => exact .weaken (.and fun a ha => totalB_sound (List.all_eq_true.mp h.2 a ha)) h.1
    case Or => exact .weaken (.or fun a ha => totalB_sound (List.all_eq_true.mp h.2 a ha)) h.1
    case Implies => exact .weaken (.implies (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case Equals =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h.2 with h2 | h2
      · exact .weaken (.equals (.inl rfl) (totalB_sound h2.1) (totalB_sound h2.2)) h.1
      · exact .weaken (.equals (.inr rfl) (totalB_sound h2.1) (totalB_sound h2.2)) h.1
    case Let =>
      split at h
      · next k' hk => exact .letIn (totalB_sound (List.find?_some hk)) (totalB_sound h)
      · cases h
    case IfExpr => exact .ite (totalB_sound h.1.1) (totalB_sound h.1.2) (totalB_sound h.2)
    case Lambda => exact .weaken (.lambda _ _) h
    case Forall => exact .weaken (.forallQ _ _) h

/-- Whether `e` never runs out of fuel, in at most `n` steps of the check: a variable, a literal, a
field or a test of the constructor of such an expression, or a construction of such expressions
by a constructor of `ni`, whose construction never runs out of fuel (`LSig.noInvB`). -/
def nofB (ni : Id → List Ty → Bool) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ => true
    | .ADTSelector b _ | .IsConstructor b _ => nofB ni n b
    | .ADT c tps es => ni c tps && es.all (nofB ni n ·)
    | _ => false

/-- The constructors that `nofB` reads: those that `S` lowers, which have no invariant in
`S.invs`, and so none in the input under partial functions (`LowersHyps.noInv`). -/
def LSig.noInvB (S : LSig) (c : Id) (tps : List Ty) : Bool :=
  (S.invs c).isNone && (S.ctors c tps).isSome

mutual

/-- Whether `e` gets stuck wherever `a` does, where the variables of `Γ` have values of their kinds:
it evaluates `a` after operands that can't get stuck (`totalB`) or can't run out of fuel (`nofB`,
of the constructors `ni`) only, whatever they evaluate to. -/
def strictB (ni : Id → List Ty → Bool) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, a, e => exprEq 1000 a e ||
    match e with
    | .Not b | .UMinus b | .ADTSelector b _ | .IsConstructor b _ | .TupleSelect b _
    | .Implies b _ | .Let _ b _ | .BVNot b | .BVUnsignedToSigned b | .BVSignedToUnsigned b
    | .BVNarrowingCast b _ | .BVWideningCast b _ | .BVToInt b | .IntToBV _ _ b | .StringLength b
    | .SubString b _ _ | .MapUpdated b _ _ => strictB ni n Γ a b
    | .Plus b c | .Minus b c | .Times b c | .Division b c | .Remainder b c | .Modulo b c
    | .LessThan b c | .GreaterThan b c | .LessEquals b c | .GreaterEquals b c | .Equals b c
    | .SetAdd b c | .ElementOfSet b c | .SubsetOf b c | .SetUnion b c | .SetIntersection b c
    | .SetDifference b c | .MapApply b c | .BVAnd b c | .BVOr b c | .BVXor b c | .BVShiftLeft b c
    | .BVAShiftRight b c | .BVLShiftRight b c | .StringConcat b c =>
      strictB ni n Γ a b || ((totalB 1000 Γ b .any || nofB ni 1000 b) && strictB ni n Γ a c)
    | .Assume p b => strictB ni n Γ a p || (totalB 1000 Γ p .bool && strictB ni n Γ a b)
    | .IfExpr c b d =>
      strictB ni n Γ a c || (totalB 1000 Γ c .bool && strictB ni n Γ a b && strictB ni n Γ a d)
    | .And (b :: _) | .Or (b :: _) => strictB ni n Γ a b
    | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es | .ADT _ _ es | .Tuple es | .FiniteSet es _ => strictL ni n Γ a es
    | .Application f es => strictL ni n Γ a (f :: es)
    | _ => false

/-- `strictB` of operands that are evaluated in turn. -/
def strictL (ni : Id → List Ty → Bool) : Nat → (Id → Option (Expr × LK)) → Expr → List Expr → Bool
  | 0, _, _, _ => false
  | _, _, _, [] => false
  | n + 1, Γ, a, e :: es =>
    strictB ni n Γ a e || ((totalB 1000 Γ e .any || nofB ni 1000 e) && strictL ni n Γ a es)

end

/-- `strictB`, also of an expression that isn't an operand of `e`, a construction by constructors of `ni`:
it can't get stuck (`totalB`) but in the arguments that `e` always evaluates. -/
def dropB (ni : Id → List Ty → Bool) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, a, e => strictB ni 1000 Γ a e || match a with
    | .ADT c tps es => ni c tps && es.all fun x => totalB 1000 Γ x .any || dropB ni n Γ x e
    | _ => false

/-- The values of the lets of `ds` can't get stuck (`TotalK`) where the variables of `Γ` have values
of their kinds and those of the lets before each have values of the kinds of these. -/
def LetsTotal : (Id → Option (Expr × LK)) → List (Id × Expr) → Prop
  | _, [] => True
  | Γ, (x, a) :: ds => ∃ k, TotalK Γ a k ∧ LetsTotal (bindCtx Γ x (some (.Variable x, k))) ds

/-- Whether `LetsTotal` holds, as `totalB` finds it. -/
def letsTotalB : (Id → Option (Expr × LK)) → List (Id × Expr) → Bool
  | _, [] => true
  | Γ, (x, a) :: ds =>
    match [LK.int, .bool, .any].find? (totalB 1000 Γ a) with
    | some k => letsTotalB (bindCtx Γ x (some (.Variable x, k))) ds
    | none => false

theorem letsTotalB_sound : ∀ {ds : List (Id × Expr)} {Γ : Id → Option (Expr × LK)},
    letsTotalB Γ ds = true → LetsTotal Γ ds
  | [], _, _ => trivial
  | (x, a) :: ds, Γ, h => by
    rw [letsTotalB] at h
    split at h
    · next k hk => exact ⟨k, totalB_sound (List.find?_some hk), letsTotalB_sound h⟩
    · cases h

/-- The values of the arguments `es` of a call that the lowering inlines, or of a lambda that it
applies, can't get stuck under partial functions, as those that it doesn't read are dropped. -/
def ArgsTotal (S : LSig) (Γ : Id → Option (Expr × LK)) (es : List Expr) : Prop :=
  S.strict = true → ∀ a ∈ es, TotalK Γ a .any

theorem chk_rm {S : LSig} {r : Expr} (h : (!S.isPartial || rmLit r) = true) :
    S.isPartial = true → ∃ m, r = rmExpr m :=
  fun hp => rmLit_spec (by simpa [hp] using h)

/-- The default of a finite map, which the lowered map evaluates before the entries and the input
after them: under partial functions it has a value with any fuel, a total operand (`TotalK`) or
a constructor without fields or invariant, so that an entry that gets stuck in the input doesn't
leave the lowered map to diverge on the default instead. -/
def DefTotal (S : LSig) (Γ : Id → Option (Expr × LK)) (d : Expr) : Prop :=
  (∃ k, TotalK Γ d k) ∨ ∃ c tps, d = .ADT c tps [] ∧ (S.ctorAt c tps).isSome ∧ S.invs c = none

/-- Whether the default of a finite map has a value with any fuel (`DefTotal`). -/
def defTotalB (S : LSig) (Γ : Id → Option (Expr × LK)) (d : Expr) : Bool :=
  totalB 1000 Γ d .any || match d with
    | .ADT c tps [] => (S.ctorAt c tps).isSome && (S.invs c).isNone
    | .Variable x => (Γ x).isSome
    | _ => false

theorem defTotalB_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {d : Expr}
    (h : defTotalB S Γ d = true) : DefTotal S Γ d := by
  unfold defTotalB at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact .inl ⟨_, totalB_sound h⟩
  · cases d with
    | ADT c tps args =>
      cases args with
      | nil =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        exact .inr ⟨c, tps, rfl, h.1, h.2⟩
      | cons _ _ => simp at h
    | Variable x =>
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
      exact .inl ⟨p.2, .var hp⟩
    | _ => simp at h

theorem chk_def {S : LSig} {Γ : Id → Option (Expr × LK)} {d : Expr}
    (h : (!S.isPartial || defTotalB S Γ d) = true) : S.isPartial = true → DefTotal S Γ d :=
  fun hp => defTotalB_sound (by simpa [hp] using h)

/-- Lets of the variables `xs` to the expressions `es`, in order, the first outermost, around
`b`: the lowered expressions that evaluate the arguments of a construction or a call before what
reads them. -/
def lets : List Id → List Expr → Expr → Expr
  | x :: xs, e :: es, b => .Let x e (lets xs es b)
  | _, _, b => b

/-- The variables and values of the lets around an expression, and the expression in them. -/
def unlets : Expr → List Id × List Expr × Expr
  | .Let x e b => (x :: (unlets b).1, e :: (unlets b).2.1, (unlets b).2.2)
  | b => ([], [], b)

theorem unlets_spec (e : Expr) : (unlets e).1.length = (unlets e).2.1.length ∧
    e = lets (unlets e).1 (unlets e).2.1 (unlets e).2.2 := by
  induction e using unlets.induct with
  | case1 x a c ih =>
    simp only [unlets, List.length_cons, lets]
    exact ⟨by rw [ih.1], congrArg _ ih.2⟩
  | case2 b hb =>
    unfold unlets
    split
    · next x a c => exact absurd rfl (hb x a c)
    · simp [lets]

theorem lets_append (r : Id) (a b : Expr) : ∀ {ys : List Id} {es : List Expr},
    ys.length = es.length → lets (ys ++ [r]) (es ++ [a]) b = lets ys es (.Let r a b)
  | [], [], _ => rfl
  | y :: ys, e :: es, h => by
    simp only [List.cons_append, lets]
    rw [lets_append r a b (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- The variables `xs`, of the kinds `ks`, lowered to themselves: the arguments that the lowered
lets bind, as the invariant or the refinement that the lowered expression checks reads them. -/
def varsCtx (xs : List Id) (ks : List LK) : Id → Option (Expr × LK) :=
  fun z => ((xs.zip ks).lookup z).map fun k => (.Variable z, k)

/-- The keys and values of key-value pairs, in the order in which a finite map evaluates them. -/
def pairArgs : List ExprPair → List Expr
  | [] => []
  | .ExprPair x y :: ps => x :: y :: pairArgs ps

/-- The keys of key-value pairs. -/
def pairKeys : List ExprPair → List Expr
  | [] => []
  | .ExprPair x _ :: ps => x :: pairKeys ps

theorem mem_pairKeys {x y : Expr} : ∀ {ps : List ExprPair}, ExprPair.ExprPair x y ∈ ps →
    x ∈ pairKeys ps
  | .ExprPair _ _ :: _, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [pairKeys]
    · simp [pairKeys, mem_pairKeys h]

/-- The kinds of the keys and values of key-value pairs, in the order of `pairArgs`. -/
def pairKs (kk w : LK) : List ExprPair → List LK
  | [] => []
  | _ :: ps => kk :: w :: pairKs kk w ps

/-- The key-value pairs of variables, taken two by two. -/
def pairVars : List Id → List ExprPair
  | x :: y :: ws => .ExprPair (.Variable x) (.Variable y) :: pairVars ws
  | _ => []

/-- The expressions at the even positions of a list. -/
def evens : List Expr → List Expr
  | x :: _ :: r => x :: evens r
  | [x] => [x]
  | [] => []

theorem pairKs_length (kk w : LK) : ∀ ps : List ExprPair, (pairKs kk w ps).length = 2 * ps.length
  | [] => rfl
  | _ :: ps => by simp only [pairKs, List.length_cons, pairKs_length kk w ps]; omega

theorem pairArgs_length : ∀ ps : List ExprPair, (pairArgs ps).length = 2 * ps.length
  | [] => rfl
  | .ExprPair _ _ :: ps => by simp only [pairArgs, List.length_cons, pairArgs_length ps]; omega

/-- The elements of a set of elements, in the order in which it evaluates them. -/
def setArgs : Expr → Option (List Expr)
  | .FiniteSet es _ => some es
  | .SetAdd t a => (setArgs t).map (· ++ [a])
  | _ => none

/-- The set of elements `t` with its elements replaced by the variables `rxs`, the last first. -/
def setFillR : Expr → List Id → Expr
  | .SetAdd t _, x :: rxs => .SetAdd (setFillR t rxs) (.Variable x)
  | .FiniteSet _ T, rxs => .FiniteSet (rxs.reverse.map .Variable) T
  | e, _ => e

theorem flat_setArgs : ∀ {t : Expr} {es : List Expr}, flat t = some es →
    ∃ es2, setArgs t = some es2 ∧ ∀ x, x ∈ es2 ↔ x ∈ es
  | .FiniteSet es T, es0, h => by
    simp only [flat, Option.some.injEq] at h
    subst h
    exact ⟨es, rfl, fun _ => Iff.rfl⟩
  | .SetAdd t a, es0, h => by
    simp only [flat, Option.map_eq_some_iff] at h
    obtain ⟨es1, h1, rfl⟩ := h
    obtain ⟨es2, h2, h3⟩ := flat_setArgs h1
    refine ⟨es2 ++ [a], by simp only [setArgs, h2, Option.map_some], fun x => ?_⟩
    simp only [List.mem_append, List.mem_cons, h3, List.not_mem_nil, or_false]
    exact Or.comm
  | .Variable _, _, h => by simp [flat] at h

/-- Whether the lowering of a quantifier can be read as what the quantifier says. Under partial functions
the instances of a quantifier that get stuck don't count, so what it is lowered to has to get stuck where
it does, as the lowering under partial functions does (`LSig.isPartial`). Where the input has no
quantifier, the lowering under total functions is right for partial ones too, for the values that
expressions have. -/
def LSig.quants (S : LSig) : Bool := S.total || S.isPartial

/-- `quantKsAt` where the lowering can read quantifiers, and the parameters of the query have different
names if a function guards one of them. -/
def quantKs (S : LSig) (ps ps' : List Param) : Option (List LK × List (Option Id)) :=
  if S.quants then (quantKsAt S.qtys S.tenv ps ps').filter fun q =>
    (guardsE (param_ids ps') q.2).isEmpty || decide (param_ids ps').Nodup else none

theorem quantKs_spec {S : LSig} {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)}
    (h : quantKs S ps ps' = some (ks, gs)) :
    QuantPs S.qtys S.tenv ps ps' ks gs ∧ S.quants = true ∧
      (guardsE (param_ids ps') gs = [] ∨ (param_ids ps').Nodup) := by
  unfold quantKs at h
  split at h
  · next hq =>
    obtain ⟨h, hn⟩ := Option.filter_eq_some_iff.mp h
    refine ⟨quantKsAt_spec h, hq, ?_⟩
    simpa only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] using hn
  · cases h

/-- The kind that an operand of a proposition is lowered at: any for a proposition, which its
truth reads, and a primitive value for another expression, whose value is its truth. -/
def propK (e : Expr) : LK := if Inox.FMono.propForm e = true then .any else .prim

end Inox.Lowered
