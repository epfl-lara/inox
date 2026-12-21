/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Agreement

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

variable [FunCodes]


/-!
## Subject reduction for `eval_with`

On the fragment, a value that `eval_with` gives to a typed expression is of its type
(`eval_with_hasV`), whatever the answers `qa` to the questions and whether the assumptions are
guarded, given that the calls and the applications of function values give values of their
result types (`CallTyW`). The proof is by induction on the typing, case by case as in `ev`, without
the agreement with the terms.
-/

section EvalWith
variable {O : Oracle} {qa : Question → Bool} {P : Program} {D : List Data} {S : List Sig}
  {g : Bool} {n : Int}

variable (O qa P D S g n) in
/-- The calls of the functions of `S` and the applications of function values of the
signatures of `S`, with `n` fuel, give values of their result types. -/
def CallTyW : Prop :=
  (∀ s ∈ S, s.prop = false → ∀ tenv vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    call_with O qa P g n s.name [] tenv vs = .Ok v → HasV D v s.ret) ∧
  (∀ s ∈ S, s.app = true → ∀ f vs v, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    apply_with O qa P g n f vs = .Ok v → HasV D v s.ret)

variable (O qa P D g n) in
/-- A value that `eval_with` gives to `e`, in an environment whose variables have values of their
types in `Γ`, is of type `T`. -/
def EvW (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Prop :=
  ∀ env v, EnvTy D Γ env → eval_with O qa P g n env e = .Ok v → HasV D v T

omit [FunCodes] in
theorem eval_bool_with_ok {env : Env} {e : Expr} {b : Bool}
    (h : eval_bool_with O qa P g n env e = .Ok b) :
    eval_with O qa P g n env e = .Ok (.BoolV b) := by
  rw [eval_bool_with] at h
  ok_split h
  rename_i v hv
  split at h
  · cases h; exact hv
  · contradiction

omit [FunCodes] in
theorem eval_int_with_ok {env : Env} {e : Expr} {i : Int}
    (h : eval_int_with O qa P g n env e = .Ok i) :
    eval_with O qa P g n env e = .Ok (.IntV i) := by
  rw [eval_int_with] at h
  ok_split h
  rename_i v hv
  split at h
  · cases h; exact hv
  · contradiction

omit [FunCodes] in
theorem eval_string_with_ok {env : Env} {e : Expr} {cs : List Int}
    (h : eval_string_with O qa P g n env e = .Ok cs) :
    eval_with O qa P g n env e = .Ok (.StringV cs) := by
  rw [eval_string_with] at h
  ok_split h
  rename_i v hv
  split at h
  · cases h; exact hv
  · contradiction

omit [FunCodes] in
theorem eval_set_with_ok {env : Env} {e : Expr} {v : Value}
    (h : eval_set_with O qa P g n env e = .Ok v) :
    eval_with O qa P g n env e = .Ok v := by
  rw [eval_set_with] at h
  ok_split h
  rename_i w hw
  split at h
  · cases h; exact hw
  · contradiction

omit [FunCodes] in
/-- The body of an assumption of a proposition gives the value of the assumption. -/
theorem eval_with_propAssume_inv {env : Env} {q b : Expr} {v : Value}
    (h : eval_with O qa P g n env (.PropAssume q b) = .Ok v) :
    eval_with O qa P g n env b = .Ok v := by
  rw [eval_with] at h
  split at h
  · split at h
    · exact h
    · split at h <;> cases h
  · exact h

omit [FunCodes] in
theorem evW_list {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) :
    ∀ (args : List Expr) (Ts : List Ty) (vs : List Value), args.length = Ts.length →
      (∀ p ∈ args.zip Ts, EvW O qa P D g n Γ p.1 p.2) →
      eval_list_with O qa P g n env args = .Ok vs → List.Forall₂ (HasV D) vs Ts
  | [], [], vs, _, _, h => by
    rw [eval_list_with] at h; cases h; exact .nil
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | a :: args, T :: Ts, vs, hl, hev, h => by
    rw [eval_list_with] at h
    ok_split h
    rename_i v hv
    ok_split h
    rename_i ws hws
    cases h
    exact .cons (hev (a, T) (.head _) env v hE hv)
      (evW_list hE args Ts ws (by simpa using hl) (fun p hp => hev p (.tail _ hp)) hws)

omit [FunCodes] in
theorem evW_and {env : Env} :
    ∀ (es : List Expr) (v : Value), eval_and_with O qa P g n env es = .Ok v →
      HasV D v .BooleanType
  | [], v, h => by rw [eval_and_with] at h; cases h; trivial
  | e :: es, v, h => by
    rw [eval_and_with] at h
    ok_split h
    split at h
    · exact evW_and es v h
    · cases h; trivial

omit [FunCodes] in
theorem evW_or {env : Env} :
    ∀ (es : List Expr) (v : Value), eval_or_with O qa P g n env es = .Ok v →
      HasV D v .BooleanType
  | [], v, h => by rw [eval_or_with] at h; cases h; trivial
  | e :: es, v, h => by
    rw [eval_or_with] at h
    ok_split h
    split at h
    · cases h; trivial
    · exact evW_or es v h

omit [FunCodes] in
/-- The insertion of an element of type `A` in a list of elements of type `A`. -/
theorem set_insert_ty {fuel : Int} {xs ys : List Value} {v : Value} {A : Ty}
    (h : set_insert O P fuel xs v = .Ok ys) (hxs : ∀ x ∈ xs, HasV D x A) (hv : HasV D v A) :
    ∀ y ∈ ys, HasV D y A := by
  unfold set_insert at h
  split at h
  · cases h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact hxs y hy
  · ok_split h
    split at h
    · cases h; exact hxs
    · cases h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hv
      · exact hxs y hy

omit [FunCodes] in
theorem set_insert_all_ty {fuel : Int} {A : Ty} :
    ∀ (xs vs ys : List Value), set_insert_all O P fuel xs vs = .Ok ys →
      (∀ x ∈ xs, HasV D x A) → (∀ v ∈ vs, HasV D v A) → ∀ y ∈ ys, HasV D y A
  | xs, [], ys, h, hxs, _ => by
    rw [set_insert_all] at h; cases h; exact hxs
  | xs, v :: vs, ys, h, hxs, hvs => by
    rw [set_insert_all] at h
    ok_split h
    rename_i zs hzs
    exact set_insert_all_ty zs vs ys h
      (set_insert_ty hzs hxs (hvs v (.head _))) (fun w hw => hvs w (.tail _ hw))

omit [FunCodes] in
/-- The elements that a filter of a set keeps are elements of the set. -/
theorem set_filter_sub {fuel : Int} {ys : List Value} {keep : Bool} :
    ∀ (xs zs : List Value), set_filter O P fuel xs ys keep = .Ok zs → ∀ z ∈ zs, z ∈ xs
  | [], zs, h => by rw [set_filter] at h; cases h; intro z hz; cases hz
  | x :: xs, zs, h => by
    rw [set_filter] at h
    ok_split h
    ok_split h
    rename_i ws hws
    have ih := set_filter_sub xs ws hws
    split at h
    · cases h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .head _
      · exact .tail _ (ih z hz)
    · cases h
      intro z hz
      exact .tail _ (ih z hz)

section Cases
variable {Γ : List (Id × Ty)}

omit [FunCodes] in
private theorem evW_ite {c a b : Expr} {T : Ty} (iha : EvW O qa P D g n Γ a T)
    (ihb : EvW O qa P D g n Γ b T) : EvW O qa P D g n Γ (.IfExpr c a b) T := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  split at he
  · exact iha env v hE he
  · exact ihb env v hE he

private theorem evW_arith {a b e : Expr} (iha : EvW O qa P D g n Γ a .IntegerType)
    (ihb : EvW O qa P D g n Γ b .IntegerType)
    (hop : e = .Plus a b ∨ e = .Minus a b ∨ e = .Times a b) :
    EvW O qa P D g n Γ e .IntegerType := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl⟩ := hasV_int (iha env _ hE hx)
    obtain ⟨j, rfl⟩ := hasV_int (ihb env _ hE hy)
    simp only [arith_plus, arith_minus, arith_times] at he
    cases he
    trivial

private theorem evW_divrem {a b e : Expr} (iha : EvW O qa P D g n Γ a .IntegerType)
    (ihb : EvW O qa P D g n Γ b .IntegerType)
    (hop : e = .Division a b ∨ e = .Remainder a b ∨ e = .Modulo a b) :
    EvW O qa P D g n Γ e .IntegerType := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl⟩ := hasV_int (iha env _ hE hx)
    obtain ⟨j, rfl⟩ := hasV_int (ihb env _ hE hy)
    simp only [arith_div, arith_rem, arith_mod] at he
    split at he
    · cases he
    cases he
    trivial

private theorem evW_uminus {a : Expr} (ih : EvW O qa P D g n Γ a .IntegerType) :
    EvW O qa P D g n Γ (.UMinus a) .IntegerType := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i x hx
  obtain ⟨i, rfl⟩ := hasV_int (ih env _ hE hx)
  simp only [arith_neg] at he
  cases he
  trivial

private theorem evW_cmp {a b e : Expr} (iha : EvW O qa P D g n Γ a .IntegerType)
    (ihb : EvW O qa P D g n Γ b .IntegerType)
    (hop : e = .LessThan a b ∨ e = .GreaterThan a b ∨ e = .LessEquals a b ∨
      e = .GreaterEquals a b) :
    EvW O qa P D g n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl⟩ := hasV_int (iha env _ hE hx)
    obtain ⟨j, rfl⟩ := hasV_int (ihb env _ hE hy)
    simp only [arith_lt, arith_le] at he
    cases he
    trivial

private theorem evW_bvarith {a b e : Expr} {s : Bool} {w : Int}
    (iha : EvW O qa P D g n Γ a (.BVType s w)) (ihb : EvW O qa P D g n Γ b (.BVType s w))
    (hop : e = .Plus a b ∨ e = .Minus a b ∨ e = .Times a b) :
    EvW O qa P D g n Γ e (.BVType s w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (iha env _ hE hx)
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv (ihb env _ hE hy)
    simp only [arith_plus, arith_minus, arith_times, same_bv, decide_true, Bool.and_self,
      ↓reduceDIte, Result.Ok.injEq] at he
    subst he
    exact hasV_bvmk hw _

private theorem evW_bvDivRem {a b e : Expr} {w : Int}
    (iha : EvW O qa P D g n Γ a (.BVType false w)) (ihb : EvW O qa P D g n Γ b (.BVType false w))
    (hop : e = .Division a b ∨ e = .Remainder a b ∨ e = .Modulo a b) :
    EvW O qa P D g n Γ e (.BVType false w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    have hxT := iha env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv (ihb env _ hE hy)
    by_cases hz : j = 0
    · simp only [arith_div, arith_rem, arith_mod, same_bv, bv_int, decide_true, Bool.and_self,
        ↓reduceDIte, hz, Bool.false_eq_true, Result.Ok.injEq] at he
      subst he
      first | exact hasV_bvmk hw _ | exact hxT
    · have hneg : ¬(j < 0 ∧ ¬i % j = 0) := fun h => by omega
      simp only [arith_div, arith_rem, arith_mod, same_bv, bv_int, decide_true, Bool.and_self,
        ↓reduceDIte, hz, Bool.false_eq_true, hneg, Result.Ok.injEq] at he
      subst he
      exact hasV_bvmk hw _

private theorem evW_bvNeg {a : Expr} {s : Bool} {w : Int}
    (ih : EvW O qa P D g n Γ a (.BVType s w)) : EvW O qa P D g n Γ (.UMinus a) (.BVType s w) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i x hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (ih env _ hE hx)
  simp only [arith_neg, Result.Ok.injEq] at he
  subst he
  exact hasV_bvmk hw _

private theorem evW_bvNot {a : Expr} {s : Bool} {w : Int}
    (ih : EvW O qa P D g n Γ a (.BVType s w)) : EvW O qa P D g n Γ (.BVNot a) (.BVType s w) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i x hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (ih env _ hE hx)
  simp only [Result.Ok.injEq] at he
  subst he
  have hp := pow2_eq (Int.le_of_lt hw)
  exact hasV_bv_of hw (by omega) (by omega)

private theorem evW_bvcmp {a b e : Expr} {s : Bool} {w : Int}
    (iha : EvW O qa P D g n Γ a (.BVType s w)) (ihb : EvW O qa P D g n Γ b (.BVType s w))
    (hop : e = .LessThan a b ∨ e = .GreaterThan a b ∨ e = .LessEquals a b ∨
      e = .GreaterEquals a b) :
    EvW O qa P D g n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (iha env _ hE hx)
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv (ihb env _ hE hy)
    simp only [arith_lt, arith_le, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte]
      at he
    cases he
    trivial

private theorem evW_sdiv {a b e : Expr} {w : Int}
    (iha : EvW O qa P D g n Γ a (.BVType true w)) (ihb : EvW O qa P D g n Γ b (.BVType true w))
    (hop : e = .Division a b ∨ e = .Remainder a b ∨ e = .Modulo a b) :
    EvW O qa P D g n Γ e (.BVType true w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (iha env _ hE hx)
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv (ihb env _ hE hy)
    first
      | exact (bvsdiv_eq (D := D) hw hi0 hi hj0 hj he).1
      | exact (bvsrem_eq (D := D) hw hi0 hi hj0 hj he).1
      | exact (bvsmod_eq (D := D) hw hi0 hi hj0 hj he).1

private theorem evW_bv2int {a : Expr} {s : Bool} {w : Int}
    (ih : EvW O qa P D g n Γ a (.BVType s w)) : EvW O qa P D g n Γ (.BVToInt a) .IntegerType := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i x hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (ih env _ hE hx)
  simp only [Result.Ok.injEq] at he
  subst he
  trivial

private theorem evW_int2bv {a : Expr} {s : Bool} {w : Int} (hw : 0 < w) :
    EvW O qa P D g n Γ (.IntToBV w s a) (.BVType s w) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  simp only [Result.Ok.injEq] at he
  subst he
  exact hasV_bvmk hw _

private theorem evW_bvbit {a b e : Expr} {s : Bool} {w : Int}
    (iha : EvW O qa P D g n Γ a (.BVType s w)) (ihb : EvW O qa P D g n Γ b (.BVType s w))
    (hop : e = .BVAnd a b ∨ e = .BVOr a b ∨ e = .BVXor a b) :
    EvW O qa P D g n Γ e (.BVType s w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (iha env _ hE hx)
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv (ihb env _ hE hy)
    simp only [bv_binary, same_bv, decide_true, Bool.and_self, ↓reduceDIte, Result.Ok.injEq,
      bit_op] at he
    subst he
    first
      | (obtain ⟨h0, h1, -⟩ := bvand_eq hw hi0 hi hj0 hj; exact hasV_bv_of hw h0 h1)
      | (obtain ⟨h0, h1, -⟩ := bvor_eq hw hi0 hi hj0 hj; exact hasV_bv_of hw h0 h1)
      | (obtain ⟨h0, h1, -⟩ := bvxor_eq hw hi0 hi hj0 hj; exact hasV_bv_of hw h0 h1)

private theorem evW_bvshift {a b e : Expr} {s : Bool} {w : Int}
    (iha : EvW O qa P D g n Γ a (.BVType s w)) (ihb : EvW O qa P D g n Γ b (.BVType s w))
    (hop : e = .BVShiftLeft a b ∨ e = .BVAShiftRight a b ∨ e = .BVLShiftRight a b) :
    EvW O qa P D g n Γ e (.BVType s w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (iha env _ hE hx)
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv (ihb env _ hE hy)
    simp only [bv_binary, same_bv, decide_true, Bool.and_self, ↓reduceDIte, Result.Ok.injEq,
      bit_op] at he
    subst he
    first
      | exact hasV_bvmk hw _
      | (have hr := lshr_range hi0 hi (pow2_pos (shift_amount w j))
         exact hasV_bv_of hw hr.1 hr.2)

private theorem evW_cast {a e : Expr} {s : Bool} {w v : Int} (hv : 0 < v)
    (ih : EvW O qa P D g n Γ a (.BVType s w))
    (hop : e = .BVNarrowingCast a v ∨ e = .BVWideningCast a v) :
    EvW O qa P D g n Γ e (.BVType s v) := by
  rcases hop with rfl | rfl
  all_goals
    intro env u hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (ih env _ hE hx)
    simp only [bv_cast, Result.Ok.injEq] at he
    subst he
    exact hasV_bvmk hv _

private theorem evW_frac {k d : Int} (hd : d ≠ 0) :
    EvW O qa P D g n Γ (.FractionLiteral k d) .RealType := by
  intro env v hE he
  rw [eval_with, real_eq hd] at he
  cases he
  exact hasV_real_of _

private theorem evW_rarith {a b e : Expr} (iha : EvW O qa P D g n Γ a .RealType)
    (ihb : EvW O qa P D g n Γ b .RealType)
    (hop : e = .Plus a b ∨ e = .Minus a b ∨ e = .Times a b) : EvW O qa P D g n Γ e .RealType := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨p, rfl⟩ := hasV_real (iha env _ hE hx)
    obtain ⟨q, rfl⟩ := hasV_real (ihb env _ hE hy)
    simp only [arith_plus, arith_minus, arith_times] at he
    rw [real_eq (den_mul_ne p q)] at he
    cases he
    exact hasV_real_of _

private theorem evW_rDiv {a b : Expr} (iha : EvW O qa P D g n Γ a .RealType)
    (ihb : EvW O qa P D g n Γ b .RealType) : EvW O qa P D g n Γ (.Division a b) .RealType := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  obtain ⟨p, rfl⟩ := hasV_real (iha env _ hE hx)
  obtain ⟨q, rfl⟩ := hasV_real (ihb env _ hE hy)
  by_cases hz : q.num = 0
  · simp [arith_div, hz] at he
  simp only [arith_div, hz, ↓reduceDIte] at he
  have hd : (p.den : Int) * q.num ≠ 0 :=
    Int.mul_ne_zero (by exact_mod_cast p.den_ne_zero) hz
  rw [real_eq hd] at he
  cases he
  exact hasV_real_of _

private theorem evW_rNeg {a : Expr} (ih : EvW O qa P D g n Γ a .RealType) :
    EvW O qa P D g n Γ (.UMinus a) .RealType := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i x hx
  obtain ⟨p, rfl⟩ := hasV_real (ih env _ hE hx)
  simp only [arith_neg] at he
  cases he
  have hv : Value.RealV (0 - p.num) p.den = .RealV (-p).num (-p).den := by simp
  rw [hv]
  exact hasV_real_of _

private theorem evW_rcmp {a b e : Expr} (iha : EvW O qa P D g n Γ a .RealType)
    (ihb : EvW O qa P D g n Γ b .RealType)
    (hop : e = .LessThan a b ∨ e = .GreaterThan a b ∨ e = .LessEquals a b ∨
      e = .GreaterEquals a b) :
    EvW O qa P D g n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨p, rfl⟩ := hasV_real (iha env _ hE hx)
    obtain ⟨q, rfl⟩ := hasV_real (ihb env _ hE hy)
    simp only [arith_lt, arith_le] at he
    cases he
    trivial

private theorem evW_invoke (hct : CallTyW O qa P D S g n) {s : Sig} {args : List Expr}
    (hs : findSig S s.name = some s) (hl : args.length = s.params.length) (hp : s.prop = false)
    (ih : ∀ p ∈ args.zip (s.params.map Prod.snd), EvW O qa P D g n Γ p.1 p.2) :
    EvW O qa P D g n Γ (.FunctionInvocation s.name [] args) s.ret := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i vs hvs
  have hvsT := evW_list hE args (s.params.map Prod.snd) vs (by simpa using hl) ih hvs
  exact hct.1 s (findSig_spec hs).1 hp _ vs v hvsT he

private theorem evW_app (hct : CallTyW O qa P D S g n) {f : Expr} {args : List Expr}
    {As : List Ty} {B : Ty} {s : Sig} (hs : findApp S As B = some s)
    (hl : args.length = As.length) (ihf : EvW O qa P D g n Γ f (.FunctionType As B))
    (ih : ∀ p ∈ args.zip As, EvW O qa P D g n Γ p.1 p.2) :
    EvW O qa P D g n Γ (.Application f args) B := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i c hcv
  ok_split he
  rename_i vs hvs
  obtain ⟨hmem, happ, hps, hret⟩ := findApp_spec hs
  have hall : List.Forall₂ (HasV D) (c :: vs) (s.params.map Prod.snd) := by
    rw [hps]; exact .cons (ihf env c hE hcv) (evW_list hE args As vs hl ih hvs)
  exact hret ▸ hct.2 s hmem happ c vs v hall he

private theorem evW_adt (hO : O.Sound) (hPD : ProgData D P) {c : Id} {d : Data}
    {i : Nat} {fs : List (Id × Ty)} {args : List Expr} (hc : findCtor D c = some (d, i, fs))
    (hl : args.length = fs.length)
    (ih : ∀ p ∈ args.zip (fs.map Prod.snd), EvW O qa P D g n Γ p.1 p.2) :
    EvW O qa P D g n Γ (.ADT c [] args) (.ADTType d.name []) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i vs hvs
  have hvsT := evW_list hE args (fs.map Prod.snd) vs (by simpa using hl) ih hvs
  have hv : v = .ADTV c [] vs := by
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
    rw [construct_with] at he
    simp only [hlc, hls, hO.resolve_all] at he
    cases he; rfl
  subst hv
  exact hasV_adt hc hvsT

private theorem evW_tupSel {e : Expr} {Ts : List Ty} {i : Int} {T : Ty}
    (hT : Ts[(i - 1).toNat]? = some T)
    (ih : EvW O qa P D g n Γ e (.TupleType Ts)) : EvW O qa P D g n Γ (.TupleSelect e i) T := by
  intro env v hE hev
  rw [eval_with] at hev
  ok_split hev
  rename_i w hw
  obtain ⟨vs, rfl, hvs⟩ := hasV_tuple (ih env _ hE hw)
  dsimp only at hev
  exact forall₂_getElem? hvs (nth_spec vs i v hev).2 hT

omit [FunCodes] in
private theorem evW_isCons {a : Expr} {c : Id} :
    EvW O qa P D g n Γ (.IsConstructor a c) .BooleanType := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  split at he
  · cases he; simp [HasV]
  · cases he

private theorem evW_sel (hS : SigOk D S) (hPD : ProgData D P) {a : Expr} {x : Id} {d : Data}
    {i j : Nat} {T : Ty} (hx : findSel D x = some (d, i, j, T))
    (ih : EvW O qa P D g n Γ a (.ADTType d.name [])) : EvW O qa P D g n Γ (.ADTSelector a x) T := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i w hw
  obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data (ih env _ hE hw)
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
  have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
  subst hdd
  have hsel : select_field (fs'.map fun f => Param.Param f.1 f.2) vs x = .Ok v := by
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c' d' i' fs' hc'
    simp only [hlc] at he
    rw [← select_field_params hps]
    exact he
  obtain ⟨j', T', hj', hvj⟩ := select_field_spec fs' vs hsel
  have hfs := findSel_of hS.data hd' hi' hj'
  rw [hx] at hfs
  cases hfs
  exact forall₂_getElem? hvs hvj (by simp [hj'])

private theorem evW_setOne (hO : O.Sound) {a : Expr} {A : Ty} (hEA : SetEl D A)
    (ih : EvW O qa P D g n Γ a A) : EvW O qa P D g n Γ (.FiniteSet [a] A) (.SetType A) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i vs hvs
  ok_split he
  rename_i zs hzs
  cases he
  have hvT := evW_list hE [a] [A] vs rfl (fun p hp => by
    simp at hp
    subst hp
    exact ih) hvs
  obtain ⟨x, rfl, hxT⟩ : ∃ x, vs = [x] ∧ HasV D x A := by
    cases hvT with
    | cons h hs => cases hs; exact ⟨_, rfl, h⟩
  have hA := hasV_fragTy hxT
  have hx1 : ∀ y ∈ [x], HasV D y A := fun y hy => by
    rw [List.mem_singleton.mp hy]; exact hxT
  rw [set_insert_all_one hO P x] at hzs
  cases hzs
  rw [resolve_frag hO _ A hA]
  exact hasV_set_of hA hEA hx1

private theorem evW_setAdd {s a : Expr} {A : Ty}
    (ihs : EvW O qa P D g n Γ s (.SetType A)) (iha : EvW O qa P D g n Γ a A) :
    EvW O qa P D g n Γ (.SetAdd s a) (.SetType A) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i x hx
  ok_split he
  rename_i zs hzs
  cases he
  have hsT := ihs env _ hE (eval_set_with_ok hs')
  have hxT := iha env _ hE hx
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  have hEA : SetEl D A := (hasV_fragTy hsT).2
  simp only [set_elems] at hzs
  exact hasV_set_of' hB hA hEA (set_insert_ty hzs hxs hxT)

omit [FunCodes] in
private theorem evW_setBool {a b e : Expr}
    (hop : e = .ElementOfSet a b ∨ e = .SubsetOf a b ∨ e = .Equals a b) :
    EvW O qa P D g n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    ok_split he
    ok_split he
    cases he
    trivial

private theorem evW_setUnion {s u : Expr} {A : Ty}
    (ihs : EvW O qa P D g n Γ s (.SetType A)) (ihu : EvW O qa P D g n Γ u (.SetType A)) :
    EvW O qa P D g n Γ (.SetUnion s u) (.SetType A) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  ok_split he
  rename_i zs hzs
  cases he
  have hsT := ihs env _ hE (eval_set_with_ok hs')
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  have hEA : SetEl D A := (hasV_fragTy hsT).2
  obtain ⟨B', ys, rfl, hB', _, hys⟩ := hasV_set (ihu env _ hE (eval_set_with_ok hu'))
  simp only [set_elems] at hzs
  exact hasV_set_of' hB hA hEA (set_insert_all_ty xs ys zs hzs hxs hys)

private theorem evW_setFilter {s u e : Expr} {A : Ty}
    (ihs : EvW O qa P D g n Γ s (.SetType A))
    (hop : e = .SetIntersection s u ∨ e = .SetDifference s u) :
    EvW O qa P D g n Γ e (.SetType A) := by
  rcases hop with rfl | rfl
  all_goals
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i zs hzs
    cases he
    have hsT := ihs env _ hE (eval_set_with_ok hs')
    obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
    have hEA : SetEl D A := (hasV_fragTy hsT).2
    simp only [set_elems] at hzs
    exact hasV_set_of' hB hA hEA fun z hz => hxs z (set_filter_sub _ _ hzs z hz)

private theorem evW_mapApply (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {m k : Expr}
    {A B : Ty} (ihm : EvW O qa P D g n Γ m (.MapType A B)) (ihk : EvW O qa P D g n Γ k A) :
    EvW O qa P D g n Γ (.MapApply m k) B := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  have hmT := ihm env _ hE hm
  have hxT := ihk env _ hE hx
  obtain ⟨_, _, xs, d, rfl, -, -, _, _, _, hd, hxs⟩ := hasV_map hmT
  have hEM := (hasV_fragTy hmT).2.2.2
  dsimp only at he
  obtain ⟨hget, hvT⟩ := map_get_hasV hS.data hO P hPD hEM.1 hxs hd hxT
  rw [hget] at he
  cases he
  exact hvT

private theorem evW_mapUpdated (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    {m k w : Expr} {A B : Ty} (ihm : EvW O qa P D g n Γ m (.MapType A B))
    (ihk : EvW O qa P D g n Γ k A) (ihw : EvW O qa P D g n Γ w B) :
    EvW O qa P D g n Γ (.MapUpdated m k w) (.MapType A B) := by
  intro env v hE he
  rw [eval_with] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  have hmT := ihm env _ hE hm
  have hxT := ihk env _ hE hx
  have hyT := ihw env _ hE hy
  obtain ⟨_, _, xs, d, rfl, hA', hB', hA, hB, hkA, hd, hxs⟩ := hasV_map hmT
  have hEM := (hasV_fragTy hmT).2.2.2
  dsimp only at he
  ok_split he
  rename_i ys hys
  cases he
  obtain ⟨hysT, _⟩ := map_put_hasV hS.data hO P hPD hEM.1 hxs hxT hyT hys
  exact hasV_map_of' hA' hB' hA hB hkA hEM.1 hEM.2 hd hysT

end Cases

/-- Subject reduction for `eval_with`: on the fragment, a value that `eval_with` gives to an
expression of type `T`, in an environment whose variables have values of their types, is of type
`T`, given that the calls and the applications of function values give values of their result
types. -/
theorem eval_with_hasV (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTyW O qa P D S g n)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) : EvW O qa P D g n Γ e T := by
  induction h with
  | var hx hT =>
    intro env v hE he
    rw [eval_with] at he
    exact hE _ _ hx v he
  | int i => intro env v hE he; rw [eval_with] at he; cases he; trivial
  | bool b => intro env v hE he; rw [eval_with] at he; cases he; trivial
  | ite _ _ _ ihc iha ihb =>
    exact evW_ite iha ihb
  | letIn _ _ _ _ ihv ihb =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i w hw
    exact ihb _ v (envTy_bind hE (ihv env w hE hw)) he
  | @and Γ es hes ih =>
    intro env v hE he
    rw [eval_with] at he
    exact evW_and es v he
  | @or Γ es hes ih =>
    intro env v hE he
    rw [eval_with] at he
    exact evW_or es v he
  | not _ ih =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    cases he
    trivial
  | @implies Γ a b _ htb iha ihb =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    split at he
    · ok_split he
      cases he
      trivial
    · cases he
      trivial
  | @equals Γ a b T _ _ hEq iha ihb =>
    exact evW_setBool (Or.inr (Or.inr rfl))
  | plus ha _ iha ihb =>
    exact evW_arith iha ihb (Or.inl rfl)
  | minus ha _ iha ihb =>
    exact evW_arith iha ihb (Or.inr (Or.inl rfl))
  | times ha _ iha ihb =>
    exact evW_arith iha ihb (Or.inr (Or.inr (rfl)))
  | div ha _ iha ihb =>
    exact evW_divrem iha ihb (Or.inl rfl)
  | rem ha _ iha ihb =>
    exact evW_divrem iha ihb (Or.inr (Or.inl rfl))
  | mod ha _ iha ihb =>
    exact evW_divrem iha ihb (Or.inr (Or.inr (rfl)))
  | uminus ha ih =>
    exact evW_uminus ih
  | lt ha _ iha ihb =>
    exact evW_cmp iha ihb (Or.inl rfl)
  | gt ha _ iha ihb =>
    exact evW_cmp iha ihb (Or.inr (Or.inl rfl))
  | le ha _ iha ihb =>
    exact evW_cmp iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | ge ha _ iha ihb =>
    exact evW_cmp iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | bvLit hw h0 hx =>
    intro env v hE he; rw [eval_with] at he; cases he
    exact hasV_bv_of hw h0 hx
  | bvPlus ha _ iha ihb =>
    exact evW_bvarith iha ihb (Or.inl rfl)
  | bvMinus ha _ iha ihb =>
    exact evW_bvarith iha ihb (Or.inr (Or.inl rfl))
  | bvTimes ha _ iha ihb =>
    exact evW_bvarith iha ihb (Or.inr (Or.inr (rfl)))
  | bvDiv ha _ iha ihb =>
    exact evW_bvDivRem iha ihb (Or.inl rfl)
  | bvRem ha _ iha ihb =>
    exact evW_bvDivRem iha ihb (Or.inr (Or.inl rfl))
  | bvNeg ha ih =>
    exact evW_bvNeg ih
  | bvNot ha ih =>
    exact evW_bvNot ih
  | bvLt ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inl rfl)
  | bvGt ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inr (Or.inl rfl))
  | bvLe ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | bvGe ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | bvMod ha _ iha ihb =>
    exact evW_bvDivRem iha ihb (Or.inr (Or.inr rfl))
  | sDiv ha _ iha ihb =>
    exact evW_sdiv iha ihb (Or.inl rfl)
  | sRem ha _ iha ihb =>
    exact evW_sdiv iha ihb (Or.inr (Or.inl rfl))
  | sMod ha _ iha ihb =>
    exact evW_sdiv iha ihb (Or.inr (Or.inr (rfl)))
  | sLt ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inl rfl)
  | sGt ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inr (Or.inl rfl))
  | sLe ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | sGe ha _ iha ihb =>
    exact evW_bvcmp iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | @bv2int Γ _ s _ ha ih =>
    exact evW_bv2int ih
  | @int2bv Γ _ s w _ hw ih =>
    exact evW_int2bv hw
  | @strLit Γ cs h =>
    intro env v hE he
    rw [eval_with] at he
    cases he
    simpa only [HasV] using h
  | @strConcat Γ _ _ _ _ iha ihb =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    have hxT := iha env _ hE (eval_string_with_ok hx)
    have hyT := ihb env _ hE (eval_string_with_ok hy)
    simp only [HasV] at hxT hyT
    cases he
    simp only [HasV, append_chars_eq]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hxT c hc
    · exact hyT c hc
  | @strLen Γ _ _ ih =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    cases he
    trivial
  | @substr Γ a b c _ _ _ iha ihb ihc =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    ok_split he
    ok_split he
    have hxT := iha env _ hE (eval_string_with_ok hx)
    simp only [HasV] at hxT
    split at he
    · cases he
      simp [HasV]
    · cases he
      simp only [HasV, take_eq, drop_eq]
      intro c hc
      exact hxT c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  | u2s _ ih | s2u _ ih =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (ih env _ hE hx)
    simp only [Result.Ok.injEq] at he
    subst he
    exact hasV_bv_of hw hi0 hi
  | bvAnd _ _ iha ihb =>
    exact evW_bvbit iha ihb (Or.inl rfl)
  | bvOr _ _ iha ihb =>
    exact evW_bvbit iha ihb (Or.inr (Or.inl rfl))
  | bvXor _ _ iha ihb =>
    exact evW_bvbit iha ihb (Or.inr (Or.inr (rfl)))
  | @bvShl Γ _ _ _ w _ _ iha ihb =>
    exact evW_bvshift iha ihb (Or.inl rfl)
  | @bvAShr Γ _ _ _ w _ _ iha ihb =>
    exact evW_bvshift iha ihb (Or.inr (Or.inl rfl))
  | @bvLShr Γ _ _ _ w _ _ iha ihb =>
    exact evW_bvshift iha ihb (Or.inr (Or.inr (rfl)))
  | @narrow Γ _ s w v _ hv hvw ih =>
    exact evW_cast hv ih (Or.inl rfl)
  | @widen Γ _ s _ _ ha hwv ih =>
    intro env u hE he
    rw [eval_with] at he
    ok_split he
    rename_i x hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv (ih env _ hE hx)
    simp only [bv_cast, Result.Ok.injEq] at he
    subst he
    exact hasV_bvmk (by omega) _
  | @frac Γ k d hd =>
    exact evW_frac hd
  | rPlus ha _ iha ihb =>
    exact evW_rarith iha ihb (Or.inl rfl)
  | rMinus ha _ iha ihb =>
    exact evW_rarith iha ihb (Or.inr (Or.inl rfl))
  | rTimes ha _ iha ihb =>
    exact evW_rarith iha ihb (Or.inr (Or.inr (rfl)))
  | rDiv ha _ iha ihb =>
    exact evW_rDiv iha ihb
  | rNeg ha ih =>
    exact evW_rNeg ih
  | rLt ha _ iha ihb =>
    exact evW_rcmp iha ihb (Or.inl rfl)
  | rGt ha _ iha ihb =>
    exact evW_rcmp iha ihb (Or.inr (Or.inl rfl))
  | rLe ha _ iha ihb =>
    exact evW_rcmp iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | rGe ha _ iha ihb =>
    exact evW_rcmp iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | @invoke Γ s args hs hl _ hp ih =>
    exact evW_invoke hct hs hl hp ih
  | @app Γ f args As B s hs hf hl _ ihf ih =>
    exact evW_app hct hs hl ihf ih
  | assume _ _ ihp ihb =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    split at he
    · exact ihb env v hE he
    · cases he
  | assumeAll _ _ _ _ ihb =>
    intro env v hE he
    exact ihb env v hE (eval_with_propAssume_inv he)
  | assumeAlls _ _ _ _ _ _ ihb =>
    intro env v hE he
    exact ihb env v hE (eval_with_propAssume_inv he)
  | @adt Γ c d i fs args hc hl _ ih =>
    exact evW_adt hO hPD hc hl ih
  | @tuple Γ es Ts hT hl hes ih =>
    intro env v hE he
    rw [eval_with] at he
    ok_split he
    rename_i vs hvs
    cases he
    exact hasV_tuple_of hT (evW_list hE es Ts vs hl ih hvs)
  | @tupSel Γ e Ts i T he hi hT ih =>
    exact evW_tupSel hT ih
  | @isCons Γ a c d i fs hc _ ih =>
    exact evW_isCons
  | @sel Γ a x d i j T hx _ ih =>
    exact evW_sel hS hPD hx ih
  | @setEmpty Γ A hA =>
    intro env v hE he
    rw [eval_with, eval_list_with] at he
    dsimp only [set_insert_all] at he
    cases he
    rw [resolve_frag hO _ A hA.1]
    exact hasV_set_of hA.1 hA.2 (fun _ h => nomatch h)
  | @setOne Γ a A _ hEA ih =>
    exact evW_setOne hO hEA ih
  | @setAdd Γ s a A _ _ hCA ihs iha =>
    exact evW_setAdd ihs iha
  | @elementOf Γ a s A _ _ hCA iha ihs =>
    exact evW_setBool (Or.inl rfl)
  | @subsetOf Γ s u A _ _ hCA ihs ihu =>
    exact evW_setBool (Or.inr (Or.inl rfl))
  | @setUnion Γ s u A _ _ hCA ihs ihu =>
    exact evW_setUnion ihs ihu
  | @setInter Γ s u A _ _ hCA ihs ihu =>
    exact evW_setFilter ihs (Or.inl rfl)
  | @setDiff Γ s u A _ _ hCA ihs ihu =>
    exact evW_setFilter ihs (Or.inr rfl)
  | @mapApply Γ m k A B _ _ ihm ihk =>
    exact evW_mapApply hO hS hPD ihm ihk
  | @mapUpdated Γ m k w A B _ _ _ ihm ihk ihw =>
    exact evW_mapUpdated hO hS hPD ihm ihk ihw

end EvalWith

section Calls
variable {O : Oracle} {qa : Question → Bool} {P : Program} {D : List Data} {S : List Sig}
  {g : Bool} {n : Int}

variable (O qa P D S g) in
/-- The applications of function values of the signatures of `S` to values of their types, with
any fuel, give values of their result types: what `CallTyW` asks of them, which the typing of
function values (`FunTyping`) has to give. -/
def AppTyW : Prop :=
  ∀ n, ∀ s ∈ S, s.app = true → ∀ f vs v, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    apply_with O qa P g n f vs = .Ok v → HasV D v s.ret

omit [FunCodes] in
theorem call_with_zero (hn : n ≤ 0) (f tps tenv vs) :
    call_with O qa P g n f tps tenv vs = .OutOfFuel := by
  rw [call_with, dite_eq_left_of_eq_true (eq_true hn)]

omit [FunCodes] in
theorem call_with_body {G : Graph} {s : Sig} {body : Expr} (h : HasBody G P s body)
    (hn : ¬n ≤ 0) (tps tenv vs) : call_with O qa P g n s.name tps tenv vs =
      match bind_all (s.params.map Prod.fst) vs with
      | .Ok bs => eval_with O qa P g (n - 1) (Env.Env (bind_types [] tps tenv) bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  obtain ⟨-, hl⟩ := h
  cases P with
  | Program fs _ _ _ _ _ =>
  dsimp only at hl
  rw [call_with, dite_eq_right_of_eq_false (eq_false hn)]
  simp only [hl]; rfl

omit [FunCodes] in
/-- A function that isn't one of the program has no value. -/
theorem call_with_no_fun {f : Id}
    (hp : match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs f ≠ .Ok fd)
    (tps tenv vs) (v : Value) : call_with O qa P g n f tps tenv vs ≠ .Ok v := by
  intro hc
  by_cases hn : n ≤ 0
  · rw [call_with_zero hn] at hc; cases hc
  cases P with
  | Program fs _ _ _ _ _ =>
  dsimp only at hp
  rw [call_with, dite_eq_right_of_eq_false (eq_false hn)] at hc
  dsimp only at hc
  cases hl : lookup_fun fs f with
  | Ok fd => exact hp fd hl
  | Stuck => rw [hl] at hc; cases hc
  | OutOfFuel => rw [hl] at hc; cases hc

/-- The calls of a program typed by `ProgTy` with a graph that answers no function, and so whose
functions that are no predicates have bodies of their types, give values of their types, with
any fuel, given that the applications of function values do (`AppTyW`). -/
theorem callTyW_of (hO : O.Sound) (hS : SigOk D S) {G : Graph} (hP : ProgTy G O D S P)
    (hG : ∀ f, G f = none) (happ : AppTyW O qa P D S g) :
    ∀ (k : Nat) (n : Int), n.toNat = k → CallTyW O qa P D S g n
  | 0, n, hn => ⟨fun _ _ _ _ _ _ _ hc => (by rw [call_with_zero (by omega)] at hc; cases hc),
      fun s hs ha => happ n s hs ha⟩
  | k + 1, n, hn => by
    have ih := callTyW_of hO hS hP hG happ k (n - 1) (by omega)
    refine ⟨?_, fun s hs ha => happ n s hs ha⟩
    intro s hs hp tenv vs v hvs hc
    have hn : ¬n ≤ 0 := by omega
    rcases hP.np hs hp with ⟨-, ⟨body, hbody, hbty⟩ | ⟨gf, hg, -⟩ | hfl⟩ | ha
    · rw [call_with_body hbody hn] at hc
      ok_split hc
      rename_i bs hbs
      have hE : EnvTy D s.params (Env.Env (bind_types [] [] tenv) bs) := by
        intro x T hx w hw
        obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
        rw [lookup_var_det hw hu]; exact huT
      exact eval_with_hasV hO hS hP.data ih hbty _ _ hE hc
    · rw [hG] at hg; cases hg
    · exact absurd hc (call_with_no_fun hfl.2.2.1 _ _ _ _)
    · exact absurd hc (call_with_no_fun ha.2.2.1 _ _ _ _)

theorem callTyW_of' (hO : O.Sound) (hS : SigOk D S) {G : Graph} (hP : ProgTy G O D S P)
    (hG : ∀ f, G f = none) (happ : AppTyW O qa P D S g) (n : Int) : CallTyW O qa P D S g n :=
  callTyW_of hO hS hP hG happ _ n rfl

end Calls

end Inox.Bridge
