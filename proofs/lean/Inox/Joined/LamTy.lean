/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.FMono

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

/-!
## The types of the results of lambdas of integers and Booleans

A body built from integer and Boolean literals, variables of these types, integer arithmetic,
comparisons, Boolean connectives, conditionals and `let`s has, where it has a value, a value of
the type `ibTy` gives it, in environments whose variables have values of their types
(`eval_primTy`). The link uses it to type the closures of the lambdas it names by constants.
-/

/-- The type of a variable in a context of types. -/
def ibVarTy : List (Id × Ty) → Id → Option Ty
  | [], _ => none
  | (y, T) :: rest, x => if x = y then some T else ibVarTy rest x

/-- The type, integer or Boolean, of an expression of integer and Boolean operations. -/
def ibTy (Γ : List (Id × Ty)) : Expr → Option Ty
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Variable x => match ibVarTy Γ x with
    | some .IntegerType => some .IntegerType
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b =>
    match ibTy Γ a, ibTy Γ b with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | _, _ => none
  | .UMinus a => match ibTy Γ a with
    | some .IntegerType => some .IntegerType
    | _ => none
  | .LessThan _ _ | .LessEquals _ _ | .GreaterThan _ _ | .GreaterEquals _ _ | .Equals _ _
  | .And _ | .Or _ | .Not _ | .Implies _ _ => some .BooleanType
  | .IfExpr _ t e => match ibTy Γ t, ibTy Γ e with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | some .BooleanType, some .BooleanType => some .BooleanType
    | _, _ => none
  | .Let y v b => match ibTy Γ v with
    | some T => ibTy ((y, T) :: Γ) b
    | none => none
  | _ => none

/-- The value `v` is of the integer or Boolean type `T`. -/
def IBV : Ty → Value → Prop
  | .IntegerType, .IntV _ => True
  | .BooleanType, .BoolV _ => True
  | _, _ => False

/-- The integer and the Boolean types. -/
def isIB : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The variables of `Γ` of the integer or the Boolean type have values of their types in `vs`. -/
def IBEnv (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → isIB T = true → ∀ w, lookup_var vs x = .Ok w → IBV T w

theorem ibEnv_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : IBEnv Γ vs) (y : Id)
    {T : Ty} {v : Value} (hv : isIB T = true → IBV T v) :
    IBEnv ((y, T) :: Γ) (.Binding y v :: vs) := by
  intro x U hx hp w hw
  simp only [ibVarTy, lookup_var] at hx hw
  split at hx
  · simp only [Option.some.injEq, Result.Ok.injEq, *, dite_true] at hx hw
    subst hx hw; exact hv hp
  · simp only [*, dite_false] at hw
    exact h x U hx hp w hw

theorem ibv_int {v : Value} (h : IBV .IntegerType v) : ∃ i, v = .IntV i := by
  cases v <;> simp [IBV] at h ⊢

set_option hygiene false in
/-- The case of an integer operation of two operands in the proof of `eval_primTy`. -/
macro "int_bin" : tactic => `(tactic| (
  split at hT
  · rename_i ha hb
    cases hT
    split at hv
    · rename_i va hva
      split at hv
      · rename_i vb hvb
        obtain ⟨i, rfl⟩ := ibv_int (ih _ (by omega) Γ _ ha tys vs hE va hva)
        obtain ⟨j, rfl⟩ := ibv_int (ih _ (by omega) Γ _ hb tys vs hE vb hvb)
        simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod] at hv
        (try split at hv) <;> (first | (cases hv; done) | (cases hv; trivial))
      all_goals cases hv
    all_goals cases hv
  · cases hT))

set_option hygiene false in
/-- The case of an operation with a Boolean value in the proof of `eval_primTy`. -/
macro "bool_op" : tactic => `(tactic| (
  cases hT
  repeat' (first | (cases hv; done) | (cases hv; trivial) | split at hv)))

section
variable {O : Oracle} {P : Program} {n : Int}

theorem eval_bool_ok' {env : Env} {e : Expr} {b : Bool} (h : eval_bool O P n env e = .Ok b) :
    eval O P n env e = .Ok (.BoolV b) := by
  rw [eval_bool] at h
  split at h
  · rename_i v hv; cases v <;> simp_all
  · cases h
  · cases h

theorem eval_and_ib {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_and O P n env es = .Ok v → IBV .BooleanType v
  | [], v, h => by rw [eval_and] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_and] at h
    split at h
    · split at h
      · exact eval_and_ib h
      · cases h; trivial
    · cases h
    · cases h

theorem eval_or_ib {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_or O P n env es = .Ok v → IBV .BooleanType v
  | [], v, h => by rw [eval_or] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_or] at h
    split at h
    · split at h
      · cases h; trivial
      · exact eval_or_ib h
    · cases h
    · cases h

set_option maxHeartbeats 1000000 in
/-- An expression of the type `T` for `ibTy` has, where it has a value, a value of `T`. -/
theorem eval_primTy_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ Γ T, ibTy Γ e = some T →
    ∀ tys vs, IBEnv Γ vs → ∀ v, eval O P n (.Env tys vs) e = .Ok v → IBV T v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs Γ T hT tys vs hE v hv
    cases e <;> (try (simp [ibTy] at hT; done)) <;> simp only [ibTy] at hT <;>
      (try simp at hs) <;> rw [eval] at hv <;> (try simp only [env_vars, env_bind] at hv)
    case succ.Plus a b => int_bin
    case succ.Minus a b => int_bin
    case succ.Times a b => int_bin
    case succ.Division a b => int_bin
    case succ.Remainder a b => int_bin
    case succ.Modulo a b => int_bin
    case succ.LessThan => bool_op
    case succ.LessEquals => bool_op
    case succ.GreaterThan => bool_op
    case succ.GreaterEquals => bool_op
    case succ.Equals => bool_op
    case succ.Not => bool_op
    case succ.Implies => bool_op
    case succ.And => cases hT; exact eval_and_ib hv
    case succ.Or => cases hT; exact eval_or_ib hv
    case succ.IntegerLiteral => cases hT; cases hv; trivial
    case succ.BooleanLiteral => cases hT; cases hv; trivial
    case succ.UMinus a =>
      split at hT
      · rename_i ha
        cases hT
        split at hv
        · rename_i va hva
          obtain ⟨i, rfl⟩ := ibv_int (ih _ (by omega) Γ _ ha tys vs hE va hva)
          simp only [arith_neg] at hv
          cases hv; trivial
        all_goals cases hv
      · cases hT
    case succ.IfExpr c t f =>
      split at hT
      all_goals try (cases hT; done)
      all_goals
        rename_i ht hf
        cases hT
        split at hv
        · split at hv
          · exact ih _ (by omega) Γ _ ht tys vs hE v hv
          · exact ih _ (by omega) Γ _ hf tys vs hE v hv
        all_goals cases hv
    case succ.Let y val body =>
      split at hT
      · rename_i T0 hval
        split at hv
        · rename_i w hw
          exact ih _ (by omega) _ T hT tys _
            (ibEnv_cons hE y fun _ => ih _ (by omega) Γ T0 hval tys vs hE w hw) v hv
        all_goals cases hv
      · cases hT
    case succ.Variable x =>
      split at hT
      all_goals try (cases hT; done)
      all_goals
        rename_i hx
        cases hT
        exact hE x _ hx rfl v hv
/-- An expression of the type `T` for `ibTy` has, where it has a value, a value of `T`, in
environments whose variables of `Γ` have values of their types. -/
theorem eval_primTy {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (hT : ibTy Γ e = some T)
    {tys : List TypeBinding} {vs : List Binding} (hE : IBEnv Γ vs) {v : Value}
    (hv : eval O P n (.Env tys vs) e = .Ok v) : IBV T v :=
  eval_primTy_s _ e (Nat.lt_succ_self _) Γ T hT tys vs hE v hv
end

/-- The context of the parameters `ids` of the types `Ts`, without their refinements. -/
def ibCtx : List Id → List Ty → List (Id × Ty)
  | x :: ids, T :: Ts => (x, baseTy T) :: ibCtx ids Ts
  | _, _ => []

/-- A value of a type whose type without refinements is the integer or the Boolean type is of it. -/
theorem ibv_of_ofTy {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {x : Value}, OfTy cs ss T x → isIB (baseTy T) = true → IBV (baseTy T) x
  | _, _, .int _, _ | _, _, .bool _, _ => trivial
  | _, _, .refine h, hp => by rw [baseTy] at hp ⊢; exact ibv_of_ofTy h hp
  | _, _, .real _, hp | _, _, .adt .., hp | _, _, .bv _, hp | _, _, .char _, hp | _, _, .unit, hp
  | _, _, .tparam .., hp | _, _, .fn, hp | _, _, .set _, hp | _, _, .map .., hp
  | _, _, .tuple _, hp => by simp [baseTy, isIB] at hp

theorem ofTy_of_ibv {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {x : Value}, IBV T x → OfTy cs ss T x
  | .IntegerType, .IntV _, _ => .int _
  | .BooleanType, .BoolV _, _ => .bool _

/-- Arguments of the types `Ts` bound to the parameters `ids` give values of their types to the
variables of `ibCtx ids Ts ++ Γ`. -/
theorem ibEnv_bind {cs : List Constructor} {ss : List ADTSort} {Γ : List (Id × Ty)}
    {vs : List Binding} (hE : IBEnv Γ vs) :
    ∀ {ids : List Id} {xs : List Value} {Ts : List Ty} {bs : List Binding},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → bind_all ids xs = .Ok bs →
        IBEnv (ibCtx ids Ts ++ Γ) (append_env bs vs)
  | [], [], [], bs, _, hb => by
    rw [bind_all] at hb; cases hb; simpa [ibCtx, append_env] using hE
  | [], _ :: _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, hb => by simp [bind_all] at hb
  | x :: ids, v :: xs, T :: Ts, bs, .cons hv hr, hb => by
    rw [bind_all] at hb
    split at hb
    · rename_i bs' hbs
      cases hb
      simp only [ibCtx, List.cons_append, append_env]
      exact ibEnv_cons (ibEnv_bind hE hr hbs) x (ibv_of_ofTy hv)
    · cases hb
    · cases hb

/-- A closure of a lambda whose body is of the type of the result of a type of function values,
where its parameters have the types of the parameters of that type and the variables it captures
have values of their types, is a function value of that type. -/
theorem funPlain_lam {O : Oracle} (hO : O.Sound) {R : InputRead} {Γ : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs : List Binding} (hpe : erase_all (O.resolve_all tys (param_types ps)) = erase_all Ts)
    (hU : ibTy (ibCtx (param_ids ps) Ts ++ Γ) b = some (baseTy U)) (hE : IBEnv Γ vs) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) := by
  refine ⟨⟨ps, b, _, rfl, by simpa only [env_types] using hpe⟩, fun xs hxs m r hr => ?_⟩
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    have hpv := eval_primTy hU (ibEnv_bind hE (args_ofTy hxs) hbs) hr
    refine ⟨ofTy_of_ibv hpv, fun _ => ?_⟩
    cases U <;> simp_all [FunInner, baseTy, IBV]
  · cases hr
  · cases hr

end Inox.Joined
