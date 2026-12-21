/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.CheckEquiv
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

/-- The type `o` is the integer or the Boolean type `T`. -/
def ibSame : Option Ty → Ty → Bool
  | some .IntegerType, .IntegerType => true
  | some .BooleanType, .BooleanType => true
  | _, _ => false

theorem ibSame_spec {o : Option Ty} {T : Ty} (h : ibSame o T = true) :
    o = some T ∧ intOrBool T = true := by
  unfold ibSame at h; split at h <;> simp_all [intOrBool]

/-- The arguments `as` are variables or literals of the integer and Boolean types `Ts`. -/
def ibAtoms (Γ : List (Id × Ty)) : List Expr → List Ty → Bool
  | [], [] => true
  | .Variable y :: as, T :: Ts => ibSame (ibVarTy Γ y) T && ibAtoms Γ as Ts
  | .IntegerLiteral _ :: as, .IntegerType :: Ts => ibAtoms Γ as Ts
  | .BooleanLiteral _ :: as, .BooleanType :: Ts => ibAtoms Γ as Ts
  | _, _ => false

mutual
/-- The type, integer or Boolean, of an expression of integer and Boolean operations, where the
functions of `F` are called at their integer and Boolean types (`ibFunsOk`). -/
def ibTy (Γ : List (Id × Ty)) (e : Expr) (F : List (Id × List Ty × Ty) := []) : Option Ty :=
  match e with
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Variable x => match ibVarTy Γ x with
    | some .IntegerType => some .IntegerType
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b =>
    match ibTy Γ a F, ibTy Γ b F with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | _, _ => none
  | .UMinus a => match ibTy Γ a F with
    | some .IntegerType => some .IntegerType
    | _ => none
  | .LessThan _ _ | .LessEquals _ _ | .GreaterThan _ _ | .GreaterEquals _ _ | .Equals _ _
  | .And _ | .Or _ | .Not _ | .Implies _ _ => some .BooleanType
  | .IfExpr _ t e => match ibTy Γ t F, ibTy Γ e F with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | some .BooleanType, some .BooleanType => some .BooleanType
    | _, _ => none
  | .Let y v b => match ibTy Γ v F with
    | some T => ibTy ((y, T) :: Γ) b F
    | none => none
  | .Application (.Variable f) as => match ibVarTy Γ f with
    | some (.FunctionType Ts U) => if intOrBool U && ibAtoms Γ as Ts then some U else none
    | _ => none
  | .FunctionInvocation f [] as => match F.lookup f with
    | some (Ts, U) => if intOrBool U && ibArgsTy Γ as Ts F then some U else none
    | none => none
  | _ => none

/-- The arguments `as` are of the integer and Boolean types `Ts` (`ibTy`). -/
def ibArgsTy (Γ : List (Id × Ty)) (as : List Expr) (Ts : List Ty)
    (F : List (Id × List Ty × Ty)) : Bool :=
  match as, Ts with
  | [], [] => true
  | a :: as, T :: Ts => ibSame (ibTy Γ a F) T && ibArgsTy Γ as Ts F
  | _, _ => false
end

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

/-- The variables of `Γ` of types of functions of integers and Booleans to integers or Booleans
have values whose applications to arguments of these types give values of the type of the
result. -/
def IBFEnv (O : Oracle) (qa : Question → Bool) (P : Program) (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x Ts U, ibVarTy Γ x = some (.FunctionType Ts U) → intOrBool U = true →
    ∀ w, lookup_var vs x = .Ok w → ∀ n xs r, List.Forall₂ IBV Ts xs →
      apply_with O qa P true n w xs = .Ok r → IBV U r

/-- The types that aren't types of functions. -/
def NoFnTy (T : Ty) : Prop := ∀ As B, T ≠ .FunctionType As B

theorem ibfEnv_cons {O : Oracle} {qa : Question → Bool} {P : Program} {Γ : List (Id × Ty)} {vs : List Binding}
    (h : IBFEnv O qa P Γ vs) (y : Id) {T : Ty} (hT : NoFnTy T) (v : Value) :
    IBFEnv O qa P ((y, T) :: Γ) (.Binding y v :: vs) := by
  intro x Ts U hx hU w hw
  simp only [ibVarTy, lookup_var] at hx hw
  split at hx
  · cases hx; exact absurd rfl (hT Ts U)
  · simp only [*, dite_false] at hw
    exact h x Ts U hx hU w hw

theorem noFnTy_ib {T : Ty} (h : intOrBool T = true) : NoFnTy T := by
  intro As B hT; subst hT; simp [intOrBool] at h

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
        obtain ⟨i, rfl⟩ := ibv_int (ih _ (by omega) Γ _ ha tys vs hE hF va hva)
        obtain ⟨j, rfl⟩ := ibv_int (ih _ (by omega) Γ _ hb tys vs hE hF vb hvb)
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
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}

theorem eval_bool_ok' {env : Env} {e : Expr} {b : Bool} (h : eval_bool_with O qa P true n env e = .Ok b) :
    eval_with O qa P true n env e = .Ok (.BoolV b) := by
  rw [eval_bool_with] at h
  split at h
  · rename_i v hv; cases v <;> simp_all
  · cases h
  · cases h

theorem eval_and_ib {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_and_with O qa P true n env es = .Ok v → IBV .BooleanType v
  | [], v, h => by rw [eval_and_with] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_and_with] at h
    split at h
    · split at h
      · exact eval_and_ib h
      · cases h; trivial
    · cases h
    · cases h

theorem eval_or_ib {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_or_with O qa P true n env es = .Ok v → IBV .BooleanType v
  | [], v, h => by rw [eval_or_with] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_or_with] at h
    split at h
    · split at h
      · cases h; trivial
      · exact eval_or_ib h
    · cases h
    · cases h

/-- The types that `ibTy` gives are the integer and the Boolean types. -/
theorem ibTy_ib_s {F : List (Id × List Ty × Ty)} : ∀ s, ∀ (Γ : List (Id × Ty)) (e : Expr),
    sizeOf e < s → ∀ T, ibTy Γ e F = some T → intOrBool T = true := by
  intro s
  induction s with
  | zero => intro _ _ hs; omega
  | succ s ih =>
    intro Γ e hs T h
    unfold ibTy at h
    split at h <;> (repeat' split at h) <;> (try (cases h; rfl)) <;> (try (cases h; done))
    all_goals first
      | exact ih _ _ (by simp at hs; omega) _ h
      | (rename_i hc; cases h; simp only [Bool.and_eq_true] at hc; exact hc.1)

theorem ibTy_ib {F : List (Id × List Ty × Ty)} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : ibTy Γ e F = some T) :
    intOrBool T = true :=
  ibTy_ib_s _ Γ e (Nat.lt_succ_self _) T h

theorem ibAtoms_cons {Γ : List (Id × Ty)} {a : Expr} {as : List Expr} {T : Ty} {Ts : List Ty}
    (h : ibAtoms Γ (a :: as) (T :: Ts) = true) : ibAtoms Γ as Ts = true ∧
      ((∃ y, a = .Variable y ∧ ibVarTy Γ y = some T ∧ intOrBool T = true) ∨
        (∃ i, a = .IntegerLiteral i ∧ T = .IntegerType) ∨
        (∃ b, a = .BooleanLiteral b ∧ T = .BooleanType)) := by
  cases a
  case Variable y =>
    simp only [ibAtoms, Bool.and_eq_true] at h
    obtain ⟨hs, h⟩ := h
    exact ⟨h, .inl ⟨y, rfl, ibSame_spec hs⟩⟩
  case IntegerLiteral i =>
    cases T <;> simp only [ibAtoms] at h <;> first | exact ⟨h, .inr (.inl ⟨i, rfl, rfl⟩)⟩ | cases h
  case BooleanLiteral b =>
    cases T <;> simp only [ibAtoms] at h <;> first | exact ⟨h, .inr (.inr ⟨b, rfl, rfl⟩)⟩ | cases h
  all_goals simp [ibAtoms] at h

/-- Arguments that are variables or literals of the types `Ts` evaluate to values of these
types. -/
theorem ibAtoms_eval {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding}
    (hE : IBEnv Γ vs) : ∀ {as : List Expr} {Ts : List Ty} {xs : List Value},
      ibAtoms Γ as Ts = true → eval_list_with O qa P true n (.Env tys vs) as = .Ok xs →
        List.Forall₂ IBV Ts xs
  | [], [], xs, _, h => by rw [eval_list_with] at h; cases h; exact .nil
  | [], _ :: _, _, ha, _ => by simp [ibAtoms] at ha
  | a :: as, [], _, ha, _ => by unfold ibAtoms at ha; split at ha <;> simp_all
  | a :: as, T :: Ts, xs, ha, h => by
    obtain ⟨ha', hc⟩ := ibAtoms_cons ha
    rw [eval_list_with] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i ws hws
        cases h
        refine .cons ?_ (ibAtoms_eval hE ha' hws)
        rcases hc with ⟨y, rfl, hy, hib⟩ | ⟨i, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
        · rw [eval_with] at hv
          simp only [env_vars] at hv
          exact hE _ _ hy (by cases T <;> simp_all [isIB, intOrBool]) v hv
        · rw [eval_with] at hv; cases hv; trivial
        · rw [eval_with] at hv; cases hv; trivial
      all_goals cases h
    all_goals cases h

/-- The calls of the functions of `F` without type arguments, with the fuel `n`, on values of
the types of their parameters, give values of the types of their results. -/
def IBCalls (O : Oracle) (qa : Question → Bool) (P : Program) (F : List (Id × List Ty × Ty))
    (n : Int) : Prop :=
  ∀ f Ts U, F.lookup f = some (Ts, U) → ∀ tenv xs r, List.Forall₂ IBV Ts xs →
    call_with O qa P true n f [] tenv xs = .Ok r → IBV U r

theorem ibCalls_nil : IBCalls O qa P [] n := fun _ _ _ h => by simp at h

/-- Arguments of the types `Ts` (`ibArgsTy`), each of which has, where it has a value, a value
of its type, evaluate to values of these types. -/
theorem ibArgs_eval {Γ : List (Id × Ty)} {F : List (Id × List Ty × Ty)} {tys : List TypeBinding}
    {vs : List Binding} : ∀ {as : List Expr} {Ts : List Ty} {xs : List Value},
      (∀ a ∈ as, ∀ T, ibTy Γ a F = some T → ∀ v,
        eval_with O qa P true n (.Env tys vs) a = .Ok v → IBV T v) →
      ibArgsTy Γ as Ts F = true → eval_list_with O qa P true n (.Env tys vs) as = .Ok xs →
        List.Forall₂ IBV Ts xs
  | [], [], xs, _, _, h => by rw [eval_list_with] at h; cases h; exact .nil
  | [], _ :: _, _, _, ha, _ => by simp [ibArgsTy] at ha
  | _ :: _, [], _, _, ha, _ => by simp [ibArgsTy] at ha
  | a :: as, T :: Ts, xs, ih, ha, h => by
    simp only [ibArgsTy, Bool.and_eq_true] at ha
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hs, -⟩ := ibSame_spec ha1
    rw [eval_list_with] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i ws hws
        cases h
        exact .cons (ih a (.head _) T hs v hv)
          (ibArgs_eval (fun b hb => ih b (.tail _ hb)) ha2 hws)
      all_goals cases h
    all_goals cases h

set_option maxHeartbeats 1000000 in
/-- An expression of the type `T` for `ibTy` has, where it has a value, a value of `T`, where
the calls of the functions of `F` do (`IBCalls`). -/
theorem eval_primTy_s (F : List (Id × List Ty × Ty)) (hC : IBCalls O qa P F n) :
    ∀ s, ∀ e : Expr, sizeOf e < s → ∀ Γ T, ibTy Γ e F = some T →
    ∀ tys vs, IBEnv Γ vs → IBFEnv O qa P Γ vs →
      ∀ v, eval_with O qa P true n (.Env tys vs) e = .Ok v → IBV T v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs Γ T hT tys vs hE hF v hv
    cases e <;> (try (simp [ibTy] at hT; done)) <;> (try simp only [ibTy] at hT) <;>
      (simp at hs) <;> rw [eval_with] at hv <;> (try simp only [env_vars, env_bind] at hv)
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
          obtain ⟨i, rfl⟩ := ibv_int (ih _ (by omega) Γ _ ha tys vs hE hF va hva)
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
          · exact ih _ (by omega) Γ _ ht tys vs hE hF v hv
          · exact ih _ (by omega) Γ _ hf tys vs hE hF v hv
        all_goals cases hv
    case succ.Let y val body =>
      split at hT
      · rename_i T0 hval
        split at hv
        · rename_i w hw
          exact ih _ (by omega) _ T hT tys _
            (ibEnv_cons hE y fun _ => ih _ (by omega) Γ T0 hval tys vs hE hF w hw)
            (ibfEnv_cons hF y (noFnTy_ib (ibTy_ib hval)) w) v hv
        all_goals cases hv
      · cases hT
    case succ.Variable x =>
      split at hT
      all_goals try (cases hT; done)
      all_goals
        rename_i hx
        cases hT
        exact hE x _ hx rfl v hv
    case succ.Application f as =>
      cases f <;> (try (simp [ibTy] at hT; done))
      rename_i x
      simp only [ibTy] at hT
      split at hT
      · rename_i Ts U hx
        split at hT
        · rename_i hc
          cases hT
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hU, ha⟩ := hc
          split at hv
          · rename_i w hw
            split at hv
            · rename_i xs hxs
              simp only [eval_with, env_vars] at hw
              exact hF x Ts T hx hU w hw n xs v (ibAtoms_eval hE ha hxs) hv
            all_goals cases hv
          all_goals cases hv
        · cases hT
      · cases hT
    case succ.FunctionInvocation f tps as =>
      cases tps with
      | cons _ _ => simp [ibTy] at hT
      | nil =>
        simp only [ibTy] at hT
        split at hT
        · rename_i Ts U hl
          split at hT
          · rename_i hc
            cases hT
            simp only [Bool.and_eq_true] at hc
            split at hv
            · rename_i xs hxs
              exact hC f Ts T hl _ xs v (ibArgs_eval (fun a ha T' hT' v' hv' =>
                ih _ (by have := List.sizeOf_lt_of_mem ha; omega) Γ T' hT' tys vs hE hF v' hv')
                hc.2 hxs) hv
            all_goals cases hv
          · cases hT
        · cases hT
/-- An expression of the type `T` for `ibTy` has, where it has a value, a value of `T`, in
environments whose variables of `Γ` have values of their types. -/
theorem eval_primTy {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (hT : ibTy Γ e = some T)
    {tys : List TypeBinding} {vs : List Binding} (hE : IBEnv Γ vs) (hF : IBFEnv O qa P Γ vs)
    {v : Value} (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) : IBV T v :=
  eval_primTy_s [] ibCalls_nil _ e (Nat.lt_succ_self _) Γ T hT tys vs hE hF v hv

/-- `eval_primTy`, where the calls of the functions of `F` give values of their types. -/
theorem eval_primTyF {F : List (Id × List Ty × Ty)} (hC : IBCalls O qa P F n) {Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} (hT : ibTy Γ e F = some T)
    {tys : List TypeBinding} {vs : List Binding} (hE : IBEnv Γ vs) (hF : IBFEnv O qa P Γ vs)
    {v : Value} (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) : IBV T v :=
  eval_primTy_s F hC _ e (Nat.lt_succ_self _) Γ T hT tys vs hE hF v hv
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
  | _, _, .tparam .., hp | _, _, .fn, hp | _, _, .set _ _ _, hp | _, _, .map .., hp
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

/-- Parameters of types that aren't function types keep `IBFEnv`. -/
theorem ibfEnv_bind {O : Oracle} {qa : Question → Bool} {P : Program} {Γ : List (Id × Ty)} {vs : List Binding}
    (hF : IBFEnv O qa P Γ vs) :
    ∀ {ids : List Id} {xs : List Value} {Ts : List Ty} {bs : List Binding},
      (∀ T ∈ Ts, NoFnTy (baseTy T)) → xs.length = Ts.length → bind_all ids xs = .Ok bs →
        IBFEnv O qa P (ibCtx ids Ts ++ Γ) (append_env bs vs)
  | [], [], _, bs, _, _, hb => by
    rw [bind_all] at hb; cases hb
    cases ‹List Ty› <;> simpa [ibCtx, append_env] using hF
  | [], _ :: _, _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: ids, v :: xs, T :: Ts, bs, hT, hl, hb => by
    rw [bind_all] at hb
    split at hb
    · rename_i bs' hbs
      cases hb
      simp only [ibCtx, List.cons_append, append_env]
      exact ibfEnv_cons (ibfEnv_bind hF (fun U hU => hT U (.tail _ hU)) (by simpa using hl) hbs)
        x (hT T (.head _)) v
    · cases hb
    · cases hb

/-- A context without types of functions gives `IBFEnv` to any environment. -/
theorem ibfEnv_of {O : Oracle} {qa : Question → Bool} {P : Program} {Γ : List (Id × Ty)} (vs : List Binding)
    (h : ∀ x T, ibVarTy Γ x = some T → NoFnTy T) : IBFEnv O qa P Γ vs :=
  fun x Ts U hx => absurd rfl (h x _ hx Ts U)

theorem ibfEnv_ints {O : Oracle} {qa : Question → Bool} {P : Program} (as : List (Id × Id)) (vs : List Binding) :
    IBFEnv O qa P (as.map fun p => (p.1, .IntegerType)) vs := by
  refine ibfEnv_of vs fun x T hx => ?_
  induction as with
  | nil => simp [ibVarTy] at hx
  | cons p as ih =>
    simp only [List.map_cons, ibVarTy] at hx
    split at hx
    · cases hx; exact noFnTy_ib rfl
    · exact ih hx

/-- The functions of the program. -/
def ibProgFuns : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- The functions of `F` are functions of `P` without type parameters, of the integer and
Boolean parameter and result types that `F` gives them, whose bodies are of the types of their
results (`ibTy`), where the functions of `F` are called at their types. -/
def ibFunsOk (P : Program) (F : List (Id × List Ty × Ty)) : Bool :=
  F.all fun (f, Ts, U) => intOrBool U && Ts.all intOrBool &&
    match lookup_fun (ibProgFuns P) f with
    | .Ok (.FunDef _ [] ids _ _ body) => ids.length == Ts.length &&
      ibSame (ibTy (ibCtx ids Ts) body F) U
    | _ => false

theorem ibMem_of_lookup {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: l, c, v, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hc; cases h; simp only [beq_iff_eq] at hc; subst hc; exact .head _
    · exact .tail _ (ibMem_of_lookup h)

theorem ibAppend_env_nil : ∀ bs : List Binding, append_env bs [] = bs
  | [] => rfl
  | b :: bs => by simp only [append_env, ibAppend_env_nil bs]

theorem ibVarTy_ibCtx_noFn : ∀ {ids : List Id} {Ts : List Ty}, Ts.all intOrBool = true →
    ∀ x T, ibVarTy (ibCtx ids Ts) x = some T → NoFnTy T
  | [], _, _, _, _, h => by simp [ibCtx, ibVarTy] at h
  | _ :: _, [], _, _, _, h => by simp [ibCtx, ibVarTy] at h
  | y :: ids, U :: Ts, hT, x, T, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [ibCtx, ibVarTy] at h
    split at h
    · cases h
      have hU := hT.1
      have : baseTy U = U := by cases U <;> simp_all [intOrBool, baseTy]
      rw [this]; exact noFnTy_ib hU
    · exact ibVarTy_ibCtx_noFn hT.2 x T h

/-- The calls of the functions of `ibFunsOk` give values of their types. -/
theorem ibCalls_of_ok {O : Oracle} {qa : Question → Bool} {P : Program}
    {F : List (Id × List Ty × Ty)} (h : ibFunsOk P F = true) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → IBCalls O qa P F n := by
  intro k
  induction k with
  | zero =>
    intro n hn f Ts U hl tenv xs r hxs hr
    rw [call_with, dite_eq_left (by omega)] at hr
    cases hr
  | succ k ih =>
    intro n hn f Ts U hl tenv xs r hxs hr
    rw [call_with] at hr
    split at hr
    · cases hr
    have hc := List.all_eq_true.mp h _ (ibMem_of_lookup hl)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hU, hTs⟩, hb⟩ := hc
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [ibProgFuns] at hb
    simp only at hr
    cases hfd : lookup_fun fs f with
    | Stuck => simp [hfd] at hr
    | OutOfFuel => simp [hfd] at hr
    | Ok fd =>
      rw [hfd] at hr hb
      obtain ⟨nm, tparams, ids, pts, rt, body⟩ := fd
      cases tparams with
      | cons _ _ => simp at hb
      | nil =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨-, hs⟩ := hb
        obtain ⟨hs, -⟩ := ibSame_spec hs
        simp only at hr
        cases hbs : bind_all ids xs with
        | Stuck => simp [hbs] at hr
        | OutOfFuel => simp [hbs] at hr
        | Ok bs =>
          rw [hbs] at hr
          simp only at hr
          have hE : IBEnv (ibCtx ids Ts) bs := by
            have := ibEnv_bind (cs := []) (ss := []) (Γ := []) (vs := [])
              (fun x T hx => by simp [ibVarTy] at hx)
              (List.Forall₂.imp (fun _ _ hv => ofTy_of_ibv hv) (List.forall₂_iff_get.mpr
                ⟨(List.Forall₂.length_eq hxs).symm, fun i h1 h2 => ?_⟩)) hbs
            · simpa [ibAppend_env_nil] using this
            · exact (List.forall₂_iff_get.mp hxs).2 i h2 h1
          exact eval_primTyF (ih (n - 1) (by omega)) hs hE
            (ibfEnv_of _ (ibVarTy_ibCtx_noFn hTs)) hr

/-- The functions of the program without type parameters, of integer and Boolean parameters and
result. -/
def ibCands (fs : List FunDef) : List (Id × List Ty × Ty) :=
  fs.filterMap fun
    | .FunDef f [] ids pts r _ =>
      if intOrBool r && pts.all intOrBool && ids.length == pts.length then some (f, pts, r)
      else none
    | _ => none

/-- Drops the functions of `F` whose bodies are not of the types of their results (`ibTy`), where
the functions of `F` are called at their types, until none is dropped. -/
def ibPrune (fs : List FunDef) : Nat → List (Id × List Ty × Ty) → List (Id × List Ty × Ty)
  | 0, F => F
  | k + 1, F =>
    let F' := F.filter fun (f, Ts, U) => match lookup_fun fs f with
      | .Ok (.FunDef _ [] ids _ _ body) => ibSame (ibTy (ibCtx ids Ts) body F) U
      | _ => false
    if F'.length == F.length then F else ibPrune fs k F'

/-- The functions of the program that lambdas of integer and Boolean operations may call: those
of `ibFunsOk`. -/
def ibFuns (P : Program) : List (Id × List Ty × Ty) :=
  let fs := ibProgFuns P
  let F := ibPrune fs (fs.length + 1) (ibCands fs)
  if ibFunsOk P F then F else []

theorem ibFuns_ok (P : Program) : ibFunsOk P (ibFuns P) = true := by
  unfold ibFuns
  dsimp only
  split
  · assumption
  · simp [ibFunsOk]

/-- The types whose erasures are those of parameters of integers and Booleans aren't types of
functions, without their refinements. -/
theorem noFn_of_params : ∀ {l Ts : List Ty}, (∀ T ∈ l, intOrBool T = true) →
    erase_all l = erase_all Ts → ∀ T ∈ Ts, NoFnTy (baseTy T)
  | [], [], _, _, _, h => by cases h
  | [], _ :: _, _, h, _, _ => by simp [erase_all] at h
  | _ :: _, [], _, h, _, _ => by simp [erase_all] at h
  | a :: l, T' :: Ts, hl, he, T, hT => by
    simp only [erase_all, List.cons.injEq] at he
    rcases List.mem_cons.mp hT with rfl | hT
    · intro As B hb
      have ha := hl a (.head _)
      have h1 : erase T = erase (.FunctionType As B) := by rw [erase_baseTy, hb]
      rw [← he.1] at h1
      cases a <;> simp [intOrBool, erase] at ha h1
    · exact noFn_of_params (fun U hU => hl U (.tail _ hU)) he.2 T hT

/-- A closure of a lambda whose body is of the type of the result of a type of function values,
where its parameters have the types of the parameters of that type and the variables it captures
have values of their types, is a function value of that type. -/
theorem funPlain_lam {O : Oracle} (_hO : O.Sound) {R : InputRead} {Γ : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs : List Binding} {F : List (Id × List Ty × Ty)}
    (hpe : erase_all (O.resolve_all tys (param_types ps)) = erase_all Ts)
    (hU : ibTy (ibCtx (param_ids ps) Ts ++ Γ) b F = some (baseTy U)) (hE : IBEnv Γ vs)
    (hF : ∀ qa, O.ConsistentC qa → IBFEnv O qa R.program Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    (hA : admissible O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) = true)
    (hFk : ibFunsOk R.program F = true := by first | exact ibFuns_ok _ | rfl) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) := by
  refine ⟨hA, ⟨ps, b, _, rfl, by simpa only [env_types] using hpe⟩, fun xs hxs qa hqa m r hr => ?_⟩
  rw [apply_with] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    have hpv := eval_primTyF (ibCalls_of_ok hFk _ _ le_rfl) hU (ibEnv_bind hE (args_ofTy hxs) hbs)
      (ibfEnv_bind (hF qa hqa) hTs (List.Forall₂.length_eq hxs) hbs) hr
    refine ⟨ofTy_of_ibv hpv, fun _ => ?_⟩
    cases U <;> simp_all [FunInner, baseTy, IBV]
  · cases hr
  · cases hr

theorem cc_none_closed {O : Oracle} {P : Program} {gt : List Instance} {e : Expr}
    (h : ∀ x, occurs_free x e = false) :
    ∀ (seen : List Id) (vs : List Binding),
      captured_ctx O P gt e seen vs = some [] ∧ captured_check O P gt e seen vs = true
  | _, [] => by simp [captured_ctx, captured_check]
  | seen, .Binding x _ :: vs => by
    have ih := cc_none_closed (O := O) (P := P) (gt := gt) h (x :: seen) vs
    simp [captured_ctx, captured_check, h x, ih.1, ih.2]

theorem subst_types_nil_ib : ∀ ts : List Ty, ts.all intOrBool = true → subst_types [] ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [subst_types, subst_types_nil_ib ts h.2]
    cases t <;> simp [intOrBool] at h <;> rfl

theorem erase_all_ib' : ∀ ts : List Ty, ts.all intOrBool = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [erase_all, erase_all_ib' ts h.2]
    cases t <;> simp [intOrBool] at h <;> rfl

theorem append_params_nil' : ∀ ps : List Param, append_params ps [] = ps
  | [] => rfl
  | p :: ps => by simp [append_params, append_params_nil' ps]

theorem occurs_free_params_ib : ∀ (ps : List Param) (x : Id),
    (param_types ps).all intOrBool = true → occurs_free_params x ps = false
  | [], _, _ => rfl
  | .Param y t :: ps, x, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at h
    have ht : occurs_free_type x t = false := by
      cases t <;> simp [intOrBool] at h <;> rfl
    simp [occurs_free_params, ht, occurs_free_params_ib ps x h.2]

/-- The closure of a lambda of integer and Boolean parameters whose body reads only them and
type checks, without instances, at the erased result type is admissible, whatever the captured
environment. -/
theorem admissible_closed_lam {O : Oracle} (_hO : O.Sound) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding}
    (hpi : (param_types ps).all intOrBool = true) (hsc : Inox.Scoped.inScope (param_ids ps) b = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hty : type_of P [] [] (zip_params (param_ids ps) (param_types ps)) b = some (erase U)) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true := by
  have hnf : ∀ x, occurs_free x (.Lambda ps b) = false := by
    intro x
    simp only [occurs_free, occurs_free_params_ib ps x hpi, Bool.false_or, Bool.and_eq_false_iff,
      Bool.not_eq_eq_eq_not]
    by_cases hb : occurs_free x b = true
    · left
      have := Inox.Scoped.free_of_inScope hsc hb
      simpa using Inox.Canon.mem_id_iff.mpr this
    · right; simpa using hb
  obtain ⟨hcc, hck⟩ := cc_none_closed (O := O) (P := P) (gt := []) hnf [] vs
  unfold admissible
  simp only [decide_eq_true_eq]
  refine ⟨[], ?_⟩
  simp only [instances_ok, Bool.true_and]
  simp only [erase, value_checks, value_type, env_subst, hcc, append_params_nil',
    subst_types_nil_ib _ hpi, hty, hck, erase_all_ib' _ hpi]
  simp only [Bool.and_true]
  refine @decide_eq_true _ (Classical.propDecidable _) ?_
  show Ty.FunctionType (erase_all (param_types ps)) (erase (erase U)) =
    Ty.FunctionType (erase_all (erase_all Ts)) (erase (erase U))
  rw [← hpe, erase_all_ib' _ hpi, erase_all_ib' _ hpi]



theorem ctx_type_append' (x : Id) : ∀ (A B : List Param),
    ctx_type (append_params A B) x =
      (match ctx_type A x with | some t => some t | none => ctx_type B x)
  | [], B => by simp [append_params, ctx_type]
  | .Param y t :: A, B => by
    by_cases h : x = y
    · subst h; simp [append_params, ctx_type]
    · simp [append_params, ctx_type, h, ctx_type_append' x A B]

theorem ctx_type_zip_some (x : Id) : ∀ (ids : List Id) (ts : List Ty),
    x ∈ ids → ids.length ≤ ts.length → ∃ t, ctx_type (zip_params ids ts) x = some t
  | [], _, h, _ => by simp at h
  | _ :: _, [], _, h => by simp at h
  | y :: ids, t :: ts, h, hl => by
    by_cases hy : x = y
    · subst hy; exact ⟨t, by simp [zip_params, ctx_type]⟩
    · have h' : x ∈ ids := by simpa [hy] using h
      obtain ⟨u, hu⟩ := ctx_type_zip_some x ids ts h' (by simpa using hl)
      exact ⟨u, by simp [zip_params, ctx_type, hy, hu]⟩

theorem ctx_type_zip_none (x : Id) : ∀ (ids : List Id) (ts : List Ty),
    x ∉ ids → ctx_type (zip_params ids ts) x = none
  | [], _, _ => by simp [zip_params, ctx_type]
  | _ :: _, [], _ => by simp [zip_params, ctx_type]
  | y :: ids, t :: ts, h => by
    simp only [List.mem_cons, not_or] at h
    simp [zip_params, ctx_type, h.1, ctx_type_zip_none x ids ts h.2]

/-- A closure of a lambda of integer and Boolean parameters, whose body type checks under the
consistent instances `gt` in the context of the types of the captured values that it reads, is
admissible. -/
theorem admissible_lam_gt {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding} {Γ : List Param} {gt : List Instance}
    (hgt : instances_ok P gt gt = true)
    (hpi : (param_types ps).all intOrBool = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hvs : ∀ x, x ∉ param_ids ps → occurs_free x b = true → ∃ v t, lookup_var vs x = .Ok v ∧
      value_type O P gt v = some t ∧ ctx_type Γ x = some t ∧ Inox.QEquiv.capOk O P gt v = true)
    (hty : type_of P gt [] (append_params (zip_params (param_ids ps) (param_types ps)) Γ) b =
      some (erase U)) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true := by
  have hfree : ∀ x, occurs_free x (.Lambda ps b) = true → x ∉ param_ids ps ∧ occurs_free x b = true := by
    intro x hx
    simp only [occurs_free, occurs_free_params_ib ps x hpi, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true'] at hx
    refine ⟨fun hm => ?_, hx.2⟩
    have := Inox.Canon.mem_id_iff.mpr hm
    rw [hx.1] at this; cases this
  obtain ⟨C, hC⟩ : ∃ C, captured_ctx O P gt (.Lambda ps b) [] vs = some C := by
    cases hc : captured_ctx O P gt (.Lambda ps b) [] vs with
    | some C => exact ⟨C, rfl⟩
    | none =>
      obtain ⟨x, v, hx, -, hl, hvt⟩ := (Inox.QEquiv.cc_none_iff O P gt _ [] vs).mp hc
      obtain ⟨hxp, hxb⟩ := hfree x hx
      obtain ⟨v', t, hl', hvt', -⟩ := hvs x hxp hxb
      rw [hl] at hl'; cases hl'
      rw [hvt] at hvt'; cases hvt'
  have hck : captured_check O P gt (.Lambda ps b) [] vs = true := by
    refine (Inox.QEquiv.ck_iff O P gt _ [] vs).mpr fun x v hx _ hl => ?_
    obtain ⟨hxp, hxb⟩ := hfree x hx
    obtain ⟨v', t, hl', -, -, hok⟩ := hvs x hxp hxb
    rw [hl] at hl'; cases hl'; exact hok
  have hty' : type_of P gt [] (append_params (zip_params (param_ids ps) (param_types ps)) C) b =
      some (erase U) := by
    rw [← hty]
    refine Inox.QEquiv.type_of_ctx_congr P gt hO.toSoundRest [] b _ _ fun x hx => ?_
    rw [ctx_type_append', ctx_type_append']
    by_cases hxp : x ∈ param_ids ps
    · obtain ⟨t, ht⟩ := ctx_type_zip_some x (param_ids ps) (param_types ps) hxp
        (by rw [Inox.Simplified.param_ids_length, param_types_len])
      rw [ht]
    · rw [ctx_type_zip_none x _ _ hxp]
      obtain ⟨v, t, hl, hvt, hΓ, -⟩ := hvs x hxp hx
      have hfl : occurs_free x (.Lambda ps b) = true := by
        simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        refine .inr ⟨?_, hx⟩
        cases hm : mem_id x (param_ids ps)
        · rfl
        · exact absurd (Inox.Canon.mem_id_iff.mp hm) hxp
      rw [Inox.QEquiv.cc_type O P gt _ [] vs C hC x hfl rfl]
      simp only [hl, hvt, hΓ]
  unfold admissible
  simp only [decide_eq_true_eq]
  refine ⟨gt, ?_⟩
  simp only [hgt, Bool.true_and]
  simp only [erase, value_checks, value_type, env_subst, hC, subst_types_nil_ib _ hpi, erase_all_ib' _ hpi, hty', hck]
  simp only [Bool.and_true]
  refine @decide_eq_true _ (Classical.propDecidable _) ?_
  rw [hpe, erase_all_erase_all]

/-- The closure of a lambda of integer and Boolean parameters whose body type checks, without
instances, at the erased result type, where the variables that it captures have the types of
their values, which check, is admissible. -/
theorem admissible_lam {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding} {Γ : List Param}
    (hpi : (param_types ps).all intOrBool = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hvs : ∀ x, x ∉ param_ids ps → occurs_free x b = true → ∃ v t, lookup_var vs x = .Ok v ∧
      value_type O P [] v = some t ∧ ctx_type Γ x = some t ∧ Inox.QEquiv.capOk O P [] v = true)
    (hty : type_of P [] [] (append_params (zip_params (param_ids ps) (param_types ps)) Γ) b =
      some (erase U)) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true :=
  admissible_lam_gt hO (by simp [instances_ok]) hpi hpe hvs hty

theorem ctx_type_ints (x : Id) : ∀ (xs : List Id), x ∈ xs →
    ctx_type (xs.map fun y => Param.Param y .IntegerType) x = some .IntegerType
  | [], h => by simp at h
  | y :: xs, h => by
    by_cases hy : x = y
    · subst hy; simp [ctx_type]
    · have h' : x ∈ xs := by simpa [hy] using h
      simp [ctx_type, hy, ctx_type_ints x xs h']

/-- The closure of a lambda of integer and Boolean parameters that captures integers, whose body
type checks, without instances, at the erased result type, with the captured variables at the
integers, is admissible. -/
theorem admissible_int_lam {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding} {xs : List Id}
    (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ xs) b = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hb : ∀ x, x ∈ xs → x ∉ param_ids ps → occurs_free x b = true →
      ∃ i, lookup_var vs x = .Ok (.IntV i))
    (hty : type_of P [] [] (append_params (zip_params (param_ids ps) (param_types ps))
      (xs.map fun y => Param.Param y .IntegerType)) b = some (erase U)) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true := by
  refine admissible_lam hO hpi hpe (fun x hxp hxb => ?_) hty
  have hx : x ∈ xs := by
    have := Inox.Scoped.free_of_inScope hsc hxb
    simp only [List.mem_append] at this
    exact this.resolve_left hxp
  obtain ⟨i, hi⟩ := hb x hx hxp hxb
  refine ⟨.IntV i, .IntegerType, hi, by simp [value_type], ctx_type_ints x xs hx, ?_⟩
  simp [Inox.QEquiv.capOk, value_type, value_checks, erase, base_value]

theorem admissible_int_lam_gt {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding} {xs : List Id} {gt : List Instance}
    (hgt : instances_ok P gt gt = true)
    (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ xs) b = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hb : ∀ x, x ∈ xs → x ∉ param_ids ps → occurs_free x b = true →
      ∃ i, lookup_var vs x = .Ok (.IntV i))
    (hty : type_of P gt [] (append_params (zip_params (param_ids ps) (param_types ps))
      (xs.map fun y => Param.Param y .IntegerType)) b = some (erase U)) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true := by
  refine admissible_lam_gt hO hgt hpi hpe (fun x hxp hxb => ?_) hty
  have hx : x ∈ xs := by
    have := Inox.Scoped.free_of_inScope hsc hxb
    simp only [List.mem_append] at this
    exact this.resolve_left hxp
  obtain ⟨i, hi⟩ := hb x hx hxp hxb
  refine ⟨.IntV i, .IntegerType, hi, by simp [value_type], ctx_type_ints x xs hx, ?_⟩
  simp [Inox.QEquiv.capOk, value_type, value_checks, erase, base_value]


end Inox.Joined
