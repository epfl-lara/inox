/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reach

/-!
# Where an expression has no value

The unrolling of Inox gives each body a literal of its failure, which says that the evaluation of
the body gives no value. `failT` is that condition as a term: the term of an expression of the
fragment that is true exactly where the expression has no value, whatever the fuel
(`failT_spec`), in the models that agree with the calls and the variables. It follows the
evaluation: an operation has no value where an operand has none, a condition where it has none
or the branch that it chooses has none, an assumption where it doesn't hold.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

mutual
/-- The term of whether the expression `e` has no value. -/
def failT (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Option SmtTerm
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ => some (.Boolean false)
  | .Not a => failT D S Γ a
  | .UMinus a => match tyE D S Γ a with
    | .IntegerType => failT D S Γ a
    | _ => none
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .LessEquals a b | .GreaterThan a b
  | .GreaterEquals a b => match tyE D S Γ a with
    | .IntegerType => (failT D S Γ a).bind fun x => (failT D S Γ b).map fun y => .or x y
    | _ => none
  | .Equals a b => match tyE D S Γ a with
    | .IntegerType | .BooleanType =>
      (failT D S Γ a).bind fun x => (failT D S Γ b).map fun y => .or x y
    | _ => none
  | .IfExpr c a b => (failT D S Γ c).bind fun x => (failT D S Γ a).bind fun y =>
      (failT D S Γ b).map fun z => .or x (.ite (tr D S Γ c) y z)
  | .Implies a b => (failT D S Γ a).bind fun x => (failT D S Γ b).map fun y =>
      .or x (.and (tr D S Γ a) y)
  | .Assume c a => (failT D S Γ c).bind fun x => (failT D S Γ a).map fun y =>
      .or x (.or (.not (tr D S Γ c)) y)
  | .And es => failAnd D S Γ es
  | .Or es => failOr D S Γ es
  | _ => none
/-- The term of whether the conjunction of `es` has no value. -/
def failAnd (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → Option SmtTerm
  | [] => some (.Boolean false)
  | e :: es => (failT D S Γ e).bind fun x => (failAnd D S Γ es).map fun y =>
      .or x (.and (tr D S Γ e) y)
/-- The term of whether the disjunction of `es` has no value. -/
def failOr (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → Option SmtTerm
  | [] => some (.Boolean false)
  | e :: es => (failT D S Γ e).bind fun x => (failOr D S Γ es).map fun y =>
      .or x (.and (.not (tr D S Γ e)) y)
end

section Spec
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}

/-- The expression `e` has a value in `env`, with some fuel. -/
def Val (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) : Prop :=
  ∃ n v, feval G O P n env e = .Ok v

/-- The term `t` is a Boolean in `M` that is false exactly where `p` holds. -/
def FalseIff (M : SmtModel) (t : SmtTerm) (p : Prop) : Prop :=
  ∃ b, __smtx_model_eval M t = .Boolean b ∧ (b = false ↔ p)

theorem falseIff_congr {t : SmtTerm} {p q : Prop} (h : FalseIff M t p) (hpq : p ↔ q) :
    FalseIff M t q := by
  obtain ⟨b, hb, hp⟩ := h
  exact ⟨b, hb, hp.trans hpq⟩

theorem falseIff_or {x y : SmtTerm} {p q : Prop} (hx : FalseIff M x p) (hy : FalseIff M y q) :
    FalseIff M (.or x y) (p ∧ q) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || b, by simp only [__smtx_model_eval, ha, hb]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> simp

/-- The term of a condition that has a value where its condition has one and the branch that it
chooses does. -/
theorem falseIff_ite {x c y z : SmtTerm} {p q r : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) (hz : FalseIff M z r) :
    FalseIff M (.or x (.ite c y z)) (p ∧ (bc = true → q) ∧ (bc = false → r)) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  obtain ⟨d, hd, hr⟩ := hz
  refine ⟨a || (if bc then b else d), ?_, ?_⟩
  · simp only [__smtx_model_eval, ha, hb, hc, hd]
    cases bc <;> rfl
  · rw [← hp, ← hq, ← hr]
    cases a <;> cases b <;> cases d <;> cases bc <;> simp

/-- A disjunction with a guarded part: false where the first part is, and where the guard is
true the second is. -/
theorem falseIff_or_and {x c y : SmtTerm} {p q : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) :
    FalseIff M (.or x (.and c y)) (p ∧ (bc = true → q)) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || (bc && b), by simp only [__smtx_model_eval, ha, hb, hc]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> cases bc <;> simp

/-- `falseIff_or_and`, where the guard is false. -/
theorem falseIff_or_and_not {x c y : SmtTerm} {p q : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) :
    FalseIff M (.or x (.and (.not c) y)) (p ∧ (bc = false → q)) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || (!bc && b), by simp only [__smtx_model_eval, ha, hb, hc]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> cases bc <;> simp

/-- The term of an assumption: false where the condition has a value, holds, and the body has a
value. -/
theorem falseIff_assume {x c y : SmtTerm} {p q : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) :
    FalseIff M (.or x (.or (.not c) y)) (p ∧ bc = true ∧ q) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || (!bc || b), by simp only [__smtx_model_eval, ha, hb, hc]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> cases bc <;> simp

variable (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
  (hE : EnvTy D Γ env)
  (hV : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
  (hwf : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hVars : VarsOk D Γ env M)

include hO hty hS hP hE hwf hC hVars in
/-- A value of an expression of the fragment is of its type, and is the value of its term. -/
theorem val_ty {e : Expr} {T : Ty} (h : HasTy D S Γ e T) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) :
    HasV D v T ∧ __smtx_model_eval M (tr D S Γ e) = trV D v := by
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) h env v hE hv
  exact ⟨hvT, hvM M hwf (hC n) hVars⟩

include hO hty hS hP hE hwf hC hVars in
theorem val_bool {e : Expr} (h : HasTy D S Γ e .BooleanType) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) :
    ∃ b, v = .BoolV b ∧ __smtx_model_eval M (tr D S Γ e) = .Boolean b := by
  obtain ⟨hvT, hvM⟩ := val_ty hO hty hS hP hE hwf hC hVars h hv
  obtain ⟨b, rfl⟩ := hasV_bool hvT
  exact ⟨b, rfl, hvM⟩

include hO hty hS hP hE hwf hC hVars in
theorem val_int {e : Expr} (h : HasTy D S Γ e .IntegerType) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) : ∃ i, v = .IntV i :=
  hasV_int (val_ty hO hty hS hP hE hwf hC hVars h hv).1

include hty hS hwf in
theorem tr_bool {e : Expr} (h : HasTy D S Γ e .BooleanType) :
    ∃ b, __smtx_model_eval M (tr D S Γ e) = .Boolean b :=
  eval_bool hty hwf (tr_typeof hS h)

theorem fbool_of {n : Int} {e : Expr} {b : Bool} (h : feval G O P n env e = .Ok (.BoolV b)) :
    feval_bool G O P n env e = .Ok b := by
  rw [Semantics.feval_bool, h]

/-- Two values with some fuel are values with the same fuel. -/
theorem val_both {a b : Expr} (ha : Val G O P env a) (hb : Val G O P env b) :
    ∃ n va vb, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb := by
  obtain ⟨n, va, hva⟩ := ha
  obtain ⟨m, vb, hvb⟩ := hb
  rcases Int.le_total n m with hnm | hnm
  · exact ⟨m, va, vb, (Inox.FMono.feval_mono_all hnm a env).ok hva, hvb⟩
  · exact ⟨n, va, vb, hva, (Inox.FMono.feval_mono_all hnm b env).ok hvb⟩

/-- A value with some fuel is one with more. -/
theorem val_le {n m : Int} (hnm : n ≤ m) {e : Expr} {v : Value}
    (h : feval G O P n env e = .Ok v) : feval G O P m env e = .Ok v :=
  (Inox.FMono.feval_mono_all hnm e env).ok h

include hO hty hS hP hE hwf hC hVars in
/-- The value of a Boolean expression is the Boolean of its term. -/
theorem val_tr {e : Expr} (h : HasTy D S Γ e .BooleanType) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) {bc : Bool}
    (hc : __smtx_model_eval M (tr D S Γ e) = .Boolean bc) : v = .BoolV bc := by
  obtain ⟨b, rfl, hb⟩ := val_bool hO hty hS hP hE hwf hC hVars h hv
  rw [hb] at hc
  cases hc
  rfl

/-- What `failT_spec` says of `e`. -/
def FailSpec (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
    ∀ {t : SmtTerm}, failT D S Γ e = some t → FalseIff M t (Val G O P env e)

-- An operation of two integers has a value where both operands have one.
set_option hygiene false in
local macro "int_binop " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars t ht
   simp only [failT, tyE_eq $ha, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
   obtain ⟨x, hx, y, hy, rfl⟩ := ht
   refine falseIff_congr (falseIff_or ($iha hE hV hwf hC hVars hx) ($ihb hE hV hwf hC hVars hy))
     ⟨?_, ?_⟩
   · rintro ⟨hva, hvb⟩
     obtain ⟨n, va, vb, h1, h2⟩ := val_both hva hvb
     obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars $ha h1
     obtain ⟨j, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars $hb h2
     exact ⟨n, _, by rw [feval, h1, h2]; rfl⟩
   · rintro ⟨n, v, hv⟩
     rw [feval] at hv
     ok_split hv
     rename_i va h1
     ok_split hv
     rename_i vb h2
     exact ⟨⟨n, va, h1⟩, ⟨n, vb, h2⟩⟩))

include hO hty hS hP in
/-- `failT_spec`, of a conjunction. -/
theorem failAnd_spec : ∀ (es : List Expr), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
    (∀ e ∈ es, FailSpec G O P D S Γ e) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
    ∀ {t : SmtTerm}, failAnd D S Γ es = some t → FalseIff M t (Val G O P env (.And es))
  | [], _, _, env, M, hE, hV, hwf, hC, hVars, t, ht => by
    simp only [failAnd, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [feval, feval_and]⟩, fun _ => rfl⟩
  | e :: es, hes, ih, env, M, hE, hV, hwf, hC, hVars, t, ht => by
    simp only [failAnd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    have he := hes e List.mem_cons_self
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) he
    refine falseIff_congr (falseIff_or_and (ih e List.mem_cons_self hE hV hwf hC hVars hx) hbc
      (failAnd_spec es (fun e' h' => hes e' (List.mem_cons_of_mem _ h'))
        (fun e' h' => ih e' (List.mem_cons_of_mem _ h')) hE hV hwf hC hVars hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, va, h1⟩, hq⟩
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      subst this
      cases bc
      · exact ⟨n, _, by rw [feval, feval_and, fbool_of h1]; dsimp only
                        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]⟩
      · obtain ⟨m, v, h2⟩ := hq rfl
        refine ⟨max n m, v, ?_⟩
        have h2' := val_le (Int.le_max_right n m) h2
        rw [feval] at h2'
        rw [feval, feval_and, fbool_of (val_le (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact h2'
    · rintro ⟨n, v, hv⟩
      rw [feval, feval_and] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbt => ?_⟩
      subst hbt
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      exact ⟨n, v, by rw [feval]; exact hv⟩

include hO hty hS hP in
/-- `failT_spec`, of a disjunction. -/
theorem failOr_spec : ∀ (es : List Expr), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
    (∀ e ∈ es, FailSpec G O P D S Γ e) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
    ∀ {t : SmtTerm}, failOr D S Γ es = some t → FalseIff M t (Val G O P env (.Or es))
  | [], _, _, env, M, hE, hV, hwf, hC, hVars, t, ht => by
    simp only [failOr, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [feval, feval_or]⟩, fun _ => rfl⟩
  | e :: es, hes, ih, env, M, hE, hV, hwf, hC, hVars, t, ht => by
    simp only [failOr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    have he := hes e List.mem_cons_self
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) he
    refine falseIff_congr (falseIff_or_and_not (ih e List.mem_cons_self hE hV hwf hC hVars hx) hbc
      (failOr_spec es (fun e' h' => hes e' (List.mem_cons_of_mem _ h'))
        (fun e' h' => ih e' (List.mem_cons_of_mem _ h')) hE hV hwf hC hVars hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, va, h1⟩, hq⟩
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      subst this
      cases bc
      · obtain ⟨m, v, h2⟩ := hq rfl
        refine ⟨max n m, v, ?_⟩
        have h2' := val_le (Int.le_max_right n m) h2
        rw [feval] at h2'
        rw [feval, feval_or, fbool_of (val_le (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]
        exact h2'
      · exact ⟨n, _, by rw [feval, feval_or, fbool_of h1]; dsimp only
                        rw [dite_eq_left_of_eq_true (eq_true rfl)]⟩
    · rintro ⟨n, v, hv⟩
      rw [feval, feval_or] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbf => ?_⟩
      subst hbf
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
      exact ⟨n, v, by rw [feval]; exact hv⟩

include hO hty hS hP in
/-- The term of the failure of an expression of the fragment is a Boolean of the models that
agree with the calls and the variables, false exactly where the expression has a value. -/
theorem failT_spec {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    FailSpec G O P D S Γ e := by
  induction h with
  | var hx _ =>
    intro env M hE hV hwf hC hVars t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    obtain ⟨v, hv⟩ := hV _ _ hx
    exact ⟨false, rfl, fun _ => ⟨0, v, by rw [feval]; exact hv⟩, fun _ => rfl⟩
  | int i =>
    intro env M hE hV hwf hC hVars t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [feval]⟩, fun _ => rfl⟩
  | bool b =>
    intro env M hE hV hwf hC hVars t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [feval]⟩, fun _ => rfl⟩
  | not ha iha =>
    intro env M hE hV hwf hC hVars t ht
    rw [failT] at ht
    refine falseIff_congr (iha hE hV hwf hC hVars ht) ⟨?_, ?_⟩
    · rintro ⟨n, v, hv⟩
      obtain ⟨b, rfl, -⟩ := val_bool hO hty hS hP hE hwf hC hVars ha hv
      exact ⟨n, _, by rw [feval, fbool_of hv]⟩
    · rintro ⟨n, v, hv⟩
      rw [feval] at hv
      ok_split hv
      rename_i b hb
      exact ⟨n, _, eval_bool_ok hb⟩
  | uminus ha iha =>
    intro env M hE hV hwf hC hVars t ht
    simp only [failT, tyE_eq ha] at ht
    refine falseIff_congr (iha hE hV hwf hC hVars ht) ⟨?_, ?_⟩
    · rintro ⟨n, v, hv⟩
      obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars ha hv
      exact ⟨n, _, by rw [feval, hv]; rfl⟩
    · rintro ⟨n, v, hv⟩
      rw [feval] at hv
      ok_split hv
      rename_i va h1
      exact ⟨n, va, h1⟩
  | plus ha hb iha ihb => int_binop ha hb iha ihb
  | minus ha hb iha ihb => int_binop ha hb iha ihb
  | times ha hb iha ihb => int_binop ha hb iha ihb
  | lt ha hb iha ihb => int_binop ha hb iha ihb
  | le ha hb iha ihb => int_binop ha hb iha ihb
  | gt ha hb iha ihb => int_binop ha hb iha ihb
  | ge ha hb iha ihb => int_binop ha hb iha ihb
  | @equals Γ a b U ha hb _ iha ihb =>
    intro env M hE hV hwf hC hVars t ht
    have hx : ∃ x y, failT D S Γ a = some x ∧ failT D S Γ b = some y ∧ t = .or x y ∧
        (U = .IntegerType ∨ U = .BooleanType) := by
      simp only [failT, tyE_eq ha] at ht
      split at ht
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨x, hx, y, hy, rfl⟩ := ht
        exact ⟨x, y, hx, hy, rfl, .inl rfl⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨x, hx, y, hy, rfl⟩ := ht
        exact ⟨x, y, hx, hy, rfl, .inr rfl⟩
      · cases ht
    obtain ⟨x, y, hx, hy, rfl, hU⟩ := hx
    refine falseIff_congr (falseIff_or (iha hE hV hwf hC hVars hx) (ihb hE hV hwf hC hVars hy))
      ⟨?_, ?_⟩
    · rintro ⟨hva, hvb⟩
      obtain ⟨n, va, vb, h1, h2⟩ := val_both hva hvb
      have hT := (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      obtain ⟨c, hc⟩ : ∃ c, O.value_eq P va vb = .Ok c := by
        rcases hU with rfl | rfl
        · obtain ⟨i, rfl⟩ := hasV_int hT
          rw [hO.value_eq]; simp
        · obtain ⟨i, rfl⟩ := hasV_bool hT
          rw [hO.value_eq]; simp
      exact ⟨n, _, by rw [feval, h1, h2]; dsimp only; rw [hc]⟩
    · rintro ⟨n, v, hv⟩
      rw [feval] at hv
      ok_split hv
      rename_i va h1
      ok_split hv
      rename_i vb h2
      exact ⟨⟨n, va, h1⟩, ⟨n, vb, h2⟩⟩
  | ite hc ha hb ihc iha ihb =>
    intro env M hE hV hwf hC hVars t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := ht
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) hc
    refine falseIff_congr (falseIff_ite (ihc hE hV hwf hC hVars hx) hbc
      (iha hE hV hwf hC hVars hy) (ihb hE hV hwf hC hVars hz)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, vc, h1⟩, hq, hr⟩
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      subst this
      cases bc
      · obtain ⟨m, v, h2⟩ := hr rfl
        refine ⟨max n m, v, ?_⟩
        rw [feval, fbool_of (val_le (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]
        exact val_le (Int.le_max_right n m) h2
      · obtain ⟨m, v, h2⟩ := hq rfl
        refine ⟨max n m, v, ?_⟩
        rw [feval, fbool_of (val_le (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact val_le (Int.le_max_right n m) h2
    · rintro ⟨n, v, hv⟩
      rw [feval] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbt => ?_, fun hbf => ?_⟩
      · subst hbt
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
        exact ⟨n, v, hv⟩
      · subst hbf
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
        exact ⟨n, v, hv⟩
  | implies ha hb iha ihb =>
    intro env M hE hV hwf hC hVars t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) ha
    refine falseIff_congr (falseIff_or_and (iha hE hV hwf hC hVars hx) hbc
      (ihb hE hV hwf hC hVars hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, va, h1⟩, hq⟩
      have := val_tr hO hty hS hP hE hwf hC hVars ha h1 hbc
      subst this
      cases bc
      · exact ⟨n, _, by rw [feval, fbool_of h1]; dsimp only
                        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]⟩
      · obtain ⟨m, v, h2⟩ := hq rfl
        obtain ⟨b', rfl, -⟩ := val_bool hO hty hS hP hE hwf hC hVars hb h2
        exact ⟨max n m, _, by
          rw [feval, fbool_of (val_le (Int.le_max_left n m) h1)]
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true rfl),
            fbool_of (val_le (Int.le_max_right n m) h2)]⟩
    · rintro ⟨n, v, hv⟩
      rw [feval] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars ha h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbt => ?_⟩
      subst hbt
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      ok_split hv
      rename_i b'' hb''
      exact ⟨n, _, eval_bool_ok hb''⟩
  | assume hc ha ihc iha =>
    intro env M hE hV hwf hC hVars t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) hc
    refine falseIff_congr (falseIff_assume (ihc hE hV hwf hC hVars hx) hbc
      (iha hE hV hwf hC hVars hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, vc, h1⟩, rfl, m, v, h2⟩
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      subst this
      refine ⟨max n m, v, ?_⟩
      rw [feval, fbool_of (val_le (Int.le_max_left n m) h1)]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      exact val_le (Int.le_max_right n m) h2
    · rintro ⟨n, v, hv⟩
      rw [feval] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      cases this
      cases bc
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
        cases hv
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
        exact ⟨⟨n, _, h1⟩, rfl, n, v, hv⟩
  | and hes ih =>
    intro env M hE hV hwf hC hVars t ht
    rw [failT] at ht
    exact failAnd_spec hO hty hS hP _ hes ih hE hV hwf hC hVars ht
  | or hes ih =>
    intro env M hE hV hwf hC hVars t ht
    rw [failT] at ht
    exact failOr_spec hO hty hS hP _ hes ih hE hV hwf hC hVars ht
  | _ =>
    intro env M hE hV hwf hC hVars t ht
    first
      | (simp only [failT, Option.bind_eq_some_iff, reduceCtorEq, false_and, exists_false] at ht
         done)
      | (simp only [failT, tyE_eq (by assumption : HasTy D S _ _ _), reduceCtorEq] at ht
         done)
      | (clear ‹HasTy D S _ _ _›
         simp only [failT, tyE_eq (by assumption : HasTy D S _ _ _), reduceCtorEq] at ht
         done)

end Spec

end Inox.Bridge
