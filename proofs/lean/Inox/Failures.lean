/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Source

/-!
# Pure expressions of integers and Booleans

The bodies of lambdas, and those of the functions of an assumption that they call, are often
pure: arithmetic, negations, equalities and comparisons of integers. Such an expression of
variables of integers and Booleans has a value wherever the variables have values of their types
(`pv_total`), the value that the semantics gives it (`feval_pv`), and that of its term where the
variables are terms of their values (`trF`, `eval_trF`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## Values -/

/-- The value `v` is an integer or a Boolean of the type `T`. -/
def SimpleV : Value → Ty → Prop
  | .IntV _, .IntegerType => True
  | .BoolV _, .BooleanType => True
  | _, _ => False

/-- The value of the pure expression `e` where the variables have the values `ρ`. -/
def pv (ρ : List (Id × Value)) : Expr → Option Value
  | .Variable x => ρ.lookup x
  | .IntegerLiteral i => some (.IntV i)
  | .BooleanLiteral b => some (.BoolV b)
  | .Plus a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.IntV (i + j))
    | _, _ => none
  | .Minus a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.IntV (i - j))
    | _, _ => none
  | .Times a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.IntV (i * j))
    | _, _ => none
  | .UMinus a => match pv ρ a with
    | some (.IntV i) => some (.IntV (-i))
    | _ => none
  | .Not a => match pv ρ a with
    | some (.BoolV b) => some (.BoolV !b)
    | _ => none
  | .Equals a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (i = j)))
    | _, _ => none
  | .LessThan a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (i < j)))
    | _, _ => none
  | .LessEquals a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (i ≤ j)))
    | _, _ => none
  | .GreaterThan a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (j < i)))
    | _, _ => none
  | .GreaterEquals a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (j ≤ i)))
    | _, _ => none
  | _ => none

/-- `T` is the type of integers or that of Booleans. -/
def simpleT : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The type of the pure expression `e` of the variables `Γ` of integers and Booleans. -/
def pTy (Γ : List (Id × Ty)) : Expr → Option Ty
  | .Variable x => match Γ.lookup x with
    | some T => if simpleT T then some T else none
    | none => none
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Plus a b | .Minus a b | .Times a b => match pTy Γ a, pTy Γ b with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | _, _ => none
  | .UMinus a => match pTy Γ a with
    | some .IntegerType => some .IntegerType
    | _ => none
  | .Not a => match pTy Γ a with
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Equals a b | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
    match pTy Γ a, pTy Γ b with
    | some .IntegerType, some .IntegerType => some .BooleanType
    | _, _ => none
  | _ => none

/-- A pure expression of a type has a value of that type where its variables have values of
their types. -/
theorem pv_total {Γ : List (Id × Ty)} {ρ : List (Id × Value)}
    (hρ : ∀ x T, Γ.lookup x = some T → simpleT T = true →
      ∃ w, ρ.lookup x = some w ∧ SimpleV w T) :
    ∀ (e : Expr) (T : Ty), pTy Γ e = some T → ∃ v, pv ρ e = some v ∧ SimpleV v T := by
  intro e T h
  cases e <;> simp only [pTy, reduceCtorEq] at h
  case Variable x =>
    split at h
    · next T' hx =>
      split at h
      · next hs => cases h; exact hρ x _ hx hs
      · cases h
    · cases h
  case IntegerLiteral => cases h; exact ⟨_, rfl, trivial⟩
  case BooleanLiteral => cases h; exact ⟨_, rfl, trivial⟩
  case UMinus a | Not a =>
    split at h
    · next ha' =>
      cases h
      obtain ⟨va, ha, hva⟩ := pv_total hρ a _ ha'
      cases va <;> simp only [SimpleV] at hva
      exact ⟨_, by simp [pv, ha]; rfl, by simp [SimpleV]⟩
    · cases h
  all_goals
    split at h
    · next ha' hb' =>
      cases h
      obtain ⟨va, ha, hva⟩ := pv_total hρ _ _ ha'
      obtain ⟨vb, hb, hvb⟩ := pv_total hρ _ _ hb'
      cases va <;> simp only [SimpleV] at hva
      cases vb <;> simp only [SimpleV] at hvb
      exact ⟨_, by simp [pv, ha, hb]; rfl, by simp [SimpleV]⟩
    · cases h

/-! ## Terms -/

/-- The term of the pure expression `e` where the variables are the terms `σ`. -/
def trF (σ : List (Id × SmtTerm)) : Expr → SmtTerm
  | .Variable x => (σ.lookup x).getD (.Boolean false)
  | .IntegerLiteral i => .Numeral i
  | .BooleanLiteral b => .Boolean b
  | .Plus a b => .plus (trF σ a) (trF σ b)
  | .Minus a b => .neg (trF σ a) (trF σ b)
  | .Times a b => .mult (trF σ a) (trF σ b)
  | .UMinus a => .uneg (trF σ a)
  | .Not a => .not (trF σ a)
  | .Equals a b => .eq (trF σ a) (trF σ b)
  | .LessThan a b => .lt (trF σ a) (trF σ b)
  | .LessEquals a b => .leq (trF σ a) (trF σ b)
  | .GreaterThan a b => .gt (trF σ a) (trF σ b)
  | .GreaterEquals a b => .geq (trF σ a) (trF σ b)
  | _ => .Boolean false

/-- The term of a pure expression has its value where the terms of the variables have theirs. -/
theorem eval_trF {M : SmtModel} {D : List Data} {ρ : List (Id × Value)}
    {σ : List (Id × SmtTerm)}
    (hσ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) :
    ∀ (e : Expr) (v : Value), pv ρ e = some v → __smtx_model_eval M (trF σ e) = trV D v := by
  intro e v h
  cases e <;> simp only [pv, reduceCtorEq] at h
  case Variable x =>
    obtain ⟨u, hu, hv⟩ := hσ x v h
    simp [trF, hu, hv]
  case IntegerLiteral => cases h; simp [trF, __smtx_model_eval, trV]
  case BooleanLiteral => cases h; simp [trF, __smtx_model_eval, trV]
  case UMinus a =>
    split at h
    · next i ha =>
      cases h
      simp only [trF, __smtx_model_eval, eval_trF hσ a _ ha, trV, __smtx_model_eval_uneg,
        native_zneg, Int.zero_sub]
    · cases h
  case Not a =>
    split at h
    · next b ha =>
      cases h
      simp only [trF, __smtx_model_eval, eval_trF hσ a _ ha, trV]; rfl
    · cases h
  case Equals a b =>
    split at h
    · next i j ha hb =>
      cases h
      simp [trF, __smtx_model_eval, eval_trF hσ a _ ha, eval_trF hσ b _ hb, trV,
        __smtx_model_eval_eq, native_veq]
    · cases h
  all_goals
    split at h
    · next i j ha hb =>
      cases h
      simp only [trF, __smtx_model_eval, eval_trF hσ _ _ ha, eval_trF hσ _ _ hb, trV,
        __smtx_model_eval_plus, __smtx_model_eval__, __smtx_model_eval_mult, native_zplus,
        native_zneg, native_zmult, Int.sub_eq_add_neg, __smtx_model_eval_lt,
        __smtx_model_eval_leq, __smtx_model_eval_gt, __smtx_model_eval_geq, native_zlt,
        native_zleq]
      all_goals (congr 1; rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm)
    · cases h

/-! ## Lookups in zipped lists -/

/-- Zipping the same names with two related lists gives related values. -/
theorem lookup_zip_par {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List Id} {us : List α} {ws : List β}, List.Forall₂ R us ws →
      ∀ x w, (xs.zip ws).lookup x = some w → ∃ u, (xs.zip us).lookup x = some u ∧ R u w
  | [], _, _, _, x, w, h => by simp at h
  | _ :: _, _, _, .nil, x, w, h => by simp at h
  | y :: xs, u :: us, w' :: ws, .cons hr hrs, x, w, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at h ⊢
      subst h
      exact ⟨u, rfl, hr⟩
    · simp only [List.zip_cons_cons, List.lookup, beq_false_of_ne hxy] at h ⊢
      exact lookup_zip_par hrs x w h

/-- The values zipped with the names of parameters are related to the types of the parameters. -/
theorem lookup_zip_params {β : Type} {R : β → Ty → Prop} :
    ∀ {ps : List (Id × Ty)} {vs : List β}, List.Forall₂ R vs (ps.map Prod.snd) →
      ∀ x T, ps.lookup x = some T → ∃ w, ((ps.map Prod.fst).zip vs).lookup x = some w ∧ R w T
  | [], _, _, x, T, h => by simp at h
  | (y, U) :: ps, v :: vs, .cons hr hrs, x, T, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact ⟨v, by simp [List.lookup], hr⟩
    · simp only [List.lookup, beq_false_of_ne hxy] at h
      obtain ⟨w, hw, hR⟩ := lookup_zip_params hrs x T h
      exact ⟨w, by simp [List.lookup, beq_false_of_ne hxy, hw], hR⟩

/-- The type of a pure expression is that of integers or that of Booleans. -/
theorem pTy_simple {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : pTy Γ e = some T) :
    simpleT T = true := by
  cases e <;> simp only [pTy, reduceCtorEq] at h
  case Variable x =>
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  all_goals (first | (cases h; rfl) | (split at h <;> cases h <;> rfl))

section Eval
variable {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program} {n : Int}

/-- The semantics gives a pure expression the value that `pv` gives it, where the variables have
the values of `ρ`. -/
theorem feval_pv (hO : O.Sound) {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x w, ρ.lookup x = some w → lookup_var (env_vars env) x = .Ok w) :
    ∀ (e : Expr) (v : Value), pv ρ e = some v → feval G O P n env e = .Ok v := by
  intro e v h
  cases e <;> simp only [pv, reduceCtorEq] at h
  case Variable x => rw [fevalA]; exact hρ x v h
  case IntegerLiteral => cases h; rw [fevalA]
  case BooleanLiteral => cases h; rw [fevalA]
  case UMinus a =>
    split at h
    · next i ha =>
      cases h
      rw [fevalA, feval_pv hO hρ a _ ha]
      simp [arith_neg]
    · cases h
  case Not a =>
    split at h
    · next b ha =>
      cases h
      rw [fevalA]
      simp [feval_boolA, feval_pv hO hρ a _ ha]
    · cases h
  case Equals a b =>
    split at h
    · next i j ha hb =>
      cases h
      rw [fevalA, feval_pv hO hρ a _ ha, feval_pv hO hρ b _ hb]
      simp only
      rw [hO.value_eq]
      simp
    · cases h
  all_goals
    split at h
    · next i j ha hb =>
      cases h
      rw [fevalA, feval_pv hO hρ _ _ ha, feval_pv hO hρ _ _ hb]
      simp [arith_plus, arith_minus, arith_times, arith_lt, arith_le]
      try (simp only [← decide_not, Int.not_le])
    · cases h

/-- A binding of values to parameters gives each parameter its value. -/
theorem bind_zip : ∀ {ps : List Id} {vs : List Value} {bs : List Binding},
    bind_all ps vs = .Ok bs → ∀ x w, (ps.zip vs).lookup x = some w → lookup_var bs x = .Ok w
  | [], _, _, _, x, w, h => by simp at h
  | _ :: _, [], _, _, x, w, h => by simp at h
  | p :: ps, v :: vs, bs, hb, x, w, h => by
    rw [bind_all] at hb
    cases hb' : bind_all ps vs with
    | Stuck => simp [hb'] at hb
    | OutOfFuel => simp [hb'] at hb
    | Ok bs' =>
      simp only [hb', Result.Ok.injEq] at hb
      subst hb
      by_cases hxp : x = p
      · subst hxp
        simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h
        simp [lookup_var]
      · simp only [List.zip_cons_cons, List.lookup, beq_false_of_ne hxp] at h
        rw [← bind_zip hb' x w h]
        simp [lookup_var, hxp]

/-- A call of a function whose body is an assumption `c` of a body `a`, pure expressions of its
parameters, gives the value of `a` where `c` is true and gets stuck where it is false. -/
theorem fcall_assume (hO : O.Sound) {s : Sig} {c a : Expr}
    (hB : HasBody G P s (.Assume c a)) {vs : List Value} (hlen : s.params.length = vs.length)
    {m : Int} (hm : ¬ m ≤ 0) {bc : Bool} {va : Value} (tenv : List TypeBinding)
    (hc : pv ((s.params.map Prod.fst).zip vs) c = some (.BoolV bc))
    (ha : pv ((s.params.map Prod.fst).zip vs) a = some va) :
    fcall G O P m s.name [] tenv vs = if bc then .Ok va else .Stuck := by
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := s.params.map Prod.fst) (vs := vs) (by simpa using hlen)
  rw [fcall_body hB hm, hbs]
  simp only
  rw [fevalA]
  simp only [feval_boolA, feval_pv (env := .Env (bind_types [] [] tenv) bs) hO (bind_zip hbs) c _ hc]
  cases bc
  · simp
  · simp [feval_pv (env := .Env (bind_types [] [] tenv) bs) hO (bind_zip hbs) a _ ha]

/-- Pure arguments evaluate to their values. -/
theorem feval_list_pv (hO : O.Sound) {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x w, ρ.lookup x = some w → lookup_var (env_vars env) x = .Ok w) :
    ∀ {args : List Expr} {vas : List Value},
      List.Forall₂ (fun u v => pv ρ u = some v) args vas → feval_list G O P n env args = .Ok vas
  | [], [], .nil => by rw [feval_listA]
  | u :: _, v :: _, .cons h hs => by
    rw [feval_listA, feval_pv hO hρ u v h, feval_list_pv hO hρ hs]

end Eval

end Inox.Bridge
