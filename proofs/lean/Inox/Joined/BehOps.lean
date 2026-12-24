/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HelperBnd
import all Inox.Semantics

@[expose] public section

/-!
# The operations on sets, bags and maps keep Howe's closure

Given an oracle that compares related values alike (`HResp`), the operations of the evaluator on
sets, bags and maps give eventually related results on related arguments.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

/-- The oracle's assumptions have the same truth in environments related by Howe's closure. -/
structure HRespB (O : Oracle) (P : Program) : Prop where
  assumption_holds : ∀ tys vs ws e, HE O P vs ws →
    O.assumption_holds P (.Env tys vs) e = O.assumption_holds P (.Env tys ws) e
  assumption_fails : ∀ tys vs ws e, HE O P vs ws →
    O.assumption_fails P (.Env tys vs) e = O.assumption_fails P (.Env tys ws) e

/-- The oracle answers alike at fuel `n` on values related by Howe's closure: the comparisons of
values give eventually the same answers, and map lookups eventually related values. -/
structure HRespN (O : Oracle) (P : Program) (n : Int) : Prop extends HRespB O P where
  value_eq : ∀ a a' b b', HV O P a a' → HV O P b b' →
    ER2 Eq (O.value_eq P n a b) (fun m => O.value_eq P m a' b')
  set_contains : ∀ xs ys v w, HL O P xs ys → HV O P v w →
    ER2 Eq (O.set_contains P n xs v) (fun m => O.set_contains P m ys w)
  subset : ∀ xs xs' ys ys', HL O P xs xs' → HL O P ys ys' →
    ER2 Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys')
  bag_get : ∀ xs ys v w, HB O P xs ys → HV O P v w →
    ER2 Eq (O.bag_get P n xs v) (fun m => O.bag_get P m ys w)
  map_get : ∀ xs ys k k' d d', HM O P xs ys → HV O P k k' → HV O P d d' →
    ER2 (HV O P) (O.map_get P n xs k d) (fun m => O.map_get P m ys k' d')

variable {O : Oracle} {P : Program} {n : Int} (hR : HRespN O P n)

theorem er2_eq_bnd {α γ δ : Type} {R : γ → δ → Prop} {r : Result α} {G : Int → Result α}
    {K : α → Result γ} {K' : Int → α → Result δ} (h : ER2 Eq r G)
    (k : ∀ x, ER2 R (K x) (fun m => K' m x)) :
    ER2 R (bnd r K) (fun m => bnd (G m) (K' m)) :=
  er2_bnd h fun x y hxy => by subst hxy; exact k x

include hR

omit hR

/-- Eventually related results of an expression in two environments. -/
abbrev EvH (O : Oracle) (P : Program) (gd : Bool) (n : Int) (e1 e2 : Env) (a : Expr) : Prop :=
  ER2 (HV O P) (eval O P gd n e1 a) (fun m => eval O P gd m e2 a)

/-- A function stuck on all but scalars gives the same result on related values. -/
theorem strict_er2 {α : Type} (g : Value → Result α) (hg : ∀ a, scalar a = false → g a = .Stuck)
    {x y : Value} (h : HV O P x y) : ER2 Eq (g x) (fun _ => g y) :=
  er2_const (hv_strict1 (fun _ => rfl) g hg h)

section
variable {gd : Bool} {e1 e2 : Env} {a : Expr}

theorem er2_int (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_int O P gd n e1 a) (fun m => eval_int O P gd m e2 a) := by
  simp only [eval_int_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .IntV i => .Ok i | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

theorem er2_bool (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_bool O P gd n e1 a) (fun m => eval_bool O P gd m e2 a) := by
  simp only [eval_bool_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .BoolV b => .Ok b | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

theorem er2_rm (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_rm O P gd n e1 a) (fun m => eval_rm O P gd m e2 a) := by
  simp only [eval_rm_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .RoundingModeV r => .Ok r | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

theorem er2_string (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_string O P gd n e1 a) (fun m => eval_string O P gd m e2 a) := by
  simp only [eval_string_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .StringV cs => .Ok cs | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

/-- A match that passes on the values of one constructor and is stuck on the others. -/
theorem er2_pass {x y : Value} (hxy : HV O P x y) (k : Nat) :
    ER2 (HV O P) (if vkind x = k then .Ok x else .Stuck)
      (fun _ => if vkind y = k then .Ok y else .Stuck) := by
  rw [hv_kind hxy]
  by_cases hk : vkind x = k
  · simp only [hk, ite_true]; exact er2_const hxy
  · simp only [hk, ite_false]; exact er2_const trivial

theorem er2_set (h : EvH O P gd n e1 e2 a) :
    ER2 (HV O P) (eval_set O P gd n e1 a) (fun m => eval_set O P gd m e2 a) := by
  simp only [eval_set_bnd]
  refine er2_bnd h fun x y hxy => ?_
  have := er2_pass hxy 11
  cases x <;> cases y <;> simp only [vkind] at this ⊢ <;> simpa using this

theorem er2_bag (h : EvH O P gd n e1 e2 a) :
    ER2 (HV O P) (eval_bag O P gd n e1 a) (fun m => eval_bag O P gd m e2 a) := by
  simp only [eval_bag_bnd]
  refine er2_bnd h fun x y hxy => ?_
  have := er2_pass hxy 12
  cases x <;> cases y <;> simp only [vkind] at this ⊢ <;> simpa using this

theorem er2_list : ∀ {es : List Expr}, (∀ a ∈ es, EvH O P gd n e1 e2 a) →
    ER2 (HL O P) (eval_list O P gd n e1 es) (fun m => eval_list O P gd m e2 es)
  | [], _ => by simp only [eval_list_bnd]; exact er2_const HL.nil
  | a :: es, ih => by
    simp (config := {singlePass := true}) only [eval_list_bnd]
    exact er2_bnd (ih a (by simp)) fun x y hxy =>
      er2_bnd (er2_list fun b hb => ih b (by simp [hb])) fun xs ys hl => er2_const (HL.cons hxy hl)

theorem er2_and : ∀ {es : List Expr}, (∀ a ∈ es, EvH O P gd n e1 e2 a) →
    ER2 (HV O P) (eval_and O P gd n e1 es) (fun m => eval_and O P gd m e2 es)
  | [], _ => by simp only [eval_and_bnd]; exact er2_const (hv_refl _)
  | a :: es, ih => by
    simp (config := {singlePass := true}) only [eval_and_bnd]
    refine er2_eq_bnd (er2_bool (ih a (by simp))) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_and fun c hc => ih c (by simp [hc])
    · simp only [hb]; exact er2_const (hv_refl _)

theorem er2_or : ∀ {es : List Expr}, (∀ a ∈ es, EvH O P gd n e1 e2 a) →
    ER2 (HV O P) (eval_or O P gd n e1 es) (fun m => eval_or O P gd m e2 es)
  | [], _ => by simp only [eval_or_bnd]; exact er2_const (hv_refl _)
  | a :: es, ih => by
    simp (config := {singlePass := true}) only [eval_or_bnd]
    refine er2_eq_bnd (er2_bool (ih a (by simp))) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_const (hv_refl _)
    · simp only [hb]; exact er2_or fun c hc => ih c (by simp [hc])

end

end Inox.Joined
