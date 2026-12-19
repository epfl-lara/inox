/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.PairTrans
import Inox.CapRank
import Inox.Rules.LamUnfold
import Inox.ClassCodes

/-!
# LambdaEquality, where lambdas are compared by their code

Where the program compares functions by their code (intensionally), the rule `LambdaEquality`
states, under its blocker, that two lambdas are equal exactly where the values that their closures
capture are, and that lambdas of different shapes differ. With the coding by classes of equivalent
closures (`Inox.Classes.Same`), equal codes are closures of one class, so the rule needs that two
closures of one class capture values of one class at the variables that their lambdas pair.

A class is a chain of equivalent closures, each step matching the two lambdas (`pair_expr`) and
giving the paired variables equivalent values. Matches compose and reverse
(`Inox/PairTrans.lean`), so the ends of the chain match too, with values of one class at the
variables that they pair (`cloM_of_same`). Where the two ends are closures of one lambda, the match
pairs each variable that the lambda captures with itself (`same_clo_captures`).
-/

namespace Inox.Rules

open Inox.Semantics
open Inox.Equivalent
open Inox.Classes
open Inox.CapRank
open Inox.PairTrans
open Inox.Bridge
open Inox.Model
open Eo
open Inox.Fresh
open Inox.Extend
open Smtm
open SmtEval

/-- Results that are values of one class, or both stuck. -/
def LkS (r s : Result Value) : Prop :=
  match r, s with
  | .Ok v, .Ok w => Same v w
  | .Stuck, .Stuck => True
  | _, _ => False

theorem LkS.symm {r s : Result Value} (h : LkS r s) : LkS s r := by
  cases r <;> cases s <;> simp only [LkS] at h ⊢
  exact Gen.symm h

theorem LkS.trans {r s t : Result Value} (h1 : LkS r s) (h2 : LkS s t) : LkS r t := by
  cases r <;> cases s <;> cases t <;> simp only [LkS] at h1 h2 ⊢
  exact Gen.trans h1 h2

theorem lkS_of_lk {x y : Id} {r s : Result Value} (h : lk x y r s = true) : LkS r s := by
  cases r <;> cases s <;> simp only [lk, LkS] at h ⊢
  all_goals first | exact .step h | trivial

/-- `v` is a closure. -/
def IsClo (v : Value) : Prop := ∃ ps b env, v = .ClosureV ps b env

/-! ### A term matches itself only pairing variables with themselves

Unlike `refl_expr`, this needs nothing of the two type environments: where the match of a term
with itself succeeds, it pairs each variable with itself. -/

section WRefl
variable {tys1 tys2 : List TypeBinding}

/-- A match that, where it succeeds, pairs variables with themselves. -/
def WRefl (a : Option (List IdPair)) : Prop := ∀ ps, a = some ps → Diag ps

theorem WRefl.of_refl {a : Option (List IdPair)} (h : Refl a) : WRefl a := by
  obtain ⟨ps, rfl, hd⟩ := h
  intro qs hq; cases hq; exact hd

theorem WRefl.flat {a : Option (List IdPair)} (h : Flat a) : WRefl a := by
  rcases h with rfl | rfl
  · intro ps h; cases h
  · intro ps h; cases h; exact Diag.nil

theorem WRefl.join {a b : Option (List IdPair)} (ha : WRefl a) (hb : WRefl b) :
    WRefl (join_pairs a b) := by
  intro ps h
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  intro x y hm
  rcases List.mem_append.1 hm with hm | hm
  · exact ha xs rfl x y hm
  · exact hb ys rfl x y hm

theorem wrefl_exprs : ∀ (es : List Expr) (rho : List IdPair), Diag rho →
    (∀ e ∈ es, ∀ rho, Diag rho → WRefl (pair_expr tys1 tys2 rho e e)) →
    WRefl (pair_exprs tys1 tys2 rho es es)
  | [], _, _, _ => by simp only [pair_exprs]; exact WRefl.of_refl Refl.nil
  | e :: es, rho, hd, h => by
    simp only [pair_exprs]
    exact WRefl.join (h e List.mem_cons_self rho hd)
      (wrefl_exprs es rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem wrefl_entries : ∀ (es : List ExprPair) (rho : List IdPair), Diag rho →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ rho, Diag rho → WRefl (pair_expr tys1 tys2 rho a a)) ∧
        (∀ rho, Diag rho → WRefl (pair_expr tys1 tys2 rho b b))) →
    WRefl (pair_entries tys1 tys2 rho es es)
  | [], _, _, _ => by simp only [pair_entries]; exact WRefl.of_refl Refl.nil
  | .ExprPair a b :: es, rho, hd, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact WRefl.join (WRefl.join (h1.1 rho hd) (h1.2 rho hd))
      (wrefl_entries es rho hd fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem wrefl_types : ∀ (ts : List Ty) (rho : List IdPair), Diag rho →
    (∀ t ∈ ts, ∀ rho, Diag rho → WRefl (pair_type tys1 tys2 rho t t)) →
    WRefl (pair_types tys1 tys2 rho ts ts)
  | [], _, _, _ => by simp only [pair_types]; exact WRefl.of_refl Refl.nil
  | t :: ts, rho, hd, h => by
    simp only [pair_types]
    exact WRefl.join (h t List.mem_cons_self rho hd)
      (wrefl_types ts rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem wrefl_params : ∀ (ps : List Param) (rho : List IdPair), Diag rho →
    (∀ x t, Param.Param x t ∈ ps → ∀ rho, Diag rho → WRefl (pair_type tys1 tys2 rho t t)) →
    WRefl (pair_params tys1 tys2 rho ps ps)
  | [], _, _, _ => by simp only [pair_params]; exact WRefl.of_refl Refl.nil
  | .Param x t :: ps, rho, hd, h => by
    simp only [pair_params]
    exact WRefl.join (h x t List.mem_cons_self rho hd)
      (wrefl_params ps _ (Diag.cons x hd) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

set_option hygiene false in
/-- One step of `wrefl_all`: the subterms are smaller than `s`. -/
macro "wrefl_auto" : tactic => `(tactic| repeat' (first
  | exact WRefl.of_refl Refl.nil
  | exact WRefl.of_refl (Refl.pairs_if _)
  | (simp only [eq_self, decide_true, pairs_if_true]; exact WRefl.of_refl Refl.nil)
  | exact WRefl.of_refl (Refl.var hd _)
  | exact ih.1 _ (by omega) _ hd
  | exact ih.2 _ (by omega) _ hd
  | exact ih.1 _ (by omega) _ (Diag.cons _ hd)
  | exact ih.1 _ (by omega) _ (Diag.bind hd _)
  | exact ih.2 _ (by omega) _ (Diag.bind hd _)
  | exact ih.2 _ (by omega) _ (Diag.seq _ hd)
  | exact wrefl_exprs _ _ hd fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact wrefl_types _ _ hd fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact wrefl_params _ _ hd fun x t ha => ih.2 t (by have := param_size ha; omega)
  | exact wrefl_entries _ _ hd fun a b ha =>
      ⟨ih.1 a (by have := pair_size_left ha; omega), ih.1 b (by have := pair_size_left ha; omega)⟩
  | apply WRefl.join))

theorem wrefl_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ rho, Diag rho → WRefl (pair_expr tys1 tys2 rho e e)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ rho, Diag rho → WRefl (pair_type tys1 tys2 rho t t)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs rho hd
      cases e <;> (try simp at hs) <;> unfold pair_expr <;> wrefl_auto
    · intro t hs rho hd
      by_cases ht : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := ht; exact WRefl.flat (Flat.tp_left _ _ _ _ _)
      rw [pair_type_shape (fun x h => ht ⟨x, h⟩) (not_bound (fun x h => ht ⟨x, h⟩))]
      cases t <;> (try simp at hs) <;>
        first | exact absurd ⟨_, rfl⟩ ht | (unfold pair_shape; wrefl_auto)

/-- Where an expression matches itself, it pairs variables with themselves. -/
theorem wrefl_expr {rho : List IdPair} (hd : Diag rho) (e : Expr) :
    WRefl (pair_expr tys1 tys2 rho e e) :=
  (wrefl_all _).1 e (Nat.lt_succ_self _) rho hd

end WRefl

/-- Two closures whose lambdas match, each in its own type environment, with values of one class
at the variables that the match pairs. -/
def CloM (v w : Value) : Prop :=
  ∃ ps b tys vars qs c tys2 vars2 pairs, v = .ClosureV ps b (.Env tys vars) ∧
    w = .ClosureV qs c (.Env tys2 vars2) ∧
    pair_expr tys tys2 [] (.Lambda ps b) (.Lambda qs c) = some pairs ∧
    ∀ x y, IdPair.IdPair x y ∈ pairs → LkS (lookup_var vars x) (lookup_var vars2 y)

theorem CloM.isClo_left {v w : Value} (h : CloM v w) : IsClo v := by
  obtain ⟨ps, b, tys, vars, -, -, -, -, -, rfl, -⟩ := h
  exact ⟨_, _, _, rfl⟩

theorem CloM.isClo_right {v w : Value} (h : CloM v w) : IsClo w := by
  obtain ⟨-, -, -, -, qs, c, tys2, vars2, -, -, rfl, -⟩ := h
  exact ⟨_, _, _, rfl⟩

theorem cloM_of_inv {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding}
    {w : Value} (h : Inv (.ClosureV ps b (.Env tys vars)) w) :
    CloM (.ClosureV ps b (.Env tys vars)) w := by
  obtain ⟨qs, c, tys2, vars2, pairs, rfl, hj, hc⟩ := h
  refine ⟨ps, b, tys, vars, qs, c, tys2, vars2, pairs, rfl, rfl, by unfold pair_expr; exact hj, ?_⟩
  intro x y hm
  have h1 := (captures_iff _ _ _).1 hc x y hm
  rw [lookup_eq] at h1
  exact lkS_of_lk h1

/-- Equivalent values of which one is a closure are closures whose lambdas match. -/
theorem cloM_of_ev {v w : Value} (h : EV v w) (hc : IsClo v ∨ IsClo w) : CloM v w := by
  rcases hc with ⟨ps, b, env, rfl⟩ | ⟨qs, c, env, rfl⟩
  · obtain ⟨tys, vars⟩ := env
    exact cloM_of_inv ((eqv_iff _ _).1 h)
  · obtain ⟨tys, vars2⟩ := env
    obtain ⟨ps, b, tys1, vars, pairs, rfl, hj, hcap⟩ := ev_closure_r h
    exact cloM_of_inv ⟨qs, c, tys, vars2, pairs, rfl, hj, hcap⟩

theorem CloM.symm {v w : Value} (h : CloM v w) : CloM w v := by
  obtain ⟨ps, b, tys, vars, qs, c, tys2, vars2, pairs, rfl, rfl, hm, hl⟩ := h
  obtain ⟨p', hp', hsw⟩ := sw_expr [] (.Lambda ps b) (.Lambda qs c) pairs hm
  exact ⟨qs, c, tys2, vars2, ps, b, tys, vars, p', rfl, rfl, hp',
    fun x y hxy => (hl y x (hsw x y hxy)).symm⟩

theorem CloM.trans {u v w : Value} (h1 : CloM u v) (h2 : CloM v w) : CloM u w := by
  obtain ⟨ps, b, tys, vars, qs, c, tys2, vars2, p1, rfl, rfl, hm1, hl1⟩ := h1
  obtain ⟨qs', c', tys', vars2', ws, d, tys3, vars3, p2, he, rfl, hm2, hl2⟩ := h2
  simp only [Value.ClosureV.injEq, Env.Env.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨p3, hp3, hcomp⟩ := tr_expr Comp.nil (.Lambda ps b) (.Lambda qs c) (.Lambda ws d) p1 p2 hm1 hm2
  refine ⟨ps, b, tys, vars, ws, d, tys3, vars3, p3, rfl, rfl, hp3, fun x z hxz => ?_⟩
  obtain ⟨y, hxy, hyz⟩ := hcomp x z hxz
  exact (hl1 x y hxy).trans (hl2 y z hyz)

/-- Values of one class of which one is a closure are closures whose lambdas match, with values
of one class at the variables that the match pairs. -/
theorem cloM_of_same {v w : Value} (h : Same v w) : IsClo v ∨ IsClo w → CloM v w := by
  induction h with
  | step h => exact cloM_of_ev h
  | symm _ ih => exact fun hc => (ih hc.symm).symm
  | trans _ _ ih1 ih2 =>
    rintro (hc | hc)
    · have h1 := ih1 (.inl hc)
      exact h1.trans (ih2 (.inl h1.isClo_right))
    · have h2 := ih2 (.inr hc)
      exact (ih1 (.inr h2.isClo_left)).trans h2

/-- **Closures of one lambda that are of one class capture values of one class.** Each variable
that the lambda captures has, in the two environments, values of one class, or none in both. -/
theorem same_clo_captures {ps : List Param} {b : Expr} {tys tys' : List TypeBinding}
    {vars1 vars2 : List Binding}
    (h : Same (.ClosureV ps b (.Env tys vars1)) (.ClosureV ps b (.Env tys' vars2)))
    {z : Id} (hz : z ∉ param_ids ps) (hocc : occursFree z b = true) :
    LkS (lookup_var vars1 z) (lookup_var vars2 z) := by
  obtain ⟨ps1, b1, tys1, v1, qs, c, tys2, v2, pairs, he1, he2, hm, hl⟩ :=
    cloM_of_same h (.inl ⟨_, _, _, rfl⟩)
  simp only [Value.ClosureV.injEq, Env.Env.injEq] at he1 he2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he2
  -- the match of the lambda with itself pairs each variable with itself
  have hd := wrefl_expr Diag.nil (.Lambda ps b) pairs hm
  have hj : join_pairs (pair_params tys tys' [] ps ps)
      (pair_expr tys tys' (bind_pairs ps ps []) b b) = some pairs := by
    have h' := hm
    unfold pair_expr at h'
    exact h'
  obtain ⟨xs, ys, -, hys, rfl⟩ := join_some hj
  have hlf : LFree (bind_pairs ps ps []) z := fun a _ hm e => hz (e ▸ (bind_pairs_mem hm).1)
  obtain ⟨z', ⟨hm', -⟩, -⟩ := reach_fwd_all _ _ _ z hlf _ b (Nat.lt_succ_self _) b ys hys hocc
  have hzz : z = z' := hd z z' (List.mem_append_right _ hm')
  subst hzz
  exact hl z z (List.mem_append_right _ hm')

section Codes
variable [FunTyping] [FunCodes] {D : List Data} {S : List Sig}

/-- Where the coding gives closures the same code only where they are of one class, as the coding
by classes does (`Inox.ClassCodes.classCode_eq_iff`). -/
def CodeSame (D : List Data) : Prop :=
  ∀ f g : Value, IsClo f → IsClo g → trV D f = trV D g → Same f g

/-- **LambdaEquality, intensional: equal lambdas capture equal values.** Two lambdas with the same
dispatcher, parameters and body that have the same code give each variable that they capture
values of one class, which have one code, or no value in both. -/
theorem lam_eq_int (hcode : CodeSame D) {M : SmtModel}
    {Γ1 Γ2 : List (Id × Ty)} {tys1 tys2 : List TypeBinding} {vars1 vars2 : List Binding}
    {e1 e2 : Equation}
    (hL1 : LamAt D S Γ1 (.Env tys1 vars1) M e1) (hL2 : LamAt D S Γ2 (.Env tys2 vars2) M e2)
    {c1 c2 : Id} {C : Ty} {xs : List (Id × Ty)}
    (hps1 : (sigOf e1).params = (c1, C) :: xs) (hps2 : (sigOf e2).params = (c2, C) :: xs)
    (hbody : bodyOf e1 = bodyOf e2)
    (heq : __smtx_model_eval M (.UConst (nm c1) (trT D C)) =
      __smtx_model_eval M (.UConst (nm c2) (trT D C)))
    {z : Id} (hz : z ∉ param_ids (lamParams xs)) (hocc : occursFree z (bodyOf e1) = true) :
    LkS (lookup_var vars1 z) (lookup_var vars2 z) := by
  obtain ⟨c, C', xs', -, hps0, -, -, -, -, -, -, -, -, -, -, -, -, hcM1, -⟩ := hL1
  rw [hps1] at hps0
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
  obtain ⟨c', C'', xs'', -, hps0', -, -, -, -, -, -, -, -, -, -, -, -, hcM2, -⟩ := hL2
  rw [hps2] at hps0'
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0'
  rw [hcM1, hcM2, ← hbody] at heq
  exact same_clo_captures (hcode _ _ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ heq) hz hocc

/-- **LambdaEquality, intensional: lambdas that don't match differ.** Two lambdas of one
dispatcher whose lambdas don't match (`pair_expr`) have different codes. -/
theorem lam_ne_int (hcode : CodeSame D) {M : SmtModel}
    {Γ1 Γ2 : List (Id × Ty)} {tys1 tys2 : List TypeBinding} {vars1 vars2 : List Binding}
    {e1 e2 : Equation}
    (hL1 : LamAt D S Γ1 (.Env tys1 vars1) M e1) (hL2 : LamAt D S Γ2 (.Env tys2 vars2) M e2)
    {c1 c2 : Id} {C : Ty} {xs ys : List (Id × Ty)}
    (hps1 : (sigOf e1).params = (c1, C) :: xs) (hps2 : (sigOf e2).params = (c2, C) :: ys)
    (hno : pair_expr tys1 tys2 [] (.Lambda (lamParams xs) (bodyOf e1))
      (.Lambda (lamParams ys) (bodyOf e2)) = none) :
    __smtx_model_eval M (.UConst (nm c1) (trT D C)) ≠
      __smtx_model_eval M (.UConst (nm c2) (trT D C)) := by
  intro heq
  obtain ⟨c, C', xs', -, hps0, -, -, -, -, -, -, -, -, -, -, -, -, hcM1, -⟩ := hL1
  rw [hps1] at hps0
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
  obtain ⟨c', C'', ys', -, hps0', -, -, -, -, -, -, -, -, -, -, -, -, hcM2, -⟩ := hL2
  rw [hps2] at hps0'
  simp only [List.cons.injEq, Prod.mk.injEq] at hps0'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0'
  rw [hcM1, hcM2] at heq
  obtain ⟨_, _, _, _, _, _, _, _, _, he1, he2, hm, -⟩ :=
    cloM_of_same (hcode _ _ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ heq) (.inl ⟨_, _, _, rfl⟩)
  simp only [Value.ClosureV.injEq, Env.Env.injEq] at he1 he2
  obtain ⟨rfl, rfl, rfl, -⟩ := he1
  obtain ⟨rfl, rfl, rfl, -⟩ := he2
  rw [hno] at hm
  cases hm

end Codes

/-- The coding by classes gives closures the same code only where they are of one class. -/
theorem codeSame_classes [FunTyping] (D : List Data) :
    (letI := FunCodes.classes; CodeSame D) := by
  letI := FunCodes.classes
  rintro f g ⟨ps, b, env, rfl⟩ ⟨qs, c, env', rfl⟩ h
  simp only [trV, Smtm.SmtValue.Numeral.injEq] at h
  exact funCode_eq_iff.1 h


end Inox.Rules
