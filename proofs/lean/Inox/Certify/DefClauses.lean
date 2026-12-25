/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.UnitClauses
public import Inox.Rules.LamReach
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The equations of terms with the same normal form

The solver states its clauses of the constants that it defines, while the equations of the calls of
functions give terms where these are in place. `Paths.normSel` is the normal form of a term by the
definitions of constants and the fields of constructions, `defUnits` gives the equations with terms of
the same normal form, and `eqClauses` what clauses say of an equality of two calls with given results.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The term `t` with the selections of fields of constructions as the fields (`selR`), in the arguments
of applications, of the operators of arithmetic and of the connectives too. -/
def selIn : SmtTerm → SmtTerm
  | .Apply (.DtSel s d i j) x => selR (.Apply (.DtSel s d i j) (selIn x))
  | .Apply (.DtTester s d i) x => .Apply (.DtTester s d i) (selIn x)
  | .Apply (.Apply g y) x => match selIn (.Apply g y) with
    | .Apply g' y' => .Apply (.Apply g' y') (selIn x)
    | _ => .Apply (.Apply g y) (selIn x)
  | .Apply f x => .Apply f (selIn x)
  | .eq a b => .eq (selIn a) (selIn b)
  | .not a => .not (selIn a)
  | .uneg a => .uneg (selIn a)
  | .and a b => .and (selIn a) (selIn b)
  | .or a b => .or (selIn a) (selIn b)
  | .imp a b => .imp (selIn a) (selIn b)
  | .plus a b => .plus (selIn a) (selIn b)
  | .neg a b => .neg (selIn a) (selIn b)
  | .mult a b => .mult (selIn a) (selIn b)
  | .lt a b => .lt (selIn a) (selIn b)
  | .leq a b => .leq (selIn a) (selIn b)
  | .gt a b => .gt (selIn a) (selIn b)
  | .geq a b => .geq (selIn a) (selIn b)
  | .ite c a b => .ite (selIn c) (selIn a) (selIn b)
  | t => t

/-- The normal form of `t`, by the definitions of `p` and the fields of constructions. -/
def _root_.Inox.Bridge.Paths.normSel (p : Paths) (t : SmtTerm) : SmtTerm := selIn (p.norm t)

/-- The equations of `U`, with the terms of `C` for those with the same normal forms, where `C` is a list
of terms with their normal forms by `norm`. -/
def defUnits (norm : SmtTerm → SmtTerm) (C : List (SmtTerm × SmtTerm)) (U : List SmtTerm) : List SmtTerm :=
  let heads := (C.map fun p => smtHead p.1).eraseDups
  U.flatMap fun
    | .eq c t =>
      if heads.contains (smtHead t) then
        let n := norm t
        C.filterMap fun p => if decide (p.2 = n) && decide (p.1 ≠ t) then some (.eq c p.1) else none
      else []
    | _ => []

/-- What the clauses `Q` say of the equalities of the terms of `U`, for those of `T` between calls that `U`
says are equal to these, or that have the fields of constructions for the selections of these. -/
def eqClauses (T U Q : List SmtTerm) : List SmtTerm :=
  let same := fun a => a :: selIn a :: U.filterMap fun
    | .eq c b => if decide (c = a) then some b else none
    | _ => none
  T.flatMap fun
    | .eq a b =>
      let as := same a
      let bs := same b
      Q.filterMap fun
        | .eq (.eq c d) e => if as.contains c && bs.contains d then some (.eq (.eq a b) e) else none
        | _ => none
    | _ => []

/-! ## The equations hold -/

theorem eval_selIn (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (t : SmtTerm) :
    __smtx_model_eval M (selIn t) = __smtx_model_eval M t := by
  fun_induction selIn t with
  | case1 s d i j x ih =>
    rw [eval_selR hty hw]
    simp only [__smtx_model_eval, ih]
  | case2 s d i x ih => simp only [__smtx_model_eval, ih]
  | case3 g y x g' y' h ih1 ih2 =>
    rw [h] at ih1
    simp only [__smtx_model_eval] at ih1 ⊢
    simp only [ih1, ih2]
  | case4 g y x h ih1 ih2 => simp only [__smtx_model_eval, ih2]
  | case5 f x h1 h2 h3 ih => 
    cases f <;> first
      | exact absurd rfl (h1 _ _ _ _)
      | exact absurd rfl (h2 _ _ _)
      | exact absurd rfl (h3 _ _)
      | simp only [__smtx_model_eval, ih]
  | case6 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case7 a ih => simp only [__smtx_model_eval, ih]
  | case8 a ih => simp only [__smtx_model_eval, ih]
  | case9 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case10 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case11 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case12 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case13 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case14 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case15 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case16 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case17 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case18 a b ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case19 c a b ih1 ih2 ih3 => simp only [__smtx_model_eval, ih1, ih2, ih3]
  | case20 => rfl

/-- The normal form of a term has its value. -/
theorem eval_normSel [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hty : LogosTyping) (t : SmtTerm) : __smtx_model_eval M (p.normSel t) = __smtx_model_eval M t :=
  (eval_selIn hty hctx.wf _).trans (Inox.Rules.eval_norm hctx hty t)

theorem defUnits_true {M : SmtModel} {norm : SmtTerm → SmtTerm}
    (hn : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) {C : List (SmtTerm × SmtTerm)}
    (hC : ∀ p ∈ C, p.2 = norm p.1) {U : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ defUnits norm C U, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨u, hu, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next f t =>
  split at hc
  swap
  · cases hc
  obtain ⟨p, hp, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next h =>
  cases hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have he : __smtx_model_eval M p.1 = __smtx_model_eval M t := by rw [← hn, ← hC p hp, h.1, hn]
  have := hU _ hu
  simp only [__smtx_model_eval] at this ⊢
  rw [he]
  exact this

/-- The equality of two values is a Boolean. -/
theorem eval_eq_bool (u v : SmtValue) : ∃ b, __smtx_model_eval_eq u v = .Boolean b := by
  unfold __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

theorem eval_eq_congr {u v u' v' : SmtValue} (h1 : __smtx_model_eval_eq u u' = .Boolean true)
    (h2 : __smtx_model_eval_eq v v' = .Boolean true) : __smtx_model_eval_eq u v = __smtx_model_eval_eq u' v' := by
  have symm : ∀ {a b}, __smtx_model_eval_eq a b = .Boolean true → __smtx_model_eval_eq b a = .Boolean true :=
    fun h => eval_eq_trans h (Inox.Fresh.eval_eq_self _)
  obtain ⟨b, hb⟩ := eval_eq_bool u v
  obtain ⟨b', hb'⟩ := eval_eq_bool u' v'
  rw [hb, hb']
  have h : b = true ↔ b' = true := by
    constructor
    · rintro rfl
      rw [eval_eq_trans h1 (eval_eq_trans (symm hb) h2)] at hb'
      cases hb'; rfl
    · rintro rfl
      rw [eval_eq_trans (symm h1) (eval_eq_trans (symm hb') (symm h2))] at hb
      cases hb; rfl
  rw [Bool.eq_iff_iff.mpr h]

theorem eqClauses_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {T U Q : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true)
    (hQ : ∀ u ∈ Q, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ eqClauses T U Q, __smtx_model_eval M c = .Boolean true := by
  have same : ∀ a c, c ∈ (a :: selIn a :: U.filterMap fun
      | .eq c b => if decide (c = a) then some b else none
      | _ => none) → __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M c) = .Boolean true := by
    intro a c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Inox.Fresh.eval_eq_self _
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [eval_selIn hty hw]; exact Inox.Fresh.eval_eq_self _
    · obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
      split at hc
      swap
      · cases hc
      split at hc
      · next h =>
        cases hc
        obtain rfl := of_decide_eq_true h
        exact hU _ hu
      · cases hc
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  split at hc
  swap
  · cases hc
  next h =>
  cases hc
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  have hq := hQ _ hq
  simp only [__smtx_model_eval] at hq ⊢
  rw [eval_eq_congr (same _ _ h.1) (same _ _ h.2)]
  exact hq

end Inox.Certify
