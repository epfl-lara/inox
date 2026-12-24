/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sets
public import Inox.Extend
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Membership in the sets that a term builds

`memT x S` is the formula of whether the value of `x` is in the set of the term `S`: a member of a
union is one of either set, and so on, down to the sets that `S` doesn't build (`eval_memT`).
-/

namespace Inox.Joined

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- Whether `x` is a member of the set `S`. -/
def memT (x : SmtTerm) : SmtTerm → SmtTerm
  | .set_union a b => .or (memT x a) (memT x b)
  | .set_inter a b => .and (memT x a) (memT x b)
  | .set_minus a b => .and (memT x a) (.not (memT x b))
  | .set_singleton a => .eq a x
  | .set_empty _ => .Boolean false
  | .ite c a b => .ite c (memT x a) (memT x b)
  | S => .set_member x S

/-- The value of a term of a sort of sets is a set, of which a lookup gives a Boolean. -/
theorem set_val (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {S : SmtTerm} {T : SmtType}
    (hS : __smtx_typeof S = .Set T) : ∃ m, __smtx_model_eval M S = .Set m ∧
      __smtx_typeof_map_value m = .Map T .Bool ∧ __smtx_map_canonical M.usortDom m = true ∧
        __smtx_map_get_default m = .Boolean false ∧ ∀ v, ∃ b, __smtx_map_lookup m v = .Boolean b := by
  obtain ⟨h1, h2⟩ := hty.1 M S hw (by rw [hS]; simp)
  rw [hS] at h1
  obtain ⟨m, hm⟩ := set_value_canonical h1
  rw [hm] at h1 h2
  have hmt : __smtx_typeof_map_value m = .Map T .Bool := by
    simp only [__smtx_typeof_value] at h1
    revert h1
    cases __smtx_typeof_map_value m <;> simp [__smtx_map_to_set_type]
    rename_i A B
    cases B <;> simp
  simp only [__smtx_value_canonical, SmtEval.native_and, Bool.and_eq_true, native_veq,
    decide_eq_true_eq] at h2
  exact ⟨m, hm, hmt, h2.1, h2.2, fun v =>
    bool_value_canonical (Inox.Bridge.SetMaps.set_map_lookup_bool (i := v) hmt)⟩

theorem typeof_op2 {a b : SmtTerm} {T : SmtType}
    (h : __smtx_typeof_sets_op_2 (__smtx_typeof a) (__smtx_typeof b) = .Set T) :
    __smtx_typeof a = .Set T ∧ __smtx_typeof b = .Set T := by
  revert h
  generalize __smtx_typeof a = A
  generalize __smtx_typeof b = B
  unfold __smtx_typeof_sets_op_2
  split
  · simp only [native_ite, native_Teq, decide_eq_true_eq]
    split
    · next h => subst h; intro h; cases h; exact ⟨rfl, rfl⟩
    · intro h; cases h
  · intro h; cases h

/-- `memT x S` is whether `x` is a member of `S`. -/
theorem eval_memT (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {x : SmtTerm} {T : SmtType}
    (hx : __smtx_typeof x = T) (hT : T ≠ .None) (hR : T ≠ .RegLan) : ∀ (S : SmtTerm),
      __smtx_typeof S = .Set T →
        __smtx_model_eval M (memT x S) = __smtx_model_eval M (.set_member x S) := by
  intro S
  fun_induction memT x S with
  | case1 a b iha ihb =>
    intro hS
    obtain ⟨ha, hb⟩ := typeof_op2 (by simpa only [__smtx_typeof] using hS)
    obtain ⟨m1, h1, t1, c1, d1, l1⟩ := set_val hty hw ha
    obtain ⟨m2, h2, t2, c2, d2, l2⟩ := set_val hty hw hb
    have iha := iha ha
    have ihb := ihb hb
    simp only [__smtx_model_eval, __smtx_model_eval_set_member, __smtx_map_select, h1, h2,
      __smtx_model_eval_set_union, __smtx_set_union] at iha ihb ⊢
    rw [Inox.Bridge.SetMaps.set_union_lookup (uc := M.usortDom) _ _ T _ t1 t2 c1 c2 d1, iha, ihb]
    obtain ⟨b1, e1⟩ := l1 (__smtx_model_eval M x)
    obtain ⟨b2, e2⟩ := l2 (__smtx_model_eval M x)
    rw [e1, e2]
    cases b1 <;> cases b2 <;> rfl
  | case2 a b iha ihb =>
    intro hS
    obtain ⟨ha, hb⟩ := typeof_op2 (by simpa only [__smtx_typeof] using hS)
    obtain ⟨m1, h1, t1, c1, d1, l1⟩ := set_val hty hw ha
    obtain ⟨m2, h2, t2, c2, d2, l2⟩ := set_val hty hw hb
    have iha := iha ha
    have ihb := ihb hb
    simp only [__smtx_model_eval, __smtx_model_eval_set_member, __smtx_map_select, h1, h2,
      __smtx_model_eval_set_inter, __smtx_set_inter] at iha ihb ⊢
    rw [Inox.Bridge.SetMaps.set_inter_lookup (uc := M.usortDom) _ _ T _ t1 t2 c1 d1, iha, ihb]
    obtain ⟨b1, e1⟩ := l1 (__smtx_model_eval M x)
    obtain ⟨b2, e2⟩ := l2 (__smtx_model_eval M x)
    rw [e1, e2]
    cases b1 <;> cases b2 <;> rfl
  | case3 a b iha ihb =>
    intro hS
    obtain ⟨ha, hb⟩ := typeof_op2 (by simpa only [__smtx_typeof] using hS)
    obtain ⟨m1, h1, t1, c1, d1, l1⟩ := set_val hty hw ha
    obtain ⟨m2, h2, t2, c2, d2, l2⟩ := set_val hty hw hb
    have iha := iha ha
    have ihb := ihb hb
    simp only [__smtx_model_eval, __smtx_model_eval_set_member, __smtx_map_select, h1, h2,
      __smtx_model_eval_set_minus, __smtx_set_minus] at iha ihb ⊢
    rw [Inox.Bridge.SetMaps.set_minus_lookup (uc := M.usortDom) _ _ T _ t1 t2 c1 d1, iha, ihb]
    obtain ⟨b1, e1⟩ := l1 (__smtx_model_eval M x)
    obtain ⟨b2, e2⟩ := l2 (__smtx_model_eval M x)
    rw [e1, e2]
    cases b1 <;> cases b2 <;> rfl
  | case4 a =>
    intro _
    obtain ⟨h1, -⟩ := hty.1 M x hw (by rw [hx]; exact hT)
    rw [hx] at h1
    simp only [__smtx_model_eval, __smtx_model_eval_set_member, __smtx_map_select,
      __smtx_model_eval_set_singleton, __smtx_map_lookup, native_ite]
    revert h1
    generalize __smtx_model_eval M x = w
    generalize __smtx_model_eval M a = u
    intro h1
    have he : __smtx_model_eval_eq u w = .Boolean (native_veq u w) := by
      unfold __smtx_model_eval_eq
      split
      · exact absurd (by simpa [__smtx_typeof_value] using h1.symm) hR
      · rfl
    rw [he]
    cases native_veq u w <;> rfl
  | case5 U =>
    intro _
    simp [__smtx_model_eval, __smtx_model_eval_set_member, __smtx_map_select, __smtx_map_lookup]
  | case6 c a b iha ihb =>
    intro hS
    simp only [__smtx_typeof] at hS
    have hc : __smtx_typeof c = .Bool ∧ __smtx_typeof a = .Set T ∧ __smtx_typeof b = .Set T := by
      revert hS
      generalize __smtx_typeof a = A
      generalize __smtx_typeof b = B
      generalize __smtx_typeof c = C
      unfold __smtx_typeof_ite
      split
      · simp only [native_ite, native_Teq, decide_eq_true_eq]
        split
        · next h => subst h; intro h; exact ⟨by trivial, h, h⟩
        · intro h; cases h
      · intro h; cases h
    obtain ⟨v, hv⟩ := eval_bool hty hw hc.1
    have iha := iha hc.2.1
    have ihb := ihb hc.2.2
    simp only [__smtx_model_eval] at iha ihb ⊢
    rw [hv, iha, ihb]
    cases v <;> rfl
  | case7 => intro _; rfl

end Inox.Joined
