/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NoModel
public import Inox.Fresh
public import Inox.Skolem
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
# Fresh-symbol rules on the assumptions of a proof

The lemmas of `Inox/Fresh.lean` are about the terms of SMT-LIB that Logos evaluates. This module
lifts them to the terms that Logos reads from a proof, and to `Satisfies` of `Inox/NoModel.lean`:
a model of a list of assumptions extends to a model of the list with the clauses that introduce a
fresh symbol (`Define`, plain and guarded, the root literal, a hypothesis literal, and the clauses
of an activation literal, `Enables`) appended, and so a model of the assumptions of a script
extends to one of the script with all its fresh-symbol clauses.

The lemmas of `Inox/Fresh.lean` need that the operands of these clauses evaluate to Booleans and
that a definition evaluates to a canonical value of the sort of its symbol. Logos proves both, from
the static types of terms, as `type_preservation`, `model_eval_canonical` and
`bool_value_canonical`, but in its proofs, which take hours to build. They are a hypothesis here,
`LogosTyping`, as the soundness of Logos is in `Inox/Correct.lean`; `Inox/Closed.lean` discharges
it. What a step requires of its clauses is then a static condition, which a check on terms decides:
each clause has the SMT-LIB type `Bool`, as Logos requires of the assumptions of a proof.
-/

namespace Inox.Extend

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Skolem

/-- Evaluation preserves static types, and gives canonical values, and the values of type `Bool`
are the Booleans: `type_preservation` and `model_eval_canonical` of `Cpc/Proofs`, and
`bool_value_canonical`. -/
def LogosTyping : Prop :=
  (∀ (M : SmtModel) (t : SmtTerm), model_wf M → __smtx_typeof t ≠ SmtType.None →
      __smtx_typeof_value (__smtx_model_eval M t) = __smtx_typeof t ∧
        __smtx_value_canonical M.usortDom (__smtx_model_eval M t) = true) ∧
    ∀ v : SmtValue, __smtx_typeof_value v = SmtType.Bool → ∃ b, v = SmtValue.Boolean b

/-! ## The clauses, as Logos reads them -/

@[simp] theorem eo_to_smt_mkEq (a b : Term) :
    __eo_to_smt (mkEq a b) = SmtTerm.eq (__eo_to_smt a) (__eo_to_smt b) := rfl
@[simp] theorem eo_to_smt_mkImp (a b : Term) :
    __eo_to_smt (mkImp a b) = SmtTerm.imp (__eo_to_smt a) (__eo_to_smt b) := rfl
@[simp] theorem eo_to_smt_mkAnd (a b : Term) :
    __eo_to_smt (mkAnd a b) = SmtTerm.and (__eo_to_smt a) (__eo_to_smt b) := rfl

/-! ## Static types -/

theorem typeof_eq_bool {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.eq x y) = SmtType.Bool) :
    __smtx_typeof y = __smtx_typeof x ∧ __smtx_typeof x ≠ SmtType.None := by
  simp only [__smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.None
  · simp [h1] at h
  · by_cases h2 : __smtx_typeof x = __smtx_typeof y
    · exact ⟨h2.symm, h1⟩
    · simp [h1, h2] at h

theorem typeof_imp_bool {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.imp x y) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> by_cases h2 : __smtx_typeof y = SmtType.Bool <;>
    simp_all

theorem typeof_and_bool {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.and x y) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> by_cases h2 : __smtx_typeof y = SmtType.Bool <;>
    simp_all

theorem typeof_not_bool' {x : SmtTerm} (h : __smtx_typeof (SmtTerm.not x) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> simp_all

/-- A constant has the sort it is declared with, if it has a type at all. -/
theorem typeof_uconst {s : native_String} {T : SmtType}
    (h : __smtx_typeof (SmtTerm.UConst s T) ≠ SmtType.None) :
    __smtx_typeof (SmtTerm.UConst s T) = T := by
  simp only [__smtx_typeof, __smtx_typeof_guard_wf, native_ite] at h ⊢
  split <;> simp_all

theorem uconst_bool {s : native_String} {T : SmtType}
    (h : __smtx_typeof (SmtTerm.UConst s T) = SmtType.Bool) : T = SmtType.Bool := by
  rw [← h]
  exact (typeof_uconst (by rw [h]; simp)).symm

theorem eval_bool (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {t : SmtTerm}
    (h : __smtx_typeof t = SmtType.Bool) : ∃ b, __smtx_model_eval M t = SmtValue.Boolean b := by
  apply hty.2
  rw [(hty.1 M t hwf (by rw [h]; simp)).1, h]

/-! ## Extending a model -/

/-- A model of `assums` in which a constant they do not mention is reinterpreted, by a canonical
value of its sort, is a model of `assums` and of the clauses `new` that hold in it. -/
theorem satisfies_setConst {M : SmtModel} {assums : List Term} (hsat : Satisfies M assums)
    {s : native_String} {T : SmtType} (hs : Unreserved s)
    (hfresh : ∀ a ∈ assums, mentions s T (__eo_to_smt a) = false) {v : SmtValue}
    (hty : __smtx_typeof_value v = T) (hcan : __smtx_value_canonical M.usortDom v = true)
    {new : List Term}
    (hnew : ∀ t ∈ new,
      __smtx_model_eval (setConst s T M v) (__eo_to_smt t) = SmtValue.Boolean true) :
    Satisfies (setConst s T M v) (assums ++ new) := by
  refine ⟨wf_setConst hsat.1 hty hcan, fun t ht => ?_⟩
  rcases List.mem_append.mp ht with ht | ht
  · rw [eval_setConst hs M v _ (hfresh t ht)]
    exact hsat.2 t ht
  · exact hnew t ht

/-- `M'` is `M`, or `M` with the constant that `c` translates to reinterpreted. -/
def Reinterprets (c : Term) (M M' : SmtModel) : Prop :=
  M' = M ∨ ∃ s T v, __eo_to_smt c = SmtTerm.UConst s T ∧ M' = setConst s T M v

theorem eval_eq_bool' (x y : SmtValue) : ∃ b, __smtx_model_eval_eq x y = SmtValue.Boolean b := by
  unfold __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

/-! ## Values outside finitely many sets -/

/-- The keys of the entries of a map of Logos. -/
def mapKeys : SmtMap → List SmtValue
  | .cons j _ m => j :: mapKeys m
  | .default _ _ => []

/-- A map of Logos has its default at a value that none of its entries has. -/
theorem lookup_not_key : ∀ {m : SmtMap} {v : SmtValue}, v ∉ mapKeys m →
    __smtx_map_lookup m v = __smtx_map_get_default m
  | .cons j e m, v, h => by
    have hj : j ≠ v := fun hjv => h (by simp [mapKeys, hjv])
    have hm : v ∉ mapKeys m := fun hv => h (by simp [mapKeys, hv])
    simp only [__smtx_map_lookup, __smtx_map_get_default, native_ite, native_veq,
      decide_eq_true_eq, hj, ite_false]
    exact lookup_not_key hm
  | .default _ _, _, _ => rfl

/-- The keys of the entries of a set or a map, and none of another value. -/
def valueKeys : SmtValue → List SmtValue
  | .Set m => mapKeys m
  | .Map m => mapKeys m
  | _ => []

/-- Infinitely many distinct values leave out some value of a list. -/
theorem exists_inj_not_mem {f : Nat → SmtValue} (hf : Function.Injective f)
    (ks : List SmtValue) : ∃ n, f n ∉ ks := by
  by_contra h
  push Not at h
  have hfin : (Set.univ : Set Nat).Finite :=
    ((List.finite_toSet ks).preimage hf.injOn).subset fun n _ => h n
  exact Set.infinite_univ hfin

/-- The string of `n` characters `a`. -/
def charsOf : Nat → SmtSeq
  | 0 => .empty .Char
  | n + 1 => .cons (.Char 97) (charsOf n)

theorem charsOf_inj : Function.Injective charsOf
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [charsOf] at h
  | _ + 1, 0, h => by simp [charsOf] at h
  | m + 1, n + 1, h => by
    simp only [charsOf, SmtSeq.cons.injEq, true_and] at h
    rw [charsOf_inj h]

theorem typeof_charsOf : ∀ n, __smtx_typeof_seq_value (charsOf n) = .Seq .Char
  | 0 => rfl
  | n + 1 => by
    simp only [charsOf, __smtx_typeof_seq_value, typeof_charsOf n, __smtx_typeof_value,
      native_ite, native_Teq, native_char_valid]
    decide

theorem canonical_charsOf (uc : SmtUSortDom) : ∀ n, __smtx_seq_canonical uc (charsOf n) = true
  | 0 => rfl
  | n + 1 => by
    simp only [charsOf, __smtx_seq_canonical, canonical_charsOf uc n, __smtx_value_canonical,
      native_char_valid, SmtEval.native_and]
    decide

/-- The sorts whose constants an `Outside` rule introduces: they are infinite. -/
def OutsideSort (T : SmtType) : Prop :=
  T = SmtType.Int ∨ T = SmtType.Real ∨ T = SmtType.Seq SmtType.Char

/-- Infinitely many values of an `OutsideSort`. -/
def outsideValue : SmtType → Nat → SmtValue
  | .Real, n => .Real n
  | .Seq _, n => .Seq (charsOf n)
  | _, n => .Numeral n

theorem outsideValue_inj {T : SmtType} (hT : OutsideSort T) : Function.Injective (outsideValue T) := by
  rcases hT with rfl | rfl | rfl <;> intro m n h <;> simp only [outsideValue] at h
  · exact_mod_cast SmtValue.Numeral.inj h
  · exact_mod_cast SmtValue.Real.inj h
  · exact charsOf_inj (SmtValue.Seq.inj h)

theorem outsideValue_typed {T : SmtType} (hT : OutsideSort T) (n : Nat) :
    __smtx_typeof_value (outsideValue T n) = T := by
  rcases hT with rfl | rfl | rfl <;> simp [outsideValue, __smtx_typeof_value, typeof_charsOf]

theorem outsideValue_canonical {T : SmtType} (hT : OutsideSort T) (uc : SmtUSortDom) (n : Nat) :
    __smtx_value_canonical uc (outsideValue T n) = true := by
  rcases hT with rfl | rfl | rfl <;> simp [outsideValue, __smtx_value_canonical, canonical_charsOf]

theorem outsideSort_wf {T : SmtType} (hT : OutsideSort T) {s : native_String} :
    __smtx_typeof (SmtTerm.UConst s T) = T := by
  rcases hT with rfl | rfl | rfl <;>
    simp [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, __smtx_type_wf,
      __smtx_type_wf_component, __smtx_type_wf_rec, native_and]

/-- The values of a map of Logos are of maps, never of sets. -/
theorem typeof_map_value_ne_set : ∀ (m : SmtMap) (A : SmtType),
    __smtx_typeof_map_value m ≠ SmtType.Set A
  | .cons i e m, A => by
    have ih := typeof_map_value_ne_set m A
    simp only [__smtx_typeof_map_value, native_ite]
    split <;> simp_all
  | .default _ _, _ => by simp [__smtx_typeof_map_value]

theorem typeof_set_member_bool {a b : SmtType} (h : __smtx_typeof_set_member a b = SmtType.Bool) :
    b = SmtType.Set a := by
  cases b
  case Set x =>
    simp only [__smtx_typeof_set_member, native_ite, native_Teq] at h
    by_cases hx : a = x
    · subst hx; rfl
    · simp [hx] at h
  all_goals simp [__smtx_typeof_set_member] at h

@[simp] theorem eo_to_smt_mkNotMember (c S : Term) :
    __eo_to_smt (mkNotMember c S) = SmtTerm.not (SmtTerm.set_member (__eo_to_smt c) (__eo_to_smt S)) :=
  rfl

section Rules

variable (hty : LogosTyping) {M : SmtModel} {assums : List Term} (hsat : Satisfies M assums)
  {c : Term} {s : native_String} {T : SmtType} (hc : __eo_to_smt c = SmtTerm.UConst s T)
  (hs : Unreserved s) (hfresh : ∀ a ∈ assums, mentions s T (__eo_to_smt a) = false)
include hty hsat hc hs hfresh

/-- `Define`: `(= c rhs)`, for a fresh constant `c` that `rhs` does not mention. -/
theorem define_extends {rhs : Term} (hrhs : mentions s T (__eo_to_smt rhs) = false)
    (hbool : __smtx_typeof (__eo_to_smt (mkEq c rhs)) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ [mkEq c rhs]) ∧ Reinterprets c M M' := by
  rw [eo_to_smt_mkEq, hc] at hbool
  obtain ⟨hr, hne⟩ := typeof_eq_bool hbool
  rw [typeof_uconst hne] at hr hne
  obtain ⟨hv, hcan⟩ := hty.1 M _ hsat.1 (by rw [hr]; exact hne)
  rw [hr] at hv
  refine ⟨_, satisfies_setConst hsat hs hfresh hv hcan ?_, Or.inr ⟨_, _, _, hc, rfl⟩⟩
  intro t ht
  rw [List.mem_singleton.mp ht, eo_to_smt_mkEq, hc]
  exact (define_sat (cs := []) hs hsat.1 (by simp) hrhs hv hcan).2.2

/-- Guarded `Define`: `(=> g (= c rhs))`, for a fresh constant `c` that `g` and `rhs` do not
mention. -/
theorem define_guarded_extends {g rhs : Term} (hg : mentions s T (__eo_to_smt g) = false)
    (hrhs : mentions s T (__eo_to_smt rhs) = false)
    (hbool : __smtx_typeof (__eo_to_smt (mkImp g (mkEq c rhs))) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ [mkImp g (mkEq c rhs)]) ∧ Reinterprets c M M' := by
  rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc] at hbool
  obtain ⟨hgb, heqb⟩ := typeof_imp_bool hbool
  obtain ⟨hr, hne⟩ := typeof_eq_bool heqb
  rw [typeof_uconst hne] at hr hne
  obtain ⟨hv, hcan⟩ := hty.1 M _ hsat.1 (by rw [hr]; exact hne)
  rw [hr] at hv
  refine ⟨_, satisfies_setConst hsat hs hfresh hv hcan ?_, Or.inr ⟨_, _, _, hc, rfl⟩⟩
  intro t ht
  rw [List.mem_singleton.mp ht, eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
  exact (define_guarded_sat (cs := []) hs hsat.1 (by simp) hrhs hv hcan hg
    (eval_bool hty hsat.1 hgb)).2.2

/-- Guarded `Define` with the sides of the equality swapped: `(=> g (= rhs c))`, for a fresh
constant `c` that `g` and `rhs` do not mention, whose value is that of `rhs` also where `g` doesn't hold. -/
theorem define_guarded_r_extends {g rhs : Term} (hg : mentions s T (__eo_to_smt g) = false)
    (hrhs : mentions s T (__eo_to_smt rhs) = false)
    (hbool : __smtx_typeof (__eo_to_smt (mkImp g (mkEq rhs c))) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ [mkImp g (mkEq rhs c)]) ∧ Reinterprets c M M' ∧
      __smtx_model_eval M' (__eo_to_smt rhs) = __smtx_model_eval M' (__eo_to_smt c) := by
  rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc] at hbool
  obtain ⟨hgb, heqb⟩ := typeof_imp_bool hbool
  obtain ⟨hr, hne⟩ := typeof_eq_bool heqb
  rw [typeof_uconst (by rw [hr]; exact hne)] at hr
  obtain ⟨hv, hcan⟩ := hty.1 M _ hsat.1 hne
  rw [← hr] at hv
  refine ⟨_, satisfies_setConst hsat hs hfresh hv hcan ?_, Or.inr ⟨_, _, _, hc, rfl⟩, by
    rw [hc, eval_setConst hs M _ _ hrhs]; exact (eval_setConst_self M _).symm⟩
  intro t ht
  rw [List.mem_singleton.mp ht, eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
  have key := (define_guarded_sat (cs := []) hs hsat.1 (by simp) hrhs hv hcan hg
    (eval_bool hty hsat.1 hgb)).2.2
  have h1 := eval_setConst_self M (s := s) (T := T) (__smtx_model_eval M (__eo_to_smt rhs))
  have h2 := eval_setConst hs M (__smtx_model_eval M (__eo_to_smt rhs)) _ hrhs
  simp only [__smtx_model_eval] at key h1 ⊢
  rw [h1, h2] at key ⊢
  exact key

/-- Guarded `Define`, where the constant, when it is a Boolean, is true where the guard is
false. -/
theorem define_guarded_extends_only {g rhs : Term} (hg : mentions s T (__eo_to_smt g) = false)
    (hrhs : mentions s T (__eo_to_smt rhs) = false)
    (hbool : __smtx_typeof (__eo_to_smt (mkImp g (mkEq c rhs))) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ [mkImp g (mkEq c rhs)]) ∧ Reinterprets c M M' ∧
      (__smtx_typeof (__eo_to_smt c) = SmtType.Bool →
        __smtx_model_eval M' (__eo_to_smt g) = SmtValue.Boolean false →
        __smtx_model_eval M' (__eo_to_smt c) = SmtValue.Boolean true) := by
  rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc] at hbool
  obtain ⟨hgb, heqb⟩ := typeof_imp_bool hbool
  obtain ⟨hr, hne⟩ := typeof_eq_bool heqb
  rw [typeof_uconst hne] at hr hne
  obtain ⟨b, hb⟩ := eval_bool hty hsat.1 hgb
  by_cases hfalse : T = SmtType.Bool ∧ b = false
  · obtain ⟨rfl, rfl⟩ := hfalse
    refine ⟨_, satisfies_setConst hsat hs hfresh (v := SmtValue.Boolean true)
      (by simp [__smtx_typeof_value]) (by simp [__smtx_value_canonical]) ?_,
      Or.inr ⟨_, _, _, hc, rfl⟩, fun _ _ => by rw [hc]; exact eval_setConst_self M _⟩
    intro t ht
    rw [List.mem_singleton.mp ht, eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
    simp only [__smtx_model_eval]
    rw [eval_setConst hs M _ _ hg, hb]
    obtain ⟨b', hb'⟩ := eval_eq_bool' (native_model_lookup (setConst s SmtType.Bool M
      (SmtValue.Boolean true)) s SmtType.Bool)
      (__smtx_model_eval (setConst s SmtType.Bool M (SmtValue.Boolean true)) (__eo_to_smt rhs))
    rw [hb']
    cases b' <;> rfl
  · obtain ⟨hv, hcan⟩ := hty.1 M _ hsat.1 (by rw [hr]; exact hne)
    rw [hr] at hv
    refine ⟨_, satisfies_setConst hsat hs hfresh hv hcan ?_, Or.inr ⟨_, _, _, hc, rfl⟩, ?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht, eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
      exact (define_guarded_sat (cs := []) hs hsat.1 (by simp) hrhs hv hcan hg ⟨b, hb⟩).2.2
    · intro hcT hgf
      rw [hc] at hcT ⊢
      rw [typeof_uconst (by rw [hcT]; simp)] at hcT
      rw [eval_setConst hs M _ _ hg, hb] at hgf
      cases hgf
      exact absurd ⟨hcT, rfl⟩ hfalse

omit hty in
/-- The root literal: `c`, for a fresh constant `c`. -/
theorem root_extends (hbool : __smtx_typeof (__eo_to_smt c) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ [c]) ∧ Reinterprets c M M' := by
  rw [hc] at hbool
  have hT := uconst_bool hbool
  subst hT
  refine ⟨_, satisfies_setConst hsat hs hfresh (v := SmtValue.Boolean true)
    (by simp [__smtx_typeof_value]) (by simp [__smtx_value_canonical]) ?_,
    Or.inr ⟨_, _, _, hc, rfl⟩⟩
  intro t ht
  rw [List.mem_singleton.mp ht, hc]
  exact eval_setConst_self M _

/-- A hypothesis literal: `(=> (and c a) f)`, for a fresh constant `c` that `a` and `f` do not
mention. -/
theorem hypothesis_extends {a f : Term} (ha : mentions s T (__eo_to_smt a) = false)
    (hf : mentions s T (__eo_to_smt f) = false)
    (hbool : __smtx_typeof (__eo_to_smt (mkImp (mkAnd c a) f)) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ [mkImp (mkAnd c a) f]) ∧ Reinterprets c M M' ∧
      __smtx_model_eval M' (__eo_to_smt c) = SmtValue.Boolean false := by
  rw [eo_to_smt_mkImp, eo_to_smt_mkAnd, hc] at hbool
  obtain ⟨hand, hfb⟩ := typeof_imp_bool hbool
  obtain ⟨hcb, hab⟩ := typeof_and_bool hand
  have hT := uconst_bool hcb
  subst hT
  refine ⟨_, satisfies_setConst hsat hs hfresh (v := SmtValue.Boolean false)
    (by simp [__smtx_typeof_value]) (by simp [__smtx_value_canonical]) ?_,
    Or.inr ⟨_, _, _, hc, rfl⟩, by rw [hc, eval_setConst_self]⟩
  intro t ht
  rw [List.mem_singleton.mp ht, eo_to_smt_mkImp, eo_to_smt_mkAnd, hc]
  exact (hypothesis_sat (cs := []) hs hsat.1 (by simp) ha hf (eval_bool hty hsat.1 hab)
    (eval_bool hty hsat.1 hfb)).2.2

/-- `Enables`: `(=> b c)` for each blocker `b` of `bs`, for a fresh constant `c` that the blockers
do not mention. The model makes `c` their disjunction, so there `c` holds only if one of them
does. -/
theorem enables_extends {bs : List Term}
    (hbs : ∀ b ∈ bs, mentions s T (__eo_to_smt b) = false)
    (hbool : ∀ b ∈ bs, __smtx_typeof (__eo_to_smt (mkImp b c)) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ bs.map fun b => mkImp b c) ∧ Reinterprets c M M' ∧
      (bs ≠ [] → __smtx_model_eval M' (__eo_to_smt c) = SmtValue.Boolean true →
        ∃ b ∈ bs, __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true) := by
  cases bs with
  | nil => exact ⟨M, by simpa using hsat, Or.inl rfl, fun h => absurd rfl h⟩
  | cons b0 bs0 =>
    have h0 := hbool b0 List.mem_cons_self
    rw [eo_to_smt_mkImp, hc] at h0
    have hT := uconst_bool (typeof_imp_bool h0).2
    subst hT
    have hall := enables_sat (cs := []) (bs := (b0 :: bs0).map __eo_to_smt) hs hsat.1 (by simp)
      (by
        intro b hb
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        refine ⟨hbs b' hb', eval_bool hty hsat.1 ?_⟩
        have h := hbool b' hb'
        rw [eo_to_smt_mkImp, hc] at h
        exact (typeof_imp_bool h).1)
    refine ⟨_, satisfies_setConst hsat hs hfresh
      (v := SmtValue.Boolean
        (((b0 :: bs0).map __eo_to_smt).any fun b => __smtx_model_eval M b == SmtValue.Boolean true))
      (by simp [__smtx_typeof_value]) (by simp [__smtx_value_canonical]) ?_,
      Or.inr ⟨_, _, _, hc, rfl⟩, ?_⟩
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      rw [eo_to_smt_mkImp, hc]
      exact hall.2.2 _ (List.mem_map_of_mem hb)
    · intro _ hcv
      rw [hc, eval_setConst_self] at hcv
      obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp (SmtValue.Boolean.inj hcv)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      refine ⟨b, hb, ?_⟩
      rw [eval_setConst hs M _ _ (hbs b hb)]
      simpa using hte

/-- `Outside`: `(=> g (not (set.member c S)))` for each set `S` of `sets`, for a fresh constant
`c` of an `OutsideSort` that `g` and the sets do not mention. The sets of Logos are finite (their default is
`false`), so the model makes `c` a value that none of them contains. -/
theorem outside_extends {g : Term} {sets : List Term} (hT : OutsideSort T)
    (_hg : mentions s T (__eo_to_smt g) = false)
    (hsets : ∀ S ∈ sets, mentions s T (__eo_to_smt S) = false)
    (hbool : ∀ S ∈ sets, __smtx_typeof (__eo_to_smt (mkImp g (mkNotMember c S))) = SmtType.Bool) :
    ∃ M', Satisfies M' (assums ++ sets.map fun S => mkImp g (mkNotMember c S)) ∧
      Reinterprets c M M' ∧
      ∃ n, __smtx_model_eval M' (__eo_to_smt c) = outsideValue (__smtx_typeof (__eo_to_smt c)) n := by
  obtain ⟨n, hn⟩ := exists_inj_not_mem (outsideValue_inj hT)
    ((sets.map fun S => __smtx_model_eval M (__eo_to_smt S)).flatMap valueKeys)
  have hv := outsideValue_typed hT n
  have hcan := outsideValue_canonical hT M.usortDom n
  have hwf' := wf_setConst (s := s) hsat.1 hv hcan
  refine ⟨_, satisfies_setConst hsat hs hfresh hv hcan ?_, Or.inr ⟨_, _, _, hc, rfl⟩,
    n, by rw [hc, eval_setConst_self, outsideSort_wf hT]⟩
  intro t ht
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
  have hb := hbool S hS
  rw [eo_to_smt_mkImp, eo_to_smt_mkNotMember, hc] at hb ⊢
  obtain ⟨hgb, hnb⟩ := typeof_imp_bool hb
  have hmb := typeof_not_bool' hnb
  have hu : __smtx_typeof (SmtTerm.UConst s T) = T := outsideSort_wf hT
  have hSty : __smtx_typeof (__eo_to_smt S) = SmtType.Set T := by
    have h := typeof_set_member_bool (show __smtx_typeof_set_member
      (__smtx_typeof (SmtTerm.UConst s T)) (__smtx_typeof (__eo_to_smt S)) = SmtType.Bool
      from hmb)
    rw [h, hu]
  have hSeval := eval_setConst hs M (outsideValue T n) _ (hsets S hS)
  obtain ⟨hwty, hwcan⟩ := hty.1 M _ hsat.1 (by rw [hSty]; simp)
  rw [hSty] at hwty
  -- the member is a Boolean, so the set is one of Logos
  obtain ⟨bm, hbm⟩ := eval_bool hty hwf' hmb
  have hmem : __smtx_model_eval (setConst s T M (outsideValue T n))
      (SmtTerm.set_member (SmtTerm.UConst s T) (__eo_to_smt S)) = SmtValue.Boolean false := by
    rw [show __smtx_model_eval (setConst s T M (outsideValue T n))
        (SmtTerm.set_member (SmtTerm.UConst s T) (__eo_to_smt S)) =
        __smtx_model_eval_set_member (__smtx_model_eval (setConst s T M (outsideValue T n))
          (SmtTerm.UConst s T)) (__smtx_model_eval (setConst s T M (outsideValue T n))
          (__eo_to_smt S)) from by rw [__smtx_model_eval.eq_def]] at hbm ⊢
    rw [eval_setConst_self, hSeval] at hbm ⊢
    have hkeys : outsideValue T n ∉ valueKeys (__smtx_model_eval M (__eo_to_smt S)) := fun h =>
      hn (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hS, h⟩)
    revert hbm hwty hwcan hkeys
    generalize __smtx_model_eval M (__eo_to_smt S) = w
    intro hwty hwcan hbm hkeys
    cases w
    case Set m =>
      simp only [__smtx_value_canonical, SmtEval.native_and, Bool.and_eq_true, native_veq,
        decide_eq_true_eq] at hwcan
      simp only [__smtx_model_eval_set_member, __smtx_map_select]
      rw [lookup_not_key hkeys, hwcan.2]
    case Map m =>
      exact absurd hwty (typeof_map_value_ne_set m _)
    all_goals simp [__smtx_model_eval_set_member, __smtx_map_select] at hbm
  obtain ⟨bg, hbg⟩ := eval_bool hty hwf' hgb
  show __smtx_model_eval_imp _ (__smtx_model_eval_not _) = _
  rw [hmem, hbg]
  cases bg <;> rfl

end Rules

/-- A model extends to one that only reinterprets the fresh constant `c`, which the quantifier
`Q` doesn't mention, as a counterexample of `Q`: the instance `ψ` of `Q` at `c` is true in it only
if `Q` is. -/
theorem skolem_extends {M : SmtModel} (hwf : model_wf M) {s : native_String} {T F ψ c : Term}
    {sc : native_String} {Tc : SmtType}
    (hQ : Instantiate.instanceOf (forall1 s T F) ψ = true)
    (hu : Instantiate.instTerm (forall1 s T F) ψ = some c)
    (hc : __eo_to_smt c = SmtTerm.UConst sc Tc) (hTc : Tc = __eo_to_smt_type T)
    (hs : Unreserved sc)
    (hm : mentions sc Tc (__eo_to_smt (forall1 s T F)) = false) :
    ∃ M', Reinterprets c M M' ∧ model_wf M' ∧
      (∀ t, mentions sc Tc t = false → __smtx_model_eval M' t = __smtx_model_eval M t) ∧
      (__smtx_model_eval M' (__eo_to_smt (Instantiate.unguard ψ)) = .Boolean true →
        __smtx_model_eval M' (__eo_to_smt (forall1 s T F)) = .Boolean true) := by
  by_cases hq : __smtx_model_eval M (__eo_to_smt (forall1 s T F)) = .Boolean true
  · exact ⟨M, Or.inl rfl, hwf, fun _ _ => rfl, fun _ => hq⟩
  · obtain ⟨v, hv, hcan, hF⟩ := forall_counterexample hq
    unfold forall1 at hQ hu hm hq ⊢
    subst hTc
    have hwf' := wf_setConst (s := sc) hwf hv hcan
    refine ⟨setConst sc _ M v, Or.inr ⟨sc, _, v, hc, rfl⟩, hwf',
      fun t ht => eval_setConst hs M v t ht, fun hψ => absurd ?_ hF⟩
    have hmF : mentions sc (__eo_to_smt_type T) (__eo_to_smt F) = false := by
      simpa [__eo_to_smt, __eo_to_smt_exists, mentions] using hm
    rw [Instantiate.instanceOf_eval_eq hwf' hQ hu, hc, eval_setConst_self, push_setConst,
      eval_setConst hs _ v _ hmF] at hψ
    exact hψ

/-! ## Sequences of steps -/

namespace Step

/-- The step introduces a fresh constant and can follow `assums`: its constant translates to a
constant whose name Logos does not reserve, that neither `assums` nor the other terms of the step
mention, and its clauses have type `Bool`. The name and the sort are those of the translation of
the constant, so the condition is decided by computing that translation. -/
def Fresh (st : Step) (assums : List Term) : Prop :=
  st.isFact = false ∧ ∃ s T, __eo_to_smt st.const = SmtTerm.UConst s T ∧ Unreserved s ∧
    (∀ a ∈ assums, mentions s T (__eo_to_smt a) = false) ∧
    (∀ t ∈ st.parts, mentions s T (__eo_to_smt t) = false) ∧
    (∀ t ∈ st.clauses, __smtx_typeof (__eo_to_smt t) = SmtType.Bool) ∧ st.wf = true

/-- What the model of a step's clauses also has: the constant of an `Enables` step holds only if
one of its blockers does, when it has blockers, the constant of a guarded `Define`, when it is
a Boolean, holds where its guard doesn't, the constant of a guarded `Define` with the sides swapped, such
as the representative of a lambda, is its definition whether or not the guard holds, the literal of a
`Hypothesis` step is false, and the element of an `Outside` step is one of `outsideValue`, which are values of Inox: a rational number
when it is a real. The clauses don't say so, but the model that makes `c` the disjunction of the
blockers, true where the guard is false, its definition, false, or one of `outsideValue`, does, and the
later steps keep it. -/
def Only (st : Step) (M : SmtModel) : Prop :=
  match st with
  | enables c bs => bs ≠ [] → __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true →
      ∃ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true
  | defineGuarded c g _ => __smtx_typeof (__eo_to_smt c) = SmtType.Bool →
      __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean false →
      __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true
  | defineGuardedR c _ rhs => __smtx_model_eval M (__eo_to_smt rhs) = __smtx_model_eval M (__eo_to_smt c)
  | hypothesis c _ _ => __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean false
  | outside c _ sets => sets ≠ [] → ∃ n, __smtx_model_eval M (__eo_to_smt c) =
      outsideValue (__smtx_typeof (__eo_to_smt c)) n
  | _ => True

/-- Reinterpreting a constant that the clauses of a step don't mention keeps `Only` of it. -/
theorem only_setConst {st : Step} {assums : List Term} (hsub : ∀ t ∈ st.clauses, t ∈ assums)
    {s : native_String} {T : SmtType} (hs : Unreserved s)
    (hfresh : ∀ a ∈ assums, mentions s T (__eo_to_smt a) = false) {M : SmtModel} (v : SmtValue)
    (h : st.Only M) : st.Only (setConst s T M v) := by
  cases st
  case enables c bs =>
    intro hne hcv
    have hm : ∀ b ∈ bs, mentions s T (__eo_to_smt b) = false ∧
        mentions s T (__eo_to_smt c) = false := by
      intro b hb
      have := hfresh _ (hsub (mkImp b c) (List.mem_map_of_mem hb))
      simpa [mentions] using this
    obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil bs hne
    rw [eval_setConst hs M v _ (hm b0 hb0).2] at hcv
    obtain ⟨b, hb, hbv⟩ := h hne hcv
    exact ⟨b, hb, by rw [eval_setConst hs M v _ (hm b hb).1]; exact hbv⟩
  case defineGuarded c g rhs =>
    intro hcT hgf
    have hm := hfresh _ (hsub (mkImp g (mkEq c rhs)) (by simp [clauses]))
    simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, mentions, Bool.or_eq_false_iff] at hm
    rw [eval_setConst hs M v _ hm.1] at hgf
    rw [eval_setConst hs M v _ hm.2.1]
    exact h hcT hgf
  case defineGuardedR c g rhs =>
    have hm := hfresh _ (hsub (mkImp g (mkEq rhs c)) (by simp [clauses]))
    simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, mentions, Bool.or_eq_false_iff] at hm
    show __smtx_model_eval _ _ = __smtx_model_eval _ _
    rw [eval_setConst hs M v _ hm.2.1, eval_setConst hs M v _ hm.2.2]
    exact h
  case hypothesis c a f =>
    have hm := hfresh _ (hsub (mkImp (mkAnd c a) f) (by simp [clauses]))
    simp only [eo_to_smt_mkImp, eo_to_smt_mkAnd, mentions, Bool.or_eq_false_iff] at hm
    show __smtx_model_eval _ _ = _
    rw [eval_setConst hs M v _ hm.1.1]
    exact h
  case outside c g sets =>
    intro hne
    obtain ⟨S, hS⟩ := List.exists_mem_of_ne_nil sets hne
    have hm := hfresh _ (hsub (mkImp g (mkNotMember c S)) (List.mem_map_of_mem hS))
    simp only [eo_to_smt_mkImp, eo_to_smt_mkNotMember, mentions, Bool.or_eq_false_iff] at hm
    rw [eval_setConst hs M v _ hm.2.1]
    exact h hne
  all_goals trivial

/-- A model of `assums` extends to a model of `assums` and the clauses of a step that can follow
them, by reinterpreting the step's constant, in which the step's constant holds only as `Only`
says. -/
theorem extends_reinterprets (hty : LogosTyping) {st : Step} {assums : List Term}
    (hst : st.Fresh assums) {M : SmtModel} (hsat : Satisfies M assums) :
    ∃ M', Satisfies M' (assums ++ st.clauses) ∧ Reinterprets st.const M M' ∧ st.Only M' := by
  obtain ⟨hnf, s, T, hc, hs, hfresh, hparts, hbool, hwst⟩ := hst
  cases st <;> simp only [isFact, const, parts, clauses, Only] at hnf hc hparts hbool ⊢
  case define c rhs =>
    simpa using define_extends hty hsat hc hs hfresh (hparts rhs (by simp)) (hbool _ (by simp))
  case defineGuarded c g rhs =>
    simpa using define_guarded_extends_only hty hsat hc hs hfresh (hparts g (by simp))
      (hparts rhs (by simp)) (hbool _ (by simp))
  case defineGuardedR c g rhs =>
    simpa using define_guarded_r_extends hty hsat hc hs hfresh (hparts g (by simp))
      (hparts rhs (by simp)) (hbool _ (by simp))
  case root c => simpa using root_extends hsat hc hs hfresh (hbool _ (by simp))
  case hypothesis c a f =>
    simpa using hypothesis_extends hty hsat hc hs hfresh (hparts a (by simp))
      (hparts f (by simp)) (hbool _ (by simp))
  case enables c bs =>
    exact enables_extends hty hsat hc hs hfresh hparts
      (fun b hb => hbool _ (List.mem_map_of_mem hb))
  case fact => exact absurd hnf (by simp)
  case skolem c q ψ =>
    simp only [wf, skolemB] at hwst
    split at hwst
    next s0 T0 F0 =>
      rw [hc] at hwst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwst
      obtain ⟨⟨⟨hQ, hu⟩, hg⟩, hT⟩ := hwst
      obtain ⟨M', hr, hwf', hkeep, himp⟩ := skolem_extends (s := s0) (T := T0) (F := F0)
        hsat.1 hQ hu hc hT hs (hparts _ List.mem_cons_self)
      rw [← hg] at himp
      unfold forall1 at himp
      have hb := hbool _ List.mem_cons_self
      rw [eo_to_smt_mkImp] at hb
      obtain ⟨hψb, _⟩ := typeof_imp_bool hb
      refine ⟨M', ⟨hwf', fun t ht => ?_⟩, hr, trivial⟩
      rcases List.mem_append.mp ht with ht | ht
      · rw [hkeep _ (hfresh t ht)]
        exact hsat.2 t ht
      · rw [List.mem_singleton.mp ht, eo_to_smt_mkImp]
        obtain ⟨bψ, hbψ⟩ := eval_bool hty hwf' hψb
        show __smtx_model_eval_imp _ _ = _
        cases bψ
        · rw [hbψ]
          obtain ⟨bq, hbq⟩ := eval_bool hty hwf' (typeof_imp_bool hb).2
          rw [hbq]
          cases bq <;> rfl
        · rw [hbψ, himp hbψ]
          rfl
    next => exact absurd hwst (by simp)
  case outside c g sets =>
    simp only [wf, outsideB, hc, decide_eq_true_eq] at hwst
    obtain ⟨M', hM', hr, hq⟩ := outside_extends hty hsat hc hs hfresh hwst (hparts g List.mem_cons_self)
      (fun S hS => hparts S (List.mem_cons_of_mem _ hS))
      (fun S hS => hbool _ (List.mem_map_of_mem hS))
    exact ⟨M', hM', hr, fun _ => hq⟩

/-- **A guarded definition read as a plain one**: in a model where the constant `c` has the value of
`rhs`, as the step `define c rhs` gives it, its guarded definition `(=> g (= c rhs))` holds too, whatever
the guard `g` is. So the guard of the only definition of a constant is no dependency of it, and
`firstArranged` reads such a definition as `define c rhs` in a loop (`cyclicReps`), with the guarded
clause as a fact. -/
theorem define_guarded_of_define (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {c g rhs : Term}
    (hg : __smtx_typeof (__eo_to_smt g) = SmtType.Bool)
    (h : __smtx_model_eval M (__eo_to_smt (mkEq c rhs)) = SmtValue.Boolean true) :
    __smtx_model_eval M (__eo_to_smt (mkImp g (mkEq c rhs))) = SmtValue.Boolean true := by
  obtain ⟨b, hb⟩ := eval_bool hty hwf hg
  rw [eo_to_smt_mkImp]
  simp only [__smtx_model_eval] at h ⊢
  rw [eo_to_smt_mkEq] at h ⊢
  rw [h, hb]
  cases b <;> rfl

/-- **The guarded definition holds in the model of the plain one**: where `c` has no other definition
than `(=> g (= c rhs))` and `rhs` doesn't mention it (`define c rhs` can follow `assums`), a model of
`assums` extends, by reinterpreting `c`, to one of `assums`, of `(= c rhs)` and of the guarded
definition. -/
theorem define_extends_guarded (hty : LogosTyping) {c g rhs : Term} {assums : List Term}
    (hst : (Step.define c rhs).Fresh assums) (hg : __smtx_typeof (__eo_to_smt g) = SmtType.Bool)
    {M : SmtModel} (hsat : Satisfies M assums) :
    ∃ M', Satisfies M' (assums ++ [mkEq c rhs, mkImp g (mkEq c rhs)]) ∧ Reinterprets c M M' := by
  obtain ⟨M', ⟨hwf, hM'⟩, hr, -⟩ := extends_reinterprets hty hst hsat
  have heq : __smtx_model_eval M' (__eo_to_smt (mkEq c rhs)) = SmtValue.Boolean true :=
    hM' _ (List.mem_append_right _ (by simp [clauses]))
  refine ⟨M', ⟨hwf, fun t ht => ?_⟩, hr⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact hM' t (List.mem_append_left _ ht)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact heq
    · exact define_guarded_of_define hty hwf hg heq

end Step

/-- Each step of `sts` can follow `assums` and the clauses of the steps before it. -/
def StepsFresh : List Term → List Step → Prop
  | _, [] => True
  | assums, st :: sts => st.Fresh assums ∧ StepsFresh (assums ++ st.clauses) sts

/-! ## Facts, and the models a program selects

Some rules are facts about the semantics rather than definitions: they hold in the models that
interpret the program as it defines its functions, and the free variables as a solution of the
query. A predicate `Good` stands for these models. A fact can follow clauses when it holds in
every model of them that `Good` selects, and a fresh constant when reinterpreting it keeps the
models that `Good` selects, as it does when `Good` only depends on the program's symbols and the
constant is not one of them. -/

/-- Reinterpreting the constant `s` of sort `T` keeps the models that `Good` selects. -/
def Keeps (Good : SmtModel → Prop) (s : native_String) (T : SmtType) : Prop :=
  ∀ M v, Good M → Good (setConst s T M v)

/-- Reinterpreting the constant that `c` translates to keeps the models that `Good` selects. -/
def KeepsConst (Good : SmtModel → Prop) (c : Term) : Prop :=
  ∀ s T, __eo_to_smt c = SmtTerm.UConst s T → Keeps Good s T

/-- Every model that `Good` selects and that satisfies `assums` makes `t` true: the side
condition of a fact. -/
def Holds (Good : SmtModel → Prop) (assums : List Term) (t : Term) : Prop :=
  ∀ M, Good M → Satisfies M assums →
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true

theorem good_of_reinterprets {Good : SmtModel → Prop} {c : Term} (hk : KeepsConst Good c)
    {M M' : SmtModel} (hM : Good M) (hr : Reinterprets c M M') : Good M' := by
  rcases hr with rfl | ⟨s, T, v, hc, rfl⟩
  · exact hM
  · exact hk s T hc M v hM

namespace Step

/-- The step can follow `assums` among the models that `Good` selects: a fact holds in each of
them that satisfies `assums`, and a fresh constant is fresh and its reinterpretation keeps them. -/
def Ok (Good : SmtModel → Prop) (st : Step) (assums : List Term) : Prop :=
  match st with
  | fact t => Holds Good assums t
  | _ => st.Fresh assums ∧ KeepsConst Good st.const

/-- A model of `assums` that `Good` selects extends to one of `assums` and the clauses of a step
that can follow them. -/
theorem extends_good (hty : LogosTyping) {Good : SmtModel → Prop} {st : Step}
    {assums : List Term} (hst : st.Ok Good assums) {M : SmtModel} (hgood : Good M)
    (hsat : Satisfies M assums) : ∃ M', Good M' ∧ Satisfies M' (assums ++ st.clauses) := by
  cases st
  case fact t =>
    refine ⟨M, hgood, hsat.1, fun u hu => ?_⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact hsat.2 u hu
    · rw [List.mem_singleton.mp hu]
      exact hst M hgood hsat
  all_goals
    obtain ⟨hf, hk⟩ := hst
    obtain ⟨M', hM', hr, _⟩ := extends_reinterprets hty hf hsat
    exact ⟨M', good_of_reinterprets hk hgood hr, hM'⟩

/-- `extends_good`, with what the extended model also has: `Only` of the step, and of each step
before it, whose clauses are among `assums`, that the model had it of. -/
theorem extends_good_only (hty : LogosTyping) {Good : SmtModel → Prop} {st : Step}
    {assums : List Term} (hst : st.Ok Good assums) {M : SmtModel} (hgood : Good M)
    (hsat : Satisfies M assums) :
    ∃ M', Good M' ∧ Satisfies M' (assums ++ st.clauses) ∧ st.Only M' ∧
      ∀ st0 : Step, (∀ t ∈ st0.clauses, t ∈ assums) → st0.Only M → st0.Only M' := by
  by_cases hfact : st.isFact = true
  · cases st <;> simp only [isFact, Bool.false_eq_true] at hfact
    case fact t =>
      refine ⟨M, hgood, ⟨hsat.1, fun u hu => ?_⟩, trivial, fun _ _ h => h⟩
      rcases List.mem_append.mp hu with hu | hu
      · exact hsat.2 u hu
      · rw [List.mem_singleton.mp hu]
        exact hst M hgood hsat
  · have hst' : st.Fresh assums ∧ KeepsConst Good st.const := by
      cases st <;> first | exact hst | exact absurd rfl hfact
    obtain ⟨hf, hk⟩ := hst'
    obtain ⟨M', hM', hr, ho⟩ := extends_reinterprets hty hf hsat
    refine ⟨M', good_of_reinterprets hk hgood hr, hM', ho, fun st0 hsub h0 => ?_⟩
    obtain ⟨_, s, T, hc, hs, hfresh, _⟩ := hf
    rcases hr with rfl | ⟨s', T', v, hc', rfl⟩
    · exact h0
    · rw [hc] at hc'
      cases hc'
      exact only_setConst hsub hs hfresh v h0

end Step

/-- Each step of `sts` can follow `assums` and the clauses of the steps before it, among the
models that `Good` selects. -/
def StepsOk (Good : SmtModel → Prop) : List Term → List Step → Prop
  | _, [] => True
  | assums, st :: sts => st.Ok Good assums ∧ StepsOk Good (assums ++ st.clauses) sts

/-- A model of the base assumptions that `Good` selects extends to one of them and of the
clauses of steps that can follow them. -/
theorem extend_sat_good (hty : LogosTyping) (Good : SmtModel → Prop) :
    ∀ (sts : List Step) (assums : List Term), StepsOk Good assums sts →
      ∀ M, Good M → Satisfies M assums → ∃ M', Good M' ∧ Satisfies M' (extend assums sts)
  | [], _, _, M, hgood, hsat => ⟨M, hgood, hsat⟩
  | st :: sts, assums, ⟨hst, hsts⟩, M, hgood, hsat => by
    obtain ⟨M', hgood', hM'⟩ := st.extends_good hty hst hgood hsat
    exact extend_sat_good hty Good sts (assums ++ st.clauses) hsts M' hgood' hM'

/-- `extend_sat_good`, with `Only` of each step in the extended model. -/
theorem extend_sat_only (hty : LogosTyping) (Good : SmtModel → Prop) :
    ∀ (sts : List Step) (assums : List Term) (done : List Step), StepsOk Good assums sts →
      ∀ M, Good M → Satisfies M assums →
        (∀ st ∈ done, (∀ t ∈ st.clauses, t ∈ assums) ∧ st.Only M) →
        ∃ M', Good M' ∧ Satisfies M' (extend assums sts) ∧ ∀ st ∈ done ++ sts, st.Only M'
  | [], _, _, _, M, hgood, hsat, hdone =>
    ⟨M, hgood, hsat, fun st h => (hdone st (by simpa using h)).2⟩
  | st :: sts, assums, done, ⟨hst, hsts⟩, M, hgood, hsat, hdone => by
    obtain ⟨M', hgood', hM', ho, hkeep⟩ := st.extends_good_only hty hst hgood hsat
    obtain ⟨M'', hg, hs, hall⟩ := extend_sat_only hty Good sts (assums ++ st.clauses)
      (done ++ [st]) hsts M' hgood' hM' (by
        intro st0 h0
        rcases List.mem_append.mp h0 with h0 | h0
        · exact ⟨fun t ht => List.mem_append_left _ ((hdone st0 h0).1 t ht),
            hkeep st0 (hdone st0 h0).1 (hdone st0 h0).2⟩
        · rw [List.mem_singleton.mp h0]
          exact ⟨fun t ht => List.mem_append_right _ ht, ho⟩)
    exact ⟨M'', hg, hs, fun st0 h0 => hall st0 (by simpa using h0)⟩

/-- So if no model that `Good` selects satisfies the assumptions with the clauses of the steps,
none satisfies the assumptions alone. -/
theorem no_model_of_extend_good (hty : LogosTyping) {Good : SmtModel → Prop}
    {assums : List Term} {sts : List Step} (hsts : StepsOk Good assums sts)
    (hno : ∀ M, Good M → ¬ Satisfies M (extend assums sts)) :
    ∀ M, Good M → ¬ Satisfies M assums := by
  intro M hgood hsat
  obtain ⟨M', hgood', hM'⟩ := extend_sat_good hty Good sts assums hsts M hgood hsat
  exact hno M' hgood' hM'

/-- Fresh steps are steps that can follow among all models. -/
theorem stepsOk_true_of_stepsFresh :
    ∀ {assums : List Term} {sts : List Step}, StepsFresh assums sts →
      StepsOk (fun _ => True) assums sts
  | _, [], _ => trivial
  | _, st :: _, ⟨hst, hsts⟩ => by
    refine ⟨?_, stepsOk_true_of_stepsFresh hsts⟩
    cases st
    case fact => exact absurd hst.1 (by simp [Step.isFact])
    all_goals exact ⟨hst, fun _ _ _ _ _ _ => trivial⟩

/-- Any model of the base assumptions extends to a model of them and of the clauses of steps that
can follow them, each introducing a fresh symbol: `extend_sat_good` where every model is good. -/
theorem extend_sat (hty : LogosTyping) (sts : List Step) (assums : List Term)
    (hsts : StepsFresh assums sts) (M : SmtModel) (hsat : Satisfies M assums) :
    ∃ M', Satisfies M' (extend assums sts) :=
  let ⟨M', _, h⟩ := extend_sat_good hty (fun _ => True) sts assums
    (stepsOk_true_of_stepsFresh hsts) M trivial hsat
  ⟨M', h⟩

/-- So if the assumptions with the clauses of fresh-symbol steps have no model, the assumptions
alone have none. -/
theorem no_model_of_extend (hty : LogosTyping) {assums : List Term} {sts : List Step}
    (hsts : StepsFresh assums sts) (hno : ∀ M, ¬ Satisfies M (extend assums sts)) :
    ∀ M, ¬ Satisfies M assums := by
  intro M hsat
  obtain ⟨M', hM'⟩ := extend_sat hty sts assums hsts M hsat
  exact hno M' hM'

end Inox.Extend
