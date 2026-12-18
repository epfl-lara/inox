/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Kinds
import Inox.ClassCodes

/-!
# Longer `Enables` cycles via finite least fixed points and equality-aware `Enables`

Addresses two extensions of the `Enables` certificate rules:

1. **Finite monotone least fixed point and simultaneous `CycleBlock` extension (`doc/not-proved.md`
   item 5).** A mutually dependent cycle of Boolean `define`, `defineGuarded`, and `enables` steps
   that has no linear fresh-step ordering is interpreted simultaneously as the Knaster-Tarski least
   fixed point `lfp F = Nat.iterate F k (fun _ => false)` on `Fin k → Bool` (`lfp_is_fixpoint`,
   `lfp_least`, `lfp_mono`), with zero Mathlib imports. A computable syntactic positivity check
   `posInConsts` / `negInConsts` rejects negative block-constant occurrences (`not`, `imp`
   antecedent, `ite` condition, equalities, etc.) and yields `extend_sat_cycleBlock`,
   `extend_sat_semBlock` (where `Enables` targets receive their semantic `StartMeans` truth values
   alongside cyclic definitions), and `no_good_model_of_accept_block`.
2. **Equality-aware `Enables` (`doc/rules.md` line 258).** Computable `enablesEqB` extends
   `enablesI` by closing call arguments under multi-step equality chains and nested `Apply`
   congruences in `p.under b`, proved sound in `Intended G O P D S Γ env r` (`holds_enablesEqB`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-! ## Finite monotone least fixed points on `Fin k → Bool` -/

section FiniteLfp

/-- Pointwise order on Boolean states `Fin k → Bool`. -/
def stateLe {k : Nat} (u v : Fin k → Bool) : Prop :=
  ∀ i : Fin k, u i = true → v i = true

/-- The bottom state assigning `false` to every coordinate. -/
def botState (k : Nat) : Fin k → Bool :=
  fun _ => false

/-- Pointwise monotonicity of an operator on `Fin k → Bool`. -/
def MonotoneFn {k : Nat} (F : (Fin k → Bool) → (Fin k → Bool)) : Prop :=
  ∀ u v, stateLe u v → stateLe (F u) (F v)

/-- Finite Knaster-Tarski least fixed point by `k`-fold iteration from `botState k`. -/
def lfp {k : Nat} (F : (Fin k → Bool) → (Fin k → Bool)) : Fin k → Bool :=
  Nat.iterate F k (botState k)

theorem stateLe_refl {k : Nat} (u : Fin k → Bool) : stateLe u u :=
  fun _ h => h

theorem stateLe_trans {k : Nat} {u v w : Fin k → Bool}
    (huv : stateLe u v) (hvw : stateLe v w) : stateLe u w :=
  fun i hi => hvw i (huv i hi)

theorem stateLe_antisymm {k : Nat} {u v : Fin k → Bool}
    (huv : stateLe u v) (hvu : stateLe v u) : u = v := by
  funext i
  cases hui : u i <;> cases hvi : v i
  · rfl
  · exact absurd (hvu i hvi) (by simp [hui])
  · exact absurd (huv i hui) (by simp [hvi])
  · rfl

theorem botState_le {k : Nat} (u : Fin k → Bool) : stateLe (botState k) u :=
  fun _ h => by simp [botState] at h

theorem iterate_succ_outer {α : Sort _} (F : α → α) :
    ∀ (n : Nat) (x : α), Nat.iterate F (n + 1) x = F (Nat.iterate F n x)
  | 0, _ => rfl
  | n + 1, x => iterate_succ_outer F n (F x)

private theorem iter_step_le {k : Nat} {F : (Fin k → Bool) → (Fin k → Bool)}
    (hmono : MonotoneFn F) :
    ∀ n : Nat, stateLe (Nat.iterate F n (botState k)) (Nat.iterate F (n + 1) (botState k))
  | 0 => botState_le _
  | n + 1 => by
    rw [iterate_succ_outer F n, iterate_succ_outer F (n + 1)]
    exact hmono _ _ (iter_step_le hmono n)

theorem iter_mono {k : Nat} {F : (Fin k → Bool) → (Fin k → Bool)}
    (hmono : MonotoneFn F) {m n : Nat} (hmn : m ≤ n) :
    stateLe (Nat.iterate F m (botState k)) (Nat.iterate F n (botState k)) := by
  induction n with
  | zero =>
    cases Nat.le_zero.mp hmn
    exact stateLe_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact stateLe_refl _
    · exact stateLe_trans (ih (Nat.lt_succ_iff.mp hlt)) (iter_step_le hmono n)

/-- Number of indices below `m` where `v` is `true`. -/
def countTrueFrom : {k : Nat} → Nat → (Fin k → Bool) → Nat
  | _, 0, _ => 0
  | k, m + 1, v => countTrueFrom m v + if h : m < k then (if v ⟨m, h⟩ then 1 else 0) else 0

private theorem countTrueFrom_le : ∀ {k : Nat} (m : Nat) (v : Fin k → Bool), countTrueFrom m v ≤ m
  | _, 0, _ => Nat.le_refl 0
  | _, m + 1, v => by
    simp only [countTrueFrom]
    have ih := countTrueFrom_le m v
    split
    · split <;> omega
    · omega

private theorem countTrueFrom_mono : ∀ {k : Nat} (m : Nat) {u v : Fin k → Bool},
    stateLe u v → countTrueFrom m u ≤ countTrueFrom m v
  | _, 0, _, _, _ => Nat.le_refl 0
  | k, m + 1, u, v, huv => by
    simp only [countTrueFrom]
    have ih := countTrueFrom_mono m huv
    split
    · next hmk =>
      have hi : (if u ⟨m, hmk⟩ then 1 else 0) ≤ (if v ⟨m, hmk⟩ then 1 else 0) := by
        cases hu : u ⟨m, hmk⟩
        · simp
        · simp [huv ⟨m, hmk⟩ hu]
      exact Nat.add_le_add ih hi
    · exact ih

private theorem countTrueFrom_strict : ∀ {k : Nat} (m : Nat) {u v : Fin k → Bool},
    stateLe u v → ∀ i : Fin k, i.1 < m → u i = false → v i = true →
      countTrueFrom m u < countTrueFrom m v
  | _, 0, _, _, _, i, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | k, m + 1, u, v, huv, i, him, hui, hvi => by
    simp only [countTrueFrom]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp him) with hlt | heq
    · have ih := countTrueFrom_strict m huv i hlt hui hvi
      split
      · next hmk =>
        have hstep : (if u ⟨m, hmk⟩ then 1 else 0) ≤ (if v ⟨m, hmk⟩ then 1 else 0) := by
          cases hu : u ⟨m, hmk⟩
          · simp
          · simp [huv ⟨m, hmk⟩ hu]
        exact Nat.add_lt_add_of_lt_of_le ih hstep
      · exact ih
    · have hmono := countTrueFrom_mono m huv
      have hmk : m < k := heq ▸ i.isLt
      have hi_eq : (⟨m, hmk⟩ : Fin k) = i := Fin.ext heq.symm
      split
      · next hmk' =>
        have hui' : u ⟨m, hmk'⟩ = false := hi_eq ▸ hui
        have hvi' : v ⟨m, hmk'⟩ = true := hi_eq ▸ hvi
        simp only [hui', hvi', Bool.false_eq_true, ↓reduceIte]
        omega
      · contradiction

private theorem exists_flip_of_le_ne {k : Nat} {u v : Fin k → Bool}
    (huv : stateLe u v) (hne : u ≠ v) :
    ∃ i : Fin k, u i = false ∧ v i = true := by
  by_contra hnone
  apply hne
  apply stateLe_antisymm huv
  intro i hvi
  cases hui : u i
  · exact absurd ⟨i, hui, hvi⟩ hnone
  · rfl

private theorem iter_strict_weight {k : Nat} {F : (Fin k → Bool) → (Fin k → Bool)}
    (hmono : MonotoneFn F) :
    ∀ n : Nat,
      Nat.iterate F n (botState k) ≠ Nat.iterate F (n + 1) (botState k) →
      n < countTrueFrom k (Nat.iterate F (n + 1) (botState k))
  | 0, hne => by
    obtain ⟨i, hi0, hi1⟩ := exists_flip_of_le_ne (iter_step_le hmono 0) hne
    have hlt := countTrueFrom_strict k (iter_step_le hmono 0) i i.isLt hi0 hi1
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  | n + 1, hne => by
    have hprev : Nat.iterate F n (botState k) ≠ Nat.iterate F (n + 1) (botState k) := by
      intro heq
      apply hne
      exact (iterate_succ_outer F n _).trans ((congrArg F heq).trans (iterate_succ_outer F (n + 1) _).symm)
    have ih := iter_strict_weight hmono n hprev
    have hle := iter_step_le hmono (n + 1)
    obtain ⟨i, hi0, hi1⟩ := exists_flip_of_le_ne hle hne
    have hstrict := countTrueFrom_strict k hle i i.isLt hi0 hi1
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih) hstrict

/-- Every monotone operator on `Fin k → Bool` reaches a fixed point at `lfp F`. -/
theorem lfp_is_fixpoint {k : Nat} {F : (Fin k → Bool) → (Fin k → Bool)}
    (hmono : MonotoneFn F) : F (lfp F) = lfp F := by
  by_contra hne
  have hne' : Nat.iterate F k (botState k) ≠ Nat.iterate F (k + 1) (botState k) := by
    rw [iterate_succ_outer]
    exact fun heq => hne heq.symm
  have hlt := iter_strict_weight hmono k hne'
  exact absurd hlt (Nat.not_lt_of_ge (countTrueFrom_le k _))

/-- `lfp F` is below every pre-fixed point `w` (`F w ≤ w`). -/
theorem lfp_least {k : Nat} {F : (Fin k → Bool) → (Fin k → Bool)}
    (hmono : MonotoneFn F) {w : Fin k → Bool} (hpre : stateLe (F w) w) :
    stateLe (lfp F) w := by
  suffices h : ∀ n : Nat, stateLe (Nat.iterate F n (botState k)) w from h k
  intro n
  induction n with
  | zero => exact botState_le w
  | succ n ih =>
    rw [iterate_succ_outer]
    exact stateLe_trans (hmono _ _ ih) hpre

/-- Corollary: `lfp F` is below every fixed point of `F`. -/
theorem lfp_least_fixpoint {k : Nat} {F : (Fin k → Bool) → (Fin k → Bool)}
    (hmono : MonotoneFn F) {w : Fin k → Bool} (hfix : F w = w) :
    stateLe (lfp F) w :=
  lfp_least hmono (fun _ hi => hfix ▸ hi)

/-- Pointwise monotonicity of `lfp`: if `F ≤ G` and `G` is monotone, then `lfp F ≤ lfp G`. -/
theorem lfp_mono {k : Nat} {F G : (Fin k → Bool) → (Fin k → Bool)}
    (hle : ∀ u, stateLe (F u) (G u)) (hG : MonotoneFn G) :
    stateLe (lfp F) (lfp G) := by
  suffices h : ∀ n : Nat, stateLe (Nat.iterate F n (botState k)) (Nat.iterate G n (botState k)) from h k
  intro n
  induction n with
  | zero => exact stateLe_refl _
  | succ n ih =>
    rw [iterate_succ_outer F n, iterate_succ_outer G n]
    exact stateLe_trans (hle _) (hG _ _ ih)

/-- Symmetric variant: if `F ≤ G` and `F` is monotone, then `lfp F ≤ lfp G`. -/
theorem lfp_mono_left {k : Nat} {F G : (Fin k → Bool) → (Fin k → Bool)}
    (hle : ∀ u, stateLe (F u) (G u)) (hF : MonotoneFn F) :
    stateLe (lfp F) (lfp G) := by
  suffices h : ∀ n : Nat, stateLe (Nat.iterate F n (botState k)) (Nat.iterate G n (botState k)) from h k
  intro n
  induction n with
  | zero => exact stateLe_refl _
  | succ n ih =>
    rw [iterate_succ_outer F n, iterate_succ_outer G n]
    exact stateLe_trans (hF _ _ ih) (hle _)

end FiniteLfp

/-! ## Syntactic positivity and `CycleBlock` extension -/

section CycleBlock

/-- Checks that none of the Boolean constants `cs` occurs in `t`. -/
def noneInConsts (cs : List native_String) (t : SmtTerm) : Bool :=
  cs.all fun s => !mentions s .Bool t

mutual
/-- Computable check that Boolean constants `cs` only appear positively (monotonically) in `t`:
rejects occurrences under `not`, on the left of `imp`, in `ite` conditions, under `eq`/`xor`,
under `Apply`, and inside quantifiers or other operators. -/
def posInConsts (cs : List native_String) : SmtTerm → Bool
  | .UConst s T => if T == .Bool then true else noneInConsts cs (.UConst s T)
  | .not x => negInConsts cs x
  | .and x y => posInConsts cs x && posInConsts cs y
  | .or x y => posInConsts cs x && posInConsts cs y
  | .imp x y => negInConsts cs x && posInConsts cs y
  | .ite c x y => noneInConsts cs c && posInConsts cs x && posInConsts cs y
  | t => noneInConsts cs t

/-- Computable check that Boolean constants `cs` only appear negatively (antimonotonically) in `t`. -/
def negInConsts (cs : List native_String) : SmtTerm → Bool
  | .UConst s T => noneInConsts cs (.UConst s T)
  | .not x => posInConsts cs x
  | .and x y => negInConsts cs x && negInConsts cs y
  | .or x y => negInConsts cs x && negInConsts cs y
  | .imp x y => posInConsts cs x && negInConsts cs y
  | .ite c x y => noneInConsts cs c && negInConsts cs x && negInConsts cs y
  | t => noneInConsts cs t
end

/-- Name of the Boolean constant introduced by a `define`, `defineGuarded`, or `enables` step. -/
def cycleStepConst (st : Step) : Option native_String :=
  match st with
  | .define c _ | .defineGuarded c _ _ | .enables c _ =>
    match __eo_to_smt c with
    | .UConst s .Bool => some s
    | _ => none
  | _ => none

/-- Syntactic monotonicity of a block step with respect to the block's Boolean constants `cs`. -/
def cycleStepMonoB (cs : List native_String) : Step → Bool
  | .define _ rhs => posInConsts cs (__eo_to_smt rhs)
  | .defineGuarded _ g rhs => negInConsts cs (__eo_to_smt g) && posInConsts cs (__eo_to_smt rhs)
  | .enables _ bs => bs.all fun b => posInConsts cs (__eo_to_smt b)
  | _ => false

/-- Syntactic monotonicity of a block step when `enables` targets receive semantic meanings. -/
def semStepMonoB (cs : List native_String) : Step → Bool
  | .define _ rhs => posInConsts cs (__eo_to_smt rhs)
  | .defineGuarded _ g rhs => negInConsts cs (__eo_to_smt g) && posInConsts cs (__eo_to_smt rhs)
  | .enables _ _ => true
  | _ => false

/-- Computable per-step freshness and type check wrt `assums` and block constants `cs`. -/
def cycleStepFreshB (cs : List native_String) (assums : List Term) (st : Step) : Bool :=
  match cycleStepConst st with
  | some s =>
    decide (Unreserved s) &&
    assums.all (fun a => !mentions s .Bool (__eo_to_smt a)) &&
    st.clauses.all (fun cl => decide (__smtx_typeof (__eo_to_smt cl) = SmtType.Bool)) &&
    cycleStepMonoB cs st
  | none => false

/-- Computable block freshness + distinctness + monotonicity check wrt `assums`. -/
def cycleBlockFreshB (block : List Step) (assums : List Term) : Bool :=
  let cs := block.filterMap cycleStepConst
  decide (cs.length = block.length) && decide cs.Nodup &&
    block.all (cycleStepFreshB cs assums)

/-- Declarative counterpart of `cycleBlockFreshB`. -/
def CycleBlockFresh (block : List Step) (assums : List Term) : Prop :=
  let cs := block.filterMap cycleStepConst
  cs.length = block.length ∧ cs.Nodup ∧
    ∀ st ∈ block, ∃ s, cycleStepConst st = some s ∧ Unreserved s ∧
      (∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) ∧
      (∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) ∧
      cycleStepMonoB cs st = true

theorem cycleBlockFresh_of_check {block : List Step} {assums : List Term}
    (h : cycleBlockFreshB block assums = true) : CycleBlockFresh block assums := by
  simp only [cycleBlockFreshB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hnd⟩, hall⟩ := h
  refine ⟨hlen, hnd, fun st hst => ?_⟩
  have h1 := hall st hst
  unfold cycleStepFreshB at h1
  cases hs : cycleStepConst st with
  | none => simp [hs] at h1
  | some s =>
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
    obtain ⟨⟨⟨hu, hass⟩, hty⟩, hmono⟩ := h1
    exact ⟨s, rfl, hu, hass, hty, hmono⟩

/-- Declarative freshness for a semantic block where `enables` targets receive semantic meanings. -/
def SemBlockFresh (block : List Step) (assums : List Term) : Prop :=
  let cs := block.filterMap cycleStepConst
  cs.length = block.length ∧ cs.Nodup ∧
    ∀ st ∈ block, ∃ s, cycleStepConst st = some s ∧ Unreserved s ∧
      (∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) ∧
      (∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) ∧
      semStepMonoB cs st = true

theorem cycleStepMonoB_imp_sem {cs : List native_String} {st : Step}
    (h : cycleStepMonoB cs st = true) : semStepMonoB cs st = true := by
  cases st <;> simp_all [cycleStepMonoB, semStepMonoB]

theorem semBlockFresh_of_cycle {block : List Step} {assums : List Term}
    (h : CycleBlockFresh block assums) : SemBlockFresh block assums := by
  obtain ⟨hlen, hnd, hall⟩ := h
  refine ⟨hlen, hnd, fun st hst => ?_⟩
  obtain ⟨s, hc, hu, ha, hty, hm⟩ := hall st hst
  exact ⟨s, hc, hu, ha, hty, cycleStepMonoB_imp_sem hm⟩

private theorem typeof_or_bool {x y : SmtTerm}
    (h : __smtx_typeof (.or x y) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, native_Teq, native_ite] at h
  by_cases hx : __smtx_typeof x = SmtType.Bool
  · by_cases hy : __smtx_typeof y = SmtType.Bool
    · exact ⟨hx, hy⟩
    · simp [hx, hy] at h
  · simp [hx] at h

private theorem typeof_ite_bool {c x y : SmtTerm}
    (h : __smtx_typeof (.ite c x y) = SmtType.Bool) :
    __smtx_typeof c = SmtType.Bool ∧ __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, __smtx_typeof_ite, native_ite, native_Teq] at h
  cases hc : __smtx_typeof c <;> simp [hc] at h
  by_cases hxy : __smtx_typeof x = __smtx_typeof y
  · simp [hxy] at h
    exact ⟨rfl, hxy.trans h, h⟩
  · simp [hxy] at h

/-- Simultaneously assigns Boolean values `v` to constants `cs` in model `M`. -/
noncomputable def assignModel : (cs : List native_String) → (Fin cs.length → Bool) → SmtModel → SmtModel
  | [], _, M => M
  | s :: ss, v, M => setConst s .Bool (assignModel ss (fun i => v i.succ) M) (.Boolean (v 0))

theorem wf_assignModel : ∀ (cs : List native_String) (v : Fin cs.length → Bool) {M : SmtModel},
    model_wf M → model_wf (assignModel cs v M)
  | [], _, _, hwf => hwf
  | _ :: ss, v, _M, hwf => wf_setConst_bool (wf_assignModel ss (fun i => v i.succ) hwf) (v 0)

theorem eval_assignModel_fresh :
    ∀ (cs : List native_String) (v : Fin cs.length → Bool) (M : SmtModel) {t : SmtTerm},
      (∀ s ∈ cs, Unreserved s ∧ mentions s .Bool t = false) →
      __smtx_model_eval (assignModel cs v M) t = __smtx_model_eval M t
  | [], _, _, _, _ => rfl
  | s :: ss, v, M, t, h => by
    have hs := h s List.mem_cons_self
    rw [assignModel, eval_setConst hs.1 _ _ t hs.2]
    exact eval_assignModel_fresh ss (fun i => v i.succ) M fun s' hs' =>
      h s' (List.mem_cons_of_mem _ hs')

theorem satisfies_assignModel {cs : List native_String} {v : Fin cs.length → Bool}
    {M : SmtModel} {assums : List Term}
    (hfresh : ∀ s ∈ cs, Unreserved s ∧ ∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false)
    (hsat : Satisfies M assums) :
    Satisfies (assignModel cs v M) assums := by
  refine ⟨wf_assignModel cs v hsat.1, fun a ha => ?_⟩
  rw [eval_assignModel_fresh cs v M fun s hs => ⟨(hfresh s hs).1, (hfresh s hs).2 a ha⟩]
  exact hsat.2 a ha

theorem keeps_assignModel {Good : SmtModel → Prop} :
    ∀ (cs : List native_String) (v : Fin cs.length → Bool) {M : SmtModel},
      (∀ s ∈ cs, Keeps Good s .Bool) → Good M → Good (assignModel cs v M)
  | [], _, _, _, hM => hM
  | s :: ss, v, _M, hk, hM =>
    hk s List.mem_cons_self _ _ (keeps_assignModel ss (fun i => v i.succ)
      (fun s' hs' => hk s' (List.mem_cons_of_mem _ hs')) hM)

theorem only_assignModel {st0 : Step} {assums : List Term}
    (hsub : ∀ t ∈ st0.clauses, t ∈ assums) :
    ∀ (cs : List native_String) (v : Fin cs.length → Bool) {M : SmtModel},
      (∀ s ∈ cs, Unreserved s ∧ ∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) →
      st0.Only M → st0.Only (assignModel cs v M)
  | [], _, _, _, ho => ho
  | s :: ss, v, M, hfresh, ho => by
    have hs := hfresh s List.mem_cons_self
    exact Step.only_setConst hsub hs.1 hs.2 _ (only_assignModel hsub ss (fun i => v i.succ)
      (fun s' hs' => hfresh s' (List.mem_cons_of_mem _ hs')) ho)

theorem eval_assignModel_at :
    ∀ (cs : List native_String) (v : Fin cs.length → Bool) (M : SmtModel),
      cs.Nodup → ∀ i : Fin cs.length,
        __smtx_model_eval (assignModel cs v M) (.UConst cs[i] .Bool) = .Boolean (v i)
  | [], _, _, _, i => Fin.elim0 i
  | s :: ss, v, M, hnd, i => by
    rw [List.nodup_cons] at hnd
    refine Fin.cases ?_ ?_ i
    · simp [assignModel, eval_setConst_self]
    · intro j
      have hne : s ≠ ss[j] := fun heq => hnd.1 (heq ▸ List.getElem_mem j.isLt)
      -- Note: `__smtx_model_eval _ (.UConst c T)` is `native_model_lookup`, so distinct names evaluate directly.
      change __smtx_model_eval (setConst s .Bool (assignModel ss (fun k => v k.succ) M) (.Boolean (v 0)))
          (.UConst ss[j] .Bool) = .Boolean (v j.succ)
      simp only [__smtx_model_eval, native_model_lookup, setConst]
      have hk : ¬({ isVar := false, name := ss[j], ty := SmtType.Bool } = model_key s SmtType.Bool) := by
        simp only [model_key]
        intro h
        exact hne (congrArg SmtModelKey.name h).symm
      split
      · contradiction
      · simpa [__smtx_model_eval, native_model_lookup] using
          eval_assignModel_at ss (fun k => v k.succ) M hnd.2 j

private theorem eval_not_true_iff {M : SmtModel} {x : SmtTerm} (hxB : ∃ b, __smtx_model_eval M x = .Boolean b) :
    __smtx_model_eval M (.not x) = .Boolean true ↔ __smtx_model_eval M x = .Boolean false := by
  obtain ⟨b, hb⟩ := hxB
  cases b <;> simp [__smtx_model_eval, hb, __smtx_model_eval_not, SmtEval.native_not]

private theorem eval_and_true_iff {M : SmtModel} {x y : SmtTerm}
    (hxB : ∃ b, __smtx_model_eval M x = .Boolean b)
    (hyB : ∃ b, __smtx_model_eval M y = .Boolean b) :
    __smtx_model_eval M (.and x y) = .Boolean true ↔
      __smtx_model_eval M x = .Boolean true ∧ __smtx_model_eval M y = .Boolean true := by
  obtain ⟨bx, hbx⟩ := hxB
  obtain ⟨by0, hby⟩ := hyB
  cases bx <;> cases by0 <;> simp [__smtx_model_eval, hbx, hby, __smtx_model_eval_and, SmtEval.native_and]

private theorem eval_or_true_iff {M : SmtModel} {x y : SmtTerm}
    (hxB : ∃ b, __smtx_model_eval M x = .Boolean b)
    (hyB : ∃ b, __smtx_model_eval M y = .Boolean b) :
    __smtx_model_eval M (.or x y) = .Boolean true ↔
      __smtx_model_eval M x = .Boolean true ∨ __smtx_model_eval M y = .Boolean true := by
  obtain ⟨bx, hbx⟩ := hxB
  obtain ⟨by0, hby⟩ := hyB
  cases bx <;> cases by0 <;> simp [__smtx_model_eval, hbx, hby, __smtx_model_eval_or, SmtEval.native_or]

private theorem eval_imp_true_iff {M : SmtModel} {x y : SmtTerm}
    (hxB : ∃ b, __smtx_model_eval M x = .Boolean b)
    (hyB : ∃ b, __smtx_model_eval M y = .Boolean b) :
    __smtx_model_eval M (.imp x y) = .Boolean true ↔
      (__smtx_model_eval M x = .Boolean true → __smtx_model_eval M y = .Boolean true) := by
  obtain ⟨bx, hbx⟩ := hxB
  obtain ⟨by0, hby⟩ := hyB
  cases bx <;> cases by0 <;>
    simp [__smtx_model_eval, hbx, hby, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, SmtEval.native_not, SmtEval.native_or]

private theorem eval_noneInConsts {cs : List native_String} {u v : Fin cs.length → Bool}
    (hu : ∀ s ∈ cs, Unreserved s) {M : SmtModel} {t : SmtTerm} (hnone : noneInConsts cs t = true) :
    __smtx_model_eval (assignModel cs u M) t = __smtx_model_eval (assignModel cs v M) t := by
  simp only [noneInConsts, List.all_eq_true, Bool.not_eq_true'] at hnone
  rw [eval_assignModel_fresh cs u M fun s hs => ⟨hu s hs, hnone s hs⟩]
  rw [eval_assignModel_fresh cs v M fun s hs => ⟨hu s hs, hnone s hs⟩]

set_option linter.internalConstructors false in
/-- Soundness of `posInConsts` and `negInConsts`: positive terms evaluate monotonically in
`assignModel cs u M`, and negative terms evaluate antimonotonically. -/
theorem assignModel_mono_eval (hty : LogosTyping) {cs : List native_String}
    (hu : ∀ s ∈ cs, Unreserved s) (hnd : cs.Nodup)
    {M : SmtModel} (hwf : model_wf M) {u v : Fin cs.length → Bool} (huv : stateLe u v)
    (t : SmtTerm) (hbool : __smtx_typeof t = SmtType.Bool) :
      (posInConsts cs t = true →
        __smtx_model_eval (assignModel cs u M) t = SmtValue.Boolean true →
        __smtx_model_eval (assignModel cs v M) t = SmtValue.Boolean true) ∧
      (negInConsts cs t = true →
        __smtx_model_eval (assignModel cs v M) t = SmtValue.Boolean true →
        __smtx_model_eval (assignModel cs u M) t = SmtValue.Boolean true) := by
  cases t with
  | UConst s T =>
    constructor
    · intro _ htru
      by_cases hTB : T = .Bool
      · subst hTB
        by_cases hmem : s ∈ cs
        · obtain ⟨i, hi, hcs⟩ := List.mem_iff_getElem.mp hmem
          let idx : Fin cs.length := ⟨i, hi⟩
          have hi' : cs[idx] = s := hcs
          rw [← hi', eval_assignModel_at cs u M hnd idx] at htru
          rw [← hi', eval_assignModel_at cs v M hnd idx]
          simp only [SmtValue.Boolean.injEq] at htru
          exact congrArg SmtValue.Boolean (huv idx htru)
        · have hf : ∀ s' ∈ cs, Unreserved s' ∧ mentions s' .Bool (.UConst s .Bool) = false := by
            intro s' hs'
            refine ⟨hu s' hs', ?_⟩
            have hne : s ≠ s' := fun heq => hmem (heq ▸ hs')
            simp [mentions, hne]
          rw [eval_assignModel_fresh cs u M hf] at htru
          rw [eval_assignModel_fresh cs v M hf]
          exact htru
      · have hf : ∀ s' ∈ cs, Unreserved s' ∧ mentions s' .Bool (.UConst s T) = false := by
          intro s' hs'
          refine ⟨hu s' hs', ?_⟩
          simp [mentions, hTB]
        rw [eval_assignModel_fresh cs u M hf] at htru
        rw [eval_assignModel_fresh cs v M hf]
        exact htru
    · intro hneg htru
      rw [← eval_noneInConsts hu hneg]
      exact htru
  | not x =>
    have hx := typeof_not_bool' hbool
    have ih := assignModel_mono_eval hty hu hnd hwf huv x hx
    have hwU := wf_assignModel cs u hwf
    have hwV := wf_assignModel cs v hwf
    have hbx := eval_bool hty hwU hx
    have hbv := eval_bool hty hwV hx
    constructor
    · intro hpos htru
      simp only [posInConsts] at hpos
      rw [eval_not_true_iff hbx] at htru
      rw [eval_not_true_iff hbv]
      obtain ⟨b, hb⟩ := hbv
      cases b
      · exact hb
      · have hcon := ih.2 hpos hb
        rw [htru] at hcon
        cases hcon
    · intro hneg htru
      simp only [negInConsts] at hneg
      rw [eval_not_true_iff hbv] at htru
      rw [eval_not_true_iff hbx]
      obtain ⟨b, hb⟩ := hbx
      cases b
      · exact hb
      · have hcon := ih.1 hneg hb
        rw [htru] at hcon
        cases hcon
  | and x y =>
    obtain ⟨hx, hy⟩ := typeof_and_bool hbool
    have ihx := assignModel_mono_eval hty hu hnd hwf huv x hx
    have ihy := assignModel_mono_eval hty hu hnd hwf huv y hy
    have hwU := wf_assignModel cs u hwf
    have hwV := wf_assignModel cs v hwf
    have hbu := eval_and_true_iff (eval_bool hty hwU hx) (eval_bool hty hwU hy)
    have hbv := eval_and_true_iff (eval_bool hty hwV hx) (eval_bool hty hwV hy)
    constructor
    · intro hpos htru
      simp only [posInConsts, Bool.and_eq_true] at hpos
      have ⟨hxt, hyt⟩ := hbu.mp htru
      exact hbv.mpr ⟨ihx.1 hpos.1 hxt, ihy.1 hpos.2 hyt⟩
    · intro hneg htru
      simp only [negInConsts, Bool.and_eq_true] at hneg
      have ⟨hxt, hyt⟩ := hbv.mp htru
      exact hbu.mpr ⟨ihx.2 hneg.1 hxt, ihy.2 hneg.2 hyt⟩
  | or x y =>
    obtain ⟨hx, hy⟩ := typeof_or_bool hbool
    have ihx := assignModel_mono_eval hty hu hnd hwf huv x hx
    have ihy := assignModel_mono_eval hty hu hnd hwf huv y hy
    have hwU := wf_assignModel cs u hwf
    have hwV := wf_assignModel cs v hwf
    have hbu := eval_or_true_iff (eval_bool hty hwU hx) (eval_bool hty hwU hy)
    have hbv := eval_or_true_iff (eval_bool hty hwV hx) (eval_bool hty hwV hy)
    constructor
    · intro hpos htru
      simp only [posInConsts, Bool.and_eq_true] at hpos
      rcases hbu.mp htru with hxt | hyt
      · exact hbv.mpr (.inl (ihx.1 hpos.1 hxt))
      · exact hbv.mpr (.inr (ihy.1 hpos.2 hyt))
    · intro hneg htru
      simp only [negInConsts, Bool.and_eq_true] at hneg
      rcases hbv.mp htru with hxt | hyt
      · exact hbu.mpr (.inl (ihx.2 hneg.1 hxt))
      · exact hbu.mpr (.inr (ihy.2 hneg.2 hyt))
  | imp x y =>
    obtain ⟨hx, hy⟩ := typeof_imp_bool hbool
    have ihx := assignModel_mono_eval hty hu hnd hwf huv x hx
    have ihy := assignModel_mono_eval hty hu hnd hwf huv y hy
    have hwU := wf_assignModel cs u hwf
    have hwV := wf_assignModel cs v hwf
    have hbu := eval_imp_true_iff (eval_bool hty hwU hx) (eval_bool hty hwU hy)
    have hbv := eval_imp_true_iff (eval_bool hty hwV hx) (eval_bool hty hwV hy)
    constructor
    · intro hpos htru
      simp only [posInConsts, Bool.and_eq_true] at hpos
      refine hbv.mpr fun hxv => ihy.1 hpos.2 (hbu.mp htru (ihx.2 hpos.1 hxv))
    · intro hneg htru
      simp only [negInConsts, Bool.and_eq_true] at hneg
      refine hbu.mpr fun hxu => ihy.2 hneg.2 (hbv.mp htru (ihx.1 hneg.1 hxu))
  | ite c x y =>
    obtain ⟨hc, hx, hy⟩ := typeof_ite_bool hbool
    have ihx := assignModel_mono_eval hty hu hnd hwf huv x hx
    have ihy := assignModel_mono_eval hty hu hnd hwf huv y hy
    have hwU := wf_assignModel cs u hwf
    obtain ⟨bc, hbc⟩ := eval_bool hty hwU hc
    constructor
    · intro hpos htru
      simp only [posInConsts, Bool.and_eq_true] at hpos
      have hcv : __smtx_model_eval (assignModel cs v M) c = .Boolean bc :=
        (eval_noneInConsts (v := v) hu hpos.1.1).symm.trans hbc
      cases bc
      · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
        exact ihy.1 hpos.2 htru
      · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
        exact ihx.1 hpos.1.2 htru
    · intro hneg htru
      simp only [negInConsts, Bool.and_eq_true] at hneg
      have hcv : __smtx_model_eval (assignModel cs v M) c = .Boolean bc :=
        (eval_noneInConsts (v := v) hu hneg.1.1).symm.trans hbc
      cases bc
      · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
        exact ihy.2 hneg.2 htru
      · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
        exact ihx.2 hneg.1.2 htru
  | _ =>
    constructor
    · intro hpos htru
      change noneInConsts cs _ = true at hpos
      rw [← eval_noneInConsts (u := u) (v := v) hu hpos]
      exact htru
    · intro hneg htru
      change noneInConsts cs _ = true at hneg
      rw [eval_noneInConsts (u := u) (v := v) hu hneg]
      exact htru
termination_by sizeOf t

private noncomputable def evalTruth (M : SmtModel) (t : SmtTerm) : Bool :=
  match __smtx_model_eval M t with
  | .Boolean true => true
  | _ => false

private theorem evalTruth_eq_true_iff {M : SmtModel} {t : SmtTerm} :
    evalTruth M t = true ↔ __smtx_model_eval M t = SmtValue.Boolean true := by
  unfold evalTruth
  cases __smtx_model_eval M t with
  | Boolean b => cases b <;> simp
  | _ => simp

private theorem evalTruth_eq_false_iff (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {t : SmtTerm} (ht : __smtx_typeof t = SmtType.Bool) :
    evalTruth M t = false ↔ __smtx_model_eval M t = SmtValue.Boolean false := by
  obtain ⟨b, hb⟩ := eval_bool hty hwf ht
  cases b <;> simp [evalTruth, hb]

private noncomputable def blockStepEval (M : SmtModel) (cs : List native_String)
    (st : Step) (v : Fin cs.length → Bool) : Bool :=
  let M' := assignModel cs v M
  match st with
  | .define _ rhs => evalTruth M' (__eo_to_smt rhs)
  | .defineGuarded _ g rhs =>
    if evalTruth M' (__eo_to_smt g) then evalTruth M' (__eo_to_smt rhs) else true
  | .enables _ bs => bs.any fun b => evalTruth M' (__eo_to_smt b)
  | _ => false

private noncomputable def semStepEval (M : SmtModel) (means : Term → SmtModel → Prop)
    [DecidablePred (fun c => means c M)] (cs : List native_String)
    (st : Step) (v : Fin cs.length → Bool) : Bool :=
  let M' := assignModel cs v M
  match st with
  | .define _ rhs => evalTruth M' (__eo_to_smt rhs)
  | .defineGuarded _ g rhs =>
    if evalTruth M' (__eo_to_smt g) then evalTruth M' (__eo_to_smt rhs) else true
  | .enables c _ => decide (means c M)
  | _ => false

private theorem block_const_mem {block : List Step}
    (hlen : (block.filterMap cycleStepConst).length = block.length) :
    ∀ {i : Nat} (hi : i < block.length),
      ∃ s, cycleStepConst block[i] = some s ∧
        ∀ (hi' : i < (block.filterMap cycleStepConst).length),
          (block.filterMap cycleStepConst)[i]'hi' = s := by
  induction block with
  | nil => intro i hi; cases hi
  | cons st sts ih =>
    intro i hi
    cases hsc : cycleStepConst st with
    | none =>
      have hle : ((st :: sts).filterMap cycleStepConst).length ≤ sts.length := by
        simp only [List.filterMap_cons, hsc]
        exact List.length_filterMap_le _ _
      simp only [List.length_cons] at hlen
      omega
    | some s =>
      have hlen' : (sts.filterMap cycleStepConst).length = sts.length := by
        simp only [List.filterMap_cons, hsc, List.length_cons] at hlen
        omega
      cases i with
      | zero => exact ⟨s, hsc, fun _ => by simp [hsc]⟩
      | succ j =>
        obtain ⟨s', hs', he⟩ := ih hlen' (Nat.lt_of_succ_lt_succ hi)
        exact ⟨s', hs', fun hi' => by
          simp only [List.filterMap_cons, hsc, List.getElem_cons_succ]
          exact he _⟩

private theorem step_const_eq_of_cycleStepConst {st : Step} {s : native_String}
    (h : cycleStepConst st = some s) : __eo_to_smt st.const = .UConst s .Bool := by
  cases st with
  | define _ _ | defineGuarded _ _ _ | enables _ _ =>
    simp only [cycleStepConst, Step.const] at h ⊢
    split at h <;> cases h
    assumption
  | _ => simp [cycleStepConst] at h

private theorem cycle_typeof_define {c rhs : Term} {s : native_String}
    (hsc : cycleStepConst (.define c rhs) = some s)
    (hty : ∀ cl ∈ (Step.define c rhs).clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) :
    __smtx_typeof (__eo_to_smt rhs) = .Bool := by
  have hc := step_const_eq_of_cycleStepConst hsc
  simp only [Step.const] at hc
  have hcl := hty (Extend.mkEq c rhs) (by simp [Step.clauses])
  rw [eo_to_smt_mkEq, hc] at hcl
  have ⟨hr, hne⟩ := typeof_eq_bool hcl
  rw [typeof_uconst hne] at hr
  exact hr

private theorem cycle_typeof_defineGuarded {c g rhs : Term} {s : native_String}
    (hsc : cycleStepConst (.defineGuarded c g rhs) = some s)
    (hty : ∀ cl ∈ (Step.defineGuarded c g rhs).clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) :
    __smtx_typeof (__eo_to_smt g) = .Bool ∧ __smtx_typeof (__eo_to_smt rhs) = .Bool := by
  have hc := step_const_eq_of_cycleStepConst hsc
  simp only [Step.const] at hc
  have hcl := hty (Extend.mkImp g (Extend.mkEq c rhs)) (by simp [Step.clauses])
  rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc] at hcl
  obtain ⟨hg, heq⟩ := typeof_imp_bool hcl
  have ⟨hr, hne⟩ := typeof_eq_bool heq
  rw [typeof_uconst hne] at hr
  exact ⟨hg, hr⟩

private theorem cycle_typeof_enables {c : Term} {bs : List Term} {s : native_String}
    (_hsc : cycleStepConst (.enables c bs) = some s)
    (hty : ∀ cl ∈ (Step.enables c bs).clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) :
    ∀ b ∈ bs, __smtx_typeof (__eo_to_smt b) = .Bool := by
  intro b hb
  have hcl := hty (Extend.mkImp b c) (by simp [Step.clauses, List.mem_map]; exact ⟨b, hb, rfl⟩)
  rw [eo_to_smt_mkImp] at hcl
  exact (typeof_imp_bool hcl).1

private theorem block_filterMap_unreserved {block : List Step} {assums : List Term}
    (hall : ∀ st ∈ block, ∃ s, cycleStepConst st = some s ∧ Unreserved s ∧
      (∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) ∧
      (∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) ∧
      semStepMonoB (block.filterMap cycleStepConst) st = true) :
    ∀ s ∈ block.filterMap cycleStepConst,
      Unreserved s ∧ ∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false := by
  intro s hs
  obtain ⟨st, hst, hsc⟩ := List.mem_filterMap.mp hs
  obtain ⟨s', hsc', hu, ha, _, _⟩ := hall st hst
  rw [hsc'] at hsc
  cases hsc
  exact ⟨hu, ha⟩

private theorem block_step_idx {block : List Step}
    (hlen : (block.filterMap cycleStepConst).length = block.length)
    {st : Step} (hst : st ∈ block) :
    ∃ i : Fin (block.filterMap cycleStepConst).length, block[i.1]'(hlen ▸ i.isLt) = st := by
  obtain ⟨k, hk, hbk⟩ := List.mem_iff_getElem.mp hst
  exact ⟨⟨k, hlen.symm ▸ hk⟩, hbk⟩

/-- Simultaneous model extension for a finite `CycleBlock`: assigning the least fixed point
`lfp F` yields a model `M'` satisfying `assums ++ block.flatMap Step.clauses`, `Step.Only` on all
steps of `block`, preserving `Good`, `Only` on prior steps, and values of terms avoiding `block`'s
constants. -/
theorem extend_sat_cycleBlock (hty : LogosTyping) {Good : SmtModel → Prop}
    {block : List Step} {assums : List Term}
    (hfresh : CycleBlockFresh block assums)
    (hkeep : ∀ st ∈ block, KeepsConst Good st.const)
    {M : SmtModel} (hgood : Good M) (hsat : Satisfies M assums) :
    ∃ M', Good M' ∧ Satisfies M' (assums ++ block.flatMap Step.clauses) ∧
      (∀ st ∈ block, st.Only M') ∧
      (∀ st0 : Step, (∀ t ∈ st0.clauses, t ∈ assums) → st0.Only M → st0.Only M') ∧
      (∀ t : SmtTerm, (∀ s ∈ block.filterMap cycleStepConst, mentions s .Bool t = false) →
        __smtx_model_eval M' t = __smtx_model_eval M t) := by
  obtain ⟨hlen, hnd, hall⟩ := hfresh
  let cs := block.filterMap cycleStepConst
  have hcsU := block_filterMap_unreserved (fun st hst =>
    let ⟨s, h1, h2, h3, h4, h5⟩ := hall st hst
    ⟨s, h1, h2, h3, h4, cycleStepMonoB_imp_sem h5⟩)
  let F : (Fin cs.length → Bool) → (Fin cs.length → Bool) := fun v i =>
    blockStepEval M cs (block[i.1]'(hlen ▸ i.isLt)) v
  have hmono : MonotoneFn F := by
    intro u v huv i
    simp only [F]
    have hmem : block[i.1]'(hlen ▸ i.isLt) ∈ block := List.getElem_mem _
    obtain ⟨s, hsc, _, _, hclTy, hstMono⟩ := hall _ hmem
    cases hst : block[i.1]'(hlen ▸ i.isLt) <;> simp only [hst] at hsc hclTy hstMono
    case define c rhs =>
      have htyStep := cycle_typeof_define hsc hclTy
      simp only [blockStepEval, evalTruth_eq_true_iff]
      exact (assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _ htyStep).1
        hstMono
    case defineGuarded c g rhs =>
      have htyStep := cycle_typeof_defineGuarded hsc hclTy
      simp only [cycleStepMonoB, Bool.and_eq_true] at hstMono
      simp only [blockStepEval]
      intro hres
      by_cases hgV : evalTruth (assignModel cs v M) (__eo_to_smt g) = true
      · simp only [hgV, ↓reduceIte, evalTruth_eq_true_iff]
        rw [evalTruth_eq_true_iff] at hgV
        have hgU : evalTruth (assignModel cs u M) (__eo_to_smt g) = true :=
          evalTruth_eq_true_iff.mpr
            ((assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _
              htyStep.1).2 hstMono.1 hgV)
        simp only [hgU, ↓reduceIte, evalTruth_eq_true_iff] at hres
        exact (assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _
          htyStep.2).1 hstMono.2 hres
      · simp only [hgV, Bool.false_eq_true, ↓reduceIte]
    case enables c bs =>
      have htyStep := cycle_typeof_enables hsc hclTy
      simp only [cycleStepMonoB, List.all_eq_true] at hstMono
      simp only [blockStepEval, List.any_eq_true, evalTruth_eq_true_iff]
      intro ⟨b, hb, hbu⟩
      exact ⟨b, hb, (assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _
        (htyStep b hb)).1 (hstMono b hb) hbu⟩
    all_goals simp [cycleStepMonoB] at hstMono
  let vStar := lfp F
  have hfix : F vStar = vStar := lfp_is_fixpoint hmono
  let M' := assignModel cs vStar M
  have hw' : model_wf M' := wf_assignModel cs vStar hsat.1
  have hgood' : Good M' := by
    refine keeps_assignModel cs vStar ?_ hgood
    intro s hs
    obtain ⟨st, hst, hsc⟩ := List.mem_filterMap.mp hs
    obtain ⟨s', hsc', _, _, _, _⟩ := hall st hst
    rw [hsc'] at hsc
    cases hsc
    exact fun M0 v0 hM0 => hkeep st hst s .Bool (step_const_eq_of_cycleStepConst hsc') M0 v0 hM0
  have hsatA : Satisfies M' assums := satisfies_assignModel hcsU hsat
  have hstepSem : ∀ st ∈ block,
      (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
      st.Only M' := by
    intro st hst
    obtain ⟨i, rfl⟩ := block_step_idx hlen hst
    have hiLen : i.1 < block.length := hlen ▸ i.isLt
    obtain ⟨s, hsc, hcsi⟩ := block_const_mem hlen hiLen
    have hc := step_const_eq_of_cycleStepConst hsc
    have hval : __smtx_model_eval M' (__eo_to_smt (block[i.1]'hiLen).const) =
        .Boolean (vStar i) := by
      rw [hc]
      have hcsi' : cs[i.1]'i.isLt = s := hcsi i.isLt
      simpa [M', hcsi'] using eval_assignModel_at cs vStar M hnd i
    have hvi : F vStar i = vStar i := congrFun hfix i
    obtain ⟨_, _, _, _, hclTy, _⟩ := hall _ hst
    cases hbt : block[i.1]'hiLen <;> simp only [hbt, Step.const] at hc hval hsc hclTy
    case define c rhs =>
      have htyStep := cycle_typeof_define hsc hclTy
      have heqB : evalTruth M' (__eo_to_smt rhs) = vStar i := by
        simpa [F, blockStepEval, hbt, M'] using hvi
      have hcb : __smtx_model_eval M' (__eo_to_smt c) = .Boolean (vStar i) ∧
          __smtx_model_eval M' (__eo_to_smt rhs) = .Boolean (vStar i) := by
        cases hvs : vStar i
        · have hf := (evalTruth_eq_false_iff hty hw' htyStep).mp (heqB.trans hvs)
          exact ⟨hval.trans (congrArg SmtValue.Boolean hvs), hf⟩
        · have ht := evalTruth_eq_true_iff.mp (heqB.trans hvs)
          exact ⟨hval.trans (congrArg SmtValue.Boolean hvs), ht⟩
      refine ⟨fun cl hcl => ?_, trivial⟩
      simp only [Step.clauses, List.mem_singleton] at hcl
      subst hcl
      rw [eo_to_smt_mkEq]
      cases hvs : vStar i <;>
        simp only [__smtx_model_eval, hcb.1, hcb.2, hvs, __smtx_model_eval_eq, native_veq] <;> rfl
    case defineGuarded c g rhs =>
      have htyStep := cycle_typeof_defineGuarded hsc hclTy
      have heqG : (if evalTruth M' (__eo_to_smt g) then evalTruth M' (__eo_to_smt rhs) else true) =
          vStar i := by
        simpa [F, blockStepEval, hbt, M'] using hvi
      refine ⟨fun cl hcl => ?_, ?_⟩
      · simp only [Step.clauses, List.mem_singleton] at hcl
        subst hcl
        rw [eo_to_smt_mkImp, eo_to_smt_mkEq]
        cases hg : evalTruth M' (__eo_to_smt g)
        · have hgF := (evalTruth_eq_false_iff hty hw' htyStep.1).mp hg
          simp only [__smtx_model_eval, hgF]
          obtain ⟨br, hbr⟩ := eval_eq_bool' (__smtx_model_eval M' (__eo_to_smt c))
            (__smtx_model_eval M' (__eo_to_smt rhs))
          rw [hbr]
          cases br <;> rfl
        · have hgT := evalTruth_eq_true_iff.mp hg
          have heqR : evalTruth M' (__eo_to_smt rhs) = vStar i := by
            simpa [hg] using heqG
          have hcb : __smtx_model_eval M' (__eo_to_smt c) = .Boolean (vStar i) ∧
              __smtx_model_eval M' (__eo_to_smt rhs) = .Boolean (vStar i) := by
            cases hvs : vStar i
            · exact ⟨hval.trans (congrArg SmtValue.Boolean hvs),
                (evalTruth_eq_false_iff hty hw' htyStep.2).mp (heqR.trans hvs)⟩
            · exact ⟨hval.trans (congrArg SmtValue.Boolean hvs),
                evalTruth_eq_true_iff.mp (heqR.trans hvs)⟩
          cases hvs : vStar i <;>
            simp only [__smtx_model_eval, hgT, hcb.1, hcb.2, hvs, __smtx_model_eval_eq, native_veq] <;> rfl
      · intro _ hgf
        have hgF : evalTruth M' (__eo_to_smt g) = false :=
          (evalTruth_eq_false_iff hty hw' htyStep.1).mpr hgf
        have hvt : vStar i = true := by
          simpa [hgF] using heqG.symm
        rw [hval, hvt]
    case enables c bs =>
      have htyStep := cycle_typeof_enables hsc hclTy
      have heqE : bs.any (fun b => evalTruth M' (__eo_to_smt b)) = vStar i := by
        simpa [F, blockStepEval, hbt, M'] using hvi
      refine ⟨fun cl hcl => ?_, fun _ hcv => ?_⟩
      · simp only [Step.clauses, List.mem_map] at hcl
        obtain ⟨b, hb, rfl⟩ := hcl
        rw [eo_to_smt_mkImp]
        obtain ⟨bc, hbc⟩ := eval_bool hty hw' (htyStep b hb)
        by_cases hbt0 : bc = true
        · subst hbt0
          have hvt : vStar i = true := by
            rw [← heqE, List.any_eq_true]
            exact ⟨b, hb, evalTruth_eq_true_iff.mpr hbc⟩
          simp only [__smtx_model_eval, hbc, hval, hvt]
          rfl
        · have hbf : bc = false := by cases bc <;> simp_all
          subst hbf
          rw [__smtx_model_eval, hbc, hval]
          cases vStar i <;> rfl
      · have hany : bs.any (fun b => evalTruth M' (__eo_to_smt b)) = true := by
          rw [heqE]
          rw [hval] at hcv
          cases hvs : vStar i <;> simp_all
        obtain ⟨b, hb, hbt0⟩ := List.any_eq_true.mp hany
        exact ⟨b, hb, evalTruth_eq_true_iff.mp hbt0⟩
    all_goals simp [cycleStepConst] at hsc
  refine ⟨M', hgood', ⟨hw', fun t ht => ?_⟩, fun st hst => (hstepSem st hst).2,
    fun st0 hsub ho => only_assignModel hsub cs vStar hcsU ho,
    fun t ht => eval_assignModel_fresh cs vStar M fun s hs => ⟨(hcsU s hs).1, ht s hs⟩⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact hsatA.2 t ht
  · obtain ⟨st, hst, hcl⟩ := List.mem_flatMap.mp ht
    exact (hstepSem st hst).1 t hcl

/-- Simultaneous semantic model extension: assigns semantic truth values `means c M` to all
`enables c bs` targets in `block` alongside the least fixed point of all `define` /
`defineGuarded` definitions in `block`. -/
theorem extend_sat_semBlock (hty : LogosTyping) {Good : SmtModel → Prop}
    {means : Term → SmtModel → Prop} {block : List Step} {assums : List Term}
    (hfresh : SemBlockFresh block assums)
    (hkeep : ∀ st ∈ block, KeepsConst Good st.const)
    (hmk : ∀ c bs, Step.enables c bs ∈ block → MeansKeeps means c assums)
    (hbl : ∀ M', Good M' → Satisfies M' assums →
      (∀ st ∈ block, match st with
        | .enables _ _ => SemOnly means st M'
        | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
          st.Only M') →
      ∀ c bs, Step.enables c bs ∈ block → ∀ b ∈ bs,
        __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true → means c M')
    {M : SmtModel} (hgood : Good M) (hsat : Satisfies M assums) :
    ∃ M', Good M' ∧ Satisfies M' (assums ++ block.flatMap Step.clauses) ∧
      (∀ st ∈ block, SemOnly means st M') ∧
      (∀ st0 : Step, (∀ t ∈ st0.clauses, t ∈ assums) → st0.Only M → st0.Only M') := by
  classical
  obtain ⟨hlen, hnd, hall⟩ := hfresh
  let cs := block.filterMap cycleStepConst
  have hcsU := block_filterMap_unreserved hall
  let F : (Fin cs.length → Bool) → (Fin cs.length → Bool) := fun v i =>
    semStepEval M means cs (block[i.1]'(hlen ▸ i.isLt)) v
  have hmono : MonotoneFn F := by
    intro u v huv i
    simp only [F]
    have hmem : block[i.1]'(hlen ▸ i.isLt) ∈ block := List.getElem_mem _
    obtain ⟨s, hsc, _, _, hclTy, hstMono⟩ := hall _ hmem
    cases hst : block[i.1]'(hlen ▸ i.isLt) <;> simp only [hst] at hsc hclTy hstMono
    case define c rhs =>
      have htyStep := cycle_typeof_define hsc hclTy
      simp only [semStepEval, evalTruth_eq_true_iff]
      exact (assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _ htyStep).1
        hstMono
    case defineGuarded c g rhs =>
      have htyStep := cycle_typeof_defineGuarded hsc hclTy
      simp only [semStepMonoB, Bool.and_eq_true] at hstMono
      simp only [semStepEval]
      intro hres
      by_cases hgV : evalTruth (assignModel cs v M) (__eo_to_smt g) = true
      · simp only [hgV, ↓reduceIte, evalTruth_eq_true_iff]
        rw [evalTruth_eq_true_iff] at hgV
        have hgU : evalTruth (assignModel cs u M) (__eo_to_smt g) = true :=
          evalTruth_eq_true_iff.mpr
            ((assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _
              htyStep.1).2 hstMono.1 hgV)
        simp only [hgU, ↓reduceIte, evalTruth_eq_true_iff] at hres
        exact (assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _
          htyStep.2).1 hstMono.2 hres
      · simp only [hgV, Bool.false_eq_true, ↓reduceIte]
    case enables c bs =>
      simp only [semStepEval]
      exact id
    all_goals simp [semStepMonoB] at hstMono
  let vStar := lfp F
  have hfix : F vStar = vStar := lfp_is_fixpoint hmono
  let M' := assignModel cs vStar M
  have hw' : model_wf M' := wf_assignModel cs vStar hsat.1
  have hgood' : Good M' := by
    refine keeps_assignModel cs vStar ?_ hgood
    intro s hs
    obtain ⟨st, hst, hsc⟩ := List.mem_filterMap.mp hs
    obtain ⟨s', hsc', _, _, _, _⟩ := hall st hst
    rw [hsc'] at hsc
    cases hsc
    exact fun M0 v0 hM0 => hkeep st hst s .Bool (step_const_eq_of_cycleStepConst hsc') M0 v0 hM0
  have hsatA : Satisfies M' assums := satisfies_assignModel hcsU hsat
  have hmeans_invar : ∀ (c : Term) (bs : List Term), Step.enables c bs ∈ block →
      (means c M' ↔ means c M) := by
    intro c bs hmem
    have hmkC := hmk c bs hmem
    suffices h : ∀ (cs' : List native_String) (v : Fin cs'.length → Bool) (M0 : SmtModel),
        (∀ s ∈ cs', Unreserved s ∧ ∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) →
        (means c (assignModel cs' v M0) ↔ means c M0) from h cs vStar M hcsU
    intro cs'
    induction cs' with
    | nil => intro _ _ _; exact Iff.rfl
    | cons s ss ih =>
      intro v M0 hf
      have hs := hf s List.mem_cons_self
      rw [assignModel, hmkC _ s .Bool (.Boolean (v 0)) hs.1 hs.2]
      exact ih (fun j => v j.succ) M0 fun s' hs' => hf s' (List.mem_cons_of_mem _ hs')
  have hPre : ∀ st ∈ block, match st with
      | .enables _ _ => SemOnly means st M'
      | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
        st.Only M' := by
    intro st hst
    obtain ⟨i, rfl⟩ := block_step_idx hlen hst
    have hiLen : i.1 < block.length := hlen ▸ i.isLt
    obtain ⟨s, hsc, hcsi⟩ := block_const_mem hlen hiLen
    have hc := step_const_eq_of_cycleStepConst hsc
    have hval : __smtx_model_eval M' (__eo_to_smt (block[i.1]'hiLen).const) =
        .Boolean (vStar i) := by
      rw [hc]
      have hcsi' : cs[i.1]'i.isLt = s := hcsi i.isLt
      simpa [M', hcsi'] using eval_assignModel_at cs vStar M hnd i
    have hvi : F vStar i = vStar i := congrFun hfix i
    obtain ⟨_, _, _, _, hclTy, _⟩ := hall _ hst
    cases hbt : block[i.1]'hiLen <;> simp only [hbt, Step.const] at hc hval hsc hclTy
    case define c rhs =>
      have htyStep := cycle_typeof_define hsc hclTy
      have heqB : evalTruth M' (__eo_to_smt rhs) = vStar i := by
        simpa [F, semStepEval, hbt, M'] using hvi
      have hcb : __smtx_model_eval M' (__eo_to_smt c) = .Boolean (vStar i) ∧
          __smtx_model_eval M' (__eo_to_smt rhs) = .Boolean (vStar i) := by
        cases hvs : vStar i
        · exact ⟨hval.trans (congrArg SmtValue.Boolean hvs),
            (evalTruth_eq_false_iff hty hw' htyStep).mp (heqB.trans hvs)⟩
        · exact ⟨hval.trans (congrArg SmtValue.Boolean hvs),
            evalTruth_eq_true_iff.mp (heqB.trans hvs)⟩
      refine ⟨fun cl hcl => ?_, trivial⟩
      simp only [Step.clauses, List.mem_singleton] at hcl
      subst hcl
      rw [eo_to_smt_mkEq]
      cases hvs : vStar i <;>
        simp only [__smtx_model_eval, hcb.1, hcb.2, hvs, __smtx_model_eval_eq, native_veq] <;> rfl
    case defineGuarded c g rhs =>
      have htyStep := cycle_typeof_defineGuarded hsc hclTy
      have heqG : (if evalTruth M' (__eo_to_smt g) then evalTruth M' (__eo_to_smt rhs) else true) =
          vStar i := by
        simpa [F, semStepEval, hbt, M'] using hvi
      refine ⟨fun cl hcl => ?_, ?_⟩
      · simp only [Step.clauses, List.mem_singleton] at hcl
        subst hcl
        rw [eo_to_smt_mkImp, eo_to_smt_mkEq]
        cases hg : evalTruth M' (__eo_to_smt g)
        · have hgF := (evalTruth_eq_false_iff hty hw' htyStep.1).mp hg
          simp only [__smtx_model_eval, hgF]
          obtain ⟨br, hbr⟩ := eval_eq_bool' (__smtx_model_eval M' (__eo_to_smt c))
            (__smtx_model_eval M' (__eo_to_smt rhs))
          rw [hbr]
          cases br <;> rfl
        · have hgT := evalTruth_eq_true_iff.mp hg
          have heqR : evalTruth M' (__eo_to_smt rhs) = vStar i := by simpa [hg] using heqG
          have hcb : __smtx_model_eval M' (__eo_to_smt c) = .Boolean (vStar i) ∧
              __smtx_model_eval M' (__eo_to_smt rhs) = .Boolean (vStar i) := by
            cases hvs : vStar i
            · exact ⟨hval.trans (congrArg SmtValue.Boolean hvs),
                (evalTruth_eq_false_iff hty hw' htyStep.2).mp (heqR.trans hvs)⟩
            · exact ⟨hval.trans (congrArg SmtValue.Boolean hvs),
                evalTruth_eq_true_iff.mp (heqR.trans hvs)⟩
          cases hvs : vStar i <;>
            simp only [__smtx_model_eval, hgT, hcb.1, hcb.2, hvs, __smtx_model_eval_eq, native_veq] <;> rfl
      · intro _ hgf
        have hgF : evalTruth M' (__eo_to_smt g) = false :=
          (evalTruth_eq_false_iff hty hw' htyStep.1).mpr hgf
        have hvt : vStar i = true := by simpa [hgF] using heqG.symm
        rw [hval, hvt]
    case enables c bs =>
      have heqD : decide (means c M) = vStar i := by
        simpa [F, semStepEval, hbt, M'] using hvi
      have hst' : Step.enables c bs ∈ block := hbt ▸ hst
      simp only [SemOnly, hval, ← heqD, SmtValue.Boolean.injEq, decide_eq_true_eq]
      exact (hmeans_invar c bs hst').symm
    all_goals simp [cycleStepConst] at hsc
  have hclEnab : ∀ c bs, Step.enables c bs ∈ block → ∀ cl ∈ (Step.enables c bs).clauses,
      __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true := by
    intro c bs hst cl hcl
    simp only [Step.clauses, List.mem_map] at hcl
    obtain ⟨b, hb, rfl⟩ := hcl
    obtain ⟨s, hsc, _, _, hclTy, _⟩ := hall _ hst
    have himpBool : __smtx_typeof (__eo_to_smt (Extend.mkImp b c)) = SmtType.Bool :=
      hclTy (Extend.mkImp b c) (by simp only [Step.clauses, List.mem_map]; exact ⟨b, hb, rfl⟩)
    have hsem := hPre _ hst
    simp only [SemOnly] at hsem
    exact enables_fact_of_means hty hw' himpBool hsem
      (fun hbv => hbl M' hgood' hsatA hPre c bs hst b hb hbv)
  refine ⟨M', hgood', ⟨hw', fun t ht => ?_⟩, ?_, fun st0 hsub ho => only_assignModel hsub cs vStar hcsU ho⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact hsatA.2 t ht
    · obtain ⟨st, hst, hcl⟩ := List.mem_flatMap.mp ht
      have hpr := hPre st hst
      cases hbt : st with
      | enables c bs =>
        subst hbt
        exact hclEnab c bs hst t hcl
      | define c rhs =>
        subst hbt
        exact hpr.1 t hcl
      | defineGuarded c g rhs =>
        subst hbt
        exact hpr.1 t hcl
      | _ =>
        obtain ⟨s, hsc, _⟩ := hall st hst
        simp [hbt, cycleStepConst] at hsc
  · intro st hst
    have hpr := hPre st hst
    cases st <;> first | exact hpr.2 | exact hpr

section StartMeansBlock

set_option linter.unusedSectionVars false

/-- Specialization of `extend_sat_semBlock` to `StartMeans G O P D S r`: mutually dependent
`enables` targets receive their `StartMeans` truth values alongside `define`/`defineGuarded`
definitions when `callsBefore` holds wrt `assums`. -/
theorem extend_sat_startMeansBlock {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps}
    {block : List Step} {assums : List Term}
    (hfresh : SemBlockFresh block assums)
    (hkeep : ∀ st ∈ block, KeepsConst Good st.const)
    (hcalls : ∀ c bs, Step.enables c bs ∈ block → callsBefore (startCands r) c assums = true)
    (hbl : ∀ M', Good M' → Satisfies M' assums →
      (∀ st ∈ block, match st with
        | .enables _ _ => SemOnly (StartMeans G O P D S r) st M'
        | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
          st.Only M') →
      ∀ c bs, Step.enables c bs ∈ block → ∀ b ∈ bs,
        __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true → StartMeans G O P D S r c M')
    {M : SmtModel} (hgood : Good M) (hsat : Satisfies M assums) :
    ∃ M', Good M' ∧ Satisfies M' (assums ++ block.flatMap Step.clauses) ∧
      (∀ st ∈ block, SemOnly (StartMeans G O P D S r) st M') ∧
      (∀ st0 : Step, (∀ t ∈ st0.clauses, t ∈ assums) → st0.Only M → st0.Only M') :=
  extend_sat_semBlock hty hfresh hkeep
    (fun c bs hmem => callMeans_keeps (hcalls c bs hmem)) hbl hgood hsat

end StartMeansBlock

/-- Facts that are clauses of a `CycleBlock` hold trivially after extending by that block; remaining
facts that already held before the block continue to hold after it. -/
theorem factsHold_cycleBlock_step {Good : SmtModel → Prop} {baseCtx : List Term}
    {block : List Step} :
    ∀ {pref : List Term} {ts : List Term},
      (∀ t ∈ ts,
        t ∈ block.flatMap Step.clauses ∨ Holds Good (baseCtx ++ pref) t) →
      FactsHold Good ((baseCtx ++ block.flatMap Step.clauses) ++ pref) ts
  | _, [], _ => trivial
  | pref, t :: ts, hts => by
    refine ⟨?_, ?_⟩
    · intro M hgood hsat
      rcases hts t List.mem_cons_self with hmem | hhold
      · exact hsat.2 t (List.mem_append_left _ (List.mem_append_right _ hmem))
      · refine hhold M hgood ⟨hsat.1, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact hsat.2 a (List.mem_append_left _ (List.mem_append_left _ ha))
        · exact hsat.2 a (List.mem_append_right _ ha)
    · simpa [List.append_assoc] using
        factsHold_cycleBlock_step (pref := pref ++ [t]) fun u hu => by
          rcases hts u (List.mem_cons_of_mem _ hu) with hmem | hhold
          · exact .inl hmem
          · exact .inr fun M hgood hsat =>
              hhold M hgood ⟨hsat.1, fun a ha =>
                hsat.2 a (by
                  rcases List.mem_append.mp ha with ha | ha
                  · exact List.mem_append_left _ ha
                  · exact List.mem_append_right _ (List.mem_append_left _ ha))⟩

private theorem factsHold_of_factsHold_sub {Good : SmtModel → Prop} :
    ∀ {a1 a2 ts : List Term}, a1 ⊆ a2 → FactsHold Good a1 ts → FactsHold Good a2 ts
  | _, _, [], _, _ => trivial
  | a1, a2, t :: ts, hsub, ⟨h1, h2⟩ =>
    ⟨fun M hM hsat => h1 M hM ⟨hsat.1, fun x hx => hsat.2 x (hsub hx)⟩,
      factsHold_of_factsHold_sub (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (hsub hx)
        · exact List.mem_append_right _ hx) h2⟩

/-- Certificate unsoundness with a `CycleBlock`: extends an accepted certificate's `r.fresh`
steps by a simultaneous `CycleBlock` `block` (via `extend_sat_cycleBlock`), so cyclic facts covered
by `block` and remaining facts holding under `(extend r.base r.fresh ++ block.flatMap Step.clauses)`
compose cleanly with `no_model_of_accept` (`LogosSound`). -/
theorem no_good_model_of_accept_block (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hkeep : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    {block : List Step} (hblock : CycleBlockFresh block (extend r.base r.fresh))
    (hbkeep : ∀ st ∈ block, KeepsConst Good st.const)
    (hfacts : FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ st ∈ block, st.Only M)
      (extend r.base r.fresh ++ block.flatMap Step.clauses) r.facts) :
    ∀ M, Good M → ¬ Satisfies M r.base := by
  obtain ⟨cmds, hParse⟩ := termSteps_parse hr
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hfresh, hderived⟩, hmem⟩ := hcheck
  have hno0 := no_model_of_accept sound certificate checked r.assums cmds hAccept hParse
  have hno : ∀ M, ¬ Satisfies M (extend r.base r.steps) := fun M ⟨hwf, h⟩ =>
    hno0 M ⟨hwf, fun a ha => by
      have hm := hmem a ha
      simp only [List.mem_append] at hm
      exact hm.elim (h a) fun ht => htrust a ht M hwf⟩
  intro M hgood hsat
  obtain ⟨M1, hgood1, hsat1, honly1⟩ := extend_sat_only hty Good r.fresh r.base []
    (stepsOk_fresh (stepsFresh_of_stepsFreshB (namesCover_base r.base) hfresh) hkeep) M hgood
    hsat (by simp)
  obtain ⟨M2, hgood2, hsat2, honlyB, honly1', _⟩ :=
    extend_sat_cycleBlock hty hblock hbkeep hgood1 hsat1
  have hrest : StepsOk (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ st ∈ block, st.Only M)
      (extend r.base r.fresh ++ block.flatMap Step.clauses)
      (r.facts.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) := by
    refine stepsOk_append (stepsOk_facts hfacts)
      (stepsOk_derived hty _ (fun t ht => mem_extend (List.mem_append_left _ ht)) fun d hd =>
        ⟨(hderived d hd).1.1, (hderived d hd).1.2, (hderived d hd).2⟩)
  obtain ⟨M3, _, hsat3⟩ := extend_sat_good hty _ _ _ hrest M2
    ⟨hgood2, (fun st h => honly1' st (fun _ ht => clause_mem_extend h ht) (honly1 st (by simpa using h))),
      honlyB⟩ hsat2
  apply hno M3
  refine ⟨hsat3.1, fun a ha => hsat3.2 a ?_⟩
  rw [TermSteps.steps, extend_append, extend_append] at ha
  have hsub1 : ∀ x ∈ extend (extend r.base r.fresh) (r.facts.map Step.fact),
      x ∈ extend (extend r.base r.fresh ++ block.flatMap Step.clauses) (r.facts.map Step.fact) := by
    intro x hx
    suffices hs : ∀ {a1 a2 : List Term} {ts : List Term},
        a1 ⊆ a2 → x ∈ extend a1 (ts.map Step.fact) → x ∈ extend a2 (ts.map Step.fact) from
      hs (fun z hz => List.mem_append_left _ hz) hx
    intro a1 a2 ts hsub hx'
    induction ts generalizing a1 a2 with
    | nil => exact hsub hx'
    | cons _ _ ih =>
      exact ih (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (hsub hz)
        · exact List.mem_append_right _ hz) hx'
  -- Re-index `extend` over `r.derived` cleanly via `mem_extend` / subset
  have hsubAll :
      ∀ {a1 a2 : List Term} {ds : List Derived},
        a1 ⊆ a2 → ∀ y ∈ extend a1 (ds.map (Step.fact ∘ Derived.clause)),
        y ∈ extend a2 (ds.map (Step.fact ∘ Derived.clause)) := by
    intro a1 a2 ds hsub y hy
    induction ds generalizing a1 a2 with
    | nil => exact hsub hy
    | cons _ _ ih =>
      exact ih (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (hsub hz)
        · exact List.mem_append_right _ hz) hy
  rw [extend_append]
  exact hsubAll hsub1 a ha

/-- Variant of `no_good_model_of_accept_block` directly accepting the computable check
`cycleBlockFreshB block (extend r.base r.fresh) = true`. -/
theorem no_good_model_of_accept_blockB (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hkeep : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    {block : List Step} (hblock : cycleBlockFreshB block (extend r.base r.fresh) = true)
    (hbkeep : ∀ st ∈ block, KeepsConst Good st.const)
    (hfacts : FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ st ∈ block, st.Only M)
      (extend r.base r.fresh ++ block.flatMap Step.clauses) r.facts) :
    ∀ M, Good M → ¬ Satisfies M r.base :=
  no_good_model_of_accept_block sound hty Good hAccept hr hcheck htrust hkeep
    (cycleBlockFresh_of_check hblock) hbkeep hfacts

end CycleBlock

/-! ## Equality-aware `Enables` (`enablesEqB`) -/

section EqualityEnables

/-- Positive equality pairs `(= x y)` recorded in `K`. -/
def eqPairs (K : List (SmtTerm × Bool)) : List (SmtTerm × SmtTerm) :=
  K.filterMap fun p => match p with
    | (.eq x y, true) => some (x, y)
    | _ => none

/-- Single undirected expansion step along equality edges `pairs`, deduplicated. -/
def eqStepTerms (pairs : List (SmtTerm × SmtTerm)) (acc : List SmtTerm) : List SmtTerm :=
  (acc ++ pairs.flatMap fun p =>
    if acc.contains p.1 then [p.2] else if acc.contains p.2 then [p.1] else []).eraseDups

/-- Iterates `eqStepTerms` with early cutoff once no new equal terms are discovered. -/
def eqCloseLoop (pairs : List (SmtTerm × SmtTerm)) : Nat → List SmtTerm → List SmtTerm
  | 0, acc => acc
  | n + 1, acc =>
    let next := eqStepTerms pairs acc
    if next.length == acc.length then acc else eqCloseLoop pairs n next

/-- All terms reachable from `u` by chains of positive equalities in `K` (always starting with `u`). -/
def eqClose (K : List (SmtTerm × Bool)) (u : SmtTerm) : List SmtTerm :=
  let pairs := eqPairs K
  eqCloseLoop pairs pairs.length [u]

/-- Non-empty well-typed non-RegLan guard ensuring equality soundness in `LogosTyping`. -/
def nonRegTermB (t : SmtTerm) : Bool :=
  !decide (__smtx_typeof t = SmtType.None) && !decide (__smtx_typeof t = SmtType.RegLan)

/-- Bounded equality-plus-`Apply`-congruence closure of `u` under `K`. -/
def termEqAltsK (K : List (SmtTerm × Bool)) : Nat → SmtTerm → List SmtTerm
  | 0, u => eqClose K u
  | d + 1, u =>
    let c0 := eqClose K u
    let deep := c0.flatMap fun w => match w with
      | .Apply f a =>
        if plainHead f && nonRegTermB f && nonRegTermB a then
          ((termEqAltsK K d f).filter plainHead).flatMap fun f' =>
            ((termEqAltsK K d a).map (.Apply f')).flatMap (eqClose K)
        else []
      | _ => []
    (c0 ++ deep).eraseDups

/-- Cartesian product of finite candidate lists. -/
def listProd {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (listProd xss).map (x :: ·)

/-- Candidate calls syntactically equal to `c` modulo `termEqAltsK K depth` on each argument
(including `c` itself when `depth ≥ 0`). -/
def callEqAlts (K : List (SmtTerm × Bool)) (c : SmtTerm) (depth : Nat := 3) : List SmtTerm :=
  (listProd ((smtArgs c).map (termEqAltsK K depth))).map (spine (smtHead c))

/-- Evaluation reaches `c` or a call equal to `c` under `K`'s equalities and `Apply` congruence. -/
def reachedByEq (eqs : List Equation) (base : List Term)
    (alls : List (native_String × SmtType × SmtTerm)) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  (callEqAlts K c).any (reachedBy0 eqs base alls J K)

/-- Parameterized equality-aware `Enables` fact check `(=> b c)`. -/
def enablesEqBP (r : TermSteps) (p : Paths) (J cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (t : Term) : Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) b) c =>
    decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    isCyc cyc c &&
    r.fresh.any (fun st => match st with
      | .enables c' _ => decide (c' = c)
      | _ => false) &&
    cands.all fun q => !decide (q.1 = __eo_to_smt c) ||
      reachedByEq p.eqs p.base p.alls J (p.under (__eo_to_smt b)) q.2
  | _ => false

/-- Equality-aware check for an `Enables` fact `(=> b c)` in `Intended G O P D S Γ env r`. -/
def enablesEqB (r : TermSteps) (t : Term) : Bool :=
  enablesEqBP r (pathsI r) (callsI r) (startCands r) (allTargets r) t

private theorem eval_ne_regLan_of_nonRegTermB (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {t : SmtTerm} (h : nonRegTermB t = true) :
    ∀ r, __smtx_model_eval M t ≠ .RegLan r := by
  simp only [nonRegTermB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  intro r hr
  have ht := (hty.1 M t hwf h.1).1
  rw [hr] at ht
  exact h.2 (by simpa [__smtx_typeof_value] using ht.symm)

private theorem eval_eq_symm_of_ne_reg {M : SmtModel} {x y : SmtTerm}
    (hxy : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true) :
    ((∀ r, __smtx_model_eval M x ≠ .RegLan r) →
      __smtx_model_eval M y = __smtx_model_eval M x ∧ ∀ r, __smtx_model_eval M y ≠ .RegLan r) ∧
    ((∀ r, __smtx_model_eval M y ≠ .RegLan r) →
      __smtx_model_eval M x = __smtx_model_eval M y ∧ ∀ r, __smtx_model_eval M x ≠ .RegLan r) := by
  constructor
  · intro hneX
    have heq : __smtx_model_eval M y = __smtx_model_eval M x := by
      simp only [__smtx_model_eval] at hxy
      unfold __smtx_model_eval_eq at hxy
      split at hxy
      · next r1 _ hx _ => exact absurd hx (hneX r1)
      · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hxy
        exact hxy.symm
    exact ⟨heq, fun r hr => hneX r (heq ▸ hr)⟩
  · intro hneY
    have heq : __smtx_model_eval M x = __smtx_model_eval M y :=
      eval_eq_true_eq hxy hneY
    exact ⟨heq, fun r hr => hneY r (heq ▸ hr)⟩

/-- Symmetric non-`RegLan` equality invariant: two terms agree on whether they evaluate to
`RegLan`, and evaluate to identical SMT values whenever not `RegLan`. -/
private def SameNonReg (M : SmtModel) (u w : SmtTerm) : Prop :=
  ((∀ r, __smtx_model_eval M u ≠ .RegLan r) ↔ (∀ r, __smtx_model_eval M w ≠ .RegLan r)) ∧
  ((∀ r, __smtx_model_eval M w ≠ .RegLan r) → __smtx_model_eval M u = __smtx_model_eval M w)

private theorem sameNonReg_refl (M : SmtModel) (u : SmtTerm) : SameNonReg M u u :=
  ⟨Iff.rfl, fun _ => rfl⟩

private theorem sameNonReg_trans {M : SmtModel} {a b c : SmtTerm}
    (hab : SameNonReg M a b) (hbc : SameNonReg M b c) : SameNonReg M a c :=
  ⟨hab.1.trans hbc.1, fun hc =>
    have hbNR : ∀ r, __smtx_model_eval M b ≠ .RegLan r := hbc.1.mpr hc
    (hab.2 hbNR).trans (hbc.2 hc)⟩

private theorem sameNonReg_of_eq {M : SmtModel} {x y : SmtTerm}
    (hxy : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true) :
    SameNonReg M x y ∧ SameNonReg M y x := by
  have hev := eval_eq_symm_of_ne_reg hxy
  have iff_nr : (∀ r, __smtx_model_eval M x ≠ .RegLan r) ↔
      (∀ r, __smtx_model_eval M y ≠ .RegLan r) :=
    ⟨fun hx => (hev.1 hx).2, fun hy => (hev.2 hy).2⟩
  exact ⟨⟨iff_nr, fun hy => (hev.2 hy).1⟩, ⟨iff_nr.symm, fun hx => (hev.1 hx).1⟩⟩

private theorem sameNonReg_of_mem_eqStepTerms {M : SmtModel} {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {pairs : List (SmtTerm × SmtTerm)}
    (hpairs : ∀ p ∈ pairs, p ∈ eqPairs K)
    {u : SmtTerm} {acc : List SmtTerm}
    (hacc : ∀ w ∈ acc, SameNonReg M u w) :
    ∀ w ∈ eqStepTerms pairs acc, SameNonReg M u w := by
  intro w hw
  have hmem := List.mem_eraseDups.mp hw
  rcases List.mem_append.mp hmem with ha | hf
  · exact hacc w ha
  · obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.mp hf
    have hpK := hpairs p hp
    simp only [eqPairs, List.mem_filterMap] at hpK
    obtain ⟨q, hq, hqp⟩ := hpK
    rcases q with ⟨t, bl⟩
    have hqt : __smtx_model_eval M t = SmtValue.Boolean bl := hK _ hq
    cases t <;> cases bl <;> simp only [reduceCtorEq, Option.some.injEq] at hqp
    subst hqp
    rename_i x y
    have hxy := sameNonReg_of_eq hqt
    split at hw'
    · next hcx =>
      simp only [List.mem_singleton] at hw'
      subst hw'
      exact sameNonReg_trans (hacc x (List.contains_iff_mem.mp hcx)) hxy.1
    · split at hw'
      · next hcy =>
        simp only [List.mem_singleton] at hw'
        subst hw'
        exact sameNonReg_trans (hacc y (List.contains_iff_mem.mp hcy)) hxy.2
      · cases hw'

private theorem sameNonReg_of_mem_eqClose {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {u w : SmtTerm} (hw : w ∈ eqClose K u) : SameNonReg M u w := by
  unfold eqClose at hw
  suffices h : ∀ (n : Nat) (acc : List SmtTerm),
      (∀ z ∈ acc, SameNonReg M u z) → ∀ z ∈ eqCloseLoop (eqPairs K) n acc, SameNonReg M u z from
    h (eqPairs K).length [u] (fun z hz => by
      simp only [List.mem_singleton] at hz; rcases hz with rfl; exact sameNonReg_refl M z) w hw
  intro n
  induction n with
  | zero => intro acc hacc z hz; exact hacc z hz
  | succ n ih =>
    intro acc hacc z hz
    simp only [eqCloseLoop] at hz
    split at hz
    · exact hacc z hz
    · exact ih _ (sameNonReg_of_mem_eqStepTerms hK (fun _ hp => hp) hacc) z hz

private theorem sameNonReg_of_mem_termEqAltsK (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    ∀ (d : Nat) {u w : SmtTerm}, w ∈ termEqAltsK K d u → SameNonReg M u w
  | 0, u, w, hw => sameNonReg_of_mem_eqClose hK hw
  | d + 1, u, w, hw => by
    simp only [termEqAltsK] at hw
    have hmem := List.mem_eraseDups.mp hw
    rcases List.mem_append.mp hmem with hc0 | hdeep
    · exact sameNonReg_of_mem_eqClose hK hc0
    · obtain ⟨w0, hw0, hfa⟩ := List.mem_flatMap.mp hdeep
      have hw0S := sameNonReg_of_mem_eqClose hK hw0
      split at hfa
      · next f a =>
        split at hfa
        · next hnr =>
          simp only [Bool.and_eq_true] at hnr
          obtain ⟨f', hfMem, hrest⟩ := List.mem_flatMap.mp hfa
          obtain ⟨hf', hpF'⟩ := List.mem_filter.mp hfMem
          obtain ⟨a'', ha'', hclose⟩ := List.mem_flatMap.mp hrest
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha''
          have hfS := sameNonReg_of_mem_termEqAltsK hty hwf hK d hf'
          have haS := sameNonReg_of_mem_termEqAltsK hty hwf hK d ha'
          have hneF := eval_ne_regLan_of_nonRegTermB hty hwf hnr.1.2
          have hneA := eval_ne_regLan_of_nonRegTermB hty hwf hnr.2
          have hfEq : __smtx_model_eval M f = __smtx_model_eval M f' :=
            hfS.2 (hfS.1.mp hneF)
          have haEq : __smtx_model_eval M a = __smtx_model_eval M a' :=
            haS.2 (haS.1.mp hneA)
          have hevalEq : __smtx_model_eval M (.Apply f a) = __smtx_model_eval M (.Apply f' a') := by
            rw [eval_apply_plain M hnr.1.1 a, eval_apply_plain M hpF' a', hfEq, haEq]
          have hfaS : SameNonReg M (.Apply f a) (.Apply f' a') :=
            ⟨by rw [hevalEq], fun _ => hevalEq⟩
          exact sameNonReg_trans hw0S (sameNonReg_trans hfaS (sameNonReg_of_mem_eqClose hK hclose))
        · cases hfa
      · cases hfa

private theorem listProd_forall₂ {α : Type _} :
    ∀ {xss : List (List α)} {xs : List α}, xs ∈ listProd xss → List.Forall₂ (· ∈ ·) xs xss
  | [], xs, h => by simp [listProd] at h; subst h; exact .nil
  | ys :: yss, xs, h => by
    simp only [listProd, List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    exact .cons hy (listProd_forall₂ hzs)

private theorem forall₂_map_swap {α β : Type _} (f : α → List β) :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ (· ∈ ·) ys (xs.map f) → List.Forall₂ (fun x y => y ∈ f x) xs ys
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, .cons h1 h2 => .cons h1 (forall₂_map_swap f h2)

section SoundnessEqEnables

set_option linter.unusedSectionVars false

/-- Congruence of `Called` under equal heads and model-equal arguments. -/
theorem called_of_eval_args {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {M : SmtModel} {c c' : SmtTerm}
    (hhd : smtHead c = smtHead c')
    (hlen : (smtArgs c).length = (smtArgs c').length)
    (hargs : ∀ p ∈ (smtArgs c).zip (smtArgs c'),
      __smtx_model_eval M p.1 = __smtx_model_eval M p.2)
    (h : Called G O P D S M c') : Called G O P D S M c := by
  obtain ⟨s, hs, us', vs, hc', hus', hvs, n, v, hres⟩ := h
  have hus'Eq : smtArgs c' = us' := by
    have := congrArg smtArgs hc'
    simpa [smtArgs_uconst_spine] using this
  have hhd'Eq : smtHead c' = .UConst (nm s.name) (s.toDef D).ty := by
    have := congrArg smtHead hc'
    simpa [smtHead_uconst_spine] using this
  have hmap : (smtArgs c).map (__smtx_model_eval M) = (smtArgs c').map (__smtx_model_eval M) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.length_map] at hi1 hi2
    simp only [List.getElem_map]
    exact hargs ((smtArgs c)[i], (smtArgs c')[i])
      (List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip, hi1, hi2], by simp [List.getElem_zip]⟩)
  refine ⟨s, hs, smtArgs c, vs, ?_, ?_, hvs, n, v, hres⟩
  · rw [← hhd'Eq, ← hhd, spine_head_args]
  · rw [hmap, hus'Eq, hus']

/-- If `c' ∈ callEqAlts K c d` is `Called`, then `c` is `Called`. -/
theorem called_of_callEqAlts {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {c c' : SmtTerm} {d : Nat}
    (hc' : c' ∈ callEqAlts K c d) (h : Called G O P D S M c') : Called G O P D S M c := by
  obtain ⟨us', hus', rfl⟩ := List.mem_map.mp hc'
  have hfa := forall₂_map_swap (termEqAltsK K d) (listProd_forall₂ hus')
  have hhd : smtHead c = smtHead (spine (smtHead c) us') := by
    rw [smtHead_spine, smtHead_smtHead]
  have hargsEq : smtArgs (spine (smtHead c) us') = smtArgs (smtHead c) ++ us' := smtArgs_spine _ _
  have hhdArgsNil : smtArgs (smtHead c) = [] := smtArgs_smtHead c
  rw [hhdArgsNil, List.nil_append] at hargsEq
  have hlen : (smtArgs c).length = (smtArgs (spine (smtHead c) us')).length := by
    rw [hargsEq]
    exact List.Forall₂.length_eq hfa
  refine called_of_eval_args hhd hlen (fun p hp => ?_) h
  rw [hargsEq] at hp
  obtain ⟨_, _, us0, vs, hc0, hus0, _, _, _, _⟩ := h
  have hus0Eq : us' = us0 := by
    have := congrArg smtArgs hc0
    simpa [hargsEq, smtArgs_uconst_spine] using this
  have hneUs' : ∀ u' ∈ us', ∀ r, __smtx_model_eval M u' ≠ .RegLan r := by
    intro u' hu' r hr
    have hu0 : u' ∈ us0 := hus0Eq ▸ hu'
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp hu0
    have hvs_lt : i < vs.length := by
      have hlm := congrArg List.length hus0
      simp only [List.length_map] at hlm
      omega
    have hmv : __smtx_model_eval M us0[i] = trV D vs[i] := by
      have hgm := congrArg (fun l => l[i]?) hus0
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hvs_lt,
        Option.map_some, Option.some.injEq] at hgm
      exact hgm
    rw [hui] at hmv
    exact trV_ne_regLanV D _ r (hmv.symm.trans hr)
  suffices hz : ∀ {xs ys : List SmtTerm} {q : SmtTerm × SmtTerm},
      List.Forall₂ (fun x y => y ∈ termEqAltsK K d x) xs ys →
      (∀ y ∈ ys, ∀ r, __smtx_model_eval M y ≠ .RegLan r) →
      q ∈ xs.zip ys → __smtx_model_eval M q.1 = __smtx_model_eval M q.2 from
    hz hfa hneUs' hp
  intro xs ys q hrel hneY hq
  induction hrel with
  | nil => simp at hq
  | @cons x y _ _ hxy _ ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact (sameNonReg_of_mem_termEqAltsK hty hwf hK d hxy).2 (hneY y List.mem_cons_self)
    · exact ih (fun z hz => hneY z (List.mem_cons_of_mem _ hz)) hq

/-- Equality-aware `Enables`: a fact `(=> b c)` accepted by `enablesEqB r` holds in
`Intended G O P D S Γ env r`. -/
theorem holds_enablesEqB {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {t : Term} (ht : enablesEqB r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hI hsat
  unfold enablesEqB enablesEqBP at ht
  split at ht
  · next b c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
    obtain ⟨⟨⟨hbool, _⟩, st, hst, hc⟩, hchk⟩ := ht
    cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hc
    case enables c' _ =>
      subst hc
      have hctx := ctx_intended hI hnd hsub hsat hbase hE halls
      have hJ := inv_intended hI
      refine enables_fact_of_means hty hsat.1 hbool (hI.2 _ hst) fun hbv q hq hq1 => ?_
      have hK : KSound M ((pathsI r).under (__eo_to_smt b)) :=
        kSound_under hty hctx.wf
          (kSound_append (kSound_closeK hctx.close ((pathsI r).defs.length + (pathsI r).ones.length)
            (lits_sound (__eo_to_smt b) true hbv)) hctx.known)
      rcases hchk q hq with hne | hreach
      · exact absurd hq1 hne
      · simp only [reachedByEq, List.any_eq_true] at hreach
        obtain ⟨c'', hc'', hrb⟩ := hreach
        exact called_of_callEqAlts hty hsat.1 hK hc''
          (called_of_reachedBy0 hO hTW hty hS hP hEnv hctx hJ hK hrb)
  · cases ht

end SoundnessEqEnables

end EqualityEnables

end Inox.Rules
