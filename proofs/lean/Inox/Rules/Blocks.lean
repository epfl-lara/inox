/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Enables
import all Inox.Semantics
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
# Steps that introduce Booleans together

The steps of a certificate introduce symbols one after the other, each fresh for the clauses before
it. The calls of a recursive function make some depend on each other: the start of an instance has
a blocker among the symbols that an instance it leads to defines. `extend_sat_block` extends a model
of the clauses before such a block to one of its clauses.

In that model a target of an `Enables` step whose meaning is semantic (`sem`) holds where its
meaning does, which doesn't depend on the block. The other Booleans of the block, those of its
definitions and the targets that mean their blockers, are the least fixed point of the steps, which
are monotone in them (`blockMonoB`). A step alone is a block of one step.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model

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

/-- Whether the step of a block only has the block's constants `cs` where they are monotone: a
target of `sem` holds where its meaning does, whatever its blockers are, and any other holds where
one of its blockers does. -/
def blockMonoB (sem : Term → Bool) (cs : List native_String) : Step → Bool
  | .define _ rhs => posInConsts cs (__eo_to_smt rhs)
  | .defineGuarded _ g rhs => negInConsts cs (__eo_to_smt g) && posInConsts cs (__eo_to_smt rhs)
  | .enables c bs => sem c || bs.all fun b => posInConsts cs (__eo_to_smt b)
  | _ => false

/-- Steps that introduce Booleans together, each of which may mention those of the others: their
constants are distinct and `assums` doesn't mention them, and the steps are monotone in them. -/
def BlockFresh (sem : Term → Bool) (block : List Step) (assums : List Term) : Prop :=
  let cs := block.filterMap cycleStepConst
  cs.length = block.length ∧ cs.Nodup ∧
    ∀ st ∈ block, ∃ s, cycleStepConst st = some s ∧ Unreserved s ∧
      (∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) ∧
      (∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) ∧
      blockMonoB sem cs st = true

/-- Decides `BlockFresh`, given a set that contains the name of each constant that the assumptions
mention. -/
def blockFreshB (sem : Term → Bool) (block : List Step) (names : Std.HashSet native_String) :
    Bool :=
  let cs := block.filterMap cycleStepConst
  decide (cs.length = block.length) && decide cs.Nodup &&
    block.all fun st => match cycleStepConst st with
      | some s => decide (Unreserved s) && !names.contains s &&
        st.clauses.all (fun cl => decide (__smtx_typeof (__eo_to_smt cl) = SmtType.Bool)) &&
        blockMonoB sem cs st
      | none => false

theorem blockFresh_of_blockFreshB {sem : Term → Bool} {block : List Step}
    {names : Std.HashSet native_String} {assums : List Term} (hcov : NamesCover names assums)
    (h : blockFreshB sem block names = true) : BlockFresh sem block assums := by
  simp only [blockFreshB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hnd⟩, hall⟩ := h
  refine ⟨hlen, hnd, fun st hst => ?_⟩
  have h1 := hall st hst
  cases hs : cycleStepConst st with
  | none => simp [hs] at h1
  | some s =>
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
    obtain ⟨⟨⟨hu, hn⟩, hty⟩, hmono⟩ := h1
    refine ⟨s, rfl, hu, fun a ha => ?_, hty, hmono⟩
    cases hm : mentions s .Bool (__eo_to_smt a)
    · rfl
    · rw [hcov a ha s .Bool hm] at hn
      cases hn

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

noncomputable def evalTruth (M : SmtModel) (t : SmtTerm) : Bool :=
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

/-- The value that a step of a block gives its constant, where `v` are the values of those of the
block. -/
noncomputable def blockStepEval (sem : Term → Bool) (M : SmtModel)
    (means : Term → SmtModel → Prop) [DecidablePred (fun c => means c M)]
    (cs : List native_String) (st : Step) (v : Fin cs.length → Bool) : Bool :=
  let M' := assignModel cs v M
  match st with
  | .define _ rhs => evalTruth M' (__eo_to_smt rhs)
  | .defineGuarded _ g rhs =>
    if evalTruth M' (__eo_to_smt g) then evalTruth M' (__eo_to_smt rhs) else true
  | .enables c bs => if sem c then decide (means c M) else bs.any fun b => evalTruth M' (__eo_to_smt b)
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

theorem step_const_eq_of_cycleStepConst {st : Step} {s : native_String}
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

private theorem block_filterMap_unreserved {sem : Term → Bool} {block : List Step} {assums : List Term}
    (hall : ∀ st ∈ block, ∃ s, cycleStepConst st = some s ∧ Unreserved s ∧
      (∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) ∧
      (∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool) ∧
      blockMonoB sem (block.filterMap cycleStepConst) st = true) :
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

/-- Steps that introduce Booleans together extend a model of the assumptions, where each target of
`sem` holds exactly where its meaning does and the other constants of the block are the least
fixed point of their definitions and of their blockers. -/
theorem extend_sat_block (hty : LogosTyping) {Good : SmtModel → Prop}
    {sem : Term → Bool} {means : Term → SmtModel → Prop} {block : List Step} {assums : List Term}
    (hfresh : BlockFresh sem block assums)
    (hkeep : ∀ st ∈ block, KeepsConst Good st.const)
    (hmk : ∀ c bs, Step.enables c bs ∈ block → sem c = true → MeansKeeps means c assums)
    (hbs : ∀ c bs, Step.enables c bs ∈ block → sem c = false → ∀ M', means c M' ↔
      ∃ b ∈ bs, __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true)
    (hbl : ∀ M', Good M' → Satisfies M' assums →
      (∀ st ∈ block, match st with
        | .enables _ _ => SemOnly means st M'
        | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
          st.Only M') →
      ∀ c bs, Step.enables c bs ∈ block → sem c = true → ∀ b ∈ bs,
        __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true → means c M')
    {M : SmtModel} (hgood : Good M) (hsat : Satisfies M assums) :
    ∃ M', Good M' ∧ Satisfies M' (assums ++ block.flatMap Step.clauses) ∧
      ∀ st ∈ block, SemOnly means st M' := by
  classical
  obtain ⟨hlen, hnd, hall⟩ := hfresh
  let cs := block.filterMap cycleStepConst
  have hcsU := block_filterMap_unreserved hall
  let F : (Fin cs.length → Bool) → (Fin cs.length → Bool) := fun v i =>
    blockStepEval sem M means cs (block[i.1]'(hlen ▸ i.isLt)) v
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
      simp only [blockMonoB, Bool.and_eq_true] at hstMono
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
      simp only [blockMonoB, Bool.or_eq_true, List.all_eq_true] at hstMono
      simp only [blockStepEval]
      split
      · exact id
      · next hsem =>
        have hpos := hstMono.resolve_left hsem
        simp only [List.any_eq_true, evalTruth_eq_true_iff]
        intro ⟨b, hb, hbu⟩
        exact ⟨b, hb, (assignModel_mono_eval hty (fun s hs => (hcsU s hs).1) hnd hsat.1 huv _
          (htyStep b hb)).1 (hpos b hb) hbu⟩
    all_goals simp [blockMonoB] at hstMono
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
      sem c = true → (means c M' ↔ means c M) := by
    intro c bs hmem hsem
    have hmkC := hmk c bs hmem hsem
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
        simpa [F, blockStepEval, hbt, M'] using hvi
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
      have hst' : Step.enables c bs ∈ block := hbt ▸ hst
      cases hsem : sem c
      · have heqE : bs.any (fun b => evalTruth M' (__eo_to_smt b)) = vStar i := by
          simpa [F, blockStepEval, hbt, M', hsem] using hvi
        simp only [SemOnly, hval, ← heqE, SmtValue.Boolean.injEq, List.any_eq_true,
          evalTruth_eq_true_iff]
        exact (hbs c bs hst' hsem M').symm
      · have heqD : decide (means c M) = vStar i := by
          simpa [F, blockStepEval, hbt, M', hsem] using hvi
        simp only [SemOnly, hval, ← heqD, SmtValue.Boolean.injEq, decide_eq_true_eq]
        exact (hmeans_invar c bs hst' hsem).symm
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
      (fun hbv => by
        cases hs : sem c
        · exact (hbs c bs hst hs M').mpr ⟨b, hb, hbv⟩
        · exact hbl M' hgood' hsatA hPre c bs hst hs b hb hbv)
  refine ⟨M', hgood', ⟨hw', fun t ht => ?_⟩, ?_⟩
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

end CycleBlock

end Inox.Rules
