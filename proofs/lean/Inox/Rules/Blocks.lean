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

/-- Extracts the Boolean value of a `.Boolean b` literal without splitting all `SmtTerm`
constructors. -/
def asBoolLit : SmtTerm → Option Bool
  | .Boolean b => some b
  | _ => none

theorem eq_boolean_of_asBoolLit {t : SmtTerm} {b : Bool} (h : asBoolLit t = some b) :
    t = .Boolean b := by
  unfold asBoolLit at h
  split at h
  · cases h; rfl
  · cases h

mutual
/-- Computable check that Boolean constants `cs` only appear positively (monotonically) in `t`:
accepts Boolean constants, Boolean connectives, equalities with Boolean literals, and `ite`
expressions with a constant condition or a Boolean-literal branch. -/
def posInConsts (cs : List native_String) : SmtTerm → Bool
  | .UConst s T => if T == .Bool then true else noneInConsts cs (.UConst s T)
  | .not x => negInConsts cs x
  | .and x y => posInConsts cs x && posInConsts cs y
  | .or x y => posInConsts cs x && posInConsts cs y
  | .imp x y => negInConsts cs x && posInConsts cs y
  | .eq x y =>
    match asBoolLit x with
    | some b => if b then posInConsts cs y else negInConsts cs y
    | none =>
      match asBoolLit y with
      | some b => if b then posInConsts cs x else negInConsts cs x
      | none => noneInConsts cs (.eq x y)
  | .ite c x y =>
    if noneInConsts cs c then
      posInConsts cs x && posInConsts cs y
    else
      match asBoolLit x, asBoolLit y with
      | some true, _ => posInConsts cs c && posInConsts cs y
      | some false, _ => negInConsts cs c && posInConsts cs y
      | _, some false => posInConsts cs c && posInConsts cs x
      | _, some true => negInConsts cs c && posInConsts cs x
      | none, none => false
  | t => noneInConsts cs t

/-- Computable check that Boolean constants `cs` only appear negatively (antimonotonically) in `t`. -/
def negInConsts (cs : List native_String) : SmtTerm → Bool
  | .UConst s T => noneInConsts cs (.UConst s T)
  | .not x => posInConsts cs x
  | .and x y => negInConsts cs x && negInConsts cs y
  | .or x y => negInConsts cs x && negInConsts cs y
  | .imp x y => posInConsts cs x && negInConsts cs y
  | .eq x y =>
    match asBoolLit x with
    | some b => if b then negInConsts cs y else posInConsts cs y
    | none =>
      match asBoolLit y with
      | some b => if b then negInConsts cs x else posInConsts cs x
      | none => noneInConsts cs (.eq x y)
  | .ite c x y =>
    if noneInConsts cs c then
      negInConsts cs x && negInConsts cs y
    else
      match asBoolLit x, asBoolLit y with
      | some true, _ => negInConsts cs c && negInConsts cs y
      | some false, _ => posInConsts cs c && negInConsts cs y
      | _, some false => negInConsts cs c && negInConsts cs x
      | _, some true => posInConsts cs c && negInConsts cs x
      | none, none => false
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

private theorem eval_eq_bool_lit_left {M : SmtModel} {x : SmtTerm} {b : Bool}
    (hxB : ∃ bx, __smtx_model_eval M x = .Boolean bx) :
    __smtx_model_eval M (.eq (.Boolean b) x) = .Boolean true ↔
      (if b then __smtx_model_eval M x = .Boolean true
       else __smtx_model_eval M x = .Boolean false) := by
  obtain ⟨bx, hbx⟩ := hxB
  cases b <;> cases bx <;> simp [__smtx_model_eval, hbx, __smtx_model_eval_eq, native_veq]

private theorem eval_eq_bool_lit_right {M : SmtModel} {x : SmtTerm} {b : Bool}
    (hxB : ∃ bx, __smtx_model_eval M x = .Boolean bx) :
    __smtx_model_eval M (.eq x (.Boolean b)) = .Boolean true ↔
      (if b then __smtx_model_eval M x = .Boolean true
       else __smtx_model_eval M x = .Boolean false) := by
  obtain ⟨bx, hbx⟩ := hxB
  cases b <;> cases bx <;> simp [__smtx_model_eval, hbx, __smtx_model_eval_eq, native_veq]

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
  | eq x y =>
    have ⟨heqTy, _⟩ := typeof_eq_bool hbool
    have hwU := wf_assignModel cs u hwf
    have hwV := wf_assignModel cs v hwf
    constructor
    · intro hpos htru
      rw [posInConsts] at hpos
      cases hax : asBoolLit x with
      | some b =>
        simp only [hax] at hpos
        have hxEq : x = .Boolean b := eq_boolean_of_asBoolLit hax
        subst hxEq
        have hy : __smtx_typeof y = .Bool := heqTy
        have ih := assignModel_mono_eval hty hu hnd hwf huv y hy
        have hbu := eval_eq_bool_lit_left (b := b) (eval_bool hty hwU hy)
        have hbv := eval_eq_bool_lit_left (b := b) (eval_bool hty hwV hy)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpos hbu hbv
          have hyt := hbu.mp htru
          refine hbv.mpr ?_
          obtain ⟨bv, hbv'⟩ := eval_bool hty hwV hy
          cases bv
          · exact hbv'
          · have hcon := ih.2 hpos hbv'
            rw [hyt] at hcon; cases hcon
        · simp only [↓reduceIte] at hpos hbu hbv
          exact hbv.mpr (ih.1 hpos (hbu.mp htru))
      | none =>
        simp only [hax] at hpos
        cases hay : asBoolLit y with
        | some b =>
          simp only [hay] at hpos
          have hyEq : y = .Boolean b := eq_boolean_of_asBoolLit hay
          subst hyEq
          have hx : __smtx_typeof x = .Bool := heqTy.symm
          have ih := assignModel_mono_eval hty hu hnd hwf huv x hx
          have hbu := eval_eq_bool_lit_right (b := b) (eval_bool hty hwU hx)
          have hbv := eval_eq_bool_lit_right (b := b) (eval_bool hty hwV hx)
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpos hbu hbv
            have hxt := hbu.mp htru
            refine hbv.mpr ?_
            obtain ⟨bv, hbv'⟩ := eval_bool hty hwV hx
            cases bv
            · exact hbv'
            · have hcon := ih.2 hpos hbv'
              rw [hxt] at hcon; cases hcon
          · simp only [↓reduceIte] at hpos hbu hbv
            exact hbv.mpr (ih.1 hpos (hbu.mp htru))
        | none =>
          simp only [hay] at hpos
          rw [← eval_noneInConsts (u := u) (v := v) hu hpos]
          exact htru
    · intro hneg htru
      rw [negInConsts] at hneg
      cases hax : asBoolLit x with
      | some b =>
        simp only [hax] at hneg
        have hxEq : x = .Boolean b := eq_boolean_of_asBoolLit hax
        subst hxEq
        have hy : __smtx_typeof y = .Bool := heqTy
        have ih := assignModel_mono_eval hty hu hnd hwf huv y hy
        have hbu := eval_eq_bool_lit_left (b := b) (eval_bool hty hwU hy)
        have hbv := eval_eq_bool_lit_left (b := b) (eval_bool hty hwV hy)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hneg hbu hbv
          have hyt := hbv.mp htru
          refine hbu.mpr ?_
          obtain ⟨bu, hbu'⟩ := eval_bool hty hwU hy
          cases bu
          · exact hbu'
          · have hcon := ih.1 hneg hbu'
            rw [hyt] at hcon; cases hcon
        · simp only [↓reduceIte] at hneg hbu hbv
          exact hbu.mpr (ih.2 hneg (hbv.mp htru))
      | none =>
        simp only [hax] at hneg
        cases hay : asBoolLit y with
        | some b =>
          simp only [hay] at hneg
          have hyEq : y = .Boolean b := eq_boolean_of_asBoolLit hay
          subst hyEq
          have hx : __smtx_typeof x = .Bool := heqTy.symm
          have ih := assignModel_mono_eval hty hu hnd hwf huv x hx
          have hbu := eval_eq_bool_lit_right (b := b) (eval_bool hty hwU hx)
          have hbv := eval_eq_bool_lit_right (b := b) (eval_bool hty hwV hx)
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hneg hbu hbv
            have hxt := hbv.mp htru
            refine hbu.mpr ?_
            obtain ⟨bu, hbu'⟩ := eval_bool hty hwU hx
            cases bu
            · exact hbu'
            · have hcon := ih.1 hneg hbu'
              rw [hxt] at hcon; cases hcon
          · simp only [↓reduceIte] at hneg hbu hbv
            exact hbu.mpr (ih.2 hneg (hbv.mp htru))
        | none =>
          simp only [hay] at hneg
          rw [eval_noneInConsts (u := u) (v := v) hu hneg]
          exact htru
  | ite c x y =>
    obtain ⟨hc, hx, hy⟩ := typeof_ite_bool hbool
    have ihc := assignModel_mono_eval hty hu hnd hwf huv c hc
    have ihx := assignModel_mono_eval hty hu hnd hwf huv x hx
    have ihy := assignModel_mono_eval hty hu hnd hwf huv y hy
    have hwU := wf_assignModel cs u hwf
    have hwV := wf_assignModel cs v hwf
    obtain ⟨bc, hbc⟩ := eval_bool hty hwU hc
    constructor
    · intro hpos htru
      rw [posInConsts] at hpos
      by_cases hnone : noneInConsts cs c = true
      · simp only [hnone, ↓reduceIte, Bool.and_eq_true] at hpos
        have hcv : __smtx_model_eval (assignModel cs v M) c = .Boolean bc :=
          (eval_noneInConsts (v := v) hu hnone).symm.trans hbc
        cases bc
        · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
          exact ihy.1 hpos.2 htru
        · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
          exact ihx.1 hpos.1 htru
      · have hnoneF : noneInConsts cs c = false := Bool.eq_false_iff.mpr hnone
        simp only [hnoneF, Bool.false_eq_true, ↓reduceIte] at hpos
        cases hax : asBoolLit x with
        | some bx =>
          simp only [hax] at hpos
          have hxEq : x = .Boolean bx := eq_boolean_of_asBoolLit hax
          subst hxEq
          cases bx
          · simp only [Bool.and_eq_true] at hpos
            cases bc
            · simp only [__smtx_model_eval, hbc, __smtx_model_eval_ite] at htru
              have hyt := ihy.1 hpos.2 htru
              obtain ⟨bv, hbv⟩ := eval_bool hty hwV hc
              cases bv
              · simp [__smtx_model_eval, hbv, hyt, __smtx_model_eval_ite]
              · have hcon := ihc.2 hpos.1 hbv
                rw [hbc] at hcon; cases hcon
            · simp [__smtx_model_eval, hbc, __smtx_model_eval_ite] at htru
          · simp only [Bool.and_eq_true] at hpos
            cases bc
            · simp only [__smtx_model_eval, hbc, __smtx_model_eval_ite] at htru
              have hyt := ihy.1 hpos.2 htru
              obtain ⟨bv, hbv⟩ := eval_bool hty hwV hc
              cases bv
              · simp [__smtx_model_eval, hbv, hyt, __smtx_model_eval_ite]
              · simp [__smtx_model_eval, hbv, __smtx_model_eval_ite]
            · have hcv := ihc.1 hpos.1 hbc
              simp [__smtx_model_eval, hcv, __smtx_model_eval_ite]
        | none =>
          simp only [hax] at hpos
          cases hay : asBoolLit y with
          | some by0 =>
            simp only [hay] at hpos
            have hyEq : y = .Boolean by0 := eq_boolean_of_asBoolLit hay
            subst hyEq
            cases by0
            · simp only [Bool.and_eq_true] at hpos
              cases bc
              · simp [__smtx_model_eval, hbc, __smtx_model_eval_ite] at htru
              · simp only [__smtx_model_eval, hbc, __smtx_model_eval_ite] at htru
                have hcv := ihc.1 hpos.1 hbc
                have hxv := ihx.1 hpos.2 htru
                simp [__smtx_model_eval, hcv, hxv, __smtx_model_eval_ite]
            · simp only [Bool.and_eq_true] at hpos
              obtain ⟨bv, hbv⟩ := eval_bool hty hwV hc
              cases bv
              · simp [__smtx_model_eval, hbv, __smtx_model_eval_ite]
              · have hcu := ihc.2 hpos.1 hbv
                simp only [__smtx_model_eval, hcu, __smtx_model_eval_ite] at htru
                have hxv := ihx.1 hpos.2 htru
                simp [__smtx_model_eval, hbv, hxv, __smtx_model_eval_ite]
          | none =>
            simp only [hay] at hpos
            cases hpos
    · intro hneg htru
      rw [negInConsts] at hneg
      by_cases hnone : noneInConsts cs c = true
      · simp only [hnone, ↓reduceIte, Bool.and_eq_true] at hneg
        have hcv : __smtx_model_eval (assignModel cs v M) c = .Boolean bc :=
          (eval_noneInConsts (v := v) hu hnone).symm.trans hbc
        cases bc
        · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
          exact ihy.2 hneg.2 htru
        · simp only [__smtx_model_eval, hbc, hcv, __smtx_model_eval_ite] at htru ⊢
          exact ihx.2 hneg.1 htru
      · have hnoneF : noneInConsts cs c = false := Bool.eq_false_iff.mpr hnone
        simp only [hnoneF, Bool.false_eq_true, ↓reduceIte] at hneg
        cases hax : asBoolLit x with
        | some bx =>
          simp only [hax] at hneg
          have hxEq : x = .Boolean bx := eq_boolean_of_asBoolLit hax
          subst hxEq
          cases bx
          · simp only [Bool.and_eq_true] at hneg
            obtain ⟨bv, hbv⟩ := eval_bool hty hwV hc
            cases bv
            · simp only [__smtx_model_eval, hbv, __smtx_model_eval_ite] at htru
              have hyt := ihy.2 hneg.2 htru
              cases bc
              · simp [__smtx_model_eval, hbc, hyt, __smtx_model_eval_ite]
              · have hcon := ihc.1 hneg.1 hbc
                rw [hbv] at hcon; cases hcon
            · simp [__smtx_model_eval, hbv, __smtx_model_eval_ite] at htru
          · simp only [Bool.and_eq_true] at hneg
            obtain ⟨bv, hbv⟩ := eval_bool hty hwV hc
            cases bv
            · simp only [__smtx_model_eval, hbv, __smtx_model_eval_ite] at htru
              have hyt := ihy.2 hneg.2 htru
              cases bc
              · simp [__smtx_model_eval, hbc, hyt, __smtx_model_eval_ite]
              · simp [__smtx_model_eval, hbc, __smtx_model_eval_ite]
            · have hcu := ihc.2 hneg.1 hbv
              simp [__smtx_model_eval, hcu, __smtx_model_eval_ite]
        | none =>
          simp only [hax] at hneg
          cases hay : asBoolLit y with
          | some by0 =>
            simp only [hay] at hneg
            have hyEq : y = .Boolean by0 := eq_boolean_of_asBoolLit hay
            subst hyEq
            cases by0
            · simp only [Bool.and_eq_true] at hneg
              obtain ⟨bv, hbv⟩ := eval_bool hty hwV hc
              cases bv
              · simp [__smtx_model_eval, hbv, __smtx_model_eval_ite] at htru
              · simp only [__smtx_model_eval, hbv, __smtx_model_eval_ite] at htru
                have hcu := ihc.2 hneg.1 hbv
                have hxu := ihx.2 hneg.2 htru
                simp [__smtx_model_eval, hcu, hxu, __smtx_model_eval_ite]
            · simp only [Bool.and_eq_true] at hneg
              cases bc
              · simp [__smtx_model_eval, hbc, __smtx_model_eval_ite]
              · have hcv := ihc.1 hneg.1 hbc
                simp only [__smtx_model_eval, hcv, __smtx_model_eval_ite] at htru
                have hxu := ihx.2 hneg.2 htru
                simp [__smtx_model_eval, hbc, hxu, __smtx_model_eval_ite]
          | none =>
            simp only [hay] at hneg
            cases hneg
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

/-! ## Arbitrary-sort value definitions and mixed/stratified blocks -/

section ValueCycleBlock

/-- Name and sort of the constant introduced by a `define`, `defineGuarded`, or `defineGuardedR`
step, for any valid SMT sort (`T ≠ .None ∧ T ≠ .RegLan`). -/
def valStepConst (st : Step) : Option (native_String × SmtType) :=
  match st with
  | .define c _ | .defineGuarded c _ _ | .defineGuardedR c _ _ =>
    match __eo_to_smt c with
    | .UConst s T => if decide (T ≠ .None) && decide (T ≠ .RegLan) then some (s, T) else none
    | _ => none
  | _ => none

/-- Name and sort of the constant introduced by a value step (`valStepConst`) or a Boolean
`Enables` step (`cycleStepConst`). -/
def anyStepConst (st : Step) : Option (native_String × SmtType) :=
  match valStepConst st with
  | some p => some p
  | none => (cycleStepConst st).map (·, .Bool)

theorem step_const_eq_of_valStepConst {st : Step} {s : native_String} {T : SmtType}
    (h : valStepConst st = some (s, T)) :
    __eo_to_smt st.const = .UConst s T ∧ T ≠ .None ∧ T ≠ .RegLan := by
  cases st with
  | define c _ | defineGuarded c _ _ | defineGuardedR c _ _ =>
    simp only [valStepConst, Step.const] at h ⊢
    split at h
    · next s' T' hc =>
      by_cases hvalid : T' ≠ .None ∧ T' ≠ .RegLan
      · simp only [decide_eq_true hvalid.1, decide_eq_true hvalid.2, Bool.and_self, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hc, hvalid.1, hvalid.2⟩
      · have hf : (decide (T' ≠ .None) && decide (T' ≠ .RegLan)) = false := by
          by_cases h1 : T' = .None
          · simp [h1]
          · have h2 : T' = .RegLan := by
              by_contra h2
              exact hvalid ⟨h1, h2⟩
            simp [h2]
        simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    · cases h
  | _ => simp [valStepConst] at h

theorem step_const_eq_of_anyStepConst {st : Step} {s : native_String} {T : SmtType}
    (h : anyStepConst st = some (s, T)) : __eo_to_smt st.const = .UConst s T := by
  unfold anyStepConst at h
  cases hv : valStepConst st with
  | some p =>
    simp only [hv, Option.some.injEq] at h
    subst h
    exact (step_const_eq_of_valStepConst hv).1
  | none =>
    simp only [hv, Option.map_eq_some_iff] at h
    obtain ⟨s', hc, hp⟩ := h
    cases hp
    exact step_const_eq_of_cycleStepConst hc

/-- Extends `M` by interpreting the fresh constant of a `define`, `defineGuarded`, or
`defineGuardedR` step of any valid sort `T ≠ .None ∧ T ≠ .RegLan` by the value of its right-hand
side in `M` (for a Boolean `defineGuarded` whose guard is false, `true`, matching `Step.Only`). -/
noncomputable def assignValStep (st : Step) (M : SmtModel) : SmtModel :=
  match st with
  | .define c rhs | .defineGuardedR c _ rhs =>
    match __eo_to_smt c with
    | .UConst s T => setConst s T M (__smtx_model_eval M (__eo_to_smt rhs))
    | _ => M
  | .defineGuarded c g rhs =>
    match __eo_to_smt c with
    | .UConst s T =>
      let v := if T == .Bool && evalTruth M (__eo_to_smt g) == false
        then .Boolean true
        else __smtx_model_eval M (__eo_to_smt rhs)
      setConst s T M v
    | _ => M
  | _ => M

/-- Sequentially extends `M` with a list of value-definition steps. -/
noncomputable def assignValSteps : List Step → SmtModel → SmtModel
  | [], M => M
  | st :: sts, M => assignValSteps sts (assignValStep st M)

theorem assignValStep_reinterprets {st : Step} {s : native_String} {T : SmtType}
    (hv : valStepConst st = some (s, T)) (M : SmtModel) :
    Reinterprets st.const M (assignValStep st M) := by
  have hc := (step_const_eq_of_valStepConst hv).1
  cases st with
  | define c rhs =>
    simp only [Step.const] at hc
    simp only [assignValStep, hc]
    exact .inr ⟨s, T, _, hc, rfl⟩
  | defineGuarded c g rhs =>
    simp only [Step.const] at hc
    simp only [assignValStep, hc]
    exact .inr ⟨s, T, _, hc, rfl⟩
  | defineGuardedR c g rhs =>
    simp only [Step.const] at hc
    simp only [assignValStep, hc]
    exact .inr ⟨s, T, _, hc, rfl⟩
  | _ => simp [valStepConst] at hv

theorem eval_assignValStep_fresh {st : Step} {s : native_String} {T : SmtType}
    (hv : valStepConst st = some (s, T)) (hs : Unreserved s) (M : SmtModel) {t : SmtTerm}
    (ht : mentions s T t = false) :
    __smtx_model_eval (assignValStep st M) t = __smtx_model_eval M t := by
  rcases assignValStep_reinterprets hv M with hEq | ⟨s', T', w, hc', hM⟩
  · rw [hEq]
  · have hc := (step_const_eq_of_valStepConst hv).1
    rw [hc] at hc'
    cases hc'
    rw [hM]
    exact eval_setConst hs M w t ht

theorem keeps_assignValStep {Good : SmtModel → Prop} {st : Step} {s : native_String} {T : SmtType}
    (hv : valStepConst st = some (s, T)) (hk : KeepsConst Good st.const) {M : SmtModel}
    (hM : Good M) : Good (assignValStep st M) :=
  good_of_reinterprets hk hM (assignValStep_reinterprets hv M)

/-- A single value step whose constant has a valid sort `T ≠ .None ∧ T ≠ .RegLan` and is fresh
for `assums` and its own parts. -/
def ValStepFresh (st : Step) (assums : List Term) : Prop :=
  ∃ s T, valStepConst st = some (s, T) ∧ Unreserved s ∧
    (∀ a ∈ assums, mentions s T (__eo_to_smt a) = false) ∧
    (∀ p ∈ st.parts, mentions s T (__eo_to_smt p) = false) ∧
    (∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool)

/-- Decides `ValStepFresh`, given a set containing the names of all constants in `assums`. -/
def valStepFreshB (st : Step) (names : Std.HashSet native_String) : Bool :=
  match valStepConst st with
  | some (s, T) =>
    decide (Unreserved s) && !names.contains s &&
      st.parts.all (fun p => !mentions s T (__eo_to_smt p)) &&
      st.clauses.all (fun cl => decide (__smtx_typeof (__eo_to_smt cl) = SmtType.Bool))
  | none => false

theorem valStepFresh_of_valStepFreshB {st : Step} {names : Std.HashSet native_String}
    {assums : List Term} (hcov : NamesCover names assums) (h : valStepFreshB st names = true) :
    ValStepFresh st assums := by
  unfold valStepFreshB at h
  cases hv : valStepConst st with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨s, T⟩ := p
    simp only [hv, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨hu, hn⟩, hparts⟩, hcl⟩ := h
    refine ⟨s, T, hv, hu, fun a ha => ?_, hparts, hcl⟩
    cases hm : mentions s T (__eo_to_smt a)
    · rfl
    · rw [hcov a ha s T hm] at hn
      cases hn

/-- An acyclic sequence of arbitrary-sort (`T ≠ .None ∧ T ≠ .RegLan`) value-definition steps. -/
def ValStepsFresh : List Step → List Term → Prop
  | [], _ => True
  | st :: sts, assums => ValStepFresh st assums ∧ ValStepsFresh sts (assums ++ st.clauses)

/-- Decides `ValStepsFresh`, given a set containing the names of all constants in `assums`. -/
def valStepsFreshB : List Step → Std.HashSet native_String → Bool
  | [], _ => true
  | st :: sts, names => valStepFreshB st names && valStepsFreshB sts (addClauseNames names st.clauses)

theorem valStepsFresh_of_valStepsFreshB : ∀ {sts : List Step} {names : Std.HashSet native_String}
    {assums : List Term}, NamesCover names assums → valStepsFreshB sts names = true →
      ValStepsFresh sts assums
  | [], _, _, _, _ => trivial
  | st :: _, _, _, hcov, h => by
    simp only [valStepsFreshB, Bool.and_eq_true] at h
    exact ⟨valStepFresh_of_valStepFreshB hcov h.1,
      valStepsFresh_of_valStepsFreshB (namesCover_append hcov st.clauses) h.2⟩

/-- Soundness of `assignValStep` for any valid sort `T ≠ .None ∧ T ≠ .RegLan`. -/
theorem assignValStep_sat_only (hty : LogosTyping) {st : Step} {s : native_String} {T : SmtType}
    (hv : valStepConst st = some (s, T)) (hs : Unreserved s)
    (hparts : ∀ p ∈ st.parts, mentions s T (__eo_to_smt p) = false)
    (hclTy : ∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool)
    {M : SmtModel} (hwf : model_wf M) :
    model_wf (assignValStep st M) ∧
      (∀ cl ∈ st.clauses, __smtx_model_eval (assignValStep st M) (__eo_to_smt cl) = .Boolean true) ∧
      st.Only (assignValStep st M) := by
  have hc := (step_const_eq_of_valStepConst hv).1
  cases st with
  | define c rhs =>
    simp only [Step.const] at hc
    have hcl := hclTy (Extend.mkEq c rhs) (by simp [Step.clauses])
    rw [eo_to_smt_mkEq, hc] at hcl
    obtain ⟨hr, hne⟩ := typeof_eq_bool hcl
    rw [typeof_uconst hne] at hr hne
    obtain ⟨hvR, hcan⟩ := hty.1 M _ hwf (by rw [hr]; exact hne)
    rw [hr] at hvR
    have hrM : mentions s T (__eo_to_smt rhs) = false := hparts rhs (by simp [Step.parts])
    have hdef := define_sat (cs := []) hs hwf (by simp) hrM hvR hcan
    simp only [assignValStep, hc]
    refine ⟨hdef.1, fun cl hcl' => ?_, trivial⟩
    simp only [Step.clauses, List.mem_singleton] at hcl'
    subst hcl'
    rw [eo_to_smt_mkEq, hc]
    exact hdef.2.2
  | defineGuarded c g rhs =>
    simp only [Step.const] at hc
    have hcl := hclTy (Extend.mkImp g (Extend.mkEq c rhs)) (by simp [Step.clauses])
    rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc] at hcl
    obtain ⟨hgb, heqb⟩ := typeof_imp_bool hcl
    obtain ⟨hr, hne⟩ := typeof_eq_bool heqb
    have hT : __smtx_typeof (SmtTerm.UConst s T) = T := typeof_uconst hne
    rw [hT] at hr hne
    obtain ⟨hvR, hcan⟩ := hty.1 M _ hwf (by rw [hr]; exact hne)
    rw [hr] at hvR
    have hgB := eval_bool hty hwf hgb
    have hgM : mentions s T (__eo_to_smt g) = false := hparts g (by simp [Step.parts])
    have hrM : mentions s T (__eo_to_smt rhs) = false := hparts rhs (by simp [Step.parts])
    by_cases hTB : T = .Bool
    · subst hTB
      by_cases hgF : evalTruth M (__eo_to_smt g) = false
      · have hgf : __smtx_model_eval M (__eo_to_smt g) = .Boolean false :=
          (evalTruth_eq_false_iff hty hwf hgb).mp hgF
        simp only [assignValStep, hc]
        have hif : (if (SmtType.Bool == SmtType.Bool && evalTruth M (__eo_to_smt g) == false) = true
            then SmtValue.Boolean true else __smtx_model_eval M (__eo_to_smt rhs)) =
            SmtValue.Boolean true := by simp [hgF]
        rw [hif]
        refine ⟨wf_setConst_bool hwf true, fun cl hcl' => ?_, fun _ _ => by rw [hc, eval_setConst_self]⟩
        simp only [Step.clauses, List.mem_singleton] at hcl'
        subst hcl'
        rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
        have hg' : __smtx_model_eval (setConst s .Bool M (.Boolean true)) (__eo_to_smt g) =
            .Boolean false := (eval_setConst hs M _ _ hgM).trans hgf
        simp only [__smtx_model_eval, hg']
        obtain ⟨br, hbr⟩ := eval_eq_bool'
          (native_model_lookup (setConst s .Bool M (.Boolean true)) s .Bool)
          (__smtx_model_eval (setConst s .Bool M (.Boolean true)) (__eo_to_smt rhs))
        rw [hbr]; cases br <;> rfl
      · have hgT : evalTruth M (__eo_to_smt g) = true := by
          cases h : evalTruth M (__eo_to_smt g)
          · exact absurd h hgF
          · rfl
        simp only [assignValStep, hc]
        have hif : (if (SmtType.Bool == SmtType.Bool && evalTruth M (__eo_to_smt g) == false) = true
            then SmtValue.Boolean true else __smtx_model_eval M (__eo_to_smt rhs)) =
            __smtx_model_eval M (__eo_to_smt rhs) := by simp [hgT]
        rw [hif]
        have hdg := define_guarded_sat (cs := []) hs hwf (by simp) hrM hvR hcan hgM hgB
        refine ⟨hdg.1, fun cl hcl' => ?_, fun _ hgf => ?_⟩
        · simp only [Step.clauses, List.mem_singleton] at hcl'
          subst hcl'
          rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
          exact hdg.2.2
        · have hgF' : __smtx_model_eval M (__eo_to_smt g) = .Boolean false :=
            (eval_setConst hs M _ _ hgM).symm.trans hgf
          rw [evalTruth_eq_true_iff.mp hgT] at hgF'
          cases hgF'
    · have hbeq : (T == .Bool) = false := beq_false_of_ne hTB
      simp only [assignValStep, hc]
      have hif : (if (T == SmtType.Bool && evalTruth M (__eo_to_smt g) == false) = true
          then SmtValue.Boolean true else __smtx_model_eval M (__eo_to_smt rhs)) =
          __smtx_model_eval M (__eo_to_smt rhs) := by simp [hbeq]
      rw [hif]
      have hdg := define_guarded_sat (cs := []) hs hwf (by simp) hrM hvR hcan hgM hgB
      refine ⟨hdg.1, fun cl hcl' => ?_, fun hBool => ?_⟩
      · simp only [Step.clauses, List.mem_singleton] at hcl'
        subst hcl'
        rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
        exact hdg.2.2
      · rw [hc, hT] at hBool
        exact absurd hBool hTB
  | defineGuardedR c g rhs =>
    simp only [Step.const] at hc
    have hcl := hclTy (Extend.mkImp g (Extend.mkEq rhs c)) (by simp [Step.clauses])
    rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc] at hcl
    obtain ⟨hgb, heqb⟩ := typeof_imp_bool hcl
    obtain ⟨hr, hne⟩ := typeof_eq_bool heqb
    rw [typeof_uconst (by rw [hr]; exact hne)] at hr
    obtain ⟨hvR, hcan⟩ := hty.1 M _ hwf hne
    rw [← hr] at hvR
    have hgB := eval_bool hty hwf hgb
    have hgM : mentions s T (__eo_to_smt g) = false := hparts g (by simp [Step.parts])
    have hrM : mentions s T (__eo_to_smt rhs) = false := hparts rhs (by simp [Step.parts])
    have hdg := define_guarded_sat (cs := []) hs hwf (by simp) hrM hvR hcan hgM hgB
    simp only [assignValStep, hc]
    have h1 := eval_setConst_self M (s := s) (T := T) (__smtx_model_eval M (__eo_to_smt rhs))
    have h2 := eval_setConst hs M (__smtx_model_eval M (__eo_to_smt rhs)) _ hrM
    refine ⟨hdg.1, fun cl hcl' => ?_, ?_⟩
    · simp only [Step.clauses, List.mem_singleton] at hcl'
      subst hcl'
      rw [eo_to_smt_mkImp, eo_to_smt_mkEq, hc]
      have key := hdg.2.2
      simp only [__smtx_model_eval] at key h1 ⊢
      rw [h1, h2] at key ⊢
      exact key
    · -- the constant has the value of its right-hand side everywhere (`Step.Only`)
      show __smtx_model_eval _ (__eo_to_smt rhs) = __smtx_model_eval _ (__eo_to_smt c)
      rw [hc]
      simp only [__smtx_model_eval] at h1 ⊢
      rw [h1, h2]
  | _ => simp [valStepConst] at hv

/-- Extending a model with a single fresh arbitrary-sort value step preserves `Good`, `Satisfies`,
and `SemOnly` of the step (and of all earlier steps via `semOnly_setConst`). -/
theorem extend_sat_val_step (hty : LogosTyping) {Good : SmtModel → Prop}
    {st : Step} {assums : List Term} (hfresh : ValStepFresh st assums)
    (hkeep : KeepsConst Good st.const) {M : SmtModel} (hgood : Good M) (hsat : Satisfies M assums) :
    Good (assignValStep st M) ∧
      Satisfies (assignValStep st M) (assums ++ st.clauses) ∧
      st.Only (assignValStep st M) := by
  obtain ⟨s, T, hv, hu, hfa, hparts, hclTy⟩ := hfresh
  have ⟨hw', hcls, honly⟩ := assignValStep_sat_only hty hv hu hparts hclTy hsat.1
  refine ⟨keeps_assignValStep hv hkeep hgood, ⟨hw', fun t ht => ?_⟩, honly⟩
  rcases List.mem_append.mp ht with ht | ht
  · rw [eval_assignValStep_fresh hv hu M (hfa t ht)]
    exact hsat.2 t ht
  · exact hcls t ht

/-- Extending a model with an acyclic sequence of arbitrary-sort (`T ≠ .None ∧ T ≠ .RegLan`) value
steps yields a model satisfying all assumptions and step clauses and `Step.Only` for every step. -/
theorem extend_sat_val_steps (hty : LogosTyping) {Good : SmtModel → Prop} :
    ∀ {valSteps : List Step} {assums : List Term},
      ValStepsFresh valSteps assums →
      (∀ st ∈ valSteps, KeepsConst Good st.const) →
      ∀ {M : SmtModel}, Good M → Satisfies M assums →
        Good (assignValSteps valSteps M) ∧
        Satisfies (assignValSteps valSteps M) (assums ++ valSteps.flatMap Step.clauses) ∧
        (∀ st ∈ valSteps, st.Only (assignValSteps valSteps M))
  | [], assums, _, _, M, hgood, hsat =>
    ⟨hgood, by simpa [assignValSteps] using hsat, fun _ h => absurd h List.not_mem_nil⟩
  | st :: sts, assums, ⟨hfs, hfss⟩, hk, M, hgood, hsat => by
    have ⟨hg1, hs1, ho1⟩ := extend_sat_val_step hty hfs (hk st List.mem_cons_self) hgood hsat
    have ⟨hg2, hs2, hos⟩ := extend_sat_val_steps hty hfss
      (fun st' h' => hk st' (List.mem_cons_of_mem _ h')) hg1 hs1
    refine ⟨hg2, by simpa [assignValSteps, List.flatMap_cons, List.append_assoc] using hs2, fun st' h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · -- `st'.Only` is preserved by all subsequent value steps since its clauses are in `assums ++ st'.clauses`.
      suffices hpres : ∀ (rest : List Step) (A : List Term) (M0 : SmtModel),
          ValStepsFresh rest A → (∀ cl ∈ st'.clauses, cl ∈ A) → st'.Only M0 →
          st'.Only (assignValSteps rest M0) from
        hpres sts (assums ++ st'.clauses) (assignValStep st' M) hfss
          (fun cl hcl => List.mem_append_right _ hcl) ho1
      intro rest
      induction rest with
      | nil => intro _ _ _ _ ho; exact ho
      | cons r rs ih =>
        intro A M0 hfr hsub ho
        obtain ⟨⟨sr, Tr, hvr, hur, hfar, _, _⟩, hfrs⟩ := hfr
        have hkeepO : st'.Only (assignValStep r M0) := by
          rcases assignValStep_reinterprets hvr M0 with hEq | ⟨s', T', w, hcr, hMr⟩
          · rw [hEq]; exact ho
          · have hcr' := (step_const_eq_of_valStepConst hvr).1
            rw [hcr] at hcr'
            cases hcr'
            rw [hMr]
            exact Step.only_setConst hsub hur hfar w ho
        exact ih (A ++ r.clauses) (assignValStep r M0) hfrs
          (fun cl hcl => List.mem_append_left _ (hsub cl hcl)) hkeepO
    · exact hos st' h'

theorem valStep_only_eq_semOnly {means : Term → SmtModel → Prop} {st : Step} {s : native_String}
    {T : SmtType} (hv : valStepConst st = some (s, T)) {M : SmtModel} :
    SemOnly means st M ↔ st.Only M := by
  cases st with
  | enables _ _ => cases hv
  | _ => exact Iff.rfl

theorem means_assignValSteps_invar {means : Term → SmtModel → Prop} {c : Term} :
    ∀ {valSteps : List Step} {assums : List Term},
      ValStepsFresh valSteps assums → MeansKeeps means c assums →
      ∀ M, (means c (assignValSteps valSteps M) ↔ means c M)
  | [], _, _, _, _ => Iff.rfl
  | st :: sts, assums, ⟨⟨s, T, hv, hu, hfa, _, _⟩, hfss⟩, hmk, M => by
    have hstep : means c (assignValStep st M) ↔ means c M := by
      rcases assignValStep_reinterprets hv M with hEq | ⟨s', T', w, hc', hM⟩
      · rw [hEq]
      · have hc := (step_const_eq_of_valStepConst hv).1
        rw [hc] at hc'
        cases hc'
        rw [hM]
        exact hmk M s T w hu hfa
    exact (means_assignValSteps_invar hfss (hmk.mono fun a ha => List.mem_append_left _ ha)
      (assignValStep st M)).trans hstep

theorem eval_assignValSteps_fresh_name {s : native_String} {T : SmtType} :
    ∀ {valSteps : List Step} {assums : List Term},
      ValStepsFresh valSteps assums →
      (∀ st ∈ valSteps, ∀ s' T', valStepConst st = some (s', T') → s' ≠ s) →
      ∀ M, __smtx_model_eval (assignValSteps valSteps M) (.UConst s T) =
        __smtx_model_eval M (.UConst s T)
  | [], _, _, _, _ => rfl
  | st :: sts, assums, ⟨⟨s', T', hv, hu, _, _, _⟩, hfss⟩, hne, M => by
    have hns : s' ≠ s := hne st List.mem_cons_self s' T' hv
    have hm : mentions s' T' (.UConst s T) = false := by
      simp [mentions, Ne.symm hns]
    rw [assignValSteps, eval_assignValSteps_fresh_name hfss
      (fun st0 h0 => hne st0 (List.mem_cons_of_mem _ h0)),
      eval_assignValStep_fresh hv hu M hm]

/-- Simultaneous arbitrary-sort value and Boolean block freshness: `valSteps` is an acyclic list
of value definitions of any valid sorts `T ≠ .None ∧ T ≠ .RegLan` (which may mention the Boolean
constants `cs` of `boolSteps`), and `boolSteps` introduces distinct Boolean constants `cs` fresh
for `assums` and disjoint from `valSteps`. -/
def ValBoolBlockFresh (valSteps boolSteps : List Step) (assums : List Term) : Prop :=
  let cs := boolSteps.filterMap cycleStepConst
  cs.length = boolSteps.length ∧ cs.Nodup ∧
    ValStepsFresh valSteps assums ∧
    (∀ st ∈ valSteps, ∀ s T, valStepConst st = some (s, T) → s ∉ cs) ∧
    (∀ st ∈ boolSteps, ∃ s, cycleStepConst st = some s ∧ Unreserved s ∧
      (∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) ∧
      (∀ cl ∈ st.clauses, __smtx_typeof (__eo_to_smt cl) = SmtType.Bool))

/-- Operator for a simultaneous value+Boolean block: evaluates Boolean step `i` in the model
obtained by assigning `v` to `cs` and then extending with `valSteps`. -/
noncomputable def valBoolOp (sem : Term → Bool) (M : SmtModel)
    (means : Term → SmtModel → Prop) [DecidablePred (fun c => means c M)]
    (valSteps boolSteps : List Step)
    (hlen : (boolSteps.filterMap cycleStepConst).length = boolSteps.length)
    (v : Fin (boolSteps.filterMap cycleStepConst).length → Bool)
    (i : Fin (boolSteps.filterMap cycleStepConst).length) : Bool :=
  let cs := boolSteps.filterMap cycleStepConst
  let M' := assignValSteps valSteps (assignModel cs v M)
  match boolSteps[i.1]'(hlen ▸ i.isLt) with
  | .define _ rhs => evalTruth M' (__eo_to_smt rhs)
  | .defineGuarded _ g rhs =>
    if evalTruth M' (__eo_to_smt g) then evalTruth M' (__eo_to_smt rhs) else true
  | .enables c bs =>
    if sem c then decide (means c M) else bs.any fun b => evalTruth M' (__eo_to_smt b)
  | _ => false

/-- General simultaneous value-and-Boolean cycle theorem: supports arbitrary valid sorts
(`T ≠ .None ∧ T ≠ .RegLan`) in `valSteps` interleaved with or feeding into `boolSteps` (including
non-call `Enables` targets and semantic call targets), whenever the combined finite operator
`valBoolOp` is monotone on `Fin cs.length → Bool`. -/
theorem extend_sat_val_bool_block (hty : LogosTyping) {Good : SmtModel → Prop}
    {sem : Term → Bool} {means : Term → SmtModel → Prop}
    {valSteps boolSteps : List Step} {assums : List Term}
    (hfresh : ValBoolBlockFresh valSteps boolSteps assums)
    (hkeepV : ∀ st ∈ valSteps, KeepsConst Good st.const)
    (hkeepB : ∀ st ∈ boolSteps, KeepsConst Good st.const)
    (hmk : ∀ c bs, Step.enables c bs ∈ boolSteps → sem c = true → MeansKeeps means c assums)
    (hbs : ∀ c bs, Step.enables c bs ∈ boolSteps → sem c = false → ∀ M', means c M' ↔
      ∃ b ∈ bs, __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true)
    (hbl : ∀ M', Good M' → Satisfies M' (assums ++ valSteps.flatMap Step.clauses) →
      (∀ st ∈ valSteps, st.Only M') →
      (∀ st ∈ boolSteps, match st with
        | .enables _ _ => SemOnly means st M'
        | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
          st.Only M') →
      ∀ c bs, Step.enables c bs ∈ boolSteps → sem c = true → ∀ b ∈ bs,
        __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true → means c M')
    {M : SmtModel} (hgood : Good M) (hsat : Satisfies M assums)
    (hmono : ∀ [DecidablePred (fun c => means c M)],
      MonotoneFn (valBoolOp sem M means valSteps boolSteps hfresh.1)) :
    ∃ M', Good M' ∧
      Satisfies M' (assums ++ valSteps.flatMap Step.clauses ++ boolSteps.flatMap Step.clauses) ∧
      (∀ st ∈ valSteps, st.Only M') ∧
      (∀ st ∈ boolSteps, SemOnly means st M') := by
  classical
  obtain ⟨hlen, hnd, hvf, hdisj, hall⟩ := hfresh
  let cs := boolSteps.filterMap cycleStepConst
  have hcsU : ∀ s ∈ cs, Unreserved s ∧ ∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false := by
    intro s hs
    obtain ⟨st, hst, hsc⟩ := List.mem_filterMap.mp hs
    obtain ⟨s', hsc', hu, ha, _⟩ := hall st hst
    rw [hsc'] at hsc; cases hsc; exact ⟨hu, ha⟩
  let F : (Fin cs.length → Bool) → (Fin cs.length → Bool) :=
    valBoolOp sem M means valSteps boolSteps hlen
  let vStar := lfp F
  have hfix : F vStar = vStar := lfp_is_fixpoint hmono
  let M0 := assignModel cs vStar M
  have hgood0 : Good M0 := by
    refine keeps_assignModel cs vStar ?_ hgood
    intro s hs
    obtain ⟨st, hst, hsc⟩ := List.mem_filterMap.mp hs
    obtain ⟨s', hsc', _, _, _⟩ := hall st hst
    rw [hsc'] at hsc; cases hsc
    exact fun M' v' hM' => hkeepB st hst s .Bool (step_const_eq_of_cycleStepConst hsc') M' v' hM'
  have hsat0 : Satisfies M0 assums := satisfies_assignModel hcsU hsat
  let M' := assignValSteps valSteps M0
  have ⟨hgood', hsatV, hvalOnly⟩ := extend_sat_val_steps hty hvf hkeepV hgood0 hsat0
  have hw' : model_wf M' := hsatV.1
  have hmeans_invar : ∀ (c : Term) (bs : List Term), Step.enables c bs ∈ boolSteps →
      sem c = true → (means c M' ↔ means c M) := by
    intro c bs hmem hsem
    have hmkC := hmk c bs hmem hsem
    have h1 : means c M' ↔ means c M0 := means_assignValSteps_invar hvf hmkC M0
    have h2 : means c M0 ↔ means c M := by
      suffices h : ∀ (cs' : List native_String) (v : Fin cs'.length → Bool) (M1 : SmtModel),
          (∀ s ∈ cs', Unreserved s ∧ ∀ a ∈ assums, mentions s .Bool (__eo_to_smt a) = false) →
          (means c (assignModel cs' v M1) ↔ means c M1) from h cs vStar M hcsU
      intro cs'
      induction cs' with
      | nil => intro _ _ _; exact Iff.rfl
      | cons s ss ih =>
        intro v M1 hf
        have hs := hf s List.mem_cons_self
        rw [assignModel, hmkC _ s .Bool (.Boolean (v 0)) hs.1 hs.2]
        exact ih (fun j => v j.succ) M1 fun s' hs' => hf s' (List.mem_cons_of_mem _ hs')
    exact h1.trans h2
  have hPre : ∀ st ∈ boolSteps, match st with
      | .enables _ _ => SemOnly means st M'
      | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
        st.Only M' := by
    intro st hst
    obtain ⟨i, rfl⟩ := block_step_idx hlen hst
    have hiLen : i.1 < boolSteps.length := hlen ▸ i.isLt
    obtain ⟨s, hsc, hcsi⟩ := block_const_mem hlen hiLen
    have hc := step_const_eq_of_cycleStepConst hsc
    have hcsi' : cs[i.1]'i.isLt = s := hcsi i.isLt
    have hval : __smtx_model_eval M' (__eo_to_smt (boolSteps[i.1]'hiLen).const) =
        .Boolean (vStar i) := by
      rw [hc]
      have hpres := eval_assignValSteps_fresh_name (s := s) (T := .Bool) hvf
        (fun st0 h0 s' T' hv' heq => hdisj st0 h0 s' T' hv'
          (by rw [heq, ← hcsi']; exact List.getElem_mem i.isLt))
        M0
      exact hpres.trans (by simpa [M0, hcsi'] using eval_assignModel_at cs vStar M hnd i)
    have hvi : F vStar i = vStar i := congrFun hfix i
    obtain ⟨_, _, _, _, hclTy⟩ := hall _ hst
    cases hbt : boolSteps[i.1]'hiLen <;> simp only [hbt, Step.const] at hc hval hsc hclTy
    case define c rhs =>
      have htyStep := cycle_typeof_define hsc hclTy
      have heqB : evalTruth M' (__eo_to_smt rhs) = vStar i := by
        simpa [F, valBoolOp, hbt, M', M0] using hvi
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
        simpa [F, valBoolOp, hbt, M', M0] using hvi
      refine ⟨fun cl hcl => ?_, ?_⟩
      · simp only [Step.clauses, List.mem_singleton] at hcl
        subst hcl
        rw [eo_to_smt_mkImp, eo_to_smt_mkEq]
        cases hg : evalTruth M' (__eo_to_smt g)
        · have hgF := (evalTruth_eq_false_iff hty hw' htyStep.1).mp hg
          simp only [__smtx_model_eval, hgF]
          obtain ⟨br, hbr⟩ := eval_eq_bool' (__smtx_model_eval M' (__eo_to_smt c))
            (__smtx_model_eval M' (__eo_to_smt rhs))
          rw [hbr]; cases br <;> rfl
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
      have hst' : Step.enables c bs ∈ boolSteps := hbt ▸ hst
      cases hsem : sem c
      · have heqE : bs.any (fun b => evalTruth M' (__eo_to_smt b)) = vStar i := by
          simpa [F, valBoolOp, hbt, M', M0, hsem] using hvi
        simp only [SemOnly, hval, ← heqE, SmtValue.Boolean.injEq, List.any_eq_true,
          evalTruth_eq_true_iff]
        exact (hbs c bs hst' hsem M').symm
      · have heqD : decide (means c M) = vStar i := by
          simpa [F, valBoolOp, hbt, M', M0, hsem] using hvi
        simp only [SemOnly, hval, ← heqD, SmtValue.Boolean.injEq, decide_eq_true_eq]
        exact (hmeans_invar c bs hst' hsem).symm
    all_goals simp [cycleStepConst] at hsc
  have hclEnab : ∀ c bs, Step.enables c bs ∈ boolSteps → ∀ cl ∈ (Step.enables c bs).clauses,
      __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true := by
    intro c bs hst cl hcl
    simp only [Step.clauses, List.mem_map] at hcl
    obtain ⟨b, hb, rfl⟩ := hcl
    obtain ⟨_, _, _, _, hclTy⟩ := hall _ hst
    have himpBool : __smtx_typeof (__eo_to_smt (Extend.mkImp b c)) = SmtType.Bool :=
      hclTy (Extend.mkImp b c) (by simp only [Step.clauses, List.mem_map]; exact ⟨b, hb, rfl⟩)
    have hsem := hPre _ hst
    simp only [SemOnly] at hsem
    exact enables_fact_of_means hty hw' himpBool hsem
      (fun hbv => by
        cases hs : sem c
        · exact (hbs c bs hst hs M').mpr ⟨b, hb, hbv⟩
        · exact hbl M' hgood' hsatV hvalOnly hPre c bs hst hs b hb hbv)
  refine ⟨M', hgood', ⟨hw', fun t ht => ?_⟩, hvalOnly, ?_⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact hsatV.2 t ht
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
        obtain ⟨_, hsc, _⟩ := hall st hst
        simp [hbt, cycleStepConst] at hsc
  · intro st hst
    have hpr := hPre st hst
    cases st <;> first | exact hpr.2 | exact hpr

/-- Stratified arbitrary-sort value-then-Boolean block: `valSteps` introduces values of any valid
sorts (`T ≠ .None ∧ T ≠ .RegLan`) before `boolSteps`, so `boolSteps` may mention them in arbitrary
positions (equalities, negations, arithmetic, `ite` conditions, applications) while remaining
monotone in its own Boolean constants. -/
theorem extend_sat_stratified_val_bool (hty : LogosTyping) {Good : SmtModel → Prop}
    {sem : Term → Bool} {means : Term → SmtModel → Prop}
    {valSteps boolSteps : List Step} {assums : List Term}
    (hvf : ValStepsFresh valSteps assums)
    (hbf : BlockFresh sem boolSteps (assums ++ valSteps.flatMap Step.clauses))
    (hkeepV : ∀ st ∈ valSteps, KeepsConst Good st.const)
    (hkeepB : ∀ st ∈ boolSteps, KeepsConst Good st.const)
    (hmk : ∀ c bs, Step.enables c bs ∈ boolSteps → sem c = true →
      MeansKeeps means c (assums ++ valSteps.flatMap Step.clauses))
    (hbs : ∀ c bs, Step.enables c bs ∈ boolSteps → sem c = false → ∀ M', means c M' ↔
      ∃ b ∈ bs, __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true)
    (hbl : ∀ M', Good M' → Satisfies M' (assums ++ valSteps.flatMap Step.clauses) →
      (∀ st ∈ valSteps, st.Only M') →
      (∀ st ∈ boolSteps, match st with
        | .enables _ _ => SemOnly means st M'
        | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
          st.Only M') →
      ∀ c bs, Step.enables c bs ∈ boolSteps → sem c = true → ∀ b ∈ bs,
        __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true → means c M')
    {M : SmtModel} (hgood : Good M) (hsat : Satisfies M assums) :
    ∃ M', Good M' ∧
      Satisfies M' (assums ++ valSteps.flatMap Step.clauses ++ boolSteps.flatMap Step.clauses) ∧
      (∀ st ∈ valSteps, st.Only M') ∧
      (∀ st ∈ boolSteps, SemOnly means st M') := by
  have ⟨hg1, hs1, ho1⟩ := extend_sat_val_steps hty hvf hkeepV hgood hsat
  obtain ⟨M', ⟨hg', ho1'⟩, hs', ho2⟩ := extend_sat_block hty
    (Good := fun M0 => Good M0 ∧ ∀ st ∈ valSteps, st.Only M0)
    (sem := sem) (means := means) hbf
    (by
      intro st hst s T hc M0 v ⟨hM0, ho0⟩
      obtain ⟨s', hs', hu, ha, _, _⟩ := hbf.2.2 st hst
      have hc' := step_const_eq_of_cycleStepConst hs'
      rw [hc] at hc'; cases hc'
      refine ⟨hkeepB st hst s .Bool hc M0 v hM0, fun st0 h0 => ?_⟩
      exact Step.only_setConst (fun cl hcl => List.mem_append_right _ (List.mem_flatMap.mpr ⟨st0, h0, hcl⟩))
        hu ha v (ho0 st0 h0))
    hmk hbs
    (fun M' ⟨hM', ho0⟩ hsat' hpre => hbl M' hM' hsat' ho0 hpre)
    ⟨hg1, ho1⟩ hs1
  exact ⟨M', hg', hs', ho1', ho2⟩

/-! ## Alternating strata of arbitrary-sort values and monotone Boolean blocks -/

/-- A stratum of a mixed block: either a single value definition (`define`, `defineGuarded`, or
`defineGuardedR`) of any valid sort `T ≠ .None ∧ T ≠ .RegLan`, or a monotone Boolean block
(`BlockFresh`) whose expressions may mention constants from all earlier strata in any position. -/
inductive BlockStratum where
  | val (st : Step)
  | bool (sts : List Step)

/-- The steps contained in a stratum. -/
def BlockStratum.steps : BlockStratum → List Step
  | .val st => [st]
  | .bool sts => sts

/-- Freshness of a sequence of alternating arbitrary-sort value and monotone Boolean strata. -/
def StrataFresh (sem : Term → Bool) : List BlockStratum → List Term → Prop
  | [], _ => True
  | .val st :: rest, assums =>
    ValStepFresh st assums ∧ StrataFresh sem rest (assums ++ st.clauses)
  | .bool sts :: rest, assums =>
    BlockFresh sem sts assums ∧ StrataFresh sem rest (assums ++ sts.flatMap Step.clauses)

/-- Decides `StrataFresh`, given a set containing the names of all constants in `assums`. -/
def strataFreshB (sem : Term → Bool) : List BlockStratum → Std.HashSet native_String → Bool
  | [], _ => true
  | .val st :: rest, names =>
    valStepFreshB st names && strataFreshB sem rest (addClauseNames names st.clauses)
  | .bool sts :: rest, names =>
    blockFreshB sem sts names && strataFreshB sem rest (addClauseNames names (sts.flatMap Step.clauses))

theorem strataFresh_of_strataFreshB {sem : Term → Bool} :
    ∀ {strata : List BlockStratum} {names : Std.HashSet native_String} {assums : List Term},
      NamesCover names assums → strataFreshB sem strata names = true → StrataFresh sem strata assums
  | [], _, _, _, _ => trivial
  | .val st :: _, _, _, hcov, h => by
    simp only [strataFreshB, Bool.and_eq_true] at h
    exact ⟨valStepFresh_of_valStepFreshB hcov h.1,
      strataFresh_of_strataFreshB (namesCover_append hcov st.clauses) h.2⟩
  | .bool sts :: _, _, _, hcov, h => by
    simp only [strataFreshB, Bool.and_eq_true] at h
    exact ⟨blockFresh_of_blockFreshB hcov h.1,
      strataFresh_of_strataFreshB (namesCover_append hcov (sts.flatMap Step.clauses)) h.2⟩

/-- Each semantic `Enables` target in a `.bool` stratum depends only on constants of the clauses
before its stratum. -/
def StrataMeansKeeps (sem : Term → Bool) (means : Term → SmtModel → Prop) :
    List BlockStratum → List Term → Prop
  | [], _ => True
  | .val st :: rest, assums => StrataMeansKeeps sem means rest (assums ++ st.clauses)
  | .bool sts :: rest, assums =>
    (∀ c bs, Step.enables c bs ∈ sts → sem c = true → MeansKeeps means c assums) ∧
      StrataMeansKeeps sem means rest (assums ++ sts.flatMap Step.clauses)

/-- What a semantic `Enables` target of each `.bool` stratum asks of the models of its stratum: that
its meaning holds where one of its blockers does, in a model that `Good` selects, of the clauses
`assums` before the stratum, where the steps `done` before it have their meanings, and the steps of
the stratum theirs. -/
def StrataBl (sem : Term → Bool) (means : Term → SmtModel → Prop) (Good : SmtModel → Prop) :
    List BlockStratum → List Step → List Term → Prop
  | [], _, _ => True
  | .val st :: rest, done, assums => StrataBl sem means Good rest (done ++ [st]) (assums ++ st.clauses)
  | .bool sts :: rest, done, assums =>
    (∀ M', Good M' → (∀ st ∈ done, SemOnly means st M') → Satisfies M' assums →
      (∀ st ∈ sts, match st with
        | .enables _ _ => SemOnly means st M'
        | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
          st.Only M') →
      ∀ c bs, Step.enables c bs ∈ sts → sem c = true → ∀ b ∈ bs,
        __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true → means c M') ∧
    StrataBl sem means Good rest (done ++ sts) (assums ++ sts.flatMap Step.clauses)

/-- Extends a model across an arbitrary sequence of alternating arbitrary-sort value definitions
(`T ≠ .None ∧ T ≠ .RegLan`) and monotone Boolean blocks (including non-call `Enables` targets and
semantic call targets). -/
theorem extend_sat_strata (hty : LogosTyping) {Good : SmtModel → Prop}
    {sem : Term → Bool} {means : Term → SmtModel → Prop} :
    ∀ {strata : List BlockStratum} {done : List Step} {assums : List Term},
      StrataFresh sem strata assums →
      (∀ st ∈ done, ∀ cl ∈ st.clauses, cl ∈ assums) →
      (∀ st ∈ done, SemKept means st assums) →
      (∀ st ∈ strata.flatMap BlockStratum.steps, KeepsConst Good st.const) →
      (∀ sts, BlockStratum.bool sts ∈ strata → ∀ c bs, Step.enables c bs ∈ sts → bs ≠ []) →
      StrataMeansKeeps sem means strata assums →
      (∀ sts, BlockStratum.bool sts ∈ strata → ∀ c bs, Step.enables c bs ∈ sts → sem c = false →
        ∀ M', means c M' ↔ ∃ b ∈ bs, __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true) →
      StrataBl sem means Good strata done assums →
      ∀ {M : SmtModel}, Good M → Satisfies M assums → (∀ st ∈ done, SemOnly means st M) →
        ∃ M', Good M' ∧
          Satisfies M' (assums ++ (strata.flatMap BlockStratum.steps).flatMap Step.clauses) ∧
          (∀ st ∈ done ++ strata.flatMap BlockStratum.steps, SemOnly means st M')
  | [], _, assums, _, _, _, _, _, _, _, _, M, hgood, hsat, hdone =>
    ⟨M, hgood, by simpa using hsat, fun st h => hdone st (by simpa using h)⟩
  | .val st :: rest, done, assums, ⟨hfs, hrest⟩, hsub, hkept, hk, hne, hmk, hbs, hbl,
      M, hgood, hsat, hdone => by
    have hkSt : KeepsConst Good st.const := hk st (by simp [BlockStratum.steps])
    have ⟨hg1, hs1, ho1⟩ := extend_sat_val_step hty hfs hkSt hgood hsat
    obtain ⟨s, T, hv, hu, hfa, _, _⟩ := hfs
    have hdone1 : ∀ st0 ∈ done ++ [st], SemOnly means st0 (assignValStep st M) := by
      intro st0 h0
      rcases List.mem_append.mp h0 with h0 | h0
      · rcases assignValStep_reinterprets hv M with hEq | ⟨s', T', w, hc', hM'⟩
        · rw [hEq]; exact hdone st0 h0
        · have hc := (step_const_eq_of_valStepConst hv).1
          rw [hc] at hc'; cases hc'
          rw [hM']
          exact semOnly_setConst (hsub st0 h0) (hkept st0 h0) hu hfa w (hdone st0 h0)
      · rw [List.mem_singleton.mp h0]
        exact (valStep_only_eq_semOnly hv).mpr ho1
    have hsub1 : ∀ st0 ∈ done ++ [st], ∀ cl ∈ st0.clauses, cl ∈ assums ++ st.clauses := by
      intro st0 h0 cl hcl
      rcases List.mem_append.mp h0 with h0 | h0
      · exact List.mem_append_left _ (hsub st0 h0 cl hcl)
      · rw [List.mem_singleton.mp h0] at hcl
        exact List.mem_append_right _ hcl
    have hkept1 : ∀ st0 ∈ done ++ [st], SemKept means st0 (assums ++ st.clauses) := by
      intro st0 h0
      rcases List.mem_append.mp h0 with h0 | h0
      · exact (hkept st0 h0).mono fun a ha => List.mem_append_left _ ha
      · rw [List.mem_singleton.mp h0]
        cases st with
        | enables _ _ => cases hv
        | _ => exact trivial
    obtain ⟨M', hg', hs', ho'⟩ := extend_sat_strata hty hrest hsub1 hkept1
      (fun st0 h0 => hk st0 (by simp only [List.flatMap_cons, List.mem_append]; exact .inr h0))
      (fun sts hsts => hne sts (List.mem_cons_of_mem _ hsts))
      hmk
      (fun sts hsts => hbs sts (List.mem_cons_of_mem _ hsts))
      hbl
      hg1 hs1 hdone1
    exact ⟨M', hg', by simpa [BlockStratum.steps, List.flatMap_append, List.append_assoc] using hs',
      fun st0 h0 => ho' st0 (by simpa [BlockStratum.steps, List.append_assoc] using h0)⟩
  | .bool sts :: rest, done, assums, ⟨hbf, hrest⟩, hsub, hkept, hk, hne, ⟨hmk0, hmkR⟩, hbs, ⟨hbl0, hblR⟩,
      M, hgood, hsat, hdone => by
    have hkB : ∀ st ∈ sts, KeepsConst Good st.const :=
      fun st h => hk st (by simp [BlockStratum.steps, h])
    obtain ⟨M1, ⟨hg1, hd1⟩, hs1, ho1⟩ := extend_sat_block hty
      (Good := fun M0 => Good M0 ∧ ∀ st ∈ done, SemOnly means st M0)
      (sem := sem) (means := means) hbf
      (by
        intro st hst s T hc M0 v ⟨hM0, hd0⟩
        obtain ⟨s', hs', hu, ha, _, _⟩ := hbf.2.2 st hst
        have hc' := step_const_eq_of_cycleStepConst hs'
        rw [hc] at hc'; cases hc'
        exact ⟨hkB st hst s .Bool hc M0 v hM0, fun st0 h0 =>
          semOnly_setConst (hsub st0 h0) (hkept st0 h0) hu ha v (hd0 st0 h0)⟩)
      hmk0
      (hbs sts List.mem_cons_self)
      (fun M' ⟨hM', hd'⟩ hs' hpre => hbl0 M' hM' hd' hs' hpre)
      ⟨hgood, hdone⟩ hsat
    have hsub1 : ∀ st0 ∈ done ++ sts, ∀ cl ∈ st0.clauses, cl ∈ assums ++ sts.flatMap Step.clauses := by
      intro st0 h0 cl hcl
      rcases List.mem_append.mp h0 with h0 | h0
      · exact List.mem_append_left _ (hsub st0 h0 cl hcl)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st0, h0, hcl⟩)
    have hkept1 : ∀ st0 ∈ done ++ sts, SemKept means st0 (assums ++ sts.flatMap Step.clauses) := by
      intro st0 h0
      rcases List.mem_append.mp h0 with h0 | h0
      · exact (hkept st0 h0).mono fun a ha => List.mem_append_left _ ha
      · cases st0 with
        | enables c bs =>
          refine ⟨hne sts List.mem_cons_self c bs h0, ?_⟩
          cases hsem : sem c
          · intro M0 s T v hs hfresh
            rw [hbs sts List.mem_cons_self c bs h0 hsem, hbs sts List.mem_cons_self c bs h0 hsem]
            refine exists_congr fun b => and_congr_right fun hb => ?_
            have hmem : Extend.mkImp b c ∈ assums ++ sts.flatMap Step.clauses :=
              List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨.enables c bs, h0, by simp only [Step.clauses, List.mem_map]; exact ⟨b, hb, rfl⟩⟩)
            have hm := hfresh _ hmem
            rw [eo_to_smt_mkImp, mentions, Bool.or_eq_false_iff] at hm
            rw [eval_setConst hs M0 v _ hm.1]
          · exact (hmk0 c bs h0 hsem).mono fun a ha => List.mem_append_left _ ha
        | _ => trivial
    have hdone1 : ∀ st0 ∈ done ++ sts, SemOnly means st0 M1 := fun st0 h0 =>
      (List.mem_append.mp h0).elim (hd1 st0) (ho1 st0)
    obtain ⟨M', hg', hs', ho'⟩ := extend_sat_strata hty hrest hsub1 hkept1
      (fun st0 h0 => hk st0 (by simp only [List.flatMap_cons, List.mem_append]; exact .inr h0))
      (fun s hs => hne s (List.mem_cons_of_mem _ hs))
      hmkR
      (fun s hs => hbs s (List.mem_cons_of_mem _ hs))
      hblR
      hg1 hs1 hdone1
    exact ⟨M', hg', by simpa [BlockStratum.steps, List.flatMap_append, List.append_assoc] using hs',
      fun st0 h0 => ho' st0 (by simpa [BlockStratum.steps, List.append_assoc] using h0)⟩

end ValueCycleBlock

end Inox.Rules
