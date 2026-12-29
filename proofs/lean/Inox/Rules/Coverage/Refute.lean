/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.UnitPaths
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Refutation by cases

Unit propagation (`unitFact`) refutes a term only where a single chain of literals reaches a clash. A
failure that is a disjunction of the failures of several calls, `(or a1 (or a2 false))`, is refuted
by cases instead: each disjunct is refuted on its own (`refute`). Conjunctions are refuted by either
side, and a term defined by a clause `(= t a)` of `C` by its definition `a`, up to `C.length`
definitions deep. `refute_sound` proves that a refuted term is not true in the models of `C` where
the literals hold, and `splitFact` uses `refuteUnder` to check facts `(=> b (not f))`, including
case-splitting on disjunctive blockers `b = b1 ∨ b2`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-- Whether the literals `S` can't all hold where the clauses of `C` do, by propagation. -/
def clashes (C : List SmtTerm) (S : List Lit) : Bool :=
  clash (propagate C S)

/-- `t` is not true where the literals `S` hold, by propagation from `t` being true, by cases on
the disjunctions and conjunctions of `t`, or by `k` on its other subterms. -/
def refuteWith (C : List SmtTerm) (S : List Lit) (k : SmtTerm → Bool) : SmtTerm → Bool
  | .Boolean false => true
  | t@(.or x y) => clashes C ((t, true) :: S) ||
      (refuteWith C S k x && refuteWith C S k y)
  | t@(.and x y) => clashes C ((t, true) :: S) ||
      (refuteWith C S k x || refuteWith C S k y)
  | t => clashes C ((t, true) :: S) || k t

/-- `refuteWith`, which refutes a term defined by a clause `(= t a)` of `C` by its definition, `n`
definitions deep. -/
def refute (C : List SmtTerm) (S : List Lit) : Nat → SmtTerm → Bool
  | 0 => refuteWith C S fun _ => false
  | n + 1 => refuteWith C S fun t => C.any fun c => match c with
    | .eq p a => decide (p = t) && refute C S n a
    | _ => false

/-- `f` is refuted under `b` (and `S`), trying `refute` directly and splitting on disjunctive
blockers `b = b1 ∨ b2`. -/
def refuteUnder (C : List SmtTerm) (f : SmtTerm) (S : List Lit) : SmtTerm → Bool
  | .Boolean false => true
  | b@(.or b1 b2) => refute C ((b, true) :: S) C.length f ||
      (refuteUnder C f S b1 && refuteUnder C f S b2)
  | b => refute C ((b, true) :: S) C.length f

/-- The fact `(=> b (not f))`: `f` is refuted where `b` is true, splitting on disjunctive blockers
`b = b1 ∨ b2`. -/
def splitFact (C : List SmtTerm) : SmtTerm → Bool
  | .imp b (.not f) => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof f = .Bool) &&
      refuteUnder C f [] b
  | _ => false

/-! ## The refutation, from one propagation

Every try of `refute` propagates from the clauses anew. `splitFactM` propagates once from each
blocker branch `b`, and each try goes on from there with the term that it refutes. The compiler
uses it for `splitFact` (`splitFact_eq_M`). -/

/-- `refuteWith`, where `cl` says whether `t` being true clashes. -/
def refuteWithM (cl k : SmtTerm → Bool) : SmtTerm → Bool
  | .Boolean false => true
  | t@(.or x y) => cl t || (refuteWithM cl k x && refuteWithM cl k y)
  | t@(.and x y) => cl t || (refuteWithM cl k x || refuteWithM cl k y)
  | t => cl t || k t

/-- `refute`, where `cl` says whether `t` being true clashes. -/
def refuteM (C : List SmtTerm) (cl : SmtTerm → Bool) : Nat → SmtTerm → Bool
  | 0 => refuteWithM cl fun _ => false
  | n + 1 => refuteWithM cl fun t => C.any fun c => match c with
    | .eq p a => decide (p = t) && refuteM C cl n a
    | _ => false

theorem refuteWithM_eq {C : List SmtTerm} {S : List Lit} {cl : SmtTerm → Bool}
    (hcl : ∀ t, cl t = clashes C ((t, true) :: S)) (k : SmtTerm → Bool) (t : SmtTerm) :
    refuteWithM cl k t = refuteWith C S k t := by
  fun_induction refuteWithM cl k t <;> simp_all [refuteWith]

theorem refuteM_eq {C : List SmtTerm} {S : List Lit} {cl : SmtTerm → Bool}
    (hcl : ∀ t, cl t = clashes C ((t, true) :: S)) : ∀ n, refuteM C cl n = refute C S n
  | 0 => funext fun t => refuteWithM_eq hcl _ t
  | n + 1 => funext fun t => by
    simp only [refuteM, refute, refuteM_eq hcl n]
    exact refuteWithM_eq hcl _ t

/-- `clashes` for `(t, true) :: S`, from what `C` and `S` make known. -/
def clashFrom (C : List SmtTerm) (S : List Lit) (s : Option USt) (t : SmtTerm) : Bool :=
  match s.bind (·.extend [(t, true)]) with
  | some s => s.clash
  | none => clashes C ((t, true) :: S)

theorem clashFrom_eq (C : List SmtTerm) (S : List Lit) (t : SmtTerm) :
    clashFrom C S (propagateM C S) t = clashes C ((t, true) :: S) := by
  unfold clashFrom
  split
  · next h =>
    obtain ⟨s0, h0, h1⟩ := Option.bind_eq_some_iff.mp h
    exact ((propagateM_prop h0).extend h1).clash_eq
  · rfl

/-- `refuteUnder`, propagating once per blocker branch. -/
def refuteUnderM (C : List SmtTerm) (f : SmtTerm) (S : List Lit) : SmtTerm → Bool
  | .Boolean false => true
  | b@(.or b1 b2) =>
    refuteM C (clashFrom C ((b, true) :: S) (propagateM C ((b, true) :: S))) C.length f ||
      (refuteUnderM C f S b1 && refuteUnderM C f S b2)
  | b =>
    refuteM C (clashFrom C ((b, true) :: S) (propagateM C ((b, true) :: S))) C.length f

theorem refuteUnderM_eq (C : List SmtTerm) (f : SmtTerm) (S : List Lit) (b : SmtTerm) :
    refuteUnderM C f S b = refuteUnder C f S b := by
  fun_induction refuteUnderM C f S b <;>
    simp only [refuteUnder, refuteM_eq (clashFrom_eq C _), *]

/-- `splitFact`, from one propagation per blocker branch. -/
def splitFactM (C : List SmtTerm) : SmtTerm → Bool
  | .imp b (.not f) => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof f = .Bool) &&
      refuteUnderM C f [] b
  | _ => false

@[csimp] theorem splitFact_eq_M : @splitFact = @splitFactM := by
  funext C t
  fun_cases splitFact C t
  · simp only [splitFactM, refuteUnderM_eq]
  · next h => unfold splitFactM; split <;> simp_all

section
variable (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
  (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true)
include hty hwf hC

theorem clash_cons_sound {S : List Lit} (hS : LitsHold M S) {t : SmtTerm}
    (h : clashes C ((t, true) :: S) = true) : __smtx_model_eval M t ≠ .Boolean true := by
  intro ht
  have hS' : LitsHold M ((t, true) :: S) := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ht
    · exact hS l hl
  have := clash_sound (propagate_sound hty hwf hC hS')
  rw [show clash (propagate C ((t, true) :: S)) = true from h] at this; cases this

theorem refuteWith_sound {S : List Lit} (hS : LitsHold M S) {k : SmtTerm → Bool}
    (hk : ∀ t, k t = true → __smtx_model_eval M t ≠ .Boolean true) :
    ∀ t, refuteWith C S k t = true → __smtx_model_eval M t ≠ .Boolean true := by
  intro t h
  cases t with
  | Boolean v =>
    cases v
    · simp [__smtx_model_eval]
    · simp only [refuteWith, Bool.or_eq_true] at h
      rcases h with h | h
      · exact clash_cons_sound hty hwf hC hS h
      · exact hk _ h
  | or x y =>
    simp only [refuteWith, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hx, hy⟩
    · exact clash_cons_sound hty hwf hC hS h
    · intro ht
      obtain ⟨a, c, ha, hc, hv⟩ := ev_or ht
      have h1 := refuteWith_sound hS hk x hx
      have h2 := refuteWith_sound hS hk y hy
      rw [ha] at h1; rw [hc] at h2
      have hv' : (a || c) = true := by
        rw [← hv]
      cases a
      · cases c
        · cases hv'
        · exact h2 rfl
      · exact h1 rfl
  | and x y =>
    simp only [refuteWith, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact clash_cons_sound hty hwf hC hS h
    · intro ht; exact refuteWith_sound hS hk x h (eval_and_true ht).1
    · intro ht; exact refuteWith_sound hS hk y h (eval_and_true ht).2
  | _ =>
    simp only [refuteWith, Bool.or_eq_true] at h
    rcases h with h | h
    · exact clash_cons_sound hty hwf hC hS h
    · exact hk _ h

/-- A term that `refute` refutes is not true where the literals hold. -/
theorem refute_sound {S : List Lit} (hS : LitsHold M S) :
    ∀ n t, refute C S n t = true → __smtx_model_eval M t ≠ .Boolean true
  | 0, t, h => refuteWith_sound hty hwf hC hS (fun _ h => by cases h) t h
  | n + 1, t, h => by
    refine refuteWith_sound hty hwf hC hS ?_ t h
    intro u hu hut
    simp only [List.any_eq_true] at hu
    obtain ⟨c, hc, hcu⟩ := hu
    split at hcu
    · next p a =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcu
      obtain ⟨rfl, ha⟩ := hcu
      exact refute_sound hS n a ha (eval_eq_true_left (hC _ hc) hut)
    · cases hcu

theorem refuteUnder_sound {S : List Lit} (hS : LitsHold M S) {f : SmtTerm} :
    ∀ b, refuteUnder C f S b = true → __smtx_model_eval M b = .Boolean true →
      __smtx_model_eval M f ≠ .Boolean true := by
  intro b
  fun_induction refuteUnder C f S b with
  | case1 =>
    intro _ hb
    simp [__smtx_model_eval] at hb
  | case2 b1 b2 ih1 ih2 =>
    intro h hb
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have hS' : LitsHold M ((.or b1 b2, true) :: S) := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hb
        · exact hS l hl
      exact refute_sound hty hwf hC hS' _ f h
    · obtain ⟨v1, v2, hv1, hv2, hv⟩ := ev_or hb
      cases v1 with
      | true => exact ih1 h1 hv1
      | false =>
        cases v2 with
        | true => exact ih2 h2 hv2
        | false => cases hv
  | case3 b _ _ =>
    intro h hb
    have hS' : LitsHold M ((b, true) :: S) := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hb
      · exact hS l hl
    exact refute_sound hty hwf hC hS' _ f h

theorem splitFact_sound {t : SmtTerm} (h : splitFact C t = true) :
    __smtx_model_eval M t = .Boolean true := by
  match t, h with
  | .imp b (.not f), h =>
    simp only [splitFact, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, hf⟩, hr⟩ := h
    obtain ⟨vb, hvb⟩ := eval_bool hty hwf hb
    obtain ⟨vf, hvf⟩ := eval_bool hty hwf hf
    cases vb with
    | false =>
      simp only [__smtx_model_eval, hvb, hvf, __smtx_model_eval_imp, __smtx_model_eval_not,
        __smtx_model_eval_or, native_not, native_or]
      cases vf <;> rfl
    | true =>
      have hn := refuteUnder_sound hty hwf hC (fun _ hl => by cases hl) b hr hvb
      rw [hvf] at hn
      cases vf with
      | true => exact absurd rfl hn
      | false =>
        simp only [__smtx_model_eval, hvb, hvf, __smtx_model_eval_imp, __smtx_model_eval_not,
          __smtx_model_eval_or, native_not, native_or]
        rfl

end

/-! ## Completeness -/

theorem UDerives.mono {C : List SmtTerm} {S S' : List Lit} (hs : S ⊆ S') {l : Lit}
    (h : UDerives C S l) : UDerives C S' l := by
  induction h with
  | base h => exact .base (hs h)
  | clause hc => exact .clause hc
  | notE _ ih => exact .notE ih
  | andT_L _ ih => exact .andT_L ih
  | andT_R _ ih => exact .andT_R ih
  | andF_L _ _ ih ihy => exact .andF_L ih ihy
  | andF_R _ _ ih ihx => exact .andF_R ih ihx
  | orF_L _ ih => exact .orF_L ih
  | orF_R _ ih => exact .orF_R ih
  | orT_L _ _ ih ihy => exact .orT_L ih ihy
  | orT_R _ _ ih ihx => exact .orT_R ih ihx
  | impT _ _ ih ihk => exact .impT ih ihk
  | eqT_L _ _ ih ihp => exact .eqT_L ih ihp
  | eqT_R _ _ ih ihψ => exact .eqT_R ih ihψ
  | iteT _ _ ih ihk => exact .iteT ih ihk
  | iteF _ _ ih ihk => exact .iteF ih ihk

/-- The terms that are false where the literals `S` hold, by cases: a term that propagation derives
false, `false`, a disjunction of such terms, and a conjunction with such a side. -/
inductive Refuted (C : List SmtTerm) (S : List Lit) : SmtTerm → Prop
  | leaf {x : SmtTerm} : UDerives C S (x, false) → Refuted C S x
  | fls : Refuted C S (.Boolean false)
  | or {x y : SmtTerm} : Refuted C S x → Refuted C S y → Refuted C S (.or x y)
  | andL {x y : SmtTerm} : Refuted C S x → Refuted C S (.and x y)
  | andR {x y : SmtTerm} : Refuted C S y → Refuted C S (.and x y)

theorem clash_of_derives {C : List SmtTerm} {S : List Lit} {t : SmtTerm}
    (h : UDerives C S (t, false)) : clashes C ((t, true) :: S) = true := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C ((t, true) :: S)
  have h1 : (t, true) ∈ propagate C ((t, true) :: S) := hsub (List.mem_cons_self)
  have h2 := (h.mono (List.subset_cons_self _ _)).mem hcl hsub
  exact clash_of_mem h1 h2

theorem refuteWith_complete {C : List SmtTerm} {S : List Lit} {k : SmtTerm → Bool} {t : SmtTerm}
    (h : Refuted C S t) : refuteWith C S k t = true := by
  induction h with
  | @leaf x hx =>
    have hc := clash_of_derives hx
    cases x with
    | Boolean v => cases v <;> simp [refuteWith, hc]
    | or x y => simp [refuteWith, hc]
    | and x y => simp [refuteWith, hc]
    | _ => simp [refuteWith, hc]
  | fls => simp [refuteWith]
  | or _ _ ihx ihy => simp [refuteWith, ihx, ihy]
  | andL _ ih => simp [refuteWith, ih]
  | andR _ ih => simp [refuteWith, ih]

theorem refute_complete {C : List SmtTerm} {S : List Lit} {t : SmtTerm} (h : Refuted C S t) :
    ∀ n, refute C S n t = true
  | 0 => refuteWith_complete h
  | _ + 1 => refuteWith_complete h

theorem refuteUnder_of_refute {C : List SmtTerm} {f : SmtTerm} {S : List Lit} {b : SmtTerm}
    (h : refute C ((b, true) :: S) C.length f = true) :
    refuteUnder C f S b = true := by
  cases b with
  | Boolean v =>
    cases v with
    | false => rfl
    | true => simp [refuteUnder, h]
  | or b1 b2 => simp [refuteUnder, h]
  | _ => simp [refuteUnder, h]

theorem refuteUnder_of_refuted {C : List SmtTerm} {f : SmtTerm} {S : List Lit} {b : SmtTerm}
    (h : Refuted C ((b, true) :: S) f) : refuteUnder C f S b = true :=
  refuteUnder_of_refute (refute_complete h C.length)

theorem refuteUnder_false (C : List SmtTerm) (f : SmtTerm) (S : List Lit) :
    refuteUnder C f S (.Boolean false) = true := rfl

theorem refuteUnder_or {C : List SmtTerm} {f : SmtTerm} {S : List Lit} {b1 b2 : SmtTerm}
    (h1 : refuteUnder C f S b1 = true) (h2 : refuteUnder C f S b2 = true) :
    refuteUnder C f S (.or b1 b2) = true := by
  simp [refuteUnder, h1, h2]

/-- A blocker `b` under which `f` is refuted by `refuteUnder` (splitting on `or` and `false`). -/
inductive BlockerRefuted (C : List SmtTerm) (S : List Lit) (f : SmtTerm) : SmtTerm → Prop
  | fls : BlockerRefuted C S f (.Boolean false)
  | direct {b : SmtTerm} : refute C ((b, true) :: S) C.length f = true → BlockerRefuted C S f b
  | leaf {b : SmtTerm} : Refuted C ((b, true) :: S) f → BlockerRefuted C S f b
  | or {b1 b2 : SmtTerm} : BlockerRefuted C S f b1 → BlockerRefuted C S f b2 →
      BlockerRefuted C S f (.or b1 b2)

theorem refuteUnder_complete {C : List SmtTerm} {S : List Lit} {f b : SmtTerm}
    (h : BlockerRefuted C S f b) : refuteUnder C f S b = true := by
  induction h with
  | fls => exact refuteUnder_false C f S
  | direct hd => exact refuteUnder_of_refute hd
  | leaf hr => exact refuteUnder_of_refuted hr
  | or _ _ ih1 ih2 => exact refuteUnder_or ih1 ih2

theorem splitFact_of_blocker {C : List SmtTerm} {b f : SmtTerm}
    (h : BlockerRefuted C [] f b) (hb : __smtx_typeof b = .Bool)
    (hf : __smtx_typeof f = .Bool) :
    splitFact C (.imp b (.not f)) = true := by
  simp only [splitFact, hb, hf, decide_true, Bool.true_and, refuteUnder_complete h]

theorem splitFact_of_or {C : List SmtTerm} {b1 b2 f : SmtTerm}
    (h1 : splitFact C (.imp b1 (.not f)) = true)
    (h2 : splitFact C (.imp b2 (.not f)) = true)
    (hb : __smtx_typeof (.or b1 b2) = .Bool) :
    splitFact C (.imp (.or b1 b2) (.not f)) = true := by
  simp only [splitFact, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  exact ⟨⟨hb, h1.1.2⟩, refuteUnder_or h1.2 h2.2⟩

/-- `refute` accepts `f` under `S` wherever `f` is defined by a clause `(= f a)` of `C` and `a` is
refuted by cases under `S`. -/
theorem refute_of_def {C : List SmtTerm} {S : List Lit} {f a : SmtTerm} (hdef : SmtTerm.eq f a ∈ C)
    (ha : Refuted C S a)
    (hfo : ∀ x y, f ≠ .or x y) (hfa : ∀ x y, f ≠ .and x y) (hff : f ≠ .Boolean false) :
    refute C S C.length f = true := by
  have hk : (C.any fun c => match c with
      | .eq p a => decide (p = f) && refute C S (C.length - 1) a
      | _ => false) = true :=
    List.any_eq_true.mpr ⟨_, hdef, by simp [refute_complete ha]⟩
  have hlen : C.length = (C.length - 1) + 1 := by
    have := List.length_pos_of_mem hdef; omega
  rw [hlen]
  simp only [refute]
  cases f with
  | Boolean v =>
    cases v
    · exact absurd rfl hff
    · simp only [refuteWith]; rw [Bool.or_eq_true]; exact Or.inr hk
  | or x y => exact absurd rfl (hfo x y)
  | and x y => exact absurd rfl (hfa x y)
  | _ => simp only [refuteWith]; rw [Bool.or_eq_true]; exact Or.inr hk

/-- `splitFact` accepts `(=> b (not f))` wherever `f` is defined by a clause `(= f a)` of `C` and `a`
is refuted by cases where `b` holds. -/
theorem splitFact_of_def {C : List SmtTerm} {b f a : SmtTerm} (hdef : SmtTerm.eq f a ∈ C)
    (ha : Refuted C [(b, true)] a) (hb : __smtx_typeof b = .Bool)
    (hf : __smtx_typeof f = .Bool)
    (hfo : ∀ x y, f ≠ .or x y) (hfa : ∀ x y, f ≠ .and x y) (hff : f ≠ .Boolean false) :
    splitFact C (.imp b (.not f)) = true := by
  simp only [splitFact, hb, hf, decide_true, Bool.true_and,
    refuteUnder_of_refute (refute_of_def hdef ha hfo hfa hff)]

end Inox.Rules.Coverage
