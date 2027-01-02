/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorOutSize
import all Inox.Semantics
import all Cpc.SmtEval

@[expose] public section

/-!
# The cost of a term, which pays for the walks of the refinements of its calls

The cost is `outCost o C t` (`GeneratorOutCost.lean`): the size of `t`, with weights for the glue that the
generator adds (`glueW`) and for the bodies of quantifiers, and for each call `C` of its function at the cost of its
arguments: what the walk of the refinement of the call costs. With `C f m` the cost of the templates of `f` where
its parameters cost `m`, by recursion on the declaration order, a refinement costs less than its call
(`Decls.refine_lt`), so the budget `β := outCost` pays for the walks (`budget_cost`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh

/-- The weight of a body of cost `c` in `outCost`. -/
def bw (c : Nat) : Nat := (c + 1) * (2 * c + 8)

theorem bw_mono {a b : Nat} (h : a ≤ b) : bw a ≤ bw b := Nat.mul_le_mul (by omega) (by omega)

theorem outCost_eq' (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) :
    outCost o C t = glueW t + ((argsOf t).map (outCost o C)).sum + ((bodiesOf t).map fun b => bw (outCost o C b)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).map (outCost o C)).sum else 0) :=
  outCost_eq o C t

theorem outCost_arg_lt (o : Ops) (C : SmtTerm → Nat → Nat) {t a : SmtTerm} (h : a ∈ argsOf t) :
    outCost o C a < outCost o C t := by
  rw [outCost_eq' o C t]
  have := Sites.le_sum_of_mem (List.mem_map_of_mem (f := outCost o C) h)
  have := glueW_pos t
  split <;> omega

theorem outCost_sub (o : Ops) (C : SmtTerm → Nat → Nat) {t u : SmtTerm} (h : SubIn t u) :
    outCost o C u ≤ outCost o C t := by
  induction h with
  | refl => exact Nat.le_refl _
  | arg ha _ ih => exact Nat.le_trans ih (Nat.le_of_lt (outCost_arg_lt o C ha))

/-- `u` is a subterm of `t`, in its operands or the bodies of its quantifiers. -/
inductive SubB : SmtTerm → SmtTerm → Prop
  | refl {t : SmtTerm} : SubB t t
  | arg {t a s : SmtTerm} : a ∈ argsOf t → SubB a s → SubB t s
  | body {t b s : SmtTerm} : b ∈ bodiesOf t → SubB b s → SubB t s

theorem SubIn.subB {t u : SmtTerm} (h : SubIn t u) : SubB t u := by
  induction h with
  | refl => exact .refl
  | arg ha _ ih => exact .arg ha ih

/-! ### The glue under substitutions and replacements -/

/-- The second operands of disjunctions that `glueW` weighs 1. -/
def tailOr : SmtTerm → Bool
  | .or _ _ => true
  | .Boolean false => true
  | _ => false

/-- The second operands of conjunctions that `glueW` weighs 1. -/
def tailAnd : SmtTerm → Bool
  | .and _ _ => true
  | .Boolean true => true
  | _ => false

theorem glueW_or (a b : SmtTerm) : glueW (.or a b) = if tailOr b then 1 else 3 := by
  cases b <;> try rfl
  case Boolean c => cases c <;> rfl

theorem glueW_and (a b : SmtTerm) : glueW (.and a b) = if tailAnd b then 1 else 3 := by
  cases b <;> try rfl
  case Boolean c => cases c <;> rfl

theorem tailOr_subst (σ : List (native_String × SmtType × SmtTerm)) {b : SmtTerm} (h : tailOr b = true) :
    tailOr (substSmt σ b) = true := by
  cases b <;> simp only [tailOr, reduceCtorEq] at h
  case or => rfl
  case Boolean c => cases c <;> first | rfl | simp_all

theorem tailAnd_subst (σ : List (native_String × SmtType × SmtTerm)) {b : SmtTerm} (h : tailAnd b = true) :
    tailAnd (substSmt σ b) = true := by
  cases b <;> simp only [tailAnd, reduceCtorEq] at h
  case and => rfl
  case Boolean c => cases c <;> first | rfl | simp_all

theorem glueW_subst (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) (hu : ∀ s T, t ≠ .UConst s T) :
    glueW (substSmt σ t) ≤ glueW t := by
  cases t
  case UConst s T => exact absurd rfl (hu s T)
  case or x y =>
    show glueW (.or (substSmt σ x) (substSmt σ y)) ≤ glueW (.or x y)
    rw [glueW_or, glueW_or]
    cases h : tailOr y
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · simp [tailOr_subst σ h]
  case and x y =>
    show glueW (.and (substSmt σ x) (substSmt σ y)) ≤ glueW (.and x y)
    rw [glueW_and, glueW_and]
    cases h : tailAnd y
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · simp [tailAnd_subst σ h]
  all_goals exact Nat.le_refl _

theorem bodiesOf_substSmt (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) (hu : ∀ s T, t ≠ .UConst s T) :
    bodiesOf (substSmt σ t) = (bodiesOf t).map (substSmt σ) := by
  cases t <;> first | exact absurd rfl (hu _ _) | simp [substSmt, bodiesOf]

theorem bodiesOf_withArgsOf (t : SmtTerm) (as : List SmtTerm) : bodiesOf (withArgsOf t as) = bodiesOf t := by
  cases t <;> simp [withArgsOf, bodiesOf]

theorem tailOr_replaceT {a b : SmtTerm} (ha : ∃ c x y, a = .ite c x y) :
    ∀ (n : Nat) {y : SmtTerm}, tailOr y = true → tailOr (replaceT a b n y) = true
  | 0, _, h => h
  | n + 1, y, h => by
    have hne : y ≠ a := by
      obtain ⟨c, x, z, rfl⟩ := ha; intro he; subst he; simp [tailOr] at h
    rw [replaceT]
    simp only [hne, ↓reduceIte]
    rw [run_mapArgsM_pure]
    cases y <;> simp only [tailOr, reduceCtorEq] at h
    case or => rfl
    case Boolean c => cases c <;> first | rfl | simp_all

theorem tailAnd_replaceT {a b : SmtTerm} (ha : ∃ c x y, a = .ite c x y) :
    ∀ (n : Nat) {y : SmtTerm}, tailAnd y = true → tailAnd (replaceT a b n y) = true
  | 0, _, h => h
  | n + 1, y, h => by
    have hne : y ≠ a := by
      obtain ⟨c, x, z, rfl⟩ := ha; intro he; subst he; simp [tailAnd] at h
    rw [replaceT]
    simp only [hne, ↓reduceIte]
    rw [run_mapArgsM_pure]
    cases y <;> simp only [tailAnd, reduceCtorEq] at h
    case and => rfl
    case Boolean c => cases c <;> first | rfl | simp_all

theorem glueW_replaceT_ite {a b : SmtTerm} (ha : ∃ c x y, a = .ite c x y) (n : Nat) (t : SmtTerm) :
    glueW (withArgsOf t ((argsOf t).map (replaceT a b n))) ≤ glueW t := by
  cases t
  case or x y =>
    show glueW (.or (replaceT a b n x) (replaceT a b n y)) ≤ glueW (.or x y)
    rw [glueW_or, glueW_or]
    cases h : tailOr y
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · simp [tailOr_replaceT ha n h]
  case and x y =>
    show glueW (.and (replaceT a b n x) (replaceT a b n y)) ≤ glueW (.and x y)
    rw [glueW_and, glueW_and]
    cases h : tailAnd y
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · simp [tailAnd_replaceT ha n h]
  all_goals exact Nat.le_refl _

/-! ### The cost where the parameters cost `m` -/

/-- The cost of `t` where the constants that `σ` binds (its parameters) cost `m`. -/
def costS (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat) :
    SmtTerm → Nat
  | .UConst s T => if (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome then m else outCost o C (.UConst s T)
  | t => glueW t + ((argsOf t).attach.map fun ⟨a, _⟩ => costS o C σ m a).sum +
      ((bodiesOf t).attach.map fun ⟨b, _⟩ => bw (costS o C σ m b)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).attach.map fun ⟨a, _⟩ => costS o C σ m a).sum else 0)
termination_by t => sizeOf t
decreasing_by all_goals first | exact argsOf_lt ‹_› | exact bodiesOf_lt_oc ‹_›

theorem costS_eq (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat)
    (t : SmtTerm) (hu : ∀ s T, t ≠ .UConst s T) :
    costS o C σ m t = glueW t + ((argsOf t).map (costS o C σ m)).sum +
      ((bodiesOf t).map fun b => bw (costS o C σ m b)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).map (costS o C σ m)).sum else 0) := by
  cases t <;> first | exact absurd rfl (hu _ _) |
    (rw [costS] <;> (try simp only [List.map_attach_eq_pmap, List.pmap_eq_map]); simp)

theorem costS_uconst (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat)
    (s : native_String) (T : SmtType) :
    costS o C σ m (.UConst s T) = if (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome then m else
      outCost o C (.UConst s T) := by
  rw [costS]

/-- The functions of the applications in `t` are kept by the substitution `σ`: no parameter is applied. -/
def HeadsFixed (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) : Prop :=
  ∀ u, SubB t u → ∀ f a, u = SmtTerm.Apply f a → substSmt σ (spine f).1 = (spine f).1

theorem spine_substSmt_aux (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ n (f : SmtTerm), sizeOf f < n → substSmt σ (spine f).1 = (spine f).1 → spine (substSmt σ f) = spine f
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, f, hn, h => by
    cases f
    case Apply g b =>
      simp only [spine] at h
      show spine (.Apply (substSmt σ g) (substSmt σ b)) = _
      have : sizeOf g < n := by simp at hn; omega
      simp only [spine, spine_substSmt_aux σ n g this h]
    all_goals (simp only [spine] at h; rw [h])

theorem spine_substSmt (σ : List (native_String × SmtType × SmtTerm)) (f : SmtTerm)
    (h : substSmt σ (spine f).1 = (spine f).1) : spine (substSmt σ f) = spine f :=
  spine_substSmt_aux σ _ f (Nat.lt_succ_self _) h

/-- `costS` grows with the cost of the parameters, where `C` does. -/
theorem costS_mono {o : Ops} {C : SmtTerm → Nat → Nat} (hC : ∀ f m m', m ≤ m' → C f m ≤ C f m')
    {σ : List (native_String × SmtType × SmtTerm)} {m m' : Nat} (hm : m ≤ m') :
    ∀ t, costS o C σ m t ≤ costS o C σ m' t
  | t => by
    by_cases hu : ∃ s T, t = .UConst s T
    · obtain ⟨s, T, rfl⟩ := hu
      rw [costS_uconst, costS_uconst]; split <;> omega
    have hu' : ∀ s T, t ≠ .UConst s T := fun s T h => hu ⟨s, T, h⟩
    rw [costS_eq o C σ m t hu', costS_eq o C σ m' t hu']
    have hsum : ((argsOf t).map (costS o C σ m)).sum ≤ ((argsOf t).map (costS o C σ m')).sum :=
      Sites.LetsTame.sum_map_le fun a _ => costS_mono hC hm a
    have hb : ((bodiesOf t).map fun b => bw (costS o C σ m b)).sum ≤
        ((bodiesOf t).map fun b => bw (costS o C σ m' b)).sum :=
      Sites.LetsTame.sum_map_le fun b _ => bw_mono (costS_mono hC hm b)
    split
    · have := hC (spine t).1 _ _ hsum; omega
    · omega
termination_by t => sizeOf t
decreasing_by all_goals first | exact argsOf_lt ‹_› | exact bodiesOf_lt_oc ‹_›

/-- `costS` reads `C` only at the functions of the calls of the term, and `σ` only for which constants it binds. -/
theorem costS_congr {o : Ops} {C C' : SmtTerm → Nat → Nat} {σ σ' : List (native_String × SmtType × SmtTerm)}
    (hk : ∀ s T, (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome = (σ'.find? (fun e => e.1 == s && e.2.1 == T)).isSome)
    (m : Nat) : ∀ t, (∀ u, SubB t u → o.call u = true → C (spine u).1 = C' (spine u).1) →
      costS o C σ m t = costS o C' σ' m t
  | t, hC => by
    by_cases hu : ∃ s T, t = .UConst s T
    · obtain ⟨s, T, rfl⟩ := hu
      rw [costS_uconst, costS_uconst, hk]
      split
      · rfl
      · rw [outCost_eq', outCost_eq']
        simp only [argsOf, bodiesOf, List.map_nil, List.sum_nil]
        split
        · next hc => rw [hC _ .refl hc]
        · rfl
    have hu' : ∀ s T, t ≠ .UConst s T := fun s T h => hu ⟨s, T, h⟩
    rw [costS_eq o C σ m t hu', costS_eq o C' σ' m t hu']
    have hsum : ((argsOf t).map (costS o C σ m)).sum = ((argsOf t).map (costS o C' σ' m)).sum := by
      congr 1
      exact List.map_congr_left fun a ha => costS_congr hk m a fun u hu => hC u (.arg ha hu)
    have hb : ((bodiesOf t).map fun b => bw (costS o C σ m b)).sum =
        ((bodiesOf t).map fun b => bw (costS o C' σ' m b)).sum := by
      congr 1
      exact List.map_congr_left fun b hb => by rw [costS_congr hk m b fun u hu => hC u (.body hb hu)]
    rw [hsum, hb]
    split
    · next hc => rw [hC _ .refl hc]
    · rfl
termination_by t => sizeOf t
decreasing_by all_goals first | exact argsOf_lt ‹_› | exact bodiesOf_lt_oc ‹_›

theorem free_or₂ {P Q : SmtTerm → Prop} {t : SmtTerm} (hp : Free P t) (hq : Free Q t) :
    Free (fun s => P s ∨ Q s) t := by
  induction hp with
  | mk hn _ _ iha ihb =>
    exact .mk (fun h => h.elim hn hq.not) (fun a ha => iha a ha (hq.args a ha)) (fun b hb => ihb b hb (hq.bodies b hb))

theorem callIn_call {o : Ops} {t s : SmtTerm} (h : CallIn o t s) : o.call s = true := by
  induction h with
  | here hc => exact hc
  | arg _ _ ih => exact ih
  | body _ _ ih => exact ih

theorem not_callIn_of_free {o : Ops} {P : SmtTerm → Prop} (hP : ∀ t, o.call t = true → P t) {b s : SmtTerm}
    (hs : CallIn o b s) : Free P b → False := by
  induction hs with
  | here hc => exact fun h => h.not (hP _ hc)
  | arg ha _ ih => exact fun h => ih (h.args _ ha)
  | body hb _ ih => exact fun h => ih (h.bodies _ hb)

/-- The calls of a tame term are among its operands: its binders' bodies have none. -/
theorem subIn_of_callIn_tame {o : Ops} {st : Bool} {t s : SmtTerm} (hs : CallIn o t s) :
    ∀ {v : Bool}, Sites.TameAt o st v t → SubIn t s := by
  induction hs with
  | here => exact fun _ => .refl
  | arg ha _ ih =>
    intro _ ht
    cases ht with
    | mk _ _ _ _ _ _ _ _ _ _ hargs => exact .arg ha (ih (hargs _ ha))
  | body hb hs _ =>
    intro _ ht
    cases ht with
    | mk _ _ _ _ _ _ _ _ hbody _ _ => exact (not_callIn_of_free (fun _ h => .inl h) hs (hbody _ hb)).elim

/-! ## The declarations: templates of refinements in a declaration order -/

/-- The refinements' templates of the functions, in the order of `rank`, with the parameters (`keys`, the constants
that the templates' instances substitute). -/
structure Decls where
  rank : SmtTerm → Nat
  tmpl : SmtTerm → SmtTerm × SmtTerm
  keys : SmtTerm → List (native_String × SmtType × SmtTerm)

/-- The cost of the refinements of a function where its parameters cost `m`, to the depth `k` of the order. -/
def Decls.C (o : Ops) (D : Decls) : Nat → SmtTerm → Nat → Nat
  | 0 => fun _ _ => 0
  | k + 1 => fun F m => 4 * (costS o (D.C o k) (D.keys F) m (D.tmpl F).1 + costS o (D.C o k) (D.keys F) m (D.tmpl F).2)

/-- The cost of the refinements of `F`, at the depth of its rank. -/
def Decls.cost (o : Ops) (D : Decls) (F : SmtTerm) (m : Nat) : Nat := D.C o (D.rank F + 1) F m

theorem Decls.C_mono (o : Ops) (D : Decls) : ∀ k F m m', m ≤ m' → D.C o k F m ≤ D.C o k F m'
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, F, m, m', hm => by
    simp only [Decls.C]
    have h1 := costS_mono (o := o) (σ := D.keys F) (D.C_mono o k) hm (D.tmpl F).1
    have h2 := costS_mono (o := o) (σ := D.keys F) (D.C_mono o k) hm (D.tmpl F).2
    omega

theorem Decls.cost_mono (o : Ops) (D : Decls) (F : SmtTerm) {m m' : Nat} (hm : m ≤ m') : D.cost o F m ≤ D.cost o F m' :=
  D.C_mono o _ F m m' hm

/-- The calls of the templates are of functions of lower rank. -/
def Decls.Lower (o : Ops) (D : Decls) : Prop :=
  ∀ F u, (SubB (D.tmpl F).1 u ∨ SubB (D.tmpl F).2 u) → o.call u = true → D.rank (spine u).1 < D.rank F

/-- **The cost of a function's refinements doesn't depend on the depth, past its rank.** -/
theorem Decls.C_stable {o : Ops} {D : Decls} (hD : D.Lower o) :
    ∀ k G, D.rank G < k → D.C o k G = D.cost o G := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hG
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    funext m
    simp only [Decls.cost, Decls.C]
    have hk : ∀ s T, ((D.keys G).find? (fun e => e.1 == s && e.2.1 == T)).isSome =
        ((D.keys G).find? (fun e => e.1 == s && e.2.1 == T)).isSome := fun _ _ => rfl
    have hc : ∀ u, (SubB (D.tmpl G).1 u ∨ SubB (D.tmpl G).2 u) → o.call u = true →
        D.C o k' (spine u).1 = D.C o (D.rank G) (spine u).1 := fun u hu hcu => by
      have hr := hD G u hu hcu
      rw [ih k' (by omega) _ (by omega), ih (D.rank G) (by omega) _ hr]
    rw [costS_congr hk m _ (fun u hu => hc u (.inl hu)), costS_congr hk m _ (fun u hu => hc u (.inr hu))]

section
variable {o : Ops} (hO : Hyp o) {C : SmtTerm → Nat → Nat} (hC : ∀ f m m', m ≤ m' → C f m ≤ C f m')
include hO hC

/-- **A substituted term costs no more than the term where its parameters cost `m`**, where each term that `σ`
substitutes costs at most `m` and no parameter is applied: repeated parameters and the calls in the terms
substituted are paid for by `m`. -/
theorem outCost_subst {σ : List (native_String × SmtType × SmtTerm)} {m : Nat}
    (hσ : ∀ e ∈ σ, outCost o C e.2.2 ≤ m) : ∀ t, HeadsFixed σ t → outCost o C (substSmt σ t) ≤ costS o C σ m t
  | t, hH => by
    by_cases hu : ∃ s T, t = .UConst s T
    · obtain ⟨s, T, rfl⟩ := hu
      simp only [substSmt, substConst, costS]
      cases hf : σ.find? (fun e => e.1 == s && e.2.1 == T) with
      | none => simp
      | some e => simpa using hσ e (List.mem_of_find?_eq_some hf)
    have hu' : ∀ s T, t ≠ .UConst s T := fun s T h => hu ⟨s, T, h⟩
    rw [costS_eq o C σ m t hu', outCost_eq', Inox.Bridge.argsOf_substSmt σ t hu', bodiesOf_substSmt σ t hu',
      List.map_map, List.map_map]
    have hsum : ((argsOf t).map (outCost o C ∘ substSmt σ)).sum ≤ ((argsOf t).map (costS o C σ m)).sum :=
      Sites.LetsTame.sum_map_le fun a ha => outCost_subst hσ a fun u hu => hH u (.arg ha hu)
    have hb : ((bodiesOf t).map ((fun b => bw (outCost o C b)) ∘ substSmt σ)).sum ≤
        ((bodiesOf t).map fun b => bw (costS o C σ m b)).sum :=
      Sites.LetsTame.sum_map_le fun b hb => bw_mono (outCost_subst hσ b fun u hu => hH u (.body hb hu))
    have hg := glueW_subst σ t hu'
    have hcall : o.call (substSmt σ t) = o.call t ∧ (o.call t = true → (spine (substSmt σ t)).1 = (spine t).1) := by
      by_cases hA : ∃ f a, t = .Apply f a
      · obtain ⟨f, a, rfl⟩ := hA
        have hs := spine_substSmt σ f (hH _ .refl f a rfl)
        simp only [substSmt, spine, hs]
        exact ⟨hO.callHead _ _ _ _ hs, by simp⟩
      · have h1 : o.call t = false := by
          cases hc : o.call t
          · rfl
          · obtain ⟨f, a, h, -⟩ := hO.callApp t hc; exact absurd ⟨f, a, h⟩ hA
        have h2 : o.call (substSmt σ t) = false := by
          cases hc : o.call (substSmt σ t)
          · rfl
          · obtain ⟨f, a, h, -⟩ := hO.callApp _ hc
            cases t <;> simp [substSmt] at h
            all_goals first | exact absurd ⟨_, _, rfl⟩ hA | exact absurd ⟨_, _, rfl⟩ hu
        exact ⟨h2.trans h1.symm, fun h => by rw [h1] at h; cases h⟩
    rw [hcall.1]
    split
    · next hc => rw [hcall.2 hc]; have := hC (spine t).1 _ _ hsum; omega
    · omega
termination_by t => sizeOf t
decreasing_by all_goals first | exact argsOf_lt ‹_› | exact bodiesOf_lt_oc ‹_›

/-- **Replacing a marked value by a constant that heads no call doesn't raise the cost.** -/
theorem outCost_replaceT_ite {a b : SmtTerm} (ha : ∃ c x y, a = .ite c x y) (hbu : ∃ w U, b = .UConst w U)
    (hbh : Headless o b) (hbc : o.call b = false) :
    ∀ (n : Nat) (t : SmtTerm), outCost o C (replaceT a b n t) ≤ outCost o C t
  | 0, _ => Nat.le_refl _
  | n + 1, t => by
    unfold replaceT
    split
    · obtain ⟨w, U, rfl⟩ := hbu
      have h1 := outCost_eq' o C (.UConst w U)
      rw [hbc] at h1
      have h2 := outCost_eq' o C t
      have := glueW_pos t
      have hg : glueW (.UConst w U) = 1 := rfl
      simp only [argsOf, bodiesOf, List.map_nil, List.sum_nil, Bool.false_eq_true, ↓reduceIte] at h1
      omega
    · rw [run_mapArgsM_pure]
      have hl : ((argsOf t).map (replaceT a b n)).length = (argsOf t).length := by simp
      have hsum : (((argsOf t).map (replaceT a b n)).map (outCost o C)).sum ≤ ((argsOf t).map (outCost o C)).sum := by
        rw [List.map_map]; exact Sites.LetsTame.sum_map_le fun x _ => outCost_replaceT_ite ha hbu hbh hbc n x
      have hcall : o.call (withArgsOf t ((argsOf t).map (replaceT a b n))) = true →
          o.call t = true ∧ (spine (withArgsOf t ((argsOf t).map (replaceT a b n)))).1 = (spine t).1 := by
        intro hc
        by_cases hA : ∃ g c, t = .Apply g c
        · obtain ⟨g, c, rfl⟩ := hA
          simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at hc ⊢
          have hbl : argsOf b = [] := by obtain ⟨w, U, rfl⟩ := hbu; rfl
          rcases Sites.spine_replaceT hbl n g with h' | h' | h'
          · rw [hO.callHead _ _ g c h'] at hc; exact ⟨hc, by simp [spine, h']⟩
          · rw [hbh _ _ h'] at hc; cases hc
          · rw [Sites.headless_of_ne hO h' _ _ rfl] at hc; cases hc
        · rw [hO.not_call fun g c hw => by obtain ⟨g', c', h'⟩ := Sites.withArgsOf_apply hw; exact hA ⟨g', c', h'⟩] at hc
          cases hc
      have hg := glueW_replaceT_ite (b := b) ha n t
      rw [outCost_eq' o C (withArgsOf t _), argsOf_withArgsOf t _ hl, bodiesOf_withArgsOf, outCost_eq' o C t]
      split
      · next hc =>
        obtain ⟨hc', hs⟩ := hcall hc
        simp only [hc', ↓reduceIte, hs]
        have := hC (spine t).1 _ _ hsum
        omega
      · split <;> omega

/-- **Replacing marked values by constants that head no call doesn't raise the cost.** -/
theorem outCost_rc {s s' : SmtTerm} (h : Sites.Rc o s s') : outCost o C s' ≤ outCost o C s := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hm hb _ ih =>
    have hc : ∀ w U, o.call (.UConst w U) = false := fun w U => by
      cases hc : o.call (.UConst w U)
      · rfl
      · obtain ⟨_, _, h, _⟩ := hO.callApp _ hc; cases h
    exact (outCost_replaceT_ite hO hC hm ⟨_, _, rfl⟩ hb (hc _ _) _ _).trans ih

omit hC in
/-- **A refinement costs less than a quarter of its call**: the refinement of a call of `F` is an instance of the
template of `F`, whose parameters are bound to subterms of the call's arguments and are not applied. -/
theorem Decls.refine_lt {D : Decls} (hD : D.Lower o) {x u t : SmtTerm} (hc : o.call x = true)
    {σ : List (native_String × SmtType × SmtTerm)}
    (hk : ∀ s T, (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome =
      ((D.keys (spine x).1).find? (fun e => e.1 == s && e.2.1 == T)).isSome)
    (hσ : ∀ e ∈ σ, ∃ a ∈ argsOf x, SubIn a e.2.2)
    (ht : t = (D.tmpl (spine x).1).1 ∨ t = (D.tmpl (spine x).1).2) (hu : u = substSmt σ t) (hH : HeadsFixed σ t) :
    4 * outCost o (D.cost o) u < outCost o (D.cost o) x := by
  have hC : ∀ F m m', m ≤ m' → D.cost o F m ≤ D.cost o F m' := fun F _ _ h => D.cost_mono o F h
  set F := (spine x).1
  set m := ((argsOf x).map (outCost o (D.cost o))).sum
  have hσ' : ∀ e ∈ σ, outCost o (D.cost o) e.2.2 ≤ m := fun e he => by
    obtain ⟨a, ha, hs⟩ := hσ e he
    exact Nat.le_trans (outCost_sub o _ hs) (Sites.le_sum_of_mem (List.mem_map_of_mem ha))
  have h1 := outCost_subst hO hC hσ' t hH
  have hcg : ∀ v, SubB t v → o.call v = true → D.cost o (spine v).1 = D.C o (D.rank F) (spine v).1 :=
    fun v hv hcv => (D.C_stable hD _ _ (hD F v (ht.elim (fun e => .inl (e ▸ hv)) fun e => .inr (e ▸ hv)) hcv)).symm
  rw [costS_congr hk m t hcg] at h1
  have hx : D.cost o F m = D.C o (D.rank F + 1) F m := rfl
  simp only [Decls.C] at hx
  have hg := glueW_pos x
  rw [outCost_eq' o _ x]
  simp only [hc, ↓reduceIte]
  rw [show D.cost o (spine x).1 ((argsOf x).map (outCost o (D.cost o))).sum = D.cost o F m from rfl, hx]
  subst hu
  rcases ht with rfl | rfl <;> omega

/-- **The refinements of the calls are instances of the templates of their functions, in a declaration order**:
the calls of a function's templates are of functions declared before it (`Lower`); the refinement of a call is its
function's template with the parameters bound to subterms of the call's arguments, and the parameters are not
applied (`HeadsFixed`); a refinement with calls is tame, without lets, and its binders are deep. -/
structure TruthDecl (o : Ops) (D : Decls) : Prop where
  lower : D.Lower o
  inst : ∀ x h f, o.truthOf x = some (h, f) → o.call x = true ∧ ∃ σ : List (native_String × SmtType × SmtTerm),
    (∀ s T, (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome =
      ((D.keys (spine x).1).find? (fun e => e.1 == s && e.2.1 == T)).isSome) ∧
    (∀ e ∈ σ, ∃ a ∈ argsOf x, SubIn a e.2.2) ∧
    HeadsFixed σ (D.tmpl (spine x).1).1 ∧ HeadsFixed σ (D.tmpl (spine x).1).2 ∧
    h = substSmt σ (D.tmpl (spine x).1).1 ∧ f = substSmt σ (D.tmpl (spine x).1).2
  shape : ∀ x u, Sites.TruthU o x u → Sites.LetFree u ∧ (¬ Free (fun s => o.call s = true) u →
    Sites.TameS o false u ∧ Sites.DeepR u)

/-- What the generator makes of the arguments of the tame calls whose lets are `Bare`, with marked values
replaced by constants, costs no more than they do. -/
def OutCost (o : Ops) (μ : SmtTerm → Nat) : Prop :=
  ∀ s s' as, o.call s = true → (∃ v, Sites.TameAt o false v s) → Sites.LetsOk o s → Sites.Rc o s s' →
    List.Forall₂ (Sites.Out o) (argsOf s') as → μ (withArgsOf s' as) ≤ μ s'

omit hO hC in
theorem tameAt_sub {o : Ops} {st : Bool} {t u : SmtTerm} (h : SubIn t u) :
    ∀ {v : Bool}, Sites.TameAt o st v t → ∃ v', Sites.TameAt o st v' u := by
  induction h with
  | refl => exact fun h => ⟨_, h⟩
  | arg ha _ ih =>
    intro _ ht
    cases ht with
    | mk _ _ _ _ _ _ _ _ _ _ hargs => exact ih (hargs _ ha)

/-- `OutCost` from the output-size lemma (`outCost_withArgsOf_out`), where the calls of the refinements with their
marked values replaced keep chains of applications as functions, and have operands whose lets are `Bare`. -/
theorem outCost_ok (hshape : ∀ s s', o.call s = true → (∃ v, Sites.TameAt o false v s) → Sites.LetsOk o s →
    Sites.Rc o s s' → (∀ g b, s' = .Apply g b → Chain o g) ∧ (∀ a ∈ argsOf s', Sites.LetsOk o a)) :
    OutCost o (outCost o C) := fun s s' as hc ht hl hr has => by
  obtain ⟨h1, h4⟩ := hshape s s' hc ht hl hr
  have hap : (∃ g b, s' = .Apply g b) ∨ ∃ w U, s' = .UConst w U := by
    obtain ⟨g, b, rfl, -⟩ := hO.callApp s hc
    clear h1 h4 has
    induction hr with
    | refl => exact .inl ⟨_, _, rfl⟩
    | @step y m w U k hm _ _ ih =>
      have hne : ∀ y', (∃ g b, y' = .Apply g b) ∨ (∃ w U, y' = .UConst w U) → y' ≠ m := by
        obtain ⟨c, x, z, rfl⟩ := hm
        rintro y' (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) h <;> cases h
      cases k with
      | zero => exact ih
      | succ k =>
        rw [replaceT]
        split
        · exact .inr ⟨w, U, rfl⟩
        · rw [run_mapArgsM_pure]
          rcases ih with ⟨g, b, rfl⟩ | ⟨w', U', rfl⟩
          · exact .inl ⟨_, _, rfl⟩
          · exact .inr ⟨w', U', rfl⟩
  have hA : ∀ x y, s' ≠ .and x y := fun x y h => by rcases hap with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  have hOr : ∀ x y, s' ≠ .or x y := fun x y h => by rcases hap with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  exact outCost_withArgsOf_out hO hC h1 hA hOr h4 has

omit hC in
/-- **The cost pays for the refinements**, where the declarations are in order. -/
theorem budget_cost {D : Decls} (hT : TruthDecl o D) (hout : OutCost o (outCost o (D.cost o))) (e₀ : SmtTerm) :
    Sites.Budget o e₀ (outCost o (D.cost o)) := by
  intro L x u _ hu
  obtain ⟨hlf, hsh⟩ := hT.shape x u hu
  by_cases hf : Free (fun s => o.call s = true) u
  · exact .inl (free_or₂ hf (hlf.weaken fun _ h => .inl h))
  right
  obtain ⟨h, f, ht, hu'⟩ := hu
  obtain ⟨hts, hdr⟩ := hsh hf
  obtain ⟨hc, σ, hk, hσ, hH1, hH2, rfl, rfl⟩ := hT.inst x h f ht
  refine ⟨outCost o (D.cost o) u, ?_, ?_, hts, hdr, hlf⟩
  · have h1 := termSize_le_outCost (o := o) (C := D.cost o) u
    have h2 : 4 * outCost o (D.cost o) u < outCost o (D.cost o) x := hu'.elim
      (fun e => D.refine_lt hO hT.lower hc hk hσ (.inl rfl) e hH1)
      (fun e => D.refine_lt hO hT.lower hc hk hσ (.inr rfl) e hH2)
    omega
  · intro s hs s' hr as ha
    have hC : ∀ F m m', m ≤ m' → D.cost o F m ≤ D.cost o F m' := fun F _ _ h => D.cost_mono o F h
    have hsub := subIn_of_callIn_tame hs hts
    have hcs : o.call s = true := callIn_call hs
    have hls : Sites.LetsOk o s := (Sites.LetFree.sub hlf hsub).weaken fun _ ⟨_, _, hx, _⟩ => .inl (by simp [hx])
    exact (hout s s' as hcs (tameAt_sub hsub hts) hls hr ha).trans
      ((outCost_rc hO hC hr).trans (outCost_sub o _ hsub))

omit hO hC in
theorem free_subIn {P : SmtTerm → Prop} {t u : SmtTerm} (h : Free P t) (hs : SubIn t u) : Free P u := by
  induction hs with
  | refl => exact h
  | arg ha _ ih => exact ih (h.args _ ha)

omit hC in
/-- **The calls of a tame source whose lets are `Bare` fit its own cost.** -/
theorem fits_cost {D : Decls} (hout : OutCost o (outCost o (D.cost o))) {e : SmtTerm} (ht : Sites.TameS o false e)
    (hl : Sites.LetsOk o e) : Sites.Fits o (outCost o (D.cost o)) (outCost o (D.cost o) e) e := by
  intro s hs s' hr as ha
  have hC : ∀ F m m', m ≤ m' → D.cost o F m ≤ D.cost o F m' := fun F _ _ h => D.cost_mono o F h
  have hsub := subIn_of_callIn_tame hs ht
  exact (hout s s' as (callIn_call hs) (tameAt_sub hsub ht) (free_subIn hl hsub) hr ha).trans
    ((outCost_rc hO hC hr).trans (outCost_sub o _ hsub))

omit hC in
/-- **The cost budget makes a fuel enough**: where the declarations are in order, any fuel above
`3 * termSize e₀ + outCost e₀` is enough for the run of a tame source whose lets are `Bare`. -/
theorem fuelOk_cost {D : Decls} (hT : TruthDecl o D) (hout : OutCost o (outCost o (D.cost o))) {e₀ : SmtTerm}
    (ht : Sites.TameS o false e₀) (hl : Sites.LetsOk o e₀) {n : Nat}
    (hn : 3 * termSize e₀ + outCost o (D.cost o) e₀ < n) : Sites.FuelOk o e₀ n :=
  ⟨_, _, budget_cost hO hT hout e₀, fits_cost hO hout ht hl, hn⟩

end

end Inox.Rules.Coverage.Gen
