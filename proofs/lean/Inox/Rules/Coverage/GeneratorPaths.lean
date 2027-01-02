/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator

@[expose] public section

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-! ## Terms that mention no blocker -/

/-- The body of an existential, whose subterms the generator reads too: that of a quantifier, as the checker
reads it (`asForall`), is in those of the existentials of its chain (the conjuncts of the `Forall` case). -/
def bodiesOf : SmtTerm → List SmtTerm
  | .exists _ _ b => [b]
  | _ => []

/-! ### The quantifiers as the checker reads them

What the lemmas read of `asForall`, `forallVars` and `mkForall`, so that they don't case on the form. -/

theorem existsOf_existsVars (b : SmtTerm) : existsOf (existsVars b).1 (existsVars b).2 = b := by
  cases b
  case «exists» x T b =>
    have := existsOf_existsVars b
    simp only [existsVars, existsOf, List.foldr] at this ⊢
    rw [this]
  all_goals simp [existsVars, existsOf]
termination_by sizeOf b

theorem existsVars_existsOf (vs : List (native_String × SmtType)) (P : SmtTerm) :
    existsVars (existsOf vs (.not P)) = (vs, .not P) := by
  induction vs with
  | nil => simp [existsVars, existsOf]
  | cons v vs ih => obtain ⟨x, T⟩ := v; simp_all [existsVars, existsOf]

/-- **The inversion of `asForall`**: a quantifier is `mkForall` of its variables, of which it has one at least,
and its body. -/
theorem asForall_eq {q b : SmtTerm} {vs : List (native_String × SmtType)} (h : asForall q = some (vs, b)) :
    q = mkForall vs b ∧ vs ≠ [] := by
  unfold asForall at h
  split at h
  · rename_i x T b0
    split at h
    · rename_i vs' P hv
      cases h
      have := existsOf_existsVars b0
      rw [hv] at this
      simp only at this
      exact ⟨by simp [mkForall, this], by simp⟩
    · cases h
  · cases h

/-- **`asForall` reads back `mkForall`** of at least one variable. -/
theorem asForall_mkForall {vs : List (native_String × SmtType)} (hv : vs ≠ []) (P : SmtTerm) :
    asForall (mkForall vs P) = some (vs, P) := by
  match vs, hv with
  | (x, T) :: vs, _ => simp [mkForall, asForall, existsVars_existsOf]

theorem forallVars_of_none {q : SmtTerm} (h : asForall q = none) : forallVars q = ([], q) := by
  simp [forallVars, h]

theorem forallVars_of_some {q b : SmtTerm} {vs : List (native_String × SmtType)} (h : asForall q = some (vs, b)) :
    forallVars q = (vs, b) := by
  simp [forallVars, h]

theorem mkForall_down {R : SmtTerm → Prop} (hn : ∀ x, R (.not x) → R x)
    (he : ∀ x T b, R (.exists x T b) → R b) {vs : List (native_String × SmtType)} {b : SmtTerm}
    (h : R (mkForall vs b)) : R b := by
  cases vs with
  | nil => exact h
  | cons v vs =>
    obtain ⟨x, T⟩ := v
    have h1 := he _ _ _ (hn _ h)
    suffices ∀ vs, R (existsOf vs (.not b)) → R b from this vs h1
    intro vs hv
    induction vs with
    | nil => exact hn _ hv
    | cons v vs ih => obtain ⟨y, U⟩ := v; exact ih (he _ _ _ hv)

theorem mkForall_up {R : SmtTerm → Prop} (hn : ∀ x, R x → R (.not x))
    (he : ∀ x T b, R b → R (.exists x T b)) {vs : List (native_String × SmtType)} {b : SmtTerm}
    (h : R b) : R (mkForall vs b) := by
  cases vs with
  | nil => exact h
  | cons v vs =>
    obtain ⟨x, T⟩ := v
    refine hn _ (he _ _ _ ?_)
    induction vs with
    | nil => exact hn _ h
    | cons v vs ih => obtain ⟨y, U⟩ := v; exact he _ _ _ ih

/-- **What holds of a term holds of the body of its quantifier** (`forallVars`), for a property that goes from
a negation to its operand and from an existential to its body. -/
theorem forallVars_down {R : SmtTerm → Prop} (hn : ∀ x, R (.not x) → R x)
    (he : ∀ x T b, R (.exists x T b) → R b) {q : SmtTerm} (h : R q) : R (forallVars q).2 := by
  cases hq : asForall q with
  | none => rw [forallVars_of_none hq]; exact h
  | some vb =>
    obtain ⟨vs, b⟩ := vb
    obtain ⟨rfl, -⟩ := asForall_eq hq
    rw [forallVars_of_some hq]
    exact mkForall_down hn he h

/-- **What holds of the body of a quantifier holds of the quantifier** (`forallVars`), for a property that goes
from an operand to its negation and from a body to its existential. -/
theorem forallVars_up {R : SmtTerm → Prop} (hn : ∀ x, R x → R (.not x))
    (he : ∀ x T b, R b → R (.exists x T b)) {q : SmtTerm} (h : R (forallVars q).2) : R q := by
  cases hq : asForall q with
  | none => rw [forallVars_of_none hq] at h; exact h
  | some vb =>
    obtain ⟨vs, b⟩ := vb
    obtain ⟨rfl, -⟩ := asForall_eq hq
    rw [forallVars_of_some hq] at h
    exact mkForall_up hn he h

/-- No subterm of the term, outside of binders but those of quantifiers, is one that `isB` says
(`Inox.Fresh.argsOf`, `bodiesOf`). -/
inductive Free (isB : SmtTerm → Prop) : SmtTerm → Prop
  | mk {t : SmtTerm} : ¬ isB t → (∀ a ∈ argsOf t, Free isB a) → (∀ b ∈ bodiesOf t, Free isB b) → Free isB t

variable {isB isC : SmtTerm → Prop}

theorem Free.not (h : Free isB t) : ¬ isB t := by cases h; assumption
theorem Free.args (h : Free isB t) : ∀ a ∈ argsOf t, Free isB a := by cases h; assumption
theorem Free.bodies (h : Free isB t) : ∀ b ∈ bodiesOf t, Free isB b := by cases h; assumption

/-- A term that mentions none of what `isB` says mentions none of what a stronger `isC` says. -/
theorem Free.weaken (h : Free isB t) (hC : ∀ u, isC u → isB u) : Free isC t := by
  induction h with
  | mk hn _ _ iha ihb => exact .mk (fun h => hn (hC _ h)) iha ihb

/-- `u` is a subterm of `t` that the generator reads: through the arguments (`argsOf`) and the bodies of
existentials (`bodiesOf`), as `Free` does. -/
inductive SubF (u : SmtTerm) : SmtTerm → Prop
  | refl : SubF u u
  | arg {t a : SmtTerm} : a ∈ argsOf t → SubF u a → SubF u t
  | body {t b : SmtTerm} : b ∈ bodiesOf t → SubF u b → SubF u t

theorem SubF.trans {u v t : SmtTerm} (h : SubF u v) (h' : SubF v t) : SubF u t := by
  induction h' with
  | refl => exact h
  | arg ha _ ih => exact .arg ha ih
  | body hb _ ih => exact .body hb ih

theorem bodiesOf_lt {t b : SmtTerm} (h : b ∈ bodiesOf t) : sizeOf b < sizeOf t := by
  cases t <;> simp only [bodiesOf, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h; simp; omega

/-- **A term mentions none of what `isB` says** exactly where none of the subterms that the generator reads is one. -/
theorem Free.subF (h : Free isB t) {u : SmtTerm} (hu : SubF u t) : ¬ isB u := by
  induction hu with
  | refl => exact h.not
  | arg ha _ ih => exact ih (h.args _ ha)
  | body hb _ ih => exact ih (h.bodies _ hb)

theorem free_of_subF : ∀ {t : SmtTerm}, (∀ u, SubF u t → ¬ isB u) → Free isB t
  | t, h => .mk (h t .refl) (fun a ha => free_of_subF fun u hu => h u (.arg ha hu))
      (fun b hb => free_of_subF fun u hu => h u (.body hb hu))
termination_by t => sizeOf t
decreasing_by
  · exact Inox.Fresh.argsOf_lt ha
  · exact bodiesOf_lt hb

/-- **`h` is made of the parts of `t` and of constants named by `D`**: each constant that `h` reaches (`SubF`) is
one that `t` reaches, or one of the names of `D`, such as those of the declaration of a function, whose refinement
`h` is at the call `t`. -/
def PartsOf (D : native_String → Prop) (t h : SmtTerm) : Prop :=
  ∀ d T, SubF (.UConst d T) h → D d ∨ SubF (.UConst d T) t

/-- A term made of the parts of `t` and of constants that `isB`, which holds only of constants, doesn't say,
mentions none of what `isB` says where `t` mentions none. -/
theorem PartsOf.free {D : native_String → Prop} {t h : SmtTerm} (hp : PartsOf D t h)
    (hL : ∀ u, isB u → ∃ d T, u = .UConst d T) (hD : ∀ d T, D d → ¬ isB (.UConst d T)) (ht : Free isB t) :
    Free isB h :=
  free_of_subF fun u hu hb => by
    obtain ⟨d, T, rfl⟩ := hL u hb
    rcases hp d T hu with hd | hs
    · exact hD d T hd hb
    · exact ht.subF hs hb

/-- A term with arguments is no quantifier. -/
theorem bodiesOf_of_args {t : SmtTerm} (h : argsOf t ≠ []) : bodiesOf t = [] := by
  cases t <;> simp_all [argsOf, bodiesOf]

theorem list_of_length1 {as : List SmtTerm} (h : as.length = 1) : [as.getD 0 .None] = as := by
  rcases as with _ | ⟨a, _ | ⟨b, as⟩⟩ <;> simp_all
theorem list_of_length2 {as : List SmtTerm} (h : as.length = 2) :
    [as.getD 0 .None, as.getD 1 .None] = as := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩ <;> simp_all
theorem list_of_length3 {as : List SmtTerm} (h : as.length = 3) :
    [as.getD 0 .None, as.getD 1 .None, as.getD 2 .None] = as := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, as⟩⟩⟩⟩ <;> simp_all
theorem list_of_length0 {as : List SmtTerm} (h : as.length = 0) : [] = as := by
  rcases as with _ | ⟨a, as⟩ <;> simp_all

theorem argsOf_withArgsOf (t : SmtTerm) (as : List SmtTerm) (h : as.length = (argsOf t).length) :
    argsOf (withArgsOf t as) = as := by
  cases t <;> simp only [argsOf, withArgsOf, List.length_cons, List.length_nil] at h ⊢ <;>
    first | exact list_of_length0 (by omega) | exact list_of_length1 (by omega) | exact list_of_length2 (by omega) | exact list_of_length3 (by omega)

theorem withArgsOf_uconst (t : SmtTerm) (as : List SmtTerm) {s : native_String} {T : SmtType}
    (h : withArgsOf t as = .UConst s T) : t = .UConst s T := by
  cases t <;> simp only [withArgsOf] at h <;> first | exact h | cases h

/-- What `isB` says holds only of terms without arguments (`argsOf`) that aren't Booleans, such as
constants: the terms that the generator doesn't build. -/
def Leafy (isB : SmtTerm → Prop) : Prop := ∀ t, isB t → argsOf t = [] ∧ ∀ b, t ≠ .Boolean b

theorem Leafy.of_uconst (h : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T) : Leafy isB := by
  intro t ht
  obtain ⟨s, T, rfl⟩ := h t ht
  exact ⟨by simp [argsOf], fun _ h => by cases h⟩

theorem withArgsOf_of_nil (t : SmtTerm) (as : List SmtTerm) (h : argsOf t = []) : withArgsOf t as = t := by
  cases t <;> simp only [argsOf, withArgsOf, reduceCtorEq] at h ⊢

theorem run_mapArgsM_pure (g : SmtTerm → SmtTerm) (t : SmtTerm) :
    Id.run (mapArgsM (fun s => pure (g s)) t) = withArgsOf t ((argsOf t).map g) := by
  unfold mapArgsM
  simp [List.mapM_pure]

section
variable (hB : Leafy isB)
include hB

theorem free_withArgsOf {t : SmtTerm} {as : List SmtTerm} (ht : Free isB t) (has : ∀ a ∈ as, Free isB a)
    (hl : as.length = (argsOf t).length) : Free isB (withArgsOf t as) := by
  by_cases h0 : argsOf t = []
  · have : as = [] := List.eq_nil_of_length_eq_zero (by simpa [h0] using hl)
    subst this
    rw [withArgsOf_of_nil t [] h0]; exact ht
  have h1 : argsOf (withArgsOf t as) ≠ [] := by
    rw [argsOf_withArgsOf t as hl]; intro h; subst h; exact h0 (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
  refine ⟨fun h => h1 (hB _ h).1, fun a ha => has a (argsOf_withArgsOf t as hl ▸ ha), fun b hb => ?_⟩
  rw [bodiesOf_of_args h1] at hb; cases hb

theorem free_of_args {t : SmtTerm} (hn : ¬ (argsOf t = [] ∧ ∀ b, t ≠ .Boolean b)) (h : ∀ a ∈ argsOf t, Free isB a) :
    Free isB t :=
  ⟨fun hb => hn (hB _ hb), h, fun b hb => by
    have h0 : argsOf t ≠ [] := fun h0 => hn ⟨h0, fun c hc => by subst hc; simp [bodiesOf] at hb⟩
    rw [bodiesOf_of_args h0] at hb; cases hb⟩

theorem free_bool (b : Bool) : Free isB (.Boolean b) :=
  free_of_args hB (fun h => h.2 b rfl) (by simp [argsOf])

theorem free_not {a : SmtTerm} (ha : Free isB a) : Free isB (.not a) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha])

theorem free_and {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.and a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_or {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.or a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_imp {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.imp a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_eq {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.eq a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_ite {c a b : SmtTerm} (hc : Free isB c) (ha : Free isB a) (hb : Free isB b) :
    Free isB (.ite c a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, hc, ha, hb])

theorem free_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Free isB x) : Free isB (andOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, Free isB x) → Free isB (ys.foldr .and (.Boolean true)) := by
    intro ys
    induction ys with
    | nil => intro _; exact free_bool hB true
    | cons y ys ih => intro h; exact free_and hB (h y (by simp)) (ih fun x hx => h x (by simp [hx]))
  unfold andOf; split
  · exact free_bool hB true
  · exact key _ h

theorem free_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Free isB x) : Free isB (orOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, Free isB x) → Free isB (ys.foldr .or (.Boolean false)) := by
    intro ys
    induction ys with
    | nil => intro _; exact free_bool hB false
    | cons y ys ih => intro h; exact free_or hB (h y (by simp)) (ih fun x hx => h x (by simp [hx]))
  unfold orOf; split
  · exact free_bool hB false
  · exact key _ h
end

theorem Free.arg {t a : SmtTerm} (h : Free isB t) (ha : a ∈ argsOf t) : Free isB a := h.args a ha

/-- A property of terms that their arguments inherit, such as `Free` or having no call outside
quantifiers. -/
def ArgClosed (P : SmtTerm → Prop) : Prop := ∀ {t a : SmtTerm}, P t → a ∈ argsOf t → P a

theorem argClosed_free : ArgClosed (Free isB) := fun h ha => h.arg ha

section
variable {P : SmtTerm → Prop} (hP : ArgClosed P)
include hP

theorem andParts_closed : ∀ {e : SmtTerm}, P e → ∀ x ∈ andParts e, P x := by
  intro e
  fun_induction andParts e with
  | case1 x y ih =>
    intro h z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hP h (by simp [argsOf])
    · exact ih (hP h (by simp [argsOf])) z hz
  | case2 => intro _ z hz; simp at hz
  | case3 t _ _ => intro h z hz; simp only [List.mem_singleton] at hz; subst hz; exact h

theorem orParts_closed : ∀ {e : SmtTerm}, P e → ∀ x ∈ orParts e, P x := by
  intro e
  fun_induction orParts e with
  | case1 x y ih =>
    intro h z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hP h (by simp [argsOf])
    · exact ih (hP h (by simp [argsOf])) z hz
  | case2 => intro _ z hz; simp at hz
  | case3 t _ _ => intro h z hz; simp only [List.mem_singleton] at hz; subst hz; exact h
end

theorem free_andParts {e : SmtTerm} (h : Free isB e) : ∀ x ∈ andParts e, Free isB x :=
  andParts_closed argClosed_free h

theorem free_orParts {e : SmtTerm} (h : Free isB e) : ∀ x ∈ orParts e, Free isB x :=
  orParts_closed argClosed_free h

theorem mem_simpler {u st x : SmtTerm} {es : List SmtTerm} (h : x ∈ simpler u st es) : x ∈ es := by
  unfold simpler at h
  simp only [List.mem_eraseDups] at h
  split at h
  · exact (List.mem_filter.mp (List.mem_of_mem_take h)).1
  · exact (List.mem_filter.mp h).1

section
variable (hB : Leafy isB)
include hB

theorem free_andC {es : List SmtTerm} (h : ∀ x ∈ es, Free isB x) : Free isB (andC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .and _ _ => andParts e
      | e => [e]), Free isB x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact free_andParts (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  have key : ∀ l : List SmtTerm, (∀ x ∈ l, Free isB x) → Free isB (match l with
      | [] => .Boolean true
      | [x] => x
      | xs => andOf xs) := by
    intro l hl
    split
    · exact free_bool hB true
    · exact hl _ (List.mem_singleton_self _)
    · exact free_andOf hB hl
  unfold andC
  exact key _ fun x hx => hf x (mem_simpler hx)

theorem free_orC {es : List SmtTerm} (h : ∀ x ∈ es, Free isB x) : Free isB (orC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .or _ _ => orParts e
      | e => [e]), Free isB x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact free_orParts (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  have key : ∀ l : List SmtTerm, (∀ x ∈ l, Free isB x) → Free isB (match l with
      | [] => .Boolean false
      | [x] => x
      | xs => orOf xs) := by
    intro l hl
    split
    · exact free_bool hB false
    · exact hl _ (List.mem_singleton_self _)
    · exact free_orOf hB hl
  unfold orC
  exact key _ fun x hx => hf x (mem_simpler hx)

theorem free_negate : ∀ (n : Nat) {e : SmtTerm}, Free isB e → Free isB (negate n e)
  | 0, _, h => free_not hB h
  | n + 1, e, h => by
    unfold negate
    split
    · exact h.arg (by simp [argsOf])
    · exact free_andC hB (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h.arg (by simp [argsOf])
        · exact free_negate n (h.arg (by simp [argsOf])))
    · exact free_andC hB (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact free_negate n (free_orParts h y hy))
    · exact free_orC hB (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact free_negate n (free_andParts h y hy))
    all_goals first
      | exact free_not hB h
      | exact free_bool hB _
      | exact free_of_args hB (by simp [argsOf]) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact h.arg (by simp [argsOf]))
      | exact free_ite hB (h.arg (by simp [argsOf])) (free_negate n (h.arg (by simp [argsOf])))
          (free_negate n (h.arg (by simp [argsOf])))

theorem free_notC {e : SmtTerm} (h : Free isB e) : Free isB (notC e) := free_negate hB 1000 h

theorem free_impliesC : ∀ (n : Nat) {l r : SmtTerm}, Free isB l → Free isB r → Free isB (impliesC n l r)
  | 0, _, _, hl, hr => free_imp hB hl hr
  | n + 1, l, r, hl, hr => by
    unfold impliesC
    split
    · exact free_bool hB true
    · exact free_bool hB true
    · exact hr
    · exact free_not hB hl
    · exact free_impliesC n (free_andC hB (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl
        · exact hr.arg (by simp [argsOf]))) (hr.arg (by simp [argsOf]))
    · exact free_imp hB hl hr

theorem free_replaceT {a b : SmtTerm} (hb : Free isB b) :
    ∀ (n : Nat) {t : SmtTerm}, Free isB t → Free isB (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    unfold replaceT
    split
    · exact hb
    · rw [run_mapArgsM_pure]
      exact free_withArgsOf (isB := isB) hB h (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact free_replaceT hb n (h.arg hy)) (by simp)
end

section
variable {P : SmtTerm → Prop} (hP : ArgClosed P)
include hP

theorem assumeOf_closed {e c b : SmtTerm} (h : assumeOf e = some (c, b)) (he : P e) : P c ∧ P b := by
  unfold assumeOf at h
  split at h
  · cases h
    have hx := hP he (a := .xor c (.Boolean false)) (by simp [argsOf])
    exact ⟨hP hx (by simp [argsOf]), hP he (by simp [argsOf])⟩
  · cases h

theorem letVarOf_closed {m v : SmtTerm} {x : native_String} (h : letVarOf m = some (x, v)) (hm : P m) : P v := by
  unfold letVarOf at h
  split at h
  · cases h; exact hP hm (by simp [argsOf])
  · cases h

theorem letMarks_closed {c : SmtTerm} (hc : P c) : ∀ m ∈ letMarks c, P m := by
  intro m hm
  unfold letMarks at hm
  split at hm
  · simp only [List.mem_singleton] at hm; subst hm
    exact hP hc (by simp [argsOf])
  · obtain ⟨y, hy, hym⟩ := List.mem_filterMap.mp hm
    split at hym
    · cases hym; exact hP (andParts_closed hP hc _ hy) (by simp [argsOf])
    · cases hym

theorem letOf_closed {e b : SmtTerm} {marks : List SmtTerm} (h : letOf e = some (marks, b)) (he : P e) :
    (∀ m ∈ marks, P m) ∧ P b := by
  unfold letOf at h
  split at h
  · next _ c b' _ =>
    have hc := hP he (a := .xor c (.Boolean true)) (by simp [argsOf])
    have hc' : P c := hP hc (by simp [argsOf])
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨letMarks_closed hP hc', hP he (by simp [argsOf])⟩
  · cases h
end

theorem free_assumeOf {e c b : SmtTerm} (h : assumeOf e = some (c, b)) (he : Free isB e) :
    Free isB c ∧ Free isB b := assumeOf_closed argClosed_free h he

theorem free_letVarOf {m v : SmtTerm} {x : native_String} (h : letVarOf m = some (x, v)) (hm : Free isB m) :
    Free isB v := letVarOf_closed argClosed_free h hm

theorem free_letMarks {c : SmtTerm} (hc : Free isB c) : ∀ m ∈ letMarks c, Free isB m :=
  letMarks_closed argClosed_free hc

theorem free_letOf {e b : SmtTerm} {marks : List SmtTerm} (h : letOf e = some (marks, b)) (he : Free isB e) :
    (∀ m ∈ marks, Free isB m) ∧ Free isB b := letOf_closed argClosed_free h he

/-! ## What the generator keeps of the paths -/

/-- The definitions of the paths that the state holds are of blockers, on paths of blockers, under
conditions that mention none of the blockers that `isC` says, which are none of the fresh ones. The
conditions may mention the blockers that the instance makes: those of the typings (`GeneratorTypesPaths`)
and of the arguments that `mergeCalls` merges, conditionals on the path of a branch. Where the conditions
mention blockers, the levels of the steps order them (`GeneratorLevels`). -/
structure Inv (isB isC : SmtTerm → Prop) (s : St) : Prop where
  paths : ∀ q ∈ s.clauses.paths, isB q.1 ∧ isB q.2.1 ∧ Free isC q.2.2.1
  /-- the constructions of quotients that their symbols stand for mention no blocker -/
  builds : ∀ x ∈ s.builds, Free isC x.2
  /-- the representatives read mention no blocker -/
  reads : ∀ x ∈ s.reads, Free isC x.2
  /-- the printed guarded clauses mention none of the blockers, but in their guards: the calls that
  `mergeCalls` merges are among them -/
  guarded : ∀ q ∈ s.clauses.guarded, hiddenTag q.2.2 = false → Free isC q.2.1

/-- `m` keeps `Inv` and gives what `Q` says. -/
def Ok (isB isC : SmtTerm → Prop) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, Inv isB isC s → Q (m s).1 ∧ Inv isB isC (m s).2

theorem ok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok isB isC (pure a : G α) Q :=
  fun _ hs => ⟨h, hs⟩

theorem ok_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop}
    (hm : Ok isB isC m Q) (hf : ∀ a, Q a → Ok isB isC (f a) R) : Ok isB isC (m >>= f) R :=
  fun s hs => hf _ (hm s hs).1 _ (hm s hs).2

theorem ok_mono {α : Type} {m : G α} {Q R : α → Prop} (hm : Ok isB isC m Q) (h : ∀ a, Q a → R a) :
    Ok isB isC m R :=
  fun s hs => ⟨h _ (hm s hs).1, (hm s hs).2⟩

theorem modifyC_run (f : Clauses → Clauses) (s : St) :
    G.modifyC f s = ((), { s with clauses := f s.clauses }) := rfl

theorem ok_modifyC {f : Clauses → Clauses} (hf : ∀ c, (f c).paths = c.paths)
    (hg : ∀ c, (f c).guarded = c.guarded := by intro; rfl) :
    Ok isB isC (G.modifyC f) (fun _ => True) := by
  intro s hs
  rw [modifyC_run]
  refine ⟨trivial, ⟨fun q hq => hs.paths q ?_, hs.builds, hs.reads, fun q hq => hs.guarded q ?_⟩⟩
  · simpa [hf] using hq
  · simpa [hg] using hq

theorem ok_fresh (o : Ops) (pfx : String) (T : SmtType) :
    Ok isB isC (G.fresh o pfx T) (fun r => ∃ n, r = o.fresh n pfx T) := by
  intro s hs
  exact ⟨⟨s.next, rfl⟩, ⟨hs.paths, hs.builds, hs.reads, hs.guarded⟩⟩

theorem ok_guarded (b e : SmtTerm) (t : Tag) (he : hiddenTag t = false → Free isC e) :
    Ok isB isC (G.guarded b e t) (fun _ => True) := by
  intro s hs
  refine ⟨trivial, ⟨hs.paths, hs.builds, hs.reads, fun q hq hh => ?_⟩⟩
  change q ∈ s.clauses.guarded ++ [(b, e, t)] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hs.guarded q hq hh
  · simp only [List.mem_singleton] at hq; subst hq; exact he hh

theorem ok_defn (e : SmtTerm) (t : Tag) : Ok isB isC (G.defn e t) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_meaning (l r : SmtTerm) : Ok isB isC (G.meaning l r) (fun _ => True) := by
  unfold G.meaning; split
  · exact ok_pure trivial
  · exact ok_modifyC fun _ => rfl

theorem ok_outside (e : SmtTerm) : Ok isB isC (G.outside e) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_failure (o : Ops) (g c : SmtTerm) (cs : String) (hL : Leafy isC)
    (hf : ∀ n, Free isC (o.fresh n "fail" .Bool)) (hc : Free isC c) :
    Ok isB isC (G.failure o g c cs) (fun _ => True) := by
  unfold G.failure
  split
  · exact ok_guarded _ _ _ fun _ => hc
  · refine ok_bind (ok_fresh o _ _) fun f ⟨n, hn⟩ => ?_
    refine ok_bind (ok_modifyC fun _ => rfl) fun _ _ => ?_
    refine ok_bind (ok_guarded _ _ _ fun _ => hn ▸ free_eq hL (hf n) (free_not hL hc)) fun _ _ => ?_
    refine ok_bind (ok_meaning _ _) fun _ _ => ?_
    exact ok_defn _ _

theorem ok_define {g id c : SmtTerm} (cs role : String) (hg : isB g) (hid : isB id) (hc : Free isC c) :
    Ok isB isC (G.define g id c cs role) (fun _ => True) := by
  unfold G.define
  refine ok_bind (Q := fun _ => True) ?_ fun _ _ => ok_meaning _ _
  intro s hs
  rw [modifyC_run]
  refine ⟨trivial, ⟨fun q hq => ?_, hs.builds, hs.reads, hs.guarded⟩⟩
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hs.paths q hq
  · exact ⟨hid, hg, hc⟩

theorem mem_facts {next : SmtTerm → List SmtTerm} : ∀ {fs ps : List SmtTerm} {q : SmtTerm × List SmtTerm},
    q ∈ simpleGroups.facts next fs ps → q.1 ∈ ps
  | _, [], _, h => by simp [simpleGroups.facts] at h
  | fs, e :: es, q, h => by
    simp only [simpleGroups.facts, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_facts h)

theorem mem_group (o : Ops) (l : List (SmtTerm × List SmtTerm)) :
    ∀ g ∈ simpleGroups.group o l, ∀ x ∈ g, x ∈ l.map (·.1) := by
  fun_induction simpleGroups.group o l with
  | case1 => intro g hg; simp at hg
  | case2 e f rest _ span ih =>
    intro g hg x hx
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem ((List.takeWhile_sublist _).subset hq)
    · have := ih g hg x hx
      simp only [List.map_cons, List.mem_cons]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp this
      exact .inr (List.mem_map_of_mem (List.mem_of_mem_drop hq))
  | case3 e f rest _ ih =>
    intro g hg x hx
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp only [List.mem_singleton] at hx; subst hx; simp
    · simp only [List.map_cons, List.mem_cons]; exact .inr (ih g hg x hx)

theorem mem_simpleGroups {o : Ops} {fs ps : List SmtTerm} {next : SmtTerm → List SmtTerm} {g : List SmtTerm}
    (hg : g ∈ simpleGroups o fs ps next) {x : SmtTerm} (hx : x ∈ g) : x ∈ ps := by
  unfold simpleGroups at hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (mem_group o _ g hg x hx)
  exact mem_facts hq

theorem ok_mapM {f : SmtTerm → G SmtTerm} {Q : SmtTerm → Prop} :
    ∀ {l : List SmtTerm}, (∀ a ∈ l, Ok isB isC (f a) Q) →
      Ok isB isC (l.mapM f) (fun rs => rs.length = l.length ∧ ∀ r ∈ rs, Q r)
  | [], _ => ok_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ok_bind (h a (by simp)) fun b hb => ?_
    refine ok_bind (ok_mapM fun a ha => h a (by simp [ha])) fun bs hbs => ok_pure ?_
    refine ⟨by simp [hbs.1], fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs.2 r hr

/-- What the generator needs of the blockers and of its fresh symbols: the blockers are constants, the
fresh blockers (`b`) are blockers, and the blockers that the terms may not mention (`isC`) are some of the
blockers but none of the fresh ones, whose operations keep them out. -/
structure Good (o : Ops) (isB isC : SmtTerm → Prop) : Prop where
  leaf : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T
  sub : ∀ u, isC u → isB u
  freshB : ∀ n, isB (o.fresh n "b" .Bool)
  freshFree : ∀ n pfx T, Free isC (o.fresh n pfx T)
  /-- the guard of a partial operation mentions only what the operation does -/
  guardFree : ∀ e g, o.guard e = some g → Free isC e → Free isC g
  /-- the class of a construction of a quotient mentions only what the construction does -/
  classFree : ∀ e c, o.classOf e = some c → Free isC e → Free isC c
  /-- the invariant of a construction mentions only what it and its symbol do -/
  invFree : ∀ res v inv, o.invariant res v = some inv → Free isC res → Free isC v → Free isC inv
  /-- the value that a read of a representative is of is a part of it -/
  quotArgFree : ∀ e x, o.quotArg e = some x → Free isC e → Free isC x
  /-- a read of a representative mentions only what it and the representation do -/
  reselectFree : ∀ e r, Free isC e → Free isC r → Free isC (o.reselect e r)
  /-- the read of a representative of a value mentions only what the value does -/
  repSelFree : ∀ re, Free isC re → Free isC (o.repSel re)
  /-- the call of an equivalence mentions only what the equality and the representatives do -/
  eqvFree : ∀ e r1 r2, Free isC e → Free isC r1 → Free isC r2 → Free isC (o.eqvCall e r1 r2)
  /-- the assumptions lifted out of a quantifier, and what is left of it, are parts of it -/
  liftFree : ∀ e, Free isC e → (∀ a ∈ (o.liftAsm e).1, Free isC a) ∧ Free isC (o.liftAsm e).2
  /-- what the refinement of a call typed by truth says is made of the parts of the call and of the constants of its
  declaration (`D`: the function's templates bring their own called functions, literals and binders), which are none
  that the terms may not mention -/
  truthFree : ∀ t h f, o.truthOf t = some (h, f) → ∃ D : native_String → Prop,
    (∀ d T, D d → ¬ isC (.UConst d T)) ∧ PartsOf D t h ∧ PartsOf D t f

theorem ok_fresh_b {o : Ops} (hG : Good o isB isC) : Ok isB isC (G.fresh o "b" .Bool) isB :=
  ok_mono (ok_fresh o "b" .Bool) fun _ ⟨n, h⟩ => h ▸ hG.freshB n

/-- A fresh blocker is a blocker that the terms may mention. -/
theorem ok_fresh_bFree {o : Ops} (hG : Good o isB isC) :
    Ok isB isC (G.fresh o "b" .Bool) (fun b => isB b ∧ Free isC b) :=
  ok_mono (ok_fresh o "b" .Bool) fun _ ⟨n, h⟩ => h ▸ ⟨hG.freshB n, hG.freshFree n "b" .Bool⟩

theorem Good.leafy {o : Ops} (hG : Good o isB isC) : Leafy isC := Leafy.of_uconst fun u h => hG.leaf u (hG.sub u h)

theorem ok_fresh_free {o : Ops} (hG : Good o isB isC) {pfx : String} (T : SmtType) :
    Ok isB isC (G.fresh o pfx T) (Free isC) :=
  ok_mono (ok_fresh o pfx T) fun _ ⟨n, h⟩ => h ▸ hG.freshFree n pfx T

theorem ok_floor {o : Ops} (hG : Good o isB isC) {e : SmtTerm} (he : Free isC e) (T : SmtType) :
    Ok isB isC (G.floor o e T) (Free isC) :=
  ok_bind (ok_outside e) fun _ _ => by split; exact ok_pure he; exact ok_fresh_free hG T

theorem ok_recOp {o : Ops} (hG : Good o isB isC) {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} (hL : Leafy isC) (hr : ∀ a ∈ argsOf e, Ok isB isC (r a) (Free isC))
    (he : Free isC e) : Ok isB isC (recOp o r p fs e) (Free isC) := by
  unfold recOp
  refine ok_bind (Q := Free isC) ?_ fun res hres => ?_
  · unfold mapArgsM
    exact ok_bind (ok_mapM hr) fun as has => ok_pure (free_withArgsOf hL he has.2 has.1)
  · split
    · split
      · exact ok_pure hres
      · split
        · next g' hg' =>
          exact ok_bind (ok_failure o p _ _ hL (fun n => hG.freshFree n _ _) (hG.guardFree _ _ hg' hres))
            fun _ _ => ok_pure hres
        · exact ok_pure hres
    · exact ok_pure hres

theorem ok_noteBuild (cls : Option SmtTerm) (v : SmtTerm) {res : SmtTerm} (hr : Free isC res) :
    Ok isB isC (G.noteBuild cls v res) (fun _ => True) := by
  unfold G.noteBuild; split
  · refine fun s hs => ⟨trivial, ⟨hs.paths, fun x hx => ?_, hs.reads, hs.guarded⟩⟩
    change x ∈ s.builds ++ [(v, res)] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hs.builds x hx
    · exact hr
  · exact ok_pure trivial

theorem ok_noteRead (p re : SmtTerm) {rep : SmtTerm} (hr : Free isC rep) :
    Ok isB isC (G.noteRead p re rep) (fun _ => True) := by
  refine fun s hs => ⟨trivial, ⟨hs.paths, hs.builds, fun x hx => ?_, hs.guarded⟩⟩
  change x ∈ s.reads ++ [((p, re), rep)] at hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hs.reads x hx
  · exact hr

theorem ok_get : Ok isB isC (get : G St) (Inv isB isC) := fun _ hs => ⟨hs, hs⟩

theorem mem_of_lookup {α β : Type} [BEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → ∃ a', (a', b) ∈ l
  | [], h => by simp at h
  | (a', b') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨a', List.mem_cons_self⟩
    · obtain ⟨a'', h⟩ := mem_of_lookup h; exact ⟨a'', List.mem_cons_of_mem _ h⟩

theorem ok_quotRep {o : Ops} (hG : Good o isB isC) {p re : SmtTerm} (hre : Free isC re) :
    Ok isB isC (quotRep o p re) (Free isC) := by
  unfold quotRep
  refine ok_bind ok_get fun st hst => ?_
  split
  · next rr h => obtain ⟨_, h⟩ := mem_of_lookup h; exact ok_pure (hst.builds _ h)
  · split
    · next rep h => obtain ⟨_, h⟩ := mem_of_lookup h; exact ok_pure (hst.reads _ h)
    · refine ok_bind (ok_fresh_free hG _) fun rep hrep =>
        ok_bind (ok_guarded _ _ _ fun h => absurd h (by decide)) fun _ _ =>
        ok_bind (ok_meaning _ _) fun _ _ => ?_
      refine ok_bind (Q := fun _ => True) ?_ fun _ _ => ok_bind (ok_noteRead p re hrep) fun _ _ => ok_pure hrep
      unfold G.readValue
      split
      · exact ok_pure trivial
      · exact ok_bind (ok_fresh_free hG _) fun q hq =>
          ok_bind (ok_guarded _ _ _ fun _ => free_eq hG.leafy hq hre) fun _ _ => ok_meaning _ _


/-- The call typed by truth and the clauses of its refinement mention only what the term does. -/
theorem ok_recTruth {o : Ops} (hG : Good o isB isC) {r : SmtTerm → G SmtTerm}
    {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hL : Leafy isC) (hr : ∀ a ∈ argsOf e, Ok isB isC (r a) (Free isC))
    (hq : ∀ a q, Free isC a → Ok isB isC (rq a q) (Free isC)) (he : Free isC e) :
    Ok isB isC (recTruth o r rq p fs e pol) (Free isC) := by
  unfold recTruth
  refine ok_bind (ok_recOp hG hL hr he) fun call hc => ?_
  split
  · exact ok_pure hc
  · next h fl ht =>
    obtain ⟨D, hD, hph, hpf⟩ := hG.truthFree _ _ _ ht
    have hLC : ∀ u, isC u → ∃ d T, u = .UConst d T := fun u h => hG.leaf u (hG.sub u h)
    have hh := hph.free hLC hD hc
    have hf := hpf.free hLC hD hc
    split
    · exact ok_bind (hq _ _ hh) fun t htt =>
        ok_bind (ok_guarded _ _ _ fun _ => free_imp hL hc htt) fun _ _ => ok_pure hc
    · exact ok_bind (hq _ _ hf) fun t htt =>
        ok_bind (ok_guarded _ _ _ fun _ => free_imp hL (free_not hL hc) htt) fun _ _ => ok_pure hc
    · exact ok_bind (hq _ _ hh) fun t htt =>
        ok_bind (ok_guarded _ _ _ fun _ => free_imp hL hc htt) fun _ _ =>
        ok_bind (ok_guarded _ _ _ fun _ => free_imp hL (free_not hL hc) (free_not hL htt)) fun _ _ => ok_pure hc

theorem ok_own {α : Type} {m : G α} {Q : α → Prop} (hm : Ok isB isC m Q) : Ok isB isC (G.own m) Q := by
  unfold G.own
  refine ok_bind ok_get fun st hst => ?_
  refine ok_bind (Q := fun _ => True) (fun _ _ => ⟨trivial, ⟨hst.paths, (fun _ h => by cases h),
    (fun _ h => by cases h), hst.guarded⟩⟩) fun _ _ => ?_
  exact ok_bind hm fun a ha => ok_bind (Q := fun _ => True)
    (fun _ hs => ⟨trivial, ⟨hs.paths, hst.builds, hst.reads, hs.guarded⟩⟩) fun _ _ => ok_pure ha


theorem ok_recCons {o : Ops} (hG : Good o isB isC) {r : SmtTerm → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm}
    (hL : Leafy isC) (hr : ∀ a, Free isC a → Ok isB isC (r a) (Free isC))
    (he : Free isC e) : Ok isB isC (recCons o r p fs e) (Free isC) := by
  unfold recCons
  refine ok_bind (Q := Free isC) ?_ fun res hres => ?_
  · unfold mapArgsM
    exact ok_bind (ok_mapM fun a _ => hr a (he.arg ‹_›)) fun as has =>
      ok_pure (free_withArgsOf hL he has.2 has.1)
  refine ok_bind (ok_fresh_free hG _) fun v hv => ?_
  have hcls : Free isC ((o.classOf res).getD res) := by
    cases hc : o.classOf res
    · exact hres
    · exact hG.classFree _ _ hc hres
  refine ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hv hcls) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ =>
    ok_bind (ok_noteBuild _ _ hres) fun _ _ => ?_
  split
  · split
    · exact ok_pure hv
    · split
      · next inv hinv =>
        exact ok_bind (hr inv (hG.invFree _ _ _ hinv hres hv)) fun c hc =>
          ok_bind (ok_failure o p c _ hL (fun n => hG.freshFree n _ _) hc) fun _ _ => ok_pure hv
      · exact ok_pure hv
  · exact ok_pure hv

/-- The last cases of `rec` make terms that mention only what the term does. -/
theorem ok_recTail {o : Ops} (hG : Good o isB isC) {r : SmtTerm → G SmtTerm}
    {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hL : Leafy isC) (hr : ∀ a, Free isC a → Ok isB isC (r a) (Free isC))
    (hq : ∀ a q, Free isC a → Ok isB isC (rq a q) (Free isC)) (he : Free isC e) :
    Ok isB isC (recTail o r rq p fs e pol) (Free isC) := by
  unfold recTail
  split
  · next x hx =>
    exact ok_bind (hr x (hG.quotArgFree _ _ hx he)) fun x' hx' =>
      ok_bind (ok_quotRep hG hx') fun r hr => ok_pure (hG.reselectFree _ _ he hr)
  · split
    · exact ok_recTruth hG hL (fun a ha => hr a (he.arg ha)) hq he
    · split
      · exact ok_recCons hG hL hr he
      · exact ok_recOp hG hL (fun a ha => hr a (he.arg ha)) he

theorem ok_mapM' {α : Type} {f : α → G SmtTerm} {Q : SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Ok isB isC (f a) Q) → Ok isB isC (l.mapM f) (fun rs => ∀ r ∈ rs, Q r)
  | [], _ => ok_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ok_bind (h a (by simp)) fun b hb => ?_
    refine ok_bind (ok_mapM' fun a ha => h a (by simp [ha])) fun bs hbs => ok_pure ?_
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs r hr

theorem ok_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) :
    Ok isB isC (G.quant p pol inst q) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_noteFailure (f : SmtTerm) : Ok isB isC (G.noteFailure f) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_typing (p re : SmtTerm) (t : QTyping) : Ok isB isC (G.typing p re t) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_notePolarized (o : Ops) (d : SmtTerm) (k : Option Bool) :
    Ok isB isC (G.notePolarized o d k) (fun _ => True) := by
  unfold G.notePolarized; split
  · exact fun s hs => ⟨trivial, ⟨hs.paths, hs.builds, hs.reads, hs.guarded⟩⟩
  · exact ok_pure trivial

theorem free_forallVars (q : SmtTerm) (h : Free isC q) : Free isC (forallVars q).2 :=
  forallVars_down (fun _ h => h.args _ (by simp [argsOf])) (fun _ _ _ h => h.bodies _ (by simp [bodiesOf])) h

section
variable (hB : Leafy isC)
include hB

theorem free_guardedConjs {mayFail : SmtTerm → Bool} : ∀ {before cs : List SmtTerm},
    (∀ y ∈ before, Free isC y) → (∀ y ∈ cs, Free isC y) → ∀ x ∈ guardedConjs mayFail before cs, Free isC x
  | _, [], _, _, x, hx => by simp [guardedConjs] at hx
  | before, c :: cs, hb, hc, x, hx => by
    simp only [guardedConjs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hf : ∀ y ∈ before.filter mayFail, Free isC y := fun y hy => hb y (List.mem_filter.mp hy).1
      revert hf
      split <;> intro hf
      · exact hc c (by simp)
      · exact free_imp hB (free_andC hB hf) (hc c (by simp))
    · exact free_guardedConjs (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact hb y hy
        · simp only [List.mem_singleton] at hy; subst hy; exact hc _ (by simp))
        (fun y hy => hc y (by simp [hy])) x hx

theorem free_forallConjuncts {o : Ops} {vs : List (native_String × SmtType)} {b : SmtTerm} (hb : Free isC b) :
    ∀ x ∈ forallConjuncts o vs b, Free isC x.1 := by
  intro x hx
  unfold forallConjuncts at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact free_guardedConjs hB (by simp) (free_andParts hb) c hc

/-- What `absQ` prints of a term has only what the term has, where the assumptions that a quantifier lifts out
of it do. -/
theorem free_absQ {o : Ops} (hl : ∀ e, Free isC e → Free isC (o.liftAsm e).2) :
    ∀ (pos : Bool) (c : SmtTerm), Free isC c → Free isC (absQ o pos c)
  | pos, c, h => by
    cases c
    case not x =>
      unfold absQ; split
      · refine free_andC hB fun y hy => ?_
        obtain ⟨⟨c, args⟩, hx, rfl⟩ := List.mem_map.mp hy
        dsimp only; split
        · exact free_forallConjuncts hB (free_forallVars _ (hl _ h)) _ hx
        · exact free_bool hB true
      · exact free_not hB (free_absQ hl _ x (h.args _ (by simp [argsOf])))
    case and x y =>
      exact free_and hB (free_absQ hl _ x (h.args _ (by simp [argsOf]))) (free_absQ hl _ y (h.args _ (by simp [argsOf])))
    case or x y =>
      exact free_or hB (free_absQ hl _ x (h.args _ (by simp [argsOf]))) (free_absQ hl _ y (h.args _ (by simp [argsOf])))
    all_goals exact h
termination_by _ c => sizeOf c

theorem ok_recForall {o : Ops} (hG : Good o isB isC) {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm}
    {p e : SmtTerm} {pol : Option Bool} (hp : isB p)
    (hr : ∀ p' a pol', isB p' → Free isC a → Ok isB isC (r p' a pol') (Free isC)) (he : Free isC e) :
    Ok isB isC (recForall o r p e pol) (Free isC) := by
  unfold recForall
  obtain ⟨hasm, hq⟩ := hG.liftFree e he
  generalize o.liftAsm e = lq at hasm hq
  obtain ⟨asms, q⟩ := lq
  dsimp only at hasm hq ⊢
  refine ok_bind (ok_mapM' (Q := Free isC) fun a ha => hr p a _ hp (hasm a ha)) fun _ _ => ?_
  generalize hvb : forallVars q = vb
  obtain ⟨vs, b⟩ := vb
  have hb : Free isC b := by have := free_forallVars _ hq; rw [hvb] at this; exact this
  dsimp only
  refine ok_bind (ok_mapM' (Q := Free isC) fun x hx => ?_) fun res hres => ok_pure (free_andC hB hres)
  obtain ⟨c, args⟩ := x
  have hc : Free isC c := free_forallConjuncts hB hb _ hx
  dsimp only
  split
  · exact hr p c pol hp hc
  · split
    · exact ok_bind (ok_quant _ _ _ _) fun _ _ => ok_pure (free_bool hB true)
    · exact ok_bind (ok_fresh_free hG _) fun i hi => ok_bind (ok_guarded _ _ _ fun h => absurd h (by decide)) fun _ _ =>
        ok_bind (ok_meaning _ _) fun _ _ => ok_bind (ok_quant _ _ _ _) fun _ _ => ok_pure hi
    · exact ok_bind (ok_fresh_free hG _) fun i hi => ok_bind (ok_guarded _ _ _ fun h => absurd h (by decide)) fun _ _ =>
        ok_bind (ok_meaning _ _) fun _ _ => ok_bind (ok_fresh_free hG _) fun _ _ =>
        ok_bind (ok_defn _ _) fun _ _ => ok_bind (ok_quant _ _ _ _) fun _ _ => ok_bind (ok_quant _ _ _ _) fun _ _ =>
        ok_pure hi

/-! ### The merge of the calls of the branches of a conditional -/

theorem free_apply' {f x : SmtTerm} (hf : Free isC f) (hx : Free isC x) : Free isC (.Apply f x) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, hf, hx])

omit hB in
theorem free_pair {a b : SmtTerm} (ha : Free isC a) (hb : Free isC b) : ∀ x ∈ [a, b], Free isC x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem free_ifC {c t e : SmtTerm} (hc : Free isC c) (ht : Free isC t) (he : Free isC e) : Free isC (ifC c t e) := by
  unfold ifC
  split
  · exact ht
  · split <;> (try split) <;> (try split) <;> first
      | exact hc | exact ht | exact he
      | exact free_notC hB hc
      | exact free_orC hB (free_pair hc he)
      | exact free_orC hB (free_pair (free_notC hB hc) ht)
      | exact free_andC hB (free_pair (free_notC hB hc) he)
      | exact free_andC hB (free_pair hc ht)
      | exact free_ite hB hc ht he

omit hB in
theorem free_spineOf (t : SmtTerm) (h : Free isC t) :
    Free isC (spineOf t).1 ∧ ∀ a ∈ (spineOf t).2, Free isC a := by
  cases t
  case Apply f a =>
    have hf : Free isC f := h.arg (by simp [argsOf])
    have ha : Free isC a := h.arg (by simp [argsOf])
    obtain ⟨h1, h2⟩ := free_spineOf f hf
    refine ⟨by simpa [spineOf] using h1, fun x hx => ?_⟩
    simp only [spineOf, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h2 x hx
    · exact ha
  all_goals exact ⟨by simpa [spineOf] using h, by simp [spineOf]⟩
termination_by sizeOf t

omit hB in
theorem free_fnCalls (o : Ops) : ∀ (n : Nat) {t : SmtTerm}, Free isC t → ∀ c ∈ fnCalls o n t, Free isC c
  | 0, _, _, c, hc => by simp [fnCalls] at hc
  | n + 1, t, h, c, hc => by
    unfold fnCalls at hc
    split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h
      · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
        exact free_fnCalls o n ((free_spineOf t h).2 a ha) c hc
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
      exact free_fnCalls o n (h.arg ha) c hc

theorem free_foldl_apply : ∀ {args : List SmtTerm} {h : SmtTerm}, Free isC h → (∀ a ∈ args, Free isC a) →
    Free isC (args.foldl .Apply h)
  | [], _, hh, _ => hh
  | a :: args, _, hh, ha => by
    simp only [List.foldl_cons]
    exact free_foldl_apply (free_apply' hB hh (ha a (by simp))) fun x hx => ha x (by simp [hx])

/-- The guarded clauses mention none of the blockers that `isC` says, but the hidden ones. -/
def GFree (isC : SmtTerm → Prop) (gs : List (SmtTerm × SmtTerm × Tag)) : Prop :=
  ∀ q ∈ gs, hiddenTag q.2.2 = false → Free isC q.2.1

theorem gfree_replaceCall {c v : SmtTerm} (hv : Free isC v) {gs : List (SmtTerm × SmtTerm × Tag)}
    (h : GFree isC gs) : GFree isC (replaceCall c v gs) := by
  intro q hq hh
  unfold replaceCall at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  cases hxh : hiddenTag x.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact free_replaceT hB hv 1000 (h x hx hxh)
  · simp [hxh] at hh

omit hB in
theorem free_callsOf {o : Ops} {gs : List (SmtTerm × SmtTerm × Tag)} (h : GFree isC gs) :
    ∀ x ∈ callsOf o gs, Free isC x.1 := by
  intro x hx
  unfold callsOf at hx
  obtain ⟨fi, hfi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨b, fi'⟩, ho, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hfi)
  obtain ⟨q, hq, hbf⟩ := List.mem_flatMap.mp ho
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hbf
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.mem_filter] at hq
  exact free_fnCalls o 1000 (h q hq.1 (by simpa using hq.2)) c hc

end

theorem mem_callsByFn {o : Ops} {cs : List (SmtTerm × List SmtTerm)} {k : SmtTerm × Nat}
    {l : List (SmtTerm × List SmtTerm)} (h : (k, l) ∈ callsByFn o cs) : ∀ x ∈ l, x ∈ cs := by
  unfold callsByFn at h
  obtain ⟨k', _, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  intro x hx
  exact (List.mem_filter.mp (List.mem_mergeSort.mp hx)).1

theorem mem_toMerge {o : Ops} {T E : List (SmtTerm × SmtTerm × Tag)}
    {x : (SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)} (hx : x ∈ toMerge o T E) :
    x.1 ∈ callsOf o T ∧ x.2 ∈ callsOf o E := by
  unfold toMerge at hx
  have hx := List.mem_mergeSort.mp hx
  obtain ⟨⟨k, cs⟩, hk, hx⟩ := List.mem_flatMap.mp hx
  dsimp only at hx
  split at hx
  · next es hes =>
    obtain ⟨a, b⟩ := x
    have hz := List.of_mem_zip hx
    obtain ⟨k', hk'⟩ := mem_of_lookup hes
    exact ⟨mem_callsByFn hk a hz.1, mem_callsByFn hk' b hz.2⟩
  · simp at hx

theorem ok_mergedBlocker {o : Ops} (hG : Good o isB isC) {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    (hmb : ∀ y ∈ mb, isB y.2 ∧ Free isC y.2) :
    Ok isB isC (G.mergedBlocker o mb bl) (fun r => (isB r.1 ∧ Free isC r.1) ∧ ∀ y ∈ r.2, isB y.2 ∧ Free isC y.2) := by
  unfold G.mergedBlocker
  split
  · next bl' b h => exact ok_pure ⟨hmb _ (List.mem_of_find?_eq_some h), hmb⟩
  · refine ok_bind (ok_fresh_bFree hG) fun b hb => ok_bind (ok_defn _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ =>
      ok_pure ⟨hb, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hmb y hy
    · simp only [List.mem_singleton] at hy; subst hy; exact hb

theorem ok_mergedArg {o : Ops} (hG : Good o isB isC) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, isB q → Free isC a → Ok isB isC (r q a) (Free isC)) {cond bm ta ea : SmtTerm}
    (hc : Free isC cond) (hbm : isB bm) (hta : Free isC ta) (hea : Free isC ea) :
    Ok isB isC (G.mergedArg o r cond bm ta ea) (Free isC) := by
  unfold G.mergedArg
  refine ok_bind (hr bm _ hbm (free_ifC hG.leafy hc hta hea)) fun a ha => ?_
  split
  · exact ok_pure ha
  · split
    · exact ok_pure ha
    · exact ok_bind (ok_fresh_free hG _) fun av hav =>
        ok_bind (ok_guarded _ _ _ fun _ => free_eq hG.leafy hav ha) fun _ _ =>
        ok_bind (ok_meaning _ _) fun _ _ => ok_pure hav

theorem fnCalls_none {o : Ops} (h : ∀ t, o.fnCall t = false) : ∀ n t, fnCalls o n t = []
  | 0, _ => rfl
  | n + 1, t => by
    unfold fnCalls
    simp only [h, Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff]
    exact fun a _ => fnCalls_none h n a

/-- Where no call is merged, `mergeCalls` keeps the state. -/
theorem mergeCalls_none {o : Ops} (h : ∀ t, o.fnCall t = false) (r : SmtTerm → SmtTerm → G SmtTerm)
    (cond : SmtTerm) (k0 k1 : Nat) : G.mergeCalls o r cond k0 k1 = pure () := by
  have hc : ∀ gs, callsOf o gs = [] := fun gs => by
    unfold callsOf
    simp only [fnCalls_none h, List.map_nil]
    rw [List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
    rfl
  have ht : ∀ T E, toMerge o T E = [] := fun T E => by unfold toMerge; simp [hc, callsByFn]
  funext s
  simp only [G.mergeCalls, ht, List.isEmpty_nil, ↓reduceIte]
  rfl

theorem ok_mergeLoop {o : Ops} (hG : Good o isB isC) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, isB q → Free isC a → Ok isB isC (r q a) (Free isC)) {cond : SmtTerm} (hc : Free isC cond)
    (ms0 : List (SmtTerm × SmtTerm)) :
    ∀ (k : Nat) (ms : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) (mb : List (List SmtTerm × SmtTerm))
      (T E : List (SmtTerm × SmtTerm × Tag)),
      (∀ x ∈ ms, Free isC x.1.1 ∧ Free isC x.2.1) → (∀ y ∈ mb, isB y.2 ∧ Free isC y.2) → GFree isC T → GFree isC E →
      Ok isB isC (G.mergeLoop o r cond ms0 k ms mb T E) (fun TE => GFree isC TE.1 ∧ GFree isC TE.2)
  | 0, _, _, T, E, _, _, hT, hE => by unfold G.mergeLoop; exact ok_pure ⟨hT, hE⟩
  | _ + 1, [], _, T, E, _, _, hT, hE => by unfold G.mergeLoop; exact ok_pure ⟨hT, hE⟩
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, hms, hmb, hT, hE => by
    have hL := hG.leafy
    have htc : Free isC tc := (hms _ List.mem_cons_self).1
    have hec : Free isC ec := (hms _ List.mem_cons_self).2
    unfold G.mergeLoop
    refine ok_bind ok_get fun _ _ => ?_
    dsimp only
    split
    · exact ok_mergeLoop hG hr hc ms0 k rest mb T E (fun x hx => hms x (List.mem_cons_of_mem _ hx)) hmb hT hE
    refine ok_bind (ok_fresh_free hG _) fun v hv => ?_
    refine ok_bind (ok_mergedBlocker hG hmb) fun bmb hbmb => ?_
    obtain ⟨bm, mb'⟩ := bmb
    obtain ⟨⟨hbm, _⟩, hmb'⟩ := hbmb
    dsimp only
    refine ok_bind (ok_mapM' (Q := Free isC) fun x hx => ?_) fun args hargs => ?_
    · obtain ⟨ta, ea⟩ := x
      have hz := List.of_mem_zip hx
      exact ok_mergedArg hG hr hc hbm ((free_spineOf tc htc).2 ta hz.1) ((free_spineOf ec hec).2 ea hz.2)
    have hcall := free_foldl_apply hL (free_spineOf tc htc).1 hargs
    refine ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hv hcall) fun _ _ => ?_
    refine ok_bind (ok_meaning _ _) fun _ _ => ?_
    refine ok_mergeLoop hG hr hc ms0 k _ mb' _ _ ?_ hmb' (gfree_replaceCall hL hv hT) (gfree_replaceCall hL hv hE)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hms y (List.mem_cons_of_mem _ hy)
    exact ⟨free_replaceT hL hv 1000 this.1, free_replaceT hL hv 1000 this.2⟩

/-- **The merge of the calls of the branches keeps the paths apart**: the calls that it merges are
those of the printed clauses, which mention none of the blockers that `isC` says, and the condition of
the conditional, which merged arguments mention, is a fresh blocker, which `isC` doesn't say. -/
theorem ok_mergeCalls {o : Ops} (hG : Good o isB isC) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, isB q → Free isC a → Ok isB isC (r q a) (Free isC)) {cond : SmtTerm} (hc : Free isC cond)
    (k0 k1 : Nat) : Ok isB isC (G.mergeCalls o r cond k0 k1) (fun _ => True) := by
  unfold G.mergeCalls
  refine ok_bind ok_get fun st hst => ?_
  have hgs : GFree isC st.clauses.guarded := hst.guarded
  dsimp only
  split
  · exact ok_pure trivial
  refine ok_bind (Q := fun _ => True) (fun s hs => ⟨trivial, ⟨hs.paths, hs.builds, hs.reads,
    fun q hq hh => hgs q (List.mem_of_mem_take hq) hh⟩⟩) fun _ _ => ?_
  have hT : GFree isC ((st.clauses.guarded.drop k0).take (k1 - k0)) :=
    fun q hq hh => hgs q (List.mem_of_mem_drop (List.mem_of_mem_take hq)) hh
  have hE : GFree isC (st.clauses.guarded.drop k1) := fun q hq hh => hgs q (List.mem_of_mem_drop hq) hh
  refine ok_bind (ok_mergeLoop hG hr hc _ _ _ [] _ _ (fun x hx => ⟨free_callsOf hT _ (mem_toMerge hx).1,
    free_callsOf hE _ (mem_toMerge hx).2⟩) (by simp) hT hE) fun TE hTE => ?_
  obtain ⟨T', E'⟩ := TE
  obtain ⟨hT', hE'⟩ := hTE
  refine fun s hs => ⟨trivial, ⟨hs.paths, hs.builds, hs.reads, fun q hq hh => ?_⟩⟩
  change q ∈ st.clauses.guarded.take k0 ++ T' ++ E' ++ s.clauses.guarded.drop k0 at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact hgs q (List.mem_of_mem_take hq) hh
      · exact hT' q hq hh
    · exact hE' q hq hh
  · exact hs.guarded q (List.mem_of_mem_drop hq) hh

/-- **The generator keeps its paths apart**: on a path of a blocker, of an expression that mentions
none of the blockers that `isC` says, what each case gives mentions none of them, and the paths that it
defines are of blockers, on paths of blockers, under conditions that mention none of them. -/
theorem ok_gen {o : Ops} (hG : Good o isB isC) : ∀ n : Nat,
    (∀ p fs e pol, isB p → Free isC e → Ok isB isC (rec o n p fs e pol) (Free isC)) ∧
    (∀ p fs ms b pol, isB p → (∀ m ∈ ms, Free isC m) → Free isC b →
      Ok isB isC (recLets o n p fs ms b pol) (Free isC)) ∧
    (∀ p fs ps pol, isB p → (∀ x ∈ ps, Free isC x) → Ok isB isC (recAnd o n p fs ps pol) (Free isC)) ∧
    (∀ r p fs xs pol, isB p → Free isC r → (∀ x ∈ xs, Free isC x) → Ok isB isC (andChain o n r p fs xs pol) (Free isC)) ∧
    (∀ p fs ps pol, isB p → (∀ x ∈ ps, Free isC x) → Ok isB isC (recOr o n p fs ps pol) (Free isC)) ∧
    (∀ r p fs xs pol, isB p → Free isC r → (∀ x ∈ xs, Free isC x) → Ok isB isC (orChain o n r p fs xs pol) (Free isC))
  | 0 => by
    refine ⟨fun p fs e pol _ he => ?_, fun p fs ms b pol _ _ hb => ?_, fun p fs ps pol _ hps => ?_,
      fun r p fs xs pol _ hr hxs => ?_, fun p fs ps pol _ hps => ?_, fun r p fs xs pol _ hr hxs => ?_⟩
    · rw [rec]; exact ok_floor hG he _
    · rw [recLets]; exact ok_floor hG hb _
    · rw [recAnd]; exact ok_floor hG (free_andOf hG.leafy hps) _
    · rw [andChain]; exact ok_bind (ok_floor hG (free_andOf hG.leafy hxs) _) fun _ hv => ok_bind (ok_guarded _ _ _ fun _ => free_eq hG.leafy hr hv) fun _ _ => ok_pure hv
    · rw [recOr]; exact ok_floor hG (free_orOf hG.leafy hps) _
    · rw [orChain]; exact ok_bind (ok_floor hG (free_orOf hG.leafy hxs) _) fun _ hv => ok_bind (ok_guarded _ _ _ fun _ => free_eq hG.leafy hr hv) fun _ _ => ok_pure hv
  | n + 1 => by
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := ok_gen hG n
    have hL := Leafy.of_uconst fun u h => hG.leaf u (hG.sub u h)
    refine ⟨fun p fs e pol hp he => ?_, fun p fs ms b pol hp hms hb => ?_, fun p fs ps pol hp hps => ?_,
      fun r p fs xs pol hp hr hxs => ?_, fun p fs ps pol hp hps => ?_, fun r p fs xs pol hp hr hxs => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact ok_bind (ok_outside e) fun _ _ => ok_pure he
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨hc, hb⟩ := free_assumeOf hab he
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact ok_bind (ok_outside e) fun _ _ => ok_pure he
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact ok_bind (ok_fresh_free hG _) fun f hf =>
              ok_bind (ok_guarded _ _ _ fun h => absurd h (by decide)) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ =>
              ok_bind (ok_noteFailure _) fun _ _ => ok_bind (ok_defn _ _) fun _ _ =>
              ok_bind (ok_fresh_b hG) fun h hh =>
              ok_bind (ok_define _ _ hp hh ((free_not hL hf))) fun _ _ =>
              ok_bind (hrec h fs c _ hh hc) fun c'' hc'' => ok_bind (ok_guarded _ _ _ fun _ => hc'') fun _ _ =>
              hrec p fs b pol hp hb
          · split
            · exact ok_bind (hrec p fs c _ hp hc) fun c' hc' =>
                ok_bind (ok_failure o p c' _ hL (fun n => hG.freshFree n _ _) hc') fun _ _ => hrec p fs b pol hp hb
            · exact ok_bind (ok_fresh_free hG _) fun f hf =>
                ok_bind (ok_guarded _ _ _ fun h => absurd h (by decide)) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ =>
                ok_bind (ok_noteFailure _) fun _ _ => ok_bind (ok_defn _ _) fun _ _ =>
                ok_bind (ok_fresh_b hG) fun h hh => ok_bind (ok_fresh_b hG) fun fl hfl =>
                ok_bind (ok_define _ _ hp hh ((free_not hL hf))) fun _ _ =>
                ok_bind (ok_define _ _ hp hfl (hf)) fun _ _ =>
                ok_bind (hrec h fs c _ hh hc) fun c'' hc'' => ok_bind (ok_guarded _ _ _ fun _ => hc'') fun _ _ =>
                ok_bind (hrec fl fs c _ hfl hc) fun e' he' => ok_bind (ok_guarded _ _ _ fun _ => free_not hL he') fun _ _ =>
                hrec p fs b pol hp hb
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        obtain ⟨hms, hb⟩ := free_letOf hl he
        exact hlets p fs marks b pol hp hms hb
      | none =>
      dsimp only
      cases e
      all_goals try dsimp only
      all_goals first
        | exact ok_recTail hG hL (fun a ha => hrec p fs a none hp ha) (fun a q ha => hrec p fs a q hp ha) he
        | skip
      case eq a b =>
        have ha : Free isC a := he.arg (by simp [argsOf])
        have hb : Free isC b := he.arg (by simp [argsOf])
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · exact ok_bind (hrec p fs a none hp ha) fun re1 h1 => ok_bind (hrec p fs b none hp hb) fun re2 h2 =>
            ok_bind (ok_fresh_free hG _) fun qe hqe =>
            ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hqe (free_eq hL h1 h2)) fun _ _ =>
            ok_bind (ok_meaning _ _) fun _ _ =>
            ok_bind (hrec p fs _ none hp (hG.repSelFree _ h1)) fun r1 hr1 =>
            ok_bind (hrec p fs _ none hp (hG.repSelFree _ h2)) fun r2 hr2 =>
            ok_bind (hrec p fs _ _ hp (hG.eqvFree _ _ _ he hr1 hr2)) fun d hd =>
            ok_bind (ok_notePolarized _ _ _) fun _ _ =>
            ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hqe hd) fun _ _ =>
            ok_bind (ok_typing _ _ _) fun _ _ => ok_pure hqe
        · exact ok_recTail hG hL (fun a ha => hrec p fs a none hp ha) (fun a q ha => hrec p fs a q hp ha) he
      case not x =>
        split
        · exact ok_recForall hL hG hp (fun p' a pol' hp' ha => hrec p' fs a pol' hp' ha) he
        · exact ok_bind (hrec p fs x _ hp (he.arg (by simp [argsOf]))) fun x' hx' => ok_pure (free_not hL hx')
      case imp l r =>
        have hl : Free isC l := he.arg (by simp [argsOf])
        have hr : Free isC r := he.arg (by simp [argsOf])
        split
        · exact hor p fs _ pol hp (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact free_not hL hl
            · exact hr)
        · exact ok_bind (hrec p fs l none hp hl) fun l' hl' => ok_bind (hrec p fs r none hp hr) fun r' hr' =>
            ok_pure (free_impliesC hL 1000 hl' hr')
      case and => exact hand p fs _ pol hp (free_andParts he)
      case or => exact hor p fs _ pol hp (free_orParts he)
      case ite c t el =>
        have hc : Free isC c := he.arg (by simp [argsOf])
        have ht : Free isC t := he.arg (by simp [argsOf])
        have hel : Free isC el := he.arg (by simp [argsOf])
        split
        · exact ok_pure he
        · refine ok_bind (ok_fresh_bFree hG) fun b1 ⟨hb1, hb1C⟩ => ok_bind (ok_fresh_b hG) fun b2 hb2 =>
            ok_bind (ok_fresh_free hG _) fun r hr => ?_
          refine ok_bind (hrec p fs c none hp hc) fun c' hc' => ?_
          refine ok_bind (ok_define _ _ hp hb1 (hc')) fun _ _ => ?_
          refine ok_bind (ok_define _ _ hp hb2 ((free_notC hL hc'))) fun _ _ => ?_
          refine ok_bind ok_get fun _ _ => ?_
          refine ok_bind (ok_own (hrec b1 _ t pol hb1 ht)) fun t' ht' => ?_
          refine ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hr ht') fun _ _ => ?_
          refine ok_bind ok_get fun _ _ => ?_
          refine ok_bind (ok_own (hrec b2 _ el pol hb2 hel)) fun el' hel' => ?_
          refine ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hr hel') fun _ _ => ?_
          refine ok_bind (ok_mergeCalls hG (fun q a hq ha => hrec q [] a none hq ha) hb1C _ _) fun _ _ => ?_
          exact ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol hp hb
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol hp (fun m' h => hms m' (by simp [h])) hb
        · next x v hv =>
          have hvf := free_letVarOf hv (hms m (by simp))
          refine ok_bind (hrec p fs v none hp hvf) fun re hre => ?_
          refine ok_bind (Q := Free isC) ?_ fun bound hbound =>
            hlets p fs ms _ pol hp (fun m' h => hms m' (by simp [h])) (free_replaceT hL hbound 1000 hb)
          unfold letBound
          split
          · exact ok_pure hre
          · exact ok_bind (ok_fresh_free hG _) fun lt hlt =>
              ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hlt hre) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hlt
    · rw [recAnd]
      have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, Free isC x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_andC hL fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact ok_pure (hg x (by rw [hx]; simp))
      · exact ok_bind (ok_fresh_free hG _) fun r hr =>
          ok_bind (hachain r p fs _ pol hp hr hg) fun m _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr
    · cases xs with
      | nil => rw [andChain]; exact ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hr (free_bool hL true)) fun _ _ => ok_pure (free_bool hL true)
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact ok_bind (hrec p fs x pol hp (hxs x (by simp))) fun x' hx' =>
            ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hr hx') fun _ _ => ok_pure hx'
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine ok_bind (hrec p fs x _ hp (hxs x (by simp))) fun x' hx' => ?_
          refine ok_bind (ok_fresh_bFree hG) fun b ⟨hb, hbC⟩ => ?_
          refine ok_bind (ok_define _ _ hp hb (hx')) fun _ _ => ?_
          refine ok_bind (ok_guarded _ _ _ fun _ => free_impliesC hL 1000 (free_notC hL hbC) (free_notC hL hr)) fun _ _ => ?_
          exact ok_bind (hachain r b _ (y :: ys) pol hb hr (fun z hz => hxs z (by simp_all))) fun rest hrest =>
            ok_pure (free_andOf hL fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption)
    · rw [recOr]
      have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, Free isC x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_orC hL fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact ok_pure (hg x (by rw [hx]; simp))
      · exact ok_bind (ok_fresh_free hG _) fun r hr =>
          ok_bind (hochain r p fs _ pol hp hr hg) fun m _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr
    · cases xs with
      | nil => rw [orChain]; exact ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hr (free_bool hL false)) fun _ _ => ok_pure (free_bool hL false)
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact ok_bind (hrec p fs x pol hp (hxs x (by simp))) fun x' hx' =>
            ok_bind (ok_guarded _ _ _ fun _ => free_eq hL hr hx') fun _ _ => ok_pure hx'
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine ok_bind (hrec p fs x _ hp (hxs x (by simp))) fun x' hx' => ?_
          refine ok_bind (ok_fresh_bFree hG) fun b ⟨hb, hbC⟩ => ?_
          refine ok_bind (ok_define _ _ hp hb ((free_notC hL hx'))) fun _ _ => ?_
          refine ok_bind (ok_guarded _ _ _ fun _ => free_impliesC hL 1000 (free_notC hL hbC) hr) fun _ _ => ?_
          exact ok_bind (hochain r b _ (y :: ys) pol hb hr (fun z hz => hxs z (by simp_all))) fun rest hrest =>
            ok_pure (free_orOf hL fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption)

/-- **The generator's path definitions are in the blocker's shape**: generating the clauses of an
expression that mentions none of the blockers that `isC` says, from a blocker `start`, every path
definition `(id, g, c)` defines a blocker `id` on a path `g` of a blocker, under a condition `c` that
mentions none of them either. -/
theorem genClauses_paths {o : Ops} (hG : Good o isB isC) {start e : SmtTerm} (hs : isB start)
    (he : Free isC e) (pol : Option Bool) (next : Nat) :
    ∀ q ∈ (genClauses o start e pol next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isC q.2.2.1 := by
  have h := ((ok_gen hG (genFuel e)).1 start [] e pol hs he) { next } ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [genClauses]
  exact h.2.paths

theorem genBody_paths {o : Ops} (hG : Good o isB isC) {start call e : SmtTerm} (hs : isB start)
    (he : Free isC e) (failing : Bool) (next : Nat) :
    ∀ q ∈ (genBody o start call e failing next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isC q.2.2.1 := by
  have h := ((ok_gen hG (genFuel e)).1 start [] e none hs he) { next } ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [genBody]
  exact h.2.paths

/-- The same of an instance of a quantifier (`genQuant`), at any matcher and blocker. -/
theorem genQuant_paths {o : Ops} (hG : Good o isB isC) {start e dom : SmtTerm} (hs : isB start)
    (he : Free isC e) (inst : Option SmtTerm) (failing : Bool) (next : Nat) :
    ∀ q ∈ (genQuant o start e dom inst failing next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isC q.2.2.1 := by
  have h := ((ok_gen hG (genFuel e)).1 start [] e none hs he) { next } ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  unfold genQuant
  exact h.2.paths
