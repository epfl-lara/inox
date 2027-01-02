/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CaseClauses
public import Inox.Certify.PartClauses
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
# What clauses say under the tests of items

The clauses of a field of a variable, or of an element of a set, hold under tests: that the value on the way
is of a constructor, or that the set has elements (`itemClauses`). `testedCases` gives what the clauses say
of the terms of the steps in each of the branches (`caseClauses`) where such tests hold, under these tests.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The hypotheses of the clause `t` that aren't among `U` or trivial. -/
def hypsOf (U : List SmtTerm) : SmtTerm → List SmtTerm
  | .imp h c => if heldBy U h then hypsOf U c else h :: hypsOf U c
  | _ => []

/-- The tests of the items of the clauses `Q`: the hypotheses of the clauses which state that a term is its
own class, where these aren't among `U`. -/
def itemTests (U Q : List SmtTerm) : List (List SmtTerm) :=
  (Q.filterMap fun c => match conclOf c with
    | .eq t (.Apply _ t') => if t = t' then match hypsOf U c with
      | [] => none
      | hs => some hs
      else none
    | _ => none).eraseDups

/-- The clauses of `caseClauses` where the tests of an item of `Q` hold too (`itemTests`), under these tests. -/
def testedCases (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) : List SmtTerm :=
  let ts := itemTests U Q
  if ts.isEmpty then [] else
    let base := caseClauses norm T U Q C
    ts.flatMap fun hs => ((caseClauses norm T (hs ++ U) Q C).filter fun c =>
      (match c with | .eq _ _ => true | _ => false) && !base.contains c).map (impsOf hs)

/-- The hypotheses of a clause that has a Boolean value have ones. -/
theorem hypsOf_bool {M : SmtModel} {U : List SmtTerm} : ∀ {t : SmtTerm} {b : Bool},
    __smtx_model_eval M t = .Boolean b → ∀ h ∈ hypsOf U t, ∃ b, __smtx_model_eval M h = .Boolean b := by
  intro t
  fun_induction hypsOf U t with
  | case3 => intro _ _ _ h; cases h
  | case1 h c _ ih | case2 h c _ ih =>
    intro b hb
    have hb : __smtx_model_eval_imp (__smtx_model_eval M h) (__smtx_model_eval M c) = .Boolean b := hb
    obtain ⟨x, hx⟩ : ∃ x, __smtx_model_eval M h = .Boolean x := by
      cases hh : __smtx_model_eval M h <;>
        first | exact ⟨_, rfl⟩ | (rw [hh] at hb; simp [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not] at hb)
    obtain ⟨y, hy⟩ : ∃ y, __smtx_model_eval M c = .Boolean y := by
      cases hc : __smtx_model_eval M c <;>
        first | exact ⟨_, rfl⟩ | (rw [hx, hc] at hb; simp [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not] at hb)
    first
    | exact ih hy
    | exact List.forall_mem_cons.mpr ⟨⟨x, hx⟩, ih hy⟩

/-- **The clauses of `testedCases` hold** where those of `Q`, the equations `C` and the terms `U` do. -/
theorem testedCases_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {norm : SmtTerm → SmtTerm}
    (hn : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) {T U Q C : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true)
    (hQ : ∀ u ∈ Q, __smtx_model_eval M u = .Boolean true)
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ testedCases norm T U Q C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold testedCases at hc
  dsimp only at hc
  split at hc
  · cases hc
  obtain ⟨hs, hhs, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hg, he⟩ := List.mem_filter.mp hg
  have hb : ∀ h ∈ hs, ∃ b, __smtx_model_eval M h = .Boolean b := by
    obtain ⟨q, hq, hh⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hhs)
    split at hh
    · split at hh
      · split at hh
        · cases hh
        · cases hh; exact hypsOf_bool (hQ q hq)
      · cases hh
    · cases hh
  refine (impsOf_holds ?_ hb).2 fun h =>
    caseClauses_true hty hw hn (fun u hu => (List.mem_append.mp hu).elim (h u) (hU u)) hQ hC g hg
  split at he
  · simp only [__smtx_model_eval]
    exact eval_eq_bool _ _
  · cases he

/-! ## The branches under tests, from those without

`testedCases` looks for cases once for each test. The cases without the tests say which of these matter: the
ones with a hypothesis that was looked up and isn't among the conditions. `masks` gives the tests of each
hypothesis as the bits of a number, and the functions below gather those that they look up. -/

section Logged

attribute [local instance 2000] smtBEq
local instance (priority := 2000) : LawfulBEq SmtTerm := smtBEq_lawful

/-- `leafW`, with the tests that it looks up. -/
def leafL (masks : SmtTerm → Nat) (mem : SmtTerm → Bool) : SmtTerm → Nat → Option SmtTerm × Nat
  | .imp h c, l => if heldW mem h then leafL masks mem c l else (none, l ||| masks h)
  | t, l => (some t, l)

/-- The first equation of `defs` that gives a term that `t` is equal to (`defW`), with the tests that it
looks up. -/
def defsL (masks : SmtTerm → Nat) (mem : SmtTerm → Bool) (t : SmtTerm) : List SmtTerm → Nat → Option SmtTerm × Nat
  | [], l => (none, l)
  | x :: xs, l => match leafL masks mem x l with
    | (some (.eq a b), l) => if a == t then (some b, l) else defsL masks mem t xs l
    | (_, l) => defsL masks mem t xs l

/-- `defW`, with the tests that it looks up. -/
def defL (defs : SmtTerm → List SmtTerm) (masks : SmtTerm → Nat) (mem : SmtTerm → Bool) (t : SmtTerm)
    (l : Nat) : Option SmtTerm × Nat :=
  match defsL masks mem t (defs t) l with
  | (none, l) => (none, l)
  | (some b, l) =>
    if decide (__smtx_typeof t = .None) || decide (__smtx_typeof t = .RegLan) then (none, l) else (some b, l)

/-- `resolveW`, with the tests that it looks up. -/
def resolveL (defs : SmtTerm → List SmtTerm) (masks : SmtTerm → Nat) (mem : SmtTerm → Bool) :
    Nat → SmtTerm → Nat → SmtTerm × Nat
  | 0, t, l => (t, l)
  | n + 1, .ite c a b, l =>
    if heldW mem c then resolveL defs masks mem n a l
    else if heldW mem (.not c) then resolveL defs masks mem n b (l ||| masks c)
    else (.ite c a b, l ||| masks c ||| masks (.not c))
  | n + 1, t, l => match defL defs masks mem t l with
    | (some u, l) => resolveL defs masks mem n u l
    | (none, l) => match t with
      | .eq a b =>
        let (a, l) := resolveL defs masks mem n a l
        let (b, l) := resolveL defs masks mem n b l
        (.eq a b, l)
      | .Apply (.DtSel s d i j) x =>
        let (x, l) := resolveL defs masks mem n x l
        (.Apply (.DtSel s d i j) x, l)
      | .Apply (.Apply (.UConst s T) y) x =>
        let (y, l) := resolveL defs masks mem n y l
        let (x, l) := resolveL defs masks mem n x l
        (.Apply (.Apply (.UConst s T) y) x, l)
      | .Apply (.UConst s T) x =>
        let (x, l) := resolveL defs masks mem n x l
        (.Apply (.UConst s T) x, l)
      | t => (t, l)

/-- Whether one of the clauses `xs` has the conclusion `g` under the conditions, with the tests that are
looked up. -/
def anyL (masks : SmtTerm → Nat) (mem : SmtTerm → Bool) (g : SmtTerm) : List SmtTerm → Nat → Bool × Nat
  | [], l => (false, l)
  | x :: xs, l => match leafL masks mem x l with
    | (some c, l) => if c == g then (true, l) else anyL masks mem g xs l
    | (none, l) => anyL masks mem g xs l

/-- `casesW`, with the tests that it looks up. -/
def casesL (inQ : SmtTerm → Bool) (concl defs : SmtTerm → List SmtTerm) (masks : SmtTerm → Nat) (g : SmtTerm) :
    Nat → (SmtTerm → Bool) → Nat → Bool × Nat
  | 0, _, l => (false, l)
  | n + 1, mem, l =>
    let (g', l) := resolveL defs masks mem 16 g l
    if inQ g' then (true, l) else
      match anyL masks mem g' (concl g') l with
      | (true, l) => (true, l)
      | (false, l) => match condOf g' with
        | none => (false, l)
        | some c => if decide (__smtx_typeof c = .Bool) then
            match casesL inQ concl defs masks g n (fun x => x == c || mem x) l with
            | (false, l) => (false, l)
            | (true, l) => casesL inQ concl defs masks g n (fun x => x == .not c || mem x) l
          else (false, l)

section

/-- That the conditions `mem'` have those of `mem`, and no others that the tests with `P` say. -/
def Agree (P : Nat → Prop) (masks : SmtTerm → Nat) (mem mem' : SmtTerm → Bool) : Prop :=
  ∀ x, (mem x = true → mem' x = true) ∧ (mem x = false → P (masks x) → mem' x = false)

variable {P : Nat → Prop} {masks : SmtTerm → Nat} {mem mem' : SmtTerm → Bool}

theorem Agree.cons (h : Agree P masks mem mem') (c : SmtTerm) :
    Agree P masks (fun x => x == c || mem x) (fun x => x == c || mem' x) := by
  intro x
  have := h x
  cases hx : x == c <;> simp_all

theorem Agree.held (h : Agree P masks mem mem') {c : SmtTerm} (hc : heldW mem c = true) :
    heldW mem' c = true := by
  unfold heldW at hc ⊢
  simp only [Bool.or_eq_true, or_assoc] at hc ⊢
  exact hc.imp_left (h c).1

theorem Agree.not_held (h : Agree P masks mem mem') {c : SmtTerm} (hc : ¬ heldW mem c = true)
    (hp : P (masks c)) : ¬ heldW mem' c = true := by
  unfold heldW at hc ⊢
  simp only [Bool.or_eq_true, or_assoc, not_or] at hc ⊢
  exact ⟨by simp [(h c).2 (Bool.eq_false_iff.mpr hc.1) hp], hc.2⟩

variable (hP : ∀ {a b : Nat}, P (a ||| b) → P a ∧ P b) (hA : Agree P masks mem mem')
include hP hA

theorem leafL_eq (t : SmtTerm) (l : Nat) (h : P (leafL masks mem t l).2) :
    P l ∧ (leafL masks mem t l).1 = leafW mem' t := by
  fun_induction leafL masks mem t l with
  | case1 a c l ha ih => simpa only [leafW, hA.held ha, ite_true] using ih h
  | case2 a c l ha =>
    refine ⟨(hP h).1, ?_⟩
    rw [leafW, ite_eq_right (hA.not_held ha (hP h).2)]
  | case3 t l ht =>
    refine ⟨h, ?_⟩
    unfold leafW
    split
    · exact absurd rfl (ht _ _)
    · rfl

theorem defsL_eq (t : SmtTerm) (xs : List SmtTerm) (l : Nat) (h : P (defsL masks mem t xs l).2) :
    P l ∧ (defsL masks mem t xs l).1 = xs.findSome? fun x => match leafW mem' x with
      | some (.eq a b) => if a == t then some b else none
      | _ => none := by
  induction xs generalizing l with
  | nil => exact ⟨h, rfl⟩
  | cons x xs ih =>
    have hl := leafL_eq hP hA x l
    rw [List.findSome?_cons]
    unfold defsL at h ⊢
    generalize leafL masks mem x l = r at h hl ⊢
    obtain ⟨o, l'⟩ := r
    split at h
    · next a b l'' he =>
      cases he
      split at h
      · next hab =>
        obtain ⟨h1, h2⟩ := hl h
        exact ⟨h1, by simp only [← h2, hab, ite_true]⟩
      · next hab =>
        obtain ⟨h1, h2⟩ := ih _ h
        obtain ⟨h3, h4⟩ := hl h1
        exact ⟨h3, by simp only [← h4, hab, ← h2]; rfl⟩
    · next l'' ho he =>
      cases he
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨h3, h4⟩ := hl h1
      refine ⟨h3, ?_⟩
      rw [← h4]
      dsimp only at ho ⊢
      split
      · next hx =>
        split at hx
        · exact (ho _ _ rfl).elim
        · cases hx
      · exact h2

theorem defL_eq (defs : SmtTerm → List SmtTerm) (t : SmtTerm) (l : Nat)
    (h : P (defL defs masks mem t l).2) :
    P l ∧ (defL defs masks mem t l).1 = defW defs mem' t := by
  have hl := defsL_eq hP hA t (defs t) l
  have hw : ∀ o, o = (defsL masks mem t (defs t) l).1 → P (defsL masks mem t (defs t) l).2 →
      defW defs mem' t = match o with
        | none => none
        | some b => if decide (__smtx_typeof t = .None) || decide (__smtx_typeof t = .RegLan) then none
          else some b := fun o ho h => by
    rw [ho, (hl h).2]
    rfl
  unfold defL at h ⊢
  generalize defsL masks mem t (defs t) l = r at h hl hw ⊢
  obtain ⟨o, l'⟩ := r
  cases o with
  | none => exact ⟨(hl h).1, (hw _ rfl h).symm⟩
  | some b =>
    dsimp only at h hl hw ⊢
    have h' : P l' := by split at h <;> exact h
    rw [hw _ rfl h']
    exact ⟨(hl h').1, by dsimp only; split <;> rfl⟩

theorem resolveL_eq (defs : SmtTerm → List SmtTerm) (n : Nat) (t : SmtTerm) (l : Nat)
    (h : P (resolveL defs masks mem n t l).2) :
    P l ∧ (resolveL defs masks mem n t l).1 = resolveW defs mem' n t := by
  induction n generalizing t l with
  | zero => exact ⟨h, by rfl⟩
  | succ n ih =>
    by_cases hi : ∃ c a b, t = .ite c a b
    · obtain ⟨c, a, b, rfl⟩ := hi
      simp only [resolveL] at h ⊢
      simp only [resolveW]
      split at h
      · next hc => simpa only [hc, hA.held hc, ite_true] using ih _ _ h
      · next hc =>
        split at h
        · next hd =>
          obtain ⟨h1, h2⟩ := ih _ _ h
          simp only [hc, hd, hA.held hd, hA.not_held hc (hP h1).2, ite_true]
          exact ⟨(hP h1).1, h2⟩
        · next hd =>
          obtain ⟨h1, h2⟩ := hP h
          simp only [hc, hd, hA.not_held hd h2, hA.not_held hc (hP h1).2]
          exact ⟨(hP h1).1, rfl⟩
    · have hl := defL_eq hP hA defs t l
      rw [resolveL.eq_def] at h ⊢
      rw [resolveW.eq_def]
      split at h
      · exact absurd ‹n + 1 = 0› (Nat.succ_ne_zero n)
      · exact absurd ⟨_, _, _, rfl⟩ hi
      obtain rfl := Nat.succ.inj ‹n + 1 = _ + 1›
      dsimp only at h hl ⊢
      generalize defL defs masks mem _ _ = r at h hl ⊢
      obtain ⟨o, l'⟩ := r
      cases o with
      | some u =>
        obtain ⟨h1, h2⟩ := ih _ _ h
        obtain ⟨h3, h4⟩ := hl h1
        refine ⟨h3, ?_⟩
        simp only [← h4, h2]
      | none =>
        dsimp only at h hl ⊢
        split at h
        · obtain ⟨h1, h2⟩ := ih _ _ h
          obtain ⟨h3, h4⟩ := ih _ _ h1
          obtain ⟨h5, h6⟩ := hl h3
          exact ⟨h5, by simp only [← h6, h2, h4]⟩
        · obtain ⟨h3, h4⟩ := ih _ _ h
          obtain ⟨h5, h6⟩ := hl h3
          exact ⟨h5, by simp only [← h6, h4]⟩
        · obtain ⟨h1, h2⟩ := ih _ _ h
          obtain ⟨h3, h4⟩ := ih _ _ h1
          obtain ⟨h5, h6⟩ := hl h3
          exact ⟨h5, by simp only [← h6, h2, h4]⟩
        · obtain ⟨h3, h4⟩ := ih _ _ h
          obtain ⟨h5, h6⟩ := hl h3
          exact ⟨h5, by simp only [← h6, h4]⟩
        · obtain ⟨h5, h6⟩ := hl h
          exact ⟨h5, by simp only [← h6]⟩

theorem anyL_eq (g : SmtTerm) (xs : List SmtTerm) (l : Nat) (h : P (anyL masks mem g xs l).2) :
    P l ∧ (anyL masks mem g xs l).1 = xs.any fun x => leafW mem' x == some g := by
  induction xs generalizing l with
  | nil => exact ⟨h, rfl⟩
  | cons x xs ih =>
    have hl := leafL_eq hP hA x l
    rw [List.any_cons]
    unfold anyL at h ⊢
    generalize leafL masks mem x l = r at h hl ⊢
    obtain ⟨o, l'⟩ := r
    cases o with
    | none =>
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨h3, h4⟩ := hl h1
      exact ⟨h3, by rw [← h4]; exact h2⟩
    | some c =>
      dsimp only at h hl ⊢
      split at h
      · next hc =>
        obtain ⟨h3, h4⟩ := hl h
        rw [← h4]
        simp only [hc, ite_true]
        exact ⟨h3, by simp [eq_of_beq hc]⟩
      · next hc =>
        obtain ⟨h1, h2⟩ := ih _ h
        obtain ⟨h3, h4⟩ := hl h1
        rw [← h4, ite_eq_right hc]
        refine ⟨h3, h2.trans ?_⟩
        have : (some c == some g) = false := by
          rw [Bool.eq_false_iff]; intro he; exact hc (by simpa using he)
        rw [this, Bool.false_or]

omit hA in
theorem casesL_eq (inQ : SmtTerm → Bool) (concl defs : SmtTerm → List SmtTerm) (g : SmtTerm) (n : Nat)
    {mem mem' : SmtTerm → Bool} (hA : Agree P masks mem mem') (l : Nat)
    (h : P (casesL inQ concl defs masks g n mem l).2) :
    P l ∧ (casesL inQ concl defs masks g n mem l).1 = casesW inQ concl defs g n mem' := by
  induction n generalizing mem mem' l with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    have hr := resolveL_eq hP hA defs 16 g l
    rw [casesL] at h ⊢
    rw [casesW]
    generalize resolveL defs masks mem 16 g l = r at h hr ⊢
    obtain ⟨g', l1⟩ := r
    dsimp only at h hr ⊢
    split at h
    · next hq =>
      obtain ⟨h1, rfl⟩ := hr h
      exact ⟨h1, by simp [hq]⟩
    next hq =>
    rw [ite_eq_right hq]
    have ha := anyL_eq hP hA g' (concl g') l1
    generalize anyL masks mem g' (concl g') l1 = r at h ha ⊢
    obtain ⟨b, l2⟩ := r
    cases b with
    | true =>
      obtain ⟨h1, h2⟩ := ha h
      obtain ⟨h3, rfl⟩ := hr h1
      exact ⟨h3, by simp [hq, ← h2]⟩
    | false =>
      dsimp only at h ha ⊢
      have fin : ∀ {b l3}, P l3 → (P l3 → P l2 ∧ b = (match condOf g' with
          | some c => decide (__smtx_typeof c = .Bool) &&
              casesW inQ concl defs g n (fun x => x == c || mem' x) &&
              casesW inQ concl defs g n (fun x => x == .not c || mem' x)
          | none => false)) → P l ∧ b = (let g' := resolveW defs mem' 16 g
            inQ g' || ((concl g').any fun x => leafW mem' x == some g') || match condOf g' with
              | some c => decide (__smtx_typeof c = .Bool) &&
                  casesW inQ concl defs g n (fun x => x == c || mem' x) &&
                  casesW inQ concl defs g n (fun x => x == .not c || mem' x)
              | none => false) := by
        intro b l3 hl hb
        obtain ⟨h1, h2⟩ := hb hl
        obtain ⟨h3, h4⟩ := ha h1
        obtain ⟨h5, rfl⟩ := hr h3
        exact ⟨h5, by simp only [hq, ← h4, Bool.false_or, h2]⟩
      split at h
      · next hc => exact fin h fun h => ⟨h, by simp only [hc]⟩
      next c hc =>
      split at h
      swap
      · next ht =>
        rw [ite_eq_right ht]
        exact fin h fun h => ⟨h, by simp only [hc, ht]; rfl⟩
      next ht =>
      rw [ite_eq_left ht]
      have h1 := ih (hA.cons c) l2
      generalize casesL inQ concl defs masks g n (fun x => x == c || mem x) l2 = r at h h1 ⊢
      obtain ⟨b, l3⟩ := r
      cases b with
      | false => exact fin h fun h => ⟨(h1 h).1, by simp only [hc, ← (h1 h).2, Bool.and_false, Bool.false_and]⟩
      | true =>
        have h2 := ih (hA.cons (.not c)) l3
        refine fin h fun h => ?_
        obtain ⟨h3, h4⟩ := h2 h
        obtain ⟨h5, h6⟩ := h1 h3
        exact ⟨h5, by simp [hc, ht, ← h6, ← h4]⟩

end

/-- The tests of `ts` of each hypothesis, as the bits of a number, where the first is the `i`-th bit. -/
def maskTab : Nat → List (List SmtTerm) → Std.HashMap SmtTerm Nat
  | _, [] => ∅
  | i, hs :: ts => hs.foldr (fun h m => m.insert h (m.getD h 0 ||| 1 <<< i)) (maskTab (i + 1) ts)

theorem maskTab_testBit {hs : List SmtTerm} {h : SmtTerm} (hh : h ∈ hs) : ∀ {ts : List (List SmtTerm)} {i j : Nat},
    ts[j]? = some hs → ((maskTab i ts).getD h 0).testBit (i + j) = true
  | [], _, _, hj => by cases hj
  | hs' :: ts, i, j, hj => by
    unfold maskTab
    generalize hm : maskTab (i + 1) ts = m
    have hk : ∀ (xs : List SmtTerm) (k : Nat), (m.getD h 0).testBit k = true ∨ (h ∈ xs ∧ k = i) →
        ((xs.foldr (fun h m => m.insert h (m.getD h 0 ||| 1 <<< i)) m).getD h 0).testBit k = true := by
      intro xs k
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro hx
        rw [List.foldr_cons, Std.HashMap.getD_insert]
        split
        · next he =>
          obtain rfl := eq_of_beq he
          rw [Nat.testBit_or, Bool.or_eq_true]
          rcases hx with hx | ⟨-, rfl⟩
          · exact .inl (ih (.inl hx))
          · exact .inr (by simp)
        · next he =>
          refine ih (hx.imp_right fun hx => ⟨(List.mem_cons.mp hx.1).resolve_left fun h => ?_, hx.2⟩)
          exact he (by simp [h])
    cases j with
    | zero => cases hj; exact hk _ _ (.inr ⟨hh, rfl⟩)
    | succ j =>
      have := maskTab_testBit hh (ts := ts) (i := i + 1) (j := j) (by simpa using hj)
      rw [hm] at this
      exact hk _ _ (.inl (by rwa [Nat.add_assoc, Nat.add_comm 1 j] at this))

/-- The values that `f` gives the terms `xs`. -/
def tabOf {β : Type} (xs : List (SmtTerm × β)) : Std.HashMap SmtTerm β :=
  xs.foldr (fun x m => m.insert x.1 x.2) ∅

theorem tabOf_get? {β : Type} (f : SmtTerm → β) (xs : List SmtTerm) (t : SmtTerm) :
    (tabOf (xs.map fun x => (x, f x)))[t]? = if t ∈ xs then some (f t) else none := by
  induction xs with
  | nil => simp [tabOf]
  | cons x xs ih =>
    unfold tabOf at ih ⊢
    rw [List.map_cons, List.foldr_cons, Std.HashMap.getElem?_insert, ih]
    by_cases h : x = t
    · subst h; simp
    · have h' : ¬ t = x := fun he => h he.symm
      simp [h, h']

/-- `pairsOf`, of the terms `as` and `es` with their forms, where `fsts` and `snds` are the sides of the
conclusions and `by1` gives these by the first one. -/
def pairsF (fsts snds : Std.HashSet SmtTerm) (by1 : Std.HashMap SmtTerm (List (SmtTerm × SmtTerm)))
    (as es : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let read := fun (S : Std.HashSet SmtTerm) (ts : List (SmtTerm × SmtTerm)) => ts.filterMap fun (t, u) =>
    let open_ := (condOf u).isSome
    if open_ || S.contains u then some (t, u, open_) else none
  let es := read snds es
  (read fsts as).flatMap fun (a, u, oa) =>
    let vs := if oa then [] else by1.getD u []
    es.filterMap fun (e, v, oe) =>
      if oa || oe || vs.any fun p => p.2 == v then some (.eq a e) else none

/-- The two sides of the conclusions of `Q` that are equations. -/
def endsOf (Q : List SmtTerm) : List (SmtTerm × SmtTerm) := Q.filterMap fun x => match conclOf x with
  | .eq a b => some (a, b)
  | _ => none

theorem pairsF_eq (form : SmtTerm → SmtTerm) (Q as es : List SmtTerm) :
    pairsF (.ofList ((endsOf Q).map Prod.fst)) (.ofList ((endsOf Q).map Prod.snd))
      (groupBy (fun p => some p.1) (endsOf Q)) (as.map fun t => (t, form t)) (es.map fun t => (t, form t)) =
      pairsOf form Q as es := by
  rw [pairsOf_eq_tab]
  simp only [pairsF, pairsOfTab, List.filterMap_map]
  rfl

theorem pairsOf_isEq {form : SmtTerm → SmtTerm} {Q as es : List SmtTerm} {g : SmtTerm}
    (h : g ∈ pairsOf form Q as es) : ∃ a b, g = .eq a b := by
  simp only [pairsOf, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem caseTerms_isEq {T Q C : List SmtTerm} {g : SmtTerm} (h : g ∈ (caseTerms T Q C).2.2.2) :
    ∃ a b, g = .eq a b := by
  simp only [caseTerms, List.mem_filterMap] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · cases h

/-- `caseClauses` and `testedCases`, where the cases of a test are looked for only for the terms whose cases
without the tests look one of its hypotheses up. -/
def allCases (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) : List SmtTerm × List SmtTerm :=
  let ts := itemTests U Q
  let (C, es, as, cs) := caseTerms T Q C
  let Cs := groupBy defKey C
  let Us := Std.HashSet.ofList U
  let Qs := Std.HashSet.ofList Q
  let Qc := groupBy (some <| conclOf ·) Q
  let M := maskTab 0 ts
  let ends := endsOf Q
  let fsts := Std.HashSet.ofList (ends.map Prod.fst)
  let snds := Std.HashSet.ofList (ends.map Prod.snd)
  let by1 := groupBy (fun p => some p.1) ends
  let form := fun (t : SmtTerm) =>
    let u := norm t
    (t, u, resolveL (Cs.getD · []) (M.getD · 0) Us.contains 15 u 0)
  let as := as.map form
  let es := es.map form
  let G := (pairsF fsts snds by1 (as.map fun x => (x.1, x.2.2.1)) (es.map fun x => (x.1, x.2.2.1)) ++ cs).map
    fun g => (g, if Qs.contains g then (g, true, 0) else
      let u := norm g
      (u, casesL Qs.contains (Qc.getD · []) (Cs.getD · []) (M.getD · 0) u 6 Us.contains 0))
  let tab := tabOf G
  (G.filterMap fun x => if x.2.2.1 && !Qs.contains x.1 then some x.1 else none,
    ts.zipIdx.flatMap fun (hs, i) =>
      let mem := fun x => hs.any (x == ·) || Us.contains x
      let form := fun (x : SmtTerm × SmtTerm × SmtTerm × Nat) =>
        (x.1, if x.2.2.2.testBit i then resolveW (Cs.getD · []) mem 15 x.2.1 else x.2.2.1)
      ((pairsF fsts snds by1 (as.map form) (es.map form) ++ cs).filter fun g => match tab[g]? with
        | some (u, b, l) => !b && l.testBit i && casesW Qs.contains (Qc.getD · []) (Cs.getD · []) u 6 mem
        | none => !Qs.contains g && casesW Qs.contains (Qc.getD · []) (Cs.getD · []) (norm g) 6 mem).map (impsOf hs))

theorem allCases_eq (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) :
    allCases norm T U Q C = (caseClauses norm T U Q C, testedCases norm T U Q C) := by
  have hS : ∀ (Q : List SmtTerm) (x), (Std.HashSet.ofList Q).contains x = decide (x ∈ Q) := fun Q x => by
    rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff]
    simp
  have hc : ∀ (Q : List SmtTerm) x, @List.contains _ instBEqOfDecidableEq Q x = decide (x ∈ Q) :=
    fun Q x => by simp
  -- the forms and the cases without the tests
  have hA0 : ∀ m, Agree (fun _ => True) m (Std.HashSet.ofList U).contains (Std.HashSet.ofList U).contains :=
    fun m x => ⟨id, fun h _ => h⟩
  have hr0 : ∀ C m n t, (resolveL ((groupBy defKey C).getD · []) m (Std.HashSet.ofList U).contains n t 0).1 =
      resolve C U n t := fun C m n t =>
    (resolveL_eq (fun _ => ⟨trivial, trivial⟩) (hA0 m) _ n t 0 trivial).2.trans (resolveW_eq C (hS U) n t)
  have hc0 : ∀ C m g, (casesL (Std.HashSet.ofList Q).contains ((groupBy (some <| conclOf ·) Q).getD · [])
      ((groupBy defKey C).getD · []) m g 6 (Std.HashSet.ofList U).contains 0).1 = casesB Q C g 6 U := fun C m g =>
    (casesL_eq (fun _ => ⟨trivial, trivial⟩) _ _ _ g 6 (hA0 m) 0 trivial).2.trans (casesW_eq (hS Q) C g 6 (hS U))
  have hbase := caseClauses_terms norm T U Q C
  unfold allCases testedCases
  have hcs := fun g => caseTerms_isEq (T := T) (Q := Q) (C := C) (g := g)
  have ht : ∀ hs, caseClauses norm T (hs ++ U) Q C = _ := fun hs => caseClauses_terms norm T (hs ++ U) Q C
  simp only [ht]
  generalize hb : caseClauses norm T U Q C = base at hbase ⊢
  generalize caseTerms T Q C = X at hbase hcs ⊢
  obtain ⟨C, es, as, cs⟩ := X
  dsimp only at hbase hcs ⊢
  simp only [List.map_map, Function.comp_def, hr0, pairsF_eq]
  generalize hgs : pairsOf (fun t => resolve C U 15 (norm t)) Q as es ++ cs = gs at hbase ⊢
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [hbase, List.filterMap_map, ← List.filterMap_eq_filter]
    refine List.filterMap_congr fun g _ => ?_
    simp only [Function.comp_def, hS, hc, Option.guard]
    by_cases hq : g ∈ Q
    · simp [hq]
    · simp [hq, hc0]
  dsimp only
  have hz : ∀ {G : List SmtTerm → List SmtTerm} (ts : List (List SmtTerm)),
      (if ts.isEmpty then [] else ts.flatMap G) = ts.zipIdx.flatMap fun x => G x.1 := by
    intro G ts
    have : ts.flatMap G = (ts.zipIdx.map Prod.fst).flatMap G := by rw [List.zipIdx_map_fst]
    rw [List.flatMap_map] at this
    rw [← this]
    cases ts <;> rfl
  rw [hz]
  refine List.flatMap_congr fun ⟨hs, i⟩ hi => ?_
  dsimp only
  have hi : (itemTests U Q)[i]? = some hs := by simpa [List.mem_zipIdx_iff_getElem?] using hi
  have hm : ∀ x, (hs.any (x == ·) || (Std.HashSet.ofList U).contains x) = decide (x ∈ hs ++ U) := by
    intro x
    rw [hS, Bool.eq_iff_iff]
    simp
  have hA : Agree (fun l => l.testBit i = false) ((maskTab 0 (itemTests U Q)).getD · 0)
      (Std.HashSet.ofList U).contains fun x => hs.any (x == ·) || (Std.HashSet.ofList U).contains x := by
    intro x
    refine ⟨fun h => by simp only [h, Bool.or_true], fun h hx => ?_⟩
    refine (hm x).trans ?_
    rw [hS] at h
    have : x ∉ hs := fun hxs => by
      have := maskTab_testBit hxs (i := 0) hi
      rw [Nat.zero_add] at this
      exact Bool.false_ne_true (hx.symm.trans this)
    simpa [this] using h
  have hP : ∀ {a b : Nat}, (a ||| b).testBit i = false → a.testBit i = false ∧ b.testBit i = false := by
    intro a b h
    simpa [Nat.testBit_or] using h
  have hform : ∀ t, (if (resolveL ((groupBy defKey C).getD · []) ((maskTab 0 (itemTests U Q)).getD · 0)
        (Std.HashSet.ofList U).contains 15 (norm t) 0).2.testBit i then
      resolveW ((groupBy defKey C).getD · []) (fun x => hs.any (x == ·) || (Std.HashSet.ofList U).contains x)
        15 (norm t) else resolve C U 15 (norm t)) = resolve C (hs ++ U) 15 (norm t) := by
    intro t
    split
    · exact resolveW_eq C hm 15 _
    · next h =>
      rw [← hr0, ← resolveW_eq C hm 15]
      exact (resolveL_eq hP hA _ 15 _ 0 (Bool.eq_false_iff.mpr h)).2
  simp only [hform]
  congr 1
  rw [List.filter_filter]
  refine List.filter_congr fun g hg => ?_
  obtain ⟨a, b, rfl⟩ := (List.mem_append.mp hg).elim pairsOf_isEq (hcs g)
  clear hg
  dsimp only
  generalize SmtTerm.eq a b = g
  have hbg : @List.contains _ instBEqOfDecidableEq base g = (decide (g ∈ gs) && (!decide (g ∈ Q) && casesB Q C (norm g) 6 U)) := by
    rw [hc, hbase, Bool.eq_iff_iff]
    simp [List.mem_filter]
  rw [tabOf_get?]
  simp only [hbg, hS, hc, Bool.true_and]
  have hw := casesW_eq (hS Q) C (norm g) 6 hm
  simp only [hS] at hw
  by_cases hgs : g ∈ gs
  swap
  · simp [hgs, hw]
  by_cases hq : g ∈ Q
  · simp [hgs, hq]
  have h0 := hc0 C ((maskTab 0 (itemTests U Q)).getD · 0) (norm g)
  have h1 := casesL_eq hP (Std.HashSet.ofList Q).contains ((groupBy (some <| conclOf ·) Q).getD · [])
      ((groupBy defKey C).getD · []) (norm g) 6 hA 0
  simp only [hS] at h0 h1
  simp only [hgs, hq, ite_true, decide_true, decide_false, Bool.not_false, Bool.true_and, ← h0, ← hw]
  generalize casesL _ _ _ _ _ _ _ _ = r at h1 ⊢
  obtain ⟨b, l⟩ := r
  cases b
  · cases hl : l.testBit i
    · simp [← (h1 hl).2]
    · simp [hl]
  · simp

end Logged

end Inox.Certify
