/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Horn
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Unit propagation over true and false literals

`Inox.Rules.Coverage.saturate` follows the chains that make a literal true. Facts such as those of
`Dispatched` rules, `(=> (not rest) (not b))`, need the other direction too: a target that is false
makes false what enables it. `propagate C S` computes the literals, terms with their truth values,
that the clauses of `C` and the literals `S` make known, round after round until a round adds
nothing (`ugive`): the operands of a negation, of a true conjunction, of a false disjunction and
of a false implication; an operand of a false conjunction whose other operand is known true, and
dually for disjunctions and implications; the conclusion of a true implication whose premise is
known true, and its premise where its conclusion is known false; a side of an equality whose other
side is known, with the same value where the equality is true, and with the other value where it
is false and the side is a Boolean term; the branch of a conditional whose condition is known.
Each round that adds something adds a literal of a subterm of the clauses and of `S` that it did
not have, so the rounds are bounded (`propagate_closed`), and the literals are true in the models of
`C` where those of `S` are (`propagate_sound`).

`unitFact C t` checks a fact `(=> b φ)`: from `b` true and `φ` false, the propagation makes a term
both true and false (`unitFact_sound`). `unitFact_enables` proves that it accepts the facts
`(=> (not c) (not b))` where a clause `(=> b c)` enables `c`, as the `Enables` steps of the dispatch
of an application make it.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-! ## Evaluation -/

theorem ev_not {M : SmtModel} {x : SmtTerm} {v : Bool}
    (h : __smtx_model_eval M (.not x) = .Boolean v) : __smtx_model_eval M x = .Boolean (!v) := by
  simp only [__smtx_model_eval] at h
  cases hx : __smtx_model_eval M x <;> simp_all [__smtx_model_eval_not, native_not]

theorem ev_and {M : SmtModel} {x y : SmtTerm} {v : Bool}
    (h : __smtx_model_eval M (.and x y) = .Boolean v) :
    ∃ a c, __smtx_model_eval M x = .Boolean a ∧ __smtx_model_eval M y = .Boolean c ∧
      v = (a && c) := by
  simp only [__smtx_model_eval] at h
  cases hx : __smtx_model_eval M x <;> cases hy : __smtx_model_eval M y <;>
    simp_all [__smtx_model_eval_and, native_and]

theorem ev_or {M : SmtModel} {x y : SmtTerm} {v : Bool}
    (h : __smtx_model_eval M (.or x y) = .Boolean v) :
    ∃ a c, __smtx_model_eval M x = .Boolean a ∧ __smtx_model_eval M y = .Boolean c ∧
      v = (a || c) := by
  simp only [__smtx_model_eval] at h
  cases hx : __smtx_model_eval M x <;> cases hy : __smtx_model_eval M y <;>
    simp_all [__smtx_model_eval_or, native_or]

theorem ev_imp {M : SmtModel} {x y : SmtTerm} {v : Bool}
    (h : __smtx_model_eval M (.imp x y) = .Boolean v) :
    ∃ a c, __smtx_model_eval M x = .Boolean a ∧ __smtx_model_eval M y = .Boolean c ∧
      v = (!a || c) := by
  simp only [__smtx_model_eval] at h
  cases hx : __smtx_model_eval M x <;> cases hy : __smtx_model_eval M y <;>
    simp_all [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_or,
      native_not]

theorem ev_eq_true {M : SmtModel} {x y : SmtTerm} {w : Bool}
    (h : __smtx_model_eval M (.eq x y) = .Boolean true) (hx : __smtx_model_eval M x = .Boolean w) :
    __smtx_model_eval M y = .Boolean w := by
  simp only [__smtx_model_eval, hx] at h
  cases hy : __smtx_model_eval M y <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem ev_eq_true' {M : SmtModel} {x y : SmtTerm} {w : Bool}
    (h : __smtx_model_eval M (.eq x y) = .Boolean true) (hy : __smtx_model_eval M y = .Boolean w) :
    __smtx_model_eval M x = .Boolean w := by
  simp only [__smtx_model_eval, hy] at h
  cases hx : __smtx_model_eval M x <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem ev_eq_false {M : SmtModel} {x y : SmtTerm} {w u : Bool}
    (h : __smtx_model_eval M (.eq x y) = .Boolean false) (hx : __smtx_model_eval M x = .Boolean w)
    (hy : __smtx_model_eval M y = .Boolean u) : u = !w := by
  simp only [__smtx_model_eval, hx, hy] at h
  cases w <;> cases u <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem ev_ite {M : SmtModel} {k x y : SmtTerm} {c : Bool}
    (hk : __smtx_model_eval M k = .Boolean c) :
    __smtx_model_eval M (.ite k x y) = if c then __smtx_model_eval M x else __smtx_model_eval M y := by
  cases c <;> simp [__smtx_model_eval, hk, __smtx_model_eval_ite]

/-! ## Propagation -/

/-- A term with its truth value. -/
abbrev Lit := SmtTerm × Bool

/-- `x` has the value `w`: it is that constant, or `S` says so. -/
def known (S : List Lit) (x : SmtTerm) (w : Bool) : Bool :=
  decide (x = .Boolean w) || S.contains (x, w)

/-- The literals that `φ` having the value `v` gives where those of `S` hold. -/
def ugive (S : List Lit) : SmtTerm → Bool → List Lit
  | φ@(.not x), v => (φ, v) :: ugive S x (!v)
  | φ@(.and x y), v => (φ, v) :: (if v then ugive S x true ++ ugive S y true else
      (if known S x true then ugive S y false else []) ++
        (if known S y true then ugive S x false else []))
  | φ@(.or x y), v => (φ, v) :: (if v then
      (if known S x false then ugive S y true else []) ++
        (if known S y false then ugive S x true else [])
      else ugive S x false ++ ugive S y false)
  | φ@(.imp k ψ), v => (φ, v) :: (if v then
      (if known S k true then ugive S ψ true else []) ++
        (if known S ψ false then ugive S k false else [])
      else ugive S k true ++ ugive S ψ false)
  | φ@(.eq p ψ), v => (φ, v) :: (
      (if known S p true then (if v then ugive S ψ true else
        if decide (__smtx_typeof ψ = .Bool) then ugive S ψ false else []) else []) ++
      (if known S p false then (if v then ugive S ψ false else
        if decide (__smtx_typeof ψ = .Bool) then ugive S ψ true else []) else []) ++
      (if known S ψ true then (if v then ugive S p true else
        if decide (__smtx_typeof p = .Bool) then ugive S p false else []) else []) ++
      (if known S ψ false then (if v then ugive S p false else
        if decide (__smtx_typeof p = .Bool) then ugive S p true else []) else []))
  | φ@(.ite k a b), v => (φ, v) :: ((if known S k true then ugive S a v else []) ++
      (if known S k false then ugive S b v else []))
  | φ, v => [(φ, v)]

/-- The subterms of `φ`, through the connectives that `ugive` follows. -/
def subsAll : SmtTerm → List SmtTerm
  | φ@(.not x) => φ :: subsAll x
  | φ@(.and x y) => φ :: (subsAll x ++ subsAll y)
  | φ@(.or x y) => φ :: (subsAll x ++ subsAll y)
  | φ@(.imp x y) => φ :: (subsAll x ++ subsAll y)
  | φ@(.eq x y) => φ :: (subsAll x ++ subsAll y)
  | φ@(.ite k a b) => φ :: (subsAll k ++ subsAll a ++ subsAll b)
  | φ => [φ]

/-- The new literals of a round: what the clauses of `C`, which are true, and the literals of `S`
ugive. -/
def uround (C : List SmtTerm) (S : List Lit) : List Lit :=
  ((C.map (·, true) ++ S).flatMap fun l => ugive S l.1 l.2).filter fun l => !S.contains l

/-- Rounds of `uround` until one adds nothing, or the fuel runs out. -/
def usat (C : List SmtTerm) : Nat → List Lit → List Lit
  | 0, S => S
  | n + 1, S =>
    let N := uround C S
    if N.isEmpty then S else usat C n (S ++ N)

/-- The literals of the subterms of the clauses of `C` and of the terms of `S`. -/
def ulits (C : List SmtTerm) (S : List Lit) : List Lit :=
  (C ++ S.map Prod.fst).flatMap fun t => (subsAll t).flatMap fun u => [(u, true), (u, false)]

/-- The literals that the clauses of `C` and the literals `S` make known. -/
def propagate (C : List SmtTerm) (S : List Lit) : List Lit :=
  usat C (ulits C S).length S

/-! ## Soundness -/

/-- The literals of `S` are true in `M`. -/
def LitsHold (M : SmtModel) (S : List Lit) : Prop :=
  ∀ l ∈ S, __smtx_model_eval M l.1 = .Boolean l.2

theorem known_sound {M : SmtModel} {S : List Lit} (hS : LitsHold M S) {x : SmtTerm} {w : Bool}
    (h : known S x w = true) : __smtx_model_eval M x = .Boolean w := by
  simp only [known, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with rfl | h
  · simp [__smtx_model_eval]
  · exact hS _ h

theorem ugive_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {S : List Lit}
    (hS : LitsHold M S) (φ : SmtTerm) (v : Bool) (hφ : __smtx_model_eval M φ = .Boolean v) :
    LitsHold M (ugive S φ v) := by
  intro l hl
  cases φ with
  | not x =>
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hφ
    · exact ugive_sound hty hwf hS x _ (ev_not hφ) l hl
  | and x y =>
    obtain ⟨a, c, hx, hy, hv⟩ := ev_and hφ
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hφ
    · cases v
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hl
        rcases hl with hl | hl
        · split at hl
          · next hk =>
            have := known_sound hS hk; rw [hx] at this; cases this
            have : c = false := by simpa using hv.symm
            subst this
            exact ugive_sound hty hwf hS y _ hy l hl
          · cases hl
        · split at hl
          · next hk =>
            have := known_sound hS hk; rw [hy] at this; cases this
            have : a = false := by simpa using hv.symm
            subst this
            exact ugive_sound hty hwf hS x _ hx l hl
          · cases hl
      · simp only [↓reduceIte, List.mem_append] at hl
        have ha : a = true := by revert hv; cases a <;> cases c <;> simp
        have hc : c = true := by revert hv; cases a <;> cases c <;> simp
        subst ha hc
        rcases hl with hl | hl
        · exact ugive_sound hty hwf hS x _ hx l hl
        · exact ugive_sound hty hwf hS y _ hy l hl
  | or x y =>
    obtain ⟨a, c, hx, hy, hv⟩ := ev_or hφ
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hφ
    · cases v
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hl
        have ha : a = false := by revert hv; cases a <;> cases c <;> simp
        have hc : c = false := by revert hv; cases a <;> cases c <;> simp
        subst ha hc
        rcases hl with hl | hl
        · exact ugive_sound hty hwf hS x _ hx l hl
        · exact ugive_sound hty hwf hS y _ hy l hl
      · simp only [↓reduceIte, List.mem_append] at hl
        rcases hl with hl | hl
        · split at hl
          · next hk =>
            have := known_sound hS hk; rw [hx] at this; cases this
            have : c = true := by simpa using hv.symm
            subst this
            exact ugive_sound hty hwf hS y _ hy l hl
          · cases hl
        · split at hl
          · next hk =>
            have := known_sound hS hk; rw [hy] at this; cases this
            have : a = true := by simpa using hv.symm
            subst this
            exact ugive_sound hty hwf hS x _ hx l hl
          · cases hl
  | imp k ψ =>
    obtain ⟨a, c, hk, hψ, hv⟩ := ev_imp hφ
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hφ
    · cases v
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hl
        have ha : a = true := by revert hv; cases a <;> cases c <;> simp
        have hc : c = false := by revert hv; cases a <;> cases c <;> simp
        subst ha hc
        rcases hl with hl | hl
        · exact ugive_sound hty hwf hS k _ hk l hl
        · exact ugive_sound hty hwf hS ψ _ hψ l hl
      · simp only [↓reduceIte, List.mem_append] at hl
        rcases hl with hl | hl
        · split at hl
          · next hkk =>
            have := known_sound hS hkk; rw [hk] at this; cases this
            have : c = true := by simpa using hv.symm
            subst this
            exact ugive_sound hty hwf hS ψ _ hψ l hl
          · cases hl
        · split at hl
          · next hkk =>
            have := known_sound hS hkk; rw [hψ] at this; cases this
            have : a = false := by simpa using hv.symm
            subst this
            exact ugive_sound hty hwf hS k _ hk l hl
          · cases hl
  | eq p ψ =>
    simp only [ugive, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | ((hl | hl) | hl) | hl
    · exact hφ
    · split at hl
      · next hk =>
        have hp := known_sound hS hk
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte] at hl
          split at hl
          · next hb =>
            obtain ⟨u, hu⟩ := eval_bool hty hwf (by simpa using hb)
            have := ev_eq_false hφ hp hu
            subst this
            exact ugive_sound hty hwf hS ψ _ hu l hl
          · cases hl
        · exact ugive_sound hty hwf hS ψ _ (ev_eq_true hφ hp) l hl
      · cases hl
    · split at hl
      · next hk =>
        have hp := known_sound hS hk
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte] at hl
          split at hl
          · next hb =>
            obtain ⟨u, hu⟩ := eval_bool hty hwf (by simpa using hb)
            have := ev_eq_false hφ hp hu
            subst this
            exact ugive_sound hty hwf hS ψ _ hu l hl
          · cases hl
        · exact ugive_sound hty hwf hS ψ _ (ev_eq_true hφ hp) l hl
      · cases hl
    · split at hl
      · next hk =>
        have hq := known_sound hS hk
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte] at hl
          split at hl
          · next hb =>
            obtain ⟨u, hu⟩ := eval_bool hty hwf (by simpa using hb)
            have := ev_eq_false hφ hu hq
            have : u = !true := by revert this; cases u <;> simp
            subst this
            exact ugive_sound hty hwf hS p _ hu l hl
          · cases hl
        · exact ugive_sound hty hwf hS p _ (ev_eq_true' hφ hq) l hl
      · cases hl
    · split at hl
      · next hk =>
        have hq := known_sound hS hk
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte] at hl
          split at hl
          · next hb =>
            obtain ⟨u, hu⟩ := eval_bool hty hwf (by simpa using hb)
            have := ev_eq_false hφ hu hq
            have : u = !false := by revert this; cases u <;> simp
            subst this
            exact ugive_sound hty hwf hS p _ hu l hl
          · cases hl
        · exact ugive_sound hty hwf hS p _ (ev_eq_true' hφ hq) l hl
      · cases hl
  | ite k a b =>
    simp only [ugive, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hl | hl
    · exact hφ
    · split at hl
      · next hk =>
        have hkv := known_sound hS hk
        have := ev_ite (x := a) (y := b) hkv
        simp only [↓reduceIte] at this
        exact ugive_sound hty hwf hS a _ (by rw [← this]; exact hφ) l hl
      · cases hl
    · split at hl
      · next hk =>
        have hkv := known_sound hS hk
        have := ev_ite (x := a) (y := b) hkv
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        exact ugive_sound hty hwf hS b _ (by rw [← this]; exact hφ) l hl
      · cases hl
  | _ =>
    simp only [ugive, List.mem_singleton] at hl
    subst hl; exact hφ

theorem uround_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) {S : List Lit} (hS : LitsHold M S) :
    LitsHold M (uround C S) := by
  intro l hl
  simp only [uround, List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_map] at hl
  obtain ⟨⟨l', hl', hl⟩, _⟩ := hl
  rcases hl' with ⟨φ, hφ, rfl⟩ | hl'
  · exact ugive_sound hty hwf hS φ true (hC φ hφ) l hl
  · exact ugive_sound hty hwf hS l'.1 l'.2 (hS l' hl') l hl

theorem usat_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) :
    ∀ (n : Nat) (S : List Lit), LitsHold M S → LitsHold M (usat C n S)
  | 0, _, hS => hS
  | n + 1, S, hS => by
    simp only [usat]
    split
    · exact hS
    · refine usat_sound hty hwf hC n _ ?_
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hS l hl
      · exact uround_sound hty hwf hC hS l hl

/-- The literals of `propagate C S` are true in the models of `C` where those of `S` are. -/
theorem propagate_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) {S : List Lit} (hS : LitsHold M S) :
    LitsHold M (propagate C S) :=
  usat_sound hty hwf hC _ S hS

/-! ## Facts -/

/-- Some term is both true and false among the literals `S`. -/
def clash (S : List Lit) : Bool :=
  S.any fun l => l.2 && S.contains (l.1, false)

/-- The fact `(=> b φ)` holds in the models of `C`: where `b` is true and `φ` false, the
propagation makes a term both true and false. -/
def unitFact (C : List SmtTerm) : SmtTerm → Bool
  | .imp b φ => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      clash (propagate C [(b, true), (φ, false)])
  | _ => false

theorem clash_sound {M : SmtModel} {S : List Lit} (hS : LitsHold M S) : clash S = false := by
  cases h : clash S with
  | false => rfl
  | true =>
    simp only [clash, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨t, v⟩, hl, hv, hf⟩ := h
    simp only at hv hf
    subst hv
    have h1 := hS _ hl
    have h2 := hS _ hf
    simp only at h1 h2
    rw [h1] at h2; cases h2

theorem unitFact_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) {t : SmtTerm}
    (h : unitFact C t = true) : __smtx_model_eval M t = .Boolean true := by
  cases t with
  | imp b φ =>
    simp only [unitFact, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, hφ⟩, hcl⟩ := h
    obtain ⟨vb, hvb⟩ := eval_bool hty hwf hb
    obtain ⟨vφ, hvφ⟩ := eval_bool hty hwf hφ
    cases vb with
    | false =>
      simp only [__smtx_model_eval, hvb, hvφ, __smtx_model_eval_imp, __smtx_model_eval_not,
        __smtx_model_eval_or, native_not, native_or]
      cases vφ <;> rfl
    | true =>
      cases vφ with
      | true =>
        simp only [__smtx_model_eval, hvb, hvφ, __smtx_model_eval_imp, __smtx_model_eval_not,
          __smtx_model_eval_or, native_not, native_or]
        rfl
      | false =>
        have hS : LitsHold M [(b, true), (φ, false)] := by
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hvb
          · exact hvφ
        have := clash_sound (propagate_sound hty hwf hC hS)
        rw [hcl] at this; cases this
  | _ => simp [unitFact] at h

/-! ## Closure -/

theorem subsAll_self (φ : SmtTerm) : φ ∈ subsAll φ := by
  cases φ <;> simp [subsAll]

theorem subsAll_trans (u : SmtTerm) : ∀ t ∈ subsAll u, ∀ x ∈ subsAll t, x ∈ subsAll u := by
  intro t ht x hx
  cases u with
  | not a =>
    simp only [subsAll, List.mem_cons] at ht ⊢
    rcases ht with rfl | ht
    · simpa [subsAll] using hx
    · exact Or.inr (subsAll_trans a t ht x hx)
  | and a b =>
    simp only [subsAll, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with rfl | ht | ht
    · simpa [subsAll] using hx
    · exact Or.inr (Or.inl (subsAll_trans a t ht x hx))
    · exact Or.inr (Or.inr (subsAll_trans b t ht x hx))
  | or a b =>
    simp only [subsAll, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with rfl | ht | ht
    · simpa [subsAll] using hx
    · exact Or.inr (Or.inl (subsAll_trans a t ht x hx))
    · exact Or.inr (Or.inr (subsAll_trans b t ht x hx))
  | imp a b =>
    simp only [subsAll, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with rfl | ht | ht
    · simpa [subsAll] using hx
    · exact Or.inr (Or.inl (subsAll_trans a t ht x hx))
    · exact Or.inr (Or.inr (subsAll_trans b t ht x hx))
  | eq a b =>
    simp only [subsAll, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with rfl | ht | ht
    · simpa [subsAll] using hx
    · exact Or.inr (Or.inl (subsAll_trans a t ht x hx))
    · exact Or.inr (Or.inr (subsAll_trans b t ht x hx))
  | ite k a b =>
    simp only [subsAll, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with rfl | (ht | ht) | ht
    · simpa [subsAll, or_assoc] using hx
    · exact Or.inr (Or.inl (Or.inl (subsAll_trans k t ht x hx)))
    · exact Or.inr (Or.inl (Or.inr (subsAll_trans a t ht x hx)))
    · exact Or.inr (Or.inr (subsAll_trans b t ht x hx))
  | _ =>
    simp only [subsAll, List.mem_singleton] at ht
    subst ht; exact hx

theorem ugive_subs (S : List Lit) (φ : SmtTerm) (v : Bool) : ∀ l ∈ ugive S φ v, l.1 ∈ subsAll φ := by
  intro l hl
  cases φ with
  | not x =>
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact subsAll_self _
    · exact List.mem_cons_of_mem _ (ugive_subs S x _ l hl)
  | and x y =>
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact subsAll_self _
    · simp only [subsAll, List.mem_cons, List.mem_append]
      split_ifs at hl <;> simp only [List.mem_append, List.not_mem_nil, or_false, false_or] at hl <;>
        first
        | (rcases hl with hl | hl
           · first | exact Or.inr (Or.inl (ugive_subs S x _ l hl)) | exact Or.inr (Or.inr (ugive_subs S y _ l hl))
           · first | exact Or.inr (Or.inl (ugive_subs S x _ l hl)) | exact Or.inr (Or.inr (ugive_subs S y _ l hl)))
        | exact Or.inr (Or.inl (ugive_subs S x _ l hl))
        | exact Or.inr (Or.inr (ugive_subs S y _ l hl))
  | or x y =>
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact subsAll_self _
    · simp only [subsAll, List.mem_cons, List.mem_append]
      split_ifs at hl <;> simp only [List.mem_append, List.not_mem_nil, or_false, false_or] at hl <;>
        first
        | (rcases hl with hl | hl
           · first | exact Or.inr (Or.inl (ugive_subs S x _ l hl)) | exact Or.inr (Or.inr (ugive_subs S y _ l hl))
           · first | exact Or.inr (Or.inl (ugive_subs S x _ l hl)) | exact Or.inr (Or.inr (ugive_subs S y _ l hl)))
        | exact Or.inr (Or.inl (ugive_subs S x _ l hl))
        | exact Or.inr (Or.inr (ugive_subs S y _ l hl))
  | imp x y =>
    simp only [ugive, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact subsAll_self _
    · simp only [subsAll, List.mem_cons, List.mem_append]
      split_ifs at hl <;> simp only [List.mem_append, List.not_mem_nil, or_false, false_or] at hl <;>
        first
        | (rcases hl with hl | hl
           · first | exact Or.inr (Or.inl (ugive_subs S x _ l hl)) | exact Or.inr (Or.inr (ugive_subs S y _ l hl))
           · first | exact Or.inr (Or.inl (ugive_subs S x _ l hl)) | exact Or.inr (Or.inr (ugive_subs S y _ l hl)))
        | exact Or.inr (Or.inl (ugive_subs S x _ l hl))
        | exact Or.inr (Or.inr (ugive_subs S y _ l hl))
  | eq x y =>
    simp only [ugive, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hl
    · exact subsAll_self _
    · simp only [subsAll, List.mem_cons, List.mem_append]
      have hx := ugive_subs S x
      have hy := ugive_subs S y
      rcases hl with ((hl | hl) | hl) | hl <;> split_ifs at hl <;>
        first
        | exact absurd hl (List.not_mem_nil)
        | exact Or.inr (Or.inl (hx _ l hl))
        | exact Or.inr (Or.inr (hy _ l hl))
  | ite k a b =>
    simp only [ugive, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hl
    · exact subsAll_self _
    · simp only [subsAll, List.mem_cons, List.mem_append]
      have ha := ugive_subs S a
      have hb := ugive_subs S b
      rcases hl with hl | hl <;> split_ifs at hl <;>
        first
        | exact absurd hl (List.not_mem_nil)
        | exact Or.inr (Or.inl (Or.inr (ha _ l hl)))
        | exact Or.inr (Or.inr (hb _ l hl))
  | _ =>
    simp only [ugive, List.mem_singleton] at hl
    subst hl; simp [subsAll]

/-- `S` has every literal that the clauses of `C` and its literals give. -/
def UClosed (C : List SmtTerm) (S : List Lit) : Prop :=
  ∀ l ∈ C.map (·, true) ++ S, ∀ l' ∈ ugive S l.1 l.2, l' ∈ S

/-- The literals of a subterm of the roots of `U`. -/
theorem mem_ulits {C : List SmtTerm} {S : List Lit} {t u : SmtTerm}
    (hu : u ∈ C ++ S.map Prod.fst) (ht : t ∈ subsAll u) (w : Bool) : (t, w) ∈ ulits C S := by
  simp only [ulits, List.mem_flatMap]
  exact ⟨u, hu, t, ht, by cases w <;> simp⟩

theorem mem_ulits_iff {C : List SmtTerm} {S : List Lit} {l : Lit} (h : l ∈ ulits C S) :
    ∃ u ∈ C ++ S.map Prod.fst, l.1 ∈ subsAll u := by
  simp only [ulits, List.mem_flatMap] at h
  obtain ⟨u, hu, t, ht, hl⟩ := h
  refine ⟨u, hu, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> exact ht

theorem ucountP_lt {U : List Lit} {p q : Lit → Bool} (hpq : ∀ x ∈ U, q x = true → p x = true)
    {t : Lit} (ht : t ∈ U) (hp : p t = true) (hq : q t = false) :
    U.countP q < U.countP p := by
  induction U with
  | nil => cases ht
  | cons u U ih =>
    have hpq' : ∀ x ∈ U, q x = true → p x = true := fun x hx => hpq x (List.mem_cons_of_mem u hx)
    have hle : U.countP q ≤ U.countP p :=
      List.countP_mono_left (fun x hx hqx => hpq' x hx hqx)
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [List.countP_cons_of_neg (by simp [hq]), List.countP_cons_of_pos hp]; omega
    · have := ih hpq' ht
      by_cases hqu : q u = true
      · rw [List.countP_cons_of_pos hqu, List.countP_cons_of_pos (hpq u List.mem_cons_self hqu)]
        omega
      · rw [List.countP_cons_of_neg hqu]
        by_cases hpu : p u = true
        · rw [List.countP_cons_of_pos hpu]; omega
        · rw [List.countP_cons_of_neg hpu]; omega

/-- The literals of `S`, and those that a round gives from them, are among those of `U`. -/
theorem uround_in {C : List SmtTerm} {S0 S : List Lit}
    (hS : ∀ l ∈ S, l ∈ ulits C S0) : ∀ l ∈ uround C S, l ∈ ulits C S0 := by
  intro l hl
  simp only [uround, List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_map] at hl
  obtain ⟨⟨l', hl', hl⟩, _⟩ := hl
  have hsub := ugive_subs S l'.1 l'.2 l hl
  rcases hl' with ⟨φ, hφ, rfl⟩ | hl'
  · exact mem_ulits (List.mem_append_left _ hφ) hsub l.2
  · obtain ⟨u, hu, ht⟩ := mem_ulits_iff (hS l' hl')
    exact mem_ulits hu (subsAll_trans u _ ht _ hsub) l.2

theorem usat_closed (C : List SmtTerm) (S0 : List Lit) :
    ∀ (n : Nat) (S : List Lit), (∀ l ∈ S, l ∈ ulits C S0) →
      (ulits C S0).countP (fun l => !S.contains l) ≤ n → UClosed C (usat C n S) ∧ S ⊆ usat C n S
  | 0, S, hin, h => by
    simp only [usat]
    refine ⟨fun l hl l' hl' => ?_, fun _ h => h⟩
    have hU : l' ∈ ulits C S0 := by
      have := uround_in (C := C) (S0 := S0) hin l'
      by_cases hn : S.contains l' = true
      · exact hin _ (List.contains_iff_mem.mp hn)
      · apply this
        simp only [uround, List.mem_filter, List.mem_flatMap]
        exact ⟨⟨l, hl, hl'⟩, by simpa using hn⟩
    have h0 : (ulits C S0).countP (fun l => !S.contains l) = 0 := by omega
    have := (List.countP_eq_zero.mp h0) l' hU
    simpa using this
  | n + 1, S, hin, h => by
    simp only [usat]
    split
    · next hN =>
      refine ⟨fun l hl l' hl' => ?_, fun _ h => h⟩
      by_contra hn
      have : l' ∈ uround C S := by
        simp only [uround, List.mem_filter, List.mem_flatMap]
        exact ⟨⟨l, hl, hl'⟩, by simpa using hn⟩
      simp [List.isEmpty_iff] at hN
      rw [hN] at this; cases this
    · next hN =>
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using hN)
      have hU : t ∈ ulits C S0 := uround_in hin t ht
      have hnS : S.contains t = false := by
        have := (List.mem_filter.mp ht).2
        simpa using this
      have hlt := ucountP_lt (U := ulits C S0) (p := fun l => !S.contains l)
        (q := fun l' => !(S ++ uround C S).contains l')
        (fun x _ hx => by
          simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff] at hx ⊢
          exact hx.1)
        hU (by rw [hnS]; rfl) (by simp [ht])
      have hin' : ∀ l ∈ S ++ uround C S, l ∈ ulits C S0 := by
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hin l hl
        · exact uround_in hin l hl
      obtain ⟨hcl, hsub⟩ := usat_closed C S0 n (S ++ uround C S) hin' (by omega)
      exact ⟨hcl, fun x hx => hsub (List.mem_append_left _ hx)⟩

/-- `propagate C S` has the literals of `S` and every literal that the clauses of `C` and its own
literals give. -/
theorem propagate_closed (C : List SmtTerm) (S : List Lit) :
    UClosed C (propagate C S) ∧ S ⊆ propagate C S :=
  usat_closed C S _ S (fun l hl => mem_ulits (List.mem_append_right _ (List.mem_map_of_mem hl))
    (subsAll_self _) l.2 |> fun h => by simpa using h) List.countP_le_length

theorem mem_ugive_self (S : List Lit) (φ : SmtTerm) (v : Bool) : (φ, v) ∈ ugive S φ v := by
  cases φ <;> simp [ugive]

/-- `unitFact` accepts `(=> (not c) (not b))` where a clause `(=> b c)` of `C` enables `c`. -/
theorem unitFact_enables {C : List SmtTerm} {b c : SmtTerm} (h : SmtTerm.imp b c ∈ C)
    (hb : __smtx_typeof (SmtTerm.not c) = .Bool) (hc : __smtx_typeof (SmtTerm.not b) = .Bool) :
    unitFact C (.imp (.not c) (.not b)) = true := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C [(.not c, true), (.not b, false)]
  set R := propagate C [(.not c, true), (.not b, false)]
  have h1 : (SmtTerm.not c, true) ∈ R := hsub (by simp)
  have h2 : (SmtTerm.not b, false) ∈ R := hsub (by simp)
  have hcf : (c, false) ∈ R :=
    hcl _ (List.mem_append_right _ h1) _ (by simp [ugive, mem_ugive_self])
  have hbt : (b, true) ∈ R :=
    hcl _ (List.mem_append_right _ h2) _ (by simp [ugive, mem_ugive_self])
  have hct : (c, true) ∈ R := by
    refine hcl (.imp b c, true) (List.mem_append_left _ (List.mem_map_of_mem h)) _ ?_
    have hk : known R b true = true := by simp [known, hbt]
    simp [ugive, hk, mem_ugive_self]
  simp only [unitFact, hb, hc, decide_true, Bool.true_and]
  simp only [clash, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨(c, true), hct, rfl, hcf⟩

/-! ## The propagation, with the literals in tables

`ugive` looks each subterm up in the list `S`, so that `propagate` compares each subterm of the clauses
with every literal, and `uround` adds a literal as often as it is given. `unitFactM` keeps the literals
in two tables, of the true terms and of the false ones, and adds each once. The compiler uses it for
`unitFact` (`unitFact_eq_M`). -/

/-- The terms that are true and those that are false. -/
structure LitSet where
  yes : LitMap := ∅
  no : LitMap := ∅

/-- The table of the terms of the value `v`. -/
@[inline] def LitSet.side (m : LitSet) (v : Bool) : LitMap := if v then m.yes else m.no

/-- `l` is one of the literals of `m`. -/
@[inline] def LitSet.has (m : LitSet) (l : Lit) : Bool := (m.side l.2)[l.1]?.isSome

/-- `m` with the literal `l`. -/
@[inline] def LitSet.add (m : LitSet) (l : Lit) : LitSet :=
  let ⟨yes, no⟩ := m
  if l.2 then ⟨yes.insert l.1 true, no⟩ else ⟨yes, no.insert l.1 false⟩

/-- `m` has the literals of the list `S`. -/
def LitSet.Of (m : LitSet) (S : List Lit) : Prop := ∀ l, m.has l = true ↔ l ∈ S

theorem LitSet.has_add (m : LitSet) (l l' : Lit) :
    (m.add l).has l' = true ↔ l' = l ∨ m.has l' = true := by
  obtain ⟨t, v⟩ := l
  obtain ⟨u, w⟩ := l'
  cases v <;> cases w <;> simp [LitSet.add, LitSet.has, LitSet.side, @eq_comm _ u t]

/-- `ugive`, where `kn` says what is known. -/
def ugiveBy (kn : SmtTerm → Bool → Bool) : SmtTerm → Bool → List Lit
  | φ@(.not x), v => (φ, v) :: ugiveBy kn x (!v)
  | φ@(.and x y), v => (φ, v) :: (if v then ugiveBy kn x true ++ ugiveBy kn y true else
      (if kn x true then ugiveBy kn y false else []) ++
        (if kn y true then ugiveBy kn x false else []))
  | φ@(.or x y), v => (φ, v) :: (if v then
      (if kn x false then ugiveBy kn y true else []) ++
        (if kn y false then ugiveBy kn x true else [])
      else ugiveBy kn x false ++ ugiveBy kn y false)
  | φ@(.imp k ψ), v => (φ, v) :: (if v then
      (if kn k true then ugiveBy kn ψ true else []) ++
        (if kn ψ false then ugiveBy kn k false else [])
      else ugiveBy kn k true ++ ugiveBy kn ψ false)
  | φ@(.eq p ψ), v => (φ, v) :: (
      (if kn p true then (if v then ugiveBy kn ψ true else
        if decide (__smtx_typeof ψ = .Bool) then ugiveBy kn ψ false else []) else []) ++
      (if kn p false then (if v then ugiveBy kn ψ false else
        if decide (__smtx_typeof ψ = .Bool) then ugiveBy kn ψ true else []) else []) ++
      (if kn ψ true then (if v then ugiveBy kn p true else
        if decide (__smtx_typeof p = .Bool) then ugiveBy kn p false else []) else []) ++
      (if kn ψ false then (if v then ugiveBy kn p false else
        if decide (__smtx_typeof p = .Bool) then ugiveBy kn p true else []) else []))
  | φ@(.ite k a b), v => (φ, v) :: ((if kn k true then ugiveBy kn a v else []) ++
      (if kn k false then ugiveBy kn b v else []))
  | φ, v => [(φ, v)]

theorem ugiveBy_known (S : List Lit) (φ : SmtTerm) (v : Bool) :
    ugiveBy (known S) φ v = ugive S φ v := by
  fun_induction ugive S φ v <;> simp_all [ugiveBy]

/-- `known`, in the literals of `m`. -/
@[inline] def LitSet.known (m : LitSet) (x : SmtTerm) (w : Bool) : Bool :=
  decide (x = .Boolean w) || m.has (x, w)

theorem LitSet.Of.known_eq {m : LitSet} {S : List Lit} (h : m.Of S) :
    m.known = Coverage.known S := by
  funext x w
  have : m.has (x, w) = S.contains (x, w) := by
    rw [Bool.eq_iff_iff, h, List.contains_iff_mem]
  simp only [LitSet.known, Coverage.known, this]

/-- `m` with the literals of `ls`, and those that it did not have, before those of `N`. -/
def LitSet.addNew : List Lit → LitSet → List Lit → LitSet × List Lit
  | [], m, N => (m, N)
  | l :: ls, m, N => if m.has l then addNew ls m N else addNew ls (m.add l) (l :: N)

theorem LitSet.addNew_spec : ∀ (ls : List Lit) (m : LitSet) (N : List Lit),
    (∀ l, (addNew ls m N).1.has l = true ↔ m.has l = true ∨ l ∈ ls) ∧
      (∀ l, l ∈ (addNew ls m N).2 ↔ l ∈ N ∨ (l ∈ ls ∧ m.has l = false))
  | [], m, N => by simp [addNew]
  | a :: ls, m, N => by
    unfold addNew
    split
    · next ha =>
      obtain ⟨h1, h2⟩ := addNew_spec ls m N
      refine ⟨fun l => ?_, fun l => ?_⟩
      · rw [h1, List.mem_cons]
        constructor
        · rintro (h | h) <;> simp [h]
        · rintro (h | rfl | h) <;> simp [*]
      · rw [h2, List.mem_cons]
        constructor
        · rintro (h | ⟨h, h'⟩) <;> simp [*]
        · rintro (h | ⟨rfl | h, h'⟩)
          · simp [h]
          · rw [ha] at h'; cases h'
          · simp [*]
    · next ha =>
      obtain ⟨h1, h2⟩ := addNew_spec ls (m.add a) (a :: N)
      have hf : ∀ l, (m.add a).has l = false ↔ l ≠ a ∧ m.has l = false := fun l => by
        rw [Bool.eq_false_iff, ne_eq, LitSet.has_add, not_or, Bool.eq_false_iff]
      refine ⟨fun l => ?_, fun l => ?_⟩
      · rw [h1, LitSet.has_add, List.mem_cons]
        tauto
      · rw [h2, hf, List.mem_cons, List.mem_cons]
        have ha' : m.has a = false := by simpa using ha
        constructor
        · rintro ((rfl | h) | ⟨h, -, h'⟩) <;> simp [*]
        · rintro (h | ⟨rfl | h, h'⟩)
          · simp [h]
          · simp
          · by_cases hl : l = a <;> simp [*]

/-- `usat`, where `m` has the literals of `T`, in tables. -/
def usatM (C : List SmtTerm) : Nat → LitSet → List Lit → LitSet × List Lit
  | 0, m, T => (m, T)
  | n + 1, m, T =>
    let (m', N) := LitSet.addNew
      (C.flatMap (ugiveBy m.known · true) ++ T.flatMap fun l => ugiveBy m.known l.1 l.2) m []
    if N.isEmpty then (m, T) else usatM C n m' (N ++ T)

theorem usatM_spec (C : List SmtTerm) : ∀ (n : Nat) {m : LitSet} {T S : List Lit},
    m.Of S → (∀ l, l ∈ T ↔ l ∈ S) →
      (usatM C n m T).1.Of (usat C n S) ∧ ∀ l, l ∈ (usatM C n m T).2 ↔ l ∈ usat C n S
  | 0, _, _, _, hm, hT => ⟨hm, hT⟩
  | n + 1, m, T, S, hm, hT => by
    have hs := LitSet.addNew_spec
      (C.flatMap (ugiveBy m.known · true) ++ T.flatMap fun l => ugiveBy m.known l.1 l.2) m []
    simp only [usatM, usat]
    generalize LitSet.addNew _ m [] = r at hs ⊢
    obtain ⟨m', N⟩ := r
    obtain ⟨h1, h2⟩ := hs
    have hg : ∀ l, l ∈ C.flatMap (ugiveBy m.known · true) ++
        (T.flatMap fun l => ugiveBy m.known l.1 l.2) ↔
        l ∈ (C.map (·, true) ++ S).flatMap fun l => ugive S l.1 l.2 := by
      intro l
      simp only [hm.known_eq, ugiveBy_known, List.flatMap_append, List.flatMap_map, List.mem_append,
        List.mem_flatMap, hT]
    have hf : ∀ l, m.has l = false ↔ l ∉ S := fun l => by rw [Bool.eq_false_iff, ne_eq, hm]
    have hN : ∀ l, l ∈ N ↔ l ∈ uround C S := fun l => by
      have := h2 l
      simp only at this
      rw [this, hg, hf]
      simp [uround, or_and_right]
    have he : N.isEmpty = (uround C S).isEmpty := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
        List.eq_nil_iff_forall_not_mem]
      simp only [hN]
    simp only [he]
    split
    · exact ⟨hm, hT⟩
    · refine usatM_spec C n (fun l => ?_) (fun l => ?_)
      · have := h1 l
        simp only at this
        rw [this, hm, hg, List.mem_append]
        by_cases hl : l ∈ S <;> simp [hl, uround]
      · rw [List.mem_append, List.mem_append, hN, hT, or_comm]

/-- `unitFact`, with the literals in tables. -/
def unitFactM (C : List SmtTerm) : SmtTerm → Bool
  | .imp b φ => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      (let S := [(b, true), (φ, false)]
       let (m, T) := usatM C (ulits C S).length ((LitSet.add {} (b, true)).add (φ, false)) S
       T.any fun l => l.2 && m.has (l.1, false))
  | _ => false

@[csimp] theorem unitFact_eq_M : @unitFact = @unitFactM := by
  funext C t
  cases t with
  | imp b φ =>
    simp only [unitFact, unitFactM, propagate]
    congr 1
    obtain ⟨h1, h2⟩ := usatM_spec C (ulits C [(b, true), (φ, false)]).length
      (m := (LitSet.add {} (b, true)).add (φ, false)) (T := [(b, true), (φ, false)])
      (S := [(b, true), (φ, false)]) (fun l => by
        rw [LitSet.has_add, LitSet.has_add, List.mem_cons, List.mem_singleton]
        have : LitSet.has {} l = false := by
          obtain ⟨t, v⟩ := l
          cases v <;> simp [LitSet.has, LitSet.side]
        simp [this, or_comm]) (fun _ => .rfl)
    rw [Bool.eq_iff_iff]
    simp only [clash, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, h1 _, h2]
  | _ => rfl

end Inox.Rules.Coverage
