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

/-- `x` has the value `w`: it is that constant, `S` says so, it is the negation of a term known to
have the other value, or a conjunction known true or a disjunction known false by its sides. -/
def known (S : List Lit) (x : SmtTerm) (w : Bool) : Bool :=
  decide (x = .Boolean w) || S.contains (x, w) || match x, w with
    | .not y, w => known S y (!w)
    | .and a b, true => known S a true && known S b true
    | .or a b, false => known S a false && known S b false
    | .eq (.Numeral m) (.Numeral n), w => decide (m = n) == w
    | _, _ => false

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
  unfold known at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (rfl | h) | h
  · simp [__smtx_model_eval]
  · exact hS _ h
  · split at h
    · next y w =>
      have hy := known_sound hS h
      simp only [__smtx_model_eval, hy, __smtx_model_eval_not, native_not, Bool.not_not]
    · next a b =>
      simp only [Bool.and_eq_true] at h
      have ha := known_sound hS h.1
      have hb := known_sound hS h.2
      simp only [__smtx_model_eval, ha, hb]; rfl
    · next a b =>
      simp only [Bool.and_eq_true] at h
      have ha := known_sound hS h.1
      have hb := known_sound hS h.2
      simp only [__smtx_model_eval, ha, hb]; rfl
    · next m n =>
      by_cases hmn : m = n
      · subst hmn
        cases w
        · simp at h
        · simp [__smtx_model_eval, __smtx_model_eval_eq, native_veq]
      · cases w
        · simp [__smtx_model_eval, __smtx_model_eval_eq, native_veq, hmn]
        · simp [hmn] at h
    · cases h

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

/-- Some literal of `S` is known to have the other value. -/
def clash (S : List Lit) : Bool :=
  S.any fun l => known S l.1 (!l.2)

theorem clash_of_mem {S : List Lit} {x : SmtTerm} (h1 : (x, true) ∈ S) (h2 : (x, false) ∈ S) :
    clash S = true := by
  simp only [clash, List.any_eq_true]
  refine ⟨(x, true), h1, ?_⟩
  unfold known
  simp [h2]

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
    simp only [clash, List.any_eq_true] at h
    obtain ⟨⟨t, v⟩, hl, hk⟩ := h
    have h1 := hS _ hl
    have h2 := known_sound hS hk
    simp only at h1 h2
    rw [h1] at h2; cases v <;> cases h2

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
    have hk : known R b true = true := by unfold known; simp [hbt]
    simp [ugive, hk, mem_ugive_self]
  simp only [unitFact, hb, hc, decide_true, Bool.true_and]
  exact clash_of_mem hct hcf

/-! ## The propagation, with the literals in tables

`uround` reads all clauses again in every round, and `known` compares a term with every literal. `USt`
keeps the literals in two tables, of the true terms and of the false ones, and what the clauses still
give once a term is known (`Cond`). A round then reads the conditions that are left, and a clause
only once (`rounds`). What the propagation makes known from `C` and `S` is the start of the one from
`C` and `l :: S` (`USt.extend`). The compiler uses it for `unitFact` (`unitFact_eq_M`) and
`splitFact`. -/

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

/-- `known`, in the literals of `m`. -/
def LitSet.known (m : LitSet) (x : SmtTerm) (w : Bool) : Bool :=
  decide (x = .Boolean w) || m.has (x, w) || match x, w with
    | .not y, w => LitSet.known m y (!w)
    | .and a b, true => LitSet.known m a true && LitSet.known m b true
    | .or a b, false => LitSet.known m a false && LitSet.known m b false
    | .eq (.Numeral m) (.Numeral n), w => decide (m = n) == w
    | _, _ => false

theorem LitSet.Of.known_eq {m : LitSet} {S : List Lit} (h : m.Of S) :
    m.known = Coverage.known S := by
  have hm : ∀ x w, m.has (x, w) = S.contains (x, w) := fun x w => by
    rw [Bool.eq_iff_iff, h, List.contains_iff_mem]
  funext x w
  fun_induction Coverage.known S x w
  next ih =>
    unfold LitSet.known
    simp only [hm]
    split <;> simp_all

/-- `t` has the value `v` once `c` is known to have the value `w`, where `t` is a Boolean term if
`chk` says so. -/
structure Cond where
  c : SmtTerm
  w : Bool
  t : SmtTerm
  v : Bool
  chk : Bool := false

/-- The literal of `p`. -/
@[inline] def Cond.lit (p : Cond) : Lit := (p.t, p.v)

/-- `p` gives its literal, where `kn` says what is known. -/
@[inline] def Cond.fires (kn : SmtTerm → Bool → Bool) (p : Cond) : Bool :=
  kn p.c p.w && (!p.chk || decide (__smtx_typeof p.t = .Bool))

/-- The literals that `l` gives in any case. -/
def kids : Lit → List Lit
  | (.not x, v) => [(x, !v)]
  | (.and x y, true) => [(x, true), (y, true)]
  | (.or x y, false) => [(x, false), (y, false)]
  | (.imp k ψ, false) => [(k, true), (ψ, false)]
  | _ => []

/-- What `l` gives once another term is known. -/
def conds : Lit → List Cond
  | (.and x y, false) => [⟨x, true, y, false, false⟩, ⟨y, true, x, false, false⟩]
  | (.or x y, true) => [⟨x, false, y, true, false⟩, ⟨y, false, x, true, false⟩]
  | (.imp k ψ, true) => [⟨k, true, ψ, true, false⟩, ⟨ψ, false, k, false, false⟩]
  | (.eq p ψ, v) => [⟨p, true, ψ, v, !v⟩, ⟨p, false, ψ, !v, !v⟩, ⟨ψ, true, p, v, !v⟩,
      ⟨ψ, false, p, !v, !v⟩]
  | (.ite k a b, v) => [⟨k, true, a, v, false⟩, ⟨k, false, b, v, false⟩]
  | _ => []

/-- `T` has what each of its literals gives in one step. -/
def Local (T : List Lit) : Prop :=
  ∀ l ∈ T, (∀ k ∈ kids l, k ∈ T) ∧ ∀ p ∈ conds l, p.fires (known T) = true → p.lit ∈ T

theorem Local.ugive {T : List Lit} (h : Local T) (φ : SmtTerm) (v : Bool) (hφ : (φ, v) ∈ T) :
    ∀ l ∈ ugive T φ v, l ∈ T := by
  fun_induction Coverage.ugive T φ v <;> have hl := h _ hφ <;>
    cases ‹Bool› <;>
    simp only [kids, conds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Cond.fires, Cond.lit, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
      Bool.and_eq_true] at hl <;> intro l hm <;>
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, ite_true,
      Bool.false_eq_true, ite_false] at hm <;> grind

theorem local_of_closed {C : List SmtTerm} {R : List Lit} (h : UClosed C R) : Local R := by
  rintro ⟨φ, v⟩ hl
  have h' := h _ (List.mem_append_right _ hl)
  have hs := mem_ugive_self R
  cases φ <;> cases v <;>
    simp only [Coverage.ugive, kids, conds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Cond.fires, Cond.lit, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.false_or, Bool.and_eq_true, List.mem_append, ite_true,
      Bool.false_eq_true, ite_false, false_implies, implies_true, and_true, true_and] at h' ⊢ <;> grind

/-- The literals known so far, in tables and in a list, and the conditions that are left. -/
structure USt where
  m : LitSet := {}
  T : List Lit := []
  P : List Cond := []

/-- `s` with the literals of the list and those that they give in any case. -/
def drain : Nat → List Lit → USt → Option USt
  | _, [], s => some s
  | 0, _ :: _, _ => none
  | n + 1, l :: w, ⟨m, T, P⟩ =>
    if m.has l then drain n w ⟨m, T, P⟩
    else drain n (kids l ++ w) ⟨m.add l, l :: T, conds l ++ P⟩

/-- Rounds over the conditions that are left, until none gives its literal. -/
def rounds : Nat → USt → Option USt
  | 0, _ => none
  | n + 1, ⟨m, T, P⟩ =>
    let F := P.filter (Cond.fires m.known)
    if F.isEmpty then some ⟨m, T, P⟩
    else (drain 1000000000 (F.map Cond.lit) ⟨m, T, P.filter fun p => !p.fires m.known⟩).bind
      (rounds n)

/-- `s` with the literals of `w` and all that they make known; `none` where the fuel runs out. -/
def USt.extend (s : USt) (w : List Lit) : Option USt :=
  (drain 1000000000 w s).bind (rounds 1000000000)

/-- `s` has literals of `R` only, it has those of `S` but for the ones that `w` gives, and so with
what its literals give. -/
structure USt.Inv (R : List Lit) (S w : List Lit) (s : USt) : Prop where
  tab : s.m.Of s.T
  kid : ∀ l ∈ s.T, ∀ k ∈ kids l, k ∈ s.T ∨ k ∈ w
  cond : ∀ l ∈ s.T, ∀ p ∈ conds l, p ∈ s.P ∨ p.lit ∈ s.T ∨ p.lit ∈ w
  left : ∀ p ∈ s.P, ∃ l ∈ s.T, p ∈ conds l
  sub : ∀ l ∈ s.T, l ∈ R
  subW : ∀ l ∈ w, l ∈ R
  start : ∀ l ∈ S, l ∈ s.T ∨ l ∈ w

theorem drain_inv {R S : List Lit} (hR : Local R) : ∀ (n : Nat) (w : List Lit) (s : USt) {s' : USt},
    s.Inv R S w → drain n w s = some s' → s'.Inv R S []
  | n, [], s, s', h, e => by
    cases n <;> (simp only [drain, Option.some.injEq] at e; exact e ▸ h)
  | 0, _ :: _, _, _, _, e => by simp [drain] at e
  | n + 1, l :: w, ⟨m, T, P⟩, s', h, e => by
    obtain ⟨tab, kid, cond, left, sub, subW, start⟩ := h
    simp only at tab kid cond left sub subW start
    simp only [drain] at e
    split at e
    · next hl =>
      have hl' := (tab l).mp hl
      refine drain_inv hR n w _ ⟨tab, ?_, ?_, left, sub, ?_, ?_⟩ e <;> grind
    · next hl =>
      have hl' := subW l (List.mem_cons_self ..)
      have hk := (hR l hl').1
      refine drain_inv hR n _ _ ⟨fun l' => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ e
      · rw [LitSet.has_add, tab, List.mem_cons]
      all_goals grind

theorem known_mono {S R : List Lit} (h : ∀ l ∈ S, l ∈ R) (x : SmtTerm) (w : Bool)
    (hk : known S x w = true) : known R x w = true := by
  fun_induction known S x w
  next ih =>
    unfold known
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hk ⊢
    rcases hk with (hk | hk) | hk
    · exact .inl (.inl hk)
    · exact .inl (.inr (h _ hk))
    · refine .inr ?_
      split at hk <;> simp_all

theorem rounds_inv {R S : List Lit} (hR : Local R) : ∀ (n : Nat) (s : USt) {s' : USt},
    s.Inv R S [] → rounds n s = some s' →
      s'.Inv R S [] ∧ ∀ p ∈ s'.P, p.fires (known s'.T) = false
  | 0, _, _, _, e => by simp [rounds] at e
  | n + 1, ⟨m, T, P⟩, s', h, e => by
    simp only [rounds] at e
    have hkn := h.tab.known_eq
    simp only at hkn
    split at e
    · next hF =>
      cases e
      refine ⟨h, fun p hp => ?_⟩
      rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hF
      simpa [hkn] using hF p hp
    · obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨tab, kid, cond, left, sub, subW, start⟩ := h
      simp only at tab kid cond left sub subW start
      refine rounds_inv hR n s1 (drain_inv hR _ _ _ ⟨tab, ?_, ?_, ?_, sub, ?_, ?_⟩ h1) h2
      · exact fun l hl k hk => .inl ((kid l hl k hk).resolve_right (by simp))
      · intro l hl p hp
        simp only [List.mem_filter, List.mem_map]
        rcases cond l hl p hp with h | h | h
        · cases hf : p.fires m.known
          · exact .inl ⟨h, rfl⟩
          · exact .inr (.inr ⟨p, ⟨h, hf⟩, rfl⟩)
        · exact .inr (.inl h)
        · cases h
      · exact fun p hp => left p (List.mem_filter.mp hp).1
      · intro l hl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
        obtain ⟨hp, hf⟩ := List.mem_filter.mp hp
        obtain ⟨l, hl, hpl⟩ := left p hp
        refine (hR l (sub l hl)).2 p hpl ?_
        rw [hkn] at hf
        simp only [Cond.fires, Bool.and_eq_true] at hf ⊢
        exact ⟨known_mono sub _ _ hf.1, hf.2⟩
      · exact fun l hl => .inl ((start l hl).resolve_right (by simp))

theorem ugive_mono {S R : List Lit} (h : ∀ l ∈ S, l ∈ R) (φ : SmtTerm) (v : Bool) :
    ∀ l ∈ ugive S φ v, l ∈ ugive R φ v := by
  have hk := known_mono h
  fun_induction ugive S φ v <;> intro l hl <;> unfold ugive <;>
    simp only [List.mem_cons, List.mem_append] at hl ⊢ <;> grind

/-- `propagate C S` has no more than any list that has `S` and what the clauses and it give. -/
theorem propagate_least {C : List SmtTerm} {S T : List Lit} (hT : UClosed C T) (hS : ∀ l ∈ S, l ∈ T) :
    ∀ l ∈ propagate C S, l ∈ T := by
  have : ∀ (n : Nat) (S : List Lit), (∀ l ∈ S, l ∈ T) → ∀ l ∈ usat C n S, l ∈ T := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro S hS
      simp only [usat]
      split
      · exact hS
      · refine ih _ fun l hl => ?_
        rcases List.mem_append.mp hl with hl | hl
        · exact hS l hl
        · obtain ⟨l', hl', hg⟩ := List.mem_flatMap.mp (List.mem_filter.mp hl).1
          refine hT l' ?_ l (ugive_mono hS _ _ l hg)
          rcases List.mem_append.mp hl' with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (hS _ h)
  exact this _ S hS

/-- `s` has the literals of `propagate C S`, and it can be extended. -/
def USt.Prop (C : List SmtTerm) (S : List Lit) (s : USt) : Prop :=
  s.Inv (propagate C S) (C.map (·, true) ++ S) [] ∧ ∀ l, l ∈ s.T ↔ l ∈ propagate C S

theorem mem_propagate {C : List SmtTerm} {S : List Lit} {l : Lit} (h : l ∈ C.map (·, true) ++ S) :
    l ∈ propagate C S := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C S
  rcases List.mem_append.mp h with h | h
  · exact hcl l (List.mem_append_left _ h) l (mem_ugive_self _ _ _)
  · exact hsub h

theorem extend_prop {C : List SmtTerm} {S w : List Lit} {s s' : USt}
    (h : s.Inv (propagate C S) (C.map (·, true) ++ S) w) (e : s.extend w = some s') :
    s'.Prop C S := by
  have hR := local_of_closed (propagate_closed C S).1
  obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨hi, hf⟩ := rounds_inv hR _ _ (drain_inv hR _ _ _ h h1) h2
  refine ⟨hi, fun l => ⟨hi.sub l, propagate_least ?_ (fun l hl =>
    (hi.start l (List.mem_append_right _ hl)).resolve_right (by simp)) l⟩⟩
  have hl : Local s'.T := fun l hl => by
    refine ⟨fun k hk => (hi.kid l hl k hk).resolve_right (by simp), fun p hp hp' => ?_⟩
    rcases hi.cond l hl p hp with h | h | h
    · rw [hf p h] at hp'; cases hp'
    · exact h
    · cases h
  intro l hl' l' hg
  refine hl.ugive l.1 l.2 ?_ l' hg
  rcases List.mem_append.mp hl' with h | h
  · exact (hi.start l (List.mem_append_left _ h)).resolve_right (by simp)
  · exact h

/-- What the clauses of `C` and the literals `S` make known. -/
def propagateM (C : List SmtTerm) (S : List Lit) : Option USt :=
  USt.extend {} (S ++ C.map (·, true))

theorem propagateM_prop {C : List SmtTerm} {S : List Lit} {s : USt}
    (h : propagateM C S = some s) : s.Prop C S := by
  refine extend_prop ⟨fun l => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h
  · obtain ⟨t, v⟩ := l
    cases v <;> simp [LitSet.has, LitSet.side]
  · simp
  · simp
  · simp
  · simp
  · exact fun l hl => mem_propagate (by simpa [or_comm] using hl)
  · exact fun l hl => .inr (by simpa [or_comm] using hl)

theorem USt.Prop.extend {C : List SmtTerm} {S : List Lit} {s s' : USt} {l : Lit}
    (h : s.Prop C S) (e : s.extend [l] = some s') : s'.Prop C (l :: S) := by
  obtain ⟨⟨tab, kid, cond, left, sub, -, start⟩, -⟩ := h
  have hc := propagate_closed C (l :: S)
  refine extend_prop ⟨tab, fun a ha k hk => .inl ((kid a ha k hk).resolve_right (by simp)),
    fun a ha p hp => ?_, left, fun a ha => ?_, ?_, fun a ha => ?_⟩ e
  · rcases cond a ha p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · cases h
  · exact propagate_least hc.1 (fun a ha => hc.2 (List.mem_cons_of_mem _ ha)) a (sub a ha)
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact hc.2 (List.mem_cons_self ..)
  · rw [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | ha
    · exact .inl ((start a (List.mem_append_left _ ha)).resolve_right (by simp))
    · exact .inr (List.mem_singleton.mpr rfl)
    · exact .inl ((start a (List.mem_append_right _ ha)).resolve_right (by simp))

/-- `clash`, for the literals of `s`. -/
def USt.clash (s : USt) : Bool :=
  s.T.any fun l => s.m.known l.1 (!l.2)

theorem USt.Prop.clash_eq {C : List SmtTerm} {S : List Lit} {s : USt} (h : s.Prop C S) :
    s.clash = Coverage.clash (propagate C S) := by
  have hm : s.m.Of (propagate C S) := fun l => (h.1.tab l).trans (h.2 l)
  rw [Bool.eq_iff_iff]
  simp only [USt.clash, Coverage.clash, List.any_eq_true, hm.known_eq, h.2]

/-- `unitFact`, with the literals in tables. -/
def unitFactM (C : List SmtTerm) : SmtTerm → Bool
  | .imp b φ => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      match propagateM C [(b, true), (φ, false)] with
      | some s => s.clash
      | none => clash (propagate C [(b, true), (φ, false)])
  | _ => false

@[csimp] theorem unitFact_eq_M : @unitFact = @unitFactM := by
  funext C t
  cases t with
  | imp b φ =>
    simp only [unitFact, unitFactM]
    congr 1
    split
    · next h => exact (propagateM_prop h).clash_eq.symm
    · rfl
  | _ => rfl

end Inox.Rules.Coverage
