/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Transport
public import Inox.Rules.FRespectsGraph
import all Inox.Semantics

@[expose] public section


/-!
# Values of one class, for the proofs

Two values of one class (`Classes.Same`, the equivalence that equivalent values generate) have the
same form: constructions of one constructor with fields of one class each, sets with elements of one
class each, closures, propositions, or the same scalar (`same_form`). They hold closures alike
(`same_contains_function`), the oracle compares them alike (`same_value_eq`), and where evaluation
gives equivalent code equivalent results (`Quotient.CodeOk`), two closures of one class give
results of one class on the same arguments, or fail alike, under `fapply` (`same_fapply`), and two
propositions of one class hold or fail alike (`same_truth`).

A program without extensional equality of functions, with an oracle that answers alike on
equivalent values and equivalent questions, is such that evaluation gives equivalent code
equivalent results (`codeOk_noExt`).
-/

namespace Inox.SameValues

open Inox.Semantics Inox.Equivalent Inox.FEquivalent Inox.Quotient

/-! ## Lists of values of one class -/

theorem forall₂_symm {R : Value → Value → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {xs ys : List Value}, List.Forall₂ R xs ys → List.Forall₂ R ys xs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hR _ _ h) (forall₂_symm hR hs)

theorem forall₂_trans {R : Value → Value → Prop} (hR : ∀ a b c, R a b → R b c → R a c) :
    ∀ {xs ys zs : List Value}, List.Forall₂ R xs ys → List.Forall₂ R ys zs → List.Forall₂ R xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (hR _ _ _ h h') (forall₂_trans hR hs hs')

theorem forall₂_mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {xs ys : List Value}, List.Forall₂ R xs ys → List.Forall₂ R' xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hR _ _ h) (forall₂_mono hR hs)

theorem evs_forall₂ : ∀ {vs ws : List Value}, EVs vs ws → List.Forall₂ EV vs ws
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | v :: vs, w :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    exact .cons h.1 (evs_forall₂ h.2)

/-! ## The forms of the values of a class -/

/-- What a value of the class of `v` is, by the form of `v`. -/
def Form : Value → Value → Prop
  | .ADTV c tps vs, w => ∃ ws, w = .ADTV c tps ws ∧ List.Forall₂ Classes.Same vs ws
  | .SetV _ xs, w => ∃ u ys, w = .SetV u ys ∧ List.Forall₂ Classes.Same xs ys
  | .ClosureV _ _ _, w => ∃ ps b e, w = .ClosureV ps b e
  | .PropV _ _, w => ∃ p e, w = .PropV p e
  | .TupleV vs, w => ∃ ws, w = .TupleV ws ∧ List.Forall₂ Classes.Same vs ws
  | _, _ => True

theorem form_ev {v w : Value} (h : EV v w) : Form v w := by
  have h := (eqv_iff _ _).1 h
  cases v with
  | ADTV c tps vs =>
    obtain ⟨ws, rfl, hw⟩ := h
    exact ⟨ws, rfl, forall₂_mono (fun _ _ h => .step h) (evs_forall₂ hw)⟩
  | SetV t xs =>
    obtain ⟨u, ys, rfl, _, hy⟩ := h
    exact ⟨u, ys, rfl, forall₂_mono (fun _ _ h => .step h) (evs_forall₂ hy)⟩
  | ClosureV ps b e =>
    obtain ⟨tys, vars⟩ := e
    obtain ⟨qs, c, tys2, vars2, _, rfl, _⟩ := h
    exact ⟨_, _, _, rfl⟩
  | PropV t e =>
    obtain ⟨tys, vars⟩ := e
    obtain ⟨u, tys2, vars2, _, rfl, _⟩ := h
    exact ⟨_, _, rfl⟩
  | TupleV vs =>
    obtain ⟨ws, rfl, hw⟩ := h
    exact ⟨ws, rfl, forall₂_mono (fun _ _ h => .step h) (evs_forall₂ hw)⟩
  | _ => trivial

theorem form_trans {a b c : Value} (h1 : Form a b) (h2 : Form b c) : Form a c := by
  cases a with
  | ADTV d tps vs =>
    obtain ⟨ws, rfl, hw⟩ := h1
    obtain ⟨us, rfl, hu⟩ := h2
    exact ⟨us, rfl, forall₂_trans (fun _ _ _ h h' => .trans h h') hw hu⟩
  | SetV t xs =>
    obtain ⟨u, ys, rfl, hy⟩ := h1
    obtain ⟨u', zs, rfl, hz⟩ := h2
    exact ⟨u', zs, rfl, forall₂_trans (fun _ _ _ h h' => .trans h h') hy hz⟩
  | ClosureV ps bd e =>
    obtain ⟨qs, c', e', rfl⟩ := h1
    exact h2
  | PropV p e =>
    obtain ⟨q, e', rfl⟩ := h1
    exact h2
  | TupleV vs =>
    obtain ⟨ws, rfl, hw⟩ := h1
    obtain ⟨us, rfl, hu⟩ := h2
    exact ⟨us, rfl, forall₂_trans (fun _ _ _ h h' => .trans h h') hw hu⟩
  | _ => trivial

/-- Values of one class have the same form, both ways. -/
theorem same_form {v w : Value} (h : Classes.Same v w) : Form v w ∧ Form w v := by
  induction h with
  | step h => exact ⟨form_ev h, form_ev (eqv_symm h)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨form_trans ih1.1 ih2.1, form_trans ih2.2 ih1.2⟩

theorem same_adt {c : Id} {tps : List Ty} {vs : List Value} {w : Value}
    (h : Classes.Same (.ADTV c tps vs) w) :
    ∃ ws, w = .ADTV c tps ws ∧ List.Forall₂ Classes.Same vs ws :=
  (same_form h).1

theorem same_tuple {vs : List Value} {w : Value} (h : Classes.Same (.TupleV vs) w) :
    ∃ ws, w = .TupleV ws ∧ List.Forall₂ Classes.Same vs ws :=
  (same_form h).1

theorem same_set {t : Ty} {xs : List Value} {w : Value} (h : Classes.Same (.SetV t xs) w) :
    ∃ u ys, w = .SetV u ys ∧ List.Forall₂ Classes.Same xs ys :=
  (same_form h).1

theorem same_closure {ps : List Param} {b : Expr} {e : Env} {w : Value}
    (h : Classes.Same (.ClosureV ps b e) w) : ∃ qs c e', w = .ClosureV qs c e' :=
  (same_form h).1

theorem same_prop {p : Expr} {e : Env} {w : Value} (h : Classes.Same (.PropV p e) w) :
    ∃ q e', w = .PropV q e' :=
  (same_form h).1

theorem same_bool {b : Bool} {w : Value} (h : Classes.Same (.BoolV b) w) : w = .BoolV b :=
  h.scalar (by simp [scalar])

/-! ## Closures and comparisons -/

theorem same_contains_function {v w : Value} (h : Classes.Same v w) :
    contains_function v = contains_function w := by
  induction h with
  | step h => exact (contains_function_eqv_k _).1 _ _ (Nat.lt_succ_self _) h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The oracle compares values of one class alike. -/
theorem same_value_eq {O : Oracle} (hR : O.Respects) (P : Program) {a b : Value}
    (h : Classes.Same a b) (fuel : Int) (x : Value) :
    O.value_eq P fuel x a = O.value_eq P fuel x b ∧ O.value_eq P fuel a x = O.value_eq P fuel b x := by
  induction h with
  | @step a b h =>
    have h1 := hR.value_eq P fuel x a x b
    have h2 := hR.value_eq P fuel a x b x
    simp only [respects_value_eq, eqv_refl, h, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

/-! ## Applications and truth, where equivalent code has equivalent results -/

section
variable {O : Oracle} {P : Program}

theorem asm_code (hC : CodeOk noGraph O P) : AsmRespects (asmC noGraph O P) (asmC noGraph O P) :=
  asmD_code hC (dstar noGraph O P)

/-- Equivalent closures on equivalent arguments have equivalent results, or fail alike. -/
theorem fapply_rr (hC : CodeOk noGraph O P) (n : Int) {f g : Value} {vs ws : List Value}
    (hf : EV f g) (hv : EVs vs ws) :
    RR EV (fapply noGraph O P n f vs) (fapply noGraph O P n g ws) := by
  have h1 := fapply_respects hC.oracle hC.graph (asm_code hC) hC.ext n hf hv
  have h2 := fapply_respects hC.oracle hC.graph (asm_code hC) hC.ext n
    (eqv_symm hf) (values_symm' hv)
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [h1, h2]; exact RR.refl eqv_refl _
    · rw [h1] at h2 ⊢
      cases hg : fapply noGraph O P n g ws <;> rw [hg] at h2 <;> simp only [RR] at h2 ⊢
  · exact h1

/-- Closures of one class on the same arguments have results of one class, or fail alike. -/
theorem same_fapply (hC : CodeOk noGraph O P) (n : Int) (vs : List Value) {f g : Value}
    (h : Classes.Same f g) :
    RR Classes.Same (fapply noGraph O P n f vs) (fapply noGraph O P n g vs) := by
  induction h with
  | step h => exact Classes.rr_same_of (fapply_rr hC n h (values_refl' vs))
  | symm _ ih => exact Classes.rr_same_symm ih
  | trans _ _ ih1 ih2 => exact Classes.rr_same_trans ih1 ih2

theorem same_fapply_ok (hC : CodeOk noGraph O P) {n : Int} {vs : List Value} {f g a : Value}
    (h : Classes.Same f g) (ha : fapply noGraph O P n f vs = .Ok a) :
    ∃ a', fapply noGraph O P n g vs = .Ok a' ∧ Classes.Same a a' :=
  (same_fapply hC n vs h).ok ha

theorem same_fapply_stuck (hC : CodeOk noGraph O P) {n : Int} {vs : List Value} {f g : Value}
    (h : Classes.Same f g) (ha : fapply noGraph O P n f vs = .Stuck) :
    fapply noGraph O P n g vs = .Stuck :=
  (same_fapply hC n vs h).stuck ha

/-- Calls to equivalent arguments, at types that match, have equivalent results where the first
has one. -/
theorem fcall_ev (hC : CodeOk noGraph O P) {n : Int} {f : Id} {tps1 tps2 : List Ty}
    {tenv1 tenv2 : List TypeBinding} {rho ps0 : List IdPair}
    (ht : pair_types tenv1 tenv2 rho tps1 tps2 = some ps0) {vs ws : List Value} (hv : EVs vs ws)
    {v : Value} (h : fcallA (asmC noGraph O P) noGraph O P n f tps1 tenv1 vs = .Ok v) :
    ∃ w, fcallA (asmC noGraph O P) noGraph O P n f tps2 tenv2 ws = .Ok w ∧ EV v w :=
  (FEquivalent.fcall_rl (A1 := asmC noGraph O P) (A2 := asmC noGraph O P) (n := n)
    (fun _ e f rho v1 v2 ta tb hm => (FEquivalent.feval_respects_k hC.oracle hC.graph
      (asm_code hC) hC.ext _ (n - 1) (Nat.le_refl _) e f rho v1 v2 ta tb hm).1)
    hC.graph f ht hv).ok h

/-- A body in environments that bind the parameters to equivalent values has equivalent values, where the
first has one. -/
theorem body_ev (hC : CodeOk noGraph O P) {n : Int} {params : List Id} {body : Expr} {vs ws : List Value}
    (hv : EVs vs ws) {bs : List Binding} (hb : bind_all params vs = .Ok bs) {v : Value}
    (h : feval noGraph O P n (.Env [] bs) body = .Ok v) :
    ∃ bs', bind_all params ws = .Ok bs' ∧
      ∃ w, feval noGraph O P n (.Env [] bs') body = .Ok w ∧ EV v w := by
  have hl := values_length hv
  rcases bind_cases params vs with ⟨_, _, h1⟩ | ⟨h1, _⟩
  swap
  · rw [h1] at hb; cases hb
  rcases bind_cases params ws with ⟨bs', hb', _⟩ | ⟨_, h2⟩
  swap
  · omega
  obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self []) Diag.nil body
  exact ⟨bs', hb', ((feval_respects_k hC.oracle hC.graph (asm_code hC) hC.ext _ n (Nat.le_refl _)
    body body [] bs bs' [] [] ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hv)⟩).1).ok h⟩

/-- Propositions of one class hold or fail alike, with the same fuel. -/
theorem same_truth (hC : CodeOk noGraph O P) {p q : Expr} {e e' : Env}
    (h : Classes.Same (.PropV p e) (.PropV q e')) {n : Int} {r : Bool}
    (hr : ftruth noGraph O P n e p = .Ok r) : ftruth noGraph O P n e' q = .Ok r :=
  truth_class hC (asm_code hC) h hr

/-- Propositions of one class are both read as propositions, or neither is. -/
theorem same_propForm {p q : Expr} {e e' : Env} (h : Classes.Same (.PropV p e) (.PropV q e')) :
    Inox.FMono.propForm p = Inox.FMono.propForm q := by
  let C : Value → Bool → Prop := fun v r => ∃ p e, v = .PropV p e ∧ Inox.FMono.propForm p = r
  have step : ∀ {v w r}, EV v w → (C v r ↔ C w r) := by
    intro v w r he
    constructor
    · rintro ⟨p, ⟨tys, vars⟩, rfl, hp⟩
      obtain ⟨q, ⟨tys', vars'⟩, rfl⟩ := same_prop (.step he)
      obtain ⟨pairs, hpq, -⟩ := prop_inv he
      exact ⟨q, _, rfl, (propForm_pair hpq).symm.trans hp⟩
    · rintro ⟨q, ⟨tys', vars'⟩, rfl, hq⟩
      obtain ⟨p, ⟨tys, vars⟩, rfl⟩ := same_prop (.symm (.step he))
      obtain ⟨pairs, hpq, -⟩ := prop_inv he
      exact ⟨p, _, rfl, (propForm_pair hpq).trans hq⟩
  have key : ∀ {v w}, Classes.Same v w → ∀ r, (C v r ↔ C w r) := by
    intro v w hs
    induction hs with
    | step h => exact fun r => step h
    | symm _ ih => exact fun r => (ih r).symm
    | trans _ _ ih1 ih2 => exact fun r => (ih1 r).trans (ih2 r)
  obtain ⟨q', e'', he, hq⟩ := (key h (Inox.FMono.propForm p)).1 ⟨p, e, rfl, rfl⟩
  cases he
  exact hq.symm

end

/-! ## Programs without extensional equality -/

/-- Where the program doesn't compare functions by their values, an oracle that answers alike on
equivalent values and on equivalent questions gives equivalent code equivalent results. -/
theorem codeOk_noExt {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects)
    (hTW : O.Answered) (hNE : Inox.Rules.NoExt P) (hPW : Inox.Rules.EqvPropsWF O P) :
    CodeOk noGraph O P :=
  ⟨hO, hR, Inox.Rules.graphRespects_noGraph, Inox.Rules.extRespects_of_noExt hO hR hNE hPW,
    fun vs h => Inox.QEquiv.qe_eq hTW.respecting
      (.params_have_types (values_refl' vs) (Inox.Rules.forall_true_env_raw h))⟩

end Inox.SameValues
