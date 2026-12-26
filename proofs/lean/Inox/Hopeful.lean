/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypingClass
public import Inox.WithAsm
import all Inox.Semantics

@[expose] public section


/-!
# Answers that differ only on the questions that nothing determines

A question that an oracle doesn't determine may have either answer. `O.hopeful` answers `true` to
all of these, and `O.doubtful` answers `false`. Both agree with determination and answer
equivalent questions alike (`hopeful_consistentC`, `doubtful_consistentC`), and any other such
answers are between them (`le_hopeful`, `doubtful_le`).

An evaluation that gives a value reads only assumptions that hold, so that a value under some
answers is one under `hopeful` (`apply_hopeful`), and a value under `doubtful` is one under all of
them (`apply_doubtful`).
-/

namespace Inox.Semantics

variable {O : Oracle} {P : Program}

open Classical in
/-- The answers of determination, and `true` where it gives none. -/
noncomputable def Oracle.hopeful (O : Oracle) (q : Question) : Bool :=
  decide (¬O.DetC QEquiv.SQ q false)

open Classical in
/-- The answers of determination, and `false` where it gives none. -/
noncomputable def Oracle.doubtful (O : Oracle) (q : Question) : Bool :=
  decide (O.DetC QEquiv.SQ q true)

/-- Equivalent questions are determined alike. -/
theorem Oracle.Answered.detC_congr (hT : O.Answered) {q q' : Question} (h : QEquiv.SQ q q')
    {β : Bool} (hd : O.DetC QEquiv.SQ q β) : O.DetC QEquiv.SQ q' β := by
  obtain ⟨E, hE, hf, hs⟩ := hd.unfold
  exact Oracle.DetC.closed ⟨E, hE, hf, fun qa hr he => by rw [← hT.rhs_sq q q' qa h hr, hs qa hr he]⟩

theorem Oracle.Answered.hopeful_consistentC (hT : O.Answered) : O.ConsistentC O.hopeful := by
  refine ⟨fun r r' h => ?_, fun r γ h => ?_⟩
  · unfold Oracle.hopeful
    rw [decide_eq_decide, not_congr]
    exact ⟨hT.detC_congr h, hT.detC_congr (QEquiv.sq_equivalence.symm h)⟩
  · unfold Oracle.hopeful
    cases γ
    · simpa using h
    · simp only [decide_eq_true_eq]
      intro h'
      cases h.classFun QEquiv.sq_equivalence hT.rhs_sq (QEquiv.sq_equivalence.refl r) h'

theorem Oracle.Answered.doubtful_consistentC (hT : O.Answered) : O.ConsistentC O.doubtful := by
  refine ⟨fun r r' h => ?_, fun r γ h => ?_⟩
  · unfold Oracle.doubtful
    rw [decide_eq_decide]
    exact ⟨hT.detC_congr h, hT.detC_congr (QEquiv.sq_equivalence.symm h)⟩
  · unfold Oracle.doubtful
    cases γ
    · simp only [decide_eq_false_iff_not]
      intro h'
      cases h.classFun QEquiv.sq_equivalence hT.rhs_sq (QEquiv.sq_equivalence.refl r) h'
    · simpa using h

theorem Oracle.ConsistentC.le_hopeful {qa : Question → Bool} (h : O.ConsistentC qa) {q : Question}
    (hq : qa q = true) : O.hopeful q = true := by
  unfold Oracle.hopeful
  simp only [decide_eq_true_eq]
  intro h'
  rw [h.2 q false h'] at hq
  cases hq

theorem Oracle.ConsistentC.doubtful_le {qa : Question → Bool} (h : O.ConsistentC qa) {q : Question}
    (hq : O.doubtful q = true) : qa q = true :=
  h.2 q true (by simpa only [Oracle.doubtful, decide_eq_true_eq] using hq)

/-- A question that a determined one asks alone, for the same answer, is determined. -/
theorem Oracle.Answered.wfc_asked (hT : O.Answered) {q r : Question}
    (h : ∀ qa : Question → Bool, O.rhsWith qa q = qa r) (hq : O.WFC q) : O.WFC r := by
  obtain ⟨β, hd⟩ := hq
  have h1 := hd.rhs hT.hopeful_consistentC
  have h2 := hd.rhs hT.doubtful_consistentC
  rw [h] at h1 h2
  cases β
  · exact ⟨false, by simpa [Oracle.hopeful] using h1⟩
  · exact ⟨true, by simpa [Oracle.doubtful] using h2⟩

/-! ## Values -/

/-- A value of an evaluation is one with answers that say of more assumptions that they hold. -/
theorem eval_more {qa qa' : Question → Bool}
    (h : ∀ env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    {n : Int} {env : Env} {e : Expr} {v : Value} (hv : eval_with O qa P true n env e = .Ok v) :
    eval_with O qa' P true n env e = .Ok v := by
  rw [← Inox.FMono.feval_with] at hv
  refine Inox.FMono.feval_sound_with (fun _ env p hp => h _ _ ?_) hv
  simp only [Inox.FMono.asmW] at hp
  split at hp
  · assumption
  · split at hp <;> cases hp

theorem apply_more {qa qa' : Question → Bool}
    (h : ∀ env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    {n : Int} {f : Value} {vs : List Value} {v : Value}
    (hv : apply_with O qa P true n f vs = .Ok v) : apply_with O qa' P true n f vs = .Ok v := by
  cases f
  case ClosureV ps b e =>
    obtain ⟨tys, vars⟩ := e
    rw [apply_with] at hv ⊢
    split at hv
    · cases hv
    · next h0 =>
      rw [dite_eq_right_of_eq_false (eq_false h0)]
      split at hv
      · exact eval_more h hv
      · cases hv
      · cases hv
  all_goals
    rw [apply_with] at hv
    · cases hv
    · nofun

/-- A value of a function under some answers is its value under `hopeful`. -/
theorem Oracle.ConsistentC.apply_hopeful {qa : Question → Bool} (h : O.ConsistentC qa) {n : Int}
    {f : Value} {vs : List Value} {v : Value} (hv : apply_with O qa P true n f vs = .Ok v) :
    apply_with O O.hopeful P true n f vs = .Ok v :=
  apply_more (fun _ _ => h.le_hopeful) hv

/-- A value of a function under `doubtful` is its value under all answers. -/
theorem Oracle.ConsistentC.apply_doubtful {qa : Question → Bool} (h : O.ConsistentC qa) {n : Int}
    {f : Value} {vs : List Value} {v : Value}
    (hv : apply_with O O.doubtful P true n f vs = .Ok v) :
    apply_with O qa P true n f vs = .Ok v :=
  apply_more (fun _ _ => h.doubtful_le) hv

end Inox.Semantics
