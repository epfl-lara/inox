/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
import all Inox.Semantics

@[expose] public section

/-!
# Reading the answers of an oracle whose true answers are determined

An oracle of `Oracle.TypingWF` answers equivalent questions alike, as determination by such
answers (`Oracle.DetC`) determines, and `true` only where it determines `true`. Its true answers
are then determined, and so are those that their definitions need: a step of that
determination (`Oracle.TypingWF.step`) and the questions that the definitions of typings that
hold consult (`Oracle.TypingWF.wf_adt_inv`, `Oracle.TypingWF.wf_refinement_holds`).
-/

namespace Inox.Semantics

variable {O : Oracle} {P' : Program}

/-- A question whose definition gives `β` with all answers that answer equivalent questions
alike and agree with determination by such answers is determined to be `β`. -/
theorem Oracle.TypingWF.step (hT : O.TypingWF P') {q : Question} {β : Bool}
    (h : ∀ qa, O.ConsistentC qa → O.rhsWith qa q = β) : O.DetC QEquiv.SQ q β :=
  Oracle.DetC.closed ⟨O.DetC QEquiv.SQ, fun _ _ h => h,
    fun _ _ _ _ hr e e' => Oracle.DetC.classFun QEquiv.sq_equivalence hT.rhs_sq e hr e',
    fun qa hqa he => h qa ⟨hqa, he⟩⟩

/-- A step of determination is one of determination by such answers. -/
theorem Oracle.TypingWF.answer_of_step (hT : O.TypingWF P') {q : Question} {β : Bool}
    (h : ∀ qa, O.ConsistentC qa → O.rhsWith qa q = β) : O.answer q = β :=
  hT.detC _ _ (hT.step h)

/-- The invariant of a value of a datatype that the oracle types is determined. -/
theorem Oracle.TypingWF.wf_adt_inv (hT : O.TypingWF P') (hO : O.Sound) {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality}
    {ft : FunctionTypes} {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {s : Id}
    {args : List Ty} {c1 s2 : Id} {fields : List Param} {s3 : Id} {tparams : List Id} {f : Id}
    {eqf : Option Id}
    (h : O.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args) = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c1 s2 fields))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams (some f) eqf)) :
    O.WFC (.invariant_holds (.Program fs cs ss is eq ft) f args (env_types env)
      (.ADTV c tps vs)) := by
  have h' := h
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h'
  simp only [hc, hs, Bool.and_eq_true] at h'
  exact hT.wf (q := .invariant_holds _ _ _ _ _) h'.2.2

/-- The predicate of a refinement type of a value that the oracle types is determined. -/
theorem Oracle.TypingWF.wf_refinement_holds (hT : O.TypingWF P') (hO : O.Sound) {P : Program}
    {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr}
    (h : O.has_type P env v (.RefinementType x u p) = true) :
    O.WFC (.holds P (env_bind env x v) p) := by
  have h' := h
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h'
  simp only [Bool.and_eq_true] at h'
  exact hT.wf (q := .holds _ _ _) h'.2

/-- Determination by answers that answer equivalent questions alike gives a question one answer at
most. -/
theorem Oracle.TypingWF.detC_functional (hT : O.TypingWF P') {q : Question} {β γ : Bool}
    (h1 : O.DetC QEquiv.SQ q β) (h2 : O.DetC QEquiv.SQ q γ) : β = γ :=
  Oracle.DetC.classFun QEquiv.sq_equivalence hT.rhs_sq h1 (QEquiv.sq_equivalence.refl q) h2

/-- What the oracle answers `true` isn't determined `false`. -/
theorem Oracle.TypingWF.not_false (hT : O.TypingWF P') {q : Question} (h : O.answer q = true)
    (hq : ¬q.IsExt := by simp [Question.IsExt]) : ¬O.DetC QEquiv.SQ q false :=
  fun hf => Bool.noConfusion (hT.detC_functional (hT.true_detC q hq h) hf)

open Classical in
/-- The answers `true` wherever determination doesn't determine `false` answer equivalent
questions alike and agree with determination. -/
theorem Oracle.TypingWF.consistentC_notFalse (hT : O.TypingWF P') :
    O.ConsistentC fun r => decide ¬O.DetC QEquiv.SQ r false := by
  refine ⟨fun r r' h => ?_, fun r γ h => ?_⟩
  · have e : O.DetC QEquiv.SQ r false ↔ O.DetC QEquiv.SQ r' false :=
      ⟨fun d => d.inv hT.rhs_sq h, fun d => d.inv hT.rhs_sq (QEquiv.sq_equivalence.symm h)⟩
    simp only [e]
  · cases γ
    · simp [h]
    · simp only [decide_eq_true_eq]
      intro hf
      cases hT.detC_functional h hf

/-- The typing of values of parameters is determined where that of the first value and that of
the others are. -/
theorem Oracle.TypingWF.wfc_params_cons (hT : O.TypingWF P') {P : Program} {env : Env}
    {v : Value} {rest : List Value} {x : Id} {t : Ty} {ps : List Param}
    (h1 : O.WFC (.has_type P env v t))
    (h2 : O.WFC (.params_have_types P (env_bind env x v) rest ps)) :
    O.WFC (.params_have_types P env (v :: rest) (.Param x t :: ps)) :=
  let ⟨β1, d1⟩ := h1
  let ⟨β2, d2⟩ := h2
  ⟨β1 && β2, hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d1, hqa.2 _ _ d2]⟩

/-- Where the typing of values of parameters holds, that of the first value is determined. -/
theorem Oracle.TypingWF.wfc_params_head (hT : O.TypingWF P') (hO : O.Sound) {P : Program}
    {env : Env} {v : Value} {rest : List Value} {x : Id} {t : Ty} {ps : List Param}
    (h : O.params_have_types P env (v :: rest) (.Param x t :: ps) = true) :
    O.WFC (.has_type P env v t) := by
  have hw := hT.wf (q := .params_have_types P env (v :: rest) (.Param x t :: ps)) h
  rw [(hT.so hO).params_have_types _ _ _ _ hw, Bool.and_eq_true] at h
  exact hT.has_type h.1

/-- The typing of values of parameters is determined `false` where that of the first value or
that of the others is. -/
theorem Oracle.TypingWF.params_cons_false_inv (hT : O.TypingWF P') {P : Program} {env : Env}
    {v : Value} {rest : List Value} {x : Id} {t : Ty} {ps : List Param}
    (h : O.DetC QEquiv.SQ (.params_have_types P env (v :: rest) (.Param x t :: ps)) false) :
    O.DetC QEquiv.SQ (.has_type P env v t) false ∨
      O.DetC QEquiv.SQ (.params_have_types P (env_bind env x v) rest ps) false := by
  refine Classical.byContradiction fun hn => ?_
  simp only [not_or] at hn
  have := h.rhs hT.consistentC_notFalse
  simp [Oracle.rhsWith, hn.1, hn.2] at this

/-- The typing of values of parameters is determined `false` where that of the values but the
first is. -/
theorem Oracle.TypingWF.params_cons_false_tail (hT : O.TypingWF P') {P : Program} {env : Env}
    {v : Value} {rest : List Value} {x : Id} {t : Ty} {ps : List Param}
    (h2 : O.DetC QEquiv.SQ (.params_have_types P (env_bind env x v) rest ps) false) :
    O.DetC QEquiv.SQ (.params_have_types P env (v :: rest) (.Param x t :: ps)) false :=
  hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h2, Bool.and_false]

/-- Values that the typing of parameters doesn't rule out, where it is determined, are as many as
the parameters. -/
theorem Oracle.TypingWF.length_of_open (hT : O.TypingWF P') {P : Program} {env : Env}
    {vs : List Value} {ps : List Param}
    (h : O.WFC (.params_have_types P env vs ps) → O.params_have_types P env vs ps = true) :
    vs.length = ps.length :=
  Classical.byContradiction fun hne => by
    have hd := hT.detC_of_det (Oracle.det_pht_false_of_length (O := O) (P := P) (env := env) hne)
    have := h ⟨_, hd⟩
    rw [show O.params_have_types P env vs ps = false from hT.detC _ _ hd] at this
    cases this

end Inox.Semantics
