/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AsmConverse
import all Inox.Semantics

@[expose] public section


/-!
# Strict determination

Determination by consistent answers (`Oracle.DetC`) leaves out what an undetermined assumption does to
the evaluations that ask it. *Strict* determination (`Oracle.DetS`) is stronger: each step gives its
answer from answers that are strictly determined themselves, and the expressions whose truth the
question asks for have evaluations that end when they ask only for assumptions that are determined
already (`lowOf`, `Oracle.EndsFor`): the recursion through assumptions is well-founded, and the
evaluations between them end.

The answers that determination needs at a question can be read at another one (`pullAnswers`), where the
questions that it needs are determined alike.
-/

namespace Inox.Semantics
open Inox.QEquiv Inox.AsmConverse

variable {O : Oracle}

open Classical in
/-- The answers to the assumptions that `E` determines: one that it determines `false` fails, and one
that it doesn't determine neither holds nor fails, so that an evaluation that asks it doesn't end. -/
noncomputable def lowOf (E : Question → Bool → Prop) : Question → Bool
  | .assumption_holds P env p => decide (E (.assumption_holds P env p) true)
  | .assumption_fails P env p => decide (E (.assumption_holds P env p) false)
  | _ => false

theorem lowOf_holds {E : Question → Bool → Prop} {P : Program} {env : Env} {p : Expr} :
    lowOf E (.assumption_holds P env p) = true ↔ E (.assumption_holds P env p) true := by
  simp [lowOf]

theorem lowOf_fails {E : Question → Bool → Prop} {P : Program} {env : Env} {p : Expr} :
    lowOf E (.assumption_fails P env p) = true ↔ E (.assumption_holds P env p) false := by
  simp [lowOf]

/-- The definition of a question, where that of an assumption is the one of its proposition. -/
noncomputable def Oracle.strictRhs (O : Oracle) (qa : Question → Bool) : Question → Bool
  | .assumption_holds P env p => O.rhsWith qa (.holds P env p)
  | .assumption_fails P env p => O.rhsWith qa (.fails P env p)
  | q => O.rhsWith qa q

/-- The evaluation of `e` ends with the assumptions that `E` determines. -/
def Oracle.EndsLow (O : Oracle) (E : Question → Bool → Prop) (P : Program) (env : Env) (e : Expr) : Prop :=
  ∃ n, eval_with O (lowOf E) P true n env e ≠ .OutOfFuel

/-- The evaluations that a question about a proposition asks for end with the assumptions that `E`
determines: that of the proposition, and for a quantifier that of its body at the values that `E`
doesn't rule out, which ends with all answers that agree with `E` where functions are partial. -/
def Oracle.EndsFor (O : Oracle) (E : Question → Bool → Prop) : Question → Prop
  | .holds P env p | .fails P env p | .assumption_holds P env p | .assumption_fails P env p =>
    O.EndsLow E P env p
  | .prop_holds P (.Env tys vq) (.Forall ps b) =>
    ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs →
      E (.params_have_types P (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true)))) vs ps) false ∨
        (O.EndsLow E P (.Env tys (append_env bs (cvars tys vq (.Forall ps b)))) b ∧
          (progPartial P = true → ∀ qa : Question → Bool, (∀ r γ, E r γ → qa r = γ) →
            ∃ n, eval_with O qa P true n (.Env tys (append_env bs (cvars tys vq (.Forall ps b)))) b ≠ .OutOfFuel))
  | _ => True

/-- A step of strict determination, from a relation below `D`. -/
def Oracle.stepS (O : Oracle) (D : Question → Bool → Prop) (q : Question) (β : Bool) : Prop :=
  ∃ E : Question → Bool → Prop, (∀ q β, E q β → D q β) ∧ ClassFun SQ E ∧
    (∀ qa : Question → Bool, (∀ r γ, E r γ → qa r = γ) → O.strictRhs qa q = β) ∧ O.EndsFor E q

/-- Strict determination: the least relation closed under its steps. -/
def Oracle.DetS (O : Oracle) (q : Question) (β : Bool) : Prop :=
  ∀ D : Question → Bool → Prop, (∀ q β, O.stepS D q β → D q β) → D q β

theorem Oracle.stepS_mono {D D' : Question → Bool → Prop} (h : ∀ q β, D q β → D' q β)
    {q : Question} {β : Bool} : O.stepS D q β → O.stepS D' q β
  | ⟨E, hE, hs⟩ => ⟨E, fun q β e => h q β (hE q β e), hs⟩

/-- Induction on strict determination. -/
theorem Oracle.DetS.induct (M : Question → Bool → Prop) (hM : ∀ q β, O.stepS M q β → M q β)
    {q : Question} {β : Bool} (h : O.DetS q β) : M q β := h M hM

theorem Oracle.DetS.closed {q : Question} {β : Bool} (h : O.stepS O.DetS q β) : O.DetS q β :=
  fun D hD => hD q β (Oracle.stepS_mono (fun _ _ h => h D hD) h)

theorem Oracle.DetS.unfold {q : Question} {β : Bool} (h : O.DetS q β) : O.stepS O.DetS q β :=
  Oracle.DetS.induct (O.stepS O.DetS) (fun _ _ hs => Oracle.stepS_mono (fun _ _ => Oracle.DetS.closed) hs) h

/-- Answers that respect the classes of questions give an assumption the definition of its
proposition. -/
theorem strictRhs_eq (hR : O.Respects) {qa : Question → Bool} (hqa : Respecting SQ qa) (q : Question) :
    O.strictRhs qa q = O.rhsWith qa q := by
  have key : ∀ (pos : Bool) (P : Program) (env : Env) (p : Expr),
      O.rhsWith qa (if pos then .holds P env p else .fails P env p) =
        O.rhsWith qa (if pos then .holds P (capture env p) p else .fails P (capture env p) p) := fun pos P env p => by
    refine Bool.eq_iff_iff.2 ((rhs_holds_iff pos).trans (Iff.trans ?_ (rhs_holds_iff pos).symm))
    refine exists_congr fun n => exists_congr fun v => ?_
    rw [Inox.Local.eval_with_capture (fun _ h => h) env n]
  cases q <;> try rfl
  case assumption_holds P env p => exact (key true P env p).trans (rhs_asm hR hqa true env p).symm
  case assumption_fails P env p => exact (key false P env p).trans (rhs_asm hR hqa false env p).symm

/-- What is strictly determined is determined. -/
theorem Oracle.DetS.detC (hR : O.Respects) {q : Question} {β : Bool} (h : O.DetS q β) : O.DetC SQ q β :=
  Oracle.DetS.induct (O.DetC SQ) (fun q _ ⟨E, hE, hf, hs, _⟩ => Oracle.DetC.closed
    ⟨E, hE, hf, fun qa hqa he => (strictRhs_eq hR hqa q).symm.trans (hs qa he)⟩) h

open Classical in
/-- The answers `qa`, read at the question that `R` relates to each question that has one. -/
noncomputable def pullAnswers (R : Question → Question → Prop) (qa : Question → Bool) (r : Question) : Bool :=
  if h : ∃ r', R r r' then qa h.choose else qa r

/-- What reads of the answers `qa0` to a question gives those of `qa` to the one that `R` relates to it. -/
structure ReadsVia (O : Oracle) (R : Question → Question → Prop) (qa0 qa : Question → Bool) : Prop where
  via : ∀ {r r'}, R r r' → qa0 r = qa r'
  same : ∀ {r}, (∀ r', ¬R r r') → qa0 r = qa r
  asm : ∀ {r}, r.IsAsm → qa0 r = qa r

/-- Evaluation reads answers only at assumptions. -/
theorem ReadsVia.eval {R : Question → Question → Prop} {qa0 qa : Question → Bool} (h : ReadsVia O R qa0 qa)
    (P : Program) (g : Bool) (n : Int) (env : Env) (e : Expr) :
    eval_with O qa0 P g n env e = eval_with O qa P g n env e :=
  eval_with_congr (fun _ => ⟨fun _ _ _ => h.asm trivial, fun _ _ _ => h.asm trivial⟩) n env e

theorem ReadsVia.apply {R : Question → Question → Prop} {qa0 qa : Question → Bool} (h : ReadsVia O R qa0 qa)
    (P : Program) (g : Bool) (n : Int) (f : Value) (vs : List Value) :
    apply_with O qa0 P g n f vs = apply_with O qa P g n f vs :=
  apply_with_congr (fun _ _ _ => h.eval P g _ _ _) f vs

/-- **A step of strict determination, read at another question.** Where `R` relates the questions that
the definition of `q` asks to questions that are determined as they are strictly, and the
definition of `q'` reads consistent answers as that of `q` reads them through `R`, `q'` is
determined as `q` is. -/
theorem stepS_transfer (hT : O.Answered) (hR : O.Respects) {D : Question → Bool → Prop} {R : Question → Question → Prop}
    {q q' : Question} {β : Bool} {E : Question → Bool → Prop} (hED : ∀ r γ, E r γ → D r γ)
    (hD : ∀ r γ, D r γ → O.DetC SQ r γ)
    (hs : ∀ qa : Question → Bool, (∀ r γ, E r γ → qa r = γ) → O.strictRhs qa q = β)
    (hf : ∀ r r' r'', R r r' → R r r'' → r' = r'') (ha : ∀ r r', R r r' → ¬r.IsAsm)
    (hI : ∀ r r' γ, R r r' → E r γ → O.DetC SQ r' γ)
    (hread : ∀ qa0 qa : Question → Bool, O.ConsistentC qa → (∀ r γ, E r γ → qa0 r = γ) → ReadsVia O R qa0 qa →
      O.strictRhs qa0 q = O.strictRhs qa q') :
    O.DetC SQ q' β := by
  refine Oracle.DetC.closed ⟨O.DetC SQ, fun _ _ h => h,
    fun r r' γ γ' hr e e' => Oracle.DetC.classFun sq_equivalence hT.rhs_sq e hr e', fun qa hqa he => ?_⟩
  have hc : O.ConsistentC qa := ⟨hqa, he⟩
  have hv : ReadsVia O R (pullAnswers R qa) qa := by
    refine ⟨fun {r r'} h => ?_, fun {r} h => ?_, fun {r} h => ?_⟩
    · have hx : ∃ r', R r r' := ⟨r', h⟩
      simp only [pullAnswers, hx, ↓reduceDIte]
      rw [hf _ _ _ hx.choose_spec h]
    · simp only [pullAnswers, show ¬∃ r', R r r' from fun ⟨r', hr⟩ => h r' hr, ↓reduceDIte]
    · simp only [pullAnswers, show ¬∃ r', R r r' from fun ⟨r', hr⟩ => ha r r' hr h, ↓reduceDIte]
  have hE : ∀ r γ, E r γ → pullAnswers R qa r = γ := fun r γ e => by
    by_cases h : ∃ r', R r r'
    · obtain ⟨r', h⟩ := h
      rw [hv.via h]; exact he _ _ (hI r r' γ h e)
    · rw [hv.same fun r' hr => h ⟨r', hr⟩]; exact he _ _ (hD r γ (hED r γ e))
  rw [← strictRhs_eq hR hqa q', ← hread _ qa hc hE hv]
  exact hs _ hE

end Inox.Semantics
