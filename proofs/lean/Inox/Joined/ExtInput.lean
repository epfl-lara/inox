/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtEval
public import Inox.Joined.Read
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Inputs that comparisons of function values decide

An input has no solution where a constraint of it is false whatever its variables are, as the
values of functions, or of data and sets that hold them, are equal or differ
(`ClosedEval.extDec`): `no_input_solution_of_ext`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures Inox.TypeSubst Inox.Bridge Inox.ClosedEval

/-- Whether a constraint of the input, or what it simplifies to, is false by the values of the
functions that it compares. -/
def InputRead.extFalse (R : InputRead) : Bool :=
  R.query.any fun q => [q, R.partialOf q].any fun e =>
    extDec R.total R.extEq R.stepGt R.funs R.ctors R.sorts 100 .nil e == some false

/-- The simplification of a constraint keeps its values at the values of a solution. -/
theorem partialOf_refines {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hR : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) (hNF : R.exact = false → O.NoOpaque R.program)
    (hL : ¬ O.NoOpaque R.program → O.AdmitsLams R.program R.constEntries)
    (hG : ∀ e, GTSub R.program (R.stepGt e)) (q : Expr) :
    RefinesH O R.program (CtxH O R.program R.ctx) R.varFacts q (R.partialOf q) := by
  unfold InputRead.partialOf
  split
  · split
    on_goal 2 => exact refinesH_of refinesT_refl
    next hfix =>
    have := Follow.asmsSim_of_fixed hfix
    exact stepsPartialXC_refines (P := R.program) hO hTW hR rfl
      (fun h => by simp [InputRead.program, funEq, h])
      (fun h => by simp [InputRead.program, funEq, h])
      (fun h => by simp [InputRead.program, h, partialFns]) hG (stepEv_refines hO hEC hR R hTW hNF hL hG)
      R.ctx R.varFacts _ q
  · exact refinesH_of refinesT_refl

theorem no_input_solution_of_ext {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hR : O.Respects)
    {R : InputRead} (hTW : O.TypingFull R.program) (hG : ∀ e, GTSub R.program (R.stepGt e))
    (hC : O.AdmitsConsts R.program) (h : R.extFalse = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs ⟨hvs, bs, hbs, hsol⟩
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  obtain ⟨n, hv⟩ := hsol q hq
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  have : ∃ m, ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨n, hv⟩
    · cases List.mem_singleton.mp he
      exact partialOf_refines hO hEC hR hTW (fun _ => hTW.noOpaque) (fun h => absurd hTW.noOpaque h) hG q _ _ _ (varFacts_hold hO hTW hvs hbs _) (ctx_hold hO hTW hvs hbs) hv
  obtain ⟨m, hm⟩ := this
  cases extDec_sound hO hR hTW hEC hC (P := R.program) (tot := R.total) (fe := R.extEq)
    (by cases h : R.total <;> simp [InputRead.program, h, partialFns])
    (fun h => by simp [InputRead.program, h, IsExt]) hG 100 .nil e false (beq_iff_eq.mp h) m bs true
    (by simp [RepE]) hm

end Inox.Joined
