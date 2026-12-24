/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BoolInv
public import Inox.FLocal
public import Inox.Bridge.Complete
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# What has a value in the semantics has it in the evaluator of the proofs

The semantics may give a value where the evaluator of the proofs gives none, at an assumption of a
proposition that the evaluator doesn't decide. It doesn't where what the oracle says of
propositions, the evaluator says (`Decides`), as it does for the oracles of the theorems (`decides`),
whatever the functions, the applications and the assumptions that an evaluation goes through. So the
invariants of the sorts have the same values in both evaluators (`invsHeld`), and so do the
predicates of refinements (`refsHeld`), whatever the interpretations of the uninterpreted functions
that they call.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.AnswerMono

/-- What the oracle answers `true` about `P`, the evaluator of the proofs decides. An oracle that
says `true` only where the semantics determines it (`Oracle.TypingWF`) is one where the evaluator
is complete for `P` (`Inox.Complete.good_of_detC`). -/
def Decides (O : Oracle) (P : Program) : Prop :=
  ∀ q, ¬ q.IsExt → Inox.Complete.OnP P q → O.answer q = true → Inox.Complete.Good O q

theorem decides {O : Oracle} {PW : Program} (hO : O.Sound) (hR : O.Respects)
    (hT : O.TypingWF PW) (P : Program) : Decides O P :=
  fun q hq hon ha => Inox.Complete.good_of_detC hO hR hT (hT.true_detC q hq ha) hon

/-- An application of a function value with a value in the semantics has it in the evaluator of the
proofs. -/
theorem fapply_of_apply {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P) {n : Int}
    {f : Value} {vs : List Value} {v : Value} (h : apply O P true n f vs = .Ok v) :
    fapply noGraph O P n f vs = .Ok v := by
  have h1 : fapply noGraph O P n f vs =
      apply_with O (qaOf (asmC noGraph O P)) P true n f vs :=
    feq_apply (fun _ env e => feval_eq_asmC O P (n - 1) env e) f vs
  rw [h1]
  exact (le_apply_of (Int.le_refl n) (fun _ e env =>
    Inox.AnswerMono.eval_mono hO (Inox.Complete.ansLe_good hD) (Int.le_refl _) e env) f vs).ok
    (by rw [apply_with_answer']; exact h)

/-- An expression with a value in the semantics has it in the evaluator of the proofs. -/
theorem feval_of_eval {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P) {n : Int}
    {env : Env} {e : Expr} {v : Value} (h : eval O P true n env e = .Ok v) :
    feval noGraph O P n env e = .Ok v := by
  rw [feval_eq_asmC]
  exact (Inox.AnswerMono.eval_mono hO (Inox.Complete.ansLe_good hD) (Int.le_refl _) e env).ok
    (by rw [eval_with_answer]; exact h)

/-- Where a call of a function has a value in the semantics, it has it in the evaluator of the
proofs. -/
theorem fcall_of_call {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P) {n : Int} {f : Id}
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (h : call O P true n f tps tenv vs = .Ok v) : fcall noGraph O P n f tps tenv vs = .Ok v := by
  have h1 : fcall noGraph O P n f tps tenv vs =
      call_with O (qaOf (asmC noGraph O P)) P true n f tps tenv vs :=
    feq_call (fun _ env e => feval_eq_asmC O P (n - 1) env e) f tps tenv vs
  rw [h1]
  exact (Inox.AnswerMono.le_call_of (Int.le_refl n) (fun _ e env =>
    Inox.AnswerMono.eval_mono hO (Inox.Complete.ansLe_good hD) (Int.le_refl _) e env) f tps tenv
      vs).ok (by rw [call_with_answer']; exact h)

/-- The predicates of refinements have the same values in both evaluators. -/
theorem refsHeld {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P) : RefsHeld O P :=
  fun _ _ _ _ h => feval_of_eval hO hD h

/-- The invariants of the sorts have the same values in both evaluators. -/
theorem invsHeld {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P) : InvsHeld O P := by
  obtain ⟨_, _, _, _, _, _⟩ := P
  exact fun _ _ _ _ _ _ _ _ _ _ _ h => fcall_of_call hO hD h

end Inox.Joined
