/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.JustifiedOnce

/-!
# `justFlagsOnce`, converting the clauses once

`justGo` asks the entailments of each fact from the table of the clauses before it, which it
builds once for all the facts, and from the list of these clauses as SMT terms without binders,
which it converts (`__eo_to_smt`) and filters (`noBinder`) anew for each fact, over clauses whose
number grows with the facts. `justGoF` keeps that list too, adding the converted clause of each
fact to it. `justFlagsF_eq` shows that it gives what `justFlagsOnce` gives.
-/

namespace Inox

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

/-- `entailCacheFrom eqs r1 C K`, where `Cf` is `C.filter noBinder`. -/
def entailCacheFromF (eqs : List Equation) (r1 : Refute.Build × List Nat) (Cf : List SmtTerm)
    (K : List (SmtTerm × Bool)) : EntailCache :=
  let nodes : Thunk Refute.RCache := Thunk.mk fun _ => Refute.refuteCacheFrom r1 Cf K
  let baseK : Thunk (List (SmtTerm × Bool)) :=
    Thunk.mk fun _ => Refute.litsFrom nodes.get.B.nodes #[] nodes.get.s.V
  { eqs, nodes, baseK, baseM := Thunk.mk fun _ => litMap baseK.get
    baseClash := Thunk.mk fun _ =>
      nodes.get.ok && clash (Refute.atomLits nodes.get.B.nodes nodes.get.s.V) }

theorem entailCacheFromF_eq (eqs : List Equation) (r1 : Refute.Build × List Nat)
    (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    entailCacheFromF eqs r1 (C.filter noBinder) K = entailCacheFrom eqs r1 C K := rfl

namespace Justified

/-- `cxCoversFrom r A r1 t`, where `Cf` is the list of the clauses of `A` as SMT terms without
binders. -/
def cxCoversFromF (r : TermSteps) (Cf : List SmtTerm) (r1 : Refute.Build × List Nat) (t : Term) :
    Bool :=
  let mk := fun g => entailCacheFromF [] r1 Cf (lits (__eo_to_smt g) true)
  cxCoveredByWith r (entailCacheFromF [] r1 Cf []) mk t || cxCongBWith r mk t

theorem cxCoversFromF_eq (r : TermSteps) (A : List Term) (r1 : Refute.Build × List Nat)
    (t : Term) :
    cxCoversFromF r ((A.map __eo_to_smt).filter noBinder) r1 t = cxCoversFrom r A r1 t :=
  rfl

/-- `justGo`, with the list `Cf` of the clauses of `extend r.base r.fresh ++ P` as SMT terms
without binders. -/
def justGoF (r : TermSteps) : (r1 : Refute.Build × List Nat) → (Cf : List SmtTerm) →
    (P fs : List Term) → (bs : List Bool) → List Bool
  | _, _, _, [], _ => []
  | _, _, _, _ :: _, [] => []
  | r1, Cf, P, t :: fs, b :: bs =>
    (if decide (t ∈ P) then justCovered r (fun _ => b) t
     else b || cxCoversFromF r Cf r1 t) ::
      justGoF r (addClause r1 t) (Cf ++ [__eo_to_smt t].filter noBinder) (P ++ [t]) fs bs

theorem justGoF_eq (r : TermSteps) :
    ∀ (fs P : List Term) (bs : List Bool) (r1 : Refute.Build × List Nat),
      justGoF r r1 (((extend r.base r.fresh ++ P).map __eo_to_smt).filter noBinder) P fs bs =
        justGo r r1 P fs bs
  | [], _, _, _ => by simp [justGoF, justGo]
  | _ :: _, _, [], _ => by simp [justGoF, justGo]
  | t :: fs, P, b :: bs, r1 => by
    simp only [justGoF, justGo, cxCoversFromF_eq]
    congr 1
    rw [← justGoF_eq r fs (P ++ [t]) bs]
    simp only [List.map_append, List.filter_append, List.append_assoc, List.map_cons,
      List.map_nil]

/-- `justFlagsOnce`, converting the clauses once. -/
def justFlagsF (r : TermSteps) (flags : List Bool) : List Bool :=
  justGoF r (Refute.Build.empty.addAll (((extend r.base r.fresh).map __eo_to_smt).filter noBinder))
    (((extend r.base r.fresh).map __eo_to_smt).filter noBinder) [] r.facts flags

theorem justFlagsF_eq (r : TermSteps) (flags : List Bool) :
    justFlagsF r flags = justFlagsOnce r flags := by
  have h := justGoF_eq r r.facts [] flags
    (Refute.Build.empty.addAll (((extend r.base r.fresh).map __eo_to_smt).filter noBinder))
  simp only [List.append_nil] at h
  exact h

end Justified

end Inox
