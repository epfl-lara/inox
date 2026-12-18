/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetRefs
import Inox.JustifiedOnce

/-!
# `setJustCovered`, building the table of the clauses once

`setJustCovered r zs covered t` asks `setCoveredBy` whether `t` follows from the clauses before
it, and `setCoveredBy` builds the table of these clauses (`Refute.Build.addAll`) anew for each
fact. As in `Inox.JustifiedOnce`, the table of the clauses before a fact is that of the clauses
before the previous fact with that fact added: `setFlagsOnce` builds it this way, once for all the
facts, and adds to it, for each fact, the clauses of the sets (`setClauses`).
`setFlagsOnce_eq` shows that it gives what `setJustCovered` gives of each fact.
-/

namespace Inox

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-- `entailedBy eqs C K`, where `r1` is the table of the clauses of `C` without binders. -/
def entailedByFrom (eqs : List Equation) (r1 : Refute.Build × List Nat) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (φ : SmtTerm) : Bool :=
  let rc := Refute.refuteCacheFrom r1 (C.filter noBinder) K
  let Kb := Refute.litsFrom rc.B.nodes #[] rc.s.V
  refutedBy eqs rc Kb (litMap Kb) φ || rc.ok && clash (Refute.atomLits rc.B.nodes rc.s.V)

theorem entailedByFrom_eq (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (φ : SmtTerm) :
    entailedByFrom eqs (Refute.Build.empty.addAll (C.filter noBinder)) C K φ =
      entailedBy eqs C K φ := by
  simp only [entailedByFrom, entailedBy, Refute.refuteCacheFrom_eq]

namespace SetRefs

/-- `setCoveredBy zs A t`, where `r1` is the table of the clauses of `A` without binders. -/
def setCoveredByFrom (zs : List (SmtTerm × Id × Expr)) (A : List Term)
    (r1 : Refute.Build × List Nat) (t : Term) : Bool :=
  let C := A.map __eo_to_smt
  let S := setClauses C (C ++ [__eo_to_smt t]) zs
  let C' := C ++ S
  let r2 := r1.1.addAll (S.filter noBinder)
  let r1' := (r2.1, r1.2 ++ r2.2)
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    (entailedByFrom [] r1' C' [] (__eo_to_smt t) ||
    match t with
    | .Apply (.Apply (.UOp .imp) g) φ =>
      entailedByFrom [] r1' C' (lits (__eo_to_smt g) true) (__eo_to_smt φ)
    | _ => false)

theorem setCoveredByFrom_eq (zs : List (SmtTerm × Id × Expr)) (A : List Term) (t : Term) :
    setCoveredByFrom zs A (Refute.Build.empty.addAll ((A.map __eo_to_smt).filter noBinder)) t =
      setCoveredBy zs A t := by
  have h : ∀ S : List SmtTerm,
      (((Refute.Build.empty.addAll ((A.map __eo_to_smt).filter noBinder)).1.addAll
          (S.filter noBinder)).1,
        (Refute.Build.empty.addAll ((A.map __eo_to_smt).filter noBinder)).2 ++
          ((Refute.Build.empty.addAll ((A.map __eo_to_smt).filter noBinder)).1.addAll
            (S.filter noBinder)).2) =
        Refute.Build.empty.addAll ((A.map __eo_to_smt ++ S).filter noBinder) := by
    intro S
    rw [List.filter_append, Refute.Build.addAll_append]
  simp only [setCoveredByFrom, setCoveredBy, h, entailedByFrom_eq]
  rfl

/-- `setJustCovered r zs (fun _ => b) t` of the facts `fs` and their flags `bs`, where `P` are the
facts before them and `r1` the table of `extend r.base r.fresh ++ P`. A fact that is among `P` is
asked as `setJustCovered` asks it. -/
def setGo (r : TermSteps) (zs : List (SmtTerm × Id × Expr)) :
    (r1 : Refute.Build × List Nat) → (P fs : List Term) → (bs : List Bool) → List Bool
  | _, _, [], _ => []
  | _, _, _ :: _, [] => []
  | r1, P, t :: fs, b :: bs =>
    (if decide (t ∈ P) then setJustCovered r zs (fun _ => b) t
     else b || setCoveredByFrom zs (extend r.base r.fresh ++ P) r1 t) ::
      setGo r zs (Justified.addClause r1 t) (P ++ [t]) fs bs

theorem setGo_eq (r : TermSteps) (zs : List (SmtTerm × Id × Expr)) :
    ∀ (fs P : List Term) (bs : List Bool), r.facts = P ++ fs →
      setGo r zs (Refute.Build.empty.addAll
          (((extend r.base r.fresh ++ P).map __eo_to_smt).filter noBinder)) P fs bs =
        (fs.zip bs).map fun (t, b) => setJustCovered r zs (fun _ => b) t
  | [], _, _, _ => by simp [setGo]
  | _ :: _, _, [], _ => by simp [setGo]
  | t :: fs, P, b :: bs, hf => by
    simp only [setGo, List.zip_cons_cons, List.map_cons]
    congr 1
    · split
      · rfl
      · next hm =>
        have hm' : t ∉ P := by simpa using hm
        rw [setCoveredByFrom_eq]
        simp only [setJustCovered, hf, Justified.takeWhile_ne_of_not_mem P fs hm']
    · rw [Justified.addClause_eq, List.append_assoc]
      exact setGo_eq r zs fs (P ++ [t]) bs (by rw [hf, List.append_assoc]; rfl)

/-- `setJustCovered r zs (fun _ => b) t` of each fact `t` of `r` and flag `b` of `flags`, building
the table of the clauses once. -/
def setFlagsOnce (r : TermSteps) (zs : List (SmtTerm × Id × Expr)) (flags : List Bool) :
    List Bool :=
  setGo r zs (Refute.Build.empty.addAll (((extend r.base r.fresh).map __eo_to_smt).filter noBinder))
    [] r.facts flags

theorem setFlagsOnce_eq (r : TermSteps) (zs : List (SmtTerm × Id × Expr)) (flags : List Bool) :
    setFlagsOnce r zs flags =
      (r.facts.zip flags).map fun (t, b) => setJustCovered r zs (fun _ => b) t := by
  have h := setGo_eq r zs r.facts [] flags (by simp)
  simpa [setFlagsOnce] using h

end SetRefs

end Inox
