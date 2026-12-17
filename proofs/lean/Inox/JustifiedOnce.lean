/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Justified

/-!
# `justCovered` of every fact, building the table of the clauses once

`justCovered r covered t` asks `cxCovers` of the fact `t` with the clauses
`extend r.base r.fresh` and the facts before `t`. Each entailment that it asks builds the table of
the subterms of all these clauses (`Refute.refuteCache`, through `Build.addAll`), and `cxCongB`
builds it again for each entailment that it asks, so that a check of every fact builds it about
once per fact and pair of counterexamples, over clauses whose number grows with the facts.

`Build.addAll` adds the clauses one after the other (`Build.addAll_append`), so that the table of
the clauses before a fact is that of the clauses before the previous fact with that fact added.
`justFlagsOnce` builds it this way, once for all the facts, and asks the entailments of each fact
from it (`entailCacheFrom`), with the literals of its guard added. `justFlagsOnce_eq` shows that
it gives what `justCovered` gives of each fact.
-/

namespace Inox

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

namespace Refute

/-- The empty table. -/
def Build.empty : Build := ⟨#[], ∅, ∅, ∅, #[]⟩

theorem Build.addAll_append (B : Build) :
    ∀ (l1 l2 : List SmtTerm), B.addAll (l1 ++ l2) =
      ((B.addAll l1).1.addAll l2 |>.1, (B.addAll l1).2 ++ ((B.addAll l1).1.addAll l2).2)
  | [], l2 => by simp [Build.addAll]
  | t :: l1, l2 => by
    simp only [List.cons_append, Build.addAll, Build.addAll_append _ l1 l2, List.cons_append]

/-- `refuteCache C K`, where `r1` is the table of the clauses `C` (`Build.addAll`). -/
def refuteCacheFrom (r1 : Build × List Nat) (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    RCache :=
  let r2 := r1.1.addAll (K.map (·.1))
  mkCache r2.1 (r1.2 ++ r2.2) (C.map (fun c => (c, true)) ++ K)

theorem refuteCacheFrom_eq (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    refuteCacheFrom (Build.empty.addAll C) C K = refuteCache C K := by
  simp only [refuteCacheFrom, refuteCache, List.map_append, List.map_map]
  rw [show (Prod.fst ∘ fun c => (c, true)) = (id : SmtTerm → SmtTerm) from rfl, List.map_id,
    Build.addAll_append]
  rfl

end Refute

/-- `entailCache eqs C K`, where `r1` is the table of the clauses of `C` without binders. -/
def entailCacheFrom (eqs : List Equation) (r1 : Refute.Build × List Nat) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) : EntailCache :=
  let nodes : Thunk Refute.RCache :=
    Thunk.mk fun _ => Refute.refuteCacheFrom r1 (C.filter noBinder) K
  let baseK : Thunk (List (SmtTerm × Bool)) :=
    Thunk.mk fun _ => Refute.litsFrom nodes.get.B.nodes #[] nodes.get.s.V
  { eqs, nodes, baseK, baseM := Thunk.mk fun _ => litMap baseK.get
    baseClash := Thunk.mk fun _ =>
      nodes.get.ok && clash (Refute.atomLits nodes.get.B.nodes nodes.get.s.V) }

theorem entailCacheFrom_eq (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    entailCacheFrom eqs (Refute.Build.empty.addAll (C.filter noBinder)) C K =
      entailCache eqs C K := by
  simp only [entailCacheFrom, entailCache, Refute.refuteCacheFrom_eq]

namespace Justified

/-- `cxCoveredByFast`, given the cache of the clauses (`c0`) and how to make that of the clauses and
the literals of a guard (`mk`). -/
def cxCoveredByWith (r : TermSteps) (c0 : EntailCache) (mk : Term → EntailCache) (t : Term) :
    Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) g) φ =>
    let cg := mk g
    decide (__smtx_typeof (__eo_to_smt (.Apply (.Apply (.UOp .imp) g) φ)) = SmtType.Bool) &&
      (c0.entailedBy (__eo_to_smt (.Apply (.Apply (.UOp .imp) g) φ)) ||
      cg.entailedBy (__eo_to_smt φ) ||
      (skolemsJ r).any fun (_, _, q, ψ) =>
        (Instantiate.instanceOf q (.Apply (.Apply (.UOp .imp) g) φ) &&
            c0.entailedBy (__eo_to_smt ψ)) ||
          (Instantiate.instanceOf q φ &&
            (c0.entailedBy (__eo_to_smt (mkImp g ψ)) || cg.entailedBy (__eo_to_smt ψ) ||
              cg.entailedBy (__eo_to_smt (.Apply (.Apply (.UOp .eq) (mkImp (.Boolean true) ψ))
                (.Boolean true))))))
  | t =>
    decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
      (c0.entailedBy (__eo_to_smt t) ||
      (skolemsJ r).any fun (_, _, q, ψ) =>
        Instantiate.instanceOf q t && c0.entailedBy (__eo_to_smt ψ))

theorem cxCoveredByWith_eq (r : TermSteps) (A : List Term) (t : Term) :
    cxCoveredByWith r (entailCache [] (A.map __eo_to_smt) [])
      (fun g => entailCache [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true)) t =
      cxCoveredBy r A t := by
  unfold cxCoveredBy cxCoveredByWith
  simp only [entailCache_entailedBy]
  split
  · rfl
  · simp only [Bool.or_false]

/-- `cxValue`, with the cache `cg` of the clauses and the literals of the guard. -/
def cxValueWith (cg : EntailCache) (c q ψ : Term) : Bool :=
  Instantiate.instanceOf q ψ && decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt q) = .Bool) &&
    (cg.entailedBy (__eo_to_smt (.Apply (.Apply (.UOp .eq) c) ψ)) ||
      cg.entailedBy (__eo_to_smt (.Apply (.Apply (.UOp .eq) c) (mkImp (.Boolean true) ψ))))

/-- `cxCongB`, making the cache of the clauses and the literals of the guard with `mk`, once. -/
def cxCongBWith (r : TermSteps) (mk : Term → EntailCache) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    match t with
    | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) a) b) =>
      let cg := mk g
      (skolemsJ r).any fun (ca, _, qa, ψa) => (skolemsJ r).any fun (cb, _, qb, ψb) =>
        decide (ca = a) && decide (cb = b) && cxValueWith cg a qa ψa && cxValueWith cg b qb ψb &&
          (decide (qa = qb) || congPair (fun e => cg.entailedBy (__eo_to_smt e)) qa qb)
    | _ => false

theorem cxCongBWith_eq (r : TermSteps) (A : List Term) (t : Term) :
    cxCongBWith r (fun g => entailCache [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true)) t =
      cxCongB r A t := by
  unfold cxCongBWith cxCongB
  split <;> simp only [cxValueWith, cxValue, entailCache_entailedBy]

/-- `cxCovers r A`, where `r1` is the table of the clauses of `A` without binders. -/
def cxCoversFrom (r : TermSteps) (A : List Term) (r1 : Refute.Build × List Nat) (t : Term) :
    Bool :=
  let mk := fun g => entailCacheFrom [] r1 (A.map __eo_to_smt) (lits (__eo_to_smt g) true)
  cxCoveredByWith r (entailCacheFrom [] r1 (A.map __eo_to_smt) []) mk t || cxCongBWith r mk t

theorem cxCoversFrom_eq (r : TermSteps) (A : List Term) (t : Term) :
    cxCoversFrom r A (Refute.Build.empty.addAll ((A.map __eo_to_smt).filter noBinder)) t =
      cxCovers r A t := by
  simp only [cxCoversFrom, entailCacheFrom_eq, cxCoveredByWith_eq, cxCongBWith_eq, cxCovers]

/-- The table of the clauses of `A` without binders, with the clauses of `t` added. -/
def addClause (r1 : Refute.Build × List Nat) (t : Term) : Refute.Build × List Nat :=
  let r2 := r1.1.addAll ([__eo_to_smt t].filter noBinder)
  (r2.1, r1.2 ++ r2.2)

theorem addClause_eq (A : List Term) (t : Term) :
    addClause (Refute.Build.empty.addAll ((A.map __eo_to_smt).filter noBinder)) t =
      Refute.Build.empty.addAll (((A ++ [t]).map __eo_to_smt).filter noBinder) := by
  simp only [addClause, List.map_append, List.filter_append, Refute.Build.addAll_append]
  rfl

/-- `justCovered r (fun _ => b) t` of the facts `fs` and their flags `bs`, where `P` are the facts
before them and `r1` the table of `extend r.base r.fresh ++ P`. A fact that is among `P` is asked
as `justCovered` asks it. -/
def justGo (r : TermSteps) : (r1 : Refute.Build × List Nat) → (P fs : List Term) →
    (bs : List Bool) → List Bool
  | _, _, [], _ => []
  | _, _, _ :: _, [] => []
  | r1, P, t :: fs, b :: bs =>
    (if decide (t ∈ P) then justCovered r (fun _ => b) t
     else b || cxCoversFrom r (extend r.base r.fresh ++ P) r1 t) ::
      justGo r (addClause r1 t) (P ++ [t]) fs bs

theorem takeWhile_ne_of_not_mem {t : Term} :
    ∀ (P rest : List Term), t ∉ P → (P ++ t :: rest).takeWhile (fun x => !decide (x = t)) = P
  | [], rest, _ => by simp
  | a :: P, rest, h => by
    have ha : a ≠ t := fun e => h (e ▸ List.mem_cons_self ..)
    have hP : t ∉ P := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, List.takeWhile_cons, ha, decide_false, Bool.not_false,
      ↓reduceIte, takeWhile_ne_of_not_mem P rest hP]

theorem justGo_eq (r : TermSteps) :
    ∀ (fs P : List Term) (bs : List Bool), r.facts = P ++ fs →
      justGo r (Refute.Build.empty.addAll
          (((extend r.base r.fresh ++ P).map __eo_to_smt).filter noBinder)) P fs bs =
        (fs.zip bs).map fun (t, b) => justCovered r (fun _ => b) t
  | [], _, _, _ => by simp [justGo]
  | _ :: _, _, [], _ => by simp [justGo]
  | t :: fs, P, b :: bs, hf => by
    simp only [justGo, List.zip_cons_cons, List.map_cons]
    congr 1
    · split
      · rfl
      · next hm =>
        have hm' : t ∉ P := by simpa using hm
        rw [cxCoversFrom_eq]
        simp only [justCovered, hf, takeWhile_ne_of_not_mem P fs hm']
    · rw [addClause_eq, List.append_assoc]
      exact justGo_eq r fs (P ++ [t]) bs (by rw [hf, List.append_assoc]; rfl)

/-- `justCovered r (fun _ => b) t` of each fact `t` of `r` and flag `b` of `flags`, building the
table of the clauses once. -/
def justFlagsOnce (r : TermSteps) (flags : List Bool) : List Bool :=
  justGo r (Refute.Build.empty.addAll (((extend r.base r.fresh).map __eo_to_smt).filter noBinder))
    [] r.facts flags

theorem justFlagsOnce_eq (r : TermSteps) (flags : List Bool) :
    justFlagsOnce r flags = (r.facts.zip flags).map fun (t, b) => justCovered r (fun _ => b) t := by
  have h := justGo_eq r r.facts [] flags (by simp)
  simpa [justFlagsOnce] using h

end Justified

end Inox
