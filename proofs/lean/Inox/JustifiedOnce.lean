/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Justified

/-!
# `justCovered` of every fact, growing the cache of the clauses once

`justCovered r covered t` asks `cxCoversI` of the fact `t` with the cache of the clauses
`extend r.base r.fresh` and of the facts before `t` (`accOf`), which `RCache.extend` grows fact by
fact from the cache of the clauses alone. `justFlagsOnce` grows it once for all the facts, and
`justFlagsOnce_eq` shows that it gives what `justCovered` gives of each fact.

`refuteCacheFrom` and `entailCacheFrom` ask entailments from a table that `Build.addAll` built
from clauses before (`Build.addAll_append`), which `Inox.SetRefsOnce` uses.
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
before them and `c` the cache of `extend r.base r.fresh ++ P` (`accOf`), which grows with each
fact. A fact that is among `P` is asked as `justCovered` asks it. -/
def justGo (r : TermSteps) : (c : Refute.RCache) → (P fs : List Term) →
    (bs : List Bool) → List Bool
  | _, _, [], _ => []
  | _, _, _ :: _, [] => []
  | c, P, t :: fs, b :: bs =>
    (if decide (t ∈ P) then justCovered r (fun _ => b) t
     else b || cxCoversI r c t) ::
      justGo r (addFact c t) (P ++ [t]) fs bs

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
      justGo r (accOf r P) P fs bs = (fs.zip bs).map fun (t, b) => justCovered r (fun _ => b) t
  | [], _, _, _ => by simp [justGo]
  | _ :: _, _, [], _ => by simp [justGo]
  | t :: fs, P, b :: bs, hf => by
    simp only [justGo, List.zip_cons_cons, List.map_cons]
    congr 1
    · split
      · rfl
      · next hm =>
        have hm' : t ∉ P := by simpa using hm
        simp only [justCovered, hf, takeWhile_ne_of_not_mem P fs hm']
    · rw [show addFact (accOf r P) t = accOf r (P ++ [t]) by
        simp only [accOf, List.foldl_append, List.foldl_cons, List.foldl_nil]]
      exact justGo_eq r fs (P ++ [t]) bs (by rw [hf, List.append_assoc]; rfl)

/-- `justCovered r (fun _ => b) t` of each fact `t` of `r` and flag `b` of `flags`, growing the
cache of the clauses fact by fact. -/
def justFlagsOnce (r : TermSteps) (flags : List Bool) : List Bool :=
  justGo r (baseCache r) [] r.facts flags

theorem justFlagsOnce_eq (r : TermSteps) (flags : List Bool) :
    justFlagsOnce r flags = (r.facts.zip flags).map fun (t, b) => justCovered r (fun _ => b) t := by
  exact justGo_eq r r.facts [] flags (by simp)

end Justified

end Inox
