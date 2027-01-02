/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Check
import all Inox.Certify.Check
import all Inox.Certify.Cover
import all Inox.Rules.Arrange
import all Inox.Rules.CxVacuous
import all Inox.Reached.Check
import all Inox.FnEq
import all Inox.Certify.Rules
import all Inox.Reached.Fields
import all Inox.Rules.ModelCheck
import Inox.Rules.Coverage.CoverAll

@[expose] public section

/-!
# What a certificate needs to be accepted

`rulesCheck_accepts` and `linkedAt_arm_accepts` say what is left to prove of a certificate of Inox for the checker to accept it: each
premise is one of its own, and none is a conjunction of checks that hides another. [What a certificate
passes](../../../doc/accepted-checks.md) lists them, with the theorems that give them.

## The counterexamples need no premise

`rulesCheck` asks that the counterexamples `r.skolems` are ones (`cxsOk`), but the checker runs it on the
steps of `choicesOf`, which keep only those that are shown to be ones (`keepOk`). So it holds of every
certificate, whatever Inox prints (`cxsOk_choicesOf`): the others are read as any constants, and nothing
that is accepted relies on them.
-/

namespace Inox.Certify

open Inox.Joined Inox.BagInput Inox.Bridge Inox.Extend Inox.Fresh
open Eo

/-- Whether a counterexample is one doesn't depend on which others there are. -/
theorem cxQueryB_skolems (r : TermSteps) (k : List (Eo.Term × Eo.Term × Eo.Term × Eo.Term))
    (s : Eo.Term × Eo.Term × Eo.Term × Eo.Term) :
    cxQueryB { r with skolems := k } s = cxQueryB r s := by
  have hD : dataOf { r with skolems := k } = dataOf r := rfl
  have hS : sigsR { r with skolems := k } = sigsR r := rfl
  have hA : appIds { r with skolems := k } = appIds r := rfl
  simp only [cxQueryB, Inox.Justified.cxVacB, cxAllB, Bridge.pathsOf, queryEv, plainQuery, hD, hS, hA]

theorem cxsOk_keepOk (r : TermSteps) : cxsOk (keepOk r) = true :=
  List.all_eq_true.mpr fun s hs => (cxQueryB_skolems r _ s).trans (List.mem_filter.mp hs).2

theorem cxsOk_choicesOn [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOn R r L) :
    cxsOk r' = true := by
  obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨r1, -, rfl⟩ := List.mem_map.mp h
  exact cxsOk_keepOk _

/-- **The counterexamples of a certificate need no premise**: the steps that the checker runs the rules on
keep only the counterexamples that are shown to be ones. -/
theorem cxsOk_choicesOf [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOf R r L) :
    cxsOk r' = true := by
  unfold choicesOf at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · exact cxsOk_choicesOn h
    · split at h
      · exact cxsOk_choicesOn h
      · exact (List.mem_append.mp h).elim cxsOk_choicesOn cxsOk_choicesOn
  · split at h
    · cases h
    · split at h
      · exact cxsOk_choicesOn h
      · cases h

/-- The typing symbols of the link don't depend on which guards and counterexamples the steps have. -/
theorem guardSyms_keep (R : InputRead) (L : Link) (r : TermSteps) (gs : List Semantics.Id)
    (ks : List (Eo.Term × Eo.Term × Eo.Term × Eo.Term)) :
    L.guardSyms R { r with guards := gs, skolems := ks } = L.guardSyms R r := by
  generalize hr : { r with guards := gs, skolems := ks } = r'
  have hD : dataOf r' = dataOf r := by subst hr; rfl
  have hF : freeSigs r' = freeSigs r := by subst hr; rfl
  have hI : invLowFn R r' L = invLowFn R r L := by
    have hS : sigsR r' = sigsR r := by subst hr; rfl
    have hE : funEqs r' = funEqs r := by subst hr; rfl
    funext s
    simp only [invLowFn, invLowFnW, hD, hS, hE]
  have hM : L.mapFree R r' = L.mapFree R r := by simp only [Link.mapFree, hD]
  have hR : L.refData R r' = L.refData R r := by simp only [Link.refData, hD, hI]
  have hW : ∀ k A, wrapSymOk R r' L k A = wrapSymOk R r L k A := fun k A => by unfold wrapSymOk; rw [hD]
  have hO : ∀ t, symSortOk R r' L t = symSortOk R r L t := fun t => by
    simp only [symSortOk, elemSym, plainSym, tabSym, hD, hF, hR, hM, hW]
  simp only [Link.guardSyms, hO]

/-- The guards that the checker keeps are typing symbols of the link in the steps that it keeps. -/
theorem guards_keep {R : InputRead} {L : Link} {r : TermSteps} {g : Semantics.Id}
    (h : g ∈ (keepOk (keepGuards R L r)).guards) : (L.guardSyms R (keepOk (keepGuards R L r))).contains g = true := by
  have h' : g ∈ r.guards.filter (L.guardSyms R r).contains := h
  have e : L.guardSyms R (keepOk (keepGuards R L r)) = L.guardSyms R r :=
    guardSyms_keep R L r (r.guards.filter (L.guardSyms R r).contains) (okSkolems (keepGuards R L r))
  rw [e]; exact (List.mem_filter.mp h').2

/-- The guards of the steps that the checker runs the rules on are typing symbols of the link. -/
theorem guards_choicesOn [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOn R r L) :
    ∀ g ∈ r'.guards, (L.guardSyms R r').contains g = true := by
  obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨r1, -, h⟩ := List.mem_map.mp h
  subst h
  exact fun g hg => guards_keep hg

/-- **The guards of a certificate need no premise**: only those that are typing symbols of the link are kept. -/
theorem guards_choicesOf [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOf R r L) :
    ∀ g ∈ r'.guards, (L.guardSyms R r').contains g = true := by
  unfold choicesOf at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · exact guards_choicesOn h
    · split at h
      · exact guards_choicesOn h
      · exact (List.mem_append.mp h).elim guards_choicesOn guards_choicesOn
  · split at h
    · cases h
    · split at h
      · exact guards_choicesOn h
      · cases h

/-- The steps give every assumption of the proof where the script states none, as `termStepsOf` reads it: what is left
is that each derived clause is a conjunct of a definition among the clauses. -/
theorem closedCheck_of_derived {r : TermSteps} (ha : r.assums = [])
    (hd : ∀ d ∈ r.derived, derivedB (Std.HashSet.ofList (extend r.base r.fresh)) d = true) :
    Inox.Rules.closedCheck r = true := by
  simp only [Inox.Rules.closedCheck, ha, List.all_nil, Bool.and_true, List.all_eq_true]
  exact hd

/-- The symbols of the steps are apart from the program where no function and no variable of it has their names. -/
theorem apart_of_names {D : List Data} {S : List Sig} {Γ : List (Semantics.Id × Semantics.Ty)} {r : TermSteps}
    (h : ∀ st ∈ r.fresh, ∀ s T, asConst (__eo_to_smt st.const) = some (s, T) →
      (∀ g ∈ S, nm g.name ≠ s) ∧ ∀ p ∈ Γ, nm p.1 ≠ s) :
    Bridge.apart D S Γ r = true := by
  simp only [Bridge.apart, List.all_eq_true]
  intro st hst
  split
  · next s T hc =>
    obtain ⟨h1, h2⟩ := h st hst s T hc
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun g hg => by simp [h1 g hg], fun p hp => by simp [h2 p hp]⟩
  · rfl

/-- **What the rules of a certificate need to be accepted**: that its steps have an intended model, which levels of
their symbols give (`Inox.Rules.Coverage.intendedCheck_arranged_of_leveled`), that each derived clause is a conjunct
of a definition, that the symbols have names of their own, and that each fact is covered, on its own, by the clauses near it, by a
rule, or by what it follows from. -/
theorem rulesCheck_accepts [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (hr : r' ∈ choicesOf R r L)
    (ha : r'.assums = [])
    (hd : ∀ d ∈ r'.derived, derivedB (Std.HashSet.ofList (extend r'.base r'.fresh)) d = true)
    (hm : Inox.Rules.intendedCheckAny r' = true)
    (hn : ∀ st ∈ r'.fresh, ∀ s T, asConst (__eo_to_smt st.const) = some (s, T) →
      (∀ g ∈ sigsR r', nm g.name ≠ s) ∧
        ∀ p ∈ varsOf r'.tuples (fnVars r'.tuples r'.fns) (sigsR r') r'.query, nm p.1 ≠ s)
    (hf : let X := intendedX R r' L ++ (silentX r' ++ predX r' (predTot R r' L [])) ++ predAsmX r' ++ lamFailX R r' L
      ∀ t ∈ r'.facts, (nearOf r' X).follows (__eo_to_smt t) = true ∨
        coveredITExt r' (L.refinements R) L.fnT.isEmpty (intendedX R r' L) (lamTab R r' L) t (teOf R r' L) = true ∨
        ∀ c : Thunk Refute.RCache, follows r' true c t = true) :
    rulesCheck R r' L = true := by
  simp only [rulesCheck, closedCheck_of_derived ha hd, hm, apart_of_names hn, cxsOk_choicesOf hr, Bool.true_and]
  exact Inox.Rules.Coverage.coverAll_of_all hf

/-- **What an input and its steps need to be accepted**: one choice of the meanings of the targets whose rules are
accepted (`rulesCheck_accepts`) and whose link is. -/
theorem linkedAt_arm_accepts [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (hr : r' ∈ choicesOf R r L)
    (h1 : rulesCheck R r' L = true) (h2 : linkedCheck R r' L = true) :
    ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
      r'.guards.all (L.guardSyms R r').contains) = true :=
  List.any_eq_true.mpr ⟨r', hr, by simp only [h1, h2, Bool.true_and, List.all_eq_true]; exact guards_choicesOf hr⟩

end Inox.Certify
