/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.OneObject
public import Inox.Rules.FailLevels
public import Inox.Uniq
public import Inox.Rules.Coverage.Units
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The facts that follow from the clauses about their own constants

A large certificate has thousands of clauses, and a search for a contradiction reads all of them for each
fact. Most facts need only a few: the definitions of the constants that they name, those of the constants that these
name in turn, and what the other clauses say of the applications there. `NearTab` finds these clauses in
tables, and `NearTab.follows` looks for the fact in them alone. The tables hold the places of the
clauses, so that whatever they give is a clause (`NearTab.mem_at`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Bridge
open Inox.Extend

/-- The constants and the applications that the propositional term `t` compares or connects. -/
def nearAtoms : SmtTerm → List SmtTerm → List SmtTerm
  | .and a b, acc | .or a b, acc | .imp a b, acc | .eq a b, acc => nearAtoms a (nearAtoms b acc)
  | .ite a b c, acc => nearAtoms a (nearAtoms b (nearAtoms c acc))
  | .not a, acc => nearAtoms a acc
  | t@(.UConst _ _), acc | t@(.Apply _ _), acc => t :: acc
  | _, acc => acc

/-- The applications that are false where the term `t` of a failure is: its disjuncts, and those of the branches of
its conditionals. -/
def failApps : SmtTerm → List SmtTerm → List SmtTerm
  | .or a b, acc | .ite _ a b, acc => failApps a (failApps b acc)
  | t@(.Apply _ _), acc => t :: acc
  | _, acc => acc

/-- The applications that the clause `t` says don't fail, where one of its literals is that an expression has a
value. -/
def notFailApps (t : SmtTerm) : List SmtTerm :=
  (clauseLits t []).flatMap fun
    | .not φ@(.or _ _) | .not φ@(.ite _ _ _) => failApps φ []
    | _ => []

/-- The places of clauses by terms. -/
abbrev PlaceMap := Std.HashMap SmtTerm (List Nat)

/-- The table `m` with the place `i` at each of the terms `ts`. -/
def PlaceMap.add (m : PlaceMap) (ts : List SmtTerm) (i : Nat) : PlaceMap :=
  ts.foldl (fun m t => m.insert t (i :: m.getD t [])) m

/-- Clauses, with the places of those that define each constant, those about each application, those that name each
constant without defining one, and each of them. -/
structure NearTab where
  clauses : Array SmtTerm := #[]
  defs : PlaceMap := ∅
  apps : PlaceMap := ∅
  named : PlaceMap := ∅
  place : PlaceMap := ∅

/-- The table with the clause `t`. -/
def NearTab.add (T : NearTab) (t : SmtTerm) : NearTab :=
  let i := T.clauses.size
  let T := { T with clauses := T.clauses.push t, place := T.place.add [t] i }
  match t with
  | .eq c@(.UConst _ _) d | .imp _ (.eq c@(.UConst _ _) d) =>
    { T with defs := T.defs.add [c] i, apps := T.apps.add ([d].filter isApp) i }
  | .imp _ (.eq a b) => { T with apps := T.apps.add ([a, b].filter isApp) i }
  | _ =>
    let as := (nearAtoms t []).uniqT
    { T with
      apps := T.apps.add (((clauseKeys t).filter isApp ++ (clauseLits t []).flatMap fun
        | .eq a b => [a, b].filter isApp
        | _ => []) ++ notFailApps t).uniqT i
      named := T.named.add (as.filter fun a => !isApp a) i }

/-- The table of the clauses `C`. -/
def nearTab (C : List SmtTerm) : NearTab := (oneObject C).foldl NearTab.add {}

/-- The clauses at the places `is`. -/
def NearTab.at (T : NearTab) (is : List Nat) : List SmtTerm := is.filterMap (T.clauses[·]?)

/-- The places of the definitions of the constants of `cs` and of those that these name, `n` levels deep, after
`is`, and the constants and applications that they name, after `seen`. -/
def NearTab.below (T : NearTab) : Nat → List SmtTerm → Std.HashSet SmtTerm → List SmtTerm → List Nat →
    Std.HashSet SmtTerm × List SmtTerm × List Nat
  | 0, _, s, seen, is => (s, seen, is)
  | n + 1, cs, s, seen, is =>
    let new := cs.flatMap (T.defs.getD · [])
    let next := ((T.at new).foldl (fun acc t => nearAtoms t acc) []).uniqT.filter fun a => !s.contains a
    if next.isEmpty then (s, seen, new ++ is)
    else T.below n next (next.foldl (·.insert ·) s) (next ++ seen) (new ++ is)

/-- The clauses near the fact `t`: the definitions of its constants, all the way down, the clauses about the
applications of these, the definitions of the arguments of these, those that name nothing but these
constants and applications, and the assumptions of all of them that are clauses. -/
def NearTab.near (T : NearTab) (t : SmtTerm) : List SmtTerm :=
  let as := (nearAtoms t []).uniqT
  let (s, seen, is) := T.below 24 as (Std.HashSet.ofList as) as []
  let js := (seen.filter isApp).flatMap (T.apps.getD · [])
  let ks := ((seen.filter fun a => !isApp a).flatMap (T.named.getD · [])).filter fun i =>
    (T.at [i]).all fun c => (nearAtoms c []).all fun a => s.contains a
  let ds := (seen.flatMap smtArgs).uniqT.flatMap (T.defs.getD · [])
  let gs := (((T.at (is ++ js)).flatMap fun c => (clauseLits c []).flatMap fun
    | .not g => conjParts g []
    | _ => []).uniqT).flatMap (T.place.getD · [])
  T.at (is ++ (js ++ (ks ++ (ds ++ gs)))).eraseDups

/-- The clauses of the table that the fact `t` or one of its literals is. -/
def NearTab.same (T : NearTab) (t : SmtTerm) : List SmtTerm :=
  T.at ((t :: clauseLits t []).flatMap fun u => (T.place.getD u []).take 1)

/-- The conclusion of the clause `t`. -/
def conclusion : SmtTerm → SmtTerm
  | .imp _ t => conclusion t
  | t => t

/-- The definitions of the constants of the conclusion of the fact `t`, all the way down: guards can have the
definitions of most of the certificate below them. -/
def NearTab.belowConclusion (T : NearTab) (t : SmtTerm) : List SmtTerm :=
  let as := (nearAtoms (conclusion t) []).uniqT
  T.at (T.below 24 as (Std.HashSet.ofList as) as []).2.2.eraseDups

/-- Whether the fact `t` follows from a clause that it or one of its literals is, or from the clauses near it, or
from the definitions below its conclusion, where these are not many, by the entailment or, where it fails, by unit
propagation alone (`Coverage.unitFact`). -/
def NearTab.follows (T : NearTab) (t : SmtTerm) : Bool :=
  let S := T.same t
  ((!S.isEmpty && entailedBy [] S [] t) ||
    [T.near t, T.belowConclusion t].any fun C => decide (C.length ≤ 400) && entailedBy [] C [] t) ||
    [T.near t, T.belowConclusion t].any fun C => decide (C.length ≤ 400) && Coverage.unitFact C t

theorem NearTab.mem_add {T : NearTab} {t c : SmtTerm} (h : c ∈ (T.add t).clauses) : c ∈ T.clauses ∨ c = t := by
  have : (T.add t).clauses = T.clauses.push t := by
    unfold NearTab.add
    dsimp only
    split <;> rfl
  rw [this] at h
  exact Array.mem_push.mp h

theorem mem_nearTab {C : List SmtTerm} {c : SmtTerm} (h : c ∈ (nearTab C).clauses) : c ∈ C := by
  have key : ∀ (C : List SmtTerm) (T : NearTab), c ∈ (C.foldl NearTab.add T).clauses → c ∈ T.clauses ∨ c ∈ C := by
    intro C
    induction C with
    | nil => exact fun _ h => .inl h
    | cons t C ih =>
      intro T h
      rcases ih _ h with h | h
      · exact (NearTab.mem_add h).imp_right fun h => by rw [h]; exact List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h)
  exact (key C {} (by rwa [nearTab, oneObject_eq] at h)).elim (fun h => by simp at h) id

/-- The clauses at some places are ones of the table. -/
theorem NearTab.mem_at {T : NearTab} {is : List Nat} {c : SmtTerm} (h : c ∈ T.at is) : c ∈ T.clauses := by
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp h
  exact Array.mem_of_getElem? h

/-- A fact that follows from the clauses near it holds where the clauses of the table do. -/
theorem NearTab.follows_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = .Boolean true) {t : SmtTerm}
    (h : (nearTab C).follows t = true) : __smtx_model_eval M t = .Boolean true := by
  simp only [NearTab.follows, Bool.or_eq_true, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.false_eq_true,
    or_false] at h
  have key : ∀ is, entailedBy [] ((nearTab C).at is) [] t = true → __smtx_model_eval M t = .Boolean true :=
    fun is h => entailedBy_sound hty (fun _ h => absurd h List.not_mem_nil) hw
      (fun c hc => hC c (mem_nearTab (NearTab.mem_at hc))) (fun _ h => absurd h List.not_mem_nil) h
  have ukey : ∀ is, Coverage.unitFact ((nearTab C).at is) t = true → __smtx_model_eval M t = .Boolean true :=
    fun is h => Coverage.unitFact_sound hty hw (fun c hc => hC c (mem_nearTab (NearTab.mem_at hc))) h
  exact h.elim (fun h => h.elim (fun h => key _ h.2) fun h => h.elim (fun h => key _ h.2) fun h => key _ h.2)
    fun h => h.elim (fun h => ukey _ h.2) fun h => ukey _ h.2

end Inox.Rules
