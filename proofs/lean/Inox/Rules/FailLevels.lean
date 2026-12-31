/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.NormSound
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
# The failures that can't occur, one level at a time

A symbol of a failure is defined by the failures of the parts of a body, which other definitions give by
those of the bodies that these call, as deep as the solver unfolded the functions. That such a symbol is false,
which a fact of the rule `Unreachable` says, needs the clauses of all these levels at once. `failLevels` finds
the symbols that are false from the innermost ones outwards, each from the clauses about the parts of its own
definition and the symbols that are false already, so that no search goes through more than one level.

Nothing here depends on what the symbols mean: where the clauses hold, so does what these add to them
(`failLevels_hold`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

/-- The Boolean constants of the propositional term `t`. -/
def boolSyms : SmtTerm → List SmtTerm → List SmtTerm
  | .and a b, acc | .or a b, acc | .imp a b, acc | .eq a b, acc => boolSyms a (boolSyms b acc)
  | .not a, acc => boolSyms a acc
  | t@(.UConst _ .Bool), acc => t :: acc
  | _, acc => acc

/-- The literals of the clause `t`. -/
def clauseLits : SmtTerm → List SmtTerm → List SmtTerm
  | .or a b, acc => clauseLits a (clauseLits b acc)
  | .imp a b, acc => .not a :: clauseLits b acc
  | .Boolean false, acc => acc
  | t, acc => t :: acc

/-- Whether `t` is an application. -/
def isApp : SmtTerm → Bool
  | .Apply _ _ => true
  | _ => false

/-- The definitions that the clauses `E` are, of constants. -/
def symDefs (E : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  E.filterMap fun
    | .eq c@(.UConst _ _) d => some (c, d)
    | _ => none

/-- A definition of the Boolean constant `sym` as `rhs`, which the clause `clause` gives, under the guard
`guard` where it has one. -/
structure GuardedDef where
  clause : SmtTerm
  guard : Option SmtTerm
  sym : SmtTerm
  rhs : SmtTerm

/-- The definitions that the clauses `E` are, of Boolean constants, also those under a guard. -/
def boolSymDefs (E : List SmtTerm) : List GuardedDef :=
  E.filterMap fun
    | t@(.eq c@(.UConst _ .Bool) d) => some ⟨t, none, c, d⟩
    | t@(.imp g (.eq c@(.UConst _ .Bool) d)) => some ⟨t, some g, c, d⟩
    | _ => none

/-- That the symbol of the definition `d` is false, where its guard holds. -/
def GuardedDef.off (d : GuardedDef) : SmtTerm :=
  match d.guard with
  | some g => .imp g (.not d.sym)
  | none => .not d.sym

/-- Whether `t` is a constant. -/
def isConst : SmtTerm → Bool
  | .UConst _ _ => true
  | _ => false

/-- The definitions `ds` of codes: applications to constants, or constants, as those of lambdas that capture
nothing are. -/
def codeBinds (ds : List (SmtTerm × SmtTerm)) : List (native_String × SmtType × SmtTerm) :=
  (bindsOf ds).filter fun e => isConst e.2.2 || isApp e.2.2 && (smtArgs e.2.2).all isConst

/-- The terms by which `failLevels` looks the clause `t` up: the symbol that it defines as an application, the symbol
that it starts others from, that it says an expression has a value under, or that it says is false, and the
applications that don't fail by a clause of few literals. -/
def clauseKeys (t : SmtTerm) : List SmtTerm :=
  (match t with
    | .eq c@(.UConst _ .Bool) d => if isApp d then [c] else []
    | .imp a (.UConst _ _) => [a]
    | .imp g@(.UConst _ _) (.not _) => [g]
    | .not c@(.UConst _ _) => [c]
    | _ => []) ++
  let ls := clauseLits t []
  if ls.length > 3 then [] else ls.filterMap fun
    | .not h => if isApp h then some h else none
    | _ => none

/-- The conjuncts of `t`. -/
def conjParts : SmtTerm → List SmtTerm → List SmtTerm
  | .and a b, acc => conjParts a (conjParts b acc)
  | t, acc => t :: acc

/-- The symbols that the definitions of the symbols `cs` by `ds` go through, by `parts`, with those of `seen`, `n`
levels deep. -/
def symsBelow (ds : List (SmtTerm × SmtTerm)) (parts : SmtTerm → List SmtTerm) :
    Nat → List SmtTerm → List SmtTerm → List SmtTerm
  | 0, _, seen => seen
  | n + 1, cs, seen =>
    let next := ((ds.filter fun d => cs.contains d.1).flatMap fun d => parts d.2).eraseDups.filter
      fun c => !seen.contains c
    if next.isEmpty then seen else symsBelow ds parts n next (next ++ seen)

/-- What `failStep` reads of the clauses: the definitions of symbols by applications (`apps`) and by conjunctions,
the paths (`paths`), the clauses by their keys (`clauseKeys`), and the codes. -/
structure FailTab where
  apps : List (SmtTerm × SmtTerm)
  paths : List (SmtTerm × SmtTerm)
  keyed : List (SmtTerm × SmtTerm)
  codes : List (native_String × SmtType × SmtTerm)

/-- The symbols that are false, each with the clause that says so, with that of the definition `d` if it is: it
follows from its definition, those of the paths that it is on, the clauses of the table `T` about its parts
(`clauseKeys`), and what `N` says of these, with the codes in place. -/
def failStep (T : FailTab) (N : List (SmtTerm × SmtTerm)) (d : GuardedDef) : List (SmtTerm × SmtTerm) :=
  let us := boolSyms d.rhs (d.guard.toList.flatMap (boolSyms · []))
  let up := symsBelow T.paths (conjParts · []) 16 us us
  let ks := up ++ (T.apps.filter fun q => us.contains q.1).map Prod.snd
  let C := d.clause :: (((T.paths.filter fun q => up.contains q.1).map fun q => .eq q.1 q.2) ++
    ((T.keyed.filter fun q => ks.contains q.1).map Prod.snd ++ (N.filter fun q => us.contains q.1).map Prod.snd))
  if entailedBy [] (C.map (normT T.codes 4)) [] d.off then (d.sym, d.off) :: N else N

/-- The symbols that the fact `t` says are false, or the same as others. -/
def failRoots : SmtTerm → List SmtTerm
  | .imp _ (.not c) | .not c => [c]
  | .imp _ (.eq c@(.UConst _ .Bool) d@(.UConst _ .Bool)) => [c, d]
  | _ => []

/-- That the symbols that the facts `Fs` say are false or the same as others are false, and those that their
definitions go through, where this follows one level at a time from the clauses `E` and `X`, where `E` has the
definitions, those of a symbol after those of its parts. -/
def failLevels (Fs E X : List SmtTerm) : List SmtTerm :=
  let ds := boolSymDefs E
  let roots := (Fs.flatMap failRoots).eraseDups.filter fun c => ds.any (·.sym == c)
  if roots.isEmpty then [] else
  let cs := symsBelow (ds.map fun d => (d.sym, d.rhs)) (boolSyms · []) ds.length roots roots
  let es := symDefs E
  let T : FailTab := {
    apps := es.filter fun q => isApp q.2
    paths := es.filter fun q => match q.2 with
      | .and _ _ => true
      | _ => false
    keyed := (E ++ X).flatMap fun t => (clauseKeys t).map (·, t)
    codes := codeBinds es }
  ((ds.filter fun d => cs.contains d.sym).foldl (failStep T) []).map Prod.snd

theorem mem_symDefs {E : List SmtTerm} {d : SmtTerm × SmtTerm} (h : d ∈ symDefs E) :
    (.eq d.1 d.2 : SmtTerm) ∈ E := by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h; exact he
  · cases h

/-- The codes of definitions that hold have the values of their definitions. -/
theorem codeBinds_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {E : List SmtTerm}
    (hE : ∀ c ∈ E, __smtx_model_eval M c = .Boolean true) :
    ∀ e ∈ codeBinds (symDefs E), (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  -- the terms have no function values
  let _ : FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  intro e he
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter he)
  split at he
  · next s T hs =>
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h := hE _ (mem_symDefs hd)
      rw [hs] at h
      exact ⟨⟨hc.1.1.1, hc.1.2⟩, eval_eq_true_eq h (ne_regLan_of_valueSortB hty hw hc.2)⟩
    · cases he
  · cases he

theorem mem_boolSymDefs {E : List SmtTerm} {d : GuardedDef} (h : d ∈ boolSymDefs E) : d.clause ∈ E := by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h; exact he
  · cases h; exact he
  · cases h

/-- What a table of clauses that hold says holds. -/
structure FailTab.Holds (T : FailTab) (M : SmtModel) : Prop where
  paths : ∀ q ∈ T.paths, __smtx_model_eval M (.eq q.1 q.2) = .Boolean true
  keyed : ∀ q ∈ T.keyed, __smtx_model_eval M q.2 = .Boolean true
  codes : ∀ e ∈ T.codes, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
    M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2

theorem failStep_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {T : FailTab} (hT : T.Holds M)
    {N : List (SmtTerm × SmtTerm)} (hN : ∀ q ∈ N, __smtx_model_eval M q.2 = .Boolean true) {d : GuardedDef}
    (hd : __smtx_model_eval M d.clause = .Boolean true) :
    ∀ q ∈ failStep T N d, __smtx_model_eval M q.2 = .Boolean true := by
  let _ : FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  intro q hq
  unfold failStep at hq
  dsimp only at hq
  split at hq
  · next h =>
    rcases List.mem_cons.mp hq with rfl | hq
    · refine entailedBy_sound hty (fun _ h => absurd h List.not_mem_nil) hw ?_
        (fun _ h => absurd h List.not_mem_nil) h
      intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      rw [eval_normT hT.codes]
      clear hc
      rcases List.mem_cons.mp hc' with h | hc
      · rw [h]; exact hd
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        exact hT.paths q (List.mem_of_mem_filter hq)
      rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      · exact hT.keyed q (List.mem_of_mem_filter hq)
      · exact hN q (List.mem_of_mem_filter hq)
    · exact hN q hq
  · exact hN q hq

/-- The clauses of `failLevels` hold where those that it reads do. -/
theorem failLevels_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {Fs E X : List SmtTerm}
    (hE : ∀ c ∈ E, __smtx_model_eval M c = .Boolean true)
    (hX : ∀ c ∈ X, __smtx_model_eval M c = .Boolean true) :
    ∀ c ∈ failLevels Fs E X, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold failLevels at hc
  dsimp only at hc
  split at hc
  · cases hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  revert q hq
  generalize hT : FailTab.mk _ _ _ _ = T
  have hT : T.Holds M := by
    subst hT
    refine ⟨fun q hq => hE _ (mem_symDefs (List.mem_of_mem_filter hq)), fun q hq => ?_,
      codeBinds_sound hty hw hE⟩
    obtain ⟨t, ht, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact (List.mem_append.mp ht).elim (hE t) (hX t)
  have key : ∀ (ds : List GuardedDef) (N : List (SmtTerm × SmtTerm)), (∀ d ∈ ds, d ∈ boolSymDefs E) →
      (∀ q ∈ N, __smtx_model_eval M q.2 = .Boolean true) →
      ∀ q ∈ ds.foldl (failStep T) N, __smtx_model_eval M q.2 = .Boolean true := by
    intro ds
    induction ds with
    | nil => exact fun _ _ hN => hN
    | cons d ds ih =>
      intro N hds hN
      have hd := hE _ (mem_boolSymDefs (hds d List.mem_cons_self))
      rw [List.foldl_cons]
      exact ih (failStep T N d) (fun d' h => hds d' (List.mem_cons_of_mem _ h)) (failStep_hold hty hw hT hN hd)
  exact fun q hq _ => key _ _ (fun _ h => List.mem_of_mem_filter h) (fun _ h => absurd h List.not_mem_nil) q hq

end Inox.Rules
