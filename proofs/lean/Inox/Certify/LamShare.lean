/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamApps
import all Inox.FEval
import all Inox.Rules.LamCheck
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
# The lambdas that facts compare with those of the query, each read once

`lamsOf` are the equalities of the lambdas that the clauses of a fact create with those that the query names. It
compares each of the former with all of the latter, for each fact: `lamsShared` reads the lambdas of the
query once for all facts (`SharedLams`), with the same result (`lamsShared_eq`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The calls `J` of the query, and those of the definitions of its steps. -/
def callsPut (r : TermSteps) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  J ++ putDefCalls (tupCtors (dataOf r)) (freshDefs r) J

/-- The equalities of the lambdas that the clauses `C` create with those of the query (`lamEqOf`), with the
clauses that the calls `J`, which have values, don't fail (`calledClauses`), as those of equal lambdas
don't either. -/
def lamsOf (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) :
    List SmtTerm :=
  let ns := lamNamesIn R r L C
  let E := lamEqOf R r L C ++ (etaClauses R r L ns ++ capClauses R r L
    (J ++ putDefCalls (tupCtors (dataOf r)) (freshDefs r) J) ns (ns ++ lamNames R r L))
  if E.isEmpty then [] else calledClauses (dataOf r) (failPairsOf (sigsR r) L.nf) J ++ E

/-- A lambda that the query or a fact names, with what the comparisons read of it (`readName`), and the lambdas
that it is where it captures the values of calls (`capRefs`), with the bodies that these compare. -/
structure SharedLam where
  name : LamName LamRef
  read : ReadName
  caps : Thunk (List (Bool × List SmtTerm × LamSrc × Thunk (List Expr)))

/-- What the facts read of the lambdas of the query: these, their codes, the terms that they capture, and those
that the link accepts. -/
structure SharedLams where
  names : List SharedLam
  codes : List SmtTerm
  terms : List (Ty × SmtTerm × List (SmtTerm × SmtTerm))
  srcs : List NamedSrc

/-- The lambda `n`, read once, where the calls `calls` have values. -/
def sharedLam (R : InputRead) (r : TermSteps) (L : Link) (Ns : List NamedSrc) (calls : List SmtTerm)
    (n : LamName LamRef) : SharedLam :=
  ⟨n, readName R r L n.ref, .mk fun _ => (capRefs R r L Ns calls n.ref).map fun q =>
    (q.1, q.2.1, q.2.2, (q.2.2.read R L).bodies)⟩

/-- The lambdas of the query, each read once. -/
def sharedLams (R : InputRead) (r : TermSteps) (L : Link) (calls : List SmtTerm) : SharedLams :=
  let ns := lamNames R r L
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let D := dataOf r
  let Ns := namedSrcs R r L
  ⟨ns.map (sharedLam R r L Ns calls), ns.map (·.code), ns.flatMap fun n => n.ref.capTerms L D Γ, Ns⟩

/-- The equalities of the lambda `n1` with `n2`, and of `n2` with `n1`, that `lamEqOf` has. -/
def sharedEqs (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc) (n1 n2 : SharedLam) : List SmtTerm :=
  if n1.name.code = n2.name.code then [] else
    (((namePairsS R L D Ns n1.read n2.read).map (Inox.Rules.lamEqClause n1.name n2.name)).filter
      fun c => decide (__smtx_typeof c = .Bool)) ++
    (((namePairsS R L D Ns n2.read n1.read).map (Inox.Rules.lamEqClause n2.name n1.name)).filter
      fun c => decide (__smtx_typeof c = .Bool))

/-- `capClauses` of lambdas that are read once. -/
def sharedCaps (R : InputRead) (L : Link) (D : List Data) (J : List (SmtTerm × SmtTerm)) (l1 l2 : List SharedLam) :
    List SmtTerm :=
  let imp (gs : List SmtTerm) (c : SmtTerm) := impAll (gs.filter (· ≠ .Boolean true)) c
  ((l1.flatMap fun n => n.caps.get.flatMap fun (cap, ts, s, _) => if !cap then [] else
      (s.etas R L).flatMap fun t => (callGuards J ts).map fun gs => imp (n.name.guard :: gs) (.eq n.name.code t)) ++
    l1.flatMap fun n1 => l2.flatMap fun n2 => if n1.name.code = n2.name.code then [] else
      n1.caps.get.flatMap fun (cap1, ts1, s1, b1) => n2.caps.get.flatMap fun (cap2, ts2, s2, b2) =>
        if !cap1 && !cap2 then [] else
        (srcPairsB R L D s1 s2 b1 b2).flatMap fun ps =>
          (callGuards J (ts1 ++ ts2)).flatMap fun gs =>
            let gs := n1.name.guard :: n2.name.guard :: gs ++ (ps.filter fun t => t.1 ≠ t.2).map fun t => .eq t.1 t.2
            [imp gs (.eq n1.name.code n2.name.code), imp gs (.eq n2.name.code n1.name.code)]).eraseDups.filter
    fun c => decide (__smtx_typeof c = .Bool)

/-- `lamsOf`, where `T` are the lambdas of the query and `J'` the calls `J` with those of the steps (`callsPut`). -/
def lamsShared (R : InputRead) (r : TermSteps) (L : Link) (J J' : List (SmtTerm × SmtTerm)) (T : SharedLams)
    (C : List SmtTerm) : List SmtTerm :=
  let D := dataOf r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let ns := ((C.flatMap appTerms).uniqT.filter (!T.codes.contains ·)).flatMap
    (callNames R L D (sigsR r) Γ (freshDefs r) (tupCtors D) T.terms)
  if ns.isEmpty then [] else
  let l := ns.map (sharedLam R r L T.srcs (J'.map Prod.snd))
  let E := (l.flatMap fun n1 => T.names.flatMap (sharedEqs R L D T.srcs n1)) ++
    (etaClauses R r L ns ++ sharedCaps R L D J' l (l ++ T.names))
  if E.isEmpty then [] else calledClauses D (failPairsOf (sigsR r) L.nf) J ++ E

theorem sharedEqs_eq (R : InputRead) (r : TermSteps) (L : Link) (Ns : List NamedSrc) (calls : List SmtTerm)
    (n1 n2 : LamName LamRef) :
    sharedEqs R L (dataOf r) Ns (sharedLam R r L Ns calls n1) (sharedLam R r L Ns calls n2) =
      Inox.Rules.lamEqClauses [n1, n2] (namePairsWith R r L Ns) := by
  unfold sharedEqs Inox.Rules.lamEqClauses sharedLam
  simp only [namePairsS_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, ite_true, List.nil_append]
  by_cases h : n1.code = n2.code
  · simp only [h, ite_true, List.append_nil]
  · have h' : ¬ n2.code = n1.code := fun h' => h h'.symm
    simp only [h, h', ite_false]

theorem sharedCaps_eq (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (ns1 ns2 : List (LamName LamRef)) :
    sharedCaps R L (dataOf r) J (ns1.map (sharedLam R r L (namedSrcs R r L) (J.map Prod.snd)))
      (ns2.map (sharedLam R r L (namedSrcs R r L) (J.map Prod.snd))) = capClauses R r L J ns1 ns2 := by
  unfold sharedCaps capClauses sharedLam
  simp only [List.flatMap_map, Thunk.get, srcPairsB_eq]

theorem lamsShared_eq (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    lamsShared R r L J (callsPut r J) (sharedLams R r L ((callsPut r J).map Prod.snd)) = lamsOf R r L J := by
  funext C
  have h : lamsShared R r L J (callsPut r J) (sharedLams R r L ((callsPut r J).map Prod.snd)) C =
      let ns := lamNamesIn R r L C
      let sh := sharedLam R r L (namedSrcs R r L) ((callsPut r J).map Prod.snd)
      if ns.isEmpty then [] else
      let E := ((ns.map sh).flatMap fun n1 => ((lamNames R r L).map sh).flatMap
          (sharedEqs R L (dataOf r) (namedSrcs R r L) n1)) ++
        (etaClauses R r L ns ++ sharedCaps R L (dataOf r) (callsPut r J) (ns.map sh) (ns.map sh ++ (lamNames R r L).map sh))
      if E.isEmpty then [] else calledClauses (dataOf r) (failPairsOf (sigsR r) L.nf) J ++ E := rfl
  rw [h]
  unfold lamsOf lamEqOf
  dsimp only
  split
  · next h =>
    rw [List.isEmpty_iff.mp h]
    rfl
  · simp only [← List.map_append, sharedCaps_eq, List.flatMap_map, sharedEqs_eq]
    rfl

/-- What the lambdas of the query that variables among `ks` name capture. -/
def capsOf (R : InputRead) (r : TermSteps) (L : Link) (ks : List SmtTerm) : List SmtTerm :=
  (((lamNames R r L).filter fun n => (n.ref matches .var _) && ks.contains n.code).flatMap fun n =>
    (n.ref.capTerms L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).map (·.2.1)).uniqT

/-- The lambdas of the query that it names by variables, with the terms that they capture, for `capsOf`. -/
def capsTab (R : InputRead) (r : TermSteps) (L : Link) : List (SmtTerm × List SmtTerm) :=
  let D := dataOf r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  ((lamNames R r L).filter fun n => n.ref matches .var _).map fun n => (n.code, (n.ref.capTerms L D Γ).map (·.2.1))

theorem capsOf_eq (R : InputRead) (r : TermSteps) (L : Link) (ks : List SmtTerm) :
    (((capsTab R r L).filter fun n => ks.contains n.1).flatMap (·.2)).uniqT = capsOf R r L ks := by
  unfold capsTab capsOf
  simp only [List.filter_map, List.filter_filter, List.flatMap_map]
  congr 3
  funext n
  exact Bool.and_comm _ _

end Inox.Certify
