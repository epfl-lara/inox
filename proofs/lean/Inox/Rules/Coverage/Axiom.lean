/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Holds
public import Inox.Sources.Axiom
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Instances of axioms (`axiomB` and `queryIT`)

An `Instance` rule of kind `axiom` is accepted by `Inox.Rules.coveredITX` either via
`Inox.Sources.axiomB` (for a counterexample quantifier in `skolemsJ r`, either from the query
`r.skolems` or from a body skolem step in `bodySkolems r`) or via `Inox.Rules.queryIT` (for a
quantifier of the query `Inox.Instantiate.quantifiers r.query`, via `instQuery`, `orFailQuery`,
`substitutedE ++ foldedE`, or `assumedQuery`).

This module proves:

* `mem_skolemsJ_of_query`, `mem_skolemsJ_of_body_defineGuarded`, and
  `mem_skolemsJ_of_body_define`;
* `axiomB_of_skolem`, `axiomB_of_skolem_query`, `axiomB_of_skolem_body_defineGuarded`,
  `axiomB_of_skolem_body_define`, `axiomB_of_skolem_true`, `axiomB_of_skolem_congEq`,
  `coveredITX_of_axiomB`, and `coveredITX_axiom`;
* `instanceOfW_of_instanceOf` and `instanceOfW_of_imp`;
* `coveredITX_of_queryIT`, `queryIT_of_instQuery`, `queryIT_of_orFailQuery`,
  `queryIT_of_substitutedE`, `queryIT_of_foldedE`, `queryIT_of_assumedQuery`,
  `instQuery_of_plain`, `instQuery_of_ground`, `instQuery_of_var`, and the corresponding
  `coveredITX_query_*` corollaries.

What remains unproved is that Inox satisfies these instantiation, typing, and verification
premises for every axiom instance on arbitrary terms of the quantifier's types (in particular
quantifiers over reals or failing call-result instantiations).
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## Membership in `skolemsJ` -/

theorem mem_skolemsJ_of_query {r : TermSteps} {c k q ψ : Term}
    (h : (c, k, q, ψ) ∈ r.skolems) : (c, k, q, ψ) ∈ Inox.Justified.skolemsJ r :=
  List.mem_append_left _ h

theorem mem_skolemsJ_of_body_defineGuarded {r : TermSteps} {c k g q ψ rhs : Term}
    (hsk : Step.skolem k q ψ ∈ r.fresh)
    (hd : Step.defineGuarded c g rhs ∈ r.fresh)
    (hrhs : rhs = ψ ∨ rhs = Inox.Extend.mkImp (.Boolean true) ψ) :
    (c, k, q, ψ) ∈ Inox.Justified.skolemsJ r := by
  refine List.mem_append_right _ ?_
  unfold Inox.Justified.bodySkolems
  refine List.mem_flatMap.mpr ⟨Step.skolem k q ψ, hsk, ?_⟩
  refine List.mem_filterMap.mpr ⟨Step.defineGuarded c g rhs, hd, ?_⟩
  exact ite_eq_left hrhs

theorem mem_skolemsJ_of_body_define {r : TermSteps} {c k g q ψ rhs : Term}
    (hsk : Step.skolem k q ψ ∈ r.fresh)
    (hd : Step.define c (Inox.Extend.mkAnd g rhs) ∈ r.fresh)
    (hrhs : rhs = ψ ∨ rhs = Inox.Extend.mkImp (.Boolean true) ψ) :
    (c, k, q, ψ) ∈ Inox.Justified.skolemsJ r := by
  refine List.mem_append_right _ ?_
  unfold Inox.Justified.bodySkolems
  refine List.mem_flatMap.mpr ⟨Step.skolem k q ψ, hsk, ?_⟩
  refine List.mem_filterMap.mpr ⟨Step.define c (Inox.Extend.mkAnd g rhs), hd, ?_⟩
  exact ite_eq_left hrhs

/-! ## Acceptance by `axiomB` -/

/-- `axiomB` accepts `(=> e φ)` whenever `φ` is an instance of a quantifier `q` in `skolemsJ r`,
the 3-step substitution under `σ` stays binder-free, and `verify` accepts the substituted
implication `(=> e ψ)` under `r.baseLits`. -/
theorem axiomB_of_skolem {r : TermSteps} {σ : List (native_String × SmtType × SmtTerm)}
    {c k q ψ e φ : Term}
    (hmem : (c, k, q, ψ) ∈ Inox.Justified.skolemsJ r)
    (htb : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp e φ)) = .Bool)
    (hi : Inox.Instantiate.instanceOf q φ = true)
    (hb : Inox.Sources.substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = true)
    (hv : verify [] r.baseLits
      (Inox.Sources.substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ))) = true) :
    Inox.Sources.axiomB r σ (Inox.Extend.mkImp e φ) = true := by
  simp only [Inox.Sources.axiomB, Inox.Extend.mkImp, Bool.and_eq_true, List.any_eq_true]
  exact ⟨decide_eq_true htb, (c, k, q, ψ), hmem, ⟨hi, hb⟩, hv⟩

theorem axiomB_of_skolem_query {r : TermSteps} {σ : List (native_String × SmtType × SmtTerm)}
    {c k q ψ e φ : Term}
    (hmem : (c, k, q, ψ) ∈ r.skolems)
    (htb : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp e φ)) = .Bool)
    (hi : Inox.Instantiate.instanceOf q φ = true)
    (hb : Inox.Sources.substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = true)
    (hv : verify [] r.baseLits
      (Inox.Sources.substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ))) = true) :
    Inox.Sources.axiomB r σ (Inox.Extend.mkImp e φ) = true :=
  axiomB_of_skolem (mem_skolemsJ_of_query hmem) htb hi hb hv

theorem axiomB_of_skolem_body_defineGuarded {r : TermSteps}
    {σ : List (native_String × SmtType × SmtTerm)} {c k g q ψ rhs e φ : Term}
    (hsk : Step.skolem k q ψ ∈ r.fresh)
    (hd : Step.defineGuarded c g rhs ∈ r.fresh)
    (hrhs : rhs = ψ ∨ rhs = Inox.Extend.mkImp (.Boolean true) ψ)
    (htb : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp e φ)) = .Bool)
    (hi : Inox.Instantiate.instanceOf q φ = true)
    (hb : Inox.Sources.substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = true)
    (hv : verify [] r.baseLits
      (Inox.Sources.substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ))) = true) :
    Inox.Sources.axiomB r σ (Inox.Extend.mkImp e φ) = true :=
  axiomB_of_skolem (mem_skolemsJ_of_body_defineGuarded hsk hd hrhs) htb hi hb hv

theorem axiomB_of_skolem_body_define {r : TermSteps}
    {σ : List (native_String × SmtType × SmtTerm)} {c k g q ψ rhs e φ : Term}
    (hsk : Step.skolem k q ψ ∈ r.fresh)
    (hd : Step.define c (Inox.Extend.mkAnd g rhs) ∈ r.fresh)
    (hrhs : rhs = ψ ∨ rhs = Inox.Extend.mkImp (.Boolean true) ψ)
    (htb : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp e φ)) = .Bool)
    (hi : Inox.Instantiate.instanceOf q φ = true)
    (hb : Inox.Sources.substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = true)
    (hv : verify [] r.baseLits
      (Inox.Sources.substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ))) = true) :
    Inox.Sources.axiomB r σ (Inox.Extend.mkImp e φ) = true :=
  axiomB_of_skolem (mem_skolemsJ_of_body_define hsk hd hrhs) htb hi hb hv

/-- `axiomB` accepts `(=> e φ)` when the substituted implication has conclusion `true`. -/
theorem axiomB_of_skolem_true {r : TermSteps} {σ : List (native_String × SmtType × SmtTerm)}
    {c k q ψ e φ : Term} {e' : SmtTerm}
    (hmem : (c, k, q, ψ) ∈ Inox.Justified.skolemsJ r)
    (htb : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp e φ)) = .Bool)
    (hi : Inox.Instantiate.instanceOf q φ = true)
    (hb : Inox.Sources.substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = true)
    (hs : Inox.Sources.substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) =
      .imp e' (.Boolean true))
    (he' : __smtx_typeof e' = .Bool) :
    Inox.Sources.axiomB r σ (Inox.Extend.mkImp e φ) = true :=
  axiomB_of_skolem hmem htb hi hb (by rw [hs]; exact verify_imp_true [] r.baseLits he')

/-- `axiomB` accepts `(=> e φ)` when the substituted implication is an equality proved by
congruence under the literals extracted from its antecedent. -/
theorem axiomB_of_skolem_congEq {r : TermSteps} {σ : List (native_String × SmtType × SmtTerm)}
    {c k q ψ e φ : Term} {p x y : SmtTerm}
    (hmem : (c, k, q, ψ) ∈ Inox.Justified.skolemsJ r)
    (htb : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp e φ)) = .Bool)
    (hi : Inox.Instantiate.instanceOf q φ = true)
    (hb : Inox.Sources.substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = true)
    (hs : Inox.Sources.substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = .imp p (.eq x y))
    (hp : __smtx_typeof p = .Bool) (hxy : __smtx_typeof (.eq x y) = .Bool)
    (hnor : ∀ a b, p ≠ .or a b)
    (hcong : congB (withUnits (lits (red r.baseLits p) true ++ lits p true ++ r.baseLits)) x y =
      true) :
    Inox.Sources.axiomB r σ (Inox.Extend.mkImp e φ) = true :=
  axiomB_of_skolem hmem htb hi hb (by rw [hs]; exact verify_imp_congEq [] hp hxy hnor hcong)

theorem coveredITX_of_axiomB {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (h : Inox.Sources.axiomB r (Inox.Sources.axiomSubst r t) t = true) :
    Inox.Rules.coveredITX r Rf typed X t = true := by
  simp only [Inox.Rules.coveredITX, h, Bool.or_true, Bool.true_or]

theorem coveredITX_axiom {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c k q ψ e φ : Term}
    (hmem : (c, k, q, ψ) ∈ Inox.Justified.skolemsJ r)
    (htb : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp e φ)) = .Bool)
    (hi : Inox.Instantiate.instanceOf q φ = true)
    (hb : Inox.Sources.substIterB (Inox.Sources.axiomSubst r (Inox.Extend.mkImp e φ)) 3
      (.imp (__eo_to_smt e) (__eo_to_smt ψ)) = true)
    (hv : verify [] r.baseLits
      (Inox.Sources.substIter (Inox.Sources.axiomSubst r (Inox.Extend.mkImp e φ)) 3
        (.imp (__eo_to_smt e) (__eo_to_smt ψ))) = true) :
    Inox.Rules.coveredITX r Rf typed X (Inox.Extend.mkImp e φ) = true :=
  coveredITX_of_axiomB (axiomB_of_skolem hmem htb hi hb hv)

/-! ## Acceptance by `queryIT` -/

theorem instanceOfW_of_instanceOf {Q ψ : Term} (h : Inox.Instantiate.instanceOf Q ψ = true) :
    Inox.Bridge.instanceOfW Q ψ = true := by
  simp only [Inox.Bridge.instanceOfW, h, Bool.true_or]

theorem instanceOfW_of_imp {Q τ φ : Term}
    (hτ : __smtx_typeof (__eo_to_smt τ) = .Bool)
    (hφ : Inox.Instantiate.instanceOf Q φ = true) :
    Inox.Bridge.instanceOfW Q (Inox.Extend.mkImp τ φ) = true := by
  simp only [Inox.Bridge.instanceOfW, Inox.Extend.mkImp, Inox.Bridge.impOf, hτ, decide_true, hφ,
    Bool.and_self, Bool.or_true]

theorem coveredITX_of_queryIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term} (h : Inox.Rules.queryIT r Rf typed t = true) :
    Inox.Rules.coveredITX r Rf typed X t = true := by
  simp only [Inox.Rules.coveredITX, h, Bool.true_or, Bool.or_true]

theorem queryIT_of_instQuery {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {t : Term}
    (h : (Inox.Rules.pathsI r).instQuery (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (Inox.Bridge.queryEv r) (Inox.Instantiate.quantifiers r.query) Rf typed t = true) :
    Inox.Rules.queryIT r Rf typed t = true := by
  simp only [Inox.Rules.queryIT, h, Bool.true_or]

theorem queryIT_of_orFailQuery {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {t : Term}
    (h : (Inox.Rules.pathsI r).orFailQuery (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (Inox.Bridge.queryEv r) (Inox.Instantiate.quantifiers r.query)
      (((Inox.Bridge.funEqs r).filter fun e => e.unfolds).map fun e =>
        (Inox.Bridge.sigOf e, Inox.Bridge.bodyOf e))
      ((extend r.base r.fresh).map __eo_to_smt) t = true) :
    Inox.Rules.queryIT r Rf true t = true := by
  simp only [Inox.Rules.queryIT, h, Bool.true_and, Bool.or_true, Bool.true_or]

theorem queryIT_of_assumedQuery {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {t : Term}
    (h : (Inox.Rules.pathsI r).assumedQuery (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (Inox.Bridge.queryEv r) Rf.isEmpty (__eo_to_smt t) = true) :
    Inox.Rules.queryIT r Rf typed t = true := by
  simp only [Inox.Rules.queryIT, h, Bool.or_true]

theorem queryIT_of_substitutedE {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {t u : Term} {s : SmtTerm}
    (hmem : (t, s, u) ∈ Inox.Bridge.substitutedE r)
    (hsu : __eo_to_smt u = s)
    (hu : (Inox.Rules.pathsI r).instQuery (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (Inox.Bridge.queryEv r) (Inox.Instantiate.quantifiers r.query) Rf typed u = true) :
    Inox.Rules.queryIT r Rf typed t = true := by
  unfold Inox.Rules.queryIT
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  exact .inl (.inr ⟨(t, s, u), ⟨List.mem_append_left _ hmem, hsu, .inl hu⟩, rfl⟩)

theorem queryIT_of_foldedE {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {t u : Term} {s : SmtTerm}
    (hmem : (t, s, u) ∈ Inox.Bridge.foldedE r)
    (hsu : __eo_to_smt u = s)
    (hu : (Inox.Rules.pathsI r).instQuery (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (Inox.Bridge.queryEv r) (Inox.Instantiate.quantifiers r.query) Rf typed u = true) :
    Inox.Rules.queryIT r Rf typed t = true := by
  unfold Inox.Rules.queryIT
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  exact .inl (.inr ⟨(t, s, u), ⟨List.mem_append_right _ hmem, hsu, .inl hu⟩, rfl⟩)

/-- `queryIT` accepts an unrefined query quantifier instance `(=> g ψ)` via `instanceOfW` when
the quantifier has no real binders (`qNoReal`). -/
theorem queryIT_of_plain {r : TermSteps} {typed : Bool} {g ψ Q : Term} {q : Inox.Semantics.Expr}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hQ : Q ∈ Inox.Instantiate.quantifiers r.query)
    (hnr : Inox.Bridge.qNoReal (__eo_to_smt Q) = true)
    (hi : Inox.Bridge.instanceOfW Q ψ = true)
    (hq : q ∈ Inox.Bridge.queryEv r)
    (ha : Inox.Bridge.assumesW (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (fun t => t) ((Inox.Rules.pathsI r).under (__eo_to_smt g)) (__eo_to_smt Q) q = true)
    (hs : Inox.Bridge.qSafeB (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      q (__eo_to_smt Q) = true) :
    Inox.Rules.queryIT r [] typed (Inox.Extend.mkImp g ψ) = true := by
  refine queryIT_of_instQuery ?_
  simp only [Inox.Bridge.Paths.instQuery, Inox.Extend.mkImp, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.isEmpty_nil, Bool.true_and, Bool.or_eq_true]
  exact ⟨⟨hg, hψ⟩, Q, hQ, .inl (.inl ⟨hnr, hi⟩), q, hq, ha, hs⟩

/-- `queryIT` accepts a query quantifier instance `(=> g ψ)` at a ground term (`groundInstW`)
for any refinements `Rf` and `typed`. -/
theorem queryIT_of_ground {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {g ψ Q : Term} {q : Inox.Semantics.Expr}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hQ : Q ∈ Inox.Instantiate.quantifiers r.query)
    (hi : Inox.Bridge.groundInstW (Inox.Bridge.dataOf r) Rf Q ψ = true)
    (hq : q ∈ Inox.Bridge.queryEv r)
    (ha : Inox.Bridge.assumesW (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (fun t => t) ((Inox.Rules.pathsI r).under (__eo_to_smt g)) (__eo_to_smt Q) q = true)
    (hs : Inox.Bridge.qSafeB (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      q (__eo_to_smt Q) = true) :
    Inox.Rules.queryIT r Rf typed (Inox.Extend.mkImp g ψ) = true := by
  refine queryIT_of_instQuery ?_
  simp only [Inox.Bridge.Paths.instQuery, Inox.Extend.mkImp, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true]
  exact ⟨⟨hg, hψ⟩, Q, hQ, .inl (.inr hi), q, hq, ha, hs⟩

/-- `queryIT` accepts a query quantifier instance `(=> g ψ)` at a query variable (`varInstW`)
when `typed = true`. -/
theorem queryIT_of_var {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {g ψ Q : Term} {q : Inox.Semantics.Expr}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hQ : Q ∈ Inox.Instantiate.quantifiers r.query)
    (hi : Inox.Bridge.varInstW (Inox.Bridge.dataOf r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      Q ψ = true)
    (hq : q ∈ Inox.Bridge.queryEv r)
    (ha : Inox.Bridge.assumesW (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (fun t => t) ((Inox.Rules.pathsI r).under (__eo_to_smt g)) (__eo_to_smt Q) q = true)
    (hs : Inox.Bridge.qSafeB (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      q (__eo_to_smt Q) = true) :
    Inox.Rules.queryIT r Rf true (Inox.Extend.mkImp g ψ) = true := by
  refine queryIT_of_instQuery ?_
  simp only [Inox.Bridge.Paths.instQuery, Inox.Extend.mkImp, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.true_and, Bool.or_eq_true]
  exact ⟨⟨hg, hψ⟩, Q, hQ, .inr hi, q, hq, ha, hs⟩

theorem coveredITX_query_plain {r : TermSteps} {typed : Bool} {X : List SmtTerm}
    {g ψ Q : Term} {q : Inox.Semantics.Expr}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hQ : Q ∈ Inox.Instantiate.quantifiers r.query)
    (hnr : Inox.Bridge.qNoReal (__eo_to_smt Q) = true)
    (hi : Inox.Bridge.instanceOfW Q ψ = true)
    (hq : q ∈ Inox.Bridge.queryEv r)
    (ha : Inox.Bridge.assumesW (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (fun t => t) ((Inox.Rules.pathsI r).under (__eo_to_smt g)) (__eo_to_smt Q) q = true)
    (hs : Inox.Bridge.qSafeB (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      q (__eo_to_smt Q) = true) :
    Inox.Rules.coveredITX r [] typed X (Inox.Extend.mkImp g ψ) = true :=
  coveredITX_of_queryIT (queryIT_of_plain hg hψ hQ hnr hi hq ha hs)

theorem coveredITX_query_ground {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {g ψ Q : Term} {q : Inox.Semantics.Expr}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hQ : Q ∈ Inox.Instantiate.quantifiers r.query)
    (hi : Inox.Bridge.groundInstW (Inox.Bridge.dataOf r) Rf Q ψ = true)
    (hq : q ∈ Inox.Bridge.queryEv r)
    (ha : Inox.Bridge.assumesW (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (fun t => t) ((Inox.Rules.pathsI r).under (__eo_to_smt g)) (__eo_to_smt Q) q = true)
    (hs : Inox.Bridge.qSafeB (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      q (__eo_to_smt Q) = true) :
    Inox.Rules.coveredITX r Rf typed X (Inox.Extend.mkImp g ψ) = true :=
  coveredITX_of_queryIT (queryIT_of_ground hg hψ hQ hi hq ha hs)

theorem coveredITX_query_var {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {X : List SmtTerm}
    {g ψ Q : Term} {q : Inox.Semantics.Expr}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hQ : Q ∈ Inox.Instantiate.quantifiers r.query)
    (hi : Inox.Bridge.varInstW (Inox.Bridge.dataOf r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      Q ψ = true)
    (hq : q ∈ Inox.Bridge.queryEv r)
    (ha : Inox.Bridge.assumesW (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      (fun t => t) ((Inox.Rules.pathsI r).under (__eo_to_smt g)) (__eo_to_smt Q) q = true)
    (hs : Inox.Bridge.qSafeB (Inox.Bridge.dataOf r) (Inox.Bridge.sigsR r)
      (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns) (Inox.Bridge.sigsR r) r.query)
      q (__eo_to_smt Q) = true) :
    Inox.Rules.coveredITX r Rf true X (Inox.Extend.mkImp g ψ) = true :=
  coveredITX_of_queryIT (queryIT_of_var hg hψ hQ hi hq ha hs)

end Inox.Rules.Coverage
