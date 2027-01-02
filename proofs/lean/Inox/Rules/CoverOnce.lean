/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.ExhaustOnce
public import Inox.Rules.Typed
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# `coveredITX`, reading the certificate once

`coveredITX r Rf typed X t` asks of a fact `t` whether the lemmas cover it, and computes
along the way what depends only on the certificate: the facts of the sources, the paths of the
steps (`pathsI`), the clauses of `clausesOfIT`, which ask `baseCovIT` of every fact, and what the
entailment computes from them. A check that asks it of every fact computes these once per fact,
so that it costs the square of the number of facts, each time with the paths computed again.

`coverITX` computes them once, the clauses only when a fact needs them (`Thunk`),
and `CoverIT.covers` asks of a fact what `coveredITX` does (`coverITX_covers`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

/-! ## Instances of assumed quantifiers, where a body assumes something -/

/-- `Paths.bodyInst`, which reads what the guard makes known once, and only where a body assumes something. -/
def bodyInstOnce (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) : SmtTerm → Bool
  | .imp g ψ =>
    (decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool)) &&
      let es := p.eqs.filter fun e => !(topAssumes (bodyOf e)).isEmpty
      !es.isEmpty &&
      let K := p.under g
      J.any fun q => decide (known K q.1 = some true) &&
        (bodyInstB D S es K ψ q.2 || match ψ with
          | .imp h ψ' => decide (__smtx_typeof h = .Bool) && bodyInstB D S es K ψ' q.2
          | _ => false)
  | _ => false

theorem bodyInstB_filter (D : List Data) (S : List Sig) (eqs : List Equation) (K : List (SmtTerm × Bool))
    (ψ c : SmtTerm) : bodyInstB D S (eqs.filter fun e => !(topAssumes (bodyOf e)).isEmpty) K ψ c =
      bodyInstB D S eqs K ψ c := by
  unfold bodyInstB
  rw [List.any_filter]
  congr 2
  funext e
  cases topAssumes (bodyOf e) <;> simp

@[csimp] theorem bodyInst_eq_once : @Paths.bodyInst = @bodyInstOnce := by
  funext p D S J φ
  unfold Paths.bodyInst bodyInstOnce
  split
  · dsimp only
    simp only [bodyInstB_filter]
    congr 1
    cases h : (p.eqs.filter fun e => !(topAssumes (bodyOf e)).isEmpty) with
    | cons => rfl
    | nil =>
      have hn (K ψ c) : bodyInstB D S p.eqs K ψ c = false := by
        rw [← bodyInstB_filter, h]; simp [bodyInstB]
      simp only [hn, Bool.and_false, Bool.false_or, List.isEmpty_nil, Bool.not_true, Bool.false_and]
      rw [List.any_eq_false]
      intro q _
      split <;> simp
  · next h => split <;> first | rfl | exact absurd rfl (h _ _)

/-- `Paths.bodyInst2`, which reads what the guard makes known once, and only where a body assumes something. -/
def bodyInst2Once (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) : SmtTerm → Bool
  | .imp g ψ =>
    (decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool)) &&
      let es := p.eqs.filter fun e => !(bodyAssumes (bodyOf e)).isEmpty
      !es.isEmpty &&
      let K := p.under g
      J.any fun q => decide (known K q.1 = some true) &&
        (bodyInst2B D S es K ψ q.2 || match ψ with
          | .imp h ψ' => decide (__smtx_typeof h = .Bool) && bodyInst2B D S es K ψ' q.2
          | _ => false)
  | _ => false

theorem bodyInst2B_filter (D : List Data) (S : List Sig) (eqs : List Equation) (K : List (SmtTerm × Bool))
    (ψ c : SmtTerm) : bodyInst2B D S (eqs.filter fun e => !(bodyAssumes (bodyOf e)).isEmpty) K ψ c =
      bodyInst2B D S eqs K ψ c := by
  unfold bodyInst2B
  rw [List.any_filter]
  congr 2
  funext e
  cases bodyAssumes (bodyOf e) <;> simp

@[csimp] theorem bodyInst2_eq_once : @Paths.bodyInst2 = @bodyInst2Once := by
  funext p D S J φ
  unfold Paths.bodyInst2 bodyInst2Once
  split
  · dsimp only
    simp only [bodyInst2B_filter]
    congr 1
    cases h : (p.eqs.filter fun e => !(bodyAssumes (bodyOf e)).isEmpty) with
    | cons => rfl
    | nil =>
      have hn (K ψ c) : bodyInst2B D S p.eqs K ψ c = false := by
        rw [← bodyInst2B_filter, h]; simp [bodyInst2B]
      simp only [hn, Bool.and_false, Bool.false_or, List.isEmpty_nil, Bool.not_true, Bool.false_and]
      rw [List.any_eq_false]
      intro q _
      split <;> simp
  · next h => split <;> first | rfl | exact absurd rfl (h _ _)

/-- What `coveredITX` reads from the certificate alone. -/
structure CoverIT where
  /-- the facts of the sources -/
  src : List Term
  /-- `reachedIT` -/
  reached : Term → Bool
  /-- `enablesI` -/
  enables : Term → Bool
  /-- `queryIT` -/
  query : Term → Bool
  /-- what the entailment computes from the clauses of `clausesOfIT` -/
  clauses : Thunk EntailCache
  /-- the clauses of `clausesOfIT`, along which `Coverage.hornFact` follows chains -/
  chains : Thunk (List SmtTerm)
  /-- the definitions of the constants of the paths -/
  defs : List (SmtTerm × SmtTerm)

/-- `clausesBaseIT`, given what it reads from the certificate. -/
def CoverIT.clausesB (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  c.clauses.get.entailedBy (__eo_to_smt t) ||
    (guardedSubstC r.fresh c.clauses.get t ||
      (typedFn r.fresh c.defs r.baseLits (guardedSubstC r.fresh c.clauses.get) t ||
        (plainSubstC r.fresh c.clauses.get t ||
          (Coverage.hornFact c.chains.get (__eo_to_smt t) ||
            (Coverage.hornSubst r.fresh c.chains.get t ||
              (Coverage.unitFact c.chains.get (__eo_to_smt t) ||
                (Coverage.splitFact c.chains.get (__eo_to_smt t) ||
                  Coverage.reachedSubst r.fresh (fun φ => c.clauses.get.entailedBy φ) 8 t)))))))

/-- What `CoverIT.clausesB` accepts without congruence (`EntailCache.quick`), but for the parts of
negated disjunctions (`Coverage.reachedSubst`). -/
def CoverIT.clausesQ (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  let e := c.clauses.get.quick
  e.entailedBy (__eo_to_smt t) || guardedSubstC r.fresh e t ||
    typedFn r.fresh c.defs r.baseLits (guardedSubstC r.fresh e) t || plainSubstC r.fresh e t ||
    Coverage.hornFact c.chains.get (__eo_to_smt t) || Coverage.hornSubst r.fresh c.chains.get t ||
    Coverage.unitFact c.chains.get (__eo_to_smt t) || Coverage.splitFact c.chains.get (__eo_to_smt t)

theorem CoverIT.clausesB_of_quick {c : CoverIT} {r : TermSteps} {t : Term}
    (h : c.clausesQ r t = true) : c.clausesB r t = true := by
  simp only [clausesQ, clausesB, Bool.or_eq_true] at h ⊢
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact .inl (EntailCache.of_quick h)
  · exact .inr (.inl (guardedSubstC_quick h))
  · exact .inr (.inr (.inl (typedFn_mono (fun _ => guardedSubstC_quick) h)))
  · exact .inr (.inr (.inr (.inl (plainSubstC_quick h))))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))

/-- `coveredITX`, given what it reads from the certificate. -/
def CoverIT.covers (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  (c.src.contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (c.reached t ||
      (c.enables t || (c.query t || Coverage.splitB (c.clausesB r) 2 t)))

/-- What `CoverIT.covers` asks first: all but the chains of clauses and the unit propagation, without
congruence. -/
def CoverIT.coversFirst (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  (c.src.contains t || Sources.axiomAt r t) ||
    (c.reached t ||
      (c.enables t || (c.query t ||
        let e := c.clauses.get.quick
        (e.entailedBy (__eo_to_smt t) ||
          (guardedSubstC r.fresh e t ||
            (typedFn r.fresh c.defs r.baseLits (guardedSubstC r.fresh e) t ||
              plainSubstC r.fresh e t))))))

/-- Whether `φ` follows from the clauses and the literals of the cache `c` (`Refute.RCache.entails`)
without the splits on the conditions of conditionals and on the atoms nearest to `φ`, of which each reads the
values of the whole table again. -/
def quickEntails (c : Refute.RCache) (lf : Refute.Nodes → Refute.Vals → Bool) (φ : SmtTerm) : Bool :=
  let r := c.B.add φ
  let n := c.B.nodes.size
  let X := r.1.nodes.extract n r.1.nodes.size
  let T := c.B.nodes ++ X
  let P : Refute.Adj := ⟨Refute.addParents T n c.P.P, r.1.excl⟩
  let f := r.2
  let fuel := Refute.fuelOf T
  c.ok && Refute.okWith r.1.tys T n && smtBEq.beq (Refute.termAt T f) φ && decide (c.s.V.size = n) &&
    (let s := Refute.propagate T P fuel (Refute.extState c.s n X.size)
    let s1 := Refute.propagate T P fuel (s.assign f false)
    Refute.boolAt T f &&
      ((match (Refute.search T P fuel (Refute.nearFirst T P f) s1 (Refute.budgetOf T)).1 with
        | some t => Refute.refutes T P fuel s f t
        | none => false) || lf T s1.V))

theorem entails_of_quick {c : Refute.RCache} {lf : Refute.Nodes → Refute.Vals → Bool} {φ : SmtTerm} {β : Type}
    (lb : Refute.Nodes → Refute.Vals → β) (lc le : Refute.Nodes → β → Refute.Vals → Bool) (ext : Bool)
    (h : quickEntails c lf φ = true) : c.entails lf lb lc le ext φ = true := by
  simp only [quickEntails, Bool.and_eq_true] at h
  obtain ⟨h1, hb, h2⟩ := h
  simp only [Refute.RCache.entails, Refute.entailsAt, Bool.and_eq_true, Bool.or_eq_true]
  rw [Bool.or_eq_true] at h2
  exact ⟨h1, hb, h2.elim (fun h => .inl (.inl (.inl (.inl h)))) fun h => .inl (.inl (.inr h))⟩

/-- `CoverIT.coversFirst` with the entailment from the clauses without its splits (`quickEntails`). -/
def CoverIT.coversFast (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  (c.src.contains t || Sources.axiomAt r t) ||
    (c.reached t ||
      (c.enables t || (c.query t ||
        (let e := c.clauses.get
        let φ := __eo_to_smt t
        quickEntails e.nodes.get (leafD e.eqs e.nodes.get e.baseK.get e.baseM.get φ) φ))))

theorem CoverIT.coversFast_or (c : CoverIT) (r : TermSteps) (t : Term) :
    (c.coversFast r t || c.coversFirst r t) = c.coversFirst r t := by
  have key : c.coversFast r t = true → c.coversFirst r t = true := by
    intro h
    simp only [coversFast, coversFirst, Bool.or_eq_true] at h ⊢
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      simp only [EntailCache.entailedBy, refutedBy, Bool.or_eq_true]
      exact .inl (entails_of_quick _ _ _ _ h)
  cases h : c.coversFast r t
  · rfl
  · rw [key h]; rfl

/-- What `CoverIT.covers` asks next: the chains of clauses and the unit propagation, which read all
the clauses again for each fact, also of the parts of a fact (`Coverage.splitB`). -/
def CoverIT.coversQuick (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  Coverage.splitB (c.clausesQ r) 2 t

/-- What `CoverIT.covers` asks last: what it asks before, with congruence. -/
def CoverIT.coversChain (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  Coverage.splitB (c.clausesB r) 2 t

theorem CoverIT.coversQuick_or (c : CoverIT) (r : TermSteps) (t : Term) :
    (c.coversQuick r t || c.coversChain r t) = c.coversChain r t := by
  cases h : c.coversQuick r t with
  | false => rfl
  | true => exact (Coverage.splitB_mono (fun _ => clausesB_of_quick) _ _ h).symm

theorem CoverIT.covers_eq (c : CoverIT) (r : TermSteps) (t : Term) :
    c.covers r t = (c.coversFirst r t || c.coversChain r t) := by
  rw [Bool.eq_iff_iff]
  simp only [covers, coversFirst, coversChain, Sources.axiomAt, Bool.or_eq_true]
  have h (hb : c.clausesB r t = true) : Coverage.splitB (c.clausesB r) 2 t = true := by
    simp [Coverage.splitB, hb]
  have hq : ∀ (h : c.clausesQ r t = true), Coverage.splitB (c.clausesB r) 2 t = true :=
    fun hb => h (clausesB_of_quick hb)
  simp only [clausesQ, Bool.or_eq_true] at hq
  grind

/-- What `coveredITX r Rf typed X` reads from the certificate. -/
def coverITX (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (X : List SmtTerm) : CoverIT :=
  let src := Sources.sourceFacts r
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let r0 := fun φ => p.unreach D S J φ || guardedEq p.eqs J φ || p.assumed D S J φ ||
    (Rf.isEmpty && p.bodyInst D S J φ) || (Rf.isEmpty && p.bodyInst2 D S J φ)
  let subR := (substituted r).filter fun q => r0 q.2
  let reached := fun t => r0 (__eo_to_smt t) || subR.any (fun q => decide (q.1 = t))
  let ep := pathsOf r
  let cs := condSrcOf r
  let sc := startCands r
  let tg := semTargets r
  let es := pathsSemP ep tg r.fresh
  let ec := candsOf sc tg r.fresh
  let enables := fun t => cyclicFactQ r cs es ec sc tg t
  let qs := queryEv r
  let Qs := Inox.Instantiate.quantifiers r.query
  let fs := ((funEqs r).filter fun e => e.unfolds).map fun e => (sigOf e, bodyOf e)
  let cl := (extend r.base r.fresh).map __eo_to_smt
  let iq := fun t => p.instQuery D S Γ qs Qs Rf typed t || typed && p.orFailQuery D S Γ qs Qs fs cl t
  let subQ := (substitutedE r ++ foldedE r).filter fun q =>
    decide (__eo_to_smt q.2.2 = q.2.1) && iq q.2.2
  let query := fun t => iq t ||
    subQ.any (fun q => decide (q.1 = t)) || p.assumedQuery D S Γ qs Rf.isEmpty (__eo_to_smt t)
  let cov := fun t => src.contains t || reached t || enables t || query t
  let chains : Thunk (List SmtTerm) := Thunk.mk fun _ =>
    (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter cov).map __eo_to_smt ++ onlyClauses r ++
      exhaustClauses D ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
      substClauses r cov ++
      asmClauses p D S Γ qs Rf.isEmpty ++
      (if Rf.isEmpty then bodyCxClauses D S p J r.fresh else []) ++ X
  { src, reached, enables, query
    clauses := Thunk.mk fun _ => entailCache [] chains.get r.baseLits
    chains
    defs := p.defs }

theorem thunk_get_mk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

theorem baseCovIT_fun (r : TermSteps) (Rf : List Refinement) (typed : Bool) :
    baseCovIT r Rf typed = fun t => (Sources.sourceFacts r).contains t ||
      reachedIT r Rf t || enablesI r t || queryIT r Rf typed t := rfl

theorem coverITX_clausesB (r : TermSteps) (Rf : List Refinement)
    (typed : Bool) (X : List SmtTerm) :
    (coverITX r Rf typed X).clausesB r = clausesBaseIT r Rf typed X := by
  funext t
  simp only [CoverIT.clausesB, coverITX, thunk_get_mk, guardedSubstC_eq, plainSubstC_eq,
    entailCache_entailedBy, reachedIT, reachedIT0, enablesI, cyclicFactP, queryIT, clausesBaseIT,
    clausesOfIT, baseCovIT_fun, Bool.or_assoc]

theorem coverITX_covers (r : TermSteps) (Rf : List Refinement)
    (typed : Bool) (X : List SmtTerm) (t : Term) :
    (coverITX r Rf typed X).covers r t = coveredITX r Rf typed X t := by
  simp only [CoverIT.covers]
  rw [coverITX_clausesB]
  simp only [coverITX, coveredITX, reachedIT, reachedIT0, enablesI, cyclicFactP, queryIT, clausesIT,
    Bool.or_assoc]

end Inox.Rules
