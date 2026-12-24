/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications
public import Inox.Justified
public import Inox.Incremental
public import Inox.Rules.CxVacuous
public import Inox.Rules.Typed
public import Inox.Certify.Comparisons
public import Inox.TypedTerms.Closed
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
# The coverage of the facts of a certificate, once

A certificate is accepted where each of its facts holds in the models that the theorem is about,
given the clauses of its steps and the facts before it. Each fact may hold for its own reason: a
rule of the program covers it (`cov`), or it follows (`follows`), by the entailment of
`Inox.Refute`, from the clauses of the steps, the facts before it and the clauses `X` that hold in
those models, such as those that the types of the input give (`Inox.TypedTerms.typingClauses`),
also where the counterexamples of the quantifiers of the query are ones (`cxsOk`).

The last two read nothing of the program, and hold whatever the models that `cov` is about, so
`coverAll` takes `cov` and `coverAll_sound` takes the models `Good`. What else holds in them is one
more clause of `X`, and not one more theorem for each of its combinations with the others.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Inox.Justified


/-! ## The facts that follow from those before them -/

/-- Whether `t` follows from the clauses of the cache `c`, or `(=> g φ)` where `φ` follows from them
and the literals of `g`. -/
def entailedFrom (c : Thunk Refute.RCache) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    ((Inox.entailCacheR [] c).entailedBy (__eo_to_smt t) ||
    match t with
    | .Apply (.Apply (.UOp .imp) g) φ =>
      (Inox.entailCacheR [] (Thunk.mk fun _ =>
        c.get.extend (lits (__eo_to_smt g) true))).entailedBy (__eo_to_smt φ)
    | _ => false)

/-- What `entailedFrom` decides holds where the clauses of the cache do. -/
theorem entailedFrom_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {c : Thunk Refute.RCache} (hc : c.get.Sound M) {t : Term} (h : entailedFrom c t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [entailedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  simp only [Bool.or_eq_true] at h
  rcases h with he | h
  · exact entailCacheR_sound (rc := c) hty hgood hwf hc he
  · split at h
    · next g φ =>
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      show __smtx_model_eval_imp _ _ = _
      obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
      cases b
      · rw [hb]
        exact Inox.Justified.imp_false_left (eval_bool hty hwf hφb)
      · rw [entailCacheR_sound (rc := Thunk.mk fun _ => c.get.extend (lits (__eo_to_smt g) true)) hty hgood hwf
          (Refute.RCache.extend_sound hty hwf hc (lits_sound _ true hb)) h]
        exact Inox.Justified.imp_true_right (eval_bool hty hwf hgb)
    · cases h

/-- Whether `t` follows from the clauses of the cache `c`, also where the counterexamples are ones,
if `cx`. -/
def follows (r : TermSteps) (cx : Bool) (c : Thunk Refute.RCache) (t : Term) : Bool :=
  entailedFrom c t || (cx && cxCoversI r c.get t)

/-- Whether `cov` covers each fact of the list, or it follows (`follows`) from the clauses of the
cache `c` and the facts before it. It stops at the first that doesn't. -/
def coverFrom (r : TermSteps) (cx : Bool) (cov : Term → Bool) :
    Thunk Refute.RCache → List Term → Bool
  | _, [] => true
  | c, t :: ts =>
    (cov t || follows r cx c t) && coverFrom r cx cov (Thunk.mk fun _ => addFact c.get t) ts

/-- The cache of the clauses of the steps of `r` and of the clauses `X`, as they are and with the
literals of the values of their closed terms (`Inox.TypedTerms.closedClauses`), without binders, and of what
linear arithmetic says of the comparisons of these and of the facts (`linearClauses`). -/
def clauseCache (r : TermSteps) (X : List SmtTerm) : Refute.RCache :=
  let C := (extend r.base r.fresh).map __eo_to_smt ++
    (X ++ Inox.TypedTerms.closedClauses X)
  Refute.refuteCache ((C ++ linearClauses (C ++ r.facts.map __eo_to_smt)).filter noBinder) []

/-- Whether `cov` covers each fact of `r`, or it follows from the clauses of the steps, the clauses
`X` and the facts before it (`follows`). -/
def coverAll (r : TermSteps) (cx : Bool) (X : List SmtTerm) (cov : Term → Bool) : Bool :=
  coverFrom r cx cov (Thunk.mk fun _ => clauseCache r X) r.facts

/-- `coverFrom` where `last` is only asked of the facts that `cov` doesn't cover and that don't follow
from the clauses and the facts before them. -/
def coverFromLast (r : TermSteps) (cx : Bool) (cov last : Term → Bool) :
    Thunk Refute.RCache → List Term → Bool
  | _, [] => true
  | c, t :: ts =>
    (cov t || follows r cx c t || last t) &&
      coverFromLast r cx cov last (Thunk.mk fun _ => addFact c.get t) ts

/-- `coverAll` where `last` is asked last (`coverFromLast`). -/
def coverAllLast (r : TermSteps) (cx : Bool) (X : List SmtTerm) (cov last : Term → Bool) : Bool :=
  coverFromLast r cx cov last (Thunk.mk fun _ => clauseCache r X) r.facts

theorem coverFromLast_eq (r : TermSteps) (cx : Bool) (cov last : Term → Bool) :
    ∀ (ts : List Term) (c : Thunk Refute.RCache),
      coverFromLast r cx cov last c ts = coverFrom r cx (fun t => cov t || last t) c ts
  | [], _ => rfl
  | t :: ts, c => by
    simp only [coverFromLast, coverFrom, coverFromLast_eq r cx cov last ts, Bool.or_right_comm]

theorem coverAllLast_eq (r : TermSteps) (cx : Bool) (X : List SmtTerm) (cov last : Term → Bool) :
    coverAllLast r cx X cov last = coverAll r cx X (fun t => cov t || last t) :=
  coverFromLast_eq ..

theorem coverFrom_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {cov : Term → Bool}
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M) :
    ∀ (ts : List Term) {c : Thunk Refute.RCache} {P : List Term},
      (∀ M, Good M → Satisfies M (extend r.base r.fresh ++ P) → c.get.Sound M) →
      coverFrom r cx cov c ts = true → FactsHoldExcept Good cov (extend r.base r.fresh ++ P) ts
  | [], _, _, _, _ => trivial
  | t :: ts, c, P, hc, h => by
    simp only [coverFrom, follows, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨ht, hts⟩ := h
    refine ⟨?_, ?_⟩
    · rcases ht with ht | ht | ⟨hx, ht⟩
      · exact .inl ht
      · exact .inr fun M hM hsat => entailedFrom_sound hty hsat.1 (hc M hM hsat) ht
      · exact .inr fun M hM hsat => cxCoversI_sound hty hsat.1
          (hcx hx M hM ⟨hsat.1, fun a ha => hsat.2 a (List.mem_append_left _ ha)⟩) hsat.2
          (hc M hM hsat) ht
    · rw [List.append_assoc]
      refine coverFrom_sound hty hcx ts (fun M hM hsat => ?_) hts
      rw [← List.append_assoc] at hsat
      exact addFacts_sound hty hsat.1 [t]
        (hc M hM ⟨hsat.1, fun a ha => hsat.2 a (List.mem_append_left _ ha)⟩)
        fun a ha => hsat.2 a (List.mem_append_right _ ha)

/-- **The coverage theorem.** Where `coverAll` holds, every fact that `cov` doesn't cover holds in
the models `Good`, given the clauses of the steps and the facts before it, if the counterexamples
of the query are ones there, where `cx` says so, and the clauses `X` hold. -/
theorem coverAll_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {X : List SmtTerm} {cov : Term → Bool}
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M)
    (hX : ∀ M, Good M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (h : coverAll r cx X cov = true) :
    FactsHoldExcept Good cov (extend r.base r.fresh) r.facts := by
  simpa using coverFrom_sound hty hcx r.facts (P := []) (fun M hM hsat => by
    rw [List.append_nil] at hsat
    refine Refute.refuteCache_sound hty hsat.1 (fun c hc => ?_) (fun _ hp => absurd hp List.not_mem_nil)
    rcases List.mem_append.mp (List.mem_of_mem_filter hc) with hc | hc
    swap
    · exact linearClauses_hold hty hsat.1 _ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact hsat.2 a ha
    · rcases List.mem_append.mp hc with hc | hc
      · exact hX M hM hsat c hc
      · exact Inox.TypedTerms.closedClauses_hold (hX M hM hsat) c hc) h

/-! ## What the input gives of them -/

/-- Whether the counterexamples of the quantifiers of the query are ones: there are none, or each
is at a variable that the link gives any value (`cxCheck`), or the base clauses make its instance
hold only where its quantifier does (`cxVacCheck`). -/
def cxsOk (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  r.skolems.isEmpty || cxCheck R r L || cxVacCheck r


end Inox.Certify
