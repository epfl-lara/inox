/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.NestedSets
import Inox.Rules.CxVacuous
import Inox.Rules.Typed

/-!
# The coverage of the facts of a certificate, once

A certificate is accepted where each of its facts holds in the models that the theorem is about,
given the clauses of its steps and the facts before it. Each fact may hold for its own reason: a
rule of the program covers it (`cov`), or it follows from the facts before it

- where the counterexamples of the quantifiers of the query are ones (`cxsOk`), or
- from the predicates of the members of the sets of the input, nested at any depth (`setRefsOf`).

The last two read nothing of the program, and hold whatever the models that `cov` is about, so
`coverAll` takes `cov` and `coverAll_sound` takes the models `Good`. A new reason of this kind is
one more disjunct of `follows`, and not one more theorem for each of its combinations with the
others.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Inox.SetTypings Inox.Justified

/-! ## The facts that follow from those before them -/

/-- Whether `t` follows from the clauses of the steps and the facts `P`, of which `c` is the cache:
where the counterexamples are ones, if `cx`, or from the predicates of the members of the sets
`zs`. -/
def follows (r : TermSteps) (cx : Bool) (zs : List NRef) (c : Thunk Refute.RCache) (P : List Term)
    (t : Term) : Bool :=
  (cx && cxCoversI r c.get t) || setCoveredByN zs (extend r.base r.fresh ++ P) t

/-- Whether `cov` covers each fact of the list, or it follows (`follows`) from the facts `P`, of
which `c` is the cache, and the facts before it. It stops at the first that doesn't. -/
def coverFrom (r : TermSteps) (cx : Bool) (zs : List NRef) (cov : Term → Bool) :
    Thunk Refute.RCache → List Term → List Term → Bool
  | _, _, [] => true
  | c, P, t :: ts =>
    (cov t || follows r cx zs c P t) &&
      coverFrom r cx zs cov (Thunk.mk fun _ => addFact c.get t) (P ++ [t]) ts

/-- Whether `cov` covers each fact of `r`, or it follows from those before it (`follows`). -/
def coverAll (r : TermSteps) (cx : Bool) (zs : List NRef) (cov : Term → Bool) : Bool :=
  coverFrom r cx zs cov (Thunk.mk fun _ => baseCache r) [] r.facts

theorem coverFrom_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {zs : List NRef} {cov : Term → Bool}
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M)
    (hzs : ∀ M, Good M → model_wf M → NHold M zs) :
    ∀ (ts : List Term) {c : Thunk Refute.RCache} {P : List Term}, c.get = accOf r P →
      coverFrom r cx zs cov c P ts = true →
      FactsHoldExcept Good cov (extend r.base r.fresh ++ P) ts
  | [], _, _, _, _ => trivial
  | t :: ts, c, P, hc, h => by
    simp only [coverFrom, follows, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨ht, hts⟩ := h
    refine ⟨?_, ?_⟩
    · rcases ht with ht | ⟨hx, ht⟩ | ht
      · exact .inl ht
      · refine .inr fun M hM hsat => cxCoversI_sound hty hsat.1
          (hcx hx M hM ⟨hsat.1, fun a ha => hsat.2 a (List.mem_append_left _ ha)⟩) hsat.2 ?_
        rwa [hc] at ht
      · exact .inr fun M hM hsat => setCoveredByN_sound hty hsat.1 (hzs M hM hsat.1) hsat.2 ht
    · rw [List.append_assoc]
      refine coverFrom_sound hty hcx hzs ts ?_ hts
      show addFact c.get t = _
      rw [hc]
      simp only [accOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The coverage theorem.** Where `coverAll` holds, every fact that `cov` doesn't cover holds in
the models `Good`, given the clauses of the steps and the facts before it, if the counterexamples
of the query are ones there, where `cx` says so, and the members of the sets `zs` satisfy their
predicates. -/
theorem coverAll_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {zs : List NRef} {cov : Term → Bool}
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M)
    (hzs : ∀ M, Good M → model_wf M → NHold M zs) (h : coverAll r cx zs cov = true) :
    FactsHoldExcept Good cov (extend r.base r.fresh) r.facts := by
  simpa using coverFrom_sound hty hcx hzs r.facts (P := []) rfl h

/-! ## What the input gives of them -/

/-- Whether the counterexamples of the quantifiers of the query are ones: there are none, or each
is at a variable that the link gives any value (`cxCheck`), or the base clauses make its instance
hold only where its quantifier does (`cxVacCheck`). -/
def cxsOk (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  r.skolems.isEmpty || cxCheck R r L || cxVacCheck r

/-- The sets of the input that the link matches with variables of the query, with their depths and
the predicates of their members. -/
def setRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List NRef :=
  nestZsOf (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L)

theorem nHold_setRefsOf [Inox.Bridge.FunTyping] [FunCodes] {R : InputRead} {r : TermSteps}
    {L : Link} {env : Env} {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hset : SetOkN env
      (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L)) :
    NHold M (setRefsOf R r L) :=
  Inox.Rules.nHold_of_qs_env hV (fun _ _ _ _ hq => setNestQs_Γ hq) hset

end Inox.Certify
