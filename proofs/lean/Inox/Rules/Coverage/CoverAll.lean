/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Cover

@[expose] public section

/-!
# End-to-end composition for `coverAll` and `coverAllLast`

The per-kind theorems in `Inox/Rules/Coverage/` show that individual facts are accepted by
`Inox.Rules.clausesIT`, `Inox.Sources.axiomB`, `Inox.Rules.queryIT`, and `Inox.Rules.coveredITX`.
This module connects them to the top-level checks `Inox.Certify.coverFrom`, `Inox.Certify.coverAll`,
`Inox.Certify.coverFromLast`, and `Inox.Certify.coverAllLast`:

* `follows_of_entailedFrom`, `follows_of_entailedQuick`, and `follows_of_cxCoversI`;
* `CoveredFrom`, `coverFrom_iff`, `coverFrom_append`, `coverFrom_of_cov`, `coverFrom_of_near`,
  and `coverFrom_of_all`;
* `coverAll_iff`, `coverAll_of_cov`, and `coverAll_of_all`;
* `coverFromLast_of_all`, `coverAllLast_of_all`, `coverAllLast_of_parts`,
  `coverAllLast_of_coverAll`, and `coverAllLast_mono`;
* `coveredITX_of_disjunct`, `coverAll_coveredITX`, and `coverAllLast_coveredITX`, composing the
  exact disjuncts of `Inox.Rules.coveredITX` into `coverAll` and `coverAllLast`.
-/

namespace Inox.Rules.Coverage

open Eo Smtm Inox.Certify

/-! ## `follows` introduction lemmas -/

theorem follows_of_entailedFrom {r : TermSteps} {cx : Bool} {c : Thunk Refute.RCache} {t : Term}
    (h : entailedFrom c t = true) : follows r cx c t = true := by
  simp only [follows, h, Bool.true_or]

theorem follows_of_entailedQuick {r : TermSteps} {cx : Bool} {c : Thunk Refute.RCache} {t : Term}
    (h : entailedQuick c t = true) : follows r cx c t = true :=
  follows_of_entailedFrom (entailedFrom_of_quick h)

theorem follows_of_cxCoversI {r : TermSteps} {c : Thunk Refute.RCache} {t : Term}
    (h : Inox.Justified.cxCoversI r c.get t = true) : follows r true c t = true := by
  simp only [follows, h, Bool.true_and, Bool.or_true, Bool.true_or]

/-! ## Exact characterization and composition for `coverFrom` / `coverAll` -/

/-- Every fact in `ts` is accepted, starting from cache `c`, by `N.follows`, `cov`, or `follows`
on the cache accumulated from the facts before it. -/
def CoveredFrom (r : TermSteps) (cx : Bool) (N : Inox.Rules.NearTab) (cov : Term → Bool) :
    Thunk Refute.RCache → List Term → Prop
  | _, [] => True
  | c, t :: ts =>
    (N.follows (__eo_to_smt t) = true ∨ cov t = true ∨ follows r cx c t = true) ∧
      CoveredFrom r cx N cov (Thunk.mk fun _ => Inox.Justified.addFact c.get t) ts

theorem coverFrom_iff (r : TermSteps) (cx : Bool) (N : Inox.Rules.NearTab) (cov : Term → Bool) :
    ∀ (c : Thunk Refute.RCache) (ts : List Term),
      coverFrom r cx N cov c ts = true ↔ CoveredFrom r cx N cov c ts
  | _, [] => by simp only [coverFrom, CoveredFrom]
  | c, t :: ts => by
    simp only [coverFrom, CoveredFrom, Bool.and_eq_true, Bool.or_eq_true,
      coverFrom_iff r cx N cov _ ts]

theorem coverFrom_append {r : TermSteps} {cx : Bool} {N : Inox.Rules.NearTab}
    {cov : Term → Bool} :
    ∀ (xs ys : List Term) (c : Thunk Refute.RCache),
      coverFrom r cx N cov c (xs ++ ys) = true ↔
        coverFrom r cx N cov c xs = true ∧
          coverFrom r cx N cov
            (xs.foldl (fun acc t => Thunk.mk fun _ => Inox.Justified.addFact acc.get t) c) ys =
            true
  | [], ys, c => by simp only [List.nil_append, List.foldl_nil, coverFrom, true_and]
  | t :: xs, ys, c => by
    simp only [List.cons_append, coverFrom, Bool.and_eq_true, List.foldl_cons,
      coverFrom_append xs ys, and_assoc]

theorem coverFrom_of_all {r : TermSteps} {cx : Bool} {N : Inox.Rules.NearTab}
    {cov : Term → Bool} :
    ∀ (ts : List Term) (c : Thunk Refute.RCache),
      (∀ t ∈ ts, N.follows (__eo_to_smt t) = true ∨ cov t = true ∨
        (∀ c' : Thunk Refute.RCache, follows r cx c' t = true)) →
      coverFrom r cx N cov c ts = true
  | [], _, _ => rfl
  | t :: ts, c, h => by
    simp only [coverFrom, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, coverFrom_of_all ts _ fun t' ht' => h t' (List.mem_cons_of_mem _ ht')⟩
    rcases h t List.mem_cons_self with hN | hcov | hf
    · exact .inl hN
    · exact .inr (.inl hcov)
    · exact .inr (.inr (hf c))

theorem coverFrom_of_cov {r : TermSteps} {cx : Bool} {N : Inox.Rules.NearTab}
    {cov : Term → Bool} {ts : List Term} {c : Thunk Refute.RCache}
    (h : ∀ t ∈ ts, cov t = true) : coverFrom r cx N cov c ts = true :=
  coverFrom_of_all ts c fun t ht => .inr (.inl (h t ht))

theorem coverFrom_of_near {r : TermSteps} {cx : Bool} {N : Inox.Rules.NearTab}
    {cov : Term → Bool} {ts : List Term} {c : Thunk Refute.RCache}
    (h : ∀ t ∈ ts, N.follows (__eo_to_smt t) = true) : coverFrom r cx N cov c ts = true :=
  coverFrom_of_all ts c fun t ht => .inl (h t ht)

theorem coverAll_iff (r : TermSteps) (cx : Bool) (X : List SmtTerm) (cov : Term → Bool) :
    coverAll r cx X cov = true ↔
      CoveredFrom r cx (nearOf r X) cov (Thunk.mk fun _ => clauseCache r X) r.facts :=
  coverFrom_iff r cx (nearOf r X) cov (Thunk.mk fun _ => clauseCache r X) r.facts

theorem coverAll_of_cov {r : TermSteps} {cx : Bool} {X : List SmtTerm} {cov : Term → Bool}
    (h : ∀ t ∈ r.facts, cov t = true) : coverAll r cx X cov = true :=
  coverFrom_of_cov h

/-- `coverAll` returns `true` whenever every fact in `r.facts` is accepted by `nearOf r X`,
by `cov`, or by `follows` on any cache. -/
theorem coverAll_of_all {r : TermSteps} {cx : Bool} {X : List SmtTerm} {cov : Term → Bool}
    (h : ∀ t ∈ r.facts, (nearOf r X).follows (__eo_to_smt t) = true ∨ cov t = true ∨
      (∀ c : Thunk Refute.RCache, follows r cx c t = true)) :
    coverAll r cx X cov = true :=
  coverFrom_of_all r.facts _ h

/-! ## Composition for `coverFromLast` / `coverAllLast` -/

theorem coverFromLast_of_all {r : TermSteps} {cx : Bool} {N : Inox.Rules.NearTab}
    {cov mid last : Term → Bool} {ts : List Term} {c : Thunk Refute.RCache}
    (h : ∀ t ∈ ts, N.follows (__eo_to_smt t) = true ∨ cov t = true ∨ mid t = true ∨
      last t = true ∨ (∀ c' : Thunk Refute.RCache,
        entailedQuick c' t = true ∨ follows r cx c' t = true)) :
    coverFromLast r cx N cov mid last c ts = true := by
  rw [coverFromLast_eq]
  refine coverFrom_of_all ts c fun t ht => ?_
  rcases h t ht with hN | hcov | hmid | hlast | hf
  · exact .inl hN
  · exact .inr (.inl (by simp only [hcov, Bool.true_or]))
  · exact .inr (.inl (by simp only [hmid, Bool.true_or, Bool.or_true]))
  · exact .inr (.inl (by simp only [hlast, Bool.or_true]))
  · refine .inr (.inr fun c' => ?_)
    rcases hf c' with hq | hf'
    · exact follows_of_entailedQuick hq
    · exact hf'

/-- `coverAllLast` returns `true` whenever every fact in `r.facts` is accepted by `nearOf r X`,
`cov`, `mid`, `last`, or `entailedQuick`/`follows`. -/
theorem coverAllLast_of_all {r : TermSteps} {cx : Bool} {X : List SmtTerm}
    {cov mid last : Term → Bool}
    (h : ∀ t ∈ r.facts, (nearOf r X).follows (__eo_to_smt t) = true ∨ cov t = true ∨
      mid t = true ∨ last t = true ∨ (∀ c : Thunk Refute.RCache,
        entailedQuick c t = true ∨ follows r cx c t = true)) :
    coverAllLast r cx X cov mid last = true :=
  coverFromLast_of_all h

theorem coverAllLast_of_parts {r : TermSteps} {cx : Bool} {X : List SmtTerm}
    {cov mid last : Term → Bool}
    (h : ∀ t ∈ r.facts, cov t = true ∨ mid t = true ∨ last t = true) :
    coverAllLast r cx X cov mid last = true :=
  coverAllLast_of_all fun t ht => by
    rcases h t ht with hcov | hmid | hlast
    · exact .inr (.inl hcov)
    · exact .inr (.inr (.inl hmid))
    · exact .inr (.inr (.inr (.inl hlast)))

theorem coverAllLast_of_coverAll {r : TermSteps} {cx : Bool} {X : List SmtTerm}
    {cov mid last : Term → Bool} (h : coverAll r cx X cov = true) :
    coverAllLast r cx X cov mid last = true := by
  rw [coverAllLast_eq]
  exact coverFrom_mono (fun t ht => by simp only [ht, Bool.true_or]) r.facts _ h

theorem coverAllLast_mono {r : TermSteps} {cx : Bool} {X : List SmtTerm}
    {cov cov' mid mid' last last' : Term → Bool}
    (hcov : ∀ t, cov t = true → cov' t = true)
    (hmid : ∀ t, mid t = true → mid' t = true)
    (hlast : ∀ t, last t = true → last' t = true)
    (h : coverAllLast r cx X cov mid last = true) :
    coverAllLast r cx X cov' mid' last' = true := by
  rw [coverAllLast_eq] at h ⊢
  refine coverFrom_mono (fun t ht => ?_) r.facts _ h
  simp only [Bool.or_eq_true] at ht ⊢
  rcases ht with ht | ht | ht
  · exact .inl (hcov t ht)
  · exact .inr (.inl (hmid t ht))
  · exact .inr (.inr (hlast t ht))

/-! ## Composition with `Inox.Rules.coveredITX` -/

theorem coveredITX_of_disjunct {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (h : (Inox.Sources.sourceFacts r).contains t = true ∨
      Inox.Sources.axiomB r (Inox.Sources.axiomSubst r t) t = true ∨
      Inox.Rules.reachedIT r Rf t = true ∨
      Inox.Rules.enablesI r t = true ∨
      Inox.Rules.queryIT r Rf typed t = true ∨
      Inox.Rules.clausesIT r Rf typed X t = true) :
    Inox.Rules.coveredITX r Rf typed X t = true := by
  simp only [Inox.Rules.coveredITX, Bool.or_eq_true]
  rcases h with h | h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- End-to-end coverage composition for `coverAll` with `Inox.Rules.coveredITX`: if every fact in
`r.facts` is accepted by `nearOf r X`, by one of the per-kind disjuncts of `coveredITX`, or by
`follows` on any cache, then `coverAll` returns `true`. -/
theorem coverAll_coveredITX {r : TermSteps} {cx : Bool} {X X' : List SmtTerm}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    (h : ∀ t ∈ r.facts,
      (nearOf r X).follows (__eo_to_smt t) = true ∨
      (Inox.Sources.sourceFacts r).contains t = true ∨
      Inox.Sources.axiomB r (Inox.Sources.axiomSubst r t) t = true ∨
      Inox.Rules.reachedIT r Rf t = true ∨
      Inox.Rules.enablesI r t = true ∨
      Inox.Rules.queryIT r Rf typed t = true ∨
      Inox.Rules.clausesIT r Rf typed X' t = true ∨
      (∀ c : Thunk Refute.RCache, follows r cx c t = true)) :
    coverAll r cx X (Inox.Rules.coveredITX r Rf typed X') = true := by
  refine coverAll_of_all fun t ht => ?_
  rcases h t ht with hN | h1 | h2 | h3 | h4 | h5 | h6 | hf
  · exact .inl hN
  · exact .inr (.inl (coveredITX_of_disjunct (.inl h1)))
  · exact .inr (.inl (coveredITX_of_disjunct (.inr (.inl h2))))
  · exact .inr (.inl (coveredITX_of_disjunct (.inr (.inr (.inl h3)))))
  · exact .inr (.inl (coveredITX_of_disjunct (.inr (.inr (.inr (.inl h4))))))
  · exact .inr (.inl (coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inl h5)))))))
  · exact .inr (.inl (coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inr h6)))))))
  · exact .inr (.inr hf)

/-- End-to-end coverage composition for `coverAllLast` when `cov` covers `Inox.Rules.coveredITX`
(for example via `withCovered`). -/
theorem coverAllLast_coveredITX {r : TermSteps} {cx : Bool} {X X' : List SmtTerm}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {cov mid last : Term → Bool}
    (hcov : ∀ t, Inox.Rules.coveredITX r Rf typed X' t = true →
      cov t = true ∨ mid t = true ∨ last t = true)
    (h : ∀ t ∈ r.facts,
      (nearOf r X).follows (__eo_to_smt t) = true ∨
      (Inox.Sources.sourceFacts r).contains t = true ∨
      Inox.Sources.axiomB r (Inox.Sources.axiomSubst r t) t = true ∨
      Inox.Rules.reachedIT r Rf t = true ∨
      Inox.Rules.enablesI r t = true ∨
      Inox.Rules.queryIT r Rf typed t = true ∨
      Inox.Rules.clausesIT r Rf typed X' t = true ∨
      (∀ c : Thunk Refute.RCache, entailedQuick c t = true ∨ follows r cx c t = true)) :
    coverAllLast r cx X cov mid last = true := by
  refine coverAllLast_of_all fun t ht => ?_
  have lift : Inox.Rules.coveredITX r Rf typed X' t = true →
      (nearOf r X).follows (__eo_to_smt t) = true ∨ cov t = true ∨ mid t = true ∨
        last t = true ∨ (∀ c : Thunk Refute.RCache,
          entailedQuick c t = true ∨ follows r cx c t = true) := fun hc => by
    rcases hcov t hc with h1 | h2 | h3
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h2))
    · exact .inr (.inr (.inr (.inl h3)))
  rcases h t ht with hN | h1 | h2 | h3 | h4 | h5 | h6 | hf
  · exact .inl hN
  · exact lift (coveredITX_of_disjunct (.inl h1))
  · exact lift (coveredITX_of_disjunct (.inr (.inl h2)))
  · exact lift (coveredITX_of_disjunct (.inr (.inr (.inl h3))))
  · exact lift (coveredITX_of_disjunct (.inr (.inr (.inr (.inl h4)))))
  · exact lift (coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inl h5))))))
  · exact lift (coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inr h6))))))
  · exact .inr (.inr (.inr (.inr hf)))

/-! ## Monotonicity, append, and `clausesIT` specializations -/

theorem follows_mono_cx {r : TermSteps} {c : Thunk Refute.RCache} {t : Term}
    (h : follows r false c t = true) : follows r true c t = true := by
  simp only [follows, Bool.false_and, Bool.or_false] at h
  simpa only [follows, Bool.true_and, Bool.or_assoc] using Bool.or_eq_true_iff.mpr
    ((Bool.or_eq_true_iff.mp h).imp id fun h => Bool.or_eq_true_iff.mpr (.inr h))

theorem coverFrom_mono_cx {r : TermSteps} {N : Inox.Rules.NearTab} {cov : Term → Bool} :
    ∀ (ts : List Term) (c : Thunk Refute.RCache),
      coverFrom r false N cov c ts = true → coverFrom r true N cov c ts = true
  | [], _, _ => rfl
  | t :: ts, c, hc => by
    simp only [coverFrom, Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
    exact ⟨hc.1.imp_right fun hc => hc.imp_right follows_mono_cx,
      coverFrom_mono_cx ts _ hc.2⟩

theorem coverAll_mono_cx {r : TermSteps} {X : List SmtTerm} {cov : Term → Bool}
    (h : coverAll r false X cov = true) : coverAll r true X cov = true :=
  coverFrom_mono_cx r.facts _ h

theorem coverAllLast_mono_cx {r : TermSteps} {X : List SmtTerm} {cov mid last : Term → Bool}
    (h : coverAllLast r false X cov mid last = true) :
    coverAllLast r true X cov mid last = true := by
  rw [coverAllLast_eq] at h ⊢
  exact coverAll_mono_cx h

theorem coverFrom_mono_cov {r : TermSteps} {cx : Bool} {N : Inox.Rules.NearTab}
    {cov cov' : Term → Bool} (h : ∀ t, cov t = true → cov' t = true)
    {ts : List Term} {c : Thunk Refute.RCache}
    (hc : coverFrom r cx N cov c ts = true) : coverFrom r cx N cov' c ts = true :=
  coverFrom_mono h ts c hc

theorem coverAll_mono_cov {r : TermSteps} {cx : Bool} {X : List SmtTerm}
    {cov cov' : Term → Bool} (h : ∀ t, cov t = true → cov' t = true)
    (hc : coverAll r cx X cov = true) : coverAll r cx X cov' = true :=
  coverFrom_mono h r.facts _ hc

theorem coverAll_append {r : TermSteps} {cx : Bool} {X : List SmtTerm} {cov : Term → Bool}
    {xs ys : List Term} (hfacts : r.facts = xs ++ ys) :
    coverAll r cx X cov = true ↔
      coverFrom r cx (nearOf r X) cov (Thunk.mk fun _ => clauseCache r X) xs = true ∧
        coverFrom r cx (nearOf r X) cov
          (xs.foldl (fun acc t => Thunk.mk fun _ => Inox.Justified.addFact acc.get t)
            (Thunk.mk fun _ => clauseCache r X)) ys = true := by
  unfold coverAll
  rw [hfacts]
  exact coverFrom_append xs ys _

theorem coverAll_of_entailedQuick {r : TermSteps} {cx : Bool} {X : List SmtTerm}
    {cov : Term → Bool}
    (h : ∀ t ∈ r.facts, ∀ c : Thunk Refute.RCache, entailedQuick c t = true) :
    coverAll r cx X cov = true :=
  coverAll_of_all fun t ht => .inr (.inr fun c => follows_of_entailedQuick (h t ht c))

theorem coverAll_of_near_or_cov {r : TermSteps} {cx : Bool} {X : List SmtTerm}
    {cov : Term → Bool}
    (h : ∀ t ∈ r.facts, (nearOf r X).follows (__eo_to_smt t) = true ∨ cov t = true) :
    coverAll r cx X cov = true :=
  coverAll_of_all fun t ht => (h t ht).imp_right .inl

theorem coverAll_of_clausesIT {r : TermSteps} {cx : Bool} {X X' : List SmtTerm}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    (h : ∀ t ∈ r.facts, Inox.Rules.clausesIT r Rf typed X' t = true) :
    coverAll r cx X (Inox.Rules.coveredITX r Rf typed X') = true :=
  coverAll_of_cov fun t ht => coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inr (h t ht))))))

theorem coverAll_of_near_or_clausesIT {r : TermSteps} {cx : Bool} {X X' : List SmtTerm}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    (h : ∀ t ∈ r.facts, (nearOf r X).follows (__eo_to_smt t) = true ∨
      Inox.Rules.clausesIT r Rf typed X' t = true) :
    coverAll r cx X (Inox.Rules.coveredITX r Rf typed X') = true :=
  coverAll_of_near_or_cov fun t ht =>
    (h t ht).imp_right fun hc => coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inr hc)))))

theorem coverAllLast_of_clausesIT {r : TermSteps} {cx : Bool} {X X' : List SmtTerm}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {cov mid last : Term → Bool}
    (hcov : ∀ t, Inox.Rules.coveredITX r Rf typed X' t = true →
      cov t = true ∨ mid t = true ∨ last t = true)
    (h : ∀ t ∈ r.facts, Inox.Rules.clausesIT r Rf typed X' t = true) :
    coverAllLast r cx X cov mid last = true :=
  coverAllLast_of_parts fun t ht =>
    hcov t (coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inr (h t ht)))))))

theorem coverAllLast_of_near_or_clausesIT {r : TermSteps} {cx : Bool} {X X' : List SmtTerm}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {cov mid last : Term → Bool}
    (hcov : ∀ t, Inox.Rules.coveredITX r Rf typed X' t = true →
      cov t = true ∨ mid t = true ∨ last t = true)
    (h : ∀ t ∈ r.facts, (nearOf r X).follows (__eo_to_smt t) = true ∨
      Inox.Rules.clausesIT r Rf typed X' t = true) :
    coverAllLast r cx X cov mid last = true :=
  coverAllLast_of_all fun t ht => by
    rcases h t ht with hN | hc
    · exact .inl hN
    · rcases hcov t (coveredITX_of_disjunct (.inr (.inr (.inr (.inr (.inr hc)))))) with h1 | h2 | h3
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h2))
      · exact .inr (.inr (.inr (.inl h3)))

end Inox.Rules.Coverage
