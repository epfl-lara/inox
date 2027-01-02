/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorExpand
public import Inox.Rules.ModelCheck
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
# The `Enables` steps of the calls of a certificate printed from the generator's templates

The intended model check (`intendedCheck`, in `rulesCheck`) asks of each `Enables` step of a target that
means its calls (`isCyc`) that its blockers reach them (`enablesSemBP`, `LoopCut.enablesMeant_iff`).
`enablesSemBP_of_printed` gives that for a certificate whose instances are printed from the generator's
templates through one view each, with the rows as the check reads them: expanded (`PrintedInstance`,
`PrintedExp`, `PrintedThroughViews`); the sites of the merged calls are those of the paths or accepted by
the check of merged calls (`MergedSitesOk`), which the lemmas on sites give where the ways to the calls of the
bodies are kept (`KeptWays`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- An instance of the template of the body `e₀` of a function, of the equation `e`, printed through the views
`w`, which names the blockers, and `v`, which expands them: the generator's run from `start`, and the steps `sts`
that print its template. -/
structure PrintedInstance where
  o : Ops
  w : SmtTerm → SmtTerm
  v : SmtTerm → SmtTerm
  start : SmtTerm
  call : SmtTerm
  e₀ : SmtTerm
  failing : Bool
  next : Nat
  sts : List Extend.Step
  e : Equation
  lhs : SmtTerm
  /-- the fuel of the run: any that is enough (`Sites.FuelOk`) -/
  fuel : Nat := genFuel e₀

/-- The generator's run on the body of the instance. -/
abbrev PrintedInstance.run (I : PrintedInstance) : SmtTerm × St :=
  (Gen.rec I.o I.fuel I.start [] I.e₀ none).run ({ next := I.next } : St)

/-- The sites that the generator lists for the body of the instance. -/
abbrev PrintedInstance.sites (I : PrintedInstance) : List (SmtTerm × SmtTerm) :=
  bodySites I.o I.start I.run.1 I.run.2.clauses

/-- The parameters of the equation of the instance, with the arguments of the call `j`. -/
abbrev PrintedInstance.σ (I : PrintedInstance) (j : SmtTerm × SmtTerm) : List (native_String × SmtType × SmtTerm) :=
  bindParams I.e.params (smtArgs j.2)

/-- The clauses of the template of a body and those of the generator's run on it have the same meanings that the
checker defines: the clause of the body is none of the merge. -/
theorem mergedMeanings_genBody (o : Ops) (start call e : SmtTerm) (failing : Bool) (next fuel : Nat) :
    mergedMeanings (genBody o start call e failing next fuel).1 =
      mergedMeanings ((Gen.rec o fuel start [] e none).run ({ next := next } : St)).2.clauses := by
  have hs : mergedSymbols (genBody o start call e failing next fuel).1 =
      mergedSymbols ((Gen.rec o fuel start [] e none).run ({ next := next } : St)).2.clauses := by
    unfold genBody
    rcases (Gen.rec o fuel start [] e none).run ({ next := next } : St) with ⟨p, s⟩
    simp [mergedSymbols, List.filterMap_append]
  unfold mergedMeanings
  rw [hs]
  unfold genBody
  rcases (Gen.rec o fuel start [] e none).run ({ next := next } : St) with ⟨p, s⟩
  rfl

/-- **The meanings of the template are the certificate's only definitions of their symbols**: each `define` step of
the certificate of the symbol `w x` of a meaning `(x, m)` has `v m` for its right side, a term of a value sort with
a plain head, and `w x` is a constant with an unreserved name. These are checked on each certificate
(`meansB`), for the meanings that the checker defines (`mergedMeanings`): they are what the check of merged calls reads of the definitions (`MergeDefs.dl`, `bindsOf`). -/
structure PrintedInstance.MeansOk (r : TermSteps) (I : PrintedInstance) : Prop where
  only : ∀ x ∈ mergedMeanings I.run.2.clauses, ∀ d ∈ doneDefs r.fresh, d.1 = I.w x.1 → d.2 = I.v x.2
  sort : ∀ x ∈ mergedMeanings I.run.2.clauses, valueSortB (I.v x.2) = true
  head : ∀ x ∈ mergedMeanings I.run.2.clauses, plainHead (I.v x.2) = true
  name : ∀ x ∈ mergedMeanings I.run.2.clauses, ∃ s T, I.w x.1 = .UConst s T ∧ Unreserved s

/-- **The instance is printed from its template through its views**: the generator's hypotheses, the rows of
the template printed through `w` and `v` (`PrintedExp`), `v` a homomorphism that keeps the start, a constant, and
the equation of the body among those of the certificate. -/
structure PrintedInstance.Ok (r : TermSteps) (I : PrintedInstance) : Prop where
  hyp : Hyp I.o
  tame : (NoCall I.o I.e₀ ∧ LetsOk I.o I.e₀) ∨ Tame I.o I.e₀
  printed : PrintedExp I.w I.v (genBody I.o I.start I.call I.e₀ I.failing I.next I.fuel).1 I.sts
  homo : Homo I.v
  vstart : I.v I.start = I.w I.start
  start : ∃ s T, I.w I.start = .UConst s T
  eq : I.e ∈ (pathsOf r).eqs
  term : __eo_to_smt I.e.term = .eq I.lhs (plainOf I.e₀)
  means : I.MeansOk r
  /-- the two views agree on the subterms of the body, which mentions no symbol of the template -/
  wv : ∀ x, SubIn I.e₀ x → I.w (plainOf x) = I.v (plainOf x)
  /-- the run's fuel is enough (`FuelOk`) -/
  fuelOk : Sites.FuelOk I.o I.e₀ I.fuel

/-- **The first definition of the symbol of a meaning, among steps of the certificate that contain the instance's,
is the printed meaning.** -/
theorem PrintedInstance.Ok.dl_head {r : TermSteps} {I : PrintedInstance} (h : I.Ok r) {pre : List Extend.Step}
    (hpre : ∀ st ∈ pre, st ∈ r.fresh) (hsts : ∀ st ∈ I.sts, st ∈ pre) (cyc : List SmtTerm) {x : SmtTerm × SmtTerm}
    (hx : x ∈ mergedMeanings I.run.2.clauses) :
    ((pathsSemP (pathsOf r) cyc pre).mergeDefs.dl (I.w x.1)).head? = some (I.v x.2) := by
  have hmem : (I.w x.1, I.v x.2) ∈ doneDefs pre :=
    means_of_printedExp h.printed hsts x.1 x.2 (by rw [mergedMeanings_genBody]; exact hx)
  have hall : ∀ d ∈ doneDefs pre, d.1 = I.w x.1 → d.2 = I.v x.2 := by
    intro d hd h1
    refine h.means.only x hx d ?_ h1
    obtain ⟨st, hst, hd⟩ := List.mem_filterMap.mp hd
    exact List.mem_filterMap.mpr ⟨st, hpre _ hst, hd⟩
  show (((doneDefs pre).filter fun d => decide (d.1 = I.w x.1)).map (·.2)).head? = some (I.v x.2)
  have hin : (I.w x.1, I.v x.2) ∈ (doneDefs pre).filter fun d => decide (d.1 = I.w x.1) :=
    List.mem_filter.mpr ⟨hmem, by simp⟩
  have hall' : ∀ d ∈ (doneDefs pre).filter (fun d => decide (d.1 = I.w x.1)), d.2 = I.v x.2 := fun d hd =>
    hall d (List.mem_filter.mp hd).1 (of_decide_eq_true (List.mem_filter.mp hd).2)
  generalize (doneDefs pre).filter (fun d => decide (d.1 = I.w x.1)) = L at hin hall'
  cases L with
  | nil => cases hin
  | cons d L => simp [hall' d (List.mem_cons_self)]

/-- **The certificate is printed from the generator's templates through one view for each instance**: each
instance is (`PrintedInstance.Ok`), and for each `Enables` step of a target that means its calls, each
blocker `b` and each candidate call `q` of the target, the literals under `b` clash or `b` is the image of
the blocker of a site of an instance printed before the step, whose activation is that of a call `j` that the
steps before activate, with the arguments of `j` for the parameters on the conditions, and `q` the site's
call with them. -/
def PrintedThroughViews (r : TermSteps) (Is : List PrintedInstance) : Prop :=
  (∀ I ∈ Is, I.Ok r) ∧
  ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
    ∀ b ∈ bs, ∀ q ∈ startCands r, q.1 = __eo_to_smt c →
      let p := pathsSemP (pathsOf r) (semTargets r) pre
      clashK (p.withNorm (p.under (__eo_to_smt b))) = true ∨
        ∃ I ∈ Is, ∃ g fi, (g, fi) ∈ I.sites ∧ (∀ st ∈ I.sts, st ∈ pre) ∧ __eo_to_smt b = I.w g ∧
          ∃ j ∈ candsOf (startCands r) (semTargets r) pre, j.1 = I.w I.start ∧
            smtHead I.lhs = smtHead j.2 ∧ paramsB I.e.params (smtArgs j.2) = true ∧
            (∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x)) ∧
            (q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)

/-- **The merged sites of the instances are accepted**: for each `Enables` step of a target that means its calls,
each blocker `b`, each candidate call `q` and each site of the instance that the blocker and the call print
(`PrintedThroughViews`), at the merged site (`MSite`, what
`bodySites_msite` gives), `reachedBy` finds `q` under any literals that extend those of `b` without a clash (as at a
site of the paths, `reachedBy_of_site_ext`; a guard below the site's keeps it, `MSite.desc`), or the check of merged
calls accepts `q` under the literals of `b` (`MergedAt`). `mergedSite_of_site` gives the sites of the paths. -/
def MergedSiteOk (r : TermSteps) (I : PrintedInstance) : Prop :=
  ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
    ∀ b ∈ bs, ∀ q ∈ startCands r, q.1 = __eo_to_smt c → ∀ g fi, (g, fi) ∈ I.sites →
      (∀ st ∈ I.sts, st ∈ pre) → __eo_to_smt b = I.w g →
      ∀ j ∈ candsOf (startCands r) (semTargets r) pre, j.1 = I.w I.start →
        smtHead I.lhs = smtHead j.2 → paramsB I.e.params (smtArgs j.2) = true →
        (∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x)) →
        (q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi) →
      let p := pathsSemP (pathsOf r) (semTargets r) pre
      MSite I.o I.start I.e₀ I.run.2.clauses g fi →
        (∀ K', (∀ l ∈ p.withNorm (p.under (__eo_to_smt b)), l ∈ K') → clashK K' = false →
          reachedBy p.eqs p.base p.alls ((candsOf (startCands r) (semTargets r) pre) ++
            (candsOf (startCands r) (semTargets r) pre).map fun j => (j.1, p.normCall j.2)) K' q.2 = true) ∨
        MergedAt (condSrcOf r) p (candsOf (startCands r) (semTargets r) pre) (p.withNorm (p.under (__eo_to_smt b))) q.2

/-- `MergedSiteOk` of each instance that is printed (`PrintedInstance.Ok`). -/
def MergedSitesOk (r : TermSteps) (Is : List PrintedInstance) : Prop := ∀ I ∈ Is, I.Ok r → MergedSiteOk r I

/-- **The `Enables` steps of the calls hold of a certificate printed from the generator's templates**, where
the conditions and calls of the bodies of its instances are kept, and their merged sites accepted. -/
theorem enablesSemBP_of_printed {r : TermSteps} {Is : List PrintedInstance} (hp : PrintedThroughViews r Is)
    (hm : MergedSitesOk r Is)
    (hR : ∀ I ∈ Is, ArgRunHyp I.o)
    (hRp : ∀ I ∈ Is, LetsTame.ReplHyp I.o) (hfr : ∀ I ∈ Is, FreshBelow I.o I.next I.e₀)
    (hD : ∀ I ∈ Is, Tame I.o I.e₀ → Deep I.e₀) :
    ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
      enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true := by
  intro pre c bs post he hc
  unfold enablesSemBP
  refine enablesSemBQ_of_reached _ _ _ _ c bs fun b hb q hq hqc => ?_
  rcases hp.2 pre c bs post he hc b hb q hq hqc with h | ⟨I, hI, g, fi, hs, hsts, hbg, j, hj, hj1, hh, hpb, hσ, hq2⟩
  · exact .inl h
  have ok := hp.1 I hI
  have hms : MSite I.o I.start I.e₀ I.run.2.clauses g fi :=
    bodySites_msite_at ok.hyp (hR I hI).choose_spec.choose_spec.1 (hR I hI).choose_spec.choose_spec.2 (hRp I hI)
      (ok.tame.imp id fun h => ⟨h.relax, hD I hI h⟩) I.next (hfr I hI) I.fuel ok.fuelOk _ hs
  rcases hm I hI ok pre c bs post he hc b hb q hq hqc g fi hs hsts hbg j hj hj1 hh hpb hσ hq2 hms with hr | hM
  · by_cases hcl : clashK ((pathsSemP (pathsOf r) (semTargets r) pre).withNorm
        ((pathsSemP (pathsOf r) (semTargets r) pre).under (__eo_to_smt b))) = true
    · exact .inl hcl
    · exact .inr (.inr (hr _ (fun _ h => h) (by simpa using hcl)))
  · exact .inr (.inl hM)

end Sites

end Inox.Rules.Coverage.Gen
