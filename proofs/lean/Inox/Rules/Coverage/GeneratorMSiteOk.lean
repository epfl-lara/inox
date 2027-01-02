/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorEnables
public import Inox.Rules.Coverage.GeneratorPicks
public import Inox.Rules.Coverage.GeneratorSiteRepl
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
# The check accepts the calls at merged sites: the sites that aren't merged

`MergedSiteOk` asks, of each call of a printed instance at a merged site (`MSite`), that it is the call at a site
of the paths (`Site`) or that the check of merged calls accepts it (`MergedAt`). This file does the sites of the
generator's paths (`MSite.site`), whose candidate is the site's call at the parameters or through the naming view
(`site_w_eq`); the merged ones (`MSite.pick`, `MSite.merge`) are L4 and L5 of the plan.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- The sites of the paths up to the replacement of lets (`SiteA`) are sites (`Site`): what the lemmas on merged
sites ask of the sites that aren't merged. `siteAIsSite_of_kept` gives it from `AsmFree` and `KeptWays`, the
ways to the calls of the body kept (`SiteA.site_of_kept`). -/
def SiteAIsSite (I : PrintedInstance) : Prop :=
  ∀ g fi, SiteA I.o I.start I.e₀ I.run.2.clauses.paths g fi → Site I.o I.start I.e₀ I.run.2.clauses.paths g fi

theorem siteAIsSite_of_kept {I : PrintedInstance} (hA : AsmFree I.o I.e₀) (hkept : KeptWays I.o I.e₀) :
    SiteAIsSite I :=
  fun _ _ h => h.site_of_kept hA hkept

/-- **A site, under literals that make its guard hold**, seen through the expanding view, and don't clash: `red`
under them gives the conditions of the way to the call their values (`site_red_ext`, which has the literals of the
guard's own blocker; here any that make it hold, as those of a guard below it do, `MSite.desc`). -/
theorem site_red_hold {o : Ops} (hO : Hyp o) {v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} {K' : List (SmtTerm × Bool)} (hg : Holds K' (v g))
    (hcl : clashK K' = false)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀) (hs : Site o start e₀ P g fi) :
    Holds K' (v start) ∧ ∃ L s, (∀ x b, (x, b) ∈ L → red K' (v (plainOf x)) = .Boolean b) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) := by
  have hF : NoFalse K' := noFalse_of_clashK hcl
  obtain ⟨L, s, hL, hwi, hc, as, has, hfi⟩ := hs
  obtain ⟨f, a, rfl, hf⟩ := hO.callApp s hc
  obtain ⟨U, hU, hwu⟩ := Within.used hwi
  have hpl := holds_of_pathLits hF hv hexp hL hg
  refine ⟨hpl.1, U, _, fun x b hx => red_of_dec_clash hcl ?_, hwu.within.reach hf, hc, ⟨L, hwi⟩, fun hk hu => ?_⟩
  · obtain ⟨b', g', c, t, extra, hr, hor, hle, hhc⟩ := hpl.2 (x, b) (hU _ hx)
    exact linkedIn_of_kept hO hF hv ((hkept L _ hwi hc).1 U hwu) c extra hor hhc
      (x, b) hle hx
  · rw [hfi, site_call_keep has hk, plainOf_unmarked hu]

/-- **A site is reached under literals that make its guard hold** and don't clash (`reachedBy_of_site_ext`, for
any such literals). -/
theorem reachedBy_of_site_hold {o : Ops} (hO : Hyp o) (p : Paths) {w v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    {K' : List (SmtTerm × Bool)} (hg : Holds K' (v g)) (hcl : clashK K' = false)
    {J : List (SmtTerm × SmtTerm)} {j : SmtTerm × SmtTerm} (hj : j ∈ J) (hj1 : j.1 = w start)
    {e : Equation} (he : e ∈ p.eqs) {lhs : SmtTerm} (het : __eo_to_smt e.term = .eq lhs (plainOf e₀))
    (hh : smtHead lhs = smtHead j.2) (hpb : paramsB e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn e₀ x → substSmt (bindParams e.params (smtArgs j.2)) (plainOf x) = v (plainOf x))
    {cq : SmtTerm} (hq2 : cq = substSmt (bindParams e.params (smtArgs j.2)) fi)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀) (hs : Site o start e₀ P g fi) :
    reachedBy p.eqs p.base p.alls J K' cq = true := by
  obtain ⟨hst, L, s, hred, hr, hc, ⟨L', hwi⟩, hfi⟩ := site_red_hold hO hv hg hcl hexp hkept hs
  have hk : known K' j.1 = some true := by
    obtain ⟨s', T, hs'⟩ := hsc
    rw [hvs, hs'] at hst
    rw [hj1, hs']
    exact known_of_mem_clash hcl (holds_const hst)
  obtain ⟨-, hk', hu⟩ := hkept L' s hwi hc
  obtain ⟨L'', hL'', hr''⟩ := hr.sub
  refine reachedBy_of_body _ _ _ hj hk ?_
  rw [hq2, hfi hk' hu]
  exact reachesBody_of_reach he het hh hpb
    (fun x y hx => by rw [hσ x (hL'' _ hx).2]; exact hred x y (hL'' _ hx).1) hr''

/-- **The conclusion of `MergedSiteOk` at a site of the paths**: where the literals of the blocker clash the check
of merged calls accepts the call (`MergedAt`), and else a candidate through the naming view is the site's call at
the parameters (`site_w_eq`). -/
theorem mergedSite_of_site {r : TermSteps} {I : PrintedInstance} (ok : I.Ok r) {pre : List Extend.Step}
    (hsts : ∀ st ∈ I.sts, st ∈ pre) (hkept : KeptWays I.o I.e₀)
    (hwv : ∀ L s, Within L true I.e₀ s → I.w (plainOf s) = I.v (plainOf s))
    {b : Eo.Term} {q j : SmtTerm × SmtTerm} {g fi : SmtTerm} (hbg : __eo_to_smt b = I.w g)
    (hj : j ∈ candsOf (startCands r) (semTargets r) pre) (hj1 : j.1 = I.w I.start)
    (hh : smtHead I.lhs = smtHead j.2) (hpb : paramsB I.e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x))
    (hq : q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)
    (hs : Site I.o I.start I.e₀ I.run.2.clauses.paths g fi) :
    let p := pathsSemP (pathsOf r) (semTargets r) pre
    (∀ K', (∀ l ∈ p.withNorm (p.under (__eo_to_smt b)), l ∈ K') → clashK K' = false →
      reachedBy p.eqs p.base p.alls ((candsOf (startCands r) (semTargets r) pre) ++
        (candsOf (startCands r) (semTargets r) pre).map fun j => (j.1, p.normCall j.2)) K' q.2 = true) ∨
      MergedAt (condSrcOf r) p (candsOf (startCands r) (semTargets r) pre) (p.withNorm (p.under (__eo_to_smt b)))
        q.2 := by
  intro p
  by_cases hcl : clashK (p.withNorm (p.under (__eo_to_smt b))) = true
  · refine .inr ?_
    unfold MergedAt
    simp only [reachedInCases, hcl, Bool.true_or]
  have hcl : clashK (p.withNorm (p.under (I.w g))) = false := by rw [← hbg]; simpa using hcl
  have hrow := fun b' g' c' t' hr =>
    defs_of_printedExp ok.printed hsts b' g' c' t' (by rw [genBody_paths]; exact hr)
  have hexp := fun b' g' c' t' hr => ok.printed.exp (b', g', c', t') (by rw [genBody_paths]; exact hr)
  have hq2 : q.2 = substSmt (I.σ j) fi := by
    rcases hq with hq | hq
    · exact hq
    rw [hq]
    exact site_w_eq ok.hyp p ok.homo ok.vstart ok.start hcl hrow hexp hkept hwv hσ hs
  refine .inl fun K' hK hcl' => ?_
  rw [hbg] at hK
  exact reachedBy_of_site_ext ok.hyp p ok.homo ok.vstart ok.start hK hcl' (List.mem_append_left _ hj) hj1 ok.eq
    ok.term hh hpb hσ hq2 hrow hexp hkept hs

/-- **The literals that the check makes of the blocker of a row make the row hold**, seen through the expanding
view. -/
theorem holds_under_row (p : Paths) {w v : SmtTerm → SmtTerm} {b r : SmtTerm} (hrow : (w b, r) ∈ p.defs)
    (hexp : v b = r) : Holds (p.withNorm (p.under (w b))) (v b) := by
  have hlen := List.length_pos_of_mem (List.mem_append_left p.ones hrow)
  obtain ⟨n, hn⟩ : ∃ n, p.defs.length + p.ones.length = n + 1 := ⟨p.defs.length + p.ones.length - 1, by
    rw [List.length_append] at hlen; omega⟩
  rw [hexp]
  refine .lits fun l hl => withNorm_sub p _ l (under_sub p _ l ?_)
  rw [hn]
  exact closeK_def (defs := p.defs ++ p.ones) (by unfold lits; exact List.mem_cons_self)
    (List.mem_append_left _ hrow) n l (closeK_sub _ n l hl)

/-- **The conclusion of `MergedSiteOk` at a site below a guard** (`MSite.desc`): where the literals of the guard `b`
make it hold (`hb`, as `holds_under_row` gives for the blocker of a row) and make one blocker of each merged blocker
that holds hold (`hm`), they make the guard `g` of the site hold, and the call is reached under any literals that
extend them without a clash. -/
theorem mergedSite_of_desc {r : TermSteps} {I : PrintedInstance} (ok : I.Ok r) {pre : List Extend.Step}
    (hkept : KeptWays I.o I.e₀)
    (hwv : ∀ L s, Within L true I.e₀ s → I.w (plainOf s) = I.v (plainOf s))
    {b : Eo.Term} {q j : SmtTerm × SmtTerm} {g b' fi : SmtTerm} (hbg : __eo_to_smt b = I.w b')
    (hj : j ∈ candsOf (startCands r) (semTargets r) pre) (hj1 : j.1 = I.w I.start)
    (hh : smtHead I.lhs = smtHead j.2) (hpb : paramsB I.e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x))
    (hq : q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)
    (hb : let p := pathsSemP (pathsOf r) (semTargets r) pre; Holds (p.withNorm (p.under (I.w b'))) (I.v b'))
    (hm : ∀ K', (∀ l ∈ (pathsSemP (pathsOf r) (semTargets r) pre).withNorm
        ((pathsSemP (pathsOf r) (semTargets r) pre).under (I.w b')), l ∈ K') → clashK K' = false →
      ∀ bm bl t, (.eq (orC bl) bm, t) ∈ I.run.2.clauses.defs → Holds K' (I.v bm) → ∃ b ∈ bl, Holds K' (I.v b))
    (hth : Through I.run.2.clauses g b') (hs : Site I.o I.start I.e₀ I.run.2.clauses.paths g fi) :
    let p := pathsSemP (pathsOf r) (semTargets r) pre
    ∀ K', (∀ l ∈ p.withNorm (p.under (__eo_to_smt b)), l ∈ K') → clashK K' = false →
      reachedBy p.eqs p.base p.alls ((candsOf (startCands r) (semTargets r) pre) ++
        (candsOf (startCands r) (semTargets r) pre).map fun j => (j.1, p.normCall j.2)) K' q.2 = true := by
  intro p K' hK hcl
  rw [hbg] at hK
  have hexp := fun b' g' c' t' hr => ok.printed.exp (b', g', c', t') (by rw [genBody_paths]; exact hr)
  have hg : Holds K' (I.v g) :=
    holds_of_through (noFalse_of_clashK hcl) ok.homo hexp
      (hm K' hK hcl) hth (holds_mono hK hb)
  have hq2 : q.2 = substSmt (I.σ j) fi := by
    rcases hq with hq | hq
    · exact hq
    obtain ⟨-, L, s, -, -, hc, ⟨L', hwi⟩, hfi⟩ := site_red_hold ok.hyp ok.homo hg hcl hexp hkept hs
    obtain ⟨-, hk, hu⟩ := hkept L' s hwi hc
    rw [hq, hfi hk hu, hwv L' s hwi, hσ s (within_subIn hwi)]
  exact reachedBy_of_site_hold ok.hyp p ok.homo ok.vstart ok.start hg hcl (List.mem_append_left _ hj) hj1 ok.eq
    ok.term hh hpb hσ hq2 hexp hkept hs

/-! ### The merged sites: the shape of the check

At a merged blocker `bm`, the literals of the guard make its disjunction hold (`mem_of_holds_or`), and the check
of merged calls accepts where, in each case of the disjunction, the literals clash (a blocker that the guard
excludes, `clashK_of_excl`) or `reachedBy` finds the call with the arguments picked (`pickNorm`) under them. -/

/-- Literals that make a disjunction hold have it. -/
theorem mem_of_holds_or {K : List (SmtTerm × Bool)} {x y : SmtTerm} (h : Holds K (.or x y)) :
    (.or x y, true) ∈ K := by
  cases h with
  | lits h => exact h.self

/-- The leaf of the check of merged calls accepts where its literals clash. -/
theorem mergeLeaf_of_clash (s : CondSrc) (p : Paths) (md : MergeDefs) (J : List (SmtTerm × SmtTerm))
    {K : List (SmtTerm × Bool)} (c : SmtTerm) (h : clashK K = true) : mergeLeaf s p md J K c = true := by
  unfold mergeLeaf; simp only [h, Bool.true_or]

/-- The leaf of the check of merged calls accepts where `reachedBy` finds the call with its arguments picked
under the literals, the calls of `J` too. -/
theorem mergeLeaf_of_reachedBy (s : CondSrc) (p : Paths) (md : MergeDefs) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm)
    (h : reachedBy p.eqs p.base p.alls
      (J ++ J.map fun j => (j.1, Bridge.spine (smtHead j.2) ((smtArgs j.2).map (pickNorm md K))))
      (K ++ K.map fun l => (pickNorm md K l.1, l.2)) (Bridge.spine (smtHead c) ((smtArgs c).map (pickNorm md K))) = true) :
    mergeLeaf s p md J K c = true := by
  unfold mergeLeaf; simp only [h, Bool.true_or, Bool.or_true]

/-- **The check of merged calls accepts at a merged blocker whose disjunction the literals make hold**, where in
each case of it the literals of the case clash, or `reachedBy` finds the picked call under them. -/
theorem mergedAt_of_cases (s : CondSrc) (p : Paths) (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)}
    (c : SmtTerm) {x y : SmtTerm} (hK : Holds K (.or x y))
    (h : ∀ u ∈ orLeaves (.or x y),
      let K' := K ++ p.under u ++ (p.under u).map fun k => (p.norm k.1, k.2)
      clashK K' = true ∨ reachedBy p.eqs p.base p.alls
        (J ++ J.map fun j => (j.1, Bridge.spine (smtHead j.2) ((smtArgs j.2).map (pickNorm p.mergeDefs K'))))
        (K' ++ K'.map fun l => (pickNorm p.mergeDefs K' l.1, l.2))
        (Bridge.spine (smtHead c) ((smtArgs c).map (pickNorm p.mergeDefs K'))) = true) :
    MergedAt s p J K c :=
  mergedAt_of_leaves s p J c (mem_of_holds_or hK) fun u hu => by
    rcases h u hu with h | h
    · exact mergeLeaf_of_clash s p _ J c h
    · exact mergeLeaf_of_reachedBy s p _ J _ c h

end Sites

end Inox.Rules.Coverage.Gen
