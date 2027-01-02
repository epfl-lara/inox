/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorAccept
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
# The paths as the checker reads them: with the blockers inside expanded

The checker reads the definition of a local symbol of an instance as its meaning, with the local symbols that
the meaning mentions replaced by their own meanings (`Meanings.meanings`): an instance that prints the row
`(= b!12 (and b!13 (not (= x!0 0))))` of a path under `b!13`, whose own row is `(= b!13 (and start!1 (>= x!0 0)))`,
gives the step `(define b!12 (and (and start!1 (>= x!0 0)) (not (= x!0 0))))`
(`smtlib3/partial-operations/error-is-infeasible`). So the rows of the check are those of the generator seen
through two views: `w`, which names the blocker of the row, and `v`, which expands the blockers that the row
mentions (`v b = v (and g c)`), and agrees with `w` on the start of the run, which the instance doesn't define.

Then no walk along the definitions is needed: one round of `closeK` on the blocker of a site gives the literals of
its expanded definition, which hold of every row above it (`holds_of_pathLits`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

section
variable {o : Ops} {w v : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)}

/-- The literals of a constant, true, are that constant. -/
theorem holds_of_const_mem {s : native_String} {T : SmtType} (h : (.UConst s T, true) ∈ K) :
    Holds K (.UConst s T) :=
  .lits fun l hl => by
    simp only [lits, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact h
    · simp at hl

/-- **Each row above a path holds where its expanded blocker does**: where `v` expands each blocker of a row to
the row's definition, the literals that make `v g` hold make the expanded start hold, and the condition of
each row of the path. -/
theorem holds_of_pathLits (hF : NoFalse K) (hv : Homo v) {start : SmtTerm} {P : List PathRow}
    (hexp : ∀ b g c t, (b, g, c, t) ∈ P → v b = v (andC [g, c]))
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) (hg : Holds K (v g)) :
    Holds K (v start) ∧ ∀ l ∈ L, ∃ b g' c t extra, (b, g', c, t) ∈ P ∧ Origin o c extra ∧ l ∈ extra ∧
      Holds K (v c) := by
  induction hp with
  | start => exact ⟨hg, by simp⟩
  | @step g' b cond t L' extra _ hr hor ih =>
    rw [hexp _ _ _ _ hr] at hg
    obtain ⟨hg', hc⟩ := holds_path hF hv hg
    obtain ⟨hs, hL⟩ := ih hg'
    refine ⟨hs, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact hL l hl
    · exact ⟨b, g', cond, t, extra, hr, hor, hl, hc⟩

/-- **One round of `closeK` on the blocker of a site makes its expanded blocker hold**: the blocker is the start,
which the literals have, or that of a row, whose definition is the expanded blocker. -/
theorem holds_of_closeK {start : SmtTerm} {P : List PathRow} {defs : List (SmtTerm × SmtTerm)}
    (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, v (andC [g, c])) ∈ defs)
    (hexp : ∀ b g c t, (b, g, c, t) ∈ P → v b = v (andC [g, c]))
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) :
    ∀ N X, defs.length ≤ N → (w g, true) ∈ X → (∀ l ∈ closeK defs N X, l ∈ K) → Holds K (v g) := by
  intro N X hN hg hX
  cases hp with
  | start =>
    obtain ⟨s, T, hs⟩ := hsc
    rw [hvs, hs]
    rw [hs] at hg
    exact holds_of_const_mem (hX _ (closeK_sub defs N _ hg))
  | step _ hr _ =>
    have := List.length_pos_of_mem (hrow _ _ _ _ hr)
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [hexp _ _ _ _ hr]
    exact .lits fun l hl => hX l (closeK_def defs hg (hrow _ _ _ _ hr) n l (closeK_sub defs n l hl))

/-- The same, under the literals that the check makes of the blocker (`Paths.under`, `Paths.withNorm`). -/
theorem holds_of_under (p : Paths) {start : SmtTerm} {P : List PathRow}
    (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, v (andC [g, c])) ∈ p.defs)
    (hexp : ∀ b g c t, (b, g, c, t) ∈ P → v b = v (andC [g, c]))
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) :
    Holds (p.withNorm (p.under (w g))) (v g) :=
  holds_of_closeK hvs hsc (fun b g c t h => List.mem_append_left _ (hrow b g c t h)) hexp hp _ _
    (by simp) (by unfold lits; exact List.mem_cons_self)
    fun l hl => withNorm_sub p _ l (under_sub p _ l hl)

/-- **The literals that the check makes of the blocker of a site make the start of the run true.** -/
theorem start_mem_under (p : Paths) {g : SmtTerm} (hF : NoFalse (p.withNorm (p.under (w g)))) (hv : Homo v)
    {start : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, v (andC [g, c])) ∈ p.defs)
    (hexp : ∀ b g c t, (b, g, c, t) ∈ P → v b = v (andC [g, c]))
    {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) :
    (w start, true) ∈ p.withNorm (p.under (w g)) := by
  have h := (holds_of_pathLits hF hv hexp hp (holds_of_under p hvs hsc hrow hexp hp)).1
  obtain ⟨s, T, hs⟩ := hsc
  rw [hvs, hs] at h
  rw [hs]
  exact holds_const h

/-- **The check decides the conditions of the path of a site**, seen through the expanding view `v`, where they
are linked to the generator's forms (`LinkedIn`). -/
theorem dec_of_under_exp (p : Paths) {g : SmtTerm} (hF : NoFalse (p.withNorm (p.under (w g)))) (hv : Homo v)
    {start : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, v (andC [g, c])) ∈ p.defs)
    (hexp : ∀ b g c t, (b, g, c, t) ∈ P → v b = v (andC [g, c]))
    {L U : List (SmtTerm × Bool)}
    (hlink : ∀ b g' c t extra, (b, g', c, t) ∈ P → Origin o c extra → LinkedIn (p.withNorm (p.under (w g))) v U c extra)
    (hp : PathLits o start P g L) :
    ∀ l ∈ L, l ∈ U → Dec (p.withNorm (p.under (w g))) (v (plainOf l.1)) l.2 := by
  intro l hl hu
  obtain ⟨b, g', c, t, extra, hr, hor, hle, hc⟩ :=
    (holds_of_pathLits hF hv hexp hp (holds_of_under p hvs hsc hrow hexp hp)).2 l hl
  exact hlink _ _ _ _ _ hr hor hc l hle hu

end

/-- **A site, under literals that extend those that the check makes of its blocker**, with the rows expanded:
where the literals `K'` contain those of `under (w g)` and don't clash, `red` under them gives the conditions of
the way to the call their values. -/
theorem site_red_ext {o : Ops} (hO : Hyp o) (p : Paths) {w v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    {K' : List (SmtTerm × Bool)} (hK : ∀ l ∈ p.withNorm (p.under (w g)), l ∈ K') (hcl : clashK K' = false)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, v (andC [g', c])) ∈ p.defs)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀) (hs : Site o start e₀ P g fi) :
    ∃ L s, (∀ x b, (x, b) ∈ L → red K' (v (plainOf x)) = .Boolean b) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) := by
  have hF : NoFalse (p.withNorm (p.under (w g))) := fun hm => noFalse_of_clashK hcl (hK _ hm)
  obtain ⟨L, s, hL, hwi, hc, as, has, hfi⟩ := hs
  obtain ⟨f, a, rfl, hf⟩ := hO.callApp s hc
  obtain ⟨U, hU, hwu⟩ := Within.used hwi
  have hlink : ∀ b g' c t extra, (b, g', c, t) ∈ P → Origin o c extra →
      LinkedIn (p.withNorm (p.under (w g))) v U c extra := fun _ _ c _ extra _ ho =>
    linkedIn_of_kept hO hF hv ((hkept L _ hwi hc).1 U hwu) c extra ho
  refine ⟨U, _, fun x b hx => red_of_dec_clash hcl
    ((dec_of_under_exp p hF hv hvs hsc hrow hexp hlink hL (x, b) (hU _ hx) hx).mono hK), hwu.within.reach hf, hc,
    ⟨L, hwi⟩, fun hk hu => ?_⟩
  rw [hfi, site_call_keep has hk, plainOf_unmarked hu]

/-- **A site, under the literals that the check makes of its blocker**, with the rows expanded: `site_red_kept`
through the two views. -/
theorem site_red_exp {o : Ops} (hO : Hyp o) (p : Paths) {w v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    (hcl : clashK (p.withNorm (p.under (w g))) = false)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, v (andC [g', c])) ∈ p.defs)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀) (hs : Site o start e₀ P g fi) :
    ∃ L s, (∀ x b, (x, b) ∈ L → red (p.withNorm (p.under (w g))) (v (plainOf x)) = .Boolean b) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) :=
  site_red_ext hO p hv hvs hsc (fun _ h => h) hcl hrow hexp hkept hs

/-- **A site is reached under literals that extend those that the check makes of its blocker** (`site_red_ext`):
where they don't clash, `reachedBy` finds the call `cq` that the site gives at the arguments of the call `j` of
`J` that guards its template, with any more pairs of activation literals and calls. -/
theorem reachedBy_of_site_ext {o : Ops} (hO : Hyp o) (p : Paths) {w v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    {K' : List (SmtTerm × Bool)} (hK : ∀ l ∈ p.withNorm (p.under (w g)), l ∈ K') (hcl : clashK K' = false)
    {J : List (SmtTerm × SmtTerm)} {j : SmtTerm × SmtTerm} (hj : j ∈ J) (hj1 : j.1 = w start)
    {e : Equation} (he : e ∈ p.eqs) {lhs : SmtTerm} (het : __eo_to_smt e.term = .eq lhs (plainOf e₀))
    (hh : smtHead lhs = smtHead j.2) (hpb : paramsB e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn e₀ x → substSmt (bindParams e.params (smtArgs j.2)) (plainOf x) = v (plainOf x))
    {cq : SmtTerm} (hq2 : cq = substSmt (bindParams e.params (smtArgs j.2)) fi)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, v (andC [g', c])) ∈ p.defs)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀) (hs : Site o start e₀ P g fi) :
    reachedBy p.eqs p.base p.alls J K' cq = true := by
  have hF : NoFalse (p.withNorm (p.under (w g))) := fun hm => noFalse_of_clashK hcl (hK _ hm)
  have hk : known K' j.1 = some true := by
    obtain ⟨L, s, hL, _⟩ := hs
    rw [hj1]
    exact known_of_mem_clash hcl (hK _ (start_mem_under p hF hv hvs hsc hrow hexp hL))
  obtain ⟨L, s, hred, hr, hc, ⟨L', hwi⟩, hfi⟩ := site_red_ext hO p hv hvs hsc hK hcl hrow hexp hkept hs
  obtain ⟨-, hk', hu⟩ := hkept L' s hwi hc
  obtain ⟨L'', hL'', hr''⟩ := hr.sub
  refine reachedBy_of_body _ _ _ hj hk ?_
  rw [hq2, hfi hk' hu]
  exact reachesBody_of_reach he het hh hpb
    (fun x y hx => by rw [hσ x (hL'' _ hx).2]; exact hred x y (hL'' _ hx).1) hr''

/-- **The Enables check accepts the calls that the generator's sites give, with the rows expanded**:
`enablesSemBQ_of_sites` where the check's definition of the blocker of each row is the row seen through the
expanding view `v` (`v b = v (and g c)`), which agrees with the naming view `w` on the start. The parameters of
`j` need to agree with `v` only on the subterms of the body, whose conditions are all that reaching the site
consults (`Reach.sub`). -/
theorem enablesSemBQ_of_sites_exp (sc : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      let K := p.withNorm (p.under (__eo_to_smt b))
      clashK K = true ∨ MergedAt sc p J K q.2 ∨
        ∃ (o : Ops) (w v : SmtTerm → SmtTerm) (start e₀ g fi : SmtTerm) (P : List PathRow) (j : SmtTerm × SmtTerm)
          (e : Equation) (lhs : SmtTerm),
          Hyp o ∧ Homo v ∧ v start = w start ∧ (∃ s T, w start = .UConst s T) ∧
          __eo_to_smt b = w g ∧ j ∈ J ∧ j.1 = w start ∧
          e ∈ p.eqs ∧ __eo_to_smt e.term = .eq lhs (plainOf e₀) ∧ smtHead lhs = smtHead j.2 ∧
          paramsB e.params (smtArgs j.2) = true ∧
          (∀ x, SubIn e₀ x → substSmt (bindParams e.params (smtArgs j.2)) (plainOf x) = v (plainOf x)) ∧
          q.2 = substSmt (bindParams e.params (smtArgs j.2)) fi ∧
          (∀ b g' c t, (b, g', c, t) ∈ P → (w b, v (andC [g', c])) ∈ p.defs) ∧
          (∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c])) ∧
          KeptConds o e₀ ∧ KeptCalls o e₀ ∧ Site o start e₀ P g fi) :
    enablesSemBQ sc p J cands c bs = true := by
  refine enablesSemBQ_of_reach sc p J cands c bs fun b hb q hq hqc => ?_
  rcases h b hb q hq hqc with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨o, w, v, start, e₀, g, fi, P, j, e, lhs, hO, hv, hvs, hsc, hbg, hj, hj1, he, het, hh, hpb, hσ, hq2,
    hrow, hexp, hkept, hcalls, hs⟩ := h
  by_cases hcl : clashK (p.withNorm (p.under (__eo_to_smt b))) = true
  · exact .inl hcl
  have hcl' : clashK (p.withNorm (p.under (__eo_to_smt b))) = false := by simpa using hcl
  rw [hbg] at hcl'
  refine .inr (.inr ⟨j, hj, ?_, e, he, lhs, e₀, het, hh, hpb, ?_⟩)
  · -- the activation of `j` is known true: the path of the site goes back to `start`
    obtain ⟨L, s, hL, _⟩ := hs
    rw [hbg, hj1]
    exact known_of_mem_clash hcl' (start_mem_under p (noFalse_of_clashK hcl') hv hvs hsc hrow hexp hL)
  · rw [hbg]
    obtain ⟨L, s, hred, hr, hc, ⟨L', hwi⟩, hfi⟩ := site_red_exp hO p hv hvs hsc hcl' hrow hexp (keptWays_of_kept hkept hcalls) hs
    obtain ⟨hk, hu⟩ := hcalls L' s hwi hc
    obtain ⟨L'', hL'', hr''⟩ := hr.sub
    refine ⟨L'', plainOf s, fun x y hx => by rw [hσ x (hL'' _ hx).2]; exact hred x y (hL'' _ hx).1, hr'', ?_⟩
    rw [hq2, hfi hk hu]

/-- **The certificate prints the paths of the template of a body through the two views**: each row `(b, g, c)` of
the model is a `define` step of `w b` as the row seen through `v`, which expands each blocker to its row. -/
structure PrintedExp (w v : SmtTerm → SmtTerm) (c : Clauses) (sts : List Extend.Step) : Prop where
  paths : ∀ x ∈ c.paths, ∃ B R, Extend.Step.define B R ∈ sts ∧ __eo_to_smt B = w x.1 ∧
    __eo_to_smt R = v (andC [x.2.1, x.2.2.1])
  exp : ∀ x ∈ c.paths, v x.1 = v (andC [x.2.1, x.2.2.1])
  /-- the meanings of the symbols (`G.meaning`: merged blockers, merged arguments and calls, the results of
  conditionals, …) are printed by `define` steps, the meaning expanded (the checker reads them from the
  template's meanings, not from the guarded clauses, which are facts) -/
  means : ∀ x ∈ mergedMeanings c, ∃ B R, Extend.Step.define B R ∈ sts ∧ __eo_to_smt B = w x.1 ∧ __eo_to_smt R = v x.2
  /-- `v` expands each symbol that has a meaning to it -/
  mexp : ∀ x ∈ mergedMeanings c, v x.1 = v x.2

/-- The definitions of the rows, among the steps before a target, are those that the check reads (`doneDefs`). -/
theorem defs_of_printedExp {w v : SmtTerm → SmtTerm} {c : Clauses} {sts done : List Extend.Step}
    (h : PrintedExp w v c sts) (hd : ∀ st ∈ sts, st ∈ done) :
    ∀ b g cond t, (b, g, cond, t) ∈ c.paths → (w b, v (andC [g, cond])) ∈ doneDefs done := by
  intro b g cond t hx
  obtain ⟨B, R, hs, hB, hR⟩ := h.paths _ hx
  refine List.mem_filterMap.mpr ⟨_, hd _ hs, ?_⟩
  simp [hB, hR]

/-- The definitions of the meanings, among the steps before a target, are those that the check reads
(`doneDefs`). -/
theorem means_of_printedExp {w v : SmtTerm → SmtTerm} {c : Clauses} {sts done : List Extend.Step}
    (h : PrintedExp w v c sts) (hd : ∀ st ∈ sts, st ∈ done) :
    ∀ x m, (x, m) ∈ mergedMeanings c → (w x, v m) ∈ doneDefs done := by
  intro x m hx
  obtain ⟨B, R, hs, hB, hR⟩ := h.means _ hx
  refine List.mem_filterMap.mpr ⟨_, hd _ hs, ?_⟩
  simp [hB, hR]

/-- **The Enables check accepts the calls of the printed templates of bodies**, with the rows as the check reads
them (`PrintedExp`): `enablesSemBQ_of_sites_exp` where the paths are those that the check reads of the steps before
the target, and the site is one that the generator lists for the body (`bodySites`). -/
theorem enablesSemBQ_of_body_exp (sc : CondSrc) (p0 : Paths) (cyc : List SmtTerm) (done : List Extend.Step)
    (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term) (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      let K := (pathsSemP p0 cyc done).withNorm ((pathsSemP p0 cyc done).under (__eo_to_smt b))
      clashK K = true ∨ MergedAt sc (pathsSemP p0 cyc done) J K q.2 ∨
        ∃ (o : Ops) (w v : SmtTerm → SmtTerm) (start call e₀ g fi : SmtTerm) (failing : Bool) (next fuel : Nat)
          (sts : List Extend.Step) (j : SmtTerm × SmtTerm) (e : Equation) (lhs : SmtTerm),
          Hyp o ∧ ArgRunHyp o ∧ LetsTame.ReplHyp o ∧ FreshBelow o next e₀ ∧ Sites.FuelOk o e₀ fuel ∧
          ((NoCall o e₀ ∧ LetsOk o e₀) ∨ (Tame o e₀ ∧ Deep e₀)) ∧
          PrintedExp w v (genBody o start call e₀ failing next fuel).1 sts ∧ (∀ st ∈ sts, st ∈ done) ∧
          (g, fi) ∈ bodySites o start ((rec o fuel start [] e₀ none).run { next }).1
            ((rec o fuel start [] e₀ none).run { next }).2.clauses ∧
          (MSite o start e₀ ((rec o fuel start [] e₀ none).run { next }).2.clauses g fi →
            Site o start e₀ ((rec o fuel start [] e₀ none).run { next }).2.clauses.paths g fi ∨
              MergedAt sc (pathsSemP p0 cyc done) J K q.2) ∧
          Homo v ∧ v start = w start ∧ (∃ s T, w start = .UConst s T) ∧
          __eo_to_smt b = w g ∧ j ∈ J ∧ j.1 = w start ∧
          e ∈ p0.eqs ∧ __eo_to_smt e.term = .eq lhs (plainOf e₀) ∧ smtHead lhs = smtHead j.2 ∧
          paramsB e.params (smtArgs j.2) = true ∧
          (∀ x, SubIn e₀ x → substSmt (bindParams e.params (smtArgs j.2)) (plainOf x) = v (plainOf x)) ∧
          q.2 = substSmt (bindParams e.params (smtArgs j.2)) fi ∧
          KeptConds o e₀ ∧ KeptCalls o e₀) :
    enablesSemBQ sc (pathsSemP p0 cyc done) J cands c bs = true := by
  refine enablesSemBQ_of_sites_exp sc _ J cands c bs fun b hb q hq hqc => ?_
  rcases h b hb q hq hqc with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨o, w, v, start, call, e₀, g, fi, failing, next, fuel, sts, j, e, lhs, hO, hR, hRp, hfr, hfu, he, hpr, hd, hsite, hm, hv, hvs, hsc,
    hbg, hj, hj1, hee, het, hh, hpb, hσ, hq2, hkept, hcalls⟩ := h
  rcases hm (bodySites_msite_at hO hR.choose_spec.choose_spec.1 hR.choose_spec.choose_spec.2 hRp (he.imp id fun h => ⟨h.1.relax, h.2⟩) next hfr fuel hfu _ hsite) with hA | hM
  swap
  · exact .inr (.inl hM)
  refine .inr (.inr ⟨o, w, v, start, e₀, g, fi, _, j, e, lhs, hO, hv, hvs, hsc, hbg, hj, hj1, hee, het, hh, hpb, hσ, hq2,
    ?_, ?_, hkept, hcalls, hA⟩)
  · intro b' g' c' t' hr
    exact defs_of_printedExp hpr hd b' g' c' t' (by rw [genBody_paths]; exact hr)
  · intro b' g' c' t' hr
    exact hpr.exp _ (by rw [genBody_paths]; exact hr)

end Sites

end Inox.Rules.Coverage.Gen
