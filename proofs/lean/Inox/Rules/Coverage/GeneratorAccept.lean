/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMeanings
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
# The check accepts the calls of the generator's sites

`enablesSemBQ_of_sites` puts `site_red_kept_neg` into `enablesSemBQ_of_reach_neg`: the Enables check accepts a call
target `c` under the blockers `bs` where, for each blocker and each candidate call of `c`, the literals clash,
or the blocker is the image of the blocker of a site of the generator's run on the body of an equation, the
activation of an activated call `j` of the function is the image of the start of the run, and the candidate is
the site's call with the parameters put in place. Its premises are all the generator's facts that are left.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

section
variable {o : Ops} {w : SmtTerm → SmtTerm}

/-- A path goes back, along the definitions, to its start, where the start is a constant through `w`. -/
theorem pathLits_walk_start (hw : Homo w) {start : SmtTerm} {P : List PathRow} {defs : List (SmtTerm × SmtTerm)}
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, w (andC [g, c])) ∈ defs)
    (hconst : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w b = .UConst s T) (hsc : ∃ s T, w start = .UConst s T)
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) :
    ∃ lw, Walk (DefStep defs) (w g) (w start) lw := by
  induction hp with
  | start => exact ⟨[], .nil _⟩
  | @step g' b cond t L' extra hp' hr _ ih =>
    obtain ⟨lw, hlw⟩ := ih
    have hg' : ∃ s T, w g' = .UConst s T := by
      cases hp' with
      | start => exact hsc
      | step _ hr' _ => exact hconst _ _ _ _ hr'
    refine ⟨_, .cons ⟨_, hrow _ _ _ _ hr, fun hF' => ?_⟩ hlw⟩
    obtain ⟨s', T', hs'⟩ := hg'
    have hg := (holds_path hF' hw (.lits fun l hl => hl)).1
    rw [hs'] at hg ⊢
    exact holds_const hg

/-- The literals that `closeK` makes of the blocker of a path make its start true. -/
theorem start_mem_closeK {K : List (SmtTerm × Bool)} (hF : NoFalse K) (hw : Homo w) {start : SmtTerm}
    {P : List PathRow} {defs : List (SmtTerm × SmtTerm)}
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, w (andC [g, c])) ∈ defs)
    (hconst : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w b = .UConst s T) (hsc : ∃ s T, w start = .UConst s T)
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) :
    ∀ N X, defs.length ≤ N → (w g, true) ∈ X → (∀ l ∈ closeK defs N X, l ∈ K) → (w start, true) ∈ K := by
  intro N X hN hg hX
  obtain ⟨lw, hlw⟩ := pathLits_walk_start hw hrow hconst hsc hp
  obtain ⟨lw', hw', hn⟩ := hlw.nodup
  have hkeys : ∀ x ∈ lw', x ∈ defs.map (·.1) := by
    intro x hx
    obtain ⟨_, d, hd, _⟩ := hw'.src x hx
    exact List.mem_map.mpr ⟨_, hd, rfl⟩
  have hlen := (List.nodup_cons.mp hn).2.length_le_of_subset hkeys
  simp only [List.length_map] at hlen
  obtain ⟨n, rfl⟩ : ∃ n, N = lw'.length + n := ⟨N - lw'.length, by omega⟩
  obtain ⟨Y, hY, hYK⟩ := closeK_walk hF hw' n X hg hX
  exact hYK _ (closeK_sub defs n _ hY)

end

/-- Where the literals don't clash, one of them is the value that they give its term. -/
theorem known_of_mem_clash {K : List (SmtTerm × Bool)} (hcl : clashK K = false) {t : SmtTerm} {v : Bool}
    (hm : (t, v) ∈ K) : known K t = some v := by
  obtain ⟨v', hk⟩ := Option.isSome_iff_exists.mp (known_of_mem hm)
  rw [hk]
  cases v <;> cases v' <;> first | rfl | (rw [clashK_of_known hm hk] at hcl; cases hcl)

/-- The calls that a place of `e₀` is at have their arguments kept (`Keep`) and no marks. -/
def KeptCalls (o : Ops) (e₀ : SmtTerm) : Prop :=
  ∀ L s, Within L true e₀ s → o.call s = true → (∀ a ∈ argsOf s, ∀ fs, Keep o fs a) ∧ Unmarked s

/-- **The way to the call `s` of `e₀` is kept**: the literals of each way to it (`WithinU`) are kept (`KeptLit`),
and `s` has its arguments kept whatever the facts, and no marks. It is what a consumer of a site reads of the
site's own call, and no more: the literals of the ways to the other terms of the body, and the other calls, don't
matter to it. The lemmas that only pass it on take it as it is, so that a weaker fact can take its place. -/
def KeptWay (o : Ops) (e₀ s : SmtTerm) : Prop :=
  (∀ U, WithinU U true e₀ s → ∀ l ∈ U, KeptLit o (negClear 1000) l) ∧ (∀ a ∈ argsOf s, ∀ fs, Keep o fs a) ∧
    Unmarked s

/-- The ways to the calls of `e₀` are kept (`KeptWay`), what the sites of `e₀` ask. -/
def KeptWays (o : Ops) (e₀ : SmtTerm) : Prop :=
  ∀ L s, Within L true e₀ s → o.call s = true → KeptWay o e₀ s

theorem keptWays_of_kept {o : Ops} {e₀ : SmtTerm} (h : KeptConds o e₀) (h' : KeptCalls o e₀) : KeptWays o e₀ :=
  fun L s hw hc => ⟨fun U hu => h U s hu, h' L s hw hc⟩

/-- **The Enables check accepts the calls that the generator's sites give**: for each blocker `b` and each
candidate `q` of the target `c`, where the literals that the check makes of `b` don't clash, `b` is the image
through `w` of the blocker `g` of a site of a generator's run from `start` on the body `e₀` of an equation `e`,
whose parameters the arguments of an activated call `j` take (`σ`), `j` is activated by the image of `start`,
`w` agrees with `σ` on the conditions and the candidate is the site's call with the parameters in place. The
premises on the run: the view `w` (`Homo`, fresh blockers and `start` constants, the definitions of the rows
among those of the check), the rows' blockers fresh (`bodyRows_blk`), and the conditions and calls kept. -/
theorem enablesSemBQ_of_sites (sc : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      let K := p.withNorm (p.under (__eo_to_smt b))
      clashK K = true ∨ MergedAt sc p J K q.2 ∨
        ∃ (o : Ops) (w : SmtTerm → SmtTerm) (start e₀ g fi : SmtTerm) (P : List PathRow) (j : SmtTerm × SmtTerm)
          (e : Equation) (lhs : SmtTerm),
          Hyp o ∧ Homo w ∧ (∀ n, ∃ s T, w (o.fresh n "b" .Bool) = .UConst s T) ∧ (∃ s T, w start = .UConst s T) ∧
          __eo_to_smt b = w g ∧ j ∈ J ∧ j.1 = w start ∧
          e ∈ p.eqs ∧ __eo_to_smt e.term = .eq lhs (plainOf e₀) ∧ smtHead lhs = smtHead j.2 ∧
          paramsB e.params (smtArgs j.2) = true ∧
          (∀ x, substSmt (bindParams e.params (smtArgs j.2)) (plainOf x) = w (plainOf x)) ∧
          q.2 = substSmt (bindParams e.params (smtArgs j.2)) fi ∧
          (∀ b g' c t, (b, g', c, t) ∈ P → (w b, w (andC [g', c])) ∈ p.defs) ∧
          (∀ r ∈ P, Blk o r.1) ∧ KeptCondsNeg o e₀ ∧ KeptCalls o e₀ ∧ Site o start e₀ P g fi) :
    enablesSemBQ sc p J cands c bs = true := by
  refine enablesSemBQ_of_reach_neg sc p J cands c bs fun b hb q hq hqc => ?_
  rcases h b hb q hq hqc with h | h | h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  obtain ⟨o, w, start, e₀, g, fi, P, j, e, lhs, hO, hw, hwc, hsc, hbg, hj, hj1, he, het, hh, hpb, hσ, hq2,
    hrow, hblk, hkept, hcalls, hs⟩ := h
  by_cases hcl : clashK (p.withNorm (p.under (__eo_to_smt b))) = true
  · exact .inl hcl
  have hcl' : clashK (p.withNorm (p.under (__eo_to_smt b))) = false := by simpa using hcl
  by_cases hcn : clashK (withNeg (p.withNorm (p.under (__eo_to_smt b)))) = true
  · exact .inr (.inl hcn)
  have hcn' : clashK (withNeg (p.withNorm (p.under (__eo_to_smt b)))) = false := by simpa using hcn
  refine .inr (.inr (.inr ⟨j, hj, ?_, e, he, lhs, e₀, het, hh, hpb, ?_⟩))
  · -- the activation of `j` is known true: the path of the site goes back to `start`
    obtain ⟨L, s, hL, _⟩ := hs
    rw [hbg] at hcl' ⊢
    have hF := noFalse_of_clashK hcl'
    have hm := start_mem_closeK hF hw (fun b g c t h => List.mem_append_left _ (hrow b g c t h))
      (rowConst_of_blk hwc hblk) hsc hL _ _ (by simp) (by unfold lits; exact List.mem_cons_self)
      fun l hl => withNorm_sub p _ l (under_sub p _ l hl)
    rw [hj1]
    exact known_of_mem_clash hcl' hm
  · rw [hbg] at hcn' ⊢
    obtain ⟨L, s, hred, hr, hc, ⟨L', hwi⟩, hfi⟩ := site_red_kept_neg hO p hw hwc hcn' hrow hblk hkept hs
    obtain ⟨hk, hu⟩ := hcalls L' s hwi hc
    refine ⟨L, plainOf s, fun x v hx => by rw [hσ]; exact hred x v hx, hr, ?_⟩
    rw [hq2, hfi hk hu]

/-- The paths of the template of a body are those of the run of `rec` on it. -/
theorem genBody_paths (o : Ops) (start call e : SmtTerm) (failing : Bool) (next : Nat) (fuel : Nat) :
    (genBody o start call e failing next fuel).1.paths = ((rec o fuel start [] e none).run { next }).2.clauses.paths :=
  rfl

/-- **The Enables check accepts the calls of the printed templates of bodies**: `enablesSemBQ_of_sites` where
the paths are those that the check reads of the steps before the target (`pathsSemP`), the site is one that the
generator lists for the body of the equation (`bodySites`), and the certificate prints the template of the body
through the view `w` of the instance (`PrintedAs`), its steps among those before the target. The definitions of
the rows, the fresh blockers and the site then follow (`defs_of_printed`, `bodyRows_blk`, `bodySites_msite`): the
site is a merged site (`MSite`), which the premise takes to a site of the paths (`Site`) or to the check of merged
calls (`MergedAt`).
What is left: the printed instance (the view `w`, `Homo`, with the fresh blockers and `start` constants, the
parameters of `j` in place of those of the body on the conditions, and the candidate the site's call with them
in place), and the kept conditions and calls (`KeptCondsNeg`, `KeptCalls`).

On the view: Inox prints an instance of a template (`Unfold`, `Instance`) as the template with one substitution,
of the parameters by the arguments and of the symbols that the template makes by those of the instance; so, in
`smtlib3/refined-calls/in-recursive-function-3`, the instance `(start!1 d!0) (x!0 2) (y!0 2) … (b!8 b!0)` of the
template of `fun4!0` prints its path `(= b!8 (and start!1 (>= x!0 0)))` as `(= b!0 (and d!0 (>= 2 0)))`, its
activation `d!0` is that of the call `(fun4!0 2 2)`, and the instance `(x!0 (- 2 1)) …` of the recursive call
does the same with the arguments `(- 2 1)`. One `w` per instance, agreeing with the parameters of the call on the
conditions, which mention only the parameters. -/
theorem enablesSemBQ_of_body (sc : CondSrc) (p0 : Paths) (cyc : List SmtTerm) (done : List Extend.Step)
    (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term) (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      let K := (pathsSemP p0 cyc done).withNorm ((pathsSemP p0 cyc done).under (__eo_to_smt b))
      clashK K = true ∨
        ∃ (o : Ops) (w : SmtTerm → SmtTerm) (start call e₀ g fi : SmtTerm) (failing : Bool) (next fuel : Nat)
          (ts : List Eo.Term) (sts : List Extend.Step) (j : SmtTerm × SmtTerm) (e : Equation) (lhs : SmtTerm),
          Hyp o ∧ ArgRunHyp o ∧ LetsTame.ReplHyp o ∧ FreshBelow o next e₀ ∧ Sites.FuelOk o e₀ fuel ∧
          ((NoCall o e₀ ∧ LetsOk o e₀) ∨ (Tame o e₀ ∧ Deep e₀)) ∧
          PrintedAs w (genBody o start call e₀ failing next fuel).1 ts sts ∧ (∀ st ∈ sts, st ∈ done) ∧
          (g, fi) ∈ bodySites o start ((rec o fuel start [] e₀ none).run { next }).1
            ((rec o fuel start [] e₀ none).run { next }).2.clauses ∧
          (MSite o start e₀ ((rec o fuel start [] e₀ none).run { next }).2.clauses g fi →
            Site o start e₀ ((rec o fuel start [] e₀ none).run { next }).2.clauses.paths g fi ∨
              MergedAt sc (pathsSemP p0 cyc done) J K q.2) ∧
          Homo w ∧ (∀ n, ∃ s T, w (o.fresh n "b" .Bool) = .UConst s T) ∧ (∃ s T, w start = .UConst s T) ∧
          __eo_to_smt b = w g ∧ j ∈ J ∧ j.1 = w start ∧
          e ∈ p0.eqs ∧ __eo_to_smt e.term = .eq lhs (plainOf e₀) ∧ smtHead lhs = smtHead j.2 ∧
          paramsB e.params (smtArgs j.2) = true ∧
          (∀ x, substSmt (bindParams e.params (smtArgs j.2)) (plainOf x) = w (plainOf x)) ∧
          q.2 = substSmt (bindParams e.params (smtArgs j.2)) fi ∧
          KeptCondsNeg o e₀ ∧ KeptCalls o e₀) :
    enablesSemBQ sc (pathsSemP p0 cyc done) J cands c bs = true := by
  refine enablesSemBQ_of_sites sc _ J cands c bs fun b hb q hq hqc => ?_
  rcases h b hb q hq hqc with h | h
  · exact .inl h
  obtain ⟨o, w, start, call, e₀, g, fi, failing, next, fuel, ts, sts, j, e, lhs, hO, hR, hRp, hfr, hfu, he, hpr, hd, hsite, hm, hw, hwc, hsc,
    hbg, hj, hj1, hee, het, hh, hpb, hσ, hq2, hkept, hcalls⟩ := h
  rcases hm (bodySites_msite_at hO hR.choose_spec.choose_spec.1 hR.choose_spec.choose_spec.2 hRp (he.imp id fun h => ⟨h.1.relax, h.2⟩) next hfr fuel hfu _ hsite) with hA | hM
  swap
  · exact .inr (.inl hM)
  refine .inr (.inr ⟨o, w, start, e₀, g, fi, _, j, e, lhs, hO, hw, hwc, hsc, hbg, hj, hj1, hee, het, hh, hpb, hσ, hq2,
    ?_, bodyRows_blk_at hO hR.choose_spec.choose_spec.1 hR.choose_spec.choose_spec.2 hRp he next hfr fuel hfu, hkept, hcalls, hA⟩)
  intro b' g' c' t' hr
  exact defs_of_printed hpr hd b' g' c' t' (by rw [genBody_paths]; exact hr)

end Sites

end Inox.Rules.Coverage.Gen
