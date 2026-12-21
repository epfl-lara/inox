/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Rules
import Inox.Rules.CycleTerms

/-!
# Certification of cyclic Boolean `Define` / `Enables` blocks (`Inox.Certify.Cycle`)

Composes `Inox.Rules.CycleTerms` (`partitionCycleBlocks`, `cycleBlocksCheck`,
`no_good_model_of_partitionCycleBlocks`) and `Inox.Rules.CycleBlock.extend_sat_startMeansBlock`
with `Inox.Certify.with_rulesIT_model_base` so certificates whose linear `TermSteps.check` fails
on mutually dependent Boolean `define`, `defineGuarded`, and `enables` cycles can certify cleanly.

Two complementary fallback checks are provided (tried only when `r.check = false`):
1. `cycleSyntaxCheck`: purely syntactic least-fixed-point extension over `partitionCycleBlocks r`
   (`no_input_solution_cycleSyntax`), requiring no linear `intendedCheck` and discharging uncovered
   facts with `Inox.entailedBy` over `extendStages r.base stages`, `guardedTrueOfStages`,
   `exhaustClauses`, and `typedVarsX`.
2. `cycleSemCheck`: semantic `StartMeans` block extension via `extend_sat_startMeansBlock` over
   stages validated by `semBlockFreshB` and `enablesSemB` (`no_input_solution_cycleSem`), which
   constructs `Inox.Rules.Intended` even when `r.fresh` contains cyclic Boolean `define`/`enables`
   blocks and discharges remaining facts with the intended-model checkers (`sourceFacts`, `axiomB`,
   `reachedIT`, `enablesI`, `queryIT`, `openJunctionB`, `extraRulesB`, `equalityI`, and
   `entailedBy` over `cycleSemClausesOf`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Logos

/-! ## Stage utilities and syntactic freshness checks -/

/-- All underlying `Step`s across a list of `CycleStage`s. -/
def stageSteps (stages : List Inox.Rules.CycleStage) : List Step :=
  stages.flatMap Inox.Rules.CycleStage.steps

/-- No fresh symbol in `sts` is a function of `S` or a variable of `Γ`. -/
def apartSteps (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (sts : List Step) : Bool :=
  sts.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, T) =>
      (S.all fun g => !decide (nm g.name = s ∧ (g.toDef D).ty = T)) &&
        Γ.all fun p => !decide (nm p.1 = s ∧ trT D p.2 = T)
    | none => true

/-- No fresh symbol introduced by any stage of `stages` is a function of `S` or a variable of `Γ`. -/
def apartStages (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (stages : List Inox.Rules.CycleStage) : Bool :=
  apartSteps D S Γ (stageSteps stages)

/-- Reinterpreting a symbol in `sts` keeps `Agrees` when `apartSteps` holds. -/
theorem keeps_of_apartSteps [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {sts : List Step}
    (h : apartSteps D S Γ sts = true) :
    ∀ st ∈ sts, KeepsConst (Agrees G O P D S Γ env) st.const := by
  intro st hst s T hc M v ⟨hcalls, hvars, hpcalls⟩
  have h1 := List.all_eq_true.mp h st hst
  simp only [hc, asConst, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  refine ⟨fun m => (hcalls m).of_same fun s' hs' ws => ?_, fun x T' hx w hw => ?_,
    fun m s' hs' hpr tenv vs b hvs hp => ?_⟩
  · rw [applyAll_setConst, eval_uconst_setConst M v (h1.1 s' hs')]
  · have hmem : (x, T') ∈ Γ := by
      obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp hx
      simp
    rw [eval_uconst_setConst M v (h1.2 (x, T') hmem)]
    exact hvars x T' hx w hw
  · rw [applyAll_setConst, eval_uconst_setConst M v (h1.1 s' hs')]
    exact hpcalls m s' hs' hpr tenv vs b hvs hp

/-- Reinterpreting any symbol introduced by `stages` keeps `Agrees` when `apartStages` holds. -/
theorem keeps_of_apartStages [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    {stages : List Inox.Rules.CycleStage} (h : apartStages D S Γ stages = true) :
    ∀ stage ∈ stages, ∀ st ∈ stage.steps, KeepsConst (Agrees G O P D S Γ env) st.const :=
  fun _ hs _ hst =>
    keeps_of_apartSteps h _ (List.mem_flatMap.mpr ⟨_, hs, hst⟩)

theorem mem_stage_clauses_of_mem_step {stage : Inox.Rules.CycleStage} {st : Step} {cl : Term}
    (hst : st ∈ stage.steps) (hcl : cl ∈ st.clauses) : cl ∈ stage.clauses := by
  cases stage with
  | single st0 =>
    simp only [Inox.Rules.CycleStage.steps, List.mem_singleton] at hst
    subst hst
    exact hcl
  | block sts =>
    exact List.mem_flatMap.mpr ⟨st, hst, hcl⟩

theorem mem_extendStages_of_mem_step {base : List Term} {stages : List Inox.Rules.CycleStage}
    {stage : Inox.Rules.CycleStage} {st : Step} {cl : Term}
    (hs : stage ∈ stages) (hst : st ∈ stage.steps) (hcl : cl ∈ st.clauses) :
    cl ∈ Inox.Rules.extendStages base stages := by
  rw [Inox.Rules.extendStages_eq_append]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨stage, hs, mem_stage_clauses_of_mem_step hst hcl⟩)

/-- Guarded Boolean definitions from `sts` rendered as clauses implied by `Step.Only`. -/
def guardedTrueOfSteps (sts : List Step) : List SmtTerm :=
  sts.filterMap fun st => match st with
    | .defineGuarded c g rhs =>
      if __smtx_typeof (__eo_to_smt c) = .Bool ∧ __smtx_typeof (__eo_to_smt g) = .Bool then
        some (if rhs = .Boolean true then __eo_to_smt c else .or (__eo_to_smt g) (__eo_to_smt c))
      else none
    | _ => none

/-- Guarded Boolean definitions across all stages of `stages`. -/
def guardedTrueOfStages (stages : List Inox.Rules.CycleStage) : List SmtTerm :=
  stages.flatMap fun stage => guardedTrueOfSteps stage.steps

theorem guardedTrueOfStages_sound (hty : LogosTyping) {base : List Term}
    {stages : List Inox.Rules.CycleStage} {M : SmtModel} {assums : List Term}
    (hsub : Inox.Rules.extendStages base stages ⊆ assums) (hsat : Satisfies M assums)
    (hOnly : ∀ stage ∈ stages, ∀ st ∈ stage.steps, isEnablesStep st = false → st.Only M) :
    ∀ c ∈ guardedTrueOfStages stages, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨stage, hs, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
  cases st <;> simp only [reduceCtorEq] at hc
  rename_i a g rhs
  split at hc
  · next hT =>
    cases hc
    have ho := hOnly stage hs _ hst rfl hT.1
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hT.2
    obtain ⟨ba, hba⟩ := eval_bool hty hsat.1 hT.1
    split
    · next hr =>
      subst hr
      cases bg
      · exact ho hbg
      · have hcl := hsat.2 _ (hsub (mem_extendStages_of_mem_step hs hst (List.mem_singleton.mpr rfl)))
        simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, __smtx_model_eval, hbg] at hcl
        rcases Inox.imp_true hcl with h' | h'
        · cases h'
        · exact Inox.eval_eq_bool (M := M) (x := __eo_to_smt a)
            (y := __eo_to_smt (.Boolean true)) (by simpa only [__smtx_model_eval] using h')
            (by simp [__eo_to_smt, __smtx_model_eval])
    cases bg
    · rw [ho hbg] at hba
      cases hba
      simp only [__smtx_model_eval, hbg, ho hbg]
      rfl
    · simp only [__smtx_model_eval, hbg, hba]
      cases ba <;> rfl
  · cases hc

/-- Unit-propagated literals derived from `extendStages r.base stages`. -/
def stageBaseLits (r : TermSteps) (stages : List Inox.Rules.CycleStage) : List (SmtTerm × Bool) :=
  withUnits ((Inox.Rules.extendStages r.base stages).flatMap fun t => lits (__eo_to_smt t) true)

theorem kSound_stageBaseLits (hty : LogosTyping) {r : TermSteps}
    {stages : List Inox.Rules.CycleStage} {M : SmtModel}
    (hsat : Satisfies M (Inox.Rules.extendStages r.base stages)) :
    KSound M (stageBaseLits r stages) := by
  refine kSound_withUnits hty hsat.1 fun p hp => ?_
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
  exact lits_sound _ true (hsat.2 t ht) p hp

/-- Computable equality check on `Step`. -/
def stepEqB : Step → Step → Bool
  | .define c1 r1, .define c2 r2 => decide (c1 = c2 ∧ r1 = r2)
  | .defineGuarded c1 g1 r1, .defineGuarded c2 g2 r2 => decide (c1 = c2 ∧ g1 = g2 ∧ r1 = r2)
  | .defineGuardedR c1 g1 r1, .defineGuardedR c2 g2 r2 => decide (c1 = c2 ∧ g1 = g2 ∧ r1 = r2)
  | .root c1, .root c2 => decide (c1 = c2)
  | .hypothesis c1 a1 f1, .hypothesis c2 a2 f2 => decide (c1 = c2 ∧ a1 = a2 ∧ f1 = f2)
  | .enables c1 bs1, .enables c2 bs2 => decide (c1 = c2 ∧ bs1 = bs2)
  | .fact t1, .fact t2 => decide (t1 = t2)
  | .skolem c1 q1 p1, .skolem c2 q2 p2 => decide (c1 = c2 ∧ q1 = q2 ∧ p1 = p2)
  | .outside c1 g1 s1, .outside c2 g2 s2 => decide (c1 = c2 ∧ g1 = g2 ∧ s1 = s2)
  | _, _ => false

theorem eq_of_stepEqB {s1 s2 : Step} (h : stepEqB s1 s2 = true) : s1 = s2 := by
  cases s1 <;> cases s2 <;> first
    | cases h
    | (simp only [stepEqB, decide_eq_true_eq] at h; simp [h])

/-- Checks whether `st` is represented in `sts` (for `.enables`, matching by target so merged
blockers from `r.facts` still cover the original step's `SemOnly` obligation). -/
def coversFreshStepB (sts : List Step) (st : Step) : Bool :=
  match st with
  | .enables c _ => sts.any fun st' => match st' with
    | .enables c' _ => decide (c' = c)
    | _ => false
  | _ => sts.any fun st' => stepEqB st' st

/-- Checks that `stages` covers every step of `r.fresh` (for `SemOnly` transfer) and every clause
of `extend r.base r.fresh` (for `Intended` rule soundness). -/
def coversFreshB (r : TermSteps) (stages : List Inox.Rules.CycleStage) : Bool :=
  let sts := stageSteps stages
  let defs := Std.HashSet.ofList (Inox.Rules.extendStages r.base stages)
  r.fresh.all (coversFreshStepB sts) &&
    (extend r.base r.fresh).all defs.contains

private theorem mem_extend_of_coversFresh {r : TermSteps} {stages : List Inox.Rules.CycleStage}
    (h : coversFreshB r stages = true) :
    extend r.base r.fresh ⊆ Inox.Rules.extendStages r.base stages := by
  simp only [coversFreshB, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at h
  exact h.2

private theorem intended_of_coversFresh [FunTyping] [FunCodes] {G : Graph} {O : Oracle}
    {P : Program} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {stages : List Inox.Rules.CycleStage} {M : SmtModel}
    (hA : Agrees G O P D S Γ env M)
    (h : coversFreshB r stages = true)
    (hsem : ∀ st ∈ stageSteps stages,
      Inox.Rules.SemOnly (Inox.Rules.StartMeans G O P D S r) st M) :
    Inox.Rules.Intended G O P D S Γ env r M := by
  simp only [coversFreshB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨hA, fun st hst => ?_⟩
  have hc := h.1 st hst
  cases st with
  | enables c _ =>
    simp only [coversFreshStepB, List.any_eq_true] at hc
    obtain ⟨st', hst', hc'⟩ := hc
    cases st' <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hc'
    case enables c' _ =>
      subst hc'
      simpa only [Inox.Rules.SemOnly] using hsem _ hst'
  | _ =>
    simp only [coversFreshStepB, List.any_eq_true] at hc
    obtain ⟨st', hst', heq⟩ := hc
    rw [← eq_of_stepEqB heq]
    exact hsem _ hst'

private theorem mem_takeWhile_filter {α : Type _} [DecidableEq α] {p : α → Bool}
    {t a : α} : ∀ {xs : List α},
    a ∈ xs.takeWhile (fun x => !decide (x = t)) →
    p a = true →
    a ∈ (xs.filter p).takeWhile (fun x => !decide (x = t))
  | [], ha, _ => by simp at ha
  | x :: xs, ha, hp => by
    simp only [List.takeWhile_cons] at ha
    by_cases hxt : x = t
    · simp [hxt] at ha
    · simp only [hxt, decide_false, Bool.not_false, ↓reduceIte, List.mem_cons] at ha
      cases hpx : p x
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
        rcases ha with rfl | ha
        · rw [hp] at hpx; cases hpx
        · exact mem_takeWhile_filter ha hp
      · simp only [List.filter_cons, hpx, ↓reduceIte, List.takeWhile_cons, hxt,
          decide_false, Bool.not_false, List.mem_cons]
        rcases ha with rfl | ha
        · exact .inl rfl
        · exact .inr (mem_takeWhile_filter ha hp)

private theorem factsHold_of_pref {Good : SmtModel → Prop} {base allFacts : List Term}
    {cov : Term → Bool}
    (hcov : ∀ {t : Term}, cov t = true → ∀ {assums : List Term},
      base ⊆ assums →
      (∀ a ∈ allFacts.takeWhile (fun x => !decide (x = t)), a ∈ base ∨ a ∈ assums) →
      Holds Good assums t) :
    ∀ {ts pref : List Term},
      (∀ t ∈ ts, cov t = true) →
      (∀ t ∈ ts, ∀ a ∈ allFacts.takeWhile (fun x => !decide (x = t)),
        a ∈ base ∨ a ∈ pref ∨ a ∈ ts.takeWhile (fun x => !decide (x = t))) →
      FactsHold Good (base ++ pref) ts
  | [], _, _, _ => trivial
  | t :: ts, pref, hall, htw => by
    refine ⟨?_, ?_⟩
    · refine hcov (hall t List.mem_cons_self) (fun _ h => List.mem_append_left _ h) ?_
      intro a ha
      rcases htw t List.mem_cons_self a ha with h | h | h
      · exact .inl h
      · exact .inr (List.mem_append_right _ h)
      · simp at h
    · simpa [List.append_assoc] using
        factsHold_of_pref (pref := pref ++ [t]) hcov
          (fun u hu => hall u (List.mem_cons_of_mem _ hu))
          (fun u hu a ha => by
            rcases htw u (List.mem_cons_of_mem _ hu) a ha with h | h | h
            · exact .inl h
            · exact .inr (.inl (List.mem_append_left _ h))
            · simp only [List.takeWhile_cons] at h
              by_cases htu : t = u
              · simp [htu] at h
              · simp only [htu, decide_false, Bool.not_false, ↓reduceIte, List.mem_cons] at h
                rcases h with rfl | h
                · exact .inr (.inl (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
                · exact .inr (.inr h))

private theorem factsHold_of_remaining_all {Good : SmtModel → Prop} {r : TermSteps}
    {stages : List Inox.Rules.CycleStage} {cov : Term → Bool}
    (hall : (Inox.Rules.remainingStageFacts r stages).all cov = true)
    (hcov : ∀ {t : Term}, cov t = true → ∀ {assums : List Term},
      Inox.Rules.extendStages r.base stages ⊆ assums →
      (∀ a ∈ r.facts.takeWhile (fun x => !decide (x = t)),
        a ∈ Inox.Rules.extendStages r.base stages ∨ a ∈ assums) →
      Holds Good assums t) :
    FactsHold Good (Inox.Rules.extendStages r.base stages)
      (Inox.Rules.remainingStageFacts r stages) := by
  have hall' := List.all_eq_true.mp hall
  have hres := factsHold_of_pref (base := Inox.Rules.extendStages r.base stages)
    (allFacts := r.facts) (cov := cov) hcov (ts := Inox.Rules.remainingStageFacts r stages)
    (pref := []) hall' (fun t _ a ha => by
      by_cases hmem : a ∈ Inox.Rules.extendStages r.base stages
      · exact .inl hmem
      · refine .inr (.inr ?_)
        refine mem_takeWhile_filter ha ?_
        simp only [Bool.not_eq_true', Std.HashSet.contains_ofList]
        cases hcnt : (Inox.Rules.extendStages r.base stages).contains a
        · rfl
        · exact absurd (List.contains_iff_mem.mp hcnt) hmem)
  simpa using hres

/-! ## Arm 1: Syntactic `CycleTerms` fallback (`no_good_model_of_partitionCycleBlocks`) -/

/-- Clauses provably true in every model agreeing with the input and satisfying `extendStages`
and `Step.Only` on all non-`enables` steps of `stages`. -/
def cycleSyntaxClausesOf (R : InputRead) (r : TermSteps) (L : Link)
    (stages : List Inox.Rules.CycleStage) : List SmtTerm :=
  (Inox.Rules.extendStages r.base stages).map __eo_to_smt ++
    guardedTrueOfStages stages ++
    exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
    typedVarsX R r L

/-- Fact check valid under `Agrees` and syntactic `Step.Only` on all stages. -/
def cycleSyntaxFactCheck (R : InputRead) (r : TermSteps) (L : Link)
    (stages : List Inox.Rules.CycleStage) (t : Term) : Bool :=
  Inox.entailedBy [] (cycleSyntaxClausesOf R r L stages) (stageBaseLits r stages) (__eo_to_smt t)

/-- Computable syntactic cycle-block certification check composing `partitionCycleBlocks` and
`cycleBlocksCheck`. -/
def cycleSyntaxCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let part := Inox.Rules.partitionCycleBlocks r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  Inox.Rules.cycleBlocksCheck r part.stages &&
    apartStages (dataOf r) (sigsR r) Γ part.stages &&
    witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    part.remainingFacts.all (cycleSyntaxFactCheck R r L part.stages)

theorem cycleSyntaxCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) :
    cycleSyntaxCheck { R with interps := is } r L = cycleSyntaxCheck R r L := by
  simp only [cycleSyntaxCheck, witFlag_interps]
  rfl

/-- `no_input_solution_cycleSyntax`, at a fixed input `R`. -/
theorem no_input_solution_cycleSyntax_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : plainCheck r = true) (hcyc : cycleSyntaxCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  simp only [cycleSyntaxCheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hcyc
  obtain ⟨⟨⟨⟨hchk, hap⟩, hwit⟩, hsk⟩, hall⟩ := hcyc
  refine with_rulesIT_model_base hO hEC hRsp hty hsrc L hgL hplain hwit hsk hlink htyped hft hfnT
    hinst hit hTW hTQ hsol fun {G} {bs} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hTysG hTV => ?_
  have hD : DataOk (dataOf r) := dataOk_of_check (by
    simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  refine Inox.Rules.no_good_model_of_partitionCycleBlocks sound hty
    (Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    hAccept hr hchk htrust (keeps_of_apartStages hap) ?_
  refine factsHold_of_remaining_all hall fun {_t} ht {_assums} hsub _ M hM hsat => ?_
  refine Inox.entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (kSound_stageBaseLits hty ⟨hsat.1, fun a ha => hsat.2 a (hsub ha)⟩) ht
  intro c hc
  simp only [cycleSyntaxClausesOf, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact hsat.2 u (hsub hu)
  · exact guardedTrueOfStages_sound hty hsub hsat
      (fun stage hs st hst _ => hM.2 stage hs st hst) c hc
  · exact eval_exhaustClauses hty hsat.1 hD _ c hc
  · exact typedVarsX_hold hO hTW hD hTysG hTV (hM.1.1 1) hM.1.2.1 c hc

/-- Soundness of `cycleSyntaxCheck` across all well-typed interpretations of `R`. -/
theorem no_input_solution_cycleSyntax {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : plainCheck r = true) (hcyc : cycleSyntaxCheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_cycleSyntax_at sound hO hEC hRsp hty hAccept hr htrust hsrc L
    hplain (by rw [cycleSyntaxCheck_interps]; exact hcyc) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) rfl
    hit hTW (by rw [lp_interps]; exact hTQ) hgL

/-! ## Arm 2: Semantic `StartMeans` block extension (`extend_sat_startMeansBlock`) -/

/-- Computable per-step freshness and semantic monotonicity check wrt `assums` and block constants
`cs`: allows arbitrary blockers on `enables` steps whose targets receive semantic `StartMeans`
interpretations. -/
def semStepFreshB (cs : List native_String) (assums : List Term) (st : Step) : Bool :=
  match Inox.Rules.cycleStepConst st with
  | some s =>
    decide (Unreserved s) &&
    assums.all (fun a => !mentions s .Bool (__eo_to_smt a)) &&
    st.clauses.all (fun cl => decide (__smtx_typeof (__eo_to_smt cl) = SmtType.Bool)) &&
    Inox.Rules.semStepMonoB cs st
  | none => false

/-- Computable semantic block freshness, distinctness, and monotonicity check wrt `assums`. -/
def semBlockFreshB (block : List Step) (assums : List Term) : Bool :=
  let cs := block.filterMap Inox.Rules.cycleStepConst
  decide (cs.length = block.length) && decide cs.Nodup &&
    block.all (semStepFreshB cs assums)

theorem semBlockFresh_of_check {block : List Step} {assums : List Term}
    (h : semBlockFreshB block assums = true) : Inox.Rules.SemBlockFresh block assums := by
  simp only [semBlockFreshB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hnd⟩, hall⟩ := h
  refine ⟨hlen, hnd, fun st hst => ?_⟩
  have h1 := hall st hst
  unfold semStepFreshB at h1
  cases hs : Inox.Rules.cycleStepConst st with
  | none => simp [hs] at h1
  | some s =>
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
    obtain ⟨⟨⟨hu, hass⟩, hty⟩, hmono⟩ := h1
    exact ⟨s, rfl, hu, hass, hty, hmono⟩

theorem semBlockFresh_of_subset {block : List Step} {assums acc : List Term}
    (hsub : assums ⊆ acc) (h : Inox.Rules.SemBlockFresh block acc) :
    Inox.Rules.SemBlockFresh block assums := by
  obtain ⟨hlen, hnd, hall⟩ := h
  refine ⟨hlen, hnd, fun st hst => ?_⟩
  obtain ⟨s, hc, hu, ha, hty, hm⟩ := hall st hst
  exact ⟨s, hc, hu, fun a ha' => ha a (hsub ha'), hty, hm⟩

private theorem step_const_eq_of_cycleStepConst' {st : Step} {s : native_String}
    (h : Inox.Rules.cycleStepConst st = some s) : __eo_to_smt st.const = .UConst s .Bool := by
  cases st with
  | define _ _ | defineGuarded _ _ _ | enables _ _ =>
    simp only [Inox.Rules.cycleStepConst, Step.const] at h ⊢
    split at h <;> cases h
    assumption
  | _ => simp [Inox.Rules.cycleStepConst] at h

/-- Checks that an `enables` step has non-empty blockers, its started calls only mention constants
in `acc`, and every blocker reaches those calls under `doneWith`. -/
def stageEnablesOkB (r : TermSteps) (cyc : List SmtTerm) (doneWith : List Step)
    (acc : List Term) (st : Step) : Bool :=
  match st with
  | .enables c bs =>
    !bs.isEmpty &&
    Inox.Rules.callsBefore (Inox.Rules.startCands r) c acc &&
    Inox.Rules.enablesSemB r (Inox.Rules.startCands r) cyc doneWith c bs
  | _ => true

/-- Validates a sequence of `CycleStage`s for semantic `StartMeans` extension. -/
def stagesSemCheckLoop (r : TermSteps) (cyc : List SmtTerm) (done : List Step)
    (acc : List Term) (names : Std.HashSet native_String) :
    List Inox.Rules.CycleStage → Bool
  | [] => true
  | .single st :: rest =>
    freshB st names &&
    stageEnablesOkB r cyc done acc st &&
    stagesSemCheckLoop r cyc (done ++ [st]) (st.clauses ++ acc)
      (addClauseNames names st.clauses) rest
  | .block sts :: rest =>
    !sts.isEmpty &&
    semBlockFreshB sts acc &&
    sts.all (stageEnablesOkB r cyc (done ++ sts) acc) &&
    stagesSemCheckLoop r cyc (done ++ sts) (sts.flatMap Step.clauses ++ acc)
      (addClauseNames names (sts.flatMap Step.clauses)) rest

/-- Full computable semantic cycle-stage check for `r`: validates all stages with `semBlockFreshB`
and `enablesSemB`, checks derived clauses, and checks that `r.assums` is covered. -/
def cycleSemStagesCheck (r : TermSteps) (stages : List Inox.Rules.CycleStage) : Bool :=
  let cyc := (Inox.Rules.targetsOf (stageSteps stages)).map __eo_to_smt
  let defsList := Inox.Rules.extendStages r.base stages
  stagesSemCheckLoop r cyc [] r.base (addClauseNames {} r.base) stages &&
    (let defs := Std.HashSet.ofList defsList
     r.derived.all (derivedB defs)) &&
    (let rem := Inox.Rules.remainingStageFacts r stages
     let all := Std.HashSet.ofList
       (extend defsList (rem.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) ++ r.trusted)
     r.assums.all all.contains)

private theorem callsBefore_of_iff {cands : List (SmtTerm × SmtTerm)} {c : Term}
    {a1 a2 : List Term} (hiff : ∀ x, x ∈ a1 ↔ x ∈ a2)
    (h : Inox.Rules.callsBefore cands c a1 = true) :
    Inox.Rules.callsBefore cands c a2 = true := by
  simp only [Inox.Rules.callsBefore, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true] at h ⊢
  intro q hq
  rcases h q hq with hn | hm
  · exact .inl hn
  · exact .inr fun p hp =>
      let ⟨a, ha, hma⟩ := hm p hp
      ⟨a, (hiff a).mp ha, hma⟩

private theorem sem_obligation_of_enablesSemB [FunTyping] [FunCodes]
    {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env}
    (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cyc : List SmtTerm} {done : List Step} {c : Term} {bs : List Term}
    {M : SmtModel} (hC : Ctx G O P D S Γ env (Inox.Rules.pathsSem r cyc done) M)
    (hJ : Inv G O P D S M (Inox.Rules.candsOf (Inox.Rules.startCands r) cyc done))
    (hen : Inox.Rules.enablesSemB r (Inox.Rules.startCands r) cyc done c bs = true) :
    ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true →
      Inox.Rules.StartMeans G O P D S r c M := by
  intro b hb hbv q hq hqc
  simp only [Inox.Rules.enablesSemB, Inox.Rules.enablesSemBP, Inox.Rules.enablesSemBQ,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hen
  rcases hen q hq with hne | hall
  · exact absurd hqc hne
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hC hJ
      (kSound_under hty hC.wf
        (kSound_append (kSound_closeK hC.close
          ((Inox.Rules.pathsSem r cyc done).defs.length +
            (Inox.Rules.pathsSem r cyc done).ones.length)
          (lits_sound _ true hbv)) hC.known)) (hall b hb)

/-- Inductive semantic model extension across `CycleStage`s, composing `Inox.Rules.extends_sem` on
`.single` stages with `Inox.Rules.extend_sat_startMeansBlock` on `.block` stages. -/
theorem extend_sat_stages_sem [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hEnv : EnvTy D Γ env) {r : TermSteps}
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {cyc : List SmtTerm} :
    ∀ (stages : List Inox.Rules.CycleStage) (curAssums acc : List Term)
      (names : Std.HashSet native_String) (doneSteps : List Step),
      NamesCover names curAssums →
      (∀ x, x ∈ curAssums ↔ x ∈ acc) →
      (∀ st ∈ doneSteps, ∀ t ∈ st.clauses, t ∈ curAssums) →
      (∀ st ∈ doneSteps, Inox.Rules.SemKept (Inox.Rules.StartMeans G O P D S r) st curAssums) →
      (∀ c ∈ Inox.Rules.targetsOf (doneSteps ++ stageSteps stages), Inox.Rules.isCyc cyc c = true) →
      stagesSemCheckLoop r cyc doneSteps acc names stages = true →
      (∀ stage ∈ stages, ∀ st ∈ stage.steps,
        KeepsConst (Agrees G O P D S Γ env) st.const) →
      ∀ M, Agrees G O P D S Γ env M → Satisfies M curAssums →
        (∀ st ∈ doneSteps, Inox.Rules.SemOnly (Inox.Rules.StartMeans G O P D S r) st M) →
        ∃ M', Agrees G O P D S Γ env M' ∧
          Satisfies M' (Inox.Rules.extendStages curAssums stages) ∧
          ∀ st ∈ doneSteps ++ stageSteps stages,
            Inox.Rules.SemOnly (Inox.Rules.StartMeans G O P D S r) st M'
  | [], _, _, _, _, _, _, _, _, _, _, _, M, hA, hsat, hdone =>
    ⟨M, hA, hsat, fun st h => hdone st (by simpa [stageSteps] using h)⟩
  | .single st :: rest, curAssums, acc, names, doneSteps,
      hcov, hacc, hdoneSub, hdoneKept, hcycAll, hloop, hkeep, M, hA, hsat, hdone => by
    simp only [stagesSemCheckLoop, Bool.and_eq_true] at hloop
    obtain ⟨⟨hstFreshB, hstEn⟩, hrest⟩ := hloop
    have hfresh : st.Fresh curAssums := fresh_of_freshB hcov hstFreshB
    have hnf : st.isFact = false := hfresh.1
    have hkeepSt : KeepsConst (Agrees G O P D S Γ env) st.const :=
      hkeep (.single st) List.mem_cons_self st (by simp [Inox.Rules.CycleStage.steps])
    have hok : Inox.Rules.SemOk (Agrees G O P D S Γ env)
        (Inox.Rules.StartMeans G O P D S r) doneSteps st curAssums := by
      cases st with
      | fact => simp [Step.isFact] at hnf
      | enables c bs =>
        simp only [stageEnablesOkB, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hstEn
        obtain ⟨⟨hne, hcb⟩, hen⟩ := hstEn
        have hcbCur : Inox.Rules.callsBefore (Inox.Rules.startCands r) c curAssums = true :=
          callsBefore_of_iff (fun x => (hacc x).symm) hcb
        refine ⟨hfresh, hkeepSt, hne, Inox.Rules.callMeans_keeps hcbCur, ?_⟩
        intro M0 hA0 hsat0 hdone0 b hb hbv
        have hC : Ctx G O P D S Γ env (Inox.Rules.pathsSem r cyc doneSteps) M0 :=
          { wf := hsat0.1
            calls := hA0.1
            vars := hA0.2.1
            base := hbase
            defs := fun d hd => by
              simp only [Inox.Rules.pathsSem, Inox.Rules.pathsSemP, Inox.Rules.doneDefs,
                List.mem_filterMap] at hd
              obtain ⟨st0, hst0, hd⟩ := hd
              cases st0 <;> simp only [Option.some.injEq, reduceCtorEq] at hd
              case define c0 rhs0 =>
                subst hd
                have h := hsat0.2 (Inox.Extend.mkEq c0 rhs0) (hdoneSub _ hst0 _ (by simp [Step.clauses]))
                simpa only [eo_to_smt_mkEq] using h
            enab := fun q hq _ _ => by
              simp only [Inox.Rules.pathsSem, Inox.Rules.pathsSemP, Inox.Rules.doneEnab,
                List.mem_filterMap] at hq
              obtain ⟨st0, hst0, hq⟩ := hq
              cases st0 <;> simp only [reduceCtorEq] at hq
              case enables c0 bs0 =>
                have hcy : Inox.Rules.isCyc cyc c0 = true :=
                  hcycAll c0 (Inox.Rules.mem_targetsOf (List.mem_append_left _ hst0))
                simp only [hcy, ↓reduceIte] at hq
                cases hq
            known := fun _ hp => by simp [Inox.Rules.pathsSem, Inox.Rules.pathsSemP] at hp
            eqs := hE
            alls := halls }
        have hJ : Inv G O P D S M0
            (Inox.Rules.candsOf (Inox.Rules.startCands r) cyc doneSteps) := by
          intro q hq hv
          simp only [Inox.Rules.candsOf, List.mem_filter, Inox.Rules.doneTargets,
            List.contains_iff_mem, List.mem_filterMap] at hq
          obtain ⟨hq, st0, hst0, hc0⟩ := hq
          cases st0 <;> simp only [reduceCtorEq] at hc0
          case enables c0 bs0 =>
            have hcy : Inox.Rules.isCyc cyc c0 = true :=
              hcycAll c0 (Inox.Rules.mem_targetsOf (List.mem_append_left _ hst0))
            simp only [hcy, ↓reduceIte, Option.some.injEq] at hc0
            rw [← hc0] at hv
            have hsem := hdone0 _ hst0
            simp only [Inox.Rules.SemOnly, Inox.Rules.StartMeans, Inox.Rules.callMeans] at hsem
            exact hsem.mp hv q hq hc0.symm
        exact sem_obligation_of_enablesSemB hO hTW hty hS hP hEnv hC hJ hen b hb hbv
      | _ => exact ⟨hfresh, hkeepSt⟩
    obtain ⟨M1, hA1, hsat1, hkept1, hsem1, hkeepOld⟩ :=
      Inox.Rules.extends_sem hty hok hA hsat
        (fun st0 h0 => ⟨hdoneSub st0 h0, hdoneKept st0 h0, hdone st0 h0⟩)
    have hcov' : NamesCover (addClauseNames names st.clauses) (curAssums ++ st.clauses) :=
      namesCover_append hcov st.clauses
    have hacc' : ∀ x, x ∈ curAssums ++ st.clauses ↔ x ∈ st.clauses ++ acc := fun x => by
      simp only [List.mem_append, hacc x, or_comm]
    have hsubCur : ∀ a ∈ curAssums, a ∈ curAssums ++ st.clauses :=
      fun _ ha => List.mem_append_left _ ha
    obtain ⟨M2, hA2, hsat2, hall⟩ :=
      extend_sat_stages_sem hO hTW hty hS hP hEnv hbase hE halls rest
        (curAssums ++ st.clauses) (st.clauses ++ acc) (addClauseNames names st.clauses)
        (doneSteps ++ [st]) hcov' hacc'
        (fun st0 h0 t ht => by
          rcases List.mem_append.mp h0 with h0 | h0
          · exact hsubCur t (hdoneSub st0 h0 t ht)
          · rw [List.mem_singleton.mp h0] at ht
            exact List.mem_append_right _ ht)
        (fun st0 h0 => by
          rcases List.mem_append.mp h0 with h0 | h0
          · exact (hdoneKept st0 h0).mono hsubCur
          · rw [List.mem_singleton.mp h0]
            exact hkept1.mono hsubCur)
        (fun c hc => hcycAll c (by
          simpa [stageSteps, Inox.Rules.CycleStage.steps, List.append_assoc] using hc))
        hrest (fun stage hs => hkeep stage (List.mem_cons_of_mem _ hs)) M1 hA1 hsat1
        (fun st0 h0 => by
          rcases List.mem_append.mp h0 with h0 | h0
          · exact hkeepOld st0 h0
          · rw [List.mem_singleton.mp h0]
            exact hsem1)
    refine ⟨M2, hA2, ?_, fun st0 h0 => hall st0 ?_⟩
    · simpa [Inox.Rules.extendStages, List.foldl_cons, Inox.Rules.CycleStage.clauses] using hsat2
    · simpa [stageSteps, Inox.Rules.CycleStage.steps, List.append_assoc] using h0
  | .block sts :: rest, curAssums, acc, names, doneSteps,
      hcov, hacc, hdoneSub, hdoneKept, hcycAll, hloop, hkeep, M, hA, hsat, hdone => by
    simp only [stagesSemCheckLoop, Bool.and_eq_true, List.all_eq_true] at hloop
    obtain ⟨⟨⟨_, hblkB⟩, hblkEn⟩, hrest⟩ := hloop
    have hsf : Inox.Rules.SemBlockFresh sts curAssums :=
      semBlockFresh_of_subset (fun x hx => (hacc x).mp hx) (semBlockFresh_of_check hblkB)
    let GoodCur : SmtModel → Prop := fun M0 =>
      Agrees G O P D S Γ env M0 ∧
        ∀ st0 ∈ doneSteps, Inox.Rules.SemOnly (Inox.Rules.StartMeans G O P D S r) st0 M0
    have hkeepBlk : ∀ st ∈ sts, KeepsConst GoodCur st.const := by
      intro st hst s T hc M0 v ⟨hA0, hd0⟩
      obtain ⟨s', hsc', hu', hfr', _, _⟩ := hsf.2.2 st hst
      have hc' := step_const_eq_of_cycleStepConst' hsc'
      rw [hc] at hc'
      cases hc'
      refine ⟨hkeep (.block sts) List.mem_cons_self st hst s .Bool hc M0 v hA0, ?_⟩
      intro st0 h0
      exact Inox.Rules.semOnly_setConst (hdoneSub st0 h0) (hdoneKept st0 h0) hu' hfr' v (hd0 st0 h0)
    have hcallsBlk : ∀ c bs, Step.enables c bs ∈ sts →
        Inox.Rules.callsBefore (Inox.Rules.startCands r) c curAssums = true := by
      intro c bs hst
      have he := hblkEn (.enables c bs) hst
      simp only [stageEnablesOkB, Bool.and_eq_true] at he
      exact callsBefore_of_iff (fun x => (hacc x).symm) he.1.2
    have hbl : ∀ M', GoodCur M' → Satisfies M' curAssums →
        (∀ st ∈ sts, match st with
          | .enables _ _ => Inox.Rules.SemOnly (Inox.Rules.StartMeans G O P D S r) st M'
          | _ => (∀ cl ∈ st.clauses, __smtx_model_eval M' (__eo_to_smt cl) = SmtValue.Boolean true) ∧
            st.Only M') →
        ∀ c bs, Step.enables c bs ∈ sts → ∀ b ∈ bs,
          __smtx_model_eval M' (__eo_to_smt b) = SmtValue.Boolean true →
            Inox.Rules.StartMeans G O P D S r c M' := by
      intro M' hGood' hsat' hblkSem c bs hst b hb hbv
      have he := hblkEn (.enables c bs) hst
      simp only [stageEnablesOkB, Bool.and_eq_true] at he
      have hC : Ctx G O P D S Γ env (Inox.Rules.pathsSem r cyc (doneSteps ++ sts)) M' :=
        { wf := hsat'.1
          calls := hGood'.1.1
          vars := hGood'.1.2.1
          base := hbase
          defs := fun d hd => by
            simp only [Inox.Rules.pathsSem, Inox.Rules.pathsSemP, Inox.Rules.doneDefs,
              List.mem_filterMap] at hd
            obtain ⟨st0, hst0, hd⟩ := hd
            cases st0 <;> simp only [Option.some.injEq, reduceCtorEq] at hd
            case define c0 rhs0 =>
              subst hd
              rcases List.mem_append.mp hst0 with h0 | h0
              · have h := hsat'.2 (Inox.Extend.mkEq c0 rhs0) (hdoneSub _ h0 _ (by simp [Step.clauses]))
                simpa only [eo_to_smt_mkEq] using h
              · have h := (hblkSem _ h0).1 (Inox.Extend.mkEq c0 rhs0) (by simp [Step.clauses])
                simpa only [eo_to_smt_mkEq] using h
          enab := fun q hq _ _ => by
            simp only [Inox.Rules.pathsSem, Inox.Rules.pathsSemP, Inox.Rules.doneEnab,
              List.mem_filterMap] at hq
            obtain ⟨st0, hst0, hq⟩ := hq
            cases st0 <;> simp only [reduceCtorEq] at hq
            case enables c0 bs0 =>
              have hcy : Inox.Rules.isCyc cyc c0 = true :=
                hcycAll c0 (Inox.Rules.mem_targetsOf (by
                  rcases List.mem_append.mp hst0 with h0 | h0
                  · exact List.mem_append_left _ h0
                  · exact List.mem_append_right _
                      (List.mem_flatMap.mpr ⟨.block sts, List.mem_cons_self, h0⟩)))
              simp only [hcy, ↓reduceIte] at hq
              cases hq
          known := fun _ hp => by simp [Inox.Rules.pathsSem, Inox.Rules.pathsSemP] at hp
          eqs := hE
          alls := halls }
      have hJ : Inv G O P D S M'
          (Inox.Rules.candsOf (Inox.Rules.startCands r) cyc (doneSteps ++ sts)) := by
        intro q hq hv
        simp only [Inox.Rules.candsOf, List.mem_filter, Inox.Rules.doneTargets,
          List.contains_iff_mem, List.mem_filterMap] at hq
        obtain ⟨hq, st0, hst0, hc0⟩ := hq
        cases st0 <;> simp only [reduceCtorEq] at hc0
        case enables c0 bs0 =>
          have hcy : Inox.Rules.isCyc cyc c0 = true :=
            hcycAll c0 (Inox.Rules.mem_targetsOf (by
              rcases List.mem_append.mp hst0 with h0 | h0
              · exact List.mem_append_left _ h0
              · exact List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨.block sts, List.mem_cons_self, h0⟩)))
          simp only [hcy, ↓reduceIte, Option.some.injEq] at hc0
          rw [← hc0] at hv
          have hsem : Inox.Rules.SemOnly (Inox.Rules.StartMeans G O P D S r)
              (.enables c0 bs0) M' := by
            rcases List.mem_append.mp hst0 with h0 | h0
            · exact hGood'.2 _ h0
            · exact hblkSem _ h0
          simp only [Inox.Rules.SemOnly, Inox.Rules.StartMeans, Inox.Rules.callMeans] at hsem
          exact hsem.mp hv q hq hc0.symm
      exact sem_obligation_of_enablesSemB hO hTW hty hS hP hEnv hC hJ he.2 b hb hbv
    obtain ⟨M1, hGood1, hsat1, hsemBlk, _⟩ :=
      Inox.Rules.extend_sat_semBlock hty hsf hkeepBlk
        (fun c bs hmem => Inox.Rules.callMeans_keeps (hcallsBlk c bs hmem))
        hbl ⟨hA, hdone⟩ hsat
    have hcov' : NamesCover (addClauseNames names (sts.flatMap Step.clauses))
        (curAssums ++ sts.flatMap Step.clauses) :=
      namesCover_append hcov (sts.flatMap Step.clauses)
    have hacc' : ∀ x, x ∈ curAssums ++ sts.flatMap Step.clauses ↔
        x ∈ sts.flatMap Step.clauses ++ acc := fun x => by
      simp only [List.mem_append, hacc x, or_comm]
    have hsubCur : ∀ a ∈ curAssums, a ∈ curAssums ++ sts.flatMap Step.clauses :=
      fun _ ha => List.mem_append_left _ ha
    obtain ⟨M2, hA2, hsat2, hall⟩ :=
      extend_sat_stages_sem hO hTW hty hS hP hEnv hbase hE halls rest
        (curAssums ++ sts.flatMap Step.clauses) (sts.flatMap Step.clauses ++ acc)
        (addClauseNames names (sts.flatMap Step.clauses)) (doneSteps ++ sts) hcov' hacc'
        (fun st0 h0 t ht => by
          rcases List.mem_append.mp h0 with h0 | h0
          · exact hsubCur t (hdoneSub st0 h0 t ht)
          · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st0, h0, ht⟩))
        (fun st0 h0 => by
          rcases List.mem_append.mp h0 with h0 | h0
          · exact (hdoneKept st0 h0).mono hsubCur
          · cases st0 with
            | enables c bs =>
              have he := hblkEn (.enables c bs) h0
              simp only [stageEnablesOkB, Bool.and_eq_true, Bool.not_eq_true',
                List.isEmpty_eq_false_iff] at he
              obtain ⟨⟨hne, hcb⟩, _⟩ := he
              have hcbCur := callsBefore_of_iff (fun x => (hacc x).symm) hcb
              exact Inox.Rules.SemKept.mono ⟨hne, Inox.Rules.callMeans_keeps hcbCur⟩ hsubCur
            | _ => trivial)
        (fun c hc => hcycAll c (by
          simpa [stageSteps, Inox.Rules.CycleStage.steps, List.append_assoc] using hc))
        hrest (fun stage hs => hkeep stage (List.mem_cons_of_mem _ hs)) M1 hGood1.1 hsat1
        (fun st0 h0 => by
          rcases List.mem_append.mp h0 with h0 | h0
          · exact hGood1.2 st0 h0
          · exact hsemBlk st0 h0)
    refine ⟨M2, hA2, ?_, fun st0 h0 => hall st0 ?_⟩
    · simpa [Inox.Rules.extendStages, List.foldl_cons, Inox.Rules.CycleStage.clauses] using hsat2
    · simpa [stageSteps, Inox.Rules.CycleStage.steps, List.append_assoc] using h0

/-- Intended-model facts that hold directly once `extend r.base r.fresh ⊆ extendStages r.base stages`. -/
def cycleSemBaseCov (R : InputRead) (r : TermSteps) (L : Link) (t : Term) : Bool :=
  (Inox.Sources.sourceFacts r).contains t ||
    Inox.Rules.reachedIT r (L.refinements R) (resultRefsOf R r L) (appRefsOf R r L) t ||
    Inox.Rules.enablesI r t ||
    Inox.Rules.queryIT r (L.refinements R) L.fnT.isEmpty t

/-- Clauses provably true in every intended model extending `r.base` across `stages`. -/
def cycleSemClausesOf (R : InputRead) (r : TermSteps) (L : Link)
    (stages : List Inox.Rules.CycleStage) : List SmtTerm :=
  (Inox.Rules.extendStages r.base stages).map __eo_to_smt ++
    guardedTrueOfStages stages ++
    exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
    typedVarsX R r L ++
    (r.facts.filter (cycleSemBaseCov R r L)).map __eo_to_smt

/-- Fact check valid in `Intended G O P D S Γ env r` extending `stages`. -/
def cycleSemFactCheck (R : InputRead) (r : TermSteps) (L : Link)
    (stages : List Inox.Rules.CycleStage) (t : Term) : Bool :=
  cycleSemBaseCov R r L t ||
    Inox.Sources.axiomB r (Inox.Sources.axiomSubst r t) t ||
    Inox.Rules.openJunctionB r t ||
    Inox.Rules.extraRulesB r t ||
    Inox.Rules.equalityI r (eqIdsOf r) t ||
    Inox.entailedBy [] (cycleSemClausesOf R r L stages) (stageBaseLits r stages) (__eo_to_smt t)

/-- Computable semantic cycle-block certification check composing `extend_sat_startMeansBlock`,
`partitionCycleBlocks`, and intended-model fact rules. -/
def cycleSemCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let part := Inox.Rules.partitionCycleBlocks r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  decide (Inox.Rules.targetsOf r.fresh).Nodup &&
    cycleSemStagesCheck r part.stages &&
    coversFreshB r part.stages &&
    apartStages (dataOf r) (sigsR r) Γ part.stages &&
    witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    part.remainingFacts.all (cycleSemFactCheck R r L part.stages)

theorem cycleSemCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) :
    cycleSemCheck { R with interps := is } r L = cycleSemCheck R r L := by
  simp only [cycleSemCheck, witFlag_interps]
  rfl

private theorem cycleSemBaseCov_sound [FunTyping] [FunCodes] {G : Graph} {O : Oracle}
    {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
    (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS_sig : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs))
    (hnd : (Inox.Rules.targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G (linkProgram R r L) (dataOf r) (sigsR r) s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b,
      a = (nm x, trT (dataOf r) T,
        tr (dataOf r) (sigsR r) ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b) ∧
      (QTyped O (linkProgram R r L) (dataOf r) T ∨
        QGuarded G O (linkProgram R r L) (dataOf r) (Env.Env [] bs) x T b) ∧
      QBinder (dataOf r) (sigsR r) x T ∧
      HasTy (dataOf r) (sigsR r)
        ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b .BooleanType ∧
      asmC G O (linkProgram R r L) (Env.Env [] bs) [.Param x T] b = some true)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (hRr : RrOk G O (linkProgram R r L) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hNA : resultRefsOf R r L ≠ [] → NoApp (sigsR r))
    (htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (hAdt : L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    (hRa : RaOk G O (linkProgram R r L) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L))
    {t : Term} (ht : cycleSemBaseCov R r L t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) assums t := by
  intro M hI hsat
  simp only [cycleSemBaseCov, Bool.or_eq_true] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · exact Inox.Sources.holds_sourceFact hO hty hS_sig hP hE hI
      ⟨hsat.1, fun a ha => hsat.2 a (hsub ha)⟩ (List.contains_iff_mem.mp ht)
  · exact Inox.Rules.holds_reachedIT hO hTW hty hS_sig hP rfl hEnv rfl rfl rfl hnd hbase hE hEB
      halls hRr hNA hRa ht hsub M hI hsat
  · exact Inox.Rules.holds_enablesI hO hTW hty hS_sig hP hEnv hnd hbase hE halls ht hsub M hI hsat
  · exact Inox.Rules.holds_queryIT_nf hO hTW hty hS_sig hP rfl hEnv rfl rfl rfl hnd hbase hE hEB
      halls hqs (fun _ => rfl) (fun _ x A _ hx => htot x A hx)
      (fun h => Inox.AdtTypings.adtOkNF_of_adtOk (hAdt h)) ht hsub M hI hsat

/-- `no_input_solution_cycleSem`, at a fixed input `R`. -/
theorem no_input_solution_cycleSem_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : plainCheck r = true) (hcyc : cycleSemCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  simp only [cycleSemCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at hcyc
  obtain ⟨⟨⟨⟨⟨⟨hnd, hstg⟩, hcovFr⟩, hap⟩, hwit⟩, hsk⟩, hall⟩ := hcyc
  refine with_rulesIT_model_base hO hEC hRsp hty hsrc L hgL hplain hwit hsk hlink htyped hft hfnT
    hinst hit hTW hTQ hsol fun {G} {bs} hS_sig hP hEnv hbase hE hEB halls hcx hWv hqs
    hRr hNA htot hAdt hRa _ hTysG hTV M0 hA0 hsat0 => ?_
  let stages := (Inox.Rules.partitionCycleBlocks r).stages
  let rem := Inox.Rules.remainingStageFacts r stages
  let defsList := Inox.Rules.extendStages r.base stages
  simp only [cycleSemStagesCheck, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hstg
  obtain ⟨⟨hloop, hderived⟩, hmem⟩ := hstg
  obtain ⟨cmds, hParse⟩ := termSteps_parse hr
  have hno0 := no_model_of_accept sound certificate checked r.assums cmds hAccept hParse
  have hno : ∀ M, ¬ Satisfies M
      (extend defsList (rem.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause))) :=
    fun M ⟨hwf, h⟩ =>
      hno0 M ⟨hwf, fun a ha => by
        have hm := hmem a ha
        simp only [List.mem_append] at hm
        exact hm.elim (h a) fun ht => htrust a ht M hwf⟩
  have hsubFr : extend r.base r.fresh ⊆ defsList := mem_extend_of_coversFresh hcovFr
  have hD : DataOk (dataOf r) := dataOk_of_check (by
    simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  obtain ⟨M1, hA1, hsat1, hsem1⟩ :=
    extend_sat_stages_sem hO hTW hty hS_sig hP hEnv hbase hE halls stages r.base r.base
      (addClauseNames {} r.base) [] (namesCover_base r.base) (fun _ => Iff.rfl)
      (by simp) (by simp)
      (fun c hc => by
        simp only [List.nil_append] at hc
        unfold Inox.Rules.isCyc
        exact List.contains_iff_mem.mpr (List.mem_map_of_mem (f := __eo_to_smt) hc))
      hloop (keeps_of_apartStages hap) M0 hA0 hsat0 (by simp)
  have hI1 : Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M1 :=
    intended_of_coversFresh hA1 hcovFr (fun st hst => hsem1 st (by simpa using hst))
  let GoodAll : SmtModel → Prop := fun M =>
    Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧
    ∀ stage ∈ stages, ∀ st ∈ stage.steps,
      Inox.Rules.SemOnly (Inox.Rules.StartMeans G O (linkProgram R r L) (dataOf r) (sigsR r) r) st M
  have hfacts : FactsHold GoodAll defsList rem := by
    refine factsHold_of_remaining_all hall fun {_t} ht {_assums} hsub htw M hM hsat => ?_
    have hsubF : extend r.base r.fresh ⊆ _ := fun a ha => hsub (hsubFr ha)
    have hsubD : defsList ⊆ _ := hsub
    simp only [cycleSemFactCheck, Bool.or_eq_true] at ht
    rcases ht with ((((ht | ht) | ht) | ht) | ht) | ht
    · exact cycleSemBaseCov_sound hO hTW hty hS_sig hP hEnv hnd hbase hE hEB halls hqs
        hRr hNA htot hAdt hRa ht hsubF M hM.1 hsat
    · refine Inox.Sources.holds_axiom hty (fun M' hM' hwf hb => hcx M' hM'.1 hwf hb) ht ?_
        M hM hsat
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hsubF ha
      · rcases htw a ha with h | h
        · exact hsubD h
        · exact h
    · exact Inox.Rules.holds_openJunctionB hty ht hsubF M hM.1 hsat
    · exact Inox.Rules.holds_extraRulesB hO hTW hty hS_sig hP hEnv rfl rfl rfl hnd hbase hE halls
        hWv ht hsubF M hM.1 hsat
    · have hlaws : Inox.Rules.EqLaws G O (linkProgram R r L) (dataOf r) (sigsR r) (eqIdsOf r) :=
        Inox.Rules.eqLaws_of_check hO hS_sig hP hEB (eqLawsCheck_eqIdsOf r)
      exact Inox.Rules.holds_equalityI hO hTW hty hS_sig hP hEnv hnd hbase hE halls hlaws ht hsubF
        M hM.1 hsat
    · refine Inox.entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
        (kSound_stageBaseLits hty ⟨hsat.1, fun a ha => hsat.2 a (hsubD ha)⟩) ht
      intro c hc
      simp only [cycleSemClausesOf, List.mem_append] at hc
      rcases hc with (((hc | hc) | hc) | hc) | hc
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        exact hsat.2 u (hsubD hu)
      · exact guardedTrueOfStages_sound hty hsubD hsat
          (fun stage hs st hst hne => by
            have hstM := hM.2 stage hs st hst
            cases st <;> first | exact hstM | simp [isEnablesStep] at hne) c hc
      · exact eval_exhaustClauses hty hsat.1 hD _ c hc
      · exact typedVarsX_hold hO hTW hD hTysG hTV (hM.1.1.1 1) hM.1.1.2.1 c hc
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        exact cycleSemBaseCov_sound hO hTW hty hS_sig hP hEnv hnd hbase hE hEB halls hqs
          hRr hNA htot hAdt hRa (List.mem_filter.mp hu).2 hsubF M hM.1 hsat
  have hrest : StepsOk GoodAll defsList
      (rem.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) :=
    stepsOk_append (stepsOk_facts hfacts)
      (stepsOk_derived hty _ (fun _ ht => mem_extend ht) fun d hd =>
        ⟨(hderived d hd).1.1, (hderived d hd).1.2, (hderived d hd).2⟩)
  obtain ⟨M2, _, hsat2⟩ := extend_sat_good hty _ _ _ hrest M1
    ⟨hI1, fun stage hs st hst => hsem1 st (by
      simpa [stageSteps] using List.mem_flatMap.mpr ⟨stage, hs, hst⟩)⟩ hsat1
  exact hno M2 hsat2

/-- Soundness of `cycleSemCheck` across all well-typed interpretations of `R`. -/
theorem no_input_solution_cycleSem {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    {fns : FnHints} {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : plainCheck r = true) (hcyc : cycleSemCheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_cycleSem_at sound hO hEC hRsp hty hAccept hr htrust hsrc L
    hplain (by rw [cycleSemCheck_interps]; exact hcyc) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) rfl
    hit hTW (by rw [lp_interps]; exact hTQ) hgL

end Inox.Certify
