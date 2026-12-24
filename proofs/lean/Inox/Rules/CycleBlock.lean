/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Kinds
public import Inox.ClassCodes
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
# `Enables`, up to the equalities that a blocker makes known

`enablesEqB` extends `enablesI` by closing the arguments of the calls under chains of equalities
and nested `Apply` congruences among what a blocker makes known, proved sound in the intended model
(`holds_enablesEqB`).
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

/-! ## Equality-aware `Enables` (`enablesEqB`) -/

section EqualityEnables

/-- Positive equality pairs `(= x y)` recorded in `K`. -/
def eqPairs (K : List (SmtTerm × Bool)) : List (SmtTerm × SmtTerm) :=
  K.filterMap fun p => match p with
    | (.eq x y, true) => some (x, y)
    | _ => none

/-- Single undirected expansion step along equality edges `pairs`, deduplicated. -/
def eqStepTerms (pairs : List (SmtTerm × SmtTerm)) (acc : List SmtTerm) : List SmtTerm :=
  (acc ++ pairs.flatMap fun p =>
    if acc.contains p.1 then [p.2] else if acc.contains p.2 then [p.1] else []).eraseDups

/-- Iterates `eqStepTerms` with early cutoff once no new equal terms are discovered. -/
def eqCloseLoop (pairs : List (SmtTerm × SmtTerm)) : Nat → List SmtTerm → List SmtTerm
  | 0, acc => acc
  | n + 1, acc =>
    let next := eqStepTerms pairs acc
    if next.length == acc.length then acc else eqCloseLoop pairs n next

/-- All terms reachable from `u` by chains of positive equalities in `K` (always starting with `u`). -/
def eqClose (K : List (SmtTerm × Bool)) (u : SmtTerm) : List SmtTerm :=
  let pairs := eqPairs K
  eqCloseLoop pairs pairs.length [u]

/-- Non-empty well-typed non-RegLan guard ensuring equality soundness in `LogosTyping`. -/
def nonRegTermB (t : SmtTerm) : Bool :=
  !decide (__smtx_typeof t = SmtType.None) && !decide (__smtx_typeof t = SmtType.RegLan)

/-- Bounded equality-plus-`Apply`-congruence closure of `u` under `K`. -/
def termEqAltsK (K : List (SmtTerm × Bool)) : Nat → SmtTerm → List SmtTerm
  | 0, u => eqClose K u
  | d + 1, u =>
    let c0 := eqClose K u
    let deep := c0.flatMap fun w => match w with
      | .Apply f a =>
        if plainHead f && nonRegTermB f && nonRegTermB a then
          ((termEqAltsK K d f).filter plainHead).flatMap fun f' =>
            ((termEqAltsK K d a).map (.Apply f')).flatMap (eqClose K)
        else []
      | _ => []
    (c0 ++ deep).eraseDups

/-- Cartesian product of finite candidate lists. -/
def listProd {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (listProd xss).map (x :: ·)

/-- Candidate calls syntactically equal to `c` modulo `termEqAltsK K depth` on each argument
(including `c` itself when `depth ≥ 0`). -/
def callEqAlts (K : List (SmtTerm × Bool)) (c : SmtTerm) (depth : Nat := 3) : List SmtTerm :=
  (listProd ((smtArgs c).map (termEqAltsK K depth))).map (spine (smtHead c))

/-- Evaluation reaches `c` or a call equal to `c` under `K`'s equalities and `Apply` congruence. -/
def reachedByEq (eqs : List Equation) (base : List Term)
    (alls : List (native_String × SmtType × SmtTerm)) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  (callEqAlts K c).any (reachedBy0 eqs base alls J K)

/-- Parameterized equality-aware `Enables` fact check `(=> b c)`. -/
def enablesEqBP (r : TermSteps) (p : Paths) (J cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (t : Term) : Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) b) c =>
    decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    isCyc cyc c &&
    r.fresh.any (fun st => match st with
      | .enables c' _ => decide (c' = c)
      | _ => false) &&
    cands.all fun q => !decide (q.1 = __eo_to_smt c) ||
      reachedByEq p.eqs p.base p.alls J (p.under (__eo_to_smt b)) q.2
  | _ => false

/-- Equality-aware check for an `Enables` fact `(=> b c)` in `Intended G O P D S Γ env r`. -/
def enablesEqB (r : TermSteps) (t : Term) : Bool :=
  enablesEqBP r (pathsI r) (callsI r) (startCands r) (semTargets r) t

private theorem eval_ne_regLan_of_nonRegTermB (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {t : SmtTerm} (h : nonRegTermB t = true) :
    ∀ r, __smtx_model_eval M t ≠ .RegLan r := by
  simp only [nonRegTermB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  intro r hr
  have ht := (hty.1 M t hwf h.1).1
  rw [hr] at ht
  exact h.2 (by simpa [__smtx_typeof_value] using ht.symm)

private theorem eval_eq_symm_of_ne_reg {M : SmtModel} {x y : SmtTerm}
    (hxy : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true) :
    ((∀ r, __smtx_model_eval M x ≠ .RegLan r) →
      __smtx_model_eval M y = __smtx_model_eval M x ∧ ∀ r, __smtx_model_eval M y ≠ .RegLan r) ∧
    ((∀ r, __smtx_model_eval M y ≠ .RegLan r) →
      __smtx_model_eval M x = __smtx_model_eval M y ∧ ∀ r, __smtx_model_eval M x ≠ .RegLan r) := by
  constructor
  · intro hneX
    have heq : __smtx_model_eval M y = __smtx_model_eval M x := by
      simp only [__smtx_model_eval] at hxy
      unfold __smtx_model_eval_eq at hxy
      split at hxy
      · next r1 _ hx _ => exact absurd hx (hneX r1)
      · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hxy
        exact hxy.symm
    exact ⟨heq, fun r hr => hneX r (heq ▸ hr)⟩
  · intro hneY
    have heq : __smtx_model_eval M x = __smtx_model_eval M y :=
      eval_eq_true_eq hxy hneY
    exact ⟨heq, fun r hr => hneY r (heq ▸ hr)⟩

/-- Symmetric non-`RegLan` equality invariant: two terms agree on whether they evaluate to
`RegLan`, and evaluate to identical SMT values whenever not `RegLan`. -/
def SameNonReg (M : SmtModel) (u w : SmtTerm) : Prop :=
  ((∀ r, __smtx_model_eval M u ≠ .RegLan r) ↔ (∀ r, __smtx_model_eval M w ≠ .RegLan r)) ∧
  ((∀ r, __smtx_model_eval M w ≠ .RegLan r) → __smtx_model_eval M u = __smtx_model_eval M w)

private theorem sameNonReg_refl (M : SmtModel) (u : SmtTerm) : SameNonReg M u u :=
  ⟨Iff.rfl, fun _ => rfl⟩

private theorem sameNonReg_trans {M : SmtModel} {a b c : SmtTerm}
    (hab : SameNonReg M a b) (hbc : SameNonReg M b c) : SameNonReg M a c :=
  ⟨hab.1.trans hbc.1, fun hc =>
    have hbNR : ∀ r, __smtx_model_eval M b ≠ .RegLan r := hbc.1.mpr hc
    (hab.2 hbNR).trans (hbc.2 hc)⟩

private theorem sameNonReg_of_eq {M : SmtModel} {x y : SmtTerm}
    (hxy : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true) :
    SameNonReg M x y ∧ SameNonReg M y x := by
  have hev := eval_eq_symm_of_ne_reg hxy
  have iff_nr : (∀ r, __smtx_model_eval M x ≠ .RegLan r) ↔
      (∀ r, __smtx_model_eval M y ≠ .RegLan r) :=
    ⟨fun hx => (hev.1 hx).2, fun hy => (hev.2 hy).2⟩
  exact ⟨⟨iff_nr, fun hy => (hev.2 hy).1⟩, ⟨iff_nr.symm, fun hx => (hev.1 hx).1⟩⟩

private theorem sameNonReg_of_mem_eqStepTerms {M : SmtModel} {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {pairs : List (SmtTerm × SmtTerm)}
    (hpairs : ∀ p ∈ pairs, p ∈ eqPairs K)
    {u : SmtTerm} {acc : List SmtTerm}
    (hacc : ∀ w ∈ acc, SameNonReg M u w) :
    ∀ w ∈ eqStepTerms pairs acc, SameNonReg M u w := by
  intro w hw
  have hmem := List.mem_eraseDups.mp hw
  rcases List.mem_append.mp hmem with ha | hf
  · exact hacc w ha
  · obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.mp hf
    have hpK := hpairs p hp
    simp only [eqPairs, List.mem_filterMap] at hpK
    obtain ⟨q, hq, hqp⟩ := hpK
    rcases q with ⟨t, bl⟩
    have hqt : __smtx_model_eval M t = SmtValue.Boolean bl := hK _ hq
    cases t <;> cases bl <;> simp only [reduceCtorEq, Option.some.injEq] at hqp
    subst hqp
    rename_i x y
    have hxy := sameNonReg_of_eq hqt
    split at hw'
    · next hcx =>
      simp only [List.mem_singleton] at hw'
      subst hw'
      exact sameNonReg_trans (hacc x (List.contains_iff_mem.mp hcx)) hxy.1
    · split at hw'
      · next hcy =>
        simp only [List.mem_singleton] at hw'
        subst hw'
        exact sameNonReg_trans (hacc y (List.contains_iff_mem.mp hcy)) hxy.2
      · cases hw'

private theorem sameNonReg_of_mem_eqClose {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {u w : SmtTerm} (hw : w ∈ eqClose K u) : SameNonReg M u w := by
  unfold eqClose at hw
  suffices h : ∀ (n : Nat) (acc : List SmtTerm),
      (∀ z ∈ acc, SameNonReg M u z) → ∀ z ∈ eqCloseLoop (eqPairs K) n acc, SameNonReg M u z from
    h (eqPairs K).length [u] (fun z hz => by
      simp only [List.mem_singleton] at hz; rcases hz with rfl; exact sameNonReg_refl M z) w hw
  intro n
  induction n with
  | zero => intro acc hacc z hz; exact hacc z hz
  | succ n ih =>
    intro acc hacc z hz
    simp only [eqCloseLoop] at hz
    split at hz
    · exact hacc z hz
    · exact ih _ (sameNonReg_of_mem_eqStepTerms hK (fun _ hp => hp) hacc) z hz

private theorem sameNonReg_of_mem_termEqAltsK (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    ∀ (d : Nat) {u w : SmtTerm}, w ∈ termEqAltsK K d u → SameNonReg M u w
  | 0, u, w, hw => sameNonReg_of_mem_eqClose hK hw
  | d + 1, u, w, hw => by
    simp only [termEqAltsK] at hw
    have hmem := List.mem_eraseDups.mp hw
    rcases List.mem_append.mp hmem with hc0 | hdeep
    · exact sameNonReg_of_mem_eqClose hK hc0
    · obtain ⟨w0, hw0, hfa⟩ := List.mem_flatMap.mp hdeep
      have hw0S := sameNonReg_of_mem_eqClose hK hw0
      split at hfa
      · next f a =>
        split at hfa
        · next hnr =>
          simp only [Bool.and_eq_true] at hnr
          obtain ⟨f', hfMem, hrest⟩ := List.mem_flatMap.mp hfa
          obtain ⟨hf', hpF'⟩ := List.mem_filter.mp hfMem
          obtain ⟨a'', ha'', hclose⟩ := List.mem_flatMap.mp hrest
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha''
          have hfS := sameNonReg_of_mem_termEqAltsK hty hwf hK d hf'
          have haS := sameNonReg_of_mem_termEqAltsK hty hwf hK d ha'
          have hneF := eval_ne_regLan_of_nonRegTermB hty hwf hnr.1.2
          have hneA := eval_ne_regLan_of_nonRegTermB hty hwf hnr.2
          have hfEq : __smtx_model_eval M f = __smtx_model_eval M f' :=
            hfS.2 (hfS.1.mp hneF)
          have haEq : __smtx_model_eval M a = __smtx_model_eval M a' :=
            haS.2 (haS.1.mp hneA)
          have hevalEq : __smtx_model_eval M (.Apply f a) = __smtx_model_eval M (.Apply f' a') := by
            rw [eval_apply_plain M hnr.1.1 a, eval_apply_plain M hpF' a', hfEq, haEq]
          have hfaS : SameNonReg M (.Apply f a) (.Apply f' a') :=
            ⟨by rw [hevalEq], fun _ => hevalEq⟩
          exact sameNonReg_trans hw0S (sameNonReg_trans hfaS (sameNonReg_of_mem_eqClose hK hclose))
        · cases hfa
      · cases hfa

private theorem listProd_forall₂ {α : Type _} :
    ∀ {xss : List (List α)} {xs : List α}, xs ∈ listProd xss → List.Forall₂ (· ∈ ·) xs xss
  | [], xs, h => by simp [listProd] at h; subst h; exact .nil
  | ys :: yss, xs, h => by
    simp only [listProd, List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    exact .cons hy (listProd_forall₂ hzs)

private theorem forall₂_map_swap {α β : Type _} (f : α → List β) :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ (· ∈ ·) ys (xs.map f) → List.Forall₂ (fun x y => y ∈ f x) xs ys
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, .cons h1 h2 => .cons h1 (forall₂_map_swap f h2)

section SoundnessEqEnables

variable [FunTyping] [FunCodes]

set_option linter.unusedSectionVars false

/-- Congruence of `Called` under equal heads and model-equal arguments. -/
theorem called_of_eval_args {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {M : SmtModel} {c c' : SmtTerm}
    (hhd : smtHead c = smtHead c')
    (hlen : (smtArgs c).length = (smtArgs c').length)
    (hargs : ∀ p ∈ (smtArgs c).zip (smtArgs c'),
      __smtx_model_eval M p.1 = __smtx_model_eval M p.2)
    (h : Called G O P D S M c') : Called G O P D S M c := by
  obtain ⟨s, hs, us', vs, hc', hus', hvs, n, v, hres⟩ := h
  have hus'Eq : smtArgs c' = us' := by
    have := congrArg smtArgs hc'
    simpa [smtArgs_uconst_spine] using this
  have hhd'Eq : smtHead c' = .UConst (nm s.name) (s.toDef D).ty := by
    have := congrArg smtHead hc'
    simpa [smtHead_uconst_spine] using this
  have hmap : (smtArgs c).map (__smtx_model_eval M) = (smtArgs c').map (__smtx_model_eval M) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.length_map] at hi1 hi2
    simp only [List.getElem_map]
    exact hargs ((smtArgs c)[i], (smtArgs c')[i])
      (List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip, hi1, hi2], by simp [List.getElem_zip]⟩)
  refine ⟨s, hs, smtArgs c, vs, ?_, ?_, hvs, n, v, hres⟩
  · rw [← hhd'Eq, ← hhd, spine_head_args]
  · rw [hmap, hus'Eq, hus']

/-- If `c' ∈ callEqAlts K c d` is `Called`, then `c` is `Called`. -/
theorem called_of_callEqAlts {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {c c' : SmtTerm} {d : Nat}
    (hc' : c' ∈ callEqAlts K c d) (h : Called G O P D S M c') : Called G O P D S M c := by
  obtain ⟨us', hus', rfl⟩ := List.mem_map.mp hc'
  have hfa := forall₂_map_swap (termEqAltsK K d) (listProd_forall₂ hus')
  have hhd : smtHead c = smtHead (spine (smtHead c) us') := by
    rw [smtHead_spine, smtHead_smtHead]
  have hargsEq : smtArgs (spine (smtHead c) us') = smtArgs (smtHead c) ++ us' := smtArgs_spine _ _
  have hhdArgsNil : smtArgs (smtHead c) = [] := smtArgs_smtHead c
  rw [hhdArgsNil, List.nil_append] at hargsEq
  have hlen : (smtArgs c).length = (smtArgs (spine (smtHead c) us')).length := by
    rw [hargsEq]
    exact List.Forall₂.length_eq hfa
  refine called_of_eval_args hhd hlen (fun p hp => ?_) h
  rw [hargsEq] at hp
  obtain ⟨_, _, us0, vs, hc0, hus0, _, _, _, _⟩ := h
  have hus0Eq : us' = us0 := by
    have := congrArg smtArgs hc0
    simpa [hargsEq, smtArgs_uconst_spine] using this
  have hneUs' : ∀ u' ∈ us', ∀ r, __smtx_model_eval M u' ≠ .RegLan r := by
    intro u' hu' r hr
    have hu0 : u' ∈ us0 := hus0Eq ▸ hu'
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp hu0
    have hvs_lt : i < vs.length := by
      have hlm := congrArg List.length hus0
      simp only [List.length_map] at hlm
      omega
    have hmv : __smtx_model_eval M us0[i] = trV D vs[i] := by
      have hgm := congrArg (fun l => l[i]?) hus0
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hvs_lt,
        Option.map_some, Option.some.injEq] at hgm
      exact hgm
    rw [hui] at hmv
    exact trV_ne_regLanV D _ r (hmv.symm.trans hr)
  suffices hz : ∀ {xs ys : List SmtTerm} {q : SmtTerm × SmtTerm},
      List.Forall₂ (fun x y => y ∈ termEqAltsK K d x) xs ys →
      (∀ y ∈ ys, ∀ r, __smtx_model_eval M y ≠ .RegLan r) →
      q ∈ xs.zip ys → __smtx_model_eval M q.1 = __smtx_model_eval M q.2 from
    hz hfa hneUs' hp
  intro xs ys q hrel hneY hq
  induction hrel with
  | nil => simp at hq
  | @cons x y _ _ hxy _ ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact (sameNonReg_of_mem_termEqAltsK hty hwf hK d hxy).2 (hneY y List.mem_cons_self)
    · exact ih (fun z hz => hneY z (List.mem_cons_of_mem _ hz)) hq

/-- Equality-aware `Enables`: a fact `(=> b c)` accepted by `enablesEqB r` holds in
`Intended G O P D S Γ env r`. -/
theorem holds_enablesEqB {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls)
    {t : Term} (ht : enablesEqB r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hI hsat
  unfold enablesEqB enablesEqBP at ht
  split at ht
  · next b c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
    obtain ⟨⟨⟨hbool, hcy⟩, st, hst, hc⟩, hchk⟩ := ht
    cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hc
    case enables c' _ =>
      subst hc
      have hctx := ctx_intended hty hI hnd hsub hsat hbase hE halls
      have hJ := inv_callsI hO hTW hty hS hP hEnv hDr hSr hEB hI hctx
      refine enables_fact_of_means hty hsat.1 hbool
        ((hI.2 _ hst).trans (startMeans_sem hcy)) fun hbv q hq hq1 => ?_
      have hK : KSound M ((pathsI r).under (__eo_to_smt b)) :=
        kSound_under hty hctx.wf
          (kSound_append (kSound_closeK hctx.close ((pathsI r).defs.length + (pathsI r).ones.length)
            (lits_sound (__eo_to_smt b) true hbv)) hctx.known)
      rcases hchk q hq with hne | hreach
      · exact absurd hq1 hne
      · simp only [reachedByEq, List.any_eq_true] at hreach
        obtain ⟨c'', hc'', hrb⟩ := hreach
        exact called_of_callEqAlts hty hsat.1 hK hc''
          (called_of_reachedBy0 hO hTW hty hS hP hEnv hctx hJ hK hrb)
  · cases ht

end SoundnessEqEnables

end EqualityEnables

end Inox.Rules
