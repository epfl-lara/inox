/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamPairs
import all Inox.FEval
import all Inox.Rules.LamCheck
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
# The lambdas that the rules know of a query

`lamTab` collects the lambdas of the query and those of the bodies of functions, and the codes of these
have the meaning that the rules about lambdas need (`lamTab_means`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The lambdas that the rules know of the query. -/
def lamTab (R : InputRead) (r : TermSteps) (L : Link) : LamTab :=
  ⟨lamCodesOf R r L ++ liftCodesOf R r L, lamFailsOf R r L,
    fun q1 q2 => lamPairB L q1 q2 || liftPairB q1 q2⟩

theorem lamTab_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamTab { R with interps := is } r L = lamTab R r L := by
  have h2 : ∀ L', lamFailOkB { R with interps := is } r L' = lamFailOkB R r L' := fun L' => by
    funext u e
    simp only [lamFailOkB, lamCond_interps, sig_interps, simpBodiesRev_interps, reflB_interps]
    rfl
  simp only [lamTab, lamCodesOf_interps, liftCodesOf, liftsOf_interps, lamFailsOf, h2, withRefs_interps]

/-- The equalities of the lambdas that the query names, applied or not, that the equalities of the terms
of what they capture imply (`refPairs`). -/
def lamEqX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  lamEqClauses (lamNames R r L) (refPairs R r L)

theorem lamEqX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamEqX { R with interps := is } r L = lamEqX R r L := by
  simp only [lamEqX, refPairs_interps]
  rfl

/-- **The codes of the lambdas of the query have their meaning** in the models that agree with the
graph of the link. -/
theorem lamTab_means [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hR : O.Respects)
    {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs : List Value}
    (hG : G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L0) (dataOf r) (sigsR r) e)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    (lamTab R r L0).Means G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  unfold lamTab
  have hD : Decides O R.program := decides hO hR hTW _
  -- the lambdas of the table are ones of the link of the graph
  have hok : ∀ q ∈ lamCodesOf R r L0, ∃ u e, lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = true ∧
      lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = some q :=
    fun q hq => lamCodesOf_ok hL hq
  have hpair : lamPairB L0 = lamPairB L := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> rfl
  have hlift : ∀ q ∈ liftCodesOf R r L0, ∃ l, liftOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) l = true ∧
      l.code (dataOf r) = q := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    exact ⟨l, liftsOf_ok hL hl, rfl⟩
  -- no variable of the query is the code of a lambda of the body of a function
  have hinfo : ∀ q ∈ liftCodesOf R r L0, lamInfo L (LamCode.codeVar q) = none := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := hlift q hq
    unfold liftOkB at hl
    split at hl
    · simp only [Bool.and_eq_true] at hl
      exact Option.isNone_iff_eq_none.mp hl.2
    · cases hl
  refine ⟨fun q hq => ?_, fun q hq => ?_, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨u, e, he, hqe⟩ := hok q hq
      exact lamCode_runs hO hR hD hTW hG hL hinst hty hS hP hbs hEnv hw hcalls hV he hqe
    · obtain ⟨l, hl, rfl⟩ := hlift q hq
      exact liftLam_runs hO hR hD hTW hG hL hty hS hP hbs hEnv hw hcalls hV hl
  · obtain ⟨hq, hf⟩ := List.mem_filter.mp hq
    obtain ⟨u, e, he, hqe⟩ := hok q hq
    obtain ⟨rfl, rfl⟩ := lamCode_eq hqe
    simp only [Bool.and_eq_true] at hf
    refine lamCode_failsAs hO hR hD hTW hL hinst hty hS hP hEB hbs hEnv hw hcalls hV he ?_ hqe
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact (congrFun (congrFun (lamFailOkB_inBs R r _ _) _) _).trans hf.1
    · exact (congrFun (congrFun (lamFailOkB_inBs R r _ _) _) _).trans hf.2
  · intro q1 hq1 q2 hq2 hE hg1 hg2 xs hT hC
    rcases Bool.or_eq_true_iff.mp hE with hE | hE
    · rw [hpair] at hE
      have hq : ∀ q, q ∈ lamCodesOf R r L0 ++ liftCodesOf R r L0 →
          lamInfo L (LamCode.codeVar q) ≠ none → q ∈ lamCodesOf R r L0 := fun q hq hne =>
        (List.mem_append.mp hq).resolve_right fun h => hne (hinfo q h)
      have hne : lamInfo L (LamCode.codeVar q1) ≠ none ∧ lamInfo L (LamCode.codeVar q2) ≠ none := by
        simp only [lamPairB, Bool.and_eq_true] at hE
        revert hE
        cases lamInfo L (LamCode.codeVar q1) <;> cases lamInfo L (LamCode.codeVar q2) <;> simp
      exact lamCodes_same hL hbs hV hok q1 (hq q1 hq1 hne.1) q2 (hq q2 hq2 hne.2) hE hg1 hg2 xs hT hC
    · exact liftPair_same hE hT hC

/-- **The lambdas that the query names are equal where the terms that they capture are**, in the models
that agree with the graph of the link. -/
theorem lamNames_eq [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) : LamsEq (lamNames R r L0) (refPairs R r L0) M := by
  intro n1 hn1 n2 hn2 hg1 hg2 ts hts ht
  have hsrc : ∀ Γ, lamPairs R L0 (dataOf r) Γ = lamPairs R L (dataOf r) Γ := by
    intro Γ
    obtain ⟨_, rfl | rfl⟩ := hL.link <;>
      refine (congrFun (lamPairs_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _) Γ).symm <;> rfl
  have hok2 : ∀ n, srcOk2 R r L0 n = true → srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n = true := by
    intro n h
    simp only [srcOk2, Bool.and_eq_true] at h
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · rw [← h.1]
      exact congrFun (congrFun (congrFun (congrFun (srcOkB_inBs R _ _) _) _) _) n
    · rw [← h.2]
      exact congrFun (congrFun (congrFun (congrFun (srcOkB_inBs R _ _) _) _) _) n
  unfold refPairs at hts
  split at hts
  swap
  · cases hts
  next h2 =>
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h2
  rw [hsrc] at hts
  unfold lamPairs at hts
  split at hts
  swap
  · cases hts
  next s1 s2 hs1 hs2 =>
  have hat : ∀ n ∈ lamNames R r L0, __smtx_model_eval M n.guard = .Boolean true →
      srcOk2 R r L0 n.ref = true →
      ∀ s, lamSrc? R L (dataOf r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n.ref = some s → s.okB = true →
      s.At R L O (dataOf r) bs M n.code := by
    intro n hn hg h s hs hok'
    rcases lamNames_mem hn with ⟨c, C, hc, rfl⟩ | ⟨sg, caps, defs, rfl⟩
    · exact queryLam_at hL hS.data hbs hEnv hV hc (hok2 _ h) hs hok'
    · exact liftedLam_at hO hL hty hS hP hbs hEnv hw hcalls hV (hok2 _ h) hs (guard_defs hg).1
  obtain ⟨ok1, ok2⟩ := srcPairs_ok hts
  exact srcPairs_eq hO hTW hS.data (hat n1 hn1 hg1 h1 s1 hs1 ok1) (hat n2 hn2 hg2 h2 s2 hs2 ok2) hts ht

end Inox.Certify
