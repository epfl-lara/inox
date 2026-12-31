/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
import all Inox.FEval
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
# The values of the variables for the truth of quantifiers

The query gives a Boolean variable that stands for the truth of a quantifier of the input
(`Link.truth`) whether the quantifier holds, or whether it doesn't fail (`truthVal`). The two differ
where the semantics doesn't determine the truth of the quantifier.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- What `Link.truth` says. -/
theorem truth_spec {R : InputRead} {r : TermSteps} {L : Link} {y : Id} {e : Expr}
    (h : L.truth R r y = some e) :
    L.pre y = none ∧ (L.wkeys R).lookup y = none ∧
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType ∧
      (.Variable y ∈ queryOf r.tuples (appIds r) r.query → R.decides true e = true) ∧
      (.Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query → R.decides false e = true) := by
  unfold Link.truth at h
  obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, fun hq => ?_, fun hq => ?_⟩
  · revert h3
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  · simpa using h4 _ hq
  · simpa using h4 _ hq

/-- Where the constraints decide a quantifier, it holds or fails where they hold. -/
theorem decides_spec {O : Oracle} (hO : O.Sound) {R : InputRead} {P : Program} {env : Env} {b : Bool}
    {e : Expr} (h : R.decides b e = true)
    (hq : ∀ q ∈ R.queryProps, ∃ n, ftruth noGraph O P n env q = .Ok true) :
    ∃ n, ftruth noGraph O P n env e = .Ok b := by
  obtain ⟨q, hm, h⟩ := List.any_eq_true.mp h
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨n, hn⟩ := hq q hm
  exact ⟨n, exprEq_eq _ _ _ h.2 ▸ h.1 ▸ signs_spec hO Inox.FLocal.asmC_local 1000 true q hn x hx⟩

open Classical in
/-- The value that the query gives a variable `y` for the truth of a quantifier of the input, in
the environment `env` of a solution: whether the quantifier holds, where the query says what
follows from this (`truthPos`), and whether it doesn't fail otherwise. -/
noncomputable def truthVal (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (env : Env)
    (y : Id) : Option Bool :=
  (L.truth R r y).map fun e =>
    if truthPos r y then decide (∃ n, ftruth noGraph O R.program n env e = .Ok true)
    else decide (¬ ∃ n, ftruth noGraph O R.program n env e = .Ok false)

/-- An implication whose premise is false is true. -/
theorem feval_implies_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {g b : Expr} (hg : feval G O P fuel env g = .Ok (.BoolV false)) :
    feval G O P fuel env (.Implies g b) = .Ok (.BoolV true) := by
  rw [fevalA]
  simp only [feval_boolA, hg]
  simp

/-- The variable for the truth of a quantifier that holds is true. -/
theorem truthVal_true {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env} {y : Id} {e : Expr} (h : L.truth R r y = some e)
    (he : ∃ n, ftruth noGraph O R.program n env e = .Ok true) :
    truthVal O R r L env y = some true := by
  simp only [truthVal, h, Option.map_some, Option.some.injEq]
  split
  · simpa only [decide_eq_true_eq] using he
  obtain ⟨n, hn⟩ := he
  simp only [decide_eq_true_eq]
  rintro ⟨m, hm⟩
  cases Inox.FMono.ftruth_detA hO hn hm

/-- The variable for the truth of a quantifier that fails is false. -/
theorem truthVal_false {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env} {y : Id} {e : Expr} (h : L.truth R r y = some e)
    (he : ∃ n, ftruth noGraph O R.program n env e = .Ok false) :
    truthVal O R r L env y = some false := by
  simp only [truthVal, h, Option.map_some, Option.some.injEq]
  split
  · simp only [decide_eq_false_iff_not]
    rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ := he
    cases Inox.FMono.ftruth_detA hO hn hm
  · simpa only [decide_eq_false_iff_not, not_not] using he

/-- A variable that stands for the truth of a quantifier and that a literal of the query is about has
the value that the literals say, where the constraints hold. -/
theorem truthVal_lit {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env} {y : Id} {e : Expr} (h : L.truth R r y = some e)
    (hq : ∀ q ∈ R.queryProps, ∃ n, ftruth noGraph O R.program n env q = .Ok true)
    (hy : .Variable y ∈ queryOf r.tuples (appIds r) r.query ∨
      .Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query) :
    truthVal O R r L env y = some (!negated (queryOf r.tuples (appIds r) r.query) y) := by
  obtain ⟨-, -, -, ht, hf⟩ := truth_spec h
  cases hn : negated (queryOf r.tuples (appIds r) r.query) y with
  | true =>
    obtain ⟨q, hm, hz⟩ := List.any_eq_true.mp hn
    split at hz
    · next z =>
      obtain rfl := beq_iff_eq.mp hz
      exact truthVal_false hO h (decides_spec hO (hf hm) hq)
    · cases hz
  | false =>
    rcases hy with hy | hy
    · exact truthVal_true hO h (decides_spec hO (ht hy) hq)
    · rw [show negated (queryOf r.tuples (appIds r) r.query) y = true from
        List.any_eq_true.mpr ⟨_, hy, by simp⟩] at hn
      cases hn

/-- The value of a variable for the truth of a quantifier is the truth of the quantifier, or the
one from which the query says that nothing follows (`truthPos`). -/
theorem truthVal_cases (O : Oracle) {R : InputRead} {r : TermSteps} {L : Link}
    (env : Env) {y : Id} {e : Expr} (h : L.truth R r y = some e) :
    ∃ c, truthVal O R r L env y = some c ∧
      ((∃ n, ftruth noGraph O R.program n env e = .Ok c) ∨ c = !truthPos r y) := by
  simp only [truthVal, h, Option.map_some, Option.some.injEq, exists_eq_left']
  cases truthPos r y
  · by_cases hf : ∃ n, ftruth noGraph O R.program n env e = .Ok false
    · exact .inl (by simp [hf])
    · exact .inr (by simp [hf])
  · by_cases hf : ∃ n, ftruth noGraph O R.program n env e = .Ok true
    · exact .inl (by simp [hf])
    · exact .inr (by simp [hf])

end Inox.Joined
