/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Skolem
import Inox.Reached
import Inox.Joined
import Inox.Incremental

/-!
# Facts justified by the tags of their clauses

Each clause of a template has a tag: the case of the template generator that made it and its role
in that case (`ClauseTag`). A fact that the check doesn't cover may hold, given the clauses and the
facts before it, in the models of `TrustedFacts` by what its tag says it is.

## Instances of quantifiers at their counterexamples

A counterexample instance `(=> g (= c u))` defines the local symbol `c` of a quantifier `q` of the
query by its instance `ψ = u` at a symbol `k` (`TermSteps.skolems`), which the source expressions
have in place of `q`: `k` is then a variable of the query that they read. Where the value of `k` is
a counterexample of `q` (`CxOk`), as the link with the input can choose it to be, the quantifier
holds where `ψ` does, and so does each instance of it: a fact `(=> g φ)` where `φ` is an
instance of `q` and `(=> g ψ)` follows from the clauses before it (`cxCoveredBy`).

The steps of `Inox/Extend.lean` (`Step.skolem`) state the same of a fresh `k`.
-/

namespace Inox.Justified

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-- The value of the counterexample of each counterexample instance is one: where its instance
`ψ` is true, so is its quantifier `q`. -/
def CxOk (r : TermSteps) (M : SmtModel) : Prop :=
  ∀ c k q ψ, (c, k, q, ψ) ∈ r.skolems →
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true →
    __smtx_model_eval M (__eo_to_smt q) = SmtValue.Boolean true

/-- The counterexamples of the quantifiers of bodies: for each skolem step of the counterexample
`k` of `q`, with the instance `ψ`, the local symbols `c` that a guarded definition gives the value
of `ψ`, or of `(=> true ψ)`. The skolem step states `(=> ψ q)`, so where the clauses hold, these
counterexamples are ones (`cxOkJ_of`). -/
def bodySkolems (r : TermSteps) : List (Term × Term × Term × Term) :=
  r.fresh.flatMap fun st => match st with
    | .skolem k q ψ => r.fresh.filterMap fun st' => match st' with
      | .defineGuarded c _ rhs =>
        if rhs = ψ ∨ rhs = mkImp (.Boolean true) ψ then some (c, k, q, ψ) else none
      | _ => none
    | _ => []

/-- The counterexamples of the quantifiers of the query and of the bodies. -/
def skolemsJ (r : TermSteps) : List (Term × Term × Term × Term) :=
  r.skolems ++ bodySkolems r

/-- `CxOk` of the counterexamples of the query and of the bodies. -/
def CxOkJ (r : TermSteps) (M : SmtModel) : Prop :=
  ∀ c k q ψ, (c, k, q, ψ) ∈ skolemsJ r →
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true →
    __smtx_model_eval M (__eo_to_smt q) = SmtValue.Boolean true

/-- Where the counterexamples of the query are ones and the clauses of the steps hold, so are
those of the bodies. -/
theorem cxOkJ_of {r : TermSteps} {M : SmtModel} (hcx : CxOk r M) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true)
    (hext : ∀ a ∈ extend r.base r.fresh, a ∈ A) : CxOkJ r M := by
  intro c k q ψ hmem hψ
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hcx c k q ψ hmem hψ
  simp only [bodySkolems, List.mem_flatMap] at hmem
  obtain ⟨st, hst, hmem⟩ := hmem
  cases st with
  | skolem k' q' ψ' =>
    simp only [List.mem_filterMap] at hmem
    obtain ⟨st', -, hm⟩ := hmem
    cases st' with
    | defineGuarded c' g' rhs =>
      simp only at hm
      split at hm
      · cases hm
        have hcl := hA _ (hext _ (clause_mem_extend (t := mkImp ψ q) hst (by simp [Step.clauses])))
        rw [eo_to_smt_mkImp] at hcl
        rcases imp_true hcl with h0 | h0
        · rw [hψ] at h0; cases h0
        · exact h0
      · cases hm
    | _ => simp at hm
  | _ => simp at hmem

/-- `t` follows from the clauses `A`, or `(=> g φ)` where `φ` follows from them and the literals
of `g`; or `t` is an instance `φ` of the quantifier `q` of a counterexample, or `(=> g φ)`, where
`ψ`, the instance of `q` at the counterexample, or `(=> g ψ)`, follows from the clauses `A`, `ψ`
or `(= (=> true ψ) true)` from them and the literals of `g`. -/
def cxCoveredBy (r : TermSteps) (A : List Term) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    (entailedBy [] (A.map __eo_to_smt) [] (__eo_to_smt t) ||
    (match t with
      | .Apply (.Apply (.UOp .imp) g) φ =>
        entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true) (__eo_to_smt φ)
      | _ => false) ||
    (skolemsJ r).any fun (_, _, q, ψ) =>
      (Instantiate.instanceOf q t && entailedBy [] (A.map __eo_to_smt) [] (__eo_to_smt ψ)) ||
        match t with
        | .Apply (.Apply (.UOp .imp) g) φ =>
          Instantiate.instanceOf q φ &&
            (entailedBy [] (A.map __eo_to_smt) [] (__eo_to_smt (mkImp g ψ)) ||
              entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true) (__eo_to_smt ψ) ||
              entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true)
                (__eo_to_smt (.Apply (.Apply (.UOp .eq) (mkImp (.Boolean true) ψ))
                  (.Boolean true))))
        | _ => false)

/-- `cxCoveredBy`, with what the entailments of the same clauses and literals share computed
once (`EntailCache`). -/
def cxCoveredByFast (r : TermSteps) (A : List Term) (t : Term) : Bool :=
  let c0 := entailCache [] (A.map __eo_to_smt) []
  match t with
  | .Apply (.Apply (.UOp .imp) g) φ =>
    let cg := entailCache [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true)
    decide (__smtx_typeof (__eo_to_smt (.Apply (.Apply (.UOp .imp) g) φ)) = SmtType.Bool) &&
      (c0.entailedBy (__eo_to_smt (.Apply (.Apply (.UOp .imp) g) φ)) ||
      cg.entailedBy (__eo_to_smt φ) ||
      (skolemsJ r).any fun (_, _, q, ψ) =>
        (Instantiate.instanceOf q (.Apply (.Apply (.UOp .imp) g) φ) &&
            c0.entailedBy (__eo_to_smt ψ)) ||
          (Instantiate.instanceOf q φ &&
            (c0.entailedBy (__eo_to_smt (mkImp g ψ)) || cg.entailedBy (__eo_to_smt ψ) ||
              cg.entailedBy (__eo_to_smt (.Apply (.Apply (.UOp .eq) (mkImp (.Boolean true) ψ))
                (.Boolean true))))))
  | t =>
    decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
      (c0.entailedBy (__eo_to_smt t) ||
      (skolemsJ r).any fun (_, _, q, ψ) =>
        Instantiate.instanceOf q t && c0.entailedBy (__eo_to_smt ψ))

@[csimp] theorem cxCoveredBy_eq_fast : @cxCoveredBy = @cxCoveredByFast := by
  funext r A t
  unfold cxCoveredBy cxCoveredByFast
  simp only [entailCache_entailedBy]
  split
  · rfl
  · simp only [Bool.or_false]

theorem imp_false_left {y : SmtValue} (hy : ∃ b, y = SmtValue.Boolean b) :
    __smtx_model_eval_imp (SmtValue.Boolean false) y = SmtValue.Boolean true := by
  obtain ⟨b, rfl⟩ := hy
  cases b <;> rfl

theorem imp_true_right {x : SmtValue} (hx : ∃ b, x = SmtValue.Boolean b) :
    __smtx_model_eval_imp x (SmtValue.Boolean true) = SmtValue.Boolean true := by
  obtain ⟨b, rfl⟩ := hx
  cases b <;> rfl

/-- What `cxCoveredBy` decides holds where the clauses `A` and `CxOk` do. -/
theorem cxCoveredBy_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOkJ r M) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) {t : Term}
    (h : cxCoveredBy r A t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [cxCoveredBy, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  have hK : KSound M [] := fun _ hp => absurd hp List.not_mem_nil
  have hC : ∀ x ∈ A.map __eo_to_smt, __smtx_model_eval M x = SmtValue.Boolean true := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hA a ha
  simp only [Bool.or_eq_true] at h
  rcases h with (he | h) | h
  · exact entailedBy_sound hty hgood hwf hC hK he
  · split at h
    · next g φ =>
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      show __smtx_model_eval_imp _ _ = _
      obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
      cases b
      · rw [hb]
        exact imp_false_left (eval_bool hty hwf hφb)
      · rw [entailedBy_sound hty hgood hwf hC (lits_sound _ true hb) h]
        exact imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)
  rw [List.any_eq_true] at h
  obtain ⟨⟨c, k, q, ψ⟩, hmem, h⟩ := h
  have hq := hcx c k q ψ hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hi, he⟩ | h
  · exact Instantiate.instanceOf_sound hwf hi (hq (entailedBy_sound hty hgood hwf hC hK he))
  · split at h
    · next g φ =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hi, he⟩ := h
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      have hor : __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean false ∨
          __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
        rcases he with (he | he) | he
        · have himp := entailedBy_sound hty hgood hwf hC hK he
          rw [eo_to_smt_mkImp] at himp
          exact imp_true himp
        all_goals
          obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
          cases b
          · exact .inl hb
          refine .inr ?_
          have he' := entailedBy_sound hty hgood hwf hC (lits_sound _ true hb) he
        · exact he'
        · have he'' : __smtx_model_eval M (SmtTerm.eq (SmtTerm.imp (SmtTerm.Boolean true)
              (__eo_to_smt ψ)) (SmtTerm.Boolean true)) = SmtValue.Boolean true := he'
          have himp := eval_eq_bool he'' (v := true) rfl
          rcases imp_true himp with h0 | h0
          · simp [__smtx_model_eval] at h0
          · exact h0
      show __smtx_model_eval_imp _ _ = _
      rcases hor with hg | hψ
      · rw [hg]
        exact imp_false_left (eval_bool hty hwf hφb)
      · rw [show __smtx_model_eval M (__eo_to_smt φ) = SmtValue.Boolean true from
          Instantiate.instanceOf_sound hwf hi (hq hψ)]
        exact imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)

/-! ## Congruences of the instances of quantifiers -/

/-- The pairs of subterms where `x` and `y` differ, below the applications that they share. -/
def diffPairs : Term → Term → List (Term × Term)
  | .Apply f a, .Apply g b => diffPairs f g ++ diffPairs a b
  | x, y => if x = y then [] else [(x, y)]

/-- `x` with `v` where it is `s1` and `y` is `s2`. -/
def abst (s1 s2 v : Term) : Term → Term → Term
  | .Apply f a, .Apply g b =>
    if Term.Apply f a = s1 ∧ Term.Apply g b = s2 then v
    else .Apply (abst s1 s2 v f g) (abst s1 s2 v a b)
  | x, y => if x = s1 ∧ y = s2 then v else x

/-- The list of Eo of `t` alone. -/
def one (t : Term) : Term := Instantiate.mkList [t]

/-- `Q` with `t` for the variable `v`. -/
def substOne (Q v t : Term) : Term :=
  __substitute_simul_rec (.Boolean false) Q (one v) (one t) (Instantiate.mkList [])

/-- The variable that stands for where two quantifiers differ. -/
def congVar (s : Term) : Term :=
  .Var (.String (SmtEval.native_string_lit "cong!y")) (__eo_typeof s)

/-- The terms `qa` and `qb` are `Q` with `s1` and with `s2` for a variable, and the equality of
`s1` and `s2` holds (`ent`): they have the same value. -/
def congPair (ent : Term → Bool) (qa qb : Term) : Bool :=
  match (diffPairs qa qb).eraseDups with
  | [(s1, s2)] =>
    let v := congVar s1
    let Q := abst s1 s2 v qa qb
    decide (substOne Q v s1 = qa) && decide (substOne Q v s2 = qb) &&
      decide (__smtx_typeof (__eo_to_smt Q) ≠ .None) &&
      decide (__smtx_typeof (__eo_to_smt qa) ≠ .None) &&
      decide (__smtx_typeof (__eo_to_smt qb) ≠ .None) &&
      Instantiate.allTranslate (one s1) && Instantiate.allTranslate (one s2) &&
      Instantiate.actualsOk (one v) (one s1) && Instantiate.actualsOk (one v) (one s2) &&
      decide (__smtx_typeof (__eo_to_smt s1) ≠ .None) &&
      decide (__smtx_typeof (__eo_to_smt s1) ≠ .RegLan) &&
      (ent (.Apply (.Apply (.UOp .eq) s1) s2) || ent (.Apply (.Apply (.UOp .eq) s2) s1))
  | _ => false

/-- The value of the local symbol `c` of a counterexample of `q`, with the instance `ψ`, is that of
`q`, under `g`: `(= c ψ)` or `(= c (=> true ψ))` follows from the clauses `A` and the literals of
`g`. -/
def cxValue (A : List Term) (g c q ψ : Term) : Bool :=
  Instantiate.instanceOf q ψ && decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt q) = .Bool) &&
    (entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true)
        (__eo_to_smt (.Apply (.Apply (.UOp .eq) c) ψ)) ||
      entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true)
        (__eo_to_smt (.Apply (.Apply (.UOp .eq) c) (mkImp (.Boolean true) ψ))))

/-- `t` is `(=> g (= a b))`, where `a` and `b` are the local symbols of counterexamples of
quantifiers that are the same or differ by terms that are equal under `g`. -/
def cxCongB (r : TermSteps) (A : List Term) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    match t with
    | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) a) b) =>
      (skolemsJ r).any fun (ca, _, qa, ψa) => (skolemsJ r).any fun (cb, _, qb, ψb) =>
        decide (ca = a) && decide (cb = b) && cxValue A g a qa ψa && cxValue A g b qb ψb &&
          (decide (qa = qb) || congPair (fun e => entailedBy [] (A.map __eo_to_smt)
            (lits (__eo_to_smt g) true) (__eo_to_smt e)) qa qb)
    | _ => false

theorem congPair_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {ent : Term → Bool}
    (hent : ∀ e, ent e = true → __smtx_model_eval M (__eo_to_smt e) = SmtValue.Boolean true)
    {qa qb : Term} (h : congPair ent qa qb = true) :
    __smtx_model_eval M (__eo_to_smt qa) = __smtx_model_eval M (__eo_to_smt qb) := by
  unfold congPair at h
  split at h
  · next s1 s2 _ =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hQ⟩, hqa⟩, hqb⟩, ht1⟩, ht2⟩, ha1⟩, ha2⟩, hn⟩, hr⟩, he⟩ := h
    have hQtr : RuleProofs.eo_has_smt_translation (abst s1 s2 (congVar s1) qa qb) := hQ
    have hA := InstantiateRule.substitute_simul_eval M hwf _ _ _ hQtr
      (Instantiate.allTranslate_sound _ ht1) (Instantiate.actualsOk_sound _ _ ha1)
      (by
        unfold RuleProofs.eo_has_smt_translation
        simp only [substOne, Instantiate.mkList] at hs1
        rw [hs1]; exact hqa)
    have hB := InstantiateRule.substitute_simul_eval M hwf _ _ _ hQtr
      (Instantiate.allTranslate_sound _ ht2) (Instantiate.actualsOk_sound _ _ ha2)
      (by
        unfold RuleProofs.eo_has_smt_translation
        simp only [substOne, Instantiate.mkList] at hs2
        rw [hs2]; exact hqb)
    simp only [substOne, Instantiate.mkList] at hs1 hs2
    rw [hs1] at hA
    rw [hs2] at hB
    have hs : __smtx_model_eval M (__eo_to_smt s1) = __smtx_model_eval M (__eo_to_smt s2) := by
      rcases he with he | he
      · have := hent _ he
        exact eval_of_eqKnown hty hwf (K := [(SmtTerm.eq (__eo_to_smt s1) (__eo_to_smt s2), true)])
          (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact this)
          (by simp [eqKnown, known, hn, hr])
      · have := hent _ he
        exact eval_of_eqKnown hty hwf (K := [(SmtTerm.eq (__eo_to_smt s2) (__eo_to_smt s1), true)])
          (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact this)
          (by simp [eqKnown, known, hn, hr])
    rw [hA, hB]
    simp only [one, Instantiate.mkList, congVar, InstantiateRule.pushSubstModel,
      InstantiateRule.pushSubstModel_nil_left, hs]
  · simp at h

/-- What `cxValue` decides: the value of `c` is that of `q`, where `g` holds. -/
theorem cxValue_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOkJ r M) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true)
    {g c k q ψ : Term} (hmem : (c, k, q, ψ) ∈ skolemsJ r)
    (hg : __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean true)
    (h : cxValue A g c q ψ = true) :
    __smtx_model_eval M (__eo_to_smt c) = __smtx_model_eval M (__eo_to_smt q) := by
  simp only [cxValue, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, hψb⟩, hqb⟩, he⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  have hC : ∀ x ∈ A.map __eo_to_smt, __smtx_model_eval M x = SmtValue.Boolean true := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hA a ha
  have hK := lits_sound _ true hg
  -- the value of `ψ` is that of `q`
  obtain ⟨bq, hbq⟩ := eval_bool hty hwf hqb
  obtain ⟨bψ, hbψ⟩ := eval_bool hty hwf hψb
  have hψq : bψ = bq := by
    cases bq
    · cases bψ
      · rfl
      · have := hcx c k q ψ hmem hbψ
        rw [hbq] at this; cases this
    · have := Instantiate.instanceOf_sound hwf hi hbq
      rw [hbψ] at this; cases this; rfl
  subst hψq
  rcases he with he | he
  · have heq := entailedBy_sound hty hgood hwf hC hK he
    have := eval_eq_bool (x := __eo_to_smt c) (y := __eo_to_smt ψ) heq hbψ
    rw [this, hbq]
  · have heq := entailedBy_sound hty hgood hwf hC hK he
    have himp : __smtx_model_eval M (SmtTerm.imp (SmtTerm.Boolean true) (__eo_to_smt ψ)) =
        SmtValue.Boolean bψ := by
      simp only [__smtx_model_eval, hbψ]
      cases bψ <;> rfl
    have := eval_eq_bool (x := __eo_to_smt c)
      (y := SmtTerm.imp (SmtTerm.Boolean true) (__eo_to_smt ψ)) heq himp
    rw [this, hbq]

theorem eval_eq_self_bool (b : Bool) :
    __smtx_model_eval_eq (SmtValue.Boolean b) (SmtValue.Boolean b) = SmtValue.Boolean true := by
  cases b <;> simp [__smtx_model_eval_eq, native_veq]

/-- What `cxCongB` decides holds where the clauses `A` and `CxOk` do. -/
theorem cxCongB_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOkJ r M) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) {t : Term}
    (h : cxCongB r A t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [cxCongB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  split at h
  · next g a b =>
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ca, ka, qa, ψa⟩, hma, ⟨cb, kb, qb, ψb⟩, hmb, ⟨⟨⟨⟨rfl, rfl⟩, hva⟩, hvb⟩, hc⟩⟩ := h
    obtain ⟨hgb, heqb⟩ := typeof_imp_bool (x := __eo_to_smt g)
      (y := __eo_to_smt (.Apply (.Apply (.UOp .eq) ca) cb)) htb
    show __smtx_model_eval_imp _ _ = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hwf hgb
    cases bg
    · rw [hbg]
      exact imp_false_left (eval_bool hty hwf heqb)
    · have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
      have hC : ∀ x ∈ A.map __eo_to_smt, __smtx_model_eval M x = SmtValue.Boolean true := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hA a ha
      have hq : __smtx_model_eval M (__eo_to_smt qa) = __smtx_model_eval M (__eo_to_smt qb) := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · have hc : qa = qb := of_decide_eq_true hc
          rw [hc]
        · exact congPair_sound hty hwf
            (fun e he => entailedBy_sound hty hgood hwf hC (lits_sound _ true hbg) he) hc
      have h1 := cxValue_sound hty hwf hcx hA hma hbg hva
      have h2 := cxValue_sound hty hwf hcx hA hmb hbg hvb
      have hqb : __smtx_typeof (__eo_to_smt qa) = .Bool := by
        simp only [cxValue, Bool.and_eq_true, decide_eq_true_eq] at hva
        exact hva.1.2
      obtain ⟨bq, hbq⟩ := eval_bool hty hwf hqb
      have heq : __smtx_model_eval M (__eo_to_smt (.Apply (.Apply (.UOp .eq) ca) cb)) =
          SmtValue.Boolean true := by
        show __smtx_model_eval_eq _ _ = _
        rw [h1, h2, ← hq, hbq]
        exact eval_eq_self_bool bq
      rw [heq]
      exact imp_true_right (eval_bool hty hwf hgb)
  · simp at h

/-- What `cxCoveredBy` or `cxCongB` decides. -/
def cxCovers (r : TermSteps) (A : List Term) (t : Term) : Bool :=
  cxCoveredBy r A t || cxCongB r A t

theorem cxCovers_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOk r M) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true)
    (hext : ∀ a ∈ extend r.base r.fresh, a ∈ A) {t : Term}
    (h : cxCovers r A t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  have hcx' := cxOkJ_of hcx hA hext
  simp only [cxCovers, Bool.or_eq_true] at h
  rcases h with h | h
  · exact cxCoveredBy_sound hty hwf hcx' hA h
  · exact cxCongB_sound hty hwf hcx' hA h

/-! ## The check from any entailment

`cxCoveredByE`, `cxValueE` and `cxCongBE` are `cxCoveredBy`, `cxValue` and `cxCongB`, with the
entailments from the clauses (`E0`) and from the clauses and the literals of the guard of the fact
(`Eg`) given: they hold where what these give does. -/

/-- `cxCoveredBy`, with the entailments `E0` and `Eg`. -/
def cxCoveredByE (r : TermSteps) (E0 Eg : SmtTerm → Bool) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    (E0 (__eo_to_smt t) ||
    (match t with
      | .Apply (.Apply (.UOp .imp) _) φ => Eg (__eo_to_smt φ)
      | _ => false) ||
    (skolemsJ r).any fun (_, _, q, ψ) =>
      (Instantiate.instanceOf q t && E0 (__eo_to_smt ψ)) ||
        match t with
        | .Apply (.Apply (.UOp .imp) g) φ =>
          Instantiate.instanceOf q φ &&
            (E0 (__eo_to_smt (mkImp g ψ)) || Eg (__eo_to_smt ψ) ||
              Eg (__eo_to_smt (.Apply (.Apply (.UOp .eq) (mkImp (.Boolean true) ψ))
                (.Boolean true))))
        | _ => false)

theorem cxCoveredByE_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOkJ r M) {E0 Eg : SmtTerm → Bool}
    (hE0 : ∀ φ, E0 φ = true → __smtx_model_eval M φ = SmtValue.Boolean true) {t : Term}
    (hEg : ∀ g φ, t = .Apply (.Apply (.UOp .imp) g) φ →
      __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean true →
      ∀ ψ, Eg ψ = true → __smtx_model_eval M ψ = SmtValue.Boolean true)
    (h : cxCoveredByE r E0 Eg t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [cxCoveredByE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  simp only [Bool.or_eq_true] at h
  rcases h with (he | h) | h
  · exact hE0 _ he
  · split at h
    · next g φ =>
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      show __smtx_model_eval_imp _ _ = _
      obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
      cases b
      · rw [hb]
        exact imp_false_left (eval_bool hty hwf hφb)
      · rw [hEg g φ rfl hb _ h]
        exact imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)
  rw [List.any_eq_true] at h
  obtain ⟨⟨c, k, q, ψ⟩, hmem, h⟩ := h
  have hq := hcx c k q ψ hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hi, he⟩ | h
  · exact Instantiate.instanceOf_sound hwf hi (hq (hE0 _ he))
  · split at h
    · next g φ =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hi, he⟩ := h
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      have hor : __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean false ∨
          __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
        rcases he with (he | he) | he
        · have himp := hE0 _ he
          rw [eo_to_smt_mkImp] at himp
          exact imp_true himp
        all_goals
          obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
          cases b
          · exact .inl hb
          refine .inr ?_
          have he' := hEg g φ rfl hb _ he
        · exact he'
        · have he'' : __smtx_model_eval M (SmtTerm.eq (SmtTerm.imp (SmtTerm.Boolean true)
              (__eo_to_smt ψ)) (SmtTerm.Boolean true)) = SmtValue.Boolean true := he'
          have himp := eval_eq_bool he'' (v := true) rfl
          rcases imp_true himp with h0 | h0
          · simp [__smtx_model_eval] at h0
          · exact h0
      show __smtx_model_eval_imp _ _ = _
      rcases hor with hg | hψ
      · rw [hg]
        exact imp_false_left (eval_bool hty hwf hφb)
      · rw [show __smtx_model_eval M (__eo_to_smt φ) = SmtValue.Boolean true from
          Instantiate.instanceOf_sound hwf hi (hq hψ)]
        exact imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)

/-- `cxValue`, with the entailment `E` from the clauses and the literals of the guard. -/
def cxValueE (E : SmtTerm → Bool) (c q ψ : Term) : Bool :=
  Instantiate.instanceOf q ψ && decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt q) = .Bool) &&
    (E (__eo_to_smt (.Apply (.Apply (.UOp .eq) c) ψ)) ||
      E (__eo_to_smt (.Apply (.Apply (.UOp .eq) c) (mkImp (.Boolean true) ψ))))

theorem cxValueE_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOkJ r M) {E : SmtTerm → Bool}
    (hE : ∀ φ, E φ = true → __smtx_model_eval M φ = SmtValue.Boolean true)
    {c k q ψ : Term} (hmem : (c, k, q, ψ) ∈ skolemsJ r)
    (h : cxValueE E c q ψ = true) :
    __smtx_model_eval M (__eo_to_smt c) = __smtx_model_eval M (__eo_to_smt q) := by
  simp only [cxValueE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, hψb⟩, hqb⟩, he⟩ := h
  obtain ⟨bq, hbq⟩ := eval_bool hty hwf hqb
  obtain ⟨bψ, hbψ⟩ := eval_bool hty hwf hψb
  have hψq : bψ = bq := by
    cases bq
    · cases bψ
      · rfl
      · have := hcx c k q ψ hmem hbψ
        rw [hbq] at this; cases this
    · have := Instantiate.instanceOf_sound hwf hi hbq
      rw [hbψ] at this; cases this; rfl
  subst hψq
  rcases he with he | he
  · have heq := hE _ he
    have := eval_eq_bool (x := __eo_to_smt c) (y := __eo_to_smt ψ) heq hbψ
    rw [this, hbq]
  · have heq := hE _ he
    have himp : __smtx_model_eval M (SmtTerm.imp (SmtTerm.Boolean true) (__eo_to_smt ψ)) =
        SmtValue.Boolean bψ := by
      simp only [__smtx_model_eval, hbψ]
      cases bψ <;> rfl
    have := eval_eq_bool (x := __eo_to_smt c)
      (y := SmtTerm.imp (SmtTerm.Boolean true) (__eo_to_smt ψ)) heq himp
    rw [this, hbq]

/-- `cxCongB`, with the entailment `Eg` from the clauses and the literals of the guard. -/
def cxCongBE (r : TermSteps) (Eg : SmtTerm → Bool) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) a) b) =>
      (skolemsJ r).any fun (ca, _, qa, ψa) => (skolemsJ r).any fun (cb, _, qb, ψb) =>
        decide (ca = a) && decide (cb = b) && cxValueE Eg a qa ψa && cxValueE Eg b qb ψb &&
          (decide (qa = qb) || congPair (fun e => Eg (__eo_to_smt e)) qa qb)
    | _ => false

theorem cxCongBE_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOkJ r M) {Eg : SmtTerm → Bool} {t : Term}
    (hEg : ∀ g φ, t = .Apply (.Apply (.UOp .imp) g) φ →
      __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean true →
      ∀ ψ, Eg ψ = true → __smtx_model_eval M ψ = SmtValue.Boolean true)
    (h : cxCongBE r Eg t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [cxCongBE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  split at h
  · next g a b =>
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ca, ka, qa, ψa⟩, hma, ⟨cb, kb, qb, ψb⟩, hmb, ⟨⟨⟨⟨rfl, rfl⟩, hva⟩, hvb⟩, hc⟩⟩ := h
    obtain ⟨hgb, heqb⟩ := typeof_imp_bool (x := __eo_to_smt g)
      (y := __eo_to_smt (.Apply (.Apply (.UOp .eq) ca) cb)) htb
    show __smtx_model_eval_imp _ _ = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hwf hgb
    cases bg
    · rw [hbg]
      exact imp_false_left (eval_bool hty hwf heqb)
    · have hE := hEg g _ rfl hbg
      have hq : __smtx_model_eval M (__eo_to_smt qa) = __smtx_model_eval M (__eo_to_smt qb) := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · have hc : qa = qb := of_decide_eq_true hc
          rw [hc]
        · exact congPair_sound hty hwf (fun e he => hE _ he) hc
      have h1 := cxValueE_sound hty hwf hcx hE hma hva
      have h2 := cxValueE_sound hty hwf hcx hE hmb hvb
      have hqb : __smtx_typeof (__eo_to_smt qa) = .Bool := by
        simp only [cxValueE, Bool.and_eq_true, decide_eq_true_eq] at hva
        exact hva.1.2
      obtain ⟨bq, hbq⟩ := eval_bool hty hwf hqb
      have heq : __smtx_model_eval M (__eo_to_smt (.Apply (.Apply (.UOp .eq) ca) cb)) =
          SmtValue.Boolean true := by
        show __smtx_model_eval_eq _ _ = _
        rw [h1, h2, ← hq, hbq]
        exact eval_eq_self_bool bq
      rw [heq]
      exact imp_true_right (eval_bool hty hwf hgb)
  · simp at h

/-! ## The check from caches that grow with the facts -/

/-- The cache of the clauses `extend r.base r.fresh` without binders. -/
def baseCache (r : TermSteps) : Refute.RCache :=
  Refute.refuteCache (((extend r.base r.fresh).map __eo_to_smt).filter noBinder) []

/-- The cache `c` with the fact `t`, where it has no binder. -/
def addFact (c : Refute.RCache) (t : Term) : Refute.RCache :=
  if noBinder (__eo_to_smt t) then c.extend [(__eo_to_smt t, true)] else c

/-- The cache of the clauses `extend r.base r.fresh` and of the facts `pre`, without binders,
grown fact by fact. -/
def accOf (r : TermSteps) (pre : List Term) : Refute.RCache :=
  pre.foldl addFact (baseCache r)

theorem addFacts_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) :
    ∀ (pre : List Term) {c : Refute.RCache}, c.Sound M →
      (∀ a ∈ pre, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      (pre.foldl addFact c).Sound M
  | [], _, hc, _ => hc
  | t :: pre, c, hc, hp => by
    refine addFacts_sound hty hwf pre ?_ (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    unfold addFact
    split
    · exact Refute.RCache.extend_sound hty hwf hc (fun q hq => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact hp t List.mem_cons_self)
    · exact hc

theorem accOf_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {r : TermSteps}
    {pre : List Term}
    (hA : ∀ a ∈ extend r.base r.fresh ++ pre,
      __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) :
    (accOf r pre).Sound M :=
  addFacts_sound hty hwf pre
    (Refute.refuteCache_sound hty hwf (fun c hc => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hc)
      exact hA a (List.mem_append_left _ ha)) (fun _ hp => absurd hp List.not_mem_nil))
    (fun a ha => hA a (List.mem_append_right _ ha))

/-- The guard of an implication, and `true` of other terms. -/
def guardOf : Term → Term
  | .Apply (.Apply (.UOp .imp) g) _ => g
  | _ => .Boolean true

/-- `cxCovers`, with the entailments from the cache `c` of the clauses before the fact, and from
it with the literals of the guard of the fact. -/
def cxCoversI (r : TermSteps) (c : Refute.RCache) (t : Term) : Bool :=
  let c0 := entailCacheR [] (Thunk.mk fun _ => c)
  let cg := entailCacheR [] (Thunk.mk fun _ => c.extend (lits (__eo_to_smt (guardOf t)) true))
  cxCoveredByE r c0.entailedBy cg.entailedBy t || cxCongBE r cg.entailedBy t

/-- What `cxCoversI` decides holds where the clauses before the fact and `CxOk` do. -/
theorem cxCoversI_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOk r M) {pre : List Term}
    (hA : ∀ a ∈ extend r.base r.fresh ++ pre,
      __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) {t : Term}
    (h : cxCoversI r (accOf r pre) t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  have hcx' := cxOkJ_of hcx hA (fun a ha => List.mem_append_left _ ha)
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  have hc := accOf_sound hty hwf hA
  have hE0 : ∀ φ, (entailCacheR [] (Thunk.mk fun _ => accOf r pre)).entailedBy φ = true →
      __smtx_model_eval M φ = SmtValue.Boolean true :=
    fun _ he => entailCacheR_sound (rc := Thunk.mk fun _ => accOf r pre) hty hgood hwf hc he
  have hEg : ∀ g φ, t = .Apply (.Apply (.UOp .imp) g) φ →
      __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean true →
      ∀ ψ, (entailCacheR [] (Thunk.mk fun _ =>
        (accOf r pre).extend (lits (__eo_to_smt (guardOf t)) true))).entailedBy ψ = true →
      __smtx_model_eval M ψ = SmtValue.Boolean true := by
    intro g φ ht hg ψ he
    subst ht
    exact entailCacheR_sound
      (rc := Thunk.mk fun _ => (accOf r pre).extend (lits (__eo_to_smt g) true)) hty hgood hwf
      (Refute.RCache.extend_sound hty hwf hc (lits_sound _ true hg)) he
  simp only [cxCoversI, Bool.or_eq_true] at h
  rcases h with h | h
  · exact cxCoveredByE_sound hty hwf hcx' hE0 hEg h
  · exact cxCongBE_sound hty hwf hcx' hEg h

/-- The facts that the check covers, or `cxCoversI` from the clauses and the facts before them,
from their first occurrence. -/
def justCovered (r : TermSteps) (covered : Term → Bool) (t : Term) : Bool :=
  covered t ||
    cxCoversI r (accOf r (r.facts.takeWhile fun x => !decide (x = t))) t

theorem takeWhile_sub {t : Term} :
    ∀ (pre post : List Term) x, x ∈ (pre ++ t :: post).takeWhile (fun x => !decide (x = t)) →
      x ∈ pre
  | [], post, x, hx => by simp at hx
  | a :: pre, post, x, hx => by
    by_cases ha : a = t
    · subst ha
      simp at hx
    · simp only [List.cons_append, List.takeWhile_cons, ha, decide_false, Bool.not_false,
        ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (takeWhile_sub pre post x hx)

/-- Weakening the coverage of a list of facts by what holds of a fact given what is before its
first occurrence. -/
theorem factsHoldExcept_weaken {Good : SmtModel → Prop} {cov1 cov2 : Term → Bool}
    {base L : List Term}
    (hcov : ∀ t, cov2 t = true → cov1 t = true ∨
      ∀ assums, (∀ a ∈ base ++ L.takeWhile (fun x => !decide (x = t)), a ∈ assums) →
        Holds Good assums t) :
    ∀ (pre post : List Term), pre ++ post = L →
      FactsHoldExcept Good cov2 (base ++ pre) post → FactsHoldExcept Good cov1 (base ++ pre) post
  | _, [], _, _ => trivial
  | pre, t :: post, hL, ⟨h1, h2⟩ => by
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · rcases hcov t h1 with h | h
        · exact .inl h
        · refine .inr (h _ fun a ha => ?_)
          rcases List.mem_append.mp ha with ha | ha
          · exact List.mem_append_left _ ha
          · rw [← hL] at ha
            exact List.mem_append_right _ (takeWhile_sub pre post a ha)
      · exact .inr h1
    · have := factsHoldExcept_weaken hcov (pre ++ [t]) post (by simpa using hL)
        (by simpa using h2)
      simpa using this

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

/-- Where the counterexamples have values that are ones (`CxOk`) in the models that agree with
the values `bs`, trusting the facts that `justCovered` doesn't cover at them trusts those that
`covered` doesn't. -/
theorem factsHold_of_justified (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    {bs : List Binding}
    (hcx : ∀ M, Agrees G O P D S Γ (Env.Env [] bs) M → model_wf M → CxOk r M)
    (h : FactsHoldExcept (Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r) (justCovered r covered) (extend r.base r.fresh) r.facts) :
    FactsHoldExcept (Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r) covered (extend r.base r.fresh) r.facts := by
  have := factsHoldExcept_weaken (cov1 := covered) (cov2 := justCovered r covered)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r)
    (fun t ht => by
      simp only [justCovered, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl ht
      · refine .inr fun assums hsub M hG hsat => ?_
        exact cxCoversI_sound hty hsat.1 (hcx M hG.1 hsat.1)
          (fun a ha => hsat.2 a (hsub a ha)) ht)
    [] r.facts (by simp) (by simpa using h)
  simpa using this

/-- Where the counterexamples have values that are ones (`CxOk`) in the models of `TrustedFacts`,
trusting the facts that `justCovered` doesn't cover trusts those that `covered` doesn't. -/
theorem trustedFacts_of_justified (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    (hcx : ∀ bs M, Agrees G O P D S Γ (Env.Env [] bs) M → CxOk r M)
    (h : TrustedFacts G O P D S Γ r (justCovered r covered)) :
    TrustedFacts G O P D S Γ r covered := by
  intro bs
  have := factsHoldExcept_weaken (cov1 := covered) (cov2 := justCovered r covered)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r)
    (fun t ht => by
      simp only [justCovered, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl ht
      · refine .inr fun assums hsub M hG hsat => ?_
        exact cxCoversI_sound hty hsat.1 (hcx bs M hG.1)
          (fun a ha => hsat.2 a (hsub a ha)) ht)
    [] r.facts (by simp) (by simpa using h bs)
  simpa using this


/-- Where a quantifier of one variable is not true, the instance at a constant that it doesn't
mention is not true where the constant is some value of the sort of the variable. -/
theorem cx_value {M : SmtModel} (hwf : model_wf M) {s : native_String} {T F ψ c : Term}
    {sc : native_String} {Tc : SmtType}
    (hQ : Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ = true)
    (hu : Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c)
    (hc : __eo_to_smt c = SmtTerm.UConst sc Tc) (hTc : Tc = __eo_to_smt_type T)
    (hs : Unreserved sc)
    (hm : mentions sc Tc (__eo_to_smt (Inox.Skolem.forall1 s T F)) = false)
    (hq : __smtx_model_eval M (__eo_to_smt (Inox.Skolem.forall1 s T F)) ≠ .Boolean true) :
    ∃ v, __smtx_typeof_value v = Tc ∧ __smtx_value_canonical M.usortDom v = true ∧
      __smtx_model_eval (setConst sc Tc M v) (__eo_to_smt (Instantiate.unguard ψ)) ≠
        .Boolean true := by
  obtain ⟨v, hv, hcan, hF⟩ := Inox.Skolem.forall_counterexample hq
  unfold Inox.Skolem.forall1 at hQ hu hm hq
  subst hTc
  have hwf' := wf_setConst (s := sc) hwf hv hcan
  refine ⟨v, hv, hcan, fun hψ => hF ?_⟩
  have hmF : mentions sc (__eo_to_smt_type T) (__eo_to_smt F) = false := by
    simpa [__eo_to_smt, __eo_to_smt_exists, mentions] using hm
  rw [Instantiate.instanceOf_eval_eq hwf' hQ hu, hc, eval_setConst_self, push_setConst,
    eval_setConst hs _ v _ hmF] at hψ
  exact hψ

/-- Each counterexample instance is at a constant of a variable of the query that the link gives
any value (`Joined.cxVars`), the instance at which follows from the base clauses. -/
def cxCheck (R : Joined.InputRead) (r : TermSteps) (L : Joined.Link) : Bool :=
  r.skolems.all fun (_, k, q, ψ) => skolemB k q ψ &&
    (Joined.cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).any (fun y =>
      decide (__eo_to_smt k = .UConst (nm y) .Int) && decide (Unreserved (nm y)) &&
        !mentions (nm y) .Int (__eo_to_smt q)) &&
    entailedBy [] (r.base.map __eo_to_smt) [] (__eo_to_smt ψ)

/-- Where the base clauses hold whatever the values of `Joined.cxVars` (`Joined.SkolemsFree`),
the counterexamples are ones (`CxOk`) in the models that agree with the variables. -/
theorem cxOk_of_free (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {R : Joined.InputRead} {r : TermSteps} {L : Joined.Link} {bs : List Binding}
    (hcx : cxCheck R r L = true) (hfree : Joined.SkolemsFree G O P R r L bs) {M : SmtModel}
    (hwf : model_wf M)
    (hA : Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M) :
    CxOk r M := by
  intro c k q ψ hmem _
  by_contra hq
  have h := List.all_eq_true.mp hcx _ hmem
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hsk, y, hyc, ⟨hk, hs⟩, hm⟩, hent⟩ := h
  simp only [skolemB] at hsk
  split at hsk
  next s0 T0 F0 =>
    rw [hk] at hsk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsk
    obtain ⟨⟨⟨hQ, hu⟩, hg⟩, hT⟩ := hsk
    obtain ⟨v, hv, -, hψ⟩ := cx_value hwf hQ hu hk hT hs hm hq
    obtain ⟨i, rfl⟩ := int_value_canonical hv
    apply hψ
    rw [← hg]
    have hgood : Good [] (setConst (nm y) .Int M (.Numeral i)) :=
      fun _ he => absurd he List.not_mem_nil
    have hK : KSound (setConst (nm y) .Int M (.Numeral i)) [] :=
      fun _ hp => absurd hp List.not_mem_nil
    refine entailedBy_sound hty hgood (wf_setConst hwf hv rfl) (fun x hx => ?_) hK hent
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hfree y hyc M hwf hA i a ha
  next => exact absurd hsk (by simp)

/-- `InputTrusted`, the trust of `no_input_solution_tr`, from the trust of the facts that neither
the check nor `cxCovers` covers, where each counterexample instance is at a variable of the
query that the link gives any value and follows from the base clauses (`cxCheck`). -/
theorem inputTrusted_of_justified (hty : LogosTyping) {O : Oracle} {R : Joined.InputRead}
    {r : TermSteps} {L0 : Joined.Link} (hcx : cxCheck R r L0 = true)
    (h : ∀ L, Joined.linkCheckAt R r L = true →
      TrustedFacts (Joined.appGraph (Joined.linkCd O R.program) O R L (Joined.codesT (Joined.linkCd O R.program)) (dataOf r)) O
        (Joined.linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
        (justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (Joined.resultRefsOf R r L0) L0.fnT.isEmpty
          (Joined.appRefsOf R r L0) [] [] (Joined.witFlag R r L0) (Joined.typedVarsX R r L0))))) :
    Joined.InputTrusted O R r L0 :=
  fun L hL bs hfree _ => factsHold_of_justified hty
    (fun _ hA hwf => cxOk_of_free hty hcx hfree hwf hA) (h L hL bs)

/-- `Joined.no_input_solution`, where each fact is covered by the check or follows where the
counterexamples are ones (`justCovered`), as they are where each counterexample instance is at a
variable of the query that the link gives any value and follows from the base clauses
(`cxCheck`). -/
theorem no_input_solution_cx {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : Joined.InputRead} (L : Joined.Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (hall : r.facts.all (justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R)
      (Joined.resultRefsOf R r L) L.fnT.isEmpty (Joined.appRefsOf R r L) [] [] (Joined.witFlag R r L) (Joined.typedVarsX R r L)))) = true)
    (hcx : cxCheck R r L = true)
    {sk ms gd ps : Bool} (hR : Joined.readInput certificate sk ms gd ps = .ok R)
    (hlink : Joined.linkCheck R r L = true) (htyped : Joined.typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : Joined.fnTCheck R r L = true)
    (hTQ : O.TypingWF (Joined.linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), Joined.InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ Joined.InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  letI : Inox.Bridge.FunTyping := Joined.mkTyping (Joined.linkHs R r L)
  have e1 : L.refinements { R with interps := is } = L.refinements R := Joined.refs_interps R is L
  refine Joined.no_input_solution_tr sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc L hapart hplain hR hlink
    htyped hft hfnT rfl hTQ hgL is hit hTW (inputTrusted_of_justified hty hcx fun _ _ => trustedFacts_of_all ?_)
  rw [e1, Joined.witFlag_interps]
  exact hall

end Inox.Justified
