/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.NearFacts
public import Inox.Justified
public import Inox.Incremental
public import Inox.Rules.CxVacuous
public import Inox.Rules.Typed
public import Inox.Joined.LinkModel
public import Inox.Certify.Comparisons
public import Inox.Certify.Parts
public import Inox.TypedTerms.Closed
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
# The coverage of the facts of a certificate, once

A certificate is accepted where each of its facts holds in the models that the theorem is about,
given the clauses of its steps and the facts before it. Each fact may hold for its own reason: a
rule of the program covers it (`cov`), or it follows (`follows`), by the entailment of
`Inox.Refute`, from the clauses of the steps, the facts before it and the clauses `X` that hold in
those models, such as those that the types of the input give (`Inox.TypedTerms.typingClauses`),
also where the counterexamples of the quantifiers of the query are ones (`cxsOk`).

The last two read nothing of the program, and hold whatever the models that `cov` is about, so
`coverAll` takes `cov` and `coverAll_sound` takes the models `Good`. What else holds in them is one
more clause of `X`, and not one more theorem for each of its combinations with the others.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Inox.Justified


/-! ## The facts that follow from those before them -/

/-- Whether `t` follows from the clauses of the cache `c`, or `(=> g φ)` where `φ` follows from them
and the literals of `g`. -/
def entailedFrom (c : Thunk Refute.RCache) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    ((Inox.entailCacheR [] c).entailedBy (__eo_to_smt t) ||
    match t with
    | .Apply (.Apply (.UOp .imp) g) φ =>
      (Inox.entailCacheR [] (Thunk.mk fun _ =>
        c.get.extend (lits (__eo_to_smt g) true))).entailedBy (__eo_to_smt φ)
    | _ => false)

/-- `entailedFrom` without congruence (`EntailCache.quick`), which costs less. -/
def entailedQuick (c : Thunk Refute.RCache) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    ((Inox.entailCacheR [] c).quick.entailedBy (__eo_to_smt t) ||
    match t with
    | .Apply (.Apply (.UOp .imp) g) φ =>
      (Inox.entailCacheR [] (Thunk.mk fun _ =>
        c.get.extend (lits (__eo_to_smt g) true))).quick.entailedBy (__eo_to_smt φ)
    | _ => false)

theorem entailedFrom_of_quick {c : Thunk Refute.RCache} {t : Term} (h : entailedQuick c t = true) :
    entailedFrom c t = true := by
  simp only [entailedQuick, entailedFrom, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, h.2.imp EntailCache.of_quick fun h => ?_⟩
  split at h
  · exact EntailCache.of_quick h
  · cases h

/-- What `entailedFrom` decides holds where the clauses of the cache do. -/
theorem entailedFrom_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {c : Thunk Refute.RCache} (hc : c.get.Sound M) {t : Term} (h : entailedFrom c t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [entailedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  simp only [Bool.or_eq_true] at h
  rcases h with he | h
  · exact entailCacheR_sound (rc := c) hty hgood hwf hc he
  · split at h
    · next g φ =>
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      show __smtx_model_eval_imp _ _ = _
      obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
      cases b
      · rw [hb]
        exact Inox.Justified.imp_false_left (eval_bool hty hwf hφb)
      · rw [entailCacheR_sound (rc := Thunk.mk fun _ => c.get.extend (lits (__eo_to_smt g) true)) hty hgood hwf
          (Refute.RCache.extend_sound hty hwf hc (lits_sound _ true hb)) h]
        exact Inox.Justified.imp_true_right (eval_bool hty hwf hgb)
    · cases h

/-- The conditions of the `ite`s at the top of `t`, and in their branches. -/
def iteCondsTop : SmtTerm → List SmtTerm
  | .ite k a b => k :: (iteCondsTop a ++ iteCondsTop b)
  | _ => []

/-- The conditions of the `ite`s at the top of `u`, or of the term that a clause of the steps `r` defines `u` as. -/
def sideConds (r : TermSteps) (u : SmtTerm) : List SmtTerm :=
  iteCondsTop u ++ match (r.fresh.flatMap Step.clauses).findSome? (fun d => match __eo_to_smt d with
      | .eq c w => if c = u then some w else none
      | _ => none) with
    | some w => iteCondsTop w
    | none => []

/-- The conditions that `entailedSplit` splits an equation `t` on, possibly under a guard: those of the `ite`s of
its sides, or of what they are defined as, at most four. -/
def splitConds (r : TermSteps) (t : Term) : List SmtTerm :=
  let e := match __eo_to_smt t with
    | .imp _ (.eq a b) | .eq a b => sideConds r a ++ sideConds r b
    | _ => []
  e.eraseDups.take 4

/-- Whether `t`, or `(=> g φ)` with `φ` under the literals of `g`, follows from the clauses of the cache `c` where the
condition `k` is true, and where it is false. -/
def splitAt (c : Thunk Refute.RCache) (k : SmtTerm) (t : Term) : Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) g) φ =>
    (Inox.entailCacheR [] (Thunk.mk fun _ => c.get.extend (lits (__eo_to_smt g) true ++ lits k true))).entailedBy
        (__eo_to_smt φ) &&
      (Inox.entailCacheR [] (Thunk.mk fun _ => c.get.extend (lits (__eo_to_smt g) true ++ lits k false))).entailedBy
        (__eo_to_smt φ)
  | _ =>
    (Inox.entailCacheR [] (Thunk.mk fun _ => c.get.extend (lits k true))).entailedBy (__eo_to_smt t) &&
      (Inox.entailCacheR [] (Thunk.mk fun _ => c.get.extend (lits k false))).entailedBy (__eo_to_smt t)

/-- Whether `t` follows from the clauses of the cache `c` by cases on one of the conditions `ks`. -/
def entailedSplit (c : Thunk Refute.RCache) (ks : List SmtTerm) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    ks.any fun k => decide (__smtx_typeof k = SmtType.Bool) && splitAt c k t

theorem ksound_append {M : SmtModel} {K K' : List (SmtTerm × Bool)} (h : KSound M K) (h' : KSound M K') :
    KSound M (K ++ K') := fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

/-- What `entailedSplit` decides holds where the clauses of the cache do. -/
theorem entailedSplit_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {c : Thunk Refute.RCache} (hc : c.get.Sound M) {ks : List SmtTerm} {t : Term} (h : entailedSplit c ks t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [entailedSplit, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨htb, k, -, hkb, h⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  obtain ⟨β, hβ⟩ := eval_bool hty hwf hkb
  unfold splitAt at h
  split at h
  · next g φ =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
    show __smtx_model_eval_imp _ _ = _
    obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
    cases b
    · rw [hb]
      exact Inox.Justified.imp_false_left (eval_bool hty hwf hφb)
    · have he : (Inox.entailCacheR [] (Thunk.mk fun _ => c.get.extend (lits (__eo_to_smt g) true ++ lits k β))).entailedBy
          (__eo_to_smt φ) = true := by cases β <;> simp_all
      rw [entailCacheR_sound (rc := Thunk.mk fun _ => c.get.extend (lits (__eo_to_smt g) true ++ lits k β)) hty hgood hwf
        (Refute.RCache.extend_sound hty hwf hc (ksound_append (lits_sound _ true hb) (lits_sound _ β hβ))) he]
      exact Inox.Justified.imp_true_right (eval_bool hty hwf hgb)
  · simp only [Bool.and_eq_true] at h
    have he : (Inox.entailCacheR [] (Thunk.mk fun _ => c.get.extend (lits k β))).entailedBy (__eo_to_smt t) = true := by
      cases β <;> simp_all
    exact entailCacheR_sound (rc := Thunk.mk fun _ => c.get.extend (lits k β)) hty hgood hwf
      (Refute.RCache.extend_sound hty hwf hc (lits_sound _ β hβ)) he

/-- Whether `t` follows from the clauses of the cache `c`, also where the counterexamples are ones,
if `cx`, or by cases on a condition of an `ite` of its sides (`entailedSplit`). -/
def follows (r : TermSteps) (cx : Bool) (c : Thunk Refute.RCache) (t : Term) : Bool :=
  entailedFrom c t || (cx && cxCoversI r c.get t) || entailedSplit c (splitConds r t) t

/-- Whether each fact of the list follows from the clauses of the table `N` near it, or `cov` covers it, or it
follows (`follows`) from the clauses of the cache `c` and the facts before it. It stops at the first that
doesn't. -/
def coverFrom (r : TermSteps) (cx : Bool) (N : Inox.Rules.NearTab) (cov : Term → Bool) :
    Thunk Refute.RCache → List Term → Bool
  | _, [] => true
  | c, t :: ts =>
    (N.follows (__eo_to_smt t) || (cov t || follows r cx c t)) && coverFrom r cx N cov (Thunk.mk fun _ => addFact c.get t) ts

/-! ## The equal Booleans that the arguments of calls are -/

/-- The application `t` with `y` for each argument `x`. -/
def swapArg (x y : SmtTerm) : SmtTerm → SmtTerm
  | .Apply f a =>
    if plainHead f then .Apply (swapArg x y f) (if a = x then y else swapArg x y a) else .Apply f a
  | t => t

theorem plainHead_swapArg (x y f : SmtTerm) : plainHead (swapArg x y f) = plainHead f := by
  cases f <;> simp only [swapArg]
  split <;> rfl

theorem eval_swapArg {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M x = __smtx_model_eval M y) (t : SmtTerm) :
    __smtx_model_eval M (swapArg x y t) = __smtx_model_eval M t := by
  unfold swapArg
  split
  · next f a =>
    split
    · next hf =>
      rw [eval_apply_plain M (by rwa [plainHead_swapArg]), eval_apply_plain M hf,
        eval_swapArg h f]
      congr 1
      split
      · next hax => rw [hax, h]
      · exact eval_swapArg h a
    · rfl
  · rfl
termination_by sizeOf t

/-- The pairs of constants that the facts `F` say equal, both ways around. -/
def factEqs (F : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  F.flatMap fun
    | .imp _ (.eq (.UConst a A) (.UConst b B)) =>
      [(.UConst a A, .UConst b B), (.UConst b B, .UConst a A)]
    | _ => []

/-- That an application has the same value at either of two Booleans that the facts `F` say equal,
where they are: the entailment reads the calls of `C` as atoms, and so takes the equality of their
arguments for one of the calls only from these clauses. -/
def congrClauses (C F : List SmtTerm) : List SmtTerm :=
  let apps := (C.flatMap appTerms).uniqT
  (factEqs F).uniqP.flatMap fun (x, y) =>
    if __smtx_typeof x = .Bool ∧ __smtx_typeof y = .Bool then
      apps.filterMap fun t =>
        let c := SmtTerm.imp (.eq x y) (.eq t (swapArg x y t))
        if swapArg x y t ≠ t ∧ __smtx_typeof c = .Bool then some c else none
    else []

theorem congrClauses_hold (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    (C F : List SmtTerm) : ∀ c ∈ congrClauses C F,
      __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨⟨x, y⟩, -, hc⟩ := List.mem_flatMap.mp hc
  simp only at hc
  split at hc
  swap
  · cases hc
  next hxy =>
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
  obtain ⟨⟨-, htc⟩, rfl⟩ := hc
  obtain ⟨b1, h1⟩ := eval_bool hty hwf hxy.1
  obtain ⟨b2, h2⟩ := eval_bool hty hwf hxy.2
  obtain ⟨b, hb⟩ := eval_bool hty hwf htc
  show __smtx_model_eval_imp (__smtx_model_eval_eq (__smtx_model_eval M x)
    (__smtx_model_eval M y)) (__smtx_model_eval_eq (__smtx_model_eval M t)
    (__smtx_model_eval M (swapArg x y t))) = _
  by_cases he : b1 = b2
  · rw [eval_swapArg (by rw [h1, h2, he]), Inox.Fresh.eval_eq_self, h1, h2, he, Inox.Fresh.eval_eq_self]
    rfl
  · rw [h1, h2]
    cases b1 <;> cases b2 <;> first
      | exact absurd rfl he
      | (obtain ⟨v, hv⟩ := eval_eq_bool' (__smtx_model_eval M t)
            (__smtx_model_eval M (swapArg x y t))
         rw [hv]
         cases v <;> rfl)

/-- What is left of `n` once the nodes of `t` are counted, which stops at 0: the terms that other terms are put
into can be too large to be read as a whole. -/
def nodesLeft : Nat → SmtTerm → Nat
  | 0, _ => 0
  | n + 1, .Apply a b | n + 1, .or a b | n + 1, .and a b | n + 1, .imp a b | n + 1, .eq a b | n + 1, .plus a b
  | n + 1, .neg a b | n + 1, .mult a b | n + 1, .lt a b | n + 1, .leq a b | n + 1, .gt a b | n + 1, .geq a b
  | n + 1, .set_member a b | n + 1, .set_union a b | n + 1, .set_inter a b | n + 1, .set_minus a b
  | n + 1, .select a b | n + 1, .map_diff a b => nodesLeft (nodesLeft n a) b
  | n + 1, .ite a b c | n + 1, .store a b c => nodesLeft (nodesLeft (nodesLeft n a) b) c
  | n + 1, .not a | n + 1, .set_singleton a | n + 1, .uneg a => nodesLeft n a
  | n + 1, _ => n

/-- Whether `t` has fewer than 1000 nodes. -/
def shortTerm (t : SmtTerm) : Bool := nodesLeft 1000 t != 0

/-- The cache of the clauses of the steps of `r` and of the clauses `X`, as they are and with the
literals of the values of their closed terms (`Inox.TypedTerms.closedClauses`), without binders, of what
their equalities say of the parts of datatypes and sets (`partClauses`), and of what linear
arithmetic says of the comparisons of these but those of sets, and of the facts (`linearClauses`). The
terms that are too large (`shortTerm`) are left out. -/
def clauseCache (r : TermSteps) (X : List SmtTerm) : Refute.RCache :=
  let X := X.filter shortTerm
  let C := ((extend r.base r.fresh).map __eo_to_smt).filter shortTerm ++
    (X ++ Inox.TypedTerms.closedClauses X)
  let F := (r.facts.map __eo_to_smt).filter shortTerm
  let P := partClauses (C ++ F)
  Refute.refuteCache
    ((C ++ P ++ linearClauses (C ++ P.filter ofField ++ F) ++ congrClauses (C ++ F) F).filter noBinder) []

/-- The table of the clauses of the steps of `r` and of the clauses `X`, by which the clauses near a fact are
found. -/
def nearOf (r : TermSteps) (X : List SmtTerm) : Inox.Rules.NearTab :=
  Inox.Rules.nearTab ((extend r.base r.fresh).map __eo_to_smt ++ X)

/-- Whether `cov` covers each fact of `r`, or it follows from the clauses of the steps, the clauses
`X` and the facts before it (`follows`). -/
def coverAll (r : TermSteps) (cx : Bool) (X : List SmtTerm) (cov : Term → Bool) : Bool :=
  coverFrom r cx (nearOf r X) cov (Thunk.mk fun _ => clauseCache r X) r.facts

/-- `coverFrom` where `mid` is only asked of the facts that `cov` doesn't cover and that don't follow
from the clauses and the facts before them without congruence, and `last` of those that `mid` doesn't
cover and that don't follow with congruence either. -/
def coverFromLast (r : TermSteps) (cx : Bool) (N : Inox.Rules.NearTab) (cov mid last : Term → Bool) :
    Thunk Refute.RCache → List Term → Bool
  | _, [] => true
  | c, t :: ts =>
    (N.follows (__eo_to_smt t) || (cov t || entailedQuick c t || mid t || follows r cx c t || last t)) &&
      coverFromLast r cx N cov mid last (Thunk.mk fun _ => addFact c.get t) ts

/-- `coverAll` where `mid` and `last` are asked last (`coverFromLast`). -/
def coverAllLast (r : TermSteps) (cx : Bool) (X : List SmtTerm) (cov mid last : Term → Bool) :
    Bool :=
  coverFromLast r cx (nearOf r X) cov mid last (Thunk.mk fun _ => clauseCache r X) r.facts

theorem coverFromLast_eq (r : TermSteps) (cx : Bool) (N : Inox.Rules.NearTab)
    (cov mid last : Term → Bool) :
    ∀ (ts : List Term) (c : Thunk Refute.RCache),
      coverFromLast r cx N cov mid last c ts =
        coverFrom r cx N (fun t => cov t || (mid t || last t)) c ts
  | [], _ => rfl
  | t :: ts, c => by
    have h : entailedQuick c t = true → follows r cx c t = true := fun h => by
      simp only [follows, entailedFrom_of_quick h, Bool.true_or]
    simp only [coverFromLast, coverFrom, coverFromLast_eq r cx N cov mid last ts]
    revert h
    generalize coverFrom r cx N _ _ ts = z
    generalize N.follows (__eo_to_smt t) = n
    generalize entailedQuick c t = q
    generalize follows r cx c t = f
    generalize cov t = a
    generalize mid t = b
    generalize last t = d
    cases z <;> cases n <;> cases q <;> cases f <;> cases a <;> cases b <;> cases d <;> simp

theorem coverAllLast_eq (r : TermSteps) (cx : Bool) (X : List SmtTerm)
    (cov mid last : Term → Bool) :
    coverAllLast r cx X cov mid last = coverAll r cx X (fun t => cov t || (mid t || last t)) :=
  coverFromLast_eq ..

theorem coverFrom_mono {r : TermSteps} {cx : Bool} {N : Inox.Rules.NearTab} {cov cov' : Term → Bool}
    (h : ∀ t, cov t = true → cov' t = true) :
    ∀ (ts : List Term) (c : Thunk Refute.RCache),
      coverFrom r cx N cov c ts = true → coverFrom r cx N cov' c ts = true
  | [], _, _ => rfl
  | t :: ts, c, hc => by
    simp only [coverFrom, Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
    exact ⟨hc.1.imp_right fun hc => hc.imp_left (h t), coverFrom_mono h ts _ hc.2⟩

/-- Where `cov'` covers what `cov` does, it is enough to ask `cov'`. -/
theorem coverAll_or {r : TermSteps} {cx : Bool} {X : List SmtTerm} {cov cov' : Term → Bool}
    (h : ∀ t, cov t = true → cov' t = true) :
    (coverAll r cx X cov || coverAll r cx X cov') = coverAll r cx X cov' := by
  cases hc : coverAll r cx X cov with
  | false => rfl
  | true => exact (coverFrom_mono h _ _ hc).symm

theorem coverFrom_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {N : Inox.Rules.NearTab} {cov : Term → Bool}
    (hN : ∀ t, N.follows (__eo_to_smt t) = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) →
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M) :
    ∀ (ts : List Term) {c : Thunk Refute.RCache} {P : List Term},
      (∀ M, Good M → Satisfies M (extend r.base r.fresh ++ P) → c.get.Sound M) →
      coverFrom r cx N cov c ts = true → FactsHoldExcept Good cov (extend r.base r.fresh ++ P) ts
  | [], _, _, _, _ => trivial
  | t :: ts, c, P, hc, h => by
    simp only [coverFrom, follows, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨ht, hts⟩ := h
    refine ⟨?_, ?_⟩
    · rcases ht with ht | ht | (ht | ⟨hx, ht⟩) | ht
      · exact .inr fun M hM hsat =>
          hN t ht M hM ⟨hsat.1, fun a ha => hsat.2 a (List.mem_append_left _ ha)⟩
      · exact .inl ht
      · exact .inr fun M hM hsat => entailedFrom_sound hty hsat.1 (hc M hM hsat) ht
      · exact .inr fun M hM hsat => cxCoversI_sound hty hsat.1
          (hcx hx M hM ⟨hsat.1, fun a ha => hsat.2 a (List.mem_append_left _ ha)⟩) hsat.2
          (hc M hM hsat) ht
      · exact .inr fun M hM hsat => entailedSplit_sound hty hsat.1 (hc M hM hsat) ht
    · rw [List.append_assoc]
      refine coverFrom_sound hty hN hcx ts (fun M hM hsat => ?_) hts
      rw [← List.append_assoc] at hsat
      exact addFacts_sound hty hsat.1 [t]
        (hc M hM ⟨hsat.1, fun a ha => hsat.2 a (List.mem_append_left _ ha)⟩)
        fun a ha => hsat.2 a (List.mem_append_right _ ha)

/-- **The coverage theorem.** Where `coverAll` holds, every fact that `cov` doesn't cover holds in
the models `Good`, given the clauses of the steps and the facts before it, if the counterexamples
of the query are ones there, where `cx` says so, and the clauses `X` hold. -/
theorem coverAll_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {X : List SmtTerm} {cov : Term → Bool}
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M)
    (hX : ∀ M, Good M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (h : coverAll r cx X cov = true) :
    FactsHoldExcept Good cov (extend r.base r.fresh) r.facts := by
  simpa using coverFrom_sound hty (N := nearOf r X) (fun t ht M hM hsat => Inox.Rules.NearTab.follows_sound hty
    hsat.1 (fun c hc => (List.mem_append.mp hc).elim (fun hc => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact hsat.2 a ha) (hX M hM hsat c)) ht) hcx r.facts (P := []) (fun M hM hsat => by
    rw [List.append_nil] at hsat
    refine Refute.refuteCache_sound hty hsat.1 (fun c hc => ?_) (fun _ hp => absurd hp List.not_mem_nil)
    rcases List.mem_append.mp (List.mem_of_mem_filter hc) with hc | hc
    swap
    · exact congrClauses_hold hty hsat.1 _ _ c hc
    rcases List.mem_append.mp hc with hc | hc
    swap
    · exact linearClauses_hold hty hsat.1 _ c hc
    rcases List.mem_append.mp hc with hc | hc
    swap
    · exact partClauses_hold hty hsat.1 _ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hc)
      exact hsat.2 a ha
    · rcases List.mem_append.mp hc with hc | hc
      · exact hX M hM hsat c (List.mem_of_mem_filter hc)
      · exact Inox.TypedTerms.closedClauses_hold (fun c hc => hX M hM hsat c (List.mem_of_mem_filter hc)) c hc) h

/-! ## What the input gives of them -/

/-- The quantifier of the counterexample is one that the query assumes (`Paths.alls`): it
holds in the models that agree with a solution (`eval_allForall`), whatever its instance. -/
def cxAllB (r : TermSteps) : Term × Term × Term × Term → Bool :=
  fun (_, _, q, _) => match __eo_to_smt q with
    | .not (.exists s _ _) => (pathsOf r).alls.any fun a =>
      paramsB [(a.1, a.2.1)] [.Var s a.2.1] && smtNoReal a.2.1 &&
        decide (__eo_to_smt q = .not (.exists s a.2.1 (.not
          (substSmt (bindParams [(a.1, a.2.1)] [.Var s a.2.1]) a.2.2))))
    | _ => false

/-- Whether a counterexample of a quantifier of the query is one whatever the input: the base clauses make its
instance hold only where its quantifier does (`cxVacB`), or the query assumes the quantifier (`cxAllB`). -/
def cxQueryB (r : TermSteps) (s : Term × Term × Term × Term) : Bool :=
  cxVacB r s || cxAllB r s

/-- Whether the counterexamples of the quantifiers of the query are ones, each for its own reason (`cxQueryB`). -/
def cxsOk (r : TermSteps) : Bool :=
  r.skolems.all (cxQueryB r)

/-- The counterexamples of the query that are shown to be ones. -/
def okSkolems (r : TermSteps) : List (Term × Term × Term × Term) :=
  r.skolems.filter (cxQueryB r)

end Inox.Certify
