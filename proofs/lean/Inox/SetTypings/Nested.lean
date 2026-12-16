/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetTypings.Sound
import Inox.SetTypings.Refined

/-!
# The sets of sets of refined integers that the source types

`srcSetQs` reads the typings `((as typing!k (Set (! Int :var y :restrict p))) "free" x)` of the
query's sets of refined integers. `srcNestQs` reads those of the sets of sets of them, at any
depth: `(Set (Set (! Int :var y :restrict p)))` says that the members of the members of the value
of `x` satisfy `p`. The members of a set of sets that the clauses use are the elements that Logos
chooses of it and the terms of the memberships `(set_member a S)` of it, as for the sets of
integers (`Inox.SetRefs.setClauses`); each is a set of the depth below unless the set it is chosen
of is empty, or unless the membership doesn't hold (`nestMembers`). `nestClauses` gives, of the
members of the sets of integers so reached, their predicates, each or the conditions under which
it is not one (`orAll`), and `setJustCoveredN` the facts that follow from them
(`setCoveredByN_sound`). The predicates may be of other variables than that of the integer, whose
terms each set carries (`NRef.ctx`). The theorem on the terms where the members of these sets
satisfy their predicates is `no_solution_of_reachedNTr`.
-/

namespace Inox.SetTypings

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
open Inox.SetRefs Logos

/-! ## The values -/

/-- A set of sets of the clauses: the value of `z` is a set of depth `k + 1`, whose integers
satisfy `e` at `y` where the variables of `ctx` have the values of their terms. -/
structure NRef where
  z : SmtTerm
  k : Nat
  ctx : List (Id × SmtTerm)
  y : Id
  e : Expr

/-- The terms of `ctx` have the values `ρ` of their variables in `M`. -/
def CtxOk (M : SmtModel) (ctx : List (Id × SmtTerm)) (ρ : List (Id × Value)) : Prop :=
  List.Forall₂ (fun (p : Id × SmtTerm) (q : Id × Value) =>
    p.1 = q.1 ∧ __smtx_model_eval M p.2 = trV [] q.2) ctx ρ

theorem ctxOk_lookup {M : SmtModel} :
    ∀ {ctx : List (Id × SmtTerm)} {ρ : List (Id × Value)}, CtxOk M ctx ρ →
    ∀ x w, ρ.lookup x = some w → ∃ u, ctx.lookup x = some u ∧ __smtx_model_eval M u = trV [] w
  | [], [], _, x, w, h => by simp [List.lookup] at h
  | (x0, t) :: ctx, (x1, v) :: ρ, .cons ⟨h01, ht⟩ hr, x, w, h => by
    simp only at h01 ht
    subst h01
    by_cases hx : x = x0
    · subst hx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h ⊢
      subst h; exact ⟨t, rfl, ht⟩
    · have hne : (x == x0) = false := by simpa using hx
      simp only [List.lookup, hne] at h ⊢
      exact ctxOk_lookup hr x w h

theorem ctxOk_cons {M : SmtModel} {ctx : List (Id × SmtTerm)} {ρ : List (Id × Value)}
    (hc : CtxOk M ctx ρ) {a : SmtTerm} {y : Id} {w : Value} (ha : __smtx_model_eval M a = trV [] w) :
    ∀ x w', ((y, w) :: ρ).lookup x = some w' → ∃ u, ((y, a) :: ctx).lookup x = some u ∧
      __smtx_model_eval M u = trV [] w' := by
  intro x w' h
  by_cases hx : x = y
  · subst hx
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h ⊢
    subst h; exact ⟨a, rfl, ha⟩
  · have hne : (x == y) = false := by simpa using hx
    simp only [List.lookup, hne] at h ⊢
    exact ctxOk_lookup hc x w' h

/-- The value `v` is of depth `k + 1` (`NestOk (k + 1)`) where it is a set whose members are of
depth `k`; it is of depth `0` where it is the value of an integer whose predicate `e` at `y`
holds, with the values `ρ` of the other variables. -/
def NestOk : Nat → List (Id × Value) → Id → Expr → SmtValue → Prop
  | 0, ρ, y, e, d => ∃ w, d = trV [] w ∧ pevalE ((y, w) :: ρ) e = some (.BoolV true)
  | k + 1, ρ, y, e, v => ∃ m, v = .Set m ∧ ∀ d, __smtx_map_lookup m d = .Boolean true →
    NestOk k ρ y e d

/-- The set of `r` is of its depth in `M`. -/
def RefHold (M : SmtModel) (r : NRef) : Prop :=
  ∃ ρ, CtxOk M r.ctx ρ ∧ NestOk (r.k + 1) ρ r.y r.e (__smtx_model_eval M r.z)

/-- The sets of `gs` are of their depths in `M`, unless one of their conditions holds. -/
def GHold (M : SmtModel) (gs : List (List SmtTerm × NRef)) : Prop :=
  ∀ G r, (G, r) ∈ gs → (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ RefHold M r

/-! ## The clauses -/

/-- The members of the set `z`, each with the condition under which it is not one: the elements
that Logos chooses of the sets `S` down a chain from it (`chainB`), unless `S` is empty, and the
terms `a` of memberships `(set_member a S)`, unless they don't hold. -/
def nestMembers (defs : List (SmtTerm × SmtTerm)) (n : Nat) (cs : List SmtTerm)
    (ms : List (SmtTerm × SmtTerm)) (z : SmtTerm) : List (SmtTerm × SmtTerm) :=
  (cs.filterMap fun t => match t with
    | .map_diff S (.set_empty T) =>
      if decide (__smtx_typeof S = .Set T) && decide (T ≠ .None) && chainB defs z n S then
        some (.eq S (.set_empty T), t)
      else none
    | _ => none) ++
  (ms.filterMap fun (a, S) =>
    if decide (__smtx_typeof (.not (.set_member a S)) = .Bool) &&
        decide (__smtx_typeof S = .Set (__smtx_typeof a)) && chainB defs z n S then
      some (.not (.set_member a S), a)
    else none)

/-- The sets of sets of the entries `gs` that are members of them. -/
def nestChildren (defs : List (SmtTerm × SmtTerm)) (n : Nat) (cs : List SmtTerm)
    (ms : List (SmtTerm × SmtTerm)) : List SmtTerm × NRef → List (List SmtTerm × NRef)
  | (G, ⟨z, k + 1, ctx, y, e⟩) =>
    (nestMembers defs n cs ms z).map fun (g, a) => (g :: G, ⟨a, k, ctx, y, e⟩)
  | _ => []

/-- The entries `gs`, with their members, `f` times. -/
def nestExpand (defs : List (SmtTerm × SmtTerm)) (n : Nat) (cs : List SmtTerm)
    (ms : List (SmtTerm × SmtTerm)) : Nat → List (List SmtTerm × NRef) → List (List SmtTerm × NRef)
  | 0, gs => gs
  | f + 1, gs => gs ++ nestExpand defs n cs ms f (gs.flatMap (nestChildren defs n cs ms))

/-- `c`, or one of the conditions `G`. -/
def orAll (G : List SmtTerm) (c : SmtTerm) : SmtTerm :=
  G.foldr (fun g acc => .or g acc) c

/-- Of the members `a` of the sets of integers among the entries `gs`, their predicates, each or
one of the conditions under which `a` is not a member. -/
def leafClauses (defs : List (SmtTerm × SmtTerm)) (n : Nat) (cs : List SmtTerm)
    (ms : List (SmtTerm × SmtTerm)) (gs : List (List SmtTerm × NRef)) : List SmtTerm :=
  gs.flatMap fun (G, r) =>
    if r.k = 0 then
      (nestMembers defs n cs ms r.z).filterMap fun (g, a) =>
        let c := orAll (g :: G) (trP ((r.y, a) :: r.ctx) r.e)
        if decide (__smtx_typeof c = .Bool) then some c else none
    else []

/-- The clauses that hold where the sets `nzs` are of their depths, of the members of their
members that the clauses `C` and `scan` choose or test, with those of `setClauses` that hold of
any set. -/
def nestClauses (C scan : List SmtTerm) (nzs : List NRef) : List SmtTerm :=
  let defs := constDefs C
  let n := defs.length + C.length + 1
  let cs := (scan.flatMap chooses).eraseDups
  let ms := (scan.flatMap members).eraseDups
  let fuel := (nzs.map (·.k)).foldr max 0
  setClauses C scan [] ++
    leafClauses defs n cs ms (nestExpand defs n cs ms fuel (nzs.map fun r => ([], r)))

/-! ## The clauses hold -/

theorem eval_set_empty (M : SmtModel) (T : SmtType) : __smtx_model_eval M (SmtTerm.set_empty T) =
    SmtValue.Set (SmtMap.default T (SmtValue.Boolean false)) := by
  rw [__smtx_model_eval.eq_def]

/-- A member of `nestMembers` of `z` whose condition doesn't hold is a member of the set of `z`. -/
theorem nestMembers_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval_eq (__smtx_model_eval M p.1) (__smtx_model_eval M p.2) =
      .Boolean true) {n : Nat} {cs : List SmtTerm} {ms : List (SmtTerm × SmtTerm)} {z : SmtTerm}
    {mz : SmtMap} (hmz : __smtx_model_eval M z = .Set mz) {g a : SmtTerm}
    (hm : (g, a) ∈ nestMembers defs n cs ms z) (hg : __smtx_model_eval M g ≠ .Boolean true) :
    __smtx_map_lookup mz (__smtx_model_eval M a) = .Boolean true := by
  simp only [nestMembers, List.mem_append, List.mem_filterMap] at hm
  rcases hm with ⟨t, -, hm⟩ | ⟨⟨a', S⟩, -, hm⟩
  · split at hm
    · next S T =>
      split at hm
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hST, hTN⟩, hch⟩ := hc
        obtain ⟨m, hm, hmt, hmc⟩ := set_of_term hty hwf hST
        by_cases hne : m = .default T (.Boolean false)
        · exfalso; apply hg
          show __smtx_model_eval_eq _ _ = _
          rw [hm, hne, eval_set_empty]
          exact Inox.Fresh.eval_eq_self _
        · have hmem0 := choose_mem hwf.2.2.2 hmt hmc hne
          have hmem : __smtx_map_lookup m (__smtx_model_eval M (.map_diff S (.set_empty T))) =
              .Boolean true := by rw [eval_choose hm]; exact hmem0
          exact chain_sub hty hwf hdefs n S hch m mz hm hmz _ hmem
      · cases hm
    · cases hm
  · split at hm
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hnb, hST⟩, hch⟩ := hc
      have hmb := typeof_not_bool hnb
      obtain ⟨b, hb⟩ := eval_bool hty hwf hmb
      cases b
      · exfalso; apply hg
        show __smtx_model_eval_not _ = _
        rw [hb]; rfl
      · have hb' := hb
        rw [__smtx_model_eval.eq_def] at hb'
        simp only [__smtx_model_eval_set_member] at hb'
        obtain ⟨m, hm, -, -⟩ := set_of_term hty hwf hST
        rw [hm] at hb'
        exact chain_sub hty hwf hdefs n S hch m mz hm hmz _ hb'
    · cases hm

theorem nestChildren_hold (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval_eq (__smtx_model_eval M p.1) (__smtx_model_eval M p.2) =
      .Boolean true) {n : Nat} {cs : List SmtTerm} {ms : List (SmtTerm × SmtTerm)}
    {gs : List (List SmtTerm × NRef)} (hgs : GHold M gs) :
    GHold M (gs.flatMap (nestChildren defs n cs ms)) := by
  intro G' r' hm
  obtain ⟨⟨G, ⟨z, k, ctx, y, e⟩⟩, hgm, hc⟩ := List.mem_flatMap.mp hm
  cases k with
  | zero => simp [nestChildren] at hc
  | succ k =>
    simp only [nestChildren, List.mem_map] at hc
    obtain ⟨⟨g, a⟩, hga, heq⟩ := hc
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rcases hgs G _ hgm with ⟨g', hg', hgt⟩ | ⟨ρ, hctx, mz, hmz, hmem⟩
    · exact .inl ⟨g', List.mem_cons_of_mem _ hg', hgt⟩
    · by_cases hgt : __smtx_model_eval M g = .Boolean true
      · exact .inl ⟨g, List.mem_cons_self .., hgt⟩
      · exact .inr ⟨ρ, hctx, hmem _ (nestMembers_sound hty hwf hdefs hmz hga hgt)⟩

theorem nestExpand_hold (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval_eq (__smtx_model_eval M p.1) (__smtx_model_eval M p.2) =
      .Boolean true) {n : Nat} {cs : List SmtTerm} {ms : List (SmtTerm × SmtTerm)} :
    ∀ f {gs : List (List SmtTerm × NRef)}, GHold M gs → GHold M (nestExpand defs n cs ms f gs)
  | 0, _, h => h
  | f + 1, gs, h => by
    intro G r hm
    simp only [nestExpand, List.mem_append] at hm
    rcases hm with hm | hm
    · exact h G r hm
    · exact nestExpand_hold hty hwf hdefs f (nestChildren_hold hty hwf hdefs h) G r hm

/-- A disjunction holds where one of its operands does. -/
theorem orAll_true (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {c : SmtTerm} :
    ∀ {G : List SmtTerm}, __smtx_typeof (orAll G c) = .Bool →
      ((∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ __smtx_model_eval M c = .Boolean true) →
      __smtx_model_eval M (orAll G c) = .Boolean true
  | [], _, h => by
    rcases h with ⟨g, hg, -⟩ | h
    · cases hg
    · exact h
  | g :: G, ht, h => by
    simp only [orAll, List.foldr] at ht ⊢
    have ht' : __smtx_typeof (orAll G c) = .Bool := (typeof_or_bool ht).2
    refine or_true hty hwf ht ?_
    rcases h with ⟨g', hg', hgt⟩ | h
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact .inl hgt
      · exact .inr (orAll_true hty hwf ht' (.inl ⟨g', hg', hgt⟩))
    · exact .inr (orAll_true hty hwf ht' (.inr h))

theorem leafClauses_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval_eq (__smtx_model_eval M p.1) (__smtx_model_eval M p.2) =
      .Boolean true) {n : Nat} {cs : List SmtTerm} {ms : List (SmtTerm × SmtTerm)}
    {gs : List (List SmtTerm × NRef)} (hgs : GHold M gs) :
    ∀ c ∈ leafClauses defs n cs ms gs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  simp only [leafClauses, List.mem_flatMap] at hc
  obtain ⟨⟨G, r⟩, hgm, hc⟩ := hc
  split at hc
  · next hk =>
    obtain ⟨⟨g, a⟩, hga, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    · next htb =>
      cases hc
      simp only [decide_eq_true_eq] at htb
      refine orAll_true hty hwf htb ?_
      rcases hgs G r hgm with ⟨g', hg', hgt⟩ | ⟨ρ, hctx, hr⟩
      · exact .inl ⟨g', List.mem_cons_of_mem _ hg', hgt⟩
      · by_cases hgt : __smtx_model_eval M g = .Boolean true
        · exact .inl ⟨g, List.mem_cons_self .., hgt⟩
        · right
          rw [hk] at hr
          obtain ⟨mz, hmz, hmem⟩ := hr
          obtain ⟨w, hw, hp⟩ := hmem _ (nestMembers_sound hty hwf hdefs hmz hga hgt)
          rw [eval_trP (D := []) (ctxOk_cons hctx hw) r.e hp]
          rfl
    · cases hc
  · cases hc

/-- The sets `nzs` are of their depths in `M`. -/
def NHold (M : SmtModel) (nzs : List NRef) : Prop := ∀ r ∈ nzs, RefHold M r

/-- The clauses of `nestClauses` hold where the clauses `C` hold and the sets `nzs` are of their
depths. -/
theorem nestClauses_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = .Boolean true)
    {nzs : List NRef} (hN : NHold M nzs) (scan : List SmtTerm) :
    ∀ c ∈ nestClauses C scan nzs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  simp only [nestClauses, List.mem_append] at hc
  rcases hc with hc | hc
  · exact setClauses_sound hty hwf hC (fun _ _ _ h => by cases h) scan c hc
  · refine leafClauses_sound hty hwf (defs_hold hC) (nestExpand_hold hty hwf (defs_hold hC) _ ?_) c hc
    intro G r hm
    obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm
    cases heq
    exact .inr (hN r hr')

/-! ## The facts that follow from them -/

/-- `t` follows from the clauses `A` and those of `nestClauses` of them, or `(=> g φ)` where `φ`
follows from them and the literals of `g`, as `Inox.SetRefs.setCoveredBy`. -/
def setCoveredByN (nzs : List NRef) (A : List Term) (t : Term) : Bool :=
  let C := A.map __eo_to_smt
  let C' := C ++ nestClauses C (C ++ [__eo_to_smt t]) nzs
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    (entailedBy [] C' [] (__eo_to_smt t) ||
    match t with
    | .Apply (.Apply (.UOp .imp) g) φ =>
      entailedBy [] C' (lits (__eo_to_smt g) true) (__eo_to_smt φ)
    | _ => false)

/-- What `setCoveredByN` decides holds where the clauses `A` hold and the sets `nzs` are of their
depths. -/
theorem setCoveredByN_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {nzs : List NRef} (hN : NHold M nzs) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) {t : Term}
    (h : setCoveredByN nzs A t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [setCoveredByN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  have hK : KSound M [] := fun _ hp => absurd hp List.not_mem_nil
  have hC0 : ∀ x ∈ A.map __eo_to_smt, __smtx_model_eval M x = SmtValue.Boolean true := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hA a ha
  have hC : ∀ x ∈ A.map __eo_to_smt ++ nestClauses (A.map __eo_to_smt)
      (A.map __eo_to_smt ++ [__eo_to_smt t]) nzs, __smtx_model_eval M x = SmtValue.Boolean true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hC0 x hx
    · exact nestClauses_sound hty hwf hC0 hN _ x hx
  simp only [Bool.or_eq_true] at h
  rcases h with he | h
  · exact entailedBy_sound hty hgood hwf hC hK he
  · split at h
    · next g φ =>
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      show __smtx_model_eval_imp _ _ = _
      obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
      cases b
      · rw [hb]
        exact Inox.Justified.imp_false_left (eval_bool hty hwf hφb)
      · rw [entailedBy_sound hty hgood hwf hC (lits_sound _ true hb) h]
        exact Inox.Justified.imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)

/-- The facts that `covered` covers, or that `setCoveredByN` covers from the clauses and the facts
before them, from their first occurrence. -/
def setJustCoveredN (r : TermSteps) (nzs : List NRef) (covered : Term → Bool) (t : Term) : Bool :=
  covered t ||
    setCoveredByN nzs (extend r.base r.fresh ++ r.facts.takeWhile fun x => !decide (x = t)) t

/-- Where the sets `nzs` are of their depths in the models that agree with the values `bs`, the
facts that `setJustCoveredN` doesn't cover hold there as those that `covered` doesn't. -/
theorem factsHold_of_setJustifiedN (hty : LogosTyping) {G : Graph}
    {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    {bs : List Binding} {nzs : List NRef}
    (hN : ∀ M, Agrees G O P D S Γ (Env.Env [] bs) M → model_wf M → NHold M nzs)
    (h : FactsHoldExcept (Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r)
      (setJustCoveredN r nzs covered) (extend r.base r.fresh) r.facts) :
    FactsHoldExcept (Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r)
      covered (extend r.base r.fresh) r.facts := by
  have := Inox.Justified.factsHoldExcept_weaken (cov1 := covered)
    (cov2 := setJustCoveredN r nzs covered)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r)
    (fun t ht => by
      simp only [setJustCoveredN, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl ht
      · refine .inr fun assums hsub M hG hsat => ?_
        exact setCoveredByN_sound hty hsat.1 (hN M hG.1 hsat.1)
          (fun a ha => hsat.2 a (hsub a ha)) ht)
    [] r.facts (by simp) (by simpa using h)
  simpa using this

/-! ## The typings of the source -/

/-- The type of the sets of depth `k` of integers: `k + 1` nested set types. -/
def setTyN : Nat → Ty
  | 0 => .SetType .IntegerType
  | k + 1 => .SetType (setTyN k)

/-- `o` is the type `setTyN k`. -/
def isSetN : Nat → Option Ty → Bool
  | 0, some (.SetType .IntegerType) => true
  | k + 1, some (.SetType A) => isSetN k (some A)
  | _, _ => false

theorem isSetN_eq : ∀ {k : Nat} {o : Option Ty}, isSetN k o = true → o = some (setTyN k)
  | 0, none, h | k + 1, none, h => by simp [isSetN] at h
  | 0, some T, h => by
    cases T <;> try simp [isSetN] at h
    rename_i A
    cases A <;> simp_all [isSetN, setTyN]
  | k + 1, some T, h => by
    cases T <;> simp [isSetN] at h
    rename_i A
    have hA := isSetN_eq (k := k) (o := some A) h
    simp only [Option.some.injEq] at hA
    simp [setTyN, hA]

/-- The sort of `setTyN k`. -/
def smtSetN : Nat → SmtType
  | 0 => .Set .Int
  | k + 1 => .Set (smtSetN k)

theorem trT_setTyN (D : List Data) : ∀ k, trT D (setTyN k) = smtSetN k
  | 0 => by simp [setTyN, trT, smtSetN]
  | k + 1 => by simp [setTyN, trT, smtSetN, trT_setTyN D k]

/-- The type `T` of a typing, `(Set … (Set (! Int :var y :restrict p)))`, with its depth. -/
def nestBody : Sexp → Option (Nat × String × Sexp)
  | .expr [.atom "Set", .expr [.atom "!", .atom "Int", .atom ":var", .atom y, .atom ":restrict",
      p]] => some (0, y, p)
  | .expr [.atom "Set", s] => (nestBody s).map fun ((k, y, p) : Nat × String × Sexp) => (k + 1, y, p)
  | _ => none

/-- The typings `((as typing!k T) "free" x …)` in `e` of the types `T` of `nestBody`, as
`(x, k, y, p)`. -/
def nestTypings : Sexp → List (String × Nat × String × Sexp)
  | .expr es =>
    let here := match es with
      | .expr [.atom "as", .atom a, T] :: .atom "\"free\"" :: .atom x :: _ =>
        if a.startsWith "typing!" then (nestBody T).toList.map fun ((k, y, p) : Nat × String × Sexp) => (x, k, y, p)
        else []
      | _ => []
    if here.isEmpty then es.attach.flatMap fun ⟨e, _⟩ => nestTypings e else here
  | _ => []

/-- The query's variables `q` of `Γ` of the types `setTyN k` that the clauses of the certificate
type as sets of depth `k` of refined integers, with the variable and the predicate of these
integers, where the predicate is of `pShape` and of its variable only. -/
def srcNestQs (checked : Checked) (Γ : List (Id × Ty)) : List (Id × Nat × Id × Expr) :=
  let terms := checked.lowered.toList.flatMap fun
    | .function call body ms => call :: body :: ms.flatMap fun (l, r) => [l, r]
    | .definition call ns ms => call :: (ns ++ ms).flatMap fun (l, r) => [l, r]
    | .expression t ms => t :: ms.flatMap fun (l, r) => [l, r]
  let found := (terms.flatMap nestTypings).eraseDups
  let names := logosNames checked (found.map (·.1)).eraseDups
  found.filterMap fun (x0, k, y, p) =>
    match names.lookup x0, readP p with
    | some x, some e =>
      if decide (x ≠ y) && pShape e && (pVars e).all (· == y) &&
          isSetN k (Γ.lookup x) then some (x, k, y, e)
      else none
    | _, _ => none

theorem srcNestQs_spec {checked : Checked} {Γ : List (Id × Ty)} {q y : Id} {k : Nat} {e : Expr}
    (h : (q, k, y, e) ∈ srcNestQs checked Γ) : Γ.lookup q = some (setTyN k) := by
  simp only [srcNestQs, List.mem_filterMap] at h
  obtain ⟨⟨x0, k0, y0, p⟩, -, hs⟩ := h
  split at hs
  · split at hs
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      simp only [Bool.and_eq_true] at hc
      exact isSetN_eq hc.2
    · cases hs
  · cases hs

/-- The constants of the sets of `qs`, with their depths and the variable and the predicate of
their integers. -/
def nestZsOf (qs : List (Id × Nat × Id × Expr)) : List NRef :=
  qs.map fun (q, k, y, e) => ⟨.UConst (nm q) (smtSetN k), k, [], y, e⟩

/-- The value `v` is a set of depth `k` of integers that satisfy `e` at `y`, with the values `ρ`
of the other variables. -/
def NestV : Nat → List (Id × Value) → Id → Expr → Value → Prop
  | 0, ρ, y, e, v => ∃ A ws, v = .SetV A ws ∧
    ∀ w ∈ ws, (∃ i, w = .IntV i) ∧ pevalE ((y, w) :: ρ) e = some (.BoolV true)
  | k + 1, ρ, y, e, v => ∃ A ws, v = .SetV A ws ∧ ∀ w ∈ ws, NestV k ρ y e w

/-- The members of the sets `qs` of the variables of the query, in the environment `env` of these
variables, are of their depths, of integers that satisfy their predicates. -/
def SetOkN (env : Env) (qs : List (Id × Nat × Id × Expr)) : Prop :=
  ∀ q k y e, (q, k, y, e) ∈ qs → ∃ v, lookup_var (env_vars env) q = .Ok v ∧ NestV k [] y e v

theorem setOkN_nil (env : Env) : SetOkN env [] := fun _ _ _ _ h => by cases h

/-- The value of a set of `NestV` is canonical, and of its depth. -/
theorem nestOk_of_nestV (D : List Data) (uc : SmtUSortDom) {ρ : List (Id × Value)} {y : Id}
    {e : Expr} : ∀ k v, NestV k ρ y e v →
      __smtx_value_canonical uc (trV D v) = true ∧ NestOk (k + 1) ρ y e (trV D v)
  | 0, v, ⟨A, ws, hv, hws⟩ => by
    subst hv
    have hcan : ∀ w ∈ trVl D ws, __smtx_value_canonical uc w = true := by
      intro w hw
      rw [trVl_eq] at hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      obtain ⟨⟨i, rfl⟩, -⟩ := hws u hu
      simp [trV, __smtx_value_canonical]
    refine ⟨by simp only [trV]; exact setOf_value_canonical uc _ _ hcan, _, by simp only [trV]; rfl,
      fun d hd => ?_⟩
    rw [Inox.Bridge.setOf_lookup _ _ _ _ hcan] at hd
    simp only [SmtValue.Boolean.injEq, decide_eq_true_eq, trVl_eq] at hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    obtain ⟨⟨i, rfl⟩, hp⟩ := hws u hu
    exact ⟨.IntV i, by simp [trV], hp⟩
  | k + 1, v, ⟨A, ws, hv, hws⟩ => by
    subst hv
    have hcan : ∀ w ∈ trVl D ws, __smtx_value_canonical uc w = true := by
      intro w hw
      rw [trVl_eq] at hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      exact (nestOk_of_nestV D uc k u (hws u hu)).1
    refine ⟨by simp only [trV]; exact setOf_value_canonical uc _ _ hcan, _, by simp only [trV]; rfl,
      fun d hd => ?_⟩
    rw [Inox.Bridge.setOf_lookup _ _ _ _ hcan] at hd
    simp only [SmtValue.Boolean.injEq, decide_eq_true_eq, trVl_eq] at hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    exact (nestOk_of_nestV D uc k u (hws u hu)).2

/-- The refined type of the sets of depth `k` of integers that satisfy `e` at `y`. -/
def nestTy (y : Id) (e : Expr) : Nat → Ty
  | 0 => .SetType (.RefinementType y .IntegerType e)
  | k + 1 => .SetType (nestTy y e k)

/-- The refinements of `nestTy` hold of the sets of `NestV`. -/
theorem nestV_of_refOk {ρ : List (Id × Value)} {y : Id} {e : Expr} :
    ∀ k {v : Value}, RefOk ρ (nestTy y e k) v → NestV k ρ y e v
  | 0, _, .set h => ⟨_, _, rfl, fun w hw => by
      cases h w hw with
      | refine hB hp => exact ⟨int_of_refOk rfl hB, hp⟩⟩
  | k + 1, _, .set h => ⟨_, _, rfl, fun w hw => nestV_of_refOk k (h w hw)⟩

/-- The refined types of the sets of `qs`, as `RefsOk` reads them. -/
def nestTys (qs : List (Id × Nat × Id × Expr)) : List (Id × Ty) :=
  qs.map fun (q, k, y, e) => (q, nestTy y e k)

/-- `SetOkN` holds where the values of the variables are of their refined types (`RefsOk`), as
the values that Inox gives these types are (`refOk_of_has_type`). -/
theorem setOkN_of_refsOk {env : Env} {qs : List (Id × Nat × Id × Expr)}
    (h : RefsOk env (nestTys qs)) : SetOkN env qs := by
  intro q k y e hm
  obtain ⟨v, hv, hr⟩ := h q _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
  exact ⟨v, hv, nestV_of_refOk k hr⟩

/-- In a model that agrees with values whose sets of `qs`, of their types in `Γ`, are of their
depths (`SetOkN`), the sets of their constants (`nestZsOf`) are too. -/
theorem nHold_of_qs {D : List Data} {Γ : List (Id × Ty)} {bs : List Binding} {M : SmtModel}
    {qs : List (Id × Nat × Id × Expr)} (hV : VarsOk D Γ (Env.Env [] bs) M)
    (hΓ : ∀ q k y e, (q, k, y, e) ∈ qs → Γ.lookup q = some (setTyN k))
    (hset : SetOkN (Env.Env [] bs) qs) : NHold M (nestZsOf qs) := by
  intro r hr
  obtain ⟨⟨q, k, y, e⟩, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hl, hv⟩ := hset q k y e hm
  have hev := hV q _ (hΓ q k y e hm) _ hl
  rw [trT_setTyN] at hev
  refine ⟨[], .nil, ?_⟩
  show NestOk (k + 1) [] y e (__smtx_model_eval M (.UConst (nm q) (smtSetN k)))
  rw [hev]
  exact (nestOk_of_nestV D M.usortDom k v hv).2

/-! ## The theorem -/

set_option linter.unusedSectionVars false

variable {fe : FunctionEquality}

/-- `no_solution_of_reachedTrAtLZ`, requiring oracle typing only on non-function query variables. -/
theorem no_solution_of_reachedTrAtLZ_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    {nzs : List NRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ M, Agrees G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M → model_wf M → NHold M nzs) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (setJustCoveredN r nzs
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 hS h8 =>
    no_solution_of_reachedTrAtL_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA hX hLk
      vs h1 h2 h3 h4 h5 h6 h7 fun bs hbs => factsHold_of_setJustifiedN hty
        (hS bs hbs) (h8 bs hbs)

/-- `no_solution_of_reachedTrAtL`, of the solutions in whose agreeing models the sets `nzs` are of
their depths (`NHold`): the facts that follow from these predicates
(`setJustCoveredN`) are then not trusted. -/
theorem no_solution_of_reachedTrAtLZ {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    {nzs : List NRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ M, Agrees G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M → model_wf M → NHold M nzs) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (setJustCoveredN r nzs
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 hS h8 =>
    no_solution_of_reachedTrAtLZ_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA hX
      hLk vs (fun ht => (h1 ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) h2 h3 h4 h5 h6 h7 hS h8

/-- `no_solution_of_reachedTrAtLN`, requiring oracle typing only on non-function query variables. -/
theorem no_solution_of_reachedTrAtLN_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    {qs : List (Id × Nat × Id × Expr)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    (hqs : ∀ q k y e, (q, k, y, e) ∈ qs → (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q =
      some (setTyN k))
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → SetOkN (Env.Env [] bs) qs) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (setJustCoveredN r (nestZsOf qs)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 hS h8 =>
    no_solution_of_reachedTrAtLZ_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA hX
      hLk vs h1 h2 h3 h4 h5 h6 h7 (fun bs hbs _ hA _ => nHold_of_qs hA.2.1 hqs (hS bs hbs)) h8

/-- `no_solution_of_reachedTrAtL`, of the solutions whose sets `qs`, of sets of refined integers at any
depth, have members that satisfy their predicates (`SetOkN`): the facts that follow from these predicates
(`setJustCoveredN`) are then not trusted. -/
theorem no_solution_of_reachedTrAtLN {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    {qs : List (Id × Nat × Id × Expr)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    (hqs : ∀ q k y e, (q, k, y, e) ∈ qs → (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q =
      some (setTyN k))
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → SetOkN (Env.Env [] bs) qs) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (setJustCoveredN r (nestZsOf qs)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 hS h8 =>
    no_solution_of_reachedTrAtLN_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hqs
      hG hU hRr hNA hX hLk vs (fun ht => (h1 ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) h2 h3 h4 h5 h6 h7 hS h8

/-- `no_solution_of_reachedNTr`, of the solutions in whose agreeing models the sets `nzs` are of their
depths (`NHold`): the facts that follow from their predicates (`setJustCoveredN`) are not trusted.
The facts that neither the check nor these predicates cover are trusted (`TrustedFacts`). -/
theorem no_solution_of_reachedZTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool} {nzs : List NRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (setJustCoveredN r nzs
        (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit)))) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ M, Agrees G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M → model_wf M → NHold M nzs) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hS hLv hWv => no_solution_of_reachedTrAtLZ sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf
    hG hU
    (Rr := []) (Ra := []) (Ls := []) (fun _ h _ => by cases h)
    (fun h => h.elim (fun h => absurd rfl h) (fun h => absurd rfl h)) hX
    (by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2)
    vs (fun h => by cases h) (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hbs q hq => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact ⟨lamCore_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        (List.all_eq_true.mp hLc.1 _ (ctx_mem_of_env hq)) (hLv bs hbs q hq)
        (lamEnvs_vals hbs (codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2).nodup q hq),
        lamCap_of (hLv bs hbs q hq)⟩)
    hWv hS fun bs _ => htrustF bs

/-- `no_solution_of_reachedLTr`, of the solutions whose sets of sets of refined integers, at any
depth, that the source types (`srcNestQs`) have members that satisfy their predicates, as Inox types them: the facts that
follow from these predicates (`setJustCoveredN`) are not trusted. The facts that
neither the check nor these predicates cover are trusted (`TrustedFacts`). -/
theorem no_solution_of_reachedNTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (setJustCoveredN r (nestZsOf (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
        (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit)))) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        SetOkN (Env.Env [] bs) (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hS => no_solution_of_reachedZTr sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
    hLc hX htrustF vs fun bs hbs _ hA _ => nHold_of_qs hA.2.1 (fun _ _ _ _ h => srcNestQs_spec h) (hS bs hbs)

/-- `no_solution_of_reachedNTr` where the check and the predicates of the sets cover every
fact. -/
theorem no_solution_of_reachedN {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    (hall : r.facts.all (setJustCoveredN r (nestZsOf (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
        (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit))) = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        SetOkN (Env.Env [] bs) (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_reachedNTr sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hLc hX
    (trustedFacts_of_all hall)

end Inox.SetTypings
