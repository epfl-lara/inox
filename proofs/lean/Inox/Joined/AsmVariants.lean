/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.PairTrans
public import Inox.Joined.PairDrop
public import Inox.Joined.GTCombine
public import Inox.Joined.FreeVarsComplete
import all Inox.Semantics

@[expose] public section

/-!
# Instances of assumptions under other names

The type check asks for an instance of each assumption about function values, of the proposition as it is.
An expression that is the same up to the names of its variables and type parameters (`pair_expr`)
assumes other propositions, whose assumptions are the same as well (`AsmOk`). So instances under which
one type checks extend to instances under which both have the same type (`exists_variants`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Equivalent
open Inox.QEquiv (CRel SubPair)

/-! ## The assumptions of an expression are finitely many -/

/-- Finitely many expressions satisfy `A`. -/
def Fin1 (A : Expr → Bool) : Prop := ∃ L : List Expr, ∀ q, A q = true → q ∈ L

theorem Fin1.false : Fin1 fun _ => false := ⟨[], fun _ h => by cases h⟩

theorem Fin1.or {A B : Expr → Bool} (ha : Fin1 A) (hb : Fin1 B) : Fin1 fun q => A q || B q := by
  obtain ⟨L, hL⟩ := ha
  obtain ⟨M, hM⟩ := hb
  exact ⟨L ++ M, fun q h => List.mem_append.2 ((Bool.or_eq_true _ _ ▸ h).imp (hL q) (hM q))⟩

theorem Fin1.eq (p : Expr) {d : ∀ q, Decidable (p = q)} : Fin1 fun q => @decide (p = q) (d q) :=
  ⟨[p], fun q h => by simpa using (of_decide_eq_true h).symm⟩

theorem assumes_fin_lt : ∀ n : Nat,
    (∀ e, sizeOf e < n → Fin1 fun q => assumes q e) ∧
    (∀ es, sizeOf es < n → Fin1 fun q => list_assumes q es) ∧
    ∀ es, sizeOf es < n → Fin1 fun q => pairs_assume q es
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := assumes_fin_lt n
    refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
    · cases e <;> (simp at h) <;> simp only [assumes] <;>
        repeat' first
          | exact Fin1.false
          | exact Fin1.eq _
          | exact he _ (by omega)
          | exact hl _ (by omega)
          | exact hp _ (by omega)
          | apply Fin1.or
    · rcases es with _ | ⟨e, es⟩ <;> (simp at h) <;> simp only [list_assumes]
      · exact Fin1.false
      · exact (he _ (by omega)).or (hl _ (by omega))
    · rcases es with _ | ⟨⟨a, b⟩, es⟩ <;> (simp at h) <;> simp only [pairs_assume]
      · exact Fin1.false
      · exact ((he _ (by omega)).or (he _ (by omega))).or (hp _ (by omega))

theorem assumes_fin (e : Expr) : Fin1 fun q => assumes q e := (assumes_fin_lt _).1 e (Nat.lt_succ_self _)

/-! ## Contexts with types of a list -/

/-- The contexts that give each of `zs` a type of `pool`. -/
def cands (pool : List Ty) : List Id → List (List Param)
  | [] => [[]]
  | z :: zs => (cands pool zs).flatMap fun c => pool.map fun t => .Param z t :: c

theorem cands_mem {pool : List Ty} {c : List Param} : ∀ {zs : List Id},
    (∀ z ∈ zs, ∃ t ∈ pool, ∃ t', ctx_type c z = some t' ∧ erase t = erase t') →
    ∃ c' ∈ cands pool zs, ∀ z ∈ zs, ∃ t t', ctx_type c' z = some t ∧ ctx_type c z = some t' ∧ erase t = erase t'
  | [], _ => ⟨[], by simp [cands], by simp⟩
  | z :: zs, h => by
    obtain ⟨c', hc, h1⟩ := cands_mem (zs := zs) fun z hz => h z (.tail _ hz)
    obtain ⟨t, ht, t', h2, h3⟩ := h z (.head _)
    refine ⟨.Param z t :: c', ?_, fun y hy => ?_⟩
    · simp only [cands, List.mem_flatMap, List.mem_map]
      exact ⟨c', hc, t, ht, rfl⟩
    · by_cases hyz : y = z
      · subst hyz; exact ⟨t, t', by simp [ctx_type], h2, h3⟩
      · obtain ⟨a, b, h4, h5⟩ := h1 y ((List.mem_cons.1 hy).resolve_left hyz)
        exact ⟨a, b, by simpa [ctx_type, hyz] using h4, h5⟩

/-! ## The same assumptions as those of instances -/

/-- `gt` has an instance whose assumption is that of `p`, in some steps. -/
inductive VarOf (gt : List Inst) : Expr → List Param → List Param → Prop where
  | inst {p : Expr} {s c : List Param} (hm : Inst.Assumption p s c ∈ gt)
      (hc : ∀ z, occurs_free z p = true → ∃ t, ctx_type c z = some t) : VarOf gt p s c
  | step {p q : Expr} {s c s' c' : List Param} (h : VarOf gt q s' c')
      (hs : SameAsm q (ctxL s') (ctxL c') p (ctxL s) (ctxL c)) : VarOf gt p s c

/-- The types of the variables of the assumptions of `gt`. -/
def poolOf (gt : List Inst) : List Ty := gt.flatMap fun
  | .Assumption _ _ c => c.map fun | .Param _ t => t
  | _ => []

theorem ctx_type_mem : ∀ {c : List Param} {z : Id} {t : Ty}, ctx_type c z = some t →
    t ∈ c.map fun | .Param _ t => t
  | [], _, _, h => by simp [ctx_type] at h
  | .Param y u :: c, z, t, h => by
    simp only [ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_mem h)

theorem VarOf.types {gt : List Inst} {p : Expr} {s c : List Param} (h : VarOf gt p s c) :
    ∀ z, occurs_free z p = true → ∃ t ∈ poolOf gt, ∃ t', ctx_type c z = some t' ∧ erase t = erase t' := by
  induction h with
  | inst hm hc =>
    intro z hz
    obtain ⟨t, ht⟩ := hc z hz
    exact ⟨t, List.mem_flatMap.2 ⟨_, hm, ctx_type_mem ht⟩, t, ht, rfl⟩
  | step _ hs ih =>
    obtain ⟨ta, tb, ps, -, hp, hT⟩ := hs
    intro z hz
    obtain ⟨x, qs, hq, hm, hx⟩ := (Inox.QEquiv.cv_expr hp).2 z hz
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    obtain ⟨t, ht, t', h1, h2⟩ := ih x hx
    have := hT x z (hm _ List.mem_cons_self)
    rw [← ctx_type_eq, ← ctx_type_eq, h1, Option.map_some] at this
    obtain ⟨u, h3, h4⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨t, ht, u, h3, h2.trans h4.symm⟩

theorem VarOf.asmOk {P : Program} {gt : List Inst} (hgt : instances_ok P gt gt = true) {p : Expr}
    {s c : List Param} (h : VarOf gt p s c) :
    AsmOk (progFuns P) (pCs P) (pSs P) (instL gt) p (ctxL s) (ctxL c) := by
  induction h with
  | inst hm _ => exact (assumption_ok_iff.1 (instances_ok_mem hgt _ hm)).2
  | step _ hs ih => exact .step ih hs

theorem assumed_at_iff {s c : List Param} {p : Expr} : ∀ {gt : List Inst}, assumed_at gt s c p = true ↔
    ∃ s0 c0, Inst.Assumption p s0 c0 ∈ gt ∧ same_subst s0 s = true ∧ same_ctx c0 c p = true
  | [] => by simp [assumed_at]
  | i :: gt => by
    simp only [assumed_at, Bool.or_eq_true, assumed_at_iff (gt := gt)]
    constructor
    · rintro (h | ⟨s0, c0, hm, h⟩)
      · cases i with
        | Assumption q s2 c2 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨s2, c2, .head _, h⟩
        | _ => simp at h
      · exact ⟨s0, c0, .tail _ hm, h⟩
    · rintro ⟨s0, c0, hm, h⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · left; simpa using h
      · exact .inr ⟨s0, c0, hm, h⟩

open Classical in
theorem same_ctx_iff {c c' : List Param} {p : Expr} : same_ctx c c' p = true ↔
    ∀ z, occurs_free z p = true → ∃ t t', ctx_type c z = some t ∧ ctx_type c' z = some t' ∧ erase t = erase t' := by
  unfold same_ctx
  rw [decide_eq_true_iff]
  refine forall_congr' fun z => ?_
  cases occurs_free z p with
  | false => simp
  | true =>
    rcases ctx_type c z with _ | t <;> rcases ctx_type c' z with _ | t' <;> simp

/-- Substitutions that agree on the type parameters agree on all types. -/
theorem substSame_all {σ σ' : List (Id × Ty)} (h : substSame σ σ' = true) (T : Ty) :
    erase (esubst (fun y => σ.lookup y) T) = erase (esubst (fun y => σ'.lookup y) T) := by
  have key : ∀ σ : List (Id × Ty), TyAgree σ (σ.map fun p => .TypeBinding p.1 p.2 []) := by
    intro σ x
    induction σ with
    | nil => exact tyAgree_nil x
    | cons p σ ih =>
      obtain ⟨y, t⟩ := p
      by_cases hx : x = y
      · subst hx
        rw [resolveT_tp_some (y := x) (u := t) (uenv := []) (by simp [lookup_type]), esubst_tp,
          Inox.QEquiv.resolveT_nil]
        simp
      · have hb : (x == y) = false := by simpa using hx
        have e1 : lookup_type (((y, t) :: σ).map fun p => .TypeBinding p.1 p.2 []) x =
            lookup_type (σ.map fun p => .TypeBinding p.1 p.2 []) x := by simp [lookup_type, hx]
        rw [esubst_tp] at ih ⊢
        rw [List.lookup_cons, hb, ← ih]
        cases hl : lookup_type (σ.map fun p => .TypeBinding p.1 p.2 []) x with
        | none => rw [resolveT_tp_none (e1.trans hl), resolveT_tp_none hl]
        | some b =>
          obtain ⟨z, u, uenv⟩ := b
          rw [resolveT_tp_some (e1.trans hl), resolveT_tp_some hl]
  rw [← tyAgree_erase (key σ) T, ← tyAgree_erase (tys := σ.map fun p => .TypeBinding p.1 p.2 []) (σ := σ')
    (fun x => (key σ x).trans (substSame_at h x)) T]

theorem same_subst_iff {s s' : List Param} : same_subst s s' = true ↔
    ∀ t, erase (subst_type s t) = erase (subst_type s' t) := by
  rw [same_subst_eq]
  constructor
  · intro h t
    rw [subst_type_eq, subst_type_eq]
    exact substSame_all h t
  · intro h
    simp only [substSame, List.all_eq_true]
    intro x _
    have := h (.TypeParameter x)
    rw [subst_type_eq, subst_type_eq] at this
    exact (ebeq_iff_l (erase_erase _)).2 this

/-! ## The pairs of a match under binders -/

theorem pair_var_free : ∀ {rho : List IdPair} {x y : Id}, NL rho x → NR rho y →
    pair_var rho x y = some [.IdPair x y]
  | [], _, _, _, _ => by simp [pair_var]
  | .IdPair a b :: rho, x, y, h1, h2 => by
    have ha : x ≠ a := h1 a b List.mem_cons_self
    have hb : y ≠ b := h2 a b List.mem_cons_self
    simp only [pair_var, ha, hb, dite_false]
    exact pair_var_free (fun p q h => h1 p q (List.mem_cons_of_mem _ h))
      fun p q h => h2 p q (List.mem_cons_of_mem _ h)

/-- Matching propositions, under binders that both contexts type alike, make the same assumption. -/
theorem sameAsm_of_pair {ta tb : List TypeBinding} {s1 s2 : List Param} (HS : SubPair ta tb s1 s2)
    {rho ps : List IdPair} {p q : Expr} (hp : pair_expr ta tb rho p q = some ps) {c1 c2 : List Param}
    (hc : CRel rho ps c1 c2) {s0 c0 : List Param} (hs : same_subst s0 s1 = true)
    (hc0 : same_ctx c0 c1 p = true) : SameAsm p (ctxL s0) (ctxL c0) q (ctxL s2) (ctxL c2) := by
  obtain ⟨ps', hp', hm⟩ := Inox.PairDrop.dr_expr hp
  refine ⟨ta, tb, ps', fun rho t u qs h => ?_, hp', fun x y hxy => ?_⟩
  · rw [← subst_type_eq, ← subst_type_eq, same_subst_iff.1 hs t]
    exact HS rho t u qs h
  · obtain ⟨t, t', h1, h2, h3⟩ := same_ctx_iff.1 hc0 x (fr_expr hp' hxy).1
    have he : ctx_type c1 x = ctx_type c2 y := by
      rcases hm _ hxy with h | h
      · obtain ⟨hl, hr, -, -⟩ := (fr_all _).1 p (Nat.lt_succ_self _) rho q ps hp x y h
        exact hc x y _ (pair_var_free hl hr) fun r hr => by
          rw [List.mem_singleton] at hr; subst hr; exact h
      · exact hc x y [] h (by simp)
    rw [← ctx_type_eq, ← ctx_type_eq, h1, ← he, h2, Option.map_some, Option.map_some, h3]

theorem crel_swap {rho ps ps' : List IdPair} {c1 c2 : List Param}
    (hc : CRel rho ps c1 c2) (hs : ∀ x y, IdPair.IdPair x y ∈ ps' → IdPair.IdPair y x ∈ ps) :
    CRel (Inox.PairTrans.swapAll rho) ps' c2 c1 := by
  intro x y qs hq hm
  have hsw : Inox.PairTrans.swapAll (Inox.PairTrans.swapAll rho) = rho := by
    simp only [Inox.PairTrans.swapAll, List.map_map]
    refine (List.map_congr_left fun q _ => ?_).trans (List.map_id _)
    obtain ⟨a, b⟩ := q; rfl
  obtain ⟨qs', hq', h⟩ := Inox.PairTrans.Sw.var _ x y qs hq
  rw [hsw] at hq'
  exact (hc y x qs' hq' fun q hq => by
    obtain ⟨a, b⟩ := q
    exact hs b a (hm _ (h a b hq))).symm

theorem subPair_swap {ta tb : List TypeBinding} {s1 s2 : List Param} (HS : SubPair ta tb s1 s2) :
    SubPair tb ta s2 s1 := fun rho t u ps h => by
  obtain ⟨ps', h', -⟩ := (Inox.PairTrans.sw_all _ tb ta (Nat.lt_succ_self _) _).2 t (Nat.lt_succ_self _) rho u ps h
  exact (HS _ u t ps' h').symm

/-! ## Instances of all of them -/

open Classical in
/-- The instances of the same assumptions as those of `gt`, of the propositions and types `K`. -/
noncomputable def satOf (gt : List Inst) (K : List (Expr × List Param)) : List Inst := K.flatMap fun k =>
  ((cands (poolOf gt) (fvE k.1)).filter fun c => decide (VarOf gt k.1 k.2 c)).map (.Assumption k.1 k.2)

theorem satOf_mem {gt : List Inst} {K : List (Expr × List Param)} {i : Inst} (h : i ∈ satOf gt K) :
    ∃ p s c, i = .Assumption p s c ∧ VarOf gt p s c := by
  simp only [satOf, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨k, -, c, ⟨-, hv⟩, rfl⟩ := h
  exact ⟨_, _, _, rfl, hv⟩

/-- Both matching propositions are assumed by the instances with those of `satOf`, where one is. -/
theorem assumed_sat {gt : List Inst} {K : List (Expr × List Param)} {ta tb : List TypeBinding}
    {s1 s2 : List Param} (HS : SubPair ta tb s1 s2) {rho ps : List IdPair} {p q : Expr} (hK : (q, s2) ∈ K)
    (hp : pair_expr ta tb rho p q = some ps) {c1 c2 : List Param} (hc : CRel rho ps c1 c2)
    (h : assumed_at (gt ++ satOf gt K) s1 c1 p = true) : assumed_at (gt ++ satOf gt K) s2 c2 q = true := by
  obtain ⟨s0, c0, hm, hs, hc0⟩ := assumed_at_iff.1 h
  have hv : VarOf gt p s0 c0 := by
    rcases List.mem_append.1 hm with hm | hm
    · exact .inst hm fun z hz => let ⟨t, _, h, _⟩ := same_ctx_iff.1 hc0 z hz; ⟨t, h⟩
    · obtain ⟨_, _, _, he, hv⟩ := satOf_mem hm; cases he; exact hv
  have hv2 : VarOf gt q s2 c2 := .step hv (sameAsm_of_pair HS hp hc hs hc0)
  obtain ⟨c', hc', h1⟩ := cands_mem (zs := fvE q) fun z hz => hv2.types z (fvE_complete q hz)
  have hcc : same_ctx c' c2 q = true := same_ctx_iff.2 fun z hz => h1 z (fvE_sound q hz)
  have hv3 : VarOf gt q s2 c' := by
    refine .step hv2 ?_
    obtain ⟨ps0, hp0, hd⟩ := refl_expr (tys1 := []) (tys2 := []) (fun x => by
      simp [pair_type, bound, lookup_type, pair_shape]) Diag.nil q
    refine ⟨[], [], ps0, fun rho t u qs h => ?_, hp0, fun x y hxy => ?_⟩
    · have e := (Intended.pair_resolve_k _ [] [] (Nat.lt_succ_self _) _).1 t u rho qs (Nat.lt_succ_self _) h
      rw [Inox.QEquiv.resolveT_nil, Inox.QEquiv.resolveT_nil] at e
      rw [← subst_type_eq, ← subst_type_eq, ← Inox.QEquiv.subst_erase s2 t, ← Inox.QEquiv.subst_erase s2 u, e]
    · obtain rfl := hd x y hxy
      obtain ⟨t, t', h2, h3, h4⟩ := same_ctx_iff.1 hcc x (fr_expr hp0 hxy).1
      rw [← ctx_type_eq, ← ctx_type_eq, h2, h3, Option.map_some, Option.map_some, h4]
  refine assumed_at_iff.2 ⟨s2, c', List.mem_append_right _ ?_, same_subst_iff.2 fun _ => rfl, hcc⟩
  simp only [satOf, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨_, hK, c', ⟨hc', hv3⟩, rfl⟩

/-- **Instances extend to some under which matching expressions have the same type**, in all contexts that
give the variables that the match pairs the same types. -/
theorem exists_variants {P : Program} {gt : List Inst} (hgt : instances_ok P gt gt = true)
    {ta tb : List TypeBinding} {s1 s2 : List Param} (HS : SubPair ta tb s1 s2) (e f : Expr) :
    ∃ gt', instances_ok P gt' gt' = true ∧ InstAgree (instL gt) (instL gt') ∧
      ∀ rho ps c1 c2, pair_expr ta tb rho e f = some ps → CRel rho ps c1 c2 →
        type_of P gt' s1 c1 e = type_of P gt' s2 c2 f := by
  obtain ⟨E, hE⟩ := assumes_fin e
  obtain ⟨F, hF⟩ := assumes_fin f
  let K := E.map (·, s1) ++ F.map (·, s2)
  have hA : InstAgree (instL gt) (instL (gt ++ satOf gt K)) := by
    rw [instL_append]; exact instAgree_append _ _
  refine ⟨gt ++ satOf gt K, ?_, hA, fun rho ps c1 c2 hp hc => ?_⟩
  · rw [instances_ok_append_l, Bool.and_eq_true]
    refine ⟨instances_ok_mono hA gt hgt, ?_⟩
    have : ∀ L : List Inst, (∀ i ∈ L, i ∈ satOf gt K) →
        instances_ok P (gt ++ satOf gt K) L = true := by
      intro L
      induction L with
      | nil => intro _; simp [instances_ok]
      | cons i L ih =>
        intro h
        obtain ⟨p, s, c, rfl, hv⟩ := satOf_mem (h i (.head _))
        have h1 : instances_ok P (gt ++ satOf gt K) [.Assumption p s c] = true :=
          assumption_ok_iff.2 ⟨⟨rfl, rfl, rfl⟩, (hv.asmOk hgt).imp fun _ _ _ => propTc_mono hA⟩
        simp only [instances_ok, Bool.and_true, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1, ih fun i hi => h i (.tail _ hi)⟩
    exact this _ fun _ h => h
  · refine Inox.QEquiv.type_of_pair_all P _ HS (· ∈ E) (· ∈ F) False ?_ _ e (Nat.lt_succ_self _) f rho ps c1 c2
      hE hF (fun h => h.elim) hp hc
    intro p q rho ps c1 c2 h1 h2 _ hp hc
    obtain ⟨ps', hp', hs⟩ := Inox.PairTrans.sw_expr rho p q ps hp
    rw [Bool.eq_iff_iff]
    exact ⟨assumed_sat HS (List.mem_append_right _ (List.mem_map_of_mem (f := (·, s2)) h2)) hp hc,
      assumed_sat (subPair_swap HS) (List.mem_append_left _ (List.mem_map_of_mem (f := (·, s1)) h1)) hp'
        (crel_swap hc hs)⟩

/-- Matching expressions that both type check have one type. -/
theorem type_of_pair_typed {P : Program} {gt : List Inst} (hgt : instances_ok P gt gt = true)
    {ta tb : List TypeBinding} {s1 s2 : List Param} (HS : SubPair ta tb s1 s2) {e f : Expr}
    {rho ps : List IdPair} {c1 c2 : List Param} (hp : pair_expr ta tb rho e f = some ps)
    (hc : CRel rho ps c1 c2) {T U : Ty} (h1 : type_of P gt s1 c1 e = some T)
    (h2 : type_of P gt s2 c2 f = some U) : T = U := by
  obtain ⟨gt', -, hA, h⟩ := exists_variants hgt HS e f
  have := h rho ps c1 c2 hp hc
  rw [type_of_mono hA h1, type_of_mono hA h2] at this
  exact Option.some.inj this

end Inox.Joined
