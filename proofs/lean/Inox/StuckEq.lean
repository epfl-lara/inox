/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedBack
import all Inox.Semantics

@[expose] public section


/-!
# Equalities that get stuck in encodings

`rel_value_eq_back` shows that where the encoded program finds values equal or distinct, with
some fuel, the input does with enough fuel. This module shows more, at the same fuel: where the
encoded program compares values that relate to those of the input without running out of fuel,
the input compares them the same way, getting stuck where the encoded program does
(`rel_value_eq_agree`). The operations of sets and maps compare their elements only by
`value_eq`, in the same order in both programs, so they agree in the same sense (`contains_back`,
`insert_back`, `map_get_back`, ...).
-/

namespace Inox.SetOps

open Inox.Semantics

/-- Where `P` compares values without running out of fuel, `Ps` compares those that relate to
them the same way, at the same fuel. -/
def EqBack (O : Oracle) (P Ps : Program) (fuel : Int) (R : Value → Value → Prop) : Prop :=
  ∀ x' x y' y, R x' x → R y' y → O.value_eq P fuel x' y' ≠ .OutOfFuel →
    O.value_eq Ps fuel x y = O.value_eq P fuel x' y'

/-- Where the result `r'` of `P` doesn't run out of fuel, the result `r` of `Ps` is the same, up
to `S` on the values that they give. -/
def Agree {α β : Type} (S : α → β → Prop) : Result α → Result β → Prop
  | .Ok a', r => ∃ a, r = .Ok a ∧ S a' a
  | .Stuck, r => r = .Stuck
  | .OutOfFuel, _ => True

section Agree
variable {α β : Type} {S : α → β → Prop} {r : Result β}

@[simp] theorem agree_ok {a' : α} : Agree S (.Ok a') r ↔ ∃ a, r = .Ok a ∧ S a' a := Iff.rfl
@[simp] theorem agree_stuck : Agree S (.Stuck : Result α) r ↔ r = .Stuck := Iff.rfl
@[simp] theorem agree_oof : Agree S (.OutOfFuel : Result α) r := trivial

theorem Agree.stuck {r' : Result α} (h : Agree S r' r) (e : r' = .Stuck) : r = .Stuck := by
  subst e; exact h

/-- Results that agree up to equality are equal where the first doesn't run out of fuel. -/
theorem agree_eq_iff {r' r : Result α} : Agree Eq r' r ↔ (r' ≠ .OutOfFuel → r = r') := by
  cases r' with
  | Ok a' => simp only [agree_ok, ne_eq, reduceCtorEq, not_false_eq_true, forall_const]; exact
      ⟨fun ⟨_, e, h⟩ => h ▸ e, fun e => ⟨a', e, rfl⟩⟩
  | Stuck => simp
  | OutOfFuel => simp
end Agree

variable {O : Oracle} (hO : O.Sound) {P Ps : Program} {fuel : Int} {R R' : Value → Value → Prop}

include hO in
/-- Comparisons that agree at some fuel agree, with `Ps`, at every larger fuel. -/
theorem EqBack.up (he : EqBack O P Ps fuel R) : EqUp O P Ps True fuel R :=
  fun x' x y' y r hx hy e =>
    ⟨fuel, fun _ => Int.le_refl _, fun f hf =>
      (Inox.Bridge.value_eq_mono_all hO hf _ _).ok
        (by rw [he x' x y' y hx hy (by rw [e]; exact nofun), e])⟩

omit hO in
theorem EqBack.agree (he : EqBack O P Ps fuel R) {x' x y' y : Value} (hx : R x' x) (hy : R y' y) :
    Agree Eq (O.value_eq P fuel x' y') (O.value_eq Ps fuel x y) :=
  agree_eq_iff.2 (he x' x y' y hx hy)

include hO

theorem contains_back (he : EqBack O P Ps fuel R) {v' v : Value} (hv : R v' v)
    {xs' xs : List Value} (h : Each R xs' xs) :
    O.set_contains P fuel xs' v' ≠ .OutOfFuel →
      O.set_contains Ps fuel xs v = O.set_contains P fuel xs' v' := by
  induction h with
  | nil => intro _; rw [hO.set_contains P, hO.set_contains Ps]
  | @cons x' x xs' xs hx _ ih =>
    intro hn
    rw [hO.set_contains P] at hn ⊢
    rw [hO.set_contains Ps]
    simp only [] at hn ⊢
    have a := he.agree hx hv
    cases e : O.value_eq P fuel x' v' with
    | Ok s =>
      rw [e] at a hn
      obtain ⟨_, e1, rfl⟩ := a
      rw [e1]
      simp only [] at hn ⊢
      by_cases hs : s = true
      · subst hs; simp only [dite_true]
      · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false] at hn ⊢
        exact ih hn
    | Stuck => rw [e] at a; rw [a]
    | OutOfFuel => rw [e] at hn; exact absurd rfl hn

theorem contains_agree (he : EqBack O P Ps fuel R) {v' v : Value} (hv : R v' v)
    {xs' xs : List Value} (h : Each R xs' xs) :
    Agree Eq (O.set_contains P fuel xs' v') (O.set_contains Ps fuel xs v) :=
  agree_eq_iff.2 (contains_back hO he hv h)

theorem subset_back (he : EqBack O P Ps fuel R) {ys' ys : List Value} (hy : Each R ys' ys)
    {xs' xs : List Value} (h : Each R xs' xs) :
    O.subset P fuel xs' ys' ≠ .OutOfFuel → O.subset Ps fuel xs ys = O.subset P fuel xs' ys' := by
  induction h with
  | nil => intro _; rw [hO.subset P, hO.subset Ps]
  | @cons x' x xs' xs hx _ ih =>
    intro hn
    rw [hO.subset P] at hn ⊢
    rw [hO.subset Ps]
    simp only [] at hn ⊢
    have a := contains_agree hO he hx hy
    cases e : O.set_contains P fuel ys' x' with
    | Ok s =>
      rw [e] at a hn
      obtain ⟨_, e1, rfl⟩ := a
      rw [e1]
      simp only [] at hn ⊢
      by_cases hs : s = true
      · subst hs; simp only [dite_true] at hn ⊢
        exact ih hn
      · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false]
    | Stuck => rw [e] at a; rw [a]
    | OutOfFuel => rw [e] at hn; exact absurd rfl hn

theorem subset_agree (he : EqBack O P Ps fuel R) {ys' ys : List Value} (hy : Each R ys' ys)
    {xs' xs : List Value} (h : Each R xs' xs) :
    Agree Eq (O.subset P fuel xs' ys') (O.subset Ps fuel xs ys) :=
  agree_eq_iff.2 (subset_back hO he hy h)

theorem insert_agree (he : EqBack O P Ps fuel R) (hc : SameClosure R) {v' v : Value}
    (hv : R v' v) {xs' xs : List Value} (h : Each R xs' xs) :
    Agree (Each R) (set_insert O P fuel xs' v') (set_insert O Ps fuel xs v) := by
  simp only [set_insert]
  rw [hc v' v hv]
  by_cases hn : contains_function v = true
  · simp only [hn, dite_true]
    exact ⟨_, rfl, .cons hv h⟩
  · rw [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, dite_false]
    have a := contains_agree hO he hv (h.without hc)
    cases e : O.set_contains P fuel (without_functions xs') v' with
    | Ok s =>
      rw [e] at a
      obtain ⟨_, e1, rfl⟩ := a
      rw [e1]
      by_cases hs : s = true
      · subst hs; simp only [dite_true]; exact ⟨_, rfl, h⟩
      · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false]; exact ⟨_, rfl, .cons hv h⟩
    | Stuck => rw [e] at a; rw [a]; rfl
    | OutOfFuel => trivial

theorem insert_back (he : EqBack O P Ps fuel R) (hc : SameClosure R) {v' v : Value}
    (hv : R v' v) {xs' xs : List Value} (h : Each R xs' xs) :
    set_insert O P fuel xs' v' = .Stuck → set_insert O Ps fuel xs v = .Stuck :=
  (insert_agree hO he hc hv h).stuck

theorem insert_all_agree (he : EqBack O P Ps fuel R) (hc : SameClosure R) {vs' vs : List Value}
    (hv : Each R vs' vs) : ∀ {xs' xs : List Value}, Each R xs' xs →
      Agree (Each R) (set_insert_all O P fuel xs' vs') (set_insert_all O Ps fuel xs vs) := by
  induction hv with
  | nil =>
    intro xs' xs h
    simp only [set_insert_all, agree_ok, Result.Ok.injEq, exists_eq_left']
    exact h
  | @cons v' v vs' vs hv _ ih =>
    intro xs' xs h
    simp only [set_insert_all]
    have a := insert_agree hO he hc hv h
    cases e : set_insert O P fuel xs' v' with
    | Ok zs' =>
      rw [e] at a
      obtain ⟨zs, e1, hz⟩ := a
      rw [e1]
      exact ih hz
    | Stuck => rw [e] at a; rw [a]; rfl
    | OutOfFuel => trivial

theorem insert_all_back (he : EqBack O P Ps fuel R) (hc : SameClosure R) {vs' vs : List Value}
    (hv : Each R vs' vs) {xs' xs : List Value} (h : Each R xs' xs) :
    set_insert_all O P fuel xs' vs' = .Stuck → set_insert_all O Ps fuel xs vs = .Stuck :=
  (insert_all_agree hO he hc hv h).stuck

theorem filter_agree (he : EqBack O P Ps fuel R) {ys' ys : List Value} (hy : Each R ys' ys)
    (keep : Bool) {xs' xs : List Value} (h : Each R xs' xs) :
    Agree (Each R) (set_filter O P fuel xs' ys' keep) (set_filter O Ps fuel xs ys keep) := by
  induction h with
  | nil => simp only [set_filter, agree_ok, Result.Ok.injEq, exists_eq_left']; exact .nil
  | @cons x' x xs' xs hx _ ih =>
    simp only [set_filter]
    have a := contains_agree hO he hx hy
    cases e : O.set_contains P fuel ys' x' with
    | Ok s =>
      rw [e] at a
      obtain ⟨_, e1, rfl⟩ := a
      rw [e1]
      simp only []
      cases e2 : set_filter O P fuel xs' ys' keep with
      | Ok zs' =>
        rw [e2] at ih
        obtain ⟨zs, e3, hz⟩ := ih
        rw [e3]
        by_cases hk : s = keep
        · simp only [hk, dite_true]; exact ⟨_, rfl, .cons hx hz⟩
        · simp only [hk, dite_false]; exact ⟨_, rfl, hz⟩
      | Stuck => rw [e2] at ih; rw [ih]; rfl
      | OutOfFuel => trivial
    | Stuck => rw [e] at a; rw [a]; rfl
    | OutOfFuel => trivial

theorem filter_back (he : EqBack O P Ps fuel R) {ys' ys : List Value} (hy : Each R ys' ys)
    (keep : Bool) {xs' xs : List Value} (h : Each R xs' xs) :
    set_filter O P fuel xs' ys' keep = .Stuck → set_filter O Ps fuel xs ys keep = .Stuck :=
  (filter_agree hO he hy keep h).stuck

/-- Sets whose elements relate are equal in `Ps` as they are in `P`, where `P` doesn't run out of
fuel comparing them. -/
theorem set_eq_back (he : EqBack O P Ps fuel R) {xs' xs ys' ys : List Value} (hx : Each R xs' xs)
    (hy : Each R ys' ys) (t' t u' u : Ty) :
    O.value_eq P fuel (.SetV t' xs') (.SetV u' ys') ≠ .OutOfFuel →
      O.value_eq Ps fuel (.SetV t xs) (.SetV u ys) =
        O.value_eq P fuel (.SetV t' xs') (.SetV u' ys') := by
  intro hn
  rw [hO.value_eq P] at hn ⊢
  rw [hO.value_eq Ps]
  simp only [] at hn ⊢
  have a := subset_agree hO he hy hx
  cases e : O.subset P fuel xs' ys' with
  | Ok s =>
    rw [e] at a hn
    obtain ⟨_, e1, rfl⟩ := a
    rw [e1]
    simp only [] at hn ⊢
    by_cases hs : s = true
    · subst hs; simp only [dite_true] at hn ⊢
      exact subset_back hO he hx hy hn
    · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false]
  | Stuck => rw [e] at a; rw [a]
  | OutOfFuel => rw [e] at hn; exact absurd rfl hn

theorem map_get_agree (he : EqBack O P Ps fuel R) {k' k d' d : Value} (hk : R k' k) (hd : R' d' d)
    {xs' xs : List MapEntry} (h : Each (EntryRel R R') xs' xs) :
    Agree R' (O.map_get P fuel xs' k' d') (O.map_get Ps fuel xs k d) := by
  induction h with
  | nil =>
    rw [hO.map_get P, hO.map_get Ps]
    exact ⟨_, rfl, hd⟩
  | @cons e' e xs' xs hx _ ih =>
    cases e' with
    | MapEntry x' w' =>
    cases e with
    | MapEntry x w =>
    rw [hO.map_get P, hO.map_get Ps]
    simp only []
    have a := he.agree hx.1 hk
    cases e : O.value_eq P fuel x' k' with
    | Ok s =>
      rw [e] at a
      obtain ⟨_, e1, rfl⟩ := a
      rw [e1]
      by_cases hs : s = true
      · subst hs; simp only [dite_true]; exact ⟨_, rfl, hx.2⟩
      · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false]; exact ih
    | Stuck => rw [e] at a; rw [a]; rfl
    | OutOfFuel => trivial

theorem map_get_back (he : EqBack O P Ps fuel R) {k' k d' d : Value} (hk : R k' k) (hd : R' d' d)
    {xs' xs : List MapEntry} (h : Each (EntryRel R R') xs' xs) :
    O.map_get P fuel xs' k' d' = .Stuck → O.map_get Ps fuel xs k d = .Stuck :=
  (map_get_agree hO he hk hd h).stuck

omit hO in
theorem map_remove_agree (he : EqBack O P Ps fuel R) {k' k : Value} (hk : R k' k)
    {xs' xs : List MapEntry} (h : Each (EntryRel R R') xs' xs) :
    Agree (Each (EntryRel R R')) (map_remove O P fuel xs' k') (map_remove O Ps fuel xs k) := by
  induction h with
  | nil => simp only [map_remove, agree_ok, Result.Ok.injEq, exists_eq_left']; exact .nil
  | @cons e' e xs' xs hx hxs ih =>
    cases e' with
    | MapEntry x' w' =>
    cases e with
    | MapEntry x w =>
    simp only [map_remove]
    have a := he.agree hx.1 hk
    cases e : O.value_eq P fuel x' k' with
    | Ok s =>
      rw [e] at a
      obtain ⟨_, e1, rfl⟩ := a
      rw [e1]
      by_cases hs : s = true
      · subst hs; simp only [dite_true]; exact ih
      · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false]
        cases e2 : map_remove O P fuel xs' k' with
        | Ok zs' =>
          rw [e2] at ih
          obtain ⟨zs, e3, hz⟩ := ih
          rw [e3]
          simp only [agree_ok, Result.Ok.injEq, exists_eq_left']
          exact .cons hx hz
        | Stuck => rw [e2] at ih; rw [ih]; rfl
        | OutOfFuel => trivial
    | Stuck => rw [e] at a; rw [a]; rfl
    | OutOfFuel => trivial

omit hO in
theorem map_put_agree (he : EqBack O P Ps fuel R) {k' k w' w : Value} (hk : R k' k) (hw : R' w' w)
    {xs' xs : List MapEntry} (h : Each (EntryRel R R') xs' xs) :
    Agree (Each (EntryRel R R')) (map_put O P fuel xs' k' w') (map_put O Ps fuel xs k w) := by
  simp only [map_put]
  have a := map_remove_agree he hk h
  cases e : map_remove O P fuel xs' k' with
  | Ok zs' =>
    rw [e] at a
    obtain ⟨zs, e1, hz⟩ := a
    rw [e1]
    simp only [agree_ok, Result.Ok.injEq, exists_eq_left']
    exact .cons (x := .MapEntry k' w') (x' := .MapEntry k w) ⟨hk, hw⟩ hz
  | Stuck => rw [e] at a; rw [a]; rfl
  | OutOfFuel => trivial

omit hO in
theorem map_put_back (he : EqBack O P Ps fuel R) {k' k w' w : Value} (hk : R k' k) (hw : R' w' w)
    {xs' xs : List MapEntry} (h : Each (EntryRel R R') xs' xs) :
    map_put O P fuel xs' k' w' = .Stuck → map_put O Ps fuel xs k w = .Stuck :=
  (map_put_agree he hk hw h).stuck

omit hO in
theorem putAll_agree (he : EqBack O P Ps fuel R) {ks' ks : List Value} (hk : Each R ks' ks) :
    ∀ {ws' ws : List Value}, Each R' ws' ws → ∀ {xs' xs : List MapEntry},
      Each (EntryRel R R') xs' xs →
      Agree (Each (EntryRel R R')) (putAll O P fuel xs' ks' ws') (putAll O Ps fuel xs ks ws) := by
  induction hk with
  | nil =>
    intro ws' ws _ xs' xs h
    simp only [putAll, agree_ok, Result.Ok.injEq, exists_eq_left']
    exact h
  | @cons k' k ks' ks hx _ ih =>
    intro ws' ws hw xs' xs h
    cases hw with
    | nil =>
      simp only [putAll, agree_ok, Result.Ok.injEq, exists_eq_left']
      exact h
    | @cons w' w ws' ws hw1 hw2 =>
      simp only [putAll]
      have a := map_put_agree he hx hw1 h
      cases e : map_put O P fuel xs' k' w' with
      | Ok zs' =>
        rw [e] at a
        obtain ⟨zs, e1, hz⟩ := a
        rw [e1]
        exact ih hw2 hz
      | Stuck => rw [e] at a; rw [a]; rfl
      | OutOfFuel => trivial

theorem map_without_agree (he : EqBack O P Ps fuel R) {ks' ks : List Value} (hk : Each R ks' ks)
    {xs' xs : List MapEntry} (h : Each (EntryRel R R') xs' xs) :
    Agree (Each (EntryRel R R')) (map_without O P fuel xs' ks') (map_without O Ps fuel xs ks) := by
  induction h with
  | nil => simp only [map_without, agree_ok, Result.Ok.injEq, exists_eq_left']; exact .nil
  | @cons e' e xs' xs hx hxs ih =>
    cases e' with
    | MapEntry x' w' =>
    cases e with
    | MapEntry x w =>
    simp only [map_without]
    have a := contains_agree hO he hx.1 hk
    cases e : O.set_contains P fuel ks' x' with
    | Ok s =>
      rw [e] at a
      obtain ⟨_, e1, rfl⟩ := a
      rw [e1]
      simp only []
      cases e2 : map_without O P fuel xs' ks' with
      | Ok zs' =>
        rw [e2] at ih
        obtain ⟨zs, e3, hz⟩ := ih
        rw [e3]
        by_cases hs : s = true
        · subst hs; simp only [dite_true]; exact ⟨_, rfl, hz⟩
        · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false]; exact ⟨_, rfl, .cons hx hz⟩
      | Stuck => rw [e2] at ih; rw [ih]; rfl
      | OutOfFuel => trivial
    | Stuck => rw [e] at a; rw [a]; rfl
    | OutOfFuel => trivial

theorem map_take_agree (he : EqBack O P Ps fuel R) {d' d : Value} (hd : R' d' d)
    {xs' xs : List MapEntry} (h : Each (EntryRel R R') xs' xs) {ks' ks : List Value}
    (hk : Each R ks' ks) : ∀ {acc' acc : List MapEntry}, Each (EntryRel R R') acc' acc →
      Agree (Each (EntryRel R R')) (map_take O P fuel acc' ks' xs' d')
        (map_take O Ps fuel acc ks xs d) := by
  induction hk with
  | nil =>
    intro acc' acc ha
    simp only [map_take, agree_ok, Result.Ok.injEq, exists_eq_left']
    exact ha
  | @cons k' k ks' ks hk _ ih =>
    intro acc' acc ha
    simp only [map_take]
    have a := map_get_agree hO he hk hd h
    cases e : O.map_get P fuel xs' k' d' with
    | Ok w' =>
      rw [e] at a
      obtain ⟨w, e1, hw⟩ := a
      rw [e1]
      simp only []
      have a2 := map_put_agree he hk hw ha
      cases e2 : map_put O P fuel acc' k' w' with
      | Ok zs' =>
        rw [e2] at a2
        obtain ⟨zs, e3, hz⟩ := a2
        rw [e3]
        exact ih hz
      | Stuck => rw [e2] at a2; rw [a2]; rfl
      | OutOfFuel => trivial
    | Stuck => rw [e] at a; rw [a]; rfl
    | OutOfFuel => trivial

theorem same_entries_back (he : EqBack O P Ps fuel R) (he' : EqBack O P Ps fuel R')
    {d' d u' u : Value} (hd : R' d' d) (hu : R' u' u) {xs' xs ys' ys : List MapEntry}
    (hx : Each (EntryRel R R') xs' xs) (hy : Each (EntryRel R R') ys' ys)
    {ks' ks : List MapEntry} (hk : Each (EntryRel R R') ks' ks) :
    O.same_entries P fuel ks' xs' d' ys' u' ≠ .OutOfFuel →
      O.same_entries Ps fuel ks xs d ys u = O.same_entries P fuel ks' xs' d' ys' u' := by
  induction hk with
  | nil => intro _; rw [hO.same_entries P, hO.same_entries Ps]
  | @cons e' e ks' ks hk _ ih =>
    cases e' with
    | MapEntry k' v' =>
    cases e with
    | MapEntry k v =>
    intro hn
    rw [hO.same_entries P] at hn ⊢
    rw [hO.same_entries Ps]
    simp only [] at hn ⊢
    have a1 := map_get_agree hO he hk.1 hd hx
    cases e1 : O.map_get P fuel xs' k' d' with
    | Ok a' =>
      rw [e1] at a1 hn
      obtain ⟨a, f1, ha⟩ := a1
      rw [f1]
      simp only [] at hn ⊢
      have a2 := map_get_agree hO he hk.1 hu hy
      cases e2 : O.map_get P fuel ys' k' u' with
      | Ok b' =>
        rw [e2] at a2 hn
        obtain ⟨b, f2, hb⟩ := a2
        rw [f2]
        simp only [] at hn ⊢
        have a3 := he'.agree ha hb
        cases e3 : O.value_eq P fuel a' b' with
        | Ok s =>
          rw [e3] at a3 hn
          obtain ⟨_, f3, rfl⟩ := a3
          rw [f3]
          simp only [] at hn ⊢
          cases e4 : O.same_entries P fuel ks' xs' d' ys' u' with
          | Ok o =>
            rw [ih (by rw [e4]; exact nofun), e4]
          | Stuck => rw [ih (by rw [e4]; exact nofun), e4]
          | OutOfFuel => rw [e4] at hn; exact absurd rfl hn
        | Stuck => rw [e3] at a3; rw [a3]
        | OutOfFuel => rw [e3] at hn; exact absurd rfl hn
      | Stuck => rw [e2] at a2; rw [a2]
      | OutOfFuel => rw [e2] at hn; exact absurd rfl hn
    | Stuck => rw [e1] at a1; rw [a1]
    | OutOfFuel => rw [e1] at hn; exact absurd rfl hn

/-- The programs count the classes of keys that relate alike, where `P` doesn't run out of fuel
comparing them. -/
theorem distinct_keys_back (he : EqBack O P Ps fuel R) {es' es : List MapEntry}
    (h : Each (EntryRel R R') es' es) : ∀ {acc' acc : List Value}, Each R acc' acc →
    distinct_keys O P fuel acc' es' ≠ .OutOfFuel →
      distinct_keys O Ps fuel acc es = distinct_keys O P fuel acc' es' := by
  induction h with
  | nil => intro acc' acc _ _; rw [distinct_keys, distinct_keys]
  | @cons e' e es' es hy _ ih =>
    cases e' with
    | MapEntry k' v' =>
    cases e with
    | MapEntry k v =>
    intro acc' acc hacc hn
    rw [distinct_keys] at hn ⊢
    rw [distinct_keys]
    have a1 := contains_back hO he hy.1 hacc
    cases e1 : O.set_contains P fuel acc' k' with
    | Ok c =>
      rw [e1] at a1 hn
      rw [a1 nofun]
      cases c with
      | true => simpa using ih hacc (by simpa using hn)
      | false =>
        simp only [Bool.false_eq_true, dite_false] at hn ⊢
        rw [ih (.cons hy.1 hacc) (fun e => by rw [e] at hn; exact hn rfl)]
    | Stuck => rw [e1] at a1; rw [a1 nofun]
    | OutOfFuel => rw [e1] at hn; exact absurd rfl hn

/-- Where the programs count the key types alike, the keys of maps that relate cover them in `Ps` as
they do in `P`, where `P` doesn't run out of fuel. -/
theorem keys_cover_back (he : EqBack O P Ps fuel R) {t t' : Ty} (hs : sameCount Ps P t t')
    {xs' xs ys' ys : List MapEntry} (hx : Each (EntryRel R R') xs' xs)
    (hy : Each (EntryRel R R') ys' ys) (hn : keys_cover O P fuel t' xs' ys' ≠ .OutOfFuel) :
    keys_cover O Ps fuel t xs ys = keys_cover O P fuel t' xs' ys' := by
  cases Ps with
  | Program fs cs ss is fe ft =>
  cases P with
  | Program fs' cs' ss' is' fe' ft' =>
  simp only [sameCount] at hs
  simp only [keys_cover] at hn ⊢
  simp only [← hs] at hn ⊢
  split
  · rfl
  · next n e =>
    rw [e] at hn
    simp only [] at hn
    rw [distinct_keys_back hO he (hx.append hy) .nil (fun e => by rw [e] at hn; exact hn rfl)]

/-- Maps whose keys and values relate are equal in `Ps` as they are in `P`, where `P` doesn't run
out of fuel comparing them
and the programs count the types of their keys alike. -/
theorem map_eq_back (he : EqBack O P Ps fuel R) (he' : EqBack O P Ps fuel R')
    {d' d u' u : Value} (hd : R' d' d) (hu : R' u' u) {xs' xs ys' ys : List MapEntry}
    (hx : Each (EntryRel R R') xs' xs) (hy : Each (EntryRel R R') ys' ys)
    (t' t1' t t1 s' s1' s s1 : Ty) (hs : sameCount Ps P t t') :
    O.value_eq P fuel (.MapV t' t1' xs' d') (.MapV s' s1' ys' u') ≠ .OutOfFuel →
      O.value_eq Ps fuel (.MapV t t1 xs d) (.MapV s s1 ys u) =
        O.value_eq P fuel (.MapV t' t1' xs' d') (.MapV s' s1' ys' u') := by
  intro hn
  rw [hO.value_eq P] at hn ⊢
  rw [hO.value_eq Ps]
  simp only [] at hn ⊢
  have a1 := he'.agree hd hu
  cases e1 : O.value_eq P fuel d' u' with
  | Ok c =>
    rw [e1] at a1 hn
    obtain ⟨_, f1, rfl⟩ := a1
    rw [f1]
    simp only [] at hn ⊢
    by_cases hc : c = true
    · subst hc; simp only [dite_true] at hn ⊢
      have a2 := agree_eq_iff.2 (same_entries_back hO he he' hd hu hx hy hx)
      cases e2 : O.same_entries P fuel xs' xs' d' ys' u' with
      | Ok l =>
        rw [e2] at a2 hn
        obtain ⟨_, f2, rfl⟩ := a2
        rw [f2]
        simp only [] at hn ⊢
        by_cases hl : l = true
        · subst hl; simp only [dite_true] at hn ⊢
          exact same_entries_back hO he he' hd hu hx hy hy hn
        · rw [Bool.not_eq_true] at hl; subst hl; simp only [Bool.false_eq_true, dite_false]
      | Stuck => rw [e2] at a2; rw [a2]
      | OutOfFuel => rw [e2] at hn; exact absurd rfl hn
    · rw [Bool.not_eq_true] at hc; subst hc; simp only [Bool.false_eq_true, dite_false] at hn ⊢
      have a0 := keys_cover_back hO he hs hx hy
      cases e0 : keys_cover O P fuel t' xs' ys' with
      | Ok a =>
        rw [e0] at a0 hn
        rw [a0 nofun]
        simp only [] at hn ⊢
        by_cases ha : a = true
        · subst ha; simp only [dite_true] at hn ⊢
          have a2 := agree_eq_iff.2 (same_entries_back hO he he' hd hu hx hy hx)
          cases e2 : O.same_entries P fuel xs' xs' d' ys' u' with
          | Ok l =>
            rw [e2] at a2 hn
            obtain ⟨_, f2, rfl⟩ := a2
            rw [f2]
            simp only [] at hn ⊢
            by_cases hl : l = true
            · subst hl; simp only [dite_true] at hn ⊢
              exact same_entries_back hO he he' hd hu hx hy hy hn
            · rw [Bool.not_eq_true] at hl; subst hl; simp only [Bool.false_eq_true, dite_false]
          | Stuck => rw [e2] at a2; rw [a2]
          | OutOfFuel => rw [e2] at hn; exact absurd rfl hn
        · rw [Bool.not_eq_true] at ha; subst ha; simp only [Bool.false_eq_true, dite_false]
      | Stuck => rw [e0] at a0; rw [a0 nofun]
      | OutOfFuel => rw [e0] at hn; exact absurd rfl hn
  | Stuck => rw [e1] at a1; rw [a1]
  | OutOfFuel => rw [e1] at hn; exact absurd rfl hn

end Inox.SetOps

namespace Inox.Encoded

open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {eq b1 b2 : Id}

/-- A comparison of the encoded program that doesn't run out of fuel is one that gives what it
gives with any larger fuel. -/
theorem value_eq_settled {Q : Program} (hO : O.Sound) {fuel m : Int} (hm : fuel ≤ m) {a b : Value}
    (hn : O.value_eq Q fuel a b ≠ .OutOfFuel) : O.value_eq Q fuel a b = O.value_eq Q m a b := by
  rcases Inox.Bridge.value_eq_mono_all hO hm a b with h | h
  · exact absurd h hn
  · exact h.symm

/-- Where the encoded program compares values that relate to those of the input without running
out of fuel, the input compares them the same way, at the same fuel: equal, distinct, or stuck. -/
theorem rel_value_eq_agree_size (hB : EqBase O Ps P N R E T0 S eq b1 b2)
    (h0 : ∀ s, S.eqs s = none) {fuel : Int} : ∀ (n : Nat) {k : Kind},
      EqBack O P Ps fuel fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k a' a b' b ⟨h, ha⟩ ⟨hb, hbn⟩ hn
  cases h with
  | closure | const =>
    rw [hB.sound.value_eq Ps, hB.sound.value_eq P]
  | prop =>
    rw [hB.sound.value_eq Ps, hB.sound.value_eq P]
  | prim c v hv =>
    cases hb with
    | prim _ _ hw =>
      rw [hB.sound.value_eq Ps, hB.sound.value_eq P]
      cases a' <;> cases c <;> simp_all [Inox.Prim.PrimC.has]
  | @set k t t' xs xs' hl hx _ =>
    obtain ⟨u, u', ys, ys', rfl, rfl, hy, _⟩ := rel_set_inv hb
    simp only [Value.SetV.sizeOf_spec] at ha hbn
    have small : ∀ {zs zs' : List Value}, sizeOf zs < n →
        Each (Rel O P N R E T0 S k) zs zs' →
        Each (fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.symm (R := fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n)
        (each_iff.2 ⟨h1, fun x x' hm => ⟨h2 x x' hm, by
          have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1; omega⟩⟩)
    exact set_eq_back hB.sound ih
      (small (by omega) (each_iff.2 ⟨hl, hx⟩)) (small (by omega) hy) _ _ _ _ hn
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hks hws hd hkt _ =>
    obtain ⟨u, u', w, w', ys, ys', e, e', rfl, rfl, hy, he', _⟩ := rel_map_inv hb
    simp only [Value.MapV.sizeOf_spec] at ha hbn
    have hx : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs' :=
      each_iff.2 ⟨hl, fun
        | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩
    have small : ∀ {zs zs' : List MapEntry}, sizeOf zs < n →
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' →
        Each (EntryRel (fun v' v => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
          (fun v' v => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.imp (fun _ _ h => h.symm) (Each.symm (R := EntryRel
        (fun v v' => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
        (fun v v' => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) (each_iff.2 ⟨h1, fun
          | .MapEntry k w, .MapEntry k' w', hm => by
            have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨⟨(h2 _ _ hm).1, by omega⟩, (h2 _ _ hm).2, by omega⟩⟩))
    exact map_eq_back hB.sound ih ih ⟨hd, by omega⟩ ⟨he', by omega⟩
      (small (by omega) hx) (small (by omega) hy) _ _ _ _ _ _ _ _
      (hB.counts kt kt' hkt.1) hn
  | elem i v v' hv =>
    cases hb with
    | elem _ _ _ hw =>
      cases hfo : S.foElem i
      · rcases passed_cases (hB.passed i hfo _ _ hv) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
        rcases passed_cases (hB.passed i hfo _ _ hw) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
        simp only [hB.sound.value_eq Ps, hB.sound.value_eq P]
      obtain ⟨m, hm⟩ := (hB.key i hfo).eq _ _ _ _ hv hw
      rw [value_eq_settled hB.sound (Int.le_max_left fuel m) hn,
        hm _ (Int.le_max_right fuel m), hB.keyT h0 i hfo _ _ _ ⟨_, hv⟩ ⟨_, hw⟩]
  | other a n =>
    cases hb
    simp only [hB.sound.value_eq Ps, hB.sound.value_eq P]
  | int n =>
    cases hb
    simp only [hB.sound.value_eq Ps, hB.sound.value_eq P]
  | bool n =>
    cases hb
    simp only [hB.sound.value_eq Ps, hB.sound.value_eq P]
  | bag i t xs c args hxs henc hc _ _ hfo =>
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 =>
      obtain ⟨_, m, hm⟩ := enc_equal (A := asmC noGraph O P) hB.sound hB.names hB.bags hB.equals
        hB.h12 (hB.keyS i hfo) (hB.key i hfo) (tps := [encTy N (T0 i)]) hxs hys henc henc2
      rw [value_eq_settled hB.sound (Int.le_max_left fuel m) hn, hB.sound.value_eq P]
      simp only [sort_equality_bag hB.wrap,
        Inox.FMono.fcall_sound (hm _ (Int.le_max_right fuel m))]
      exact bag_value_eq hB.sound (hB.keyS i hfo) (hB.keyT h0 i hfo) hxs hys _ _
  | tupleNil =>
    cases hb
    simp only [hB.sound.value_eq Ps, hB.sound.value_eq P, hB.sound.values_eq Ps,
      hB.sound.values_eq P]
  | @tupleCons k ks v v' vs vs' h hr =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at ha
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hbn
      rw [hB.sound.value_eq P] at hn ⊢
      rw [hB.sound.value_eq Ps]
      simp only [] at hn ⊢
      rw [hB.sound.values_eq P] at hn ⊢
      rw [hB.sound.values_eq Ps]
      simp only [] at hn ⊢
      have a1 := EqBack.agree (ih (k := k)) ⟨h, by omega⟩ ⟨h2, by omega⟩
      cases e1 : O.value_eq P fuel v' w' with
      | Ok s =>
        rw [e1] at a1 hn
        obtain ⟨_, f1, rfl⟩ := a1
        rw [f1]
        simp only [] at hn ⊢
        by_cases hs : s = true
        · subst hs; simp only [dite_true] at hn ⊢
          have e2 := ih (k := .tuple ks) _ _ _ _
            ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            (by rw [hB.sound.value_eq P]; exact hn)
          rw [hB.sound.value_eq P, hB.sound.value_eq Ps] at e2
          exact e2
        · rw [Bool.not_eq_true] at hs; subst hs; simp only [Bool.false_eq_true, dite_false]
      | Stuck => rw [e1] at a1; rw [a1]
      | OutOfFuel => rw [e1] at hn; exact absurd rfl hn
  | @adt c s fs tps tps' vs vs' h hr _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @adt d _ fs2 tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq P] at hn ⊢
      rw [hB.sound.value_eq Ps]
      simp only [(sort_equality_ctorQ (hB.ctor _ _ _ h)).trans (h0 s),
        (sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans (h0 s)] at hn ⊢
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at hn ⊢
        have e := ih (k := .tuple (fs.map Prod.snd)) _ _ _ _
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq P]; exact hn)
        rw [hB.sound.value_eq P, hB.sound.value_eq Ps] at e
        exact e
      · simp only [hcd, dite_false]
  | @app c s fs ks tps tps' vs vs' h hr _ _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @app d _ fs2 _ tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq P] at hn ⊢
      rw [hB.sound.value_eq Ps]
      simp only [sort_equality_ctor (hB.pctor _ _ _ h), sort_equality_ctor (hB.pctorS _ _ _ h)]
        at hn ⊢
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at hn ⊢
        have e := ih (k := .tuple ((substFields ks fs).map Prod.snd)) _ _ _ _
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq P]; exact hn)
        rw [hB.sound.value_eq P, hB.sound.value_eq Ps] at e
        exact e
      · simp only [hcd, dite_false]

/-- `rel_value_eq_agree_size`, for values of any size. -/
theorem rel_value_eq_agree (hB : EqBase O Ps P N R E T0 S eq b1 b2) (h0 : ∀ s, S.eqs s = none)
    {k : Kind} {fuel : Int} : EqBack O P Ps fuel fun v' v => Rel O P N R E T0 S k v v' :=
  fun a' a b' b ha hb hn => rel_value_eq_agree_size hB h0 (max (sizeOf a) (sizeOf b) + 1)
    a' a b' b ⟨ha, by omega⟩ ⟨hb, by omega⟩ hn

end Inox.Encoded
