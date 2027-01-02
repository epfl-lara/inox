/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.Binders
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder

@[expose] public section

/-!
# Values without repeated elements

A value of a type of the bridge (`HasV`) may list an element of a set, or a key of a map, more than
once, as the semantics keeps sets and maps as lists. Its SMT value is the same as that of the value
that lists each once, at every depth (`NodupV`): `nodupTwin` gives that value, for every type of the
bridge. The first entry of a key is kept, which is the one that the SMT value of a map reads
(`lookupE`). A closure is kept as it is: `NodupV` asks nothing of its captured values.
-/

namespace Inox.Bridge

open Eo SmtEval Smtm Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Nub

open Classical

/-- The elements of `ys` whose image by `f` no element before them has. -/
noncomputable def nubOn {α β : Type} (f : α → β) : List α → List α
  | [] => []
  | y :: ys => y :: (nubOn f ys).filter fun z => decide (f z ≠ f y)

theorem nubOn_sublist {α β : Type} (f : α → β) : ∀ ys : List α, (nubOn f ys).Sublist ys
  | [] => List.Sublist.slnil
  | y :: ys => ((List.filter_sublist).trans (nubOn_sublist f ys)).cons_cons y

theorem nubOn_nodup {α β : Type} (f : α → β) : ∀ ys : List α, ((nubOn f ys).map f).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [nubOn, List.map_cons, List.nodup_cons]
    refine ⟨?_, (nubOn_nodup f ys).sublist (List.Sublist.map f List.filter_sublist)⟩
    intro hm
    obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
    have := (List.mem_filter.mp hz).2
    simp [hzy] at this

theorem mem_map_nubOn {α β : Type} (f : α → β) : ∀ (ys : List α) (b : β),
    b ∈ (nubOn f ys).map f ↔ b ∈ ys.map f
  | [], _ => Iff.rfl
  | y :: ys, b => by
    simp only [nubOn, List.map_cons, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact .inl h
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
        exact .inr ((mem_map_nubOn f ys (f z)).mp (List.mem_map_of_mem (List.mem_filter.mp hz).1))
    · rintro (h | h)
      · exact .inl h
      · by_cases hb : b = f y
        · exact .inl hb
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((mem_map_nubOn f ys b).mpr h)
          exact .inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hz, by simp [hb]⟩))

theorem tw_lookupE_filterOn {α : Type} (k : α → SmtValue) (g : α → SmtValue) (d x : SmtValue) (p : α → Bool)
    (hp : ∀ z, p z = false → k z ≠ x) :
    ∀ l : List α, lookupE d x ((l.filter p).map fun z => (k z, g z)) = lookupE d x (l.map fun z => (k z, g z))
  | [] => rfl
  | z :: l => by
    have ih := tw_lookupE_filterOn k g d x p hp l
    cases hz : p z
    · have hne := hp z hz
      simp only [List.filter_cons, hz, List.map_cons, lookupE, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [List.filter_cons, hz, List.map_cons, lookupE, ↓reduceIte]
      split
      · rfl
      · exact ih

/-- The first entry of each key is kept, so that the value of each key is the same. -/
theorem lookupE_nubOn {α : Type} (k : α → SmtValue) (g : α → SmtValue) (d x : SmtValue) :
    ∀ l : List α, lookupE d x ((nubOn k l).map fun z => (k z, g z)) = lookupE d x (l.map fun z => (k z, g z))
  | [] => rfl
  | z :: l => by
    simp only [nubOn, List.map_cons, lookupE]
    by_cases hx : k z = x
    · simp [hx]
    · simp only [hx]
      rw [tw_lookupE_filterOn k g d x _ (fun w hw => by
        simp only [decide_eq_false_iff_not, not_not] at hw
        rw [hw]; exact hx) (nubOn k l)]
      exact lookupE_nubOn k g d x l

end Nub

theorem tw_forall₂_left_all {α β : Type} {P : α → β → Prop} {Q : α → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → (∀ a b, b ∈ ys → P a b → Q a) → ∀ a ∈ xs, Q a
  | [], [], .nil, _ => fun _ h => nomatch h
  | _ :: _, _ :: _, .cons h hs, hq => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hq _ _ List.mem_cons_self h
    · exact tw_forall₂_left_all hs (fun a b hb => hq a b (List.mem_cons_of_mem _ hb)) a ha

theorem tw_exists_left_of_forall₂ {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → ∀ {b}, b ∈ ys → ∃ a ∈ xs, P a b
  | [], [], .nil, _, h => nomatch h
  | _ :: _, _ :: _, .cons h hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hab⟩ := tw_exists_left_of_forall₂ hs hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem tw_nodupEs_of {D : List Data} : ∀ {es : List MapEntry},
    (∀ e ∈ es, NodupV D (entKey e) ∧ NodupV D (entVal e)) → NodupEs D es
  | [], _ => trivial
  | .MapEntry k v :: es, h => by
    have h0 := h _ List.mem_cons_self
    simp only [entKey, entVal] at h0
    exact ⟨h0.1, h0.2, tw_nodupEs_of fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem tw_map_eq_of_forall₂ {α β : Type} {P : α → α → Prop} {f : α → β} :
    ∀ {xs ys : List α}, List.Forall₂ P xs ys → (∀ a b, P a b → f b = f a) → ys.map f = xs.map f
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons h hs, hf => by
    rw [List.map_cons, List.map_cons, hf _ _ h, tw_map_eq_of_forall₂ hs hf]

/-- A value for each of a list, related to it by `P`. -/
theorem tw_forall₂_of_exists {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, P x y) → ∃ ys, List.Forall₂ P xs ys
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys⟩ := tw_forall₂_of_exists (xs := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, .cons hy hys⟩

theorem tw_trVl_congr {D : List Data} : ∀ {vs ws : List Value},
    List.Forall₂ (fun v w => trV D w = trV D v) vs ws → trVl D ws = trVl D vs
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by rw [trVl, trVl, h, tw_trVl_congr hs]

theorem tw_trVs_congr {D : List Data} : ∀ {vs ws : List Value} (f : SmtValue),
    List.Forall₂ (fun v w => trV D w = trV D v) vs ws → trVs D f ws = trVs D f vs
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, f, .cons h hs => by rw [trVs, trVs, h, tw_trVs_congr _ hs]

/-- What a twin of `v` at `T` is: of the same SMT value, of `T`, without repeated elements. -/
def Twin (D : List Data) (T : Ty) (v w : Value) : Prop := trV D w = trV D v ∧ HasV D w T ∧ NodupV D w

theorem tw_twins_of {D : List Data} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (fun v T => ∃ w, Twin D T v w) vs Ts) :
    ∃ ws, List.Forall₂ (fun v w => trV D w = trV D v) vs ws ∧ List.Forall₂ (HasV D) ws Ts ∧ NodupVs D ws := by
  induction h with
  | nil => exact ⟨[], .nil, .nil, trivial⟩
  | cons h _ ih =>
    obtain ⟨w, hw1, hw2, hw3⟩ := h
    obtain ⟨ws, h1, h2, h3⟩ := ih
    exact ⟨w :: ws, .cons hw1 h1, .cons hw2 h2, ⟨hw3, h3⟩⟩

theorem tw_nodupVs_sublist {D : List Data} {xs ys : List Value} (hs : xs.Sublist ys) (h : NodupVs D ys) :
    NodupVs D xs :=
  nodupVs_iff.mpr fun x hx => nodupVs_iff.mp h x (hs.subset hx)

theorem nodupTwin_k {D : List Data} (hD : DataOk D) :
    ∀ (k : Nat) (v : Value) (T : Ty), sizeOf v < k → HasV D v T → ∃ w, Twin D T v w
  | 0, _, _, h, _ => by omega
  | k + 1, v, T, hk, h => by
    rcases fragTy_cases (hasV_fragTy h) with
      rfl | rfl | rfl | ⟨s, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · exact ⟨v, rfl, h, by cases v <;> first | no_hasV h | simp [NodupV]⟩
    · exact ⟨v, rfl, h, by cases v <;> first | no_hasV h | simp [NodupV]⟩
    · exact ⟨v, rfl, h, by cases v <;> first | no_hasV h | simp [NodupV]⟩
    · exact ⟨v, rfl, h, by cases v <;> first | no_hasV h | simp [NodupV]⟩
    · exact ⟨v, rfl, h, by cases v <;> first | no_hasV h | simp [NodupV]⟩
    · obtain ⟨c, vs, d', i, fs, rfl, hc, hs, hvs⟩ := hasV_data h
      obtain ⟨ws, h1, h2, h3⟩ := tw_twins_of (forall₂_imp_mem hvs fun a ha b hab => nodupTwin_k hD k a b (by
        have := List.sizeOf_lt_of_mem ha
        simp only [Value.ADTV.sizeOf_spec] at hk
        omega) hab)
      refine ⟨.ADTV c [] ws, ?_, ?_, by simpa only [NodupV] using h3⟩
      · simp only [trV, tw_trVs_congr _ h1]
      · simp only [HasV]
        exact ⟨trivial, d', i, fs, hc, hs, hasVs_iff.mpr h2⟩
    · obtain ⟨B', xs, rfl, hB, -, hxs⟩ := hasV_set h
      have hE : SetEl D A := by simp only [HasV] at h; exact h.2.1.2
      obtain ⟨ys, h1, h2, h3⟩ := tw_twins_of (Ts := xs.map fun _ => A)
        (by
          rw [List.forall₂_map_right_iff]
          refine List.forall₂_same.mpr fun x hx => nodupTwin_k hD k x A (by
            have := List.sizeOf_lt_of_mem hx
            simp only [Value.SetV.sizeOf_spec] at hk
            omega) (hxs x hx))
      have hys : ∀ y ∈ ys, HasV D y A := tw_forall₂_left_all h2 fun _ b hb h => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
        exact h
      let zs := nubOn (trV D) ys
      have hzs : zs.Sublist ys := nubOn_sublist _ ys
      refine ⟨.SetV B' zs, ?_, hasV_set_of' hB hA hE fun z hz => hys z (hzs.subset hz),
        ⟨nubOn_nodup _ ys, tw_nodupVs_sublist hzs h3⟩⟩
      have hl := tw_trVl_congr h1
      simp only [trV]
      congr 1
      have hc : ∀ w ∈ ys.map (trV D), __smtx_value_canonical default w = true := by
        intro w hw
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
        exact (agrees_trV hD default y A (hys y hy)).2
      rw [← hl, trVl_eq, trVl_eq]
      exact setOf_ext default _ (fun w hw => hc w ((List.Sublist.map _ hzs).subset hw)) hc
        fun x => mem_map_nubOn (trV D) ys x
    · cases v <;> try no_hasV h
      case MapV A' B' es d =>
      have h0 := h
      simp only [HasV] at h0
      obtain ⟨hA', hB', hFA, hFB, ⟨hkA, hEA, hEB, hfin⟩, hd, hes⟩ := h0
      have hes' := hasEs_iff.mp hes
      have hsz : ∀ e ∈ es, sizeOf (entKey e) < k ∧ sizeOf (entVal e) < k := by
        intro e he
        have := sizeOf_entries he
        simp only [Value.MapV.sizeOf_spec] at hk
        omega
      have hdk : sizeOf d < k := by simp only [Value.MapV.sizeOf_spec] at hk; omega
      obtain ⟨d', hd1, hd2, hd3⟩ := nodupTwin_k hD k d B hdk hd
      obtain ⟨es1, h1⟩ := tw_forall₂_of_exists (P := fun e e' => Twin D A (entKey e) (entKey e') ∧
          Twin D B (entVal e) (entVal e')) (xs := es) fun e he => by
        obtain ⟨a, ha⟩ := nodupTwin_k hD k _ A (hsz e he).1 (hes' e he).1
        obtain ⟨b, hb⟩ := nodupTwin_k hD k _ B (hsz e he).2 (hes' e he).2
        exact ⟨.MapEntry a b, by simpa only [entKey, entVal] using ⟨ha, hb⟩⟩
      have hes1 : ∀ e ∈ es1, Twin D A (entKey e) (entKey e) ∧ HasV D (entKey e) A ∧ NodupV D (entKey e) ∧
          HasV D (entVal e) B ∧ NodupV D (entVal e) :=
        fun e he => by
          obtain ⟨e0, -, ht⟩ := tw_exists_left_of_forall₂ h1 he
          exact ⟨⟨rfl, ht.1.2.1, ht.1.2.2⟩, ht.1.2.1, ht.1.2.2, ht.2.2.1, ht.2.2.2⟩
      have hmap1 : es1.map (fun e => (trV D (entKey e), trV D (entVal e))) =
          es.map (fun e => (trV D (entKey e), trV D (entVal e))) := by
        exact tw_map_eq_of_forall₂ h1 fun a b hab => by rw [hab.1.1, hab.2.1]
      let es2 := nubOn (fun e => trV D (entKey e)) es1
      have hs2 : es2.Sublist es1 := nubOn_sublist _ es1
      refine ⟨.MapV A' B' es2 d', ?_, ?_, ?_⟩
      · have hl : ∀ y, lookupE (trV D d) y (trEs D es2) = lookupE (trV D d) y (trEs D es) := by
          intro y
          rw [trEs_eq, trEs_eq, lookupE_nubOn (fun e => trV D (entKey e)) (fun e => trV D (entVal e)), hmap1]
        have hcan : ∀ (l : List MapEntry), (∀ e ∈ l, HasV D (entKey e) A ∧ HasV D (entVal e) B) →
            EntriesCanonical default (trEs D l) := by
          intro l hl' p hp
          rw [trEs_eq] at hp
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
          exact ⟨(agrees_trV hD default _ A (hl' e he).1).2, (agrees_trV hD default _ B (hl' e he).2).2⟩
        simp only [trV, hd1]
        congr 1
        rcases hkA with hkA | ⟨hfk, -⟩
        · have hT : finKey (trT D (erase A')) = false := by rw [hA']; exact hkA.finKey
          rw [mapV_inf hT, mapV_inf hT]
          have hdo := agrees_trV hD default d B hd
          have hdc : __smtx_map_canonical default (.default (trT D (erase A')) (trV D d)) = true := by
            rw [hA']
            simp only [__smtx_map_canonical, __smtx_map_default_canonical, native_and, native_ite]
            simp [hkA.finite]
            exact hdo.2
          exact mapOf_ext default _ _ hdc
            (hcan es2 fun e he => ⟨(hes1 e (hs2.subset he)).2.1, (hes1 e (hs2.subset he)).2.2.2.1⟩)
            (hcan es fun e he => hes' e he) hl
        · have hT : finKey (trT D (erase A')) = true := by rw [hA']; exact hfk
          rw [mapV_fin hT, mapV_fin hT]
          congr 1
          funext y
          exact hl y
      · simp only [HasV]
        refine ⟨hA', hB', hFA, hFB, ⟨hkA, hEA, hEB, hfin⟩, hd2, hasEs_iff.mpr fun e he => ?_⟩
        exact ⟨(hes1 e (hs2.subset he)).2.1, (hes1 e (hs2.subset he)).2.2.2.1⟩
      · simp only [NodupV]
        refine ⟨?_, hd3, tw_nodupEs_of fun e he => ⟨(hes1 e (hs2.subset he)).2.2.1,
          (hes1 e (hs2.subset he)).2.2.2.2⟩⟩
        rw [map_keys_eq, List.map_map]
        exact nubOn_nodup _ es1
    · exact ⟨v, rfl, h, by cases v <;> first | no_hasV h | simp [NodupV]⟩
    · obtain ⟨vs, rfl, hvs⟩ := hasV_tuple h
      obtain ⟨ws, h1, h2, h3⟩ := tw_twins_of (forall₂_imp_mem hvs fun a ha b hab => nodupTwin_k hD k a b (by
        have := List.sizeOf_lt_of_mem ha
        simp only [Value.TupleV.sizeOf_spec] at hk
        omega) hab)
      refine ⟨.TupleV ws, ?_, hasV_tuple_of (hasV_fragTy h) h2, by simpa only [NodupV] using h3⟩
      simp only [trV, tw_trVl_congr h1, tw_trVs_congr _ h1]

/-- Each value of a type of the bridge has a twin: a value of the type of the same SMT value, whose
sets and maps list each element and key once, at every depth. -/
theorem nodupTwin {D : List Data} (hD : DataOk D) {v : Value} {T : Ty} (h : HasV D v T) :
    ∃ w, trV D w = trV D v ∧ HasV D w T ∧ NodupV D w :=
  nodupTwin_k hD _ v T (Nat.lt_succ_self _) h

end Inox.Bridge
