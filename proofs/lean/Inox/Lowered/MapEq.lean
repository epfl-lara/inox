import Inox.Lowered.Eval

/-! The equality of maps that are read member by member: the semantics compares the defaults and
the lookups of every key of either map, so maps related entry class by entry class, up to lone
entries of their default, compare as their lowerings do. -/

namespace Inox.Lowered

open Inox.Semantics
open Classical

/-- The lookup of `k` in `l`, as the semantics does it where it compares keys by their `keyNF`. -/
noncomputable def lkNF (l : List MapEntry) (k d : Value) : Value :=
  (l.find? (keyIs k)).elim d fun e => match e with | .MapEntry _ b => b

theorem keyIs_congr {a b : Value} (h : keyNF a = keyNF b) : keyIs a = keyIs b := by
  funext e; simp [keyIs, h]

theorem lkNF_congr {l : List MapEntry} {a b d : Value} (h : keyNF a = keyNF b) :
    lkNF l a d = lkNF l b d := by
  simp only [lkNF, keyIs_congr h]

/-- Lookups find the same values in maps with the same entries of each class up to lone entries
of the default. -/
theorem lkNF_keyStableD {xs ys : List MapEntry} {d : Value} (hs : KeyStableD d ys xs) (a : Value) :
    lkNF ys a d = lkNF xs a d := by
  simp only [lkNF]
  rw [find_keyIs, find_keyIs]
  have h1 := head_dropC d (keyCls (keyNF a) ys)
  have h2 := head_dropC d (keyCls (keyNF a) xs)
  rw [hs (keyNF a)] at h1
  exact h1.trans h2.symm

theorem lkNF_none {l : List MapEntry} {a d : Value} (h : ∀ e ∈ l, keyIs a e = false) :
    lkNF l a d = d := by
  simp only [lkNF]
  rw [List.find?_eq_none.mpr (fun e he => by simp [h e he])]
  rfl

theorem lkNF_mem {l : List MapEntry} {a d : Value} {P : Value → Prop} (hd : P d)
    (hl : ∀ k b, MapEntry.MapEntry k b ∈ l → P b) : P (lkNF l a d) := by
  simp only [lkNF]
  cases h : l.find? (keyIs a) with
  | none => exact hd
  | some e =>
    obtain ⟨k, b⟩ := e
    exact hl k b (List.mem_of_find?_eq_some h)

variable {O : Oracle} {fuel : Int}

theorem map_get_lkNF (hO : O.Sound) {Ps : Program} {a d : Value} {xs : List MapEntry}
    (h : ∀ k b, MapEntry.MapEntry k b ∈ xs →
      O.value_eq Ps fuel k a = .Ok (decide (keyNF k = keyNF a))) :
    O.map_get Ps fuel xs a d = .Ok (lkNF xs a d) := map_get_find hO h

/-- `same_entries` over the keys `l'`, related to `l`, where each lookup and comparison is
defined. -/
theorem same_entries_pwe (hO : O.Sound) {P : Program} {xs ys : List MapEntry} {d e : Value}
    {Rk Rw : Value → Value → Prop} (g : Value → Bool) :
    ∀ {l l' : List MapEntry}, PwE Rk Rw l l' →
      (∀ k b k' b', MapEntry.MapEntry k b ∈ l → MapEntry.MapEntry k' b' ∈ l' → Rk k k' →
        ∃ a c, O.map_get P fuel xs k' d = .Ok a ∧ O.map_get P fuel ys k' e = .Ok c ∧
          O.value_eq P fuel a c = .Ok (g k)) →
      O.same_entries P fuel l' xs d ys e = .Ok (l.all fun en => g (mapEntryKey en))
  | [], [], _, _ => by rw [hO.same_entries]; rfl
  | .MapEntry k b :: l, .MapEntry k' b' :: l', ⟨hk, _, hr⟩, h => by
    rw [hO.same_entries]
    obtain ⟨a, c, e1, e2, e3⟩ := h k b k' b' (.head _) (.head _) hk
    have ih := same_entries_pwe hO g hr fun k b k' b' hm hm' hk =>
      h k b k' b' (.tail _ hm) (.tail _ hm') hk
    simp only [e1, e2, e3, ih, List.all_cons, mapEntryKey]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [PwE] at h

theorem pwe_refl : ∀ l : List MapEntry, PwE (· = ·) (· = ·) l l
  | [] => trivial
  | .MapEntry _ _ :: l => ⟨rfl, rfl, pwe_refl l⟩

/-- The equality of two maps where the defaults compare as `gd` and the lookups of each key `k`
compare as `g k`. -/
theorem value_eq_mapV (hO : O.Sound) {P : Program} {A B A' B' : Ty} {xs ys : List MapEntry}
    {d e : Value} {gd bx bz : Bool} (hd : O.value_eq P fuel d e = .Ok gd)
    (hx : O.same_entries P fuel xs xs d ys e = .Ok bx)
    (hy : O.same_entries P fuel ys xs d ys e = .Ok bz) :
    O.value_eq P fuel (.MapV A B xs d) (.MapV A' B' ys e) = .Ok (gd && bx && bz) := by
  rw [hO.value_eq]
  simp only [hd, hx, hy]
  cases gd <;> cases bx <;> simp

/-- Under equal defaults, the lookups of every key of two maps agree where those of the keys of
their entries kept up to lone entries of the default do. -/
theorem all_keyStableD {xs ys xr yr : List MapEntry} {d e : Value} (hde : keyNF d = keyNF e)
    (hxr : xr ⊆ xs) (hyr : yr ⊆ ys) :
    let g := fun k => decide (keyNF (lkNF xr k d) = keyNF (lkNF yr k e))
    ((xs.all fun en => g (mapEntryKey en)) && (ys.all fun en => g (mapEntryKey en))) =
      ((xr.all fun en => g (mapEntryKey en)) && (yr.all fun en => g (mapEntryKey en))) := by
  intro g
  have key : (xr.all fun en => g (mapEntryKey en)) = true →
      (yr.all fun en => g (mapEntryKey en)) = true → ∀ k, g k = true := by
    intro hx hy k
    by_cases h1 : ∃ en ∈ xr, keyIs k en = true
    · obtain ⟨en, hm, hk⟩ := h1
      have := List.all_eq_true.mp hx en hm
      simp only [keyIs, decide_eq_true_eq] at hk
      simp only [g, lkNF_congr (l := xr) hk.symm, lkNF_congr (l := yr) hk.symm] at this ⊢
      exact this
    · by_cases h2 : ∃ en ∈ yr, keyIs k en = true
      · obtain ⟨en, hm, hk⟩ := h2
        have := List.all_eq_true.mp hy en hm
        simp only [keyIs, decide_eq_true_eq] at hk
        simp only [g, lkNF_congr (l := xr) hk.symm, lkNF_congr (l := yr) hk.symm] at this ⊢
        exact this
      · simp only [not_exists, not_and, Bool.not_eq_true] at h1 h2
        simp only [g, lkNF_none h1, lkNF_none h2, hde, decide_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun en hm => h1 en (hxr hm), fun en hm => h2 en (hyr hm)⟩
  · rintro ⟨h1, h2⟩
    have := key (List.all_eq_true.mpr h1) (List.all_eq_true.mpr h2)
    exact ⟨fun en _ => this _, fun en _ => this _⟩

/-- Maps read member by member, of keys and values of kinds whose equality the lowering keeps,
compare as their lowerings do. -/
theorem mapeq_mmap (hO : O.Sound) {Ps P : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    {K : Id → Option Id} {C : Codes}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none) {kk w : EK}
    (hk : kk.ok E = true) (hw : w.ok E = true)
    (hqk : EqOn O Ps P (VH T Cd K C kk)) (hqw : EqOn O Ps P (VH T Cd K C w))
    {xs ys xr yr xs' ys' : List MapEntry} {d e d' e' : Value} {A B A2 B2 A' B' A2' B2' : Ty}
    (hxh : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd kk.lk a ∧ Has T Cd w.lk b)
    (hyh : ∀ a b, MapEntry.MapEntry a b ∈ ys → Has T Cd kk.lk a ∧ Has T Cd w.lk b)
    (hdh : Has T Cd w.lk d) (heh : Has T Cd w.lk e)
    (hxr : xr ⊆ xs) (hxs : KeyStableD d xr xs) (hyr : yr ⊆ ys) (hys : KeyStableD e yr ys)
    (rx : VEntries K C kk w xr xs') (ry : VEntries K C kk w yr ys')
    (rd : VE K C w d d') (re : VE K C w e e') {r : Bool}
    (h : O.value_eq Ps fuel (.MapV A B xs d) (.MapV A2 B2 ys e) = .Ok r) :
    O.value_eq P fuel (.MapV A' B' xs' d') (.MapV A2' B2' ys' e') = .Ok r := by
  -- the comparisons of the input, by `keyNF`
  have veqK : ∀ {a b : Value}, Has T Cd kk.lk a → Has T Cd kk.lk b →
      O.value_eq Ps fuel a b = .Ok (decide (keyNF a = keyNF b)) := fun ha hb =>
    ek_veq_keyNF hO hE hs hk ha hb
  have veqW : ∀ {a b : Value}, Has T Cd w.lk a → Has T Cd w.lk b →
      O.value_eq Ps fuel a b = .Ok (decide (keyNF a = keyNF b)) := fun ha hb =>
    ek_veq_keyNF hO hE hs hw ha hb
  have getX : ∀ {l : List MapEntry} {a dd : Value},
      (∀ k b, MapEntry.MapEntry k b ∈ l → Has T Cd kk.lk k) → Has T Cd kk.lk a →
      O.map_get Ps fuel l a dd = .Ok (lkNF l a dd) := fun hl ha =>
    map_get_lkNF hO fun k b hm => veqK (hl k b hm) ha
  have hasL : ∀ {l : List MapEntry} {a dd : Value},
      (∀ k b, MapEntry.MapEntry k b ∈ l → Has T Cd w.lk b) → Has T Cd w.lk dd →
      Has T Cd w.lk (lkNF l a dd) := fun hl hd => lkNF_mem hd hl
  have hxk : ∀ k b, MapEntry.MapEntry k b ∈ xs → Has T Cd kk.lk k := fun k b hm => (hxh k b hm).1
  have hyk : ∀ k b, MapEntry.MapEntry k b ∈ ys → Has T Cd kk.lk k := fun k b hm => (hyh k b hm).1
  have hxw : ∀ k b, MapEntry.MapEntry k b ∈ xs → Has T Cd w.lk b := fun k b hm => (hxh k b hm).2
  have hyw : ∀ k b, MapEntry.MapEntry k b ∈ ys → Has T Cd w.lk b := fun k b hm => (hyh k b hm).2
  let g := fun k => decide (keyNF (lkNF xr k d) = keyNF (lkNF yr k e))
  have hgS : ∀ k, decide (keyNF (lkNF xs k d) = keyNF (lkNF ys k e)) = g k := fun k => by
    simp only [g, lkNF_keyStableD hxs, lkNF_keyStableD hys]
  -- the comparison of the input
  have hS : ∀ {l : List MapEntry}, (∀ k b, MapEntry.MapEntry k b ∈ l → Has T Cd kk.lk k) →
      O.same_entries Ps fuel l xs d ys e = .Ok (l.all fun en => g (mapEntryKey en)) := by
    intro l hl
    refine same_entries_pwe hO g (pwe_refl l) fun k b k' b' hm _ hkk => ?_
    subst hkk
    refine ⟨_, _, getX hxk (hl k b hm), getX hyk (hl k b hm), ?_⟩
    rw [veqW (hasL hxw hdh) (hasL hyw heh), hgS]
  have e0 := value_eq_mapV hO (A := A) (B := B) (A' := A2) (B' := B2) (veqW hdh heh)
    (hS hxk) (hS hyk)
  rw [e0] at h
  cases h
  -- the comparison of the lowering
  have hxrk : ∀ k b, MapEntry.MapEntry k b ∈ xr → Has T Cd kk.lk k ∧ Has T Cd w.lk b :=
    fun k b hm => hxh k b (hxr hm)
  have hyrk : ∀ k b, MapEntry.MapEntry k b ∈ yr → Has T Cd kk.lk k ∧ Has T Cd w.lk b :=
    fun k b hm => hyh k b (hyr hm)
  have px := pwe_vh hxrk rx
  have py := pwe_vh hyrk ry
  have hL : ∀ {k k' : Value}, VH T Cd K C kk k k' →
      ∃ a c, O.map_get P fuel xs' k' d' = .Ok a ∧ O.map_get P fuel ys' k' e' = .Ok c ∧
        O.value_eq P fuel a c = .Ok (g k) := by
    intro k k' hkk
    obtain ⟨a, ha, ra⟩ := map_get_pw hO hqk hkk (Rw := VH T Cd K C w) ⟨hdh, rd⟩ px
      (getX (fun k b hm => (hxrk k b hm).1) hkk.1)
    obtain ⟨c, hc, rc⟩ := map_get_pw hO hqk hkk (Rw := VH T Cd K C w) ⟨heh, re⟩ py
      (getX (fun k b hm => (hyrk k b hm).1) hkk.1)
    obtain ⟨b, e1, e2⟩ := hqw (fuel := fuel) ra rc
    refine ⟨a, c, ha, hc, ?_⟩
    rw [e2]
    rw [veqW (hasL (fun k b hm => (hxrk k b hm).2) hdh)
      (hasL (fun k b hm => (hyrk k b hm).2) heh)] at e1
    cases e1
    rfl
  have hL' : ∀ {l l' : List MapEntry}, PwE (VH T Cd K C kk) (VH T Cd K C w) l l' →
      O.same_entries P fuel l' xs' d' ys' e' = .Ok (l.all fun en => g (mapEntryKey en)) :=
    fun hp => same_entries_pwe hO g hp fun _ _ _ _ _ _ hkk => hL hkk
  obtain ⟨gd, e1, e2⟩ := hqw (fuel := fuel) (⟨hdh, rd⟩ : VH T Cd K C w d d') ⟨heh, re⟩
  rw [veqW hdh heh] at e1
  cases e1
  rw [value_eq_mapV hO e2 (hL' px) (hL' py)]
  by_cases hde : keyNF d = keyNF e
  · simp only [hde, decide_true, Bool.true_and]
    rw [all_keyStableD hde hxr hyr]
  · simp [hde]

end Inox.Lowered
