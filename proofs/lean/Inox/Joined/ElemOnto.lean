/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ForallData
public import Inox.Joined.ElemLow
public import Inox.Joined.OntoTypes
public import Inox.ClosedTyping
public import Inox.Lowered.CanonK
public import Inox.Joined.LowAll
public import Inox.Joined.SameTrV
public import Inox.Lowered.FreeEq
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
# Every value of the type of an element is what a value of the input is lowered to

The elements of a set of the query, and the keys and the values of its maps, are of the type `lowTy`
that the type `A` of the input is lowered to. Each value of this type is what some value of the input
is lowered to at the kind of `A` (`kA_onto`), as each value of the datatypes that wrap the values of
type parameters is, those of the sorts that are matched with a datatype (`DataOnto`), and those that
stand for function values. So a value of the type is what every value is lowered to that is lowered to
one of its normal form (`kA_right`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.Encoded (IsPrim)

/-- `Cd.coll` holds of the values of a kind of `nfK` that some values are lowered to that the semantics
finds distinct, and of those of the values that are left without some, and of values of such a kind
without functions of distinct normal forms. -/
def CollOfHas (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes) (Cd : Vals)
    (Q : Id → Bool) : Prop :=
  (∀ k ys ws xs, nfK Q k = true →
    List.Forall₂ (fun x w => Has K.kinds Cd k x ∧ VK K C k x w CT) ys ws → Dist O P ws →
      xs.Sublist ys → Cd.coll xs) ∧
  ∀ k xs, nfK Q k = true → (∀ x ∈ xs, Has K.kinds Cd k x) →
    (∀ x ∈ xs, contains_function x = false) → xs.Pairwise (fun a b => canonD a ≠ canonD b) →
      Cd.coll xs

/-- `CollOfHas` for fewer datatypes. -/
theorem CollOfHas.mono {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}
    {Q Q' : Id → Bool} (hQ : ∀ s, Q s = true → Q' s = true) (h : CollOfHas O P K C CT Cd Q') :
    CollOfHas O P K C CT Cd Q :=
  ⟨fun k ys ws xs hk => h.1 k ys ws xs (nfK_mono hQ hk), fun k xs hk => h.2 k xs (nfK_mono hQ hk)⟩

/-- The values, smaller than `n`, of the datatypes of the query that the datatypes of `dom` and `dk`
are lowered to, and those of the datatypes of the wrappers of type parameters, are what values are
lowered to, values of the kinds, and first-order ones for the kinds of `E`. -/
structure DataOnto (O : Oracle) (P : Program) (K : CMap) (C : Codes) (Cd : Vals) (CT : DCodes)
    (τ τs : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id) (E : Id → Bool)
    (dk : Id → List Ty → Bool) (M : List (Ty × Id)) (n : Nat) : Prop where
  data : ∀ s Us, dom s Us = true → dk s Us = true → ∀ E' w, sizeOf w < n →
    O.has_type P E' w (.ADTType (lowData M s Us) []) = true →
      ∃ x, (E (nm s Us) = true → FoV x) ∧ Has K.kinds Cd (.data (nm s Us)) x ∧
        VK K C (.data (nm s Us)) x w CT
  wrap : ∀ a c s, τ.lookup a = some c → τs.lookup a = some s → ∀ E w,
    O.has_type P E w (.ADTType s []) = true → ∃ i tps, w = .ADTV c tps [.IntV i]
  coll : ∃ Q, (∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) ∧
    CollOfHas O P K C CT Cd Q

/-- Every integer stands for a function value of the types of `fn` that `cg` gives a dispatcher, one of
`Cd`. -/
def FnOnto (K : CMap) (C : Codes) (Cd : Vals) (CT : DCodes) (cg : Ty → Option Id)
    (fn : Ty → Bool) : Prop :=
  ∀ F g, cg (erase F) = some g → fn F = true →
    ∀ i, ∃ x, Cd g x ∧ VK K C (.code g) x (.IntV i) CT

/-- Lists of values that values are related to. -/
theorem exists_preimages {F : Prop} {R : Value → Value → Prop} : ∀ {ws : List Value},
    (∀ w ∈ ws, ∃ x, (F → FoV x) ∧ R x w) →
      ∃ xs, List.Forall₂ (fun x w => (F → FoV x) ∧ R x w) xs ws
  | [], _ => ⟨[], .nil⟩
  | _ :: _, h =>
    let ⟨x, hx⟩ := h _ (.head _)
    let ⟨xs, hs⟩ := exists_preimages fun w hw => h w (.tail _ hw)
    ⟨x :: xs, .cons hx hs⟩

theorem pm_of_forall₂ {R : Value → Value → Prop} {xs ws : List Value} (h : List.Forall₂ R xs ws) :
    Pm R xs ws := by
  induction h with
  | nil => exact ⟨by simp, by simp⟩
  | cons h _ ih =>
    refine ⟨fun x hx => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, h⟩
      · obtain ⟨w, hw, r⟩ := ih.1 x hx; exact ⟨w, .tail _ hw, r⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨_, .head _, h⟩
      · obtain ⟨x, hx, r⟩ := ih.2 w hw; exact ⟨x, .tail _ hx, r⟩

theorem foV_of_forall₂ {F : Prop} {R : Value → Value → Prop} {xs ws : List Value} (hF : F)
    (h : List.Forall₂ (fun x w => (F → FoV x) ∧ R x w) xs ws) : ∀ x ∈ xs, FoV x := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1 hF
    · exact ih x hx

/-- A map is what one is lowered to where its keys and its values are what values are lowered to. -/
theorem lookRel_unmap {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) {ua ub : Value → Value}
    {es : List MapEntry} {d : Value}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV (ua a) ∧ Rk (ua a) a ∧ Rw (ub b) b)
    (hd : Rw (ub d) d) :
    LookRel Rk Rw (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e))) (ub d) es d := by
  have key : ∀ {a}, FoV (ua a) → Rk (ua a) a →
      mget (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e))) (ub d) (ua a) =
        ub (mget es d a) := by
    intro a fa ra
    have hcls : Lowered.keyCls (canonD (ua a))
        (es.map fun e => MapEntry.MapEntry (ua (entryKey e)) (ub (entryVal e))) =
        (Lowered.keyCls (canonD a) es).map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e)) := by
      simp only [Lowered.keyCls, List.filter_map]
      congr 1
      refine List.filter_congr fun e he => ?_
      obtain ⟨b, w⟩ := e
      obtain ⟨fb, rb, -⟩ := h b w he
      simp only [Function.comp, entryKey]
      exact decide_eq_decide.mpr (hk _ _ _ _ fb fa rb ra)
    simp only [mget, clsVal, hcls, List.head?_map]
    cases (Lowered.keyCls (canonD a) es).head? <;> rfl
  have hval : ∀ a, Rw (ub (mget es d a)) (mget es d a) := fun a => by
    rcases mget_mem es d a with he | ⟨b, hb, -⟩
    · rw [he]; exact hd
    · exact (h _ _ hb).2.2
  refine ⟨hd, fun a ha _ => ?_, fun a' ha => ?_, fun a' b' hm => ⟨_, (h _ _ hm).2.2⟩⟩
  · obtain ⟨w, hm⟩ := entryKeys_mem ha
    obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨fa, ra, -⟩ := h _ _ hab
    exact ⟨a0, ra, by
      show Rw (mget _ _ (ua a0)) (mget es d a0)
      rw [key fa ra]; exact hval a0⟩
  · obtain ⟨w, hm⟩ := entryKeys_mem ha
    obtain ⟨fa, ra, -⟩ := h _ _ hm
    exact ⟨_, fa, ra, by rw [key fa ra]; exact hval a'⟩

/-- The keys of the entries that are left without those of keys that come earlier are distinct. -/
theorem prims_distinct_dedupE (es : List MapEntry) : prims_distinct (entryKeys (dedupE es)) = true := by
  refine (prims_distinct_iff _).mpr ?_
  rw [entryKeys_eq_map, List.pairwise_map]
  exact (List.pairwise_map.mp (dedupTr_nodup (fun e => canonD (entryKey e)) es)).imp
    fun h _ he => h (congrArg canonD he)

/-- The keys of the entries that are left without those of keys that come earlier are of distinct
normal forms. -/
theorem pairwise_dedupE (es : List MapEntry) :
    (entryKeys (dedupE es)).Pairwise (fun a b => canonD a ≠ canonD b) := by
  rw [entryKeys_eq_map, List.pairwise_map]
  exact List.pairwise_map.mp (dedupTr_nodup (fun e => canonD (entryKey e)) es)

/-- The keys of the entries that are left without those of keys that come earlier are distinct. -/
theorem nodup_dedupE (es : List MapEntry) : (entryKeys (dedupE es)).Nodup := by
  rw [entryKeys_eq_map, List.Nodup, List.pairwise_map]
  exact (List.pairwise_map.mp (dedupTr_nodup (fun e => canonD (entryKey e)) es)).imp
    fun h he => h (congrArg canonD he)

/-- Dropping the entries of keys that come earlier from the map that is lowered keeps the lookups that
`LookRel` relates. -/
theorem lookRel_dedup_left {Rk Rw : Value → Value → Prop} {es es' : List MapEntry} {d d' : Value}
    (h : LookRel Rk Rw es d es' d') : LookRel Rk Rw (dedupE es) d es' d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun a ha hn => ?_, fun a' ha => ?_, h4⟩
  · have ha' : a ∈ entryKeys es := by
      obtain ⟨w, hw⟩ := entryKeys_mem ha
      rw [entryKeys_eq_map]
      exact List.mem_map.mpr ⟨_, dedupTr_sub _ hw, rfl⟩
    rw [mget_dedupE] at hn ⊢
    exact h2 a ha' hn
  · obtain ⟨a, r0, r1, r2⟩ := h3 a' ha
    exact ⟨a, r0, r1, by rwa [mget_dedupE]⟩

/-- A primitive value is given by its normal form. -/
theorem vk_right_prim {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {v v' w : Value}
    (hp : IsPrim v' = true) (h : VK K C k v v' CT) (he : canonD v' = canonD w) : VK K C k v w CT := by
  rw [canonD_prim_eq hp he]; exact h

/-- The values that values of a primitive kind are lowered to are primitive. -/
theorem vk_isPrim {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {v v' : Value}
    (hk : (match k with
      | .int | .bool | .real | .str | .char | .rm | .bv _ _ | .sbv _ | .fp _ _ => true
      | _ => false) = true) (h : VK K C k v v' CT) : IsPrim v' = true := by
  cases k <;> simp only [Bool.false_eq_true] at hk <;> simp only [VK] at h <;>
    first
      | (obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rfl)
      | (obtain ⟨_, _, rfl⟩ := h; rfl)
      | (obtain ⟨⟨_, rfl, -⟩, rfl⟩ := h; rfl)
      | (obtain ⟨⟨_, _, rfl, -⟩, rfl⟩ := h; rfl)
      | (obtain ⟨_, _, rfl, -⟩ := h; rfl)

section
variable [FunTyping]

/-- The values of the query, smaller than `n`, of the datatypes that the datatypes of `dom` and `dr` are
lowered to, are what the values are lowered to that are lowered to a value of their normal form. -/
structure DataRight (O : Oracle) (P : Program) (D : List Data) (K : CMap) (C : Codes) (CT : DCodes)
    (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id) (dr : Id → List Ty → Bool)
    (M : List (Ty × Id)) (n : Nat) : Prop where
  data : ∀ s Us, dom s Us = true → dr s Us = true → ∀ E w, sizeOf w < n →
    O.has_type P E w (.ADTType (lowData M s Us) []) = true → HasV D w (.ADTType (lowData M s Us) []) →
      ∀ v v', VK K C (.data (nm s Us)) v v' CT → canonD v' = canonD w →
        VK K C (.data (nm s Us)) v w CT

/-- The normal forms of the values of a type that the semantics compares are distinct where it finds the
values distinct. -/
theorem canonD_nodup_of_distinct {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} (hD : DataOk D)
    (hPD : ProgData D P) {A : Ty} (hE : EqTy D A) (hfA : finFreeD D A = true) {fuel : Int} :
    ∀ {xs : List Value}, distinct_values O P fuel xs = .Ok true → (∀ x ∈ xs, HasV D x A) →
      (xs.map canonD).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, h, hx => by
    classical
    have hc : ∀ y ∈ x :: xs, contains_function y = false := fun y hy => no_closure_hasV hE (hx y hy)
    have hxs := fun y (hy : y ∈ xs) => hx y (.tail _ hy)
    unfold distinct_values at h
    rw [dite_eq_right (by simp [hc x (.head _)]), without_functions_eq fun y hy => hc y (.tail _ hy),
      set_contains_c hO.toSoundRest fun y hy => by
        rw [value_eq_hasV hD hO P hPD hE (hxs y hy) (hx x (.head _))]
        exact congrArg Result.Ok (decide_eq_decide.mpr
          (trV_canonD_eq hD hE (hxs y hy) (hx x (.head _)) (noFin_hasV hfA (hxs y hy))
            (noFin_hasV hfA (hx x (.head _)))))] at h
    dsimp only at h
    split at h
    · cases h
    · next hn =>
      refine List.nodup_cons.mpr ⟨fun hm => hn ?_, canonD_nodup_of_distinct hO hD hPD hE hfA h hxs⟩
      simpa only [List.mem_map, decide_eq_true_eq] using hm

end

/-- A lookup finds the value of each entry of a map whose keys have distinct normal forms. -/
theorem mget_of_nodup {d a b : Value} : ∀ {es : List MapEntry}, ((entryKeys es).map canonD).Nodup →
    MapEntry.MapEntry a b ∈ es → mget es d a = b
  | .MapEntry a' b' :: es, hn, hm => by
    simp only [map_keys, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      simp [mget, Lowered.keyCls, entryKey, clsVal, entryVal]
    · have hne : ¬ canonD a' = canonD a := fun e => hn.1 (e ▸ List.mem_map_of_mem (mem_entryKeys hm))
      have ih := mget_of_nodup (d := d) hn.2 hm
      simpa [mget, Lowered.keyCls, entryKey, hne] using ih

/-- A map whose lookups have the normal forms of those of `ys'` is related to what `ys'` is, where its
keys are distinct and related to some, and its values are related to what each value of their normal form
is related to. -/
theorem lookRel_right {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (lk : LeftD Rk)
    (rk : RightD Rk) (lw : LeftD Rw) {A B A' B' : Ty}
    {xs xs' ys : List MapEntry} {d d' e : Value} (hx : LookRel Rk Rw xs d xs' d')
    (hd : ∀ a', ∀ v v', Rw v v' → canonD v' = canonD (mget ys e a') → Rw v (mget ys e a'))
    (he0 : ∀ v v', Rw v v' → canonD v' = canonD e → Rw v e)
    (hy : ∀ a' ∈ entryKeys ys, ∃ a, FoV a ∧ Rk a a') (hn : ((entryKeys ys).map canonD).Nodup)
    (he : canonD (.MapV A B xs' d') = canonD (.MapV A' B' ys e)) : LookRel Rk Rw xs d ys e := by
  have hg := mget_canonD he
  have hT : ∀ {v a'}, Rw v (mget xs' d' a') → Rw v (mget ys e a') := fun {v a'} h => hd a' _ _ h (hg a')
  have hkey : ∀ a' ∈ entryKeys ys, ∃ a, FoV a ∧ Rk a a' ∧ Rw (mget xs d a) (mget ys e a') := fun a' ha => by
    obtain ⟨a, fa, r1⟩ := hy a' ha
    by_cases h0 : ∃ b' ∈ entryKeys xs', canonD b' = canonD a'
    · obtain ⟨b', hb, e1⟩ := h0
      obtain ⟨b, fb, r2, r3⟩ := hx.2.2.1 b' hb
      exact ⟨b, fb, rk _ _ _ _ r2 r1 e1, hT (by rwa [mget_congr e1] at r3)⟩
    · refine ⟨a, fa, r1, hT ?_⟩
      by_cases h1 : canonD (mget xs d a) = canonD d
      · rw [mget_none h0]; exact lw _ _ _ hx.1 h1.symm
      · obtain ⟨b, hb, e1⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
          by_contra h2; exact h1 (by rw [mget_none h2])
        obtain ⟨b', r2, r3⟩ := hx.2.1 b hb (by rwa [mget_congr e1])
        rwa [mget_congr e1, mget_congr ((hk _ _ _ _ fa fa (lk _ _ _ r2 e1) r1).mp rfl)] at r3
  refine ⟨he0 _ _ hx.1 (canonD_map_get.mp he).1, fun a ha hn => ?_, hkey, fun a' b' hm => ?_⟩
  · obtain ⟨a', r1, r2⟩ := hx.2.1 a ha hn
    exact ⟨a', r1, hT r2⟩
  · obtain ⟨a, -, -, r⟩ := hkey a' (mem_entryKeys hm)
    exact ⟨_, by rwa [mget_of_nodup hn hm] at r⟩

/-- `lookRel_right` at tables. -/
theorem tab_right {Rk Rw : Value → Value → Prop} {L X : List Value} (hLp : ∀ a ∈ L, IsPrim a = true)
    (hLm : ∀ a a', Rk a a' → a' ∈ L) {A B A' B' : Ty}
    {xs xs' ys : List MapEntry} {d d' e : Value} (hx : TabRel Rk Rw L X xs d xs' d')
    (hd : ∀ a', ∀ v v', Rw v v' → canonD v' = canonD (mget ys e a') → Rw v (mget ys e a'))
    (he0 : ∀ v v', Rw v v' → canonD v' = canonD e → Rw v e)
    (hy : ∀ a' ∈ entryKeys ys, ∃ a, FoV a ∧ Rk a a') (hn : ((entryKeys ys).map canonD).Nodup)
    (he : canonD (.MapV A B xs' d') = canonD (.MapV A' B' ys e)) : TabRel Rk Rw L X xs d ys e := by
  have hg := mget_canonD he
  have hT : ∀ {v a'}, Rw v (mget xs' d' a') → Rw v (mget ys e a') := fun {v a'} h => hd a' _ _ h (hg a')
  rw [tabRel_iff hLp] at hx ⊢
  have hkL : ∀ a' ∈ entryKeys ys, a' ∈ L := fun a' ha =>
    let ⟨_, _, r⟩ := hy a' ha; hLm _ _ r
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, fun a' ha => .inl (hkL a' ha),
    (let ⟨u, r⟩ := hx.2.2.2.1; ⟨u, he0 _ _ r (canonD_map_get.mp he).1⟩),
    fun a' b' hm => ?_⟩
  · obtain ⟨a, fa, r1, r2⟩ := hx.1 a' ha
    exact ⟨a, fa, r1, hT r2⟩
  · obtain ⟨a', hm, r1, r2⟩ := hx.2.1 a ha hn
    exact ⟨a', hm, r1, hT r2⟩
  · obtain ⟨a, -, -, r⟩ := hx.1 a' (hkL a' (mem_entryKeys hm))
    have r' := hT r
    rw [mget_of_nodup hn hm] at r'
    exact ⟨_, r'⟩

theorem mapLooks_right {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (lk : LeftD Rk)
    (rk : RightD Rk) (lw : LeftD Rw) {T : Option Ty} {k : LK}
    (hLm : ∀ L, Lowered.tabAt T k = some L → ∀ a a', Rk a a' → a' ∈ L) {A B A' B' : Ty}
    {xs xs' ys : List MapEntry} {d d' e : Value} (hx : MapLooks Rk Rw T k xs d xs' d')
    (hd : ∀ a', ∀ v v', Rw v v' → canonD v' = canonD (mget ys e a') → Rw v (mget ys e a'))
    (he0 : ∀ v v', Rw v v' → canonD v' = canonD e → Rw v e)
    (hy : ∀ a' ∈ entryKeys ys, ∃ a, FoV a ∧ Rk a a') (hn : ((entryKeys ys).map canonD).Nodup)
    (he : canonD (.MapV A B xs' d') = canonD (.MapV A' B' ys e)) : MapLooks Rk Rw T k xs d ys e := by
  cases hL : Lowered.tabAt T k
  · rw [mapLooks_none hL] at hx ⊢; exact lookRel_right hk lk rk lw hx hd he0 hy hn he
  · rw [mapLooks_some hL] at hx ⊢
    exact tab_right (fun _ => tabAt_prim hL) (hLm _ hL) hx hd he0 hy hn he

/-- `lookRel_unmap` at tables. -/
theorem tabRel_unmap {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) {L X : List Value}
    (hLp : ∀ a ∈ L, IsPrim a = true) (hLr : ∀ a' ∈ L, ∃ a, FoV a ∧ Rk a a')
    (hLm : ∀ a a', Rk a a' → a' ∈ L) {ua ub : Value → Value} {es : List MapEntry} {d : Value}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV (ua a) ∧ Rk (ua a) a ∧ Rw (ub b) b)
    (hd : Rw (ub d) d) :
    TabRel Rk Rw L X (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e))) (ub d) es d := by
  obtain ⟨-, h2, h3, h4⟩ := lookRel_unmap hk h hd
  rw [tabRel_iff hLp]
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, fun a' ha => ?_, ⟨_, hd⟩, h4⟩
  · by_cases h0 : ∃ b ∈ entryKeys es, canonD b = canonD a'
    · obtain ⟨b, hb, e⟩ := h0
      obtain rfl := canonD_prim_eq (hLp a' ha) e.symm
      exact h3 b hb
    · obtain ⟨a, fa, ra⟩ := hLr a' ha
      refine ⟨a, fa, ra, ?_⟩
      have h0' : ¬∃ b ∈ entryKeys (es.map fun e => MapEntry.MapEntry (ua (entryKey e))
          (ub (entryVal e))), canonD b = canonD a := by
        rintro ⟨b', hb', e'⟩
        obtain ⟨w', hm'⟩ := entryKeys_mem hb'
        obtain ⟨⟨b, w⟩, hm, he⟩ := List.mem_map.mp hm'
        simp only [MapEntry.MapEntry.injEq] at he
        obtain ⟨rfl, -⟩ := he
        obtain ⟨fb, rb, -⟩ := h b w hm
        exact h0 ⟨b, mem_entryKeys hm, (hk _ _ _ _ fb fa rb ra).mp e'⟩
      rw [mget_none h0, mget_none h0']; exact hd
  · obtain ⟨a', ra, r⟩ := h2 a ha hn
    exact ⟨a', hLm _ _ ra, ra, r⟩
  · obtain ⟨w, hm⟩ := entryKeys_mem ha
    exact .inl (hLm _ _ (h _ _ hm).2.1)

theorem tabRel_dedup_left {Rk Rw : Value → Value → Prop} {L X : List Value}
    (hLp : ∀ a ∈ L, IsPrim a = true) {es es' : List MapEntry} {d d' : Value}
    (h : TabRel Rk Rw L X es d es' d') : TabRel Rk Rw L X (dedupE es) d es' d' := by
  rw [tabRel_iff hLp] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, h3, h4, h5⟩
  · obtain ⟨a, r0, r1, r2⟩ := h1 a' ha
    exact ⟨a, r0, r1, by rwa [mget_dedupE]⟩
  · have ha' : a ∈ entryKeys es := by
      obtain ⟨w, hw⟩ := entryKeys_mem ha
      rw [entryKeys_eq_map]
      exact List.mem_map.mpr ⟨_, dedupTr_sub _ hw, rfl⟩
    rw [mget_dedupE] at hn ⊢
    exact h2 a ha' hn

/-- A map relates to the lowered one as before without the repeated keys of its entries. -/
theorem mapLooks_dedup_left {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK}
    {es es' : List MapEntry} {d d' : Value} (h : MapLooks Rk Rw A k es d es' d') :
    MapLooks Rk Rw A k (dedupE es) d es' d' := by
  cases hL : Lowered.tabAt A k
  · exact (mapLooks_none hL).mpr (lookRel_dedup_left ((mapLooks_none hL).mp h))
  · exact (mapLooks_some hL).mpr
      (tabRel_dedup_left (fun _ h => Lowered.tabAt_prim hL h) ((mapLooks_some hL).mp h))

section
variable {O : Oracle} {P PW : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {τ τs : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
  {cg : Ty → Option Id} {E Q : Id → Bool} {dk : Id → List Ty → Bool} {fn ky : Ty → Bool}
  {M : List (Ty × Id)} {n : Nat} {Cd : Vals} {D : List Data} {dr : Id → List Ty → Bool}

mutual
/-- The types of `ontoTy` that have kinds are lowered to closed types. -/
theorem kA_closed : ∀ {A : Ty} {k : LK}, kA τ dom nm cg A = some k → ontoTy τs dk fn ky A = true →
    Inox.Local.tyClosed (lowTy τs M A) = true
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .CharType, _, _, _ | .UnitType, _, _, _ | .RoundingModeType, _, _, _ | .BVType _ _, _, _, _
  | .FPType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .PiType _ _, _, _, _ | .ADTType _ _, _, _, _ => rfl
  | .TypeParameter a, _, _, hu => by
    simp only [ontoTy] at hu
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hu
    simp only [lowTy, hs]; rfl
  | .RefinementType _ T _, _, h, hu => by
    simp only [lowTy]
    exact kA_closed (A := T) (by simpa only [kA] using h) (by simpa only [ontoTy] using hu)
  | .TupleType Ts, _, h, hu => by
    obtain ⟨ks, hk, -⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy, Inox.Local.tyClosed]; exact kAs_closed hk (by simpa only [ontoTy] using hu)
  | .SigmaType ps U, _, h, hu => by
    rw [kA_sigma] at h
    rw [ontoTy_sigma] at hu
    obtain ⟨ks, hk, -⟩ := Option.map_eq_some_iff.mp h
    rw [lowTy_sigma]
    simp only [lowTy, Inox.Local.tyClosed]; exact kAs_closed hk (by simpa only [ontoTy] using hu)
  | .SetType A, _, h, hu => by
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy, Inox.Local.tyClosed]; exact kA_closed (A := A) hk (by simpa only [ontoTy] using hu)
  | .MapType A B, _, h, hu => by
    simp only [kA] at h
    split at h <;> cases h
    next hk hw =>
    simp only [ontoTy, Bool.and_eq_true] at hu
    simp only [lowTy, Inox.Local.tyClosed, kA_closed hk hu.1.2, kA_closed hw hu.2, Bool.and_self]
  | .BagType _, _, h, _ | .PropType, _, h, _ => by
    simp [kA] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
/-- `kA_closed` of each type. -/
theorem kAs_closed : ∀ {As : List Ty} {ks : List LK}, kAs τ dom nm cg As = some ks →
    ontoTys τs dk fn ky As = true → Inox.Local.tysClosed (lowTys τs M As) = true
  | [], _, _, _ => rfl
  | A :: As, _, h, hu => by
    simp only [kAs] at h
    split at h <;> cases h
    next hk hks =>
    simp only [ontoTys, Bool.and_eq_true] at hu
    simp only [lowTys, Inox.Local.tysClosed, kA_closed hk hu.1, kAs_closed hks hu.2, Bool.and_self]
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- The kinds of the types of `ontoTy` are of `nfK`, at datatypes of `Q`. -/
theorem kA_nfK (hQ : ∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) :
    ∀ {A : Ty} {k : LK}, kA τ dom nm cg A = some k → ontoTy τs dk fn ky A = true → nfK Q k = true
  | .IntegerType, _, h, _ | .BooleanType, _, h, _ | .RealType, _, h, _ | .StringType, _, h, _
  | .CharType, _, h, _ | .UnitType, _, h, _ | .RoundingModeType, _, h, _ => by cases h; rfl
  | .BVType s w, _, h, _ => by
    simp only [kA] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h, _ => by
    simp only [kA] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h, _ => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .FunctionType _ _, _, h, _ | .PiType _ _, _, h, _ => by
    simp only [kA] at h
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .ADTType s Us, _, h, hu => by
    simp only [kA] at h
    split at h <;> cases h
    next hd => simpa only [nfK] using hQ s Us hd (by simpa only [ontoTy] using hu)
  | .RefinementType _ T _, _, h, hu =>
    kA_nfK hQ (A := T) (by simpa only [kA] using h) (by simpa only [ontoTy] using hu)
  | .TupleType Ts, _, h, hu => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [nfK]; exact kAs_nfKs hQ hk (by simpa only [ontoTy] using hu)
  | .SigmaType ps U, _, h, hu => by
    rw [kA_sigma] at h
    rw [ontoTy_sigma] at hu
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [nfK]; exact kAs_nfKs hQ hk (by simpa only [ontoTy] using hu)
  | .SetType A, _, h, hu => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [nfK]; exact kA_nfK hQ (A := A) hk (by simpa only [ontoTy] using hu)
  | .MapType A B, _, h, hu => by
    simp only [kA] at h
    split at h <;> cases h
    next hk hw =>
    simp only [ontoTy, Bool.and_eq_true] at hu
    simp only [nfK, kA_nfK hQ hk hu.1.2, kA_nfK hQ hw hu.2, hu.1.1.2, Option.any_some, Bool.and_self]
  | .BagType _, _, h, _ | .PropType, _, h, _ => by
    simp [kA] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
/-- `kA_nfK` of each type. -/
theorem kAs_nfKs (hQ : ∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) :
    ∀ {As : List Ty} {ks : List LK}, kAs τ dom nm cg As = some ks →
      ontoTys τs dk fn ky As = true → nfKs Q ks = true
  | [], _, h, _ => by cases h; rfl
  | A :: As, _, h, hu => by
    simp only [kAs] at h
    split at h <;> cases h
    next hk hks =>
    simp only [ontoTys, Bool.and_eq_true] at hu
    simp only [nfKs, kA_nfK hQ hk hu.1, kAs_nfKs hQ hks hu.2, Bool.and_self]
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- **Every value of the type of an element of the query is what a value of the kind of the element
is lowered to**, one of the kind. -/
theorem kA_onto [LowKeys K τs M] (hO : O.Sound) (hTW : O.TypingWF PW) (hrp : C.Plain)
    (hD : DataOnto O P K C Cd CT τ τs dom nm E dk M n) (hfn : FnOnto K C Cd CT cg fn)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true) :
    ∀ {A : Ty} {k : LK}, kA τ dom nm cg A = some k → ontoTy τs dk fn ky A = true →
      ∀ {env : Env} {w : Value}, sizeOf w < n → O.has_type P env w (lowTy τs M A) = true →
        ∃ x, (foK E k = true → FoV x) ∧ Has K.kinds Cd k x ∧ VK K C k x w CT
  | .IntegerType, _, h, _, env, w, hsz, hw | .BooleanType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    refine ⟨w, ?_⟩
    cases w <;> simp at hw
    exact ⟨fun _ => .prim rfl, by constructor, by simp [VK]⟩
  | .RealType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    exact ⟨_, fun _ => .prim rfl, .real hw, ⟨_, _, rfl, hw⟩, rfl⟩
  | .StringType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    exact ⟨_, fun _ => .prim rfl, .str ((valid_chars_iff _).mp hw), ⟨_, rfl, (valid_chars_iff _).mp hw⟩, rfl⟩
  | .CharType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    obtain ⟨⟨rfl, rfl⟩, h⟩ := hw
    exact ⟨.CharV _, fun _ => .prim rfl, .char ⟨h.1, by simpa [pow2_eq_pow] using h.2⟩, _, rfl, rfl,
      by decide, h.1, by rw [← pow2_eq_pow]; exact h.2⟩
  | .UnitType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    obtain ⟨vs, rfl, hv⟩ := (has_type_tuple hO hTW).mp hw
    cases hv
    exact ⟨.UnitV, fun _ => .prim rfl, .unit, rfl, rfl⟩
  | .RoundingModeType, _, _, h, _, _, _, _ | .FPType _ _, _, _, h, _, _, _, _ => by
    simp [ontoTy] at h
  | .BVType s n, _, h, _, env, w, hsz, hw => by
    simp only [kA] at h
    split at h <;> cases h
    next h0 =>
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := hw
    rw [pow2_eq_pow] at h2
    cases s
    · exact ⟨_, fun _ => .prim rfl, .bv ⟨h0, h1, h2⟩, ⟨_, rfl, h0, h1, h2⟩, rfl⟩
    · exact ⟨.BVV true _ _, fun _ => .prim rfl, .sbv ⟨h0, h1, h2⟩, _, rfl, rfl, h0, h1, h2⟩
  | .TypeParameter a, _, h, hu, env, w, hsz, hw => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hu
    simp only [lowTy, hs] at hw
    obtain ⟨i, tps, rfl⟩ := hD.wrap a c s hc hs env w hw
    exact ⟨.GenericV a i, fun _ => .prim rfl, .wrap (w := (a, c)) i, i, tps, rfl, rfl⟩
  | .ADTType s Us, _, h, hu, env, w, hsz, hw => by
    simp only [kA] at h
    split at h <;> cases h
    next hd =>
    obtain ⟨x, hx, hv⟩ := hD.data s Us hd (by simpa only [ontoTy] using hu) env w hsz
      (by simpa only [lowTy] using hw)
    exact ⟨x, fun hf => hx (by simpa only [foK] using hf), hv⟩
  | .FunctionType _ _, _, h, hu, env, w, hsz, hw | .PiType _ _, _, h, hu, env, w, hsz, hw => by
    simp only [kA] at h
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    obtain ⟨x, hx⟩ := hfn _ g hg (by simpa only [ontoTy] using hu) _
    exact ⟨x, by simp [foK], .code hx.1, hx.2⟩
  | .RefinementType _ T _, _, h, hu, env, w, hsz, hw =>
    kA_onto hO hTW hrp hD hfn hK hE hky (A := T) (by simpa only [kA] using h)
      (by simpa only [ontoTy] using hu) hsz (by simpa only [lowTy] using hw)
  | .TupleType Ts, _, h, hu, env, w, hsz, hw => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw
    obtain ⟨ws, rfl, hv⟩ := (has_type_tuple hO hTW).mp hw
    obtain ⟨xs, h1, h3, h2⟩ := kAs_onto hO hTW hrp hD hfn hK hE hky hks (by simpa only [ontoTy] using hu)
      (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hsz
        omega) (hv.imp fun _ _ h => ⟨_, h⟩)
    exact ⟨.TupleV xs, fun hf => .tuple (h1 (by simpa only [foK] using hf)),
      has_tuple_of h3, by simpa only [VK] using h2⟩
  | .SigmaType ps U, _, h, hu, env, w, hsz, hw => by
    rw [kA_sigma] at h
    rw [ontoTy_sigma] at hu
    rw [lowTy_sigma] at hw
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw
    obtain ⟨ws, rfl, hv⟩ := (has_type_tuple hO hTW).mp hw
    obtain ⟨xs, h1, h3, h2⟩ := kAs_onto hO hTW hrp hD hfn hK hE hky hks (by simpa only [ontoTy] using hu)
      (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hsz
        omega) (hv.imp fun _ _ h => ⟨_, h⟩)
    exact ⟨.TupleV xs, fun hf => .tuple (h1 (by simpa only [foK] using hf)),
      has_tuple_of h3, by simpa only [VK] using h2⟩
  | .SetType A, _, h, hu, env, w, hsz, hw => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw
    obtain ⟨b, ws, rfl, -, hv, hdi⟩ := (has_type_set hO hTW).mp hw
    obtain ⟨xs, hxs⟩ := exists_preimages (R := fun x w => Has K.kinds Cd k x ∧ VK K C k x w CT) fun w hw =>
      kA_onto hO hTW hrp hD hfn hK hE hky hk (by simpa only [ontoTy] using hu) (by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hsz
        omega) (hv w hw)
    classical
    have hm := pm_of_forall₂ (hxs.imp fun _ _ h => h.2)
    refine ⟨.SetV A xs.dedup, fun hf => .set fun x hx =>
      foV_of_forall₂ (by simpa only [foK] using hf) hxs x (List.mem_dedup.mp hx),
      .mset (fun x hx => ?_) (fun T hT => by cases hT; rfl) ((prims_distinct_iff _).mpr ?_)
        (hD.coll.choose_spec.2.1 k xs ws _ (kA_nfK hD.coll.choose_spec.1 hk
          (by simpa only [ontoTy] using hu)) (hxs.imp fun _ _ h => h.2) hdi (List.dedup_sublist xs)), ?_⟩
    · obtain ⟨_, -, h, -⟩ := hm.1 x (List.mem_dedup.mp hx); exact h
    · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_dedup xs)).imp ?_
      intro _ _ h _
      exact h
    simp only [VK]
    refine ⟨fun x hx => ?_, fun w hw => ?_⟩
    · obtain ⟨w, hw, -, h⟩ := hm.1 x (List.mem_dedup.mp hx); exact ⟨w, hw, h⟩
    · obtain ⟨x, hx, -, h⟩ := hm.2 w hw; exact ⟨x, List.mem_dedup.mpr hx, h⟩
  | .MapType A B, _, h, hu, env, w, hsz, hw => by
    simp only [kA] at h
    split at h
    case h_2 => cases h
    case h_1 k v hk hv =>
    cases h
    simp only [ontoTy, Bool.and_eq_true] at hu
    simp only [lowTy] at hw
    obtain ⟨kt, vt, es, d, rfl, hkt, -, hd, hes, -⟩ := (has_type_map hO hTW).mp hw
    rw [Inox.Local.resolve_closed hO _ (kA_closed hk hu.1.2)] at hkt
    simp only [Value.MapV.sizeOf_spec] at hsz
    have hs := fun a b (h : MapEntry.MapEntry a b ∈ es) => sizeOf_entries h
    simp only [entKey, entVal] at hs
    have hkf := hky A k hk hu.1.1.1
    classical
    have hA := fun a b hm => kA_onto hO hTW hrp hD hfn hK hE hky hk hu.1.2 (by have := hs a b hm; omega)
      (hes a b hm).1
    have hB := fun a b hm => kA_onto hO hTW hrp hD hfn hK hE hky hv hu.2 (by have := hs a b hm; omega)
      (hes a b hm).2
    have hd' := kA_onto hO hTW hrp hD hfn hK hE hky hv hu.2 (by omega) hd
    let ua : Value → Value := fun a =>
      if h : ∃ x, (foK E k = true → FoV x) ∧ Has K.kinds Cd k x ∧ VK K C k x a CT then h.choose else a
    let ub : Value → Value := fun a =>
      if h : ∃ x, (foK E v = true → FoV x) ∧ Has K.kinds Cd v x ∧ VK K C v x a CT then h.choose else a
    have ha : ∀ a, (∃ x, (foK E k = true → FoV x) ∧ Has K.kinds Cd k x ∧ VK K C k x a CT) →
        FoV (ua a) ∧ Has K.kinds Cd k (ua a) ∧ VK K C k (ua a) a CT :=
      fun a h => by
        simp only [ua, dite_eq_left h]; exact ⟨h.choose_spec.1 hkf, h.choose_spec.2⟩
    have hb : ∀ a, (∃ x, (foK E v = true → FoV x) ∧ Has K.kinds Cd v x ∧ VK K C v x a CT) →
        (foK E v = true → FoV (ub a)) ∧ Has K.kinds Cd v (ub a) ∧ VK K C v (ub a) a CT :=
      fun a h => by simp only [ub, dite_eq_left h]; exact h.choose_spec
    refine ⟨.MapV A B (dedupE (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e)))) (ub d),
      fun hf => ?_, .mmap (fun a b hm => ?_) (fun a b hm => ?_) (hb d hd').2.1
        (fun T hT => by cases hT; rfl) (fun T hT => by cases hT; rfl) (prims_distinct_dedupE _)
        (hD.coll.choose_spec.2.2 k _ (kA_nfK hD.coll.choose_spec.1 hk hu.1.2) (fun a hak => by
          obtain ⟨b, hm⟩ := entryKeys_mem hak
          obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp (dedupTr_sub _ hm)
          cases he; exact (ha a0 (hA _ _ hab)).2.1) (fun a hak => by
          obtain ⟨b, hm⟩ := entryKeys_mem hak
          obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp (dedupTr_sub _ hm)
          cases he; exact foV_noClo (ha a0 (hA _ _ hab)).1) (pairwise_dedupE _)), ?_⟩
    · simp only [foK, Bool.and_eq_true] at hf
      refine .map ((hb d hd').1 hf.2) (fun a b hm => ?_) (fun a b hm => ?_)
      · obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp (dedupTr_sub _ hm)
        cases he; exact (ha a0 (hA _ _ hab)).1
      · obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp (dedupTr_sub _ hm)
        cases he; exact (hb b0 (hB _ _ hab)).1 hf.2
    · obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp (dedupTr_sub _ hm)
      cases he; exact (ha a0 (hA _ _ hab)).2.1
    · obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp (dedupTr_sub _ hm)
      cases he; exact (hb b0 (hB _ _ hab)).2.1
    · rw [vk_own hrp]
      simp only [Own.VK]
      refine ⟨LowKeys.keyTag_erase hkt, ?_⟩
      have hh := fun a b (hm : MapEntry.MapEntry a b ∈ es) =>
        (⟨(ha a (hA _ _ hm)).1, (ha a (hA _ _ hm)).2.2, (hb b (hB _ _ hm)).2.2⟩ :
          FoV (ua a) ∧ VK K C k (ua a) a CT ∧ VK K C v (ub b) b CT)
      cases hL : Lowered.tabAt (some (erase A)) k
      · refine (mapLooks_none hL).mpr ?_
        simpa only [vk_own hrp] using lookRel_dedup_left (lookRel_unmap (Rw := fun a b => VK K C v a b CT)
          (ua := ua) (ub := ub) (vk_keepsD hrp hK hE hkf) hh (hb d hd').2.2)
      · refine (mapLooks_some hL).mpr ?_
        simpa only [vk_own hrp] using tabRel_dedup_left (fun _ => tabAt_prim hL)
          (tabRel_unmap (Rw := fun a b => VK K C v a b CT) (ua := ua) (ub := ub)
            (vk_keepsD hrp hK hE hkf) (fun _ => tabAt_prim hL)
            (fun a' ha => let ⟨a, hp, r⟩ := Own.vk_tab_pre hL ha; ⟨a, .prim hp, (vk_own hrp).mpr r⟩)
            (fun _ _ r => Own.vk_tab_mem hL ((vk_own hrp).mp r)) hh (hb d hd').2.2)
  | .BagType _, _, h, _, _, _, _, _ | .PropType, _, h, _, _, _, _, _ => by simp [kA] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
/-- `kA_onto` of each component. -/
theorem kAs_onto [LowKeys K τs M] (hO : O.Sound) (hTW : O.TypingWF PW) (hrp : C.Plain)
    (hD : DataOnto O P K C Cd CT τ τs dom nm E dk M n) (hfn : FnOnto K C Cd CT cg fn)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true) :
    ∀ {As : List Ty} {ks : List LK}, kAs τ dom nm cg As = some ks → ontoTys τs dk fn ky As = true →
      ∀ {ws : List Value}, (∀ w ∈ ws, sizeOf w < n) →
        List.Forall₂ (fun w T => ∃ env, O.has_type P env w T = true) ws (lowTys τs M As) →
          ∃ xs, (foKs E ks = true → ∀ x ∈ xs, FoV x) ∧ List.Forall₂ (Has K.kinds Cd) ks xs ∧
            VKs K C ks xs ws CT
  | [], _, h, _, ws, _, hw => by
    cases h
    simp only [lowTys] at hw
    cases hw
    exact ⟨[], by simp, .nil, by simp only [VKs]⟩
  | A :: As, _, h, hu, ws, hs, hw => by
    simp only [kAs] at h
    split at h
    · next k ks hk hks =>
      cases h
      simp only [ontoTys, Bool.and_eq_true] at hu
      simp only [lowTys] at hw
      cases hw with
      | cons h1 h2 =>
      obtain ⟨_, h1⟩ := h1
      obtain ⟨x, f1, t1, r1⟩ := kA_onto hO hTW hrp hD hfn hK hE hky hk hu.1 (hs _ (.head _)) h1
      obtain ⟨xs, f2, t2, r2⟩ := kAs_onto hO hTW hrp hD hfn hK hE hky hks hu.2 (fun w h => hs w (.tail _ h)) h2
      refine ⟨x :: xs, fun hf y hy => ?_, .cons t1 t2, by simp only [VKs]; exact ⟨r1, r2⟩⟩
      simp only [foKs, Bool.and_eq_true] at hf
      rcases List.mem_cons.mp hy with rfl | hy
      · exact f1 hf.1
      · exact f2 hf.2 y hy
    · cases h
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- The keys of maps in a type of `ontoTy` are first-order. -/
theorem kA_keysFo (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true)
    (hQ : ∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) :
    ∀ {A : Ty} {k : LK}, kA τ dom nm cg A = some k → ontoTy τs dk fn ky A = true →
      keysFo E Q k = true
  | .IntegerType, _, h, _ | .BooleanType, _, h, _ | .RealType, _, h, _ | .StringType, _, h, _
  | .CharType, _, h, _ | .UnitType, _, h, _ | .RoundingModeType, _, h, _ => by cases h; rfl
  | .BVType s w, _, h, _ => by
    simp only [kA] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h, _ => by
    simp only [kA] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h, _ => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .FunctionType _ _, _, h, _ | .PiType _ _, _, h, _ => by
    simp only [kA] at h
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .ADTType s Us, _, h, hu => by
    simp only [kA] at h
    split at h <;> cases h
    next hd => simpa only [keysFo] using hQ s Us hd (by simpa only [ontoTy] using hu)
  | .RefinementType _ T _, _, h, hu =>
    kA_keysFo hky hQ (A := T) (by simpa only [kA] using h) (by simpa only [ontoTy] using hu)
  | .TupleType Ts, _, h, hu => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [keysFo]; exact kAs_keysFo hky hQ hk (by simpa only [ontoTy] using hu)
  | .SigmaType ps U, _, h, hu => by
    rw [kA_sigma] at h
    rw [ontoTy_sigma] at hu
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [keysFo]; exact kAs_keysFo hky hQ hk (by simpa only [ontoTy] using hu)
  | .SetType A, _, h, hu => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [keysFo]; exact kA_keysFo hky hQ (A := A) hk (by simpa only [ontoTy] using hu)
  | .MapType A B, _, h, hu => by
    simp only [kA] at h
    split at h <;> cases h
    next hk hw =>
    simp only [ontoTy, Bool.and_eq_true] at hu
    simp only [keysFo, hky A _ hk hu.1.1.1, kA_keysFo hky hQ hk hu.1.2, kA_keysFo hky hQ hw hu.2,
      Bool.and_self]
  | .BagType _, _, h, _ | .PropType, _, h, _ => by
    simp [kA] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
/-- `kA_keysFo` of each type. -/
theorem kAs_keysFo (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true)
    (hQ : ∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) :
    ∀ {As : List Ty} {ks : List LK}, kAs τ dom nm cg As = some ks →
      ontoTys τs dk fn ky As = true → keysFos E Q ks = true
  | [], _, h, _ => by cases h; rfl
  | A :: As, _, h, hu => by
    simp only [kAs] at h
    split at h <;> cases h
    next hk hks =>
    simp only [ontoTys, Bool.and_eq_true] at hu
    simp only [keysFos, kA_keysFo hky hQ hk hu.1, kAs_keysFo hky hQ hks hu.2, Bool.and_self]
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

variable [FunTyping]

mutual
/-- **A value `w` of the type that `A` is lowered to is what `v` is lowered to where `v` is lowered to a
value of the normal form of `w`.** The parts of `w` that maps and datatypes relate, also those that
no lookup finds, are what some values are lowered to (`kA_onto`), or, where the values of the map or the
fields of the datatype aren't all, have the normal forms of the parts of `v'` (`lookRel_right`,
`DataRight`); the other values are given by their normal forms. -/
theorem kA_right [LowKeys K τs M] (hO : O.Sound) (hTW : O.TypingWF PW) (hrp : C.Plain)
    (hD : DataOnto O P K C Cd CT τ τs dom nm E dk M n) (hDk : DataOk D) (hPD : ProgData D P)
    (hR : DataRight O P D K C CT dom nm dr M n) (hfn : FnOnto K C Cd CT cg fn)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true)
    (hQ : ∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) (hFn : KindsFn K.kinds)
    (hKeys : ∀ c s tps ks, K.kinds c tps = some (s, ks) → Q s = true → keysFos E Q ks = true) :
    ∀ {A : Ty} {k : LK}, kA τ dom nm cg A = some k →
      rightTy (ontoTy τs dk fn ky) ky dr A = true → ∀ {env : Env} {w : Value}, sizeOf w < n →
        O.has_type P env w (lowTy τs M A) = true → HasV D w (lowTy τs M A) → ∀ {v v' : Value}, VK K C k v v' CT →
          canonD v' = canonD w → VK K C k v w CT
  | .RefinementType _ T _, _, h, hu, env, w, hsz, hw, hV, v, v', hv, he =>
    kA_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys (A := T) (by simpa only [kA] using h)
      (by simpa only [rightTy] using hu) hsz (by simpa only [lowTy] using hw)
        (by simpa only [lowTy] using hV) hv he
  | .TupleType Ts, _, h, hu, env, w, hsz, hw, hV, v, v', hv, he => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw hV
    obtain ⟨ws, rfl, hws⟩ := (has_type_tuple hO hTW).mp hw
    simp only [HasV] at hV
    cases v <;> cases v' <;> simp only [VK] at hv ⊢
    simp only [canonD, Value.TupleV.injEq] at he
    exact kAs_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys hks (by simpa only [rightTy] using hu)
      (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hsz
        omega) (hws.imp fun _ _ h => ⟨_, h⟩) (hasVs_iff.mp hV.2) hv he
  | .SigmaType ps U, _, h, hu, env, w, hsz, hw, hV, v, v', hv, he => by
    rw [kA_sigma] at h
    rw [rightTy_sigma] at hu
    rw [lowTy_sigma] at hw hV
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw hV
    obtain ⟨ws, rfl, hws⟩ := (has_type_tuple hO hTW).mp hw
    simp only [HasV] at hV
    cases v <;> cases v' <;> simp only [VK] at hv ⊢
    simp only [canonD, Value.TupleV.injEq] at he
    exact kAs_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys hks (by simpa only [rightTy] using hu)
      (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hsz
        omega) (hws.imp fun _ _ h => ⟨_, h⟩) (hasVs_iff.mp hV.2) hv he
  | .SetType A, _, h, hu, env, w, hsz, hw, hV, v, v', hv, he => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw hV
    obtain ⟨b, ws, rfl, -, hws, -⟩ := (has_type_set hO hTW).mp hw
    simp only [HasV] at hV
    cases v <;> cases v' <;> simp only [VK] at hv ⊢
    have hr : ∀ {x x' z}, z ∈ ws → VK K C k x x' CT → canonD x' = canonD z → VK K C k x z CT :=
      fun {x x' z} hz => kA_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys hk
        (by simpa only [rightTy] using hu) (by
          have := List.sizeOf_lt_of_mem hz
          simp only [Value.SetV.sizeOf_spec] at hsz
          omega) (hws z hz) (hasVall_iff.mp hV.2.2 z hz)
    obtain ⟨h1, h2⟩ := canonD_set_eq.mp he
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨x', hx', r⟩ := hv.1 x hx
      obtain ⟨z, hz, e⟩ := h1 x' hx'
      exact ⟨z, hz, hr hz r e.symm⟩
    · obtain ⟨x', hx', e⟩ := h2 z hz
      obtain ⟨x, hx, r⟩ := hv.2 x' hx'
      exact ⟨x, hx, hr hz r e⟩
  | .MapType A B, k, h, hu, env, w, hsz, hw, hV, v, v', hv, he => by
    simp only [rightTy, Bool.or_eq_true, Bool.and_eq_true] at hu
    rcases hu with hu | ⟨⟨hkA, hoA⟩, huB⟩
    · obtain ⟨x, -, -, hx⟩ := kA_onto hO hTW hrp hD hfn hK hE hky h hu hsz hw
      exact vk_rightD hK hFn (fun _ hf => vk_keepsD hrp hK hE hf) hKeys hrp (kA_keysFo hky hQ h hu)
        _ _ _ _ hv hx he
    simp only [kA] at h
    split at h
    case h_2 => cases h
    case h_1 kk kw hk hkw =>
    cases h
    simp only [lowTy] at hw hV
    obtain ⟨kt, vt, es, d, rfl, hkt, -, hd, hes, fuel, hdi⟩ := (has_type_map hO hTW).mp hw
    rw [Inox.Local.resolve_closed hO _ (kA_closed hk hoA)] at hkt
    simp only [HasV] at hV
    obtain ⟨-, -, -, -, ⟨-, hEq, -, hfk⟩, hVd, hVe⟩ := hV
    have hVe' := hasEs_iff.mp hVe
    simp only [Value.MapV.sizeOf_spec] at hsz
    have hs := fun a b (h : MapEntry.MapEntry a b ∈ es) => sizeOf_entries h
    simp only [entKey, entVal] at hs
    have hB : ∀ b, b = d ∨ (∃ a, MapEntry.MapEntry a b ∈ es) → ∀ x x', VK K C kw x x' CT →
        canonD x' = canonD b → VK K C kw x b CT := by
      rintro b (rfl | ⟨a, hm⟩) x x' h1 h2
      · exact kA_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys hkw huB (by omega) hd hVd h1 h2
      · exact kA_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys hkw huB
          (by have := hs a b hm; omega) (hes a b hm).2 (hVe' _ hm).2 h1 h2
    have hkf := hky A kk hk hkA
    rw [vk_own hrp] at hv ⊢
    cases v <;> cases v' <;> simp only [Own.VK] at hv ⊢
    simp only [← vk_own hrp] at hv ⊢
    refine ⟨LowKeys.keyTag_erase hkt, mapLooks_right (vk_keepsD hrp hK hE hkf) (vk_leftD hrp kk)
      (vk_rightD hK hFn (fun _ hf => vk_keepsD hrp hK hE hf) hKeys hrp (kA_keysFo hky hQ hk hoA))
      (vk_leftD hrp kw) (fun _ hL _ _ r => Own.vk_tab_mem hL ((vk_own hrp).mp r)) hv.2 (fun a' x x' h1 h2 => ?_) (hB d (.inl rfl)) (fun a' ha => ?_) ?_ he⟩
    · refine hB _ ?_ x x' h1 h2
      rcases mget_mem es d a' with h | ⟨b, h, -⟩
      · exact .inl h
      · exact .inr ⟨b, h⟩
    · obtain ⟨b, hm⟩ := entryKeys_mem ha
      obtain ⟨x, h1, -, h2⟩ := kA_onto hO hTW hrp hD hfn hK hE hky hk hoA
        (by have := hs a' b hm; omega) (hes a' b hm).1
      exact ⟨x, h1 hkf, h2⟩
    · refine canonD_nodup_of_distinct hO hDk hPD hEq hfk hdi fun x hx => ?_
      obtain ⟨b, hm⟩ := entryKeys_mem hx
      exact (hVe' _ hm).1
  | .ADTType s Us, k, h, hu, env, w, hsz, hw, hV, v, v', hv, he => by
    simp only [rightTy, Bool.or_eq_true] at hu
    rcases hu with hu | hu
    · obtain ⟨x, -, -, hx⟩ := kA_onto hO hTW hrp hD hfn hK hE hky h hu hsz hw
      exact vk_rightD hK hFn (fun _ hf => vk_keepsD hrp hK hE hf) hKeys hrp (kA_keysFo hky hQ h hu)
        _ _ _ _ hv hx he
    · simp only [kA] at h
      split at h <;> cases h
      next hdm =>
      simp only [lowTy] at hw hV
      exact hR.data s Us hdm hu env w hsz hw hV v v' hv he
  | .TypeParameter a, k, h, hu, env, w, hsz, hw, hV, v, v', hv, he => by
    have hu : ontoTy τs dk fn ky (.TypeParameter a) = true := by simpa only [rightTy] using hu
    obtain ⟨x, -, -, hx⟩ := kA_onto hO hTW hrp hD hfn hK hE hky h hu hsz hw
    exact vk_rightD hK hFn (fun _ hf => vk_keepsD hrp hK hE hf) hKeys hrp (kA_keysFo hky hQ h hu)
      _ _ _ _ hv hx he
  | .IntegerType, _, h, _, _, _, _, _, _, _, _, hv, he | .BooleanType, _, h, _, _, _, _, _, _, _, _, hv, he
  | .RealType, _, h, _, _, _, _, _, _, _, _, hv, he | .StringType, _, h, _, _, _, _, _, _, _, _, hv, he
  | .CharType, _, h, _, _, _, _, _, _, _, _, hv, he
  | .RoundingModeType, _, h, _, _, _, _, _, _, _, _, hv, he => by
    cases h
    exact vk_right_prim (vk_isPrim rfl hv) hv he
  | .UnitType, _, h, _, _, _, _, _, _, _, _, hv, he => by
    cases h
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨rfl, ?_⟩
    rename_i w _ _ _
    cases w <;> simp [canonD, canonDs] at he
    rename_i vs _ _ _
    cases vs with
    | nil => rfl
    | cons => simp [canonDs] at he
  | .BVType s w, _, h, _, _, _, _, _, _, _, _, hv, he => by
    simp only [kA] at h
    split at h <;> cases h
    cases s <;> exact vk_right_prim (vk_isPrim rfl hv) hv he
  | .FPType _ _, _, h, _, _, _, _, _, _, _, _, hv, he => by
    simp only [kA] at h
    split at h <;> cases h
    exact vk_right_prim (vk_isPrim rfl hv) hv he
  | .FunctionType _ _, _, h, _, _, _, _, _, _, _, _, hv, he
  | .PiType _ _, _, h, _, _, _, _, _, _, _, _, hv, he => by
    simp only [kA] at h
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
    refine vk_right_prim ?_ hv he
    simp only [VK] at hv
    cases hv; rfl
  | .BagType _, _, h, _, _, _, _, _, _, _, _, _, _ | .PropType, _, h, _, _, _, _, _, _, _, _, _, _ => by
    simp [kA] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
/-- `kA_right` of each component. -/
theorem kAs_right [LowKeys K τs M] (hO : O.Sound) (hTW : O.TypingWF PW) (hrp : C.Plain)
    (hD : DataOnto O P K C Cd CT τ τs dom nm E dk M n) (hDk : DataOk D) (hPD : ProgData D P)
    (hR : DataRight O P D K C CT dom nm dr M n) (hfn : FnOnto K C Cd CT cg fn)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true)
    (hQ : ∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) (hFn : KindsFn K.kinds)
    (hKeys : ∀ c s tps ks, K.kinds c tps = some (s, ks) → Q s = true → keysFos E Q ks = true) :
    ∀ {As : List Ty} {ks : List LK}, kAs τ dom nm cg As = some ks →
      rightTys (ontoTy τs dk fn ky) ky dr As = true → ∀ {ws : List Value},
        (∀ w ∈ ws, sizeOf w < n) →
        List.Forall₂ (fun w T => ∃ env, O.has_type P env w T = true) ws (lowTys τs M As) → List.Forall₂ (HasV D) ws (lowTys τs M As) →
          ∀ {vs vs' : List Value}, VKs K C ks vs vs' CT → canonDs vs' = canonDs ws →
            VKs K C ks vs ws CT
  | [], _, h, _, ws, _, hw, _, vs, vs', hv, he => by
    cases h
    simp only [lowTys] at hw
    cases hw
    cases vs <;> cases vs' <;> simp_all [VKs, canonDs]
  | A :: As, _, h, hu, ws, hs, hw, hV, vs, vs', hv, he => by
    simp only [kAs] at h
    split at h <;> cases h
    next hk hks =>
    simp only [rightTys, Bool.and_eq_true] at hu
    simp only [lowTys] at hw hV
    cases hw with
    | cons h1 h2 =>
    cases hV with
    | cons g1 g2 =>
    cases vs <;> cases vs' <;> simp only [VKs] at hv
    simp only [canonDs, List.cons.injEq] at he
    simp only [VKs]
    exact ⟨kA_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys hk hu.1 (hs _ (.head _)) h1.choose_spec g1 hv.1 he.1,
      kAs_right hO hTW hrp hD hDk hPD hR hfn hK hE hky hQ hFn hKeys hks hu.2 (fun w h => hs w (.tail _ h)) h2 g2 hv.2 he.2⟩
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

end

/-- The kind of a datatype of `ds`. -/
theorem ekOf_dom {τ : List (Id × Id)} {ds : Insts} (hn : ∀ s, ds s = true → ds.name s [] = s) {s : Id}
    {Us : List Ty} (h : ds.dom s Us = true) :
    ekOf τ ds (.ADTType s Us) = some (.data (ds.nm s Us)) := by
  simp only [Insts.dom, Bool.or_eq_true] at h
  simp only [ekOf, Insts.nm]
  split
  · rfl
  · next hr =>
    have h := h.resolve_left hr
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hs⟩ := h
    simp [hs, erase_all, hn s hs]

mutual
/-- The kinds of `ekOf` are those of `kA`. -/
theorem ekOf_kA {τ : List (Id × Id)} {ds : Insts} {cg : Ty → Option Id}
    (hn : ∀ s, ds s = true → ds.name s [] = s) :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → kA τ ds.dom ds.nm cg A = some k
  | .ADTType s Us, k, h => by
    simp only [ekOf] at h
    split at h
    · next hr => cases h; simp [kA, Insts.dom, Insts.nm, hr]
    · split at h <;> cases h
      next hs =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
      obtain ⟨rfl, hs⟩ := hs
      simp [kA, Insts.dom, Insts.nm, hs, erase_all, hn s hs]
  | .RefinementType _ T _, _, h => ekOf_kA hn (A := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [kA, ekOfs_kAs hn hk, Option.map_some]
  | .SigmaType ps U, _, h => by
    rw [ekOf_sigma] at h
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [kA_sigma]
    simp only [kA, ekOfs_kAs hn hk, Option.map_some]
  | .SetType A, _, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [kA, ekOf_kA hn hk, Option.map_some]
  | .MapType A B, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw hc => simp only [kA, ekOf_kA hn hk, ekOf_kA hn hw]
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h
  | .CharType, _, h | .UnitType, _, h | .RoundingModeType, _, h | .BVType _ _, _, h
  | .FPType _ _, _, h | .TypeParameter _, _, h => h
  | .BagType _, _, h | .FunctionType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h => by simp [ekOf] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
/-- `ekOf_kA` of each type. -/
theorem ekOfs_kAs {τ : List (Id × Id)} {ds : Insts} {cg : Ty → Option Id}
    (hn : ∀ s, ds s = true → ds.name s [] = s) :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → kAs τ ds.dom ds.nm cg As = some ks
  | [], _, h => h
  | A :: As, _, h => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks => simp only [kAs, ekOf_kA hn hk, ekOfs_kAs hn hks]
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

mutual
/-- The kinds of `ekOf` are kinds of elements, where the datatypes of `ds` are of `E`. -/
theorem ekOf_elK {τ : List (Id × Id)} {ds : Insts} {E : Id → Bool}
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true) :
    ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e → elK E e = true
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h
  | .CharType, _, h | .UnitType, _, h | .RoundingModeType, _, h => by cases h; rfl
  | .BVType s w, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .ADTType s Us, _, h => hdE s Us _ h
  | .RefinementType _ T _, _, h => ekOf_elK hdE (A := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [elK]; exact ekOfs_elKs hdE hk
  | .SigmaType ps U, _, h => by
    rw [ekOf_sigma] at h
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [elK]; exact ekOfs_elKs hdE hk
  | .SetType A, _, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [elK]; exact ekOf_elK hdE (A := A) hk
  | .MapType A B, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw hc => simp only [elK, ekOf_elK hdE hk, ekOf_elK hdE hw, hc, Option.any_some, Bool.and_self]
  | .BagType _, _, h | .FunctionType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h => by simp [ekOf] at h
termination_by A => 2 * sizeOf A
decreasing_by all_goals sigma_dec
/-- `ekOf_elK` of each type. -/
theorem ekOfs_elKs {τ : List (Id × Id)} {ds : Insts} {E : Id → Bool}
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true) :
    ∀ {As : List Ty} {es : List LK}, ekOfs τ ds As = some es → elKs E es = true
  | [], _, h => by cases h; rfl
  | A :: As, _, h => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks => simp only [elKs, ekOf_elK hdE hk, ekOfs_elKs hdE hks, Bool.and_self]
termination_by As => 2 * sizeOf As - 1
decreasing_by all_goals sigma_dec
end

end Inox.Joined
